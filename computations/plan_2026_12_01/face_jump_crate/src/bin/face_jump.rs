use std::time::Instant;
use ym_simulations::{ape_smear_spatial_into, dag, mul, renorm, Lattice, Neighbors, Rng, Su2, DIM, ID};

#[derive(Clone)]
struct Weight { wilson: bool, beta: f64, c: Vec<f64> }
impl Weight {
    #[inline(always)]
    fn f(&self, a0: f64) -> f64 {
        if self.wilson { return (self.beta * a0).exp(); }
        // sum c_n U_n(a0), U_0 = 1, U_1 = 2 a0, U_{n+1} = 2 a0 U_n - U_{n-1}
        let x2 = 2.0 * a0; let (mut um, mut u) = (1.0f64, x2);
        let mut s = self.c[0] + self.c[1] * x2;
        for n in 2..self.c.len() { let un = x2 * u - um; um = u; u = un; s += self.c[n] * un; }
        s
    }
}
#[inline(always)] fn dot(a: Su2, b: Su2) -> f64 { a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3] }
fn splitmix(mut z: u64) -> u64 { z = z.wrapping_add(0x9E37_79B9_7F4A_7C15); z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB); z ^ (z >> 31) }
/// random SU(2) near identity: a0 = 1 - eps*u-ish, uniform direction
fn near_id(rng: &mut Rng, eps: f64) -> Su2 {
    let r = [2.0*rng.next_f64()-1.0, 2.0*rng.next_f64()-1.0, 2.0*rng.next_f64()-1.0];
    let n = (r[0]*r[0] + r[1]*r[1] + r[2]*r[2]).sqrt().max(1e-300);
    let x = eps * (2.0*rng.next_f64() - 1.0);
    let s = (1.0 - x*x).max(0.0).sqrt();
    let v = [s, x*r[0]/n, x*r[1]/n, x*r[2]/n];
    if rng.next_f64() < 0.5 { v } else { dag(v) }
}
fn site_parity(site: usize, l: usize) -> usize { let mut s = 0; let mut x = site; for _ in 0..DIM { s += x % l; x /= l; } s & 1 }
/// the 6 individual "A_k" (a0 of plaquette k = dot(U, A_k)) for link (site, mu)
#[inline(always)]
fn staples(links: &[Su2], nb: &Neighbors, site: usize, mu: usize) -> [Su2; 6] {
    let g = |s: usize, m: usize| links[s*DIM + m];
    let mut out = [ID; 6]; let mut k = 0; let x_pmu = nb.fwd(site, mu);
    for nu in 0..DIM { if nu == mu { continue; }
        let x_pnu = nb.fwd(site, nu);
        let fwd = mul(mul(g(x_pmu, nu), dag(g(x_pnu, mu))), dag(g(site, nu)));
        let x_mnu = nb.bwd(site, nu); let x_mnu_pmu = nb.fwd(x_mnu, mu);
        let bwd = mul(mul(dag(g(x_mnu_pmu, nu)), dag(g(x_mnu, mu))), g(x_mnu, nu));
        out[k] = dag(fwd); out[k+1] = dag(bwd); k += 2;
    }
    out
}
fn sweep(links: &mut Vec<Su2>, nb: &Neighbors, classes: &Vec<Vec<usize>>, wt: &Weight, hits: usize, eps: f64, seed: u64, sw: u64, threads: usize) -> (u64, u64) {
    let (mut acc, mut tot) = (0u64, 0u64);
    for (ci, cls) in classes.iter().enumerate() {
        let mu = ci % DIM;
        let lref: &Vec<Su2> = links;
        let chunk = (cls.len() + threads - 1) / threads;
        let res: Vec<(Vec<(usize, Su2)>, u64, u64)> = std::thread::scope(|s| {
            let hs: Vec<_> = cls.chunks(chunk).map(|ch| s.spawn(move || {
                let mut out = Vec::with_capacity(ch.len()); let (mut a, mut t) = (0u64, 0u64);
                for &site in ch {
                    let idx = site*DIM + mu;
                    let mut rng = Rng::seed(splitmix(seed ^ splitmix(sw.wrapping_mul(0xD1B5_4A32_D192_ED03) ^ (idx as u64))));
                    let st = staples(lref, nb, site, mu);
                    let mut u = lref[idx];
                    let mut fo = 1.0f64; for k in 0..6 { fo *= wt.f(dot(u, st[k])); }
                    for _ in 0..hits {
                        let un = renorm(mul(near_id(&mut rng, eps), u));
                        let mut fnw = 1.0f64; for k in 0..6 { fnw *= wt.f(dot(un, st[k])); }
                        t += 1;
                        if fnw >= fo || rng.next_f64() * fo < fnw { u = un; fo = fnw; a += 1; }
                    }
                    out.push((idx, u));
                }
                (out, a, t)
            })).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (o, a, t) in res { for (i, u) in o { links[i] = u; } acc += a; tot += t; }
    }
    (acc, tot)
}
/// Metropolis-corrected over-relaxation: U' = 2 (U.n) n - U with n = S/|S|, S = sum of the 6 A_k (an isometry of S^3, involution,
/// Haar-preserving; leaves the Wilson action invariant).  Accept with prod_k f(U'.A_k)/f(U.A_k) (exact for any class-function weight).
fn or_sweep(links: &mut Vec<Su2>, nb: &Neighbors, classes: &Vec<Vec<usize>>, wt: &Weight, seed: u64, sw: u64, threads: usize) -> (u64, u64) {
    let (mut acc, mut tot) = (0u64, 0u64);
    for (ci, cls) in classes.iter().enumerate() {
        let mu = ci % DIM; let lref: &Vec<Su2> = links; let chunk = (cls.len() + threads - 1) / threads;
        let res: Vec<(Vec<(usize, Su2)>, u64, u64)> = std::thread::scope(|s| {
            let hs: Vec<_> = cls.chunks(chunk).map(|ch| s.spawn(move || {
                let mut out = Vec::with_capacity(ch.len()); let (mut a, mut t) = (0u64, 0u64);
                for &site in ch {
                    let idx = site*DIM + mu;
                    let st = staples(lref, nb, site, mu); let u = lref[idx];
                    let mut sv = [0.0f64; 4]; for k in 0..6 { for c in 0..4 { sv[c] += st[k][c]; } }
                    let nn = dot(sv, sv).sqrt(); if nn < 1e-14 { out.push((idx, u)); continue; }
                    let n = [sv[0]/nn, sv[1]/nn, sv[2]/nn, sv[3]/nn]; let un_ = dot(u, n);
                    let up = renorm([2.0*un_*n[0] - u[0], 2.0*un_*n[1] - u[1], 2.0*un_*n[2] - u[2], 2.0*un_*n[3] - u[3]]);
                    t += 1;
                    let mut accept = true;
                    if !wt.wilson {
                        let mut fo = 1.0f64; let mut fnw = 1.0f64;
                        for k in 0..6 { fo *= wt.f(dot(u, st[k])); fnw *= wt.f(dot(up, st[k])); }
                        if fnw < fo { let mut rng = Rng::seed(splitmix(seed ^ 0x0123_4567_89AB_CDEF ^ splitmix(sw.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (idx as u64)))); accept = rng.next_f64() * fo < fnw; }
                    }
                    if accept { a += 1; out.push((idx, up)); } else { out.push((idx, u)); }
                }
                (out, a, t)
            })).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (o, a, t) in res { for (i, u) in o { links[i] = u; } acc += a; tot += t; }
    }
    (acc, tot)
}
fn avg_plaq(links: &[Su2], nb: &Neighbors) -> f64 {
    let vol = nb.vol; let mut s = 0.0;
    for x in 0..vol { for mu in 0..DIM { for nu in (mu+1)..DIM {
        let p = mul(mul(links[x*DIM+mu], links[nb.fwd(x, mu)*DIM+nu]), mul(dag(links[nb.fwd(x, nu)*DIM+mu]), dag(links[x*DIM+nu])));
        s += p[0]; } } }
    s / (vol * 6) as f64
}
/// PLAN 2026-12-01 N-P1(c): consecutive-slice face-holonomy jumps for P2opp-type opposite face pairs.
/// For each site x and spatial normal a: faces F0 at x and F1 at x+a in the (b,c) plane; holonomy P(y) based at y,
/// next slice transported back by the temporal link: P'(y) = V(y) P(y+t) V(y)^dag.  Output per sample:
/// theta0 theta0' chi0 theta1 theta1' chi1  (theta = arccos(a0) in [0,pi]; chi = angle between the axes of P and P').
fn hol(lk: &[Su2], nb: &Neighbors, y: usize, b: usize, c: usize) -> Su2 {
    mul(mul(lk[y*DIM+b], lk[nb.fwd(y, b)*DIM+c]), mul(dag(lk[nb.fwd(y, c)*DIM+b]), dag(lk[y*DIM+c])))
}
fn ang(p: Su2, q: Su2) -> (f64, f64, f64) {
    let t1 = p[0].clamp(-1.0, 1.0).acos(); let t2 = q[0].clamp(-1.0, 1.0).acos();
    let np = (p[1]*p[1]+p[2]*p[2]+p[3]*p[3]).sqrt().max(1e-300); let nq = (q[1]*q[1]+q[2]*q[2]+q[3]*q[3]).sqrt().max(1e-300);
    let c = ((p[1]*q[1]+p[2]*q[2]+p[3]*q[3])/(np*nq)).clamp(-1.0, 1.0);
    (t1, t2, c.acos())
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let get = |k: &str, d: &str| -> String { a.iter().position(|x| x == k).map(|i| a[i+1].clone()).unwrap_or(d.to_string()) };
    let l: usize = get("--L", "4").parse().unwrap(); let w: f64 = get("--w", "0.779").parse().unwrap();
    let nmax: usize = get("--nmax", "20").parse().unwrap();
    let therm: usize = get("--therm", "300").parse().unwrap(); let ncfg: usize = get("--ncfg", "40").parse().unwrap();
    let interval: usize = get("--interval", "5").parse().unwrap(); let nor: usize = get("--or", "2").parse().unwrap();
    let hits: usize = get("--hits", "8").parse().unwrap(); let mut eps: f64 = get("--eps", "0.6").parse().unwrap();
    let seed: u64 = get("--seed", "1").parse().unwrap(); let outp = get("--out", "face_jump.txt");
    let wt = Weight { wilson: false, beta: 0.0, c: (0..=nmax).map(|n| (n as f64 + 1.0) * w.powi((n*(n+2)) as i32)).collect() };
    let mut mn = f64::INFINITY; for i in 0..=20000 { let a0 = -1.0 + 2.0*(i as f64)/20000.0; mn = mn.min(wt.f(a0)); } assert!(mn > 0.0);
    let mut lat = Lattice::new_hot(l, seed); let nb = Neighbors::new(&lat.geom()); let vol = lat.vol;
    let mut classes = vec![Vec::new(); 2*DIM];
    for p in 0..2 { for mu in 0..DIM { for x in 0..vol { if site_parity(x, l) == p { classes[p*DIM + mu].push(x); } } } }
    let t0 = Instant::now(); let mut sw = 0u64; let (mut oacc, mut otot) = (0u64, 0u64);
    for i in 0..therm { let (ac, to) = sweep(&mut lat.links, &nb, &classes, &wt, hits, eps, seed, sw, 1); sw += 1;
        for _ in 0..nor { let (a, t) = or_sweep(&mut lat.links, &nb, &classes, &wt, seed, sw, 1); sw += 1; oacc += a; otot += t; }
        let r = ac as f64 / to as f64; if i < therm/2 && i % 10 == 9 { if r > 0.55 { eps = (eps*1.1).min(1.0); } else if r < 0.45 { eps *= 0.9; } } }
    eprintln!("therm {:.1}s plaq={:.5} eps={eps:.4} or_acc={:.3}", t0.elapsed().as_secs_f64(), avg_plaq(&lat.links, &nb), oacc as f64/otot.max(1) as f64);
    let mut out = String::new(); let mut plaqs = Vec::new(); let (mut acc, mut tot) = (0u64, 0u64);
    for cfg in 0..ncfg {
        for _ in 0..interval { let (ac, to) = sweep(&mut lat.links, &nb, &classes, &wt, hits, eps, seed, sw, 1); sw += 1; acc += ac; tot += to;
            for _ in 0..nor { let (a, t) = or_sweep(&mut lat.links, &nb, &classes, &wt, seed, sw, 1); sw += 1; } }
        let lk = &lat.links; plaqs.push(avg_plaq(lk, &nb));
        for x in 0..vol { for ax in 1..DIM {
            let (b, c) = match ax { 1 => (2, 3), 2 => (3, 1), _ => (1, 2) };
            let x1 = nb.fwd(x, ax);
            let mut row = vec![cfg as f64];
            for &y in &[x, x1] {
                let p = hol(lk, &nb, y, b, c); let v = lk[y*DIM]; let q = mul(mul(v, hol(lk, &nb, nb.fwd(y, 0), b, c)), dag(v));
                let (t1, t2, ch) = ang(p, q); row.push(t1); row.push(t2); row.push(ch);
            }
            out.push_str(&row.iter().map(|z| format!("{z:.6}")).collect::<Vec<_>>().join(" ")); out.push('\n');
        } }
    }
    std::fs::write(&outp, out).unwrap();
    let pm = plaqs.iter().sum::<f64>() / plaqs.len() as f64;
    eprintln!("done {ncfg} cfgs {:.1}s acc={:.3} <plaq>={pm:.5} -> {outp}", t0.elapsed().as_secs_f64(), acc as f64/tot.max(1) as f64);
    println!("{{\"L\": {l}, \"w\": {w}, \"ncfg\": {ncfg}, \"therm\": {therm}, \"interval\": {interval}, \"or\": {nor}, \"plaq_mean\": {pm}, \"plaq_series\": [{}]}}",
        plaqs.iter().map(|z| format!("{z:.6}")).collect::<Vec<_>>().join(","));
}
