# -*- coding: utf-8 -*-
"""
verifica_Dmu_e_F1R.py — Verificacoes numericas exatas para:
  1. D^(mu)(x) = sum_{n<=x} L^(mu)(n)^2 ~ C_diag^(mu) * x  (ate x = 10^7)
     + conferencia exata da identidade de convolucao mu(b') 1_{gcd(b',K)=1} = sum_{u|b', rad(u)|K} mu(b'/u).
  2. Equidistribuicao do numero de raiz w(E^(n)) no filtro parcial F*_{1,R} (dimensao 5/4)
     em X = 10^7 para R = 2..211, comparando densidade (log R)^{-5/4} com a parede exp(sqrt(log X)).
"""

import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))


def sieve_spf_mu(X: int):
    spf = np.arange(X + 3, dtype=np.int32)
    for p in range(2, int((X + 2) ** 0.5) + 1):
        if spf[p] == p:
            spf[p * p : X + 3 : p] = np.minimum(spf[p * p : X + 3 : p], p)
    mu = np.ones(X + 3, dtype=np.int8)
    mu[0] = 0
    for n in range(2, X + 3):
        p = int(spf[n])
        m = n // p
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return spf, mu


def check_dirichlet_identity(mu):
    """Confere mu(b') * 1_{gcd(b',K)=1} == sum_{u|b', p|u => p|K} mu(b'/u) em 4000 pares."""
    ok = 0
    for K in range(1, 41):
        # primos de K
        pk = set()
        t = K
        d = 2
        while d * d <= t:
            while t % d == 0:
                pk.add(d)
                t //= d
            d += 1
        if t > 1:
            pk.add(t)
        for b in range(1, 101):
            lhs = int(mu[b]) if math.gcd(b, K) == 1 else 0
            rhs = 0
            # divisores u de b cujos fatores primos dividem K
            for u in range(1, b + 1):
                if b % u != 0:
                    continue
                # checar se todo primo de u esta em pk
                uu = u
                good = True
                for p in pk:
                    while uu % p == 0:
                        uu //= p
                if uu == 1:
                    rhs += int(mu[b // u])
            assert lhs == rhs, f"Falha em K={K}, b={b}: {lhs} != {rhs}"
            ok += 1
    return ok


def compute_C_diag_mu(N_lim: int = 2000):
    """Calcula C_diag^(mu) = -(6/pi^2) sum_{a,b <= N, gcd(a,b)=1} mu(a)mu(b)/(psi(a)psi(b)) ln max(a,b)."""
    spf, mu = sieve_spf_mu(N_lim + 5)
    # Dedekind psi(k) = k * prod_{p|k} (1 + 1/p)
    psi = np.arange(N_lim + 1, dtype=np.float64)
    for n in range(2, N_lim + 1):
        val = float(n)
        m = n
        while m > 1:
            p = int(spf[m])
            val *= (1.0 + 1.0 / p)
            while m % p == 0:
                m //= p
        psi[n] = val
    # Usar inversao de Mobius: sum_{gcd(a,b)=1} = sum_r mu(r) ... ou via B_r(t) = sum_{n<=t, (n,r)=1} mu(n)/psi(n)
    # Mais direto: somar em blocos usando a formula integral exata com A_mu(t) por r
    # Melhor ainda: para N_lim=2000, calcular direto por r <= N_lim (com mu(r)!=0):
    # sum_{gcd(a,b)=1} mu(a)mu(b)/(psi(a)psi(b)) ln max(a,b)
    # = sum_{r>=1} mu(r) * mu(r)^2 / psi(r)^2 * sum_{(u,r)=(v,r)=1} mu(u)mu(v)/(psi(u)psi(v)) (ln r + ln max(u,v))
    # Vamos calcular tambem diretamente em a, b <= N_lim para conferir!
    # Mais rapido: apenas a, b livres de quadrados (mu != 0)
    sqf = np.nonzero(mu[1 : N_lim + 1] != 0)[0] + 1
    w = mu[sqf].astype(np.float64) / psi[sqf]
    # Para cada a, somar sobre b com gcd(a,b)=1
    tot = 0.0
    ln_s = np.log(sqf.astype(np.float64))
    for i, a in enumerate(sqf):
        ai = int(a)
        wa = w[i]
        # b > a (simetrico x2; a=b so para a=1 onde ln 1 = 0)
        sub_b = sqf[i + 1 :]
        cop = np.gcd(ai, sub_b) == 1
        tot += 2.0 * wa * float(np.sum(w[i + 1 :][cop] * ln_s[i + 1 :][cop]))
    return -(6.0 / (math.pi ** 2)) * tot


def compute_C_diag_mu_integral(M: int = 100_000):
    """Calcula (6/pi^2) * int_1^M S(t)/t dt via S(t) = sum_{r<=t} mu(r)/psi(r)^2 * B_r(t/r)^2."""
    spf, mu = sieve_spf_mu(M + 5)
    psi = np.ones(M + 1, dtype=np.float64)
    for n in range(2, M + 1):
        p = int(spf[n])
        m = n // p
        psi[n] = psi[m] * p if (m % p == 0) else psi[m] * (p + 1)
    w = mu[: M + 1].astype(np.float64) / psi
    S = np.zeros(M + 1, dtype=np.float64)
    for r in range(1, M + 1):
        mr = int(mu[r])
        if mr == 0:
            continue
        lim = M // r
        if r == 1:
            B = np.cumsum(w[1 : lim + 1])
        else:
            good = np.ones(lim + 1, dtype=bool)
            good[0] = False
            tmp = r
            while tmp > 1:
                p = int(spf[tmp])
                good[p::p] = False
                while tmp % p == 0:
                    tmp //= p
            B = np.cumsum(np.where(good[1:], w[1 : lim + 1], 0.0))
        c = mr / (psi[r] * psi[r])
        vals = c * (B * B)
        diffs = np.empty_like(vals)
        diffs[0] = vals[0]
        if lim > 1:
            diffs[1:] = vals[1:] - vals[:-1]
        S[r : lim * r + 1 : r] += diffs
    S = np.cumsum(S)
    ks = np.arange(1, M, dtype=np.float64)
    integral = float(np.sum(S[1:M] * np.log((ks + 1.0) / ks)))
    return (6.0 / (math.pi ** 2)) * integral, float(S[M])


def main():
    t0 = time.time()
    XMAX = 10_000_000
    spf, mu = sieve_spf_mu(XMAX)
    ok_id = check_dirichlet_identity(mu)
    print(f"[1a] Identidade mu(b')*1_{{gcd(b',K)=1}} = sum mu(b'/u): {ok_id}/{ok_id} EXATA!")

    C_mu_box = compute_C_diag_mu(2500)
    C_mu, S_tail = compute_C_diag_mu_integral(100_000)
    print(f"[1b] C_diag^(mu) (integral N=100,000) = {C_mu:.8f} (|S(10^5)|={abs(S_tail):.2e}; caixa direta N=2500: {C_mu_box:.6f}; Paper 1 v2: 0.440729)")

    # D^(mu)(x) para x = 10^4, 10^5, 10^6, 10^7 (corte estrito d < sqrt(n) e d <= sqrt(n))
    print("\n[1c] Convergencia de D^(mu)(x) / x no corte completo d < sqrt(n) (e d <= sqrt(n)):")
    L_lt = np.zeros(XMAX + 1, dtype=np.int32)
    sqrtM = int(math.isqrt(XMAX))
    for d in range(1, sqrtM + 1):
        md = int(mu[d])
        if md == 0:
            continue
        st = d * d + d
        if st <= XMAX:
            L_lt[st : XMAX + 1 : d] += md
    L_le = L_lt.copy()
    for d in range(1, sqrtM + 1):
        md = int(mu[d])
        if md != 0:
            L_le[d * d] += md

    for x in (10_000, 100_000, 1_000_000, 4_000_000, 10_000_000):
        d_lt = float(np.sum(L_lt[1 : x + 1].astype(np.float64) ** 2))
        d_le = float(np.sum(L_le[1 : x + 1].astype(np.float64) ** 2))
        print(f"  x={x:>10,} | D_lt/x = {d_lt/x:.6f} (diff={d_lt/x - C_mu:+.6f}, *sqrt(x)={(d_lt - C_mu*x)/math.sqrt(x):+.2f}) | D_le/x = {d_le/x:.6f}")

    # ------------------------------------------------------------------
    # [2] Equidistribuicao de w(E^(n)) no filtro parcial F*_{1, R} (dimensao 5/4)
    # ------------------------------------------------------------------
    print(f"\n[2] Equidistribuicao de w(E^(n)) no filtro parcial F*_{{1,R}} (X = {XMAX:,}, parede = {math.exp(math.sqrt(math.log(XMAX))):.1f}):")
    ns = np.arange(1, XMAX + 1, 8, dtype=np.int64)
    sqf_mask = (mu[ns] != 0) & (mu[ns + 2] != 0)
    ns = ns[sqf_mask]
    wE = -(mu[ns].astype(np.int32) * mu[ns + 2].astype(np.int32))  # classe 1 mod 8: (-2/n) = +1

    # Para cada n na lista, calcular o menor primo "proibido" de n (p != 1 mod 8) e de n+2 (q not in {1,3} mod 8)
    # Fazemos via crivo direto sobre os indices i = (n-1)//8!
    M_idx = (XMAX - 1) // 8 + 1
    first_bad = np.full(M_idx, XMAX + 10, dtype=np.int32)
    # Listar primos ate 220 (suficiente para testar R ate 211)
    ps_small = [p for p in range(3, 220) if spf[p] == p]
    for p in ps_small:
        inv8 = pow(8, -1, p)
        if p % 8 != 1:
            i0 = (-inv8) % p
            first_bad[i0::p] = np.minimum(first_bad[i0::p], p)
        if (p % 8) not in (1, 3):
            i2 = (-3 * inv8) % p
            first_bad[i2::p] = np.minimum(first_bad[i2::p], p)

    fb_ns = first_bad[(ns - 1) // 8]
    for R in (2, 5, 11, 23, 53, 101, 211):
        mask = fb_ns > R
        cnt = int(np.sum(mask))
        mw = float(np.mean(wE[mask]))
        fn = float(np.mean(wE[mask] == -1))
        dens_norm = cnt / (XMAX / (math.log(max(R, 3)) ** 1.25))
        print(f"  R={R:>3} (g={math.log(math.log(max(R,3)))/math.log(math.log(XMAX)):.2f}) | #F*_{{1,R}} = {cnt:>7,} (norm (log R)^(5/4)={dens_norm:.4f}) | "
              f"E[w(E)] = {mw:+.5f} (z={mw*math.sqrt(cnt):+.2f}) | %(w=-1) = {100*fn:.3f}%")

    print(f"\nTempo total: {time.time() - t0:.1f} s")


if __name__ == "__main__":
    main()
