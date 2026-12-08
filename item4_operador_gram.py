# -*- coding: utf-8 -*-
"""
Costura Adelica — Item 4:
Investiga o excesso inexplicado do operador de Gram em vazamento/operador_vetor.py
(razao ~1.18 para alpha = 1, chi4, mu contra ~1.07 aleatorio mesmo apos remover classes mod 1155).

Testes:
  1. Reproduz M=4e4, N=5e3 e inspeciona o MAIOR AUTOVETOR v2 de Gp (apos projetar fora mod 1155):
     ele e' correlacionado com os primos a in (20, 47], com n mod 13..47, ou com uma funcao lisa de n?
  2. Roda o teste de escala (M = 2e4, 4e4, 8e4, 1.6e5 com N = 2.5e3, 5e3, 1e4) para ver se 1.18 -> 1.00
     ou fica constante!
"""
import math
import os
import time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'item4_operador_gram_saida.txt')

t0 = time.time()

def powmod(b, e, m):
    r = np.ones_like(b)
    b = b % m
    while e:
        if e & 1:
            r = r * b % m
        b = b * b % m
        e >>= 1
    return r

def monta_operador(M, N, lam_cut=3.0, z=50):
    H = 2 * max(M, N) + 2
    spf = np.zeros(H + 1, dtype=np.int64)
    for p in range(2, int(H ** 0.5) + 1):
        if spf[p] == 0:
            blk = spf[p * p::p]
            blk[blk == 0] = p
    idx = np.arange(H + 1)
    spf[spf == 0] = idx[spf == 0]
    mu = np.zeros(H + 1, dtype=np.int64)
    mu[1] = 1
    for v in range(2, H + 1):
        p = spf[v]
        w = v // p
        mu[v] = 0 if w % p == 0 else -mu[w]
    ms = np.array([m for m in range(M + 1, 2 * M + 1) if m % 2 == 1 and spf[m] > z and mu[m] != 0], np.int64)
    ns = np.arange(N + 1, 2 * N + 1, dtype=np.int64)
    ns = ns[ns % 2 == 1]
    lo, hi = int(np.exp(lam_cut)), int(np.exp(2 * lam_cut))
    pr = np.array([p for p in range(max(lo, 3), hi + 1) if spf[p] == p and p <= z], np.int64)
    R, C, MM = [], [], []
    for a in pr:
        inv = powmod(ms % a, int(a) - 2, int(a))
        r = (-2 * inv) % a
        r2 = np.where(r % 2 == 1, r, r + a)
        n0 = ns[0] + ((r2 - ns[0]) % (2 * a))
        cnt = np.maximum(0, (ns[-1] - n0) // (2 * a) + 1)
        rep = np.repeat(np.arange(len(ms)), cnt)
        off = np.arange(cnt.sum()) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        nn = n0[rep] + 2 * a * off
        R.append((nn - ns[0]) // 2)
        C.append((ms[rep] * nn + 2) // a)
        MM.append(ms[rep])
    R, C, MM = np.concatenate(R), np.concatenate(C), np.concatenate(MM)
    _, C = np.unique(C, return_inverse=True)
    return R, C, MM, ms, ns, pr, mu, H

def analisa_autovetor(R, C, MM, ns, pr, al, nome):
    nr, nc = len(ns), int(C.max()) + 1
    K = sp.csr_matrix((al.astype(float), (R, C)), shape=(nr, nc))
    G = (K @ K.T).toarray()
    tr = float(np.trace(G))
    w1 = float(eigsh(G, k=1, which='LA', return_eigenvectors=False)[0])
    # Projeta fora mod 1155 = 3*5*7*11
    cl = ns % 1155
    P = np.zeros((nr, 1155))
    P[np.arange(nr), cl] = 1
    Pn = P / np.sqrt(np.maximum(P.sum(0), 1))
    Gp = G - Pn @ (Pn.T @ G) - (G @ Pn) @ Pn.T + Pn @ (Pn.T @ G @ Pn) @ Pn.T
    w2, V2 = eigsh(Gp, k=1, which='LA')
    v2 = V2[:, 0]
    # Testa fracao de energia de v2 em classes mod p para cada primo p de 13 a 53, e em grau da linha (n)
    deg = np.asarray(K.power(2).sum(axis=1)).ravel()
    corr_deg = abs(float(np.corrcoef(np.abs(v2), deg)[0, 1]))
    mods = []
    for p in (13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        clp = ns % p
        med = np.bincount(clp, v2, p) / np.maximum(np.bincount(clp, minlength=p), 1)
        frac = float(np.sum(med[clp] ** 2) / np.sum(v2 ** 2))
        mods.append((p, frac))
    top_mod = max(mods, key=lambda x: x[1])
    # Teste de concentracao de v2 (IPR = sum v2^4): se ~ 1/nr e' deslocalizado; se >> 1/nr e' localizado em poucos n!
    ipr = float(np.sum(v2 ** 4))
    max_v2 = float(np.max(v2 ** 2))
    # Tambem checa se v2 se concentra em n com fator primo grande comum ou em pares (n1, n2) com gcd grande
    top_idx = np.argsort(v2 ** 2)[-5:][::-1]
    top_ns = [int(ns[i]) for i in top_idx]
    return w1 * nr / tr, float(w2[0]) * nr / tr, top_mod, corr_deg, ipr * nr, max_v2, top_ns

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz('=== Item 4: Diagnostico do excesso ~1.18 no operador de Gram (vazamento/operador_vetor.py) ===\n')

# 1. Diagnostico detalhado em M=4e4, N=5e3
R, C, MM, ms, ns, pr, mu, H = monta_operador(40_000, 5_000)
diz(f'Base M=40000, N=5000: pr={pr.tolist()}, #ms={len(ms)}, #ns={len(ns)}, entradas={len(R)}, #q={int(C.max())+1}')
rng = np.random.default_rng(7)
pm = float(np.mean(mu[ms] == -1))
for al, nome in [
    (np.ones(len(MM)), 'alpha = 1'),
    (np.where(MM % 4 == 1, 1, -1), 'alpha = chi_4'),
    (mu[MM], 'alpha = mu'),
    (np.where(rng.random(H + 1) < pm, -1, 1)[MM], 'sorteado (mesma media)')
]:
    r1, r2, top_mod, corr_deg, ipr_n, max_v2, top_ns = analisa_autovetor(R, C, MM, ns, pr, al, nome)
    diz(f'  {nome:23s}: raw={r1:.3f}, sem_1155={r2:.3f}, top_mod=({top_mod[0]}:{top_mod[1]:.3f}), '
        f'corr(|v|,deg)={corr_deg:.3f}, IPR*N={ipr_n:.1f}, max(v^2)={max_v2:.3f}, top_n={top_ns}')

# 2. Teste de escala: dobrando M e mantendo N=4000, e dobrando ambos
diz('\n=== Teste de escala (alpha = mu vs sorteado, apos remover mod 1155) ===')
for M, N in [(20_000, 2_500), (40_000, 5_000), (80_000, 5_000), (160_000, 5_000)]:
    R, C, MM, ms, ns, pr, mu, H = monta_operador(M, N)
    rng = np.random.default_rng(7)
    pm = float(np.mean(mu[ms] == -1))
    r1_m, r2_m, tm_m, _, ipr_m, _, _ = analisa_autovetor(R, C, MM, ns, pr, mu[MM], 'mu')
    r1_s, r2_s, tm_s, _, ipr_s, _, _ = analisa_autovetor(R, C, MM, ns, pr, np.where(rng.random(H + 1) < pm, -1, 1)[MM], 'sort')
    diz(f'  M={M:7d}, N={N:5d} (#ms={len(ms):5d}, #ns={len(ns):4d}): '
        f'mu: raw={r1_m:.3f} sem1155={r2_m:.3f} (top_mod {tm_m[0]}:{tm_m[1]:.3f}, IPR*N={ipr_m:.1f}) | '
        f'sort: raw={r1_s:.3f} sem1155={r2_s:.3f} (IPR*N={ipr_s:.1f})')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
