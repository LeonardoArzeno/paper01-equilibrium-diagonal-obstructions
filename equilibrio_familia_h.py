# -*- coding: utf-8 -*-
"""
Costura Adelica — Experimento 1:
Familia de operadores de equilibrio S_h(x) = sum_{n=1}^x L(n) L(n + 2h)
para h = 1..123 (todas as distancias pares 2..246 de Polymath8b),
onde L(n) = sum_{d | n, d^2 < n} lambda(d).

Controles obrigatorios:
  1. L(p) == 1 para todo primo p;
  2. L(n) == 0 para todo n nao-quadrado com Omega(n) par;
  3. Benchmark exato de prova_equilibrio.md: S_1(10^6) == -39 e S_1(10^7) == 754.
"""
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'equilibrio_familia_h_saida.txt')
OUT_CSV = os.path.join(AQUI, 'equilibrio_familia_h_1e7.csv')

H_MAX = 123
X_MAX = 10_000_000
N_MAX = X_MAX + 2 * H_MAX

t0 = time.time()

# 1. Crivo de menor fator primo (SPF) para lambda(n) e primalidade
spf = np.arange(N_MAX + 1, dtype=np.int32)
lim = math.isqrt(N_MAX)
for i in range(2, lim + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

# Omega(n) e lambda(n) = (-1)^Omega(n)
omega = np.zeros(N_MAX + 1, dtype=np.int8)
for n in range(2, N_MAX + 1):
    omega[n] = omega[n // spf[n]] + 1
lam = np.where((omega & 1) == 0, 1, -1).astype(np.int8)
lam[0] = 0
is_prime = np.zeros(N_MAX + 1, dtype=bool)
is_prime[2:] = (spf[2:] == np.arange(2, N_MAX + 1, dtype=np.int32))

# 2. L(n) = sum_{d | n, d^2 < n} lam(d)
L = np.zeros(N_MAX + 1, dtype=np.int32)
for d in range(1, lim + 1):
    start = d * (d + 1)
    if start <= N_MAX:
        L[start::d] += lam[d]

t1 = time.time()

# 3. Controles algebricos exatos em [1, 10^5]
M_CHK = 100_000
assert np.all(L[is_prime] == 1), 'FALHA: L(p) != 1 para algum primo!'
ns = np.arange(1, M_CHK + 1)
sq = np.zeros(M_CHK + 1, dtype=bool)
r_chk = math.isqrt(M_CHK)
sq[np.arange(1, r_chk + 1) ** 2] = True
even_nonsq = ((omega[:M_CHK + 1] & 1) == 0) & (~sq)
even_nonsq[0] = False
assert np.all(L[:M_CHK + 1][even_nonsq] == 0), 'FALHA: L(n) != 0 para nao-quadrado com Omega par!'

# 4. Benchmarks exatos de prova_equilibrio.md
L64 = L.astype(np.int64)
S1_1e6 = int(np.dot(L64[1:1_000_001], L64[3:1_000_003]))
S1_1e7 = int(np.dot(L64[1:10_000_001], L64[3:10_000_003]))
assert S1_1e6 == -39, f'Benchmark S1(1e6) falhou: obtido {S1_1e6}, esperado -39'
assert S1_1e7 == 754, f'Benchmark S1(1e7) falhou: obtido {S1_1e7}, esperado 754'

# 5. Separacao por escala: x = 10^6 e x = 10^7, para h = 1..123
linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz(f'Preparacao (N_MAX={N_MAX}): {t1 - t0:.2f} s')
diz('Controles algebricos: L(p)=1 OK; L(n)=0 em Omega par nao-quadrado OK.')
diz(f'Benchmarks exatos de prova_equilibrio.md: S_1(10^6) = {S1_1e6} (OK), S_1(10^7) = {S1_1e7} (OK).')

# Estatisticas de L(n) em 10^7
p_idx = is_prime[1:X_MAX + 1]
L_slice = L[1:X_MAX + 1]
om_slice = omega[1:X_MAX + 1]
diz(f'\nDistribuicao de L(n) em [1, 10^7]:')
diz(f'  L(n) =  0 : {int(np.sum(L_slice == 0)):10d}')
diz(f'  L(n) = +1 : {int(np.sum(L_slice == 1)):10d}  (dos quais primos: {int(np.sum(p_idx))})')
diz(f'  L(n) = -2 : {int(np.sum(L_slice == -2)):10d}  (trios equilibrados etc.)')
diz(f'  outros    : {int(np.sum((L_slice != 0) & (L_slice != 1) & (L_slice != -2))):10d}')
diz(f'  max |L(n)|: {int(np.max(np.abs(L_slice)))}')
diz(f'  sum L(n)^2 / x : {float(np.dot(L64[1:X_MAX+1], L64[1:X_MAX+1])) / X_MAX:.6f}')

def mede_familia(X):
    rows = []
    Lx = L64[1:X + 1]
    Px = is_prime[1:X + 1]
    for h in range(1, H_MAX + 1):
        d = 2 * h
        Sh = int(np.dot(Lx, L64[1 + d:X + 1 + d]))
        Ph = int(np.sum(Px & is_prime[1 + d:X + 1 + d]))
        Rh = Sh - Ph
        rows.append((h, d, Sh, Ph, Rh, Sh / Ph, Sh / math.sqrt(X)))
    return rows

for X in (1_000_000, 10_000_000):
    rows = mede_familia(X)
    Shs = np.array([r[2] for r in rows], dtype=np.float64)
    Phs = np.array([r[3] for r in rows], dtype=np.float64)
    ratios = np.array([r[5] for r in rows], dtype=np.float64)
    m3 = np.array([r[0] % 3 == 0 for r in rows])

    diz(f'\n=== Familia S_h(x) para h = 1..123 em x = {X:,} ===')
    diz(f'  Soma_h P_h(x) (pares primos h<=123) : {int(Phs.sum()):12d}')
    diz(f'  Soma_h S_h(x) (equilibrio total)    : {int(Shs.sum()):12d}  (razao Soma S / Soma P = {Shs.sum()/Phs.sum():+.6f})')
    diz(f'  Soma_h |S_h(x)| / Soma_h P_h(x)     : {np.abs(Shs).sum()/Phs.sum():.6f}')
    diz(f'  max |S_h(x)| / P_h(x)               : {np.max(np.abs(ratios)):.6f}  (em h = {rows[int(np.argmax(np.abs(ratios)))][0]})')
    diz(f'  mediana |S_h(x)| / sqrt(x)          : {float(np.median(np.abs(Shs)/math.sqrt(X))):.4f}')
    diz(f'  max |S_h(x)| / sqrt(x)              : {float(np.max(np.abs(Shs)/math.sqrt(X))):.4f}')
    diz(f'  h multiplos de 3    (n={int(m3.sum()):2d}): media P_h = {Phs[m3].mean():10.1f}, media S_h = {Shs[m3].mean():+9.1f}, media |S_h|/P_h = {np.mean(np.abs(ratios[m3])):.5f}')
    diz(f'  h nao multiplos de 3(n={int((~m3).sum()):2d}): media P_h = {Phs[~m3].mean():10.1f}, media S_h = {Shs[~m3].mean():+9.1f}, media |S_h|/P_h = {np.mean(np.abs(ratios[~m3])):.5f}')
    diz(f'  Primeiros 10 valores (h, 2h, S_h, P_h, S_h/P_h, S_h/sqrt(x)):')
    for r in rows[:10]:
        diz(f'    h={r[0]:3d} (2h={r[1]:3d}): S_h={r[2]:+9d}  P_h={r[3]:8d}  S/P={r[5]:+.5f}  S/sqrt(x)={r[6]:+.3f}')

    if X == 10_000_000:
        with open(OUT_CSV, 'w', encoding='utf-8') as f:
            f.write('h,dist,S_h,P_h,R_h,S_over_P,S_over_sqrtX\n')
            for r in rows:
                f.write(f'{r[0]},{r[1]},{r[2]},{r[3]},{r[4]},{r[5]:.8f},{r[6]:.6f}\n')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
