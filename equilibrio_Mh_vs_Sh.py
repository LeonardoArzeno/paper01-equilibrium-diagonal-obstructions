# -*- coding: utf-8 -*-
"""
Costura Adelica — Experimento 2:
Compara S_h(x) contra o termo principal exato M_h(x) de prova_equilibrio.md
para todos os h = 1..123 em x = 10^6:

  M_h(x) = sum_{d,e >= 1, g = gcd(d,e) | 2h, T < x} lam(d)*lam(e)*(g / (d*e)) * (x - T),
  onde T = max(d^2, e^2 - 2h).

Tambem testa se o vies negativo medio de Soma_h S_h(x) (-11.779 em 10^6)
vem do termo principal M_h(x) (vies de Polya em sum lam(d)/d) ou do erro E_h = S_h - M_h.
"""
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'equilibrio_Mh_vs_Sh_saida.txt')

X = 1_000_000
H_MAX = 123
N_MAX = X + 2 * H_MAX
D_MAX = math.isqrt(N_MAX)  # 1000

t0 = time.time()

# 1. Crivo SPF e lambda
spf = np.arange(N_MAX + 1, dtype=np.int32)
lim = math.isqrt(N_MAX)
for i in range(2, lim + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

omega = np.zeros(N_MAX + 1, dtype=np.int8)
for n in range(2, N_MAX + 1):
    omega[n] = omega[n // spf[n]] + 1
lam = np.where((omega & 1) == 0, 1, -1).astype(np.int8)
lam[0] = 0

# 2. L(n) exato
L = np.zeros(N_MAX + 1, dtype=np.int64)
for d in range(1, lim + 1):
    start = d * (d + 1)
    if start <= N_MAX:
        L[start::d] += lam[d]

# 3. Pre-computa pares (d, e) agrupados por g = gcd(d, e) <= 2*H_MAX
ds = np.arange(1, D_MAX + 1, dtype=np.int32)
lam_d = lam[1:D_MAX + 1].astype(np.float64)
G = np.gcd(ds[:, None], ds[None, :])

# Peso base W(d,e) = lam(d)*lam(e) * g / (d*e)
# Para cada g <= 2*H_MAX, guardamos os indices (d, e) e o peso W
por_g = {}
for g in range(1, 2 * H_MAX + 1):
    ii, jj = np.nonzero(G == g)
    if len(ii) == 0:
        continue
    d_v = (ii + 1).astype(np.int64)
    e_v = (jj + 1).astype(np.int64)
    w_v = lam_d[ii] * lam_d[jj] * (g / (d_v * e_v))
    por_g[g] = (d_v * d_v, e_v * e_v, w_v)

t1 = time.time()

# 4. Calcula S_h(X), M_h(X) e E_h(X) = S_h(X) - M_h(X) para h = 1..123
Lx = L[1:X + 1]
Shs = np.zeros(H_MAX, dtype=np.float64)
Mhs = np.zeros(H_MAX, dtype=np.float64)

for h in range(1, H_MAX + 1):
    d2 = 2 * h
    Shs[h - 1] = float(np.dot(Lx, L[1 + d2:X + 1 + d2]))
    # divisores de 2h
    Mh = 0.0
    for g in range(1, d2 + 1):
        if d2 % g == 0 and g in por_g:
            d2_sq, e2_sq, w_v = por_g[g]
            T = np.maximum(d2_sq, e2_sq - d2)
            mask = T < X
            if np.any(mask):
                Mh += float(np.dot(w_v[mask], (X - T[mask])))
    Mhs[h - 1] = Mh

Ehs = Shs - Mhs
assert int(round(Shs[0])) == -39, f'Benchmark falhou: {Shs[0]}'

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz(f'Preparacao (X={X:,}, D_MAX={D_MAX}): {t1 - t0:.2f} s; total: {time.time() - t0:.2f} s')
diz(f'Benchmark S_1(10^6) = {int(round(Shs[0]))} (OK), M_1(10^6) = {Mhs[0]:+.2f}, E_1(10^6) = {Ehs[0]:+.2f}')
diz('')
diz(f'=== Decomposicao S_h = M_h + E_h nos 123 deslocamentos (x = {X:,}) ===')
diz(f'  Soma_h S_h(x) : {Shs.sum():+12.2f}   (media = {Shs.mean():+8.2f})')
diz(f'  Soma_h M_h(x) : {Mhs.sum():+12.2f}   (media = {Mhs.mean():+8.2f})')
diz(f'  Soma_h E_h(x) : {Ehs.sum():+12.2f}   (media = {Ehs.mean():+8.2f})')
diz(f'  Desvio padrao : std(S_h) = {Shs.std():.2f}, std(M_h) = {Mhs.std():.2f}, std(E_h) = {Ehs.std():.2f}')
diz(f'  Correlacao(S_h, M_h) = {np.corrcoef(Shs, Mhs)[0,1]:+.4f}')
diz(f'  Media |S_h| = {np.abs(Shs).mean():.2f},  Media |M_h| = {np.abs(Mhs).mean():.2f},  Media |E_h| = {np.abs(Ehs).mean():.2f}')
diz(f'  Sinal de M_h: {int(np.sum(Mhs < 0))}/123 negativos;  Sinal de E_h: {int(np.sum(Ehs < 0))}/123 negativos')
diz('')
diz('Primeiros 12 valores (h, 2h, S_h, M_h, E_h):')
for h in range(1, 13):
    diz(f'  h={h:3d} (2h={2*h:3d}): S_h={Shs[h-1]:+9.1f}   M_h={Mhs[h-1]:+9.2f}   E_h={Ehs[h-1]:+9.2f}')

with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
