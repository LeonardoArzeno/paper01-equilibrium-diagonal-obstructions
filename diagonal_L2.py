# -*- coding: utf-8 -*-
"""
Costura Adelica — Experimento 3:
A diagonal D(x) = sum_{n=1}^x L(n)^2 e sua constante analitica C_diag.

Analise exata:
  D(x) = sum_{d,e <= sqrt(x)} lam(d) lam(e) * (floor(x/lcm(d,e)) - floor(max(d^2,e^2)/lcm(d,e)))
  D_M(x) = sum_{d,e <= sqrt(x)} lam(d) lam(e) * (x - max(d^2, e^2)) / lcm(d, e)
  Escrevendo d = g*a, e = g*b com gcd(a,b) = 1:
    lam(d)*lam(e) = lam(a)*lam(b)   (pois lam(g)^2 = 1!)
  Logo o termo principal de D(x)/x envolve:
    C_diag(M) = - sum_{a,b <= M, gcd(a,b)=1} lam(a)*lam(b)/(a*b) * ln(max(a,b))
  (alem de eventual contribuicao da parte fracionaria {x/lcm} - {max/lcm}!).

Medimos D(x)/x de 10^3 a 10^7, comparamos com D_M(x)/x, com o erro da parte fracionaria,
e com C_diag(M).
"""
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'diagonal_L2_saida.txt')

X_MAX = 10_000_000
t0 = time.time()

# 1. Crivo SPF e lambda ate X_MAX
spf = np.arange(X_MAX + 1, dtype=np.int32)
lim = math.isqrt(X_MAX)
for i in range(2, lim + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

omega = np.zeros(X_MAX + 1, dtype=np.int8)
for n in range(2, X_MAX + 1):
    omega[n] = omega[n // spf[n]] + 1
lam = np.where((omega & 1) == 0, 1, -1).astype(np.int8)
lam[0] = 0

# 2. L(n) exato ate X_MAX
L = np.zeros(X_MAX + 1, dtype=np.int32)
for d in range(1, lim + 1):
    start = d * (d + 1)
    if start <= X_MAX:
        L[start::d] += lam[d]

L2_cum = np.cumsum(L.astype(np.int64) ** 2)

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz(f'=== 1. Evolucao de D(x)/x = (1/x) sum_{{n<=x}} L(n)^2 ===')
diz(f'{"x":>12s}  {"D(x)":>14s}  {"D(x)/x":>12s}  {"D(x)/(x ln x)":>14s}')
for e in [3, 4, 5, 6, 7]:
    for mult in ([1, 2, 5] if e < 7 else [1]):
        x = mult * (10 ** e)
        dx = int(L2_cum[x])
        diz(f'{x:12,d}  {dx:14,d}  {dx/x:12.6f}  {dx/(x*math.log(x)):14.6f}')

# 3. Comparar D(x)/x com D_M(x)/x e parte fracionaria em x = 10^4, 10^5, 10^6
diz(f'\n=== 2. Decomposicao exata D(x) = D_M(x) + D_frac(x) ===')
for x in (10_000, 100_000, 1_000_000):
    R = math.isqrt(x)
    ds = np.arange(1, R + 1, dtype=np.int64)
    ld = lam[1:R + 1].astype(np.float64)
    G = np.gcd(ds[:, None], ds[None, :])
    lcm_mat = (ds[:, None] * ds[None, :]) // G
    T = np.maximum(ds[:, None] ** 2, ds[None, :] ** 2)
    W = ld[:, None] * ld[None, :]
    # Exato: floor(x/lcm) - floor(T/lcm)
    exact_cnt = (x // lcm_mat) - (T // lcm_mat)
    D_ex = int(np.sum(W * exact_cnt))
    assert D_ex == int(L2_cum[x]), f'Divergencia em x={x}: {D_ex} vs {L2_cum[x]}'
    DM = float(np.sum(W * ((x - T) / lcm_mat)))
    D_frac = D_ex - DM
    diz(f'  x = {x:9,d}: D(x)/x = {D_ex/x:.6f},  D_M(x)/x = {DM/x:.6f},  D_frac(x)/x = {D_frac/x:+.6f}')

# 4. Avaliar a serie C_diag(M) = - sum_{a,b <= M, gcd(a,b)=1} lam(a)*lam(b)/(a*b) * ln(max(a,b))
diz(f'\n=== 3. Serie C_diag(M) = - sum_{{a,b<=M, (a,b)=1}} lam(a)lam(b)/(ab) * ln(max(a,b)) ===')
for M in (50, 100, 200, 500, 1000, 2000):
    a = np.arange(1, M + 1, dtype=np.int64)
    la = lam[1:M + 1].astype(np.float64)
    cop = (np.gcd(a[:, None], a[None, :]) == 1)
    val = (la[:, None] * la[None, :]) / (a[:, None] * a[None, :]) * np.log(np.maximum(a[:, None], a[None, :]))
    C_M = -float(np.sum(val[cop]))
    # Tambem checar a soma sem ln: sum lam(a)lam(b)/(ab)
    S0 = float(np.sum(((la[:, None] * la[None, :]) / (a[:, None] * a[None, :]))[cop]))
    diz(f'  M = {M:5d}: C_diag(M) = {C_M:+.6f},   S0(M) = {S0:+.6f}')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
