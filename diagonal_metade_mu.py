# -*- coding: utf-8 -*-
"""
Costura Adelica — Item 5:
Analogo em mu(d) da Lei de Equilibrio: metade(v) = sum_{d | v, d^2 <= v} mu(d)
(de GemeosRegraDaLetra.lean).

Mede em x = 10^4 .. 10^7:
  1. Diagonal D_mu(x) = sum_{v=1}^x metade(v)^2 e sua constante C_diag^(mu);
  2. Formula analitica teorica:
       C_diag^(mu) = -(6/pi^2) * sum_{a,b >= 1, (a,b)=1} mu(a)*mu(b)/(psi(a)*psi(b)) * ln(max(a,b)),
     onde psi(k) = k * prod_{p | k} (1 + 1/p) (funcao psi de Dedekind);
  3. Ortogonalidade fora da diagonal S_{2h}^(mu)(x) = sum_{v=1}^x metade(v)*metade(v+2h) para h = 1..123;
  4. Correlacao cruzada entre metade(n) (com mu) e L(n) (com lambda) em [1, 10^7]!
"""
import math
import os
import time
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'diagonal_metade_mu_saida.txt')

t0 = time.time()
H_MAX = 123
X_MAX = 10_000_000
N_MAX = X_MAX + 2 * H_MAX
lim = math.isqrt(N_MAX)

# 1. Crivo SPF, mu(n), lambda(n), psi(n) (Dedekind)
spf = np.arange(N_MAX + 1, dtype=np.int32)
for i in range(2, lim + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

mu = np.zeros(N_MAX + 1, dtype=np.int8)
lam = np.zeros(N_MAX + 1, dtype=np.int8)
mu[1] = 1
lam[1] = 1
for n in range(2, N_MAX + 1):
    p = spf[n]
    m = n // p
    lam[n] = -lam[m]
    if m % p == 0:
        mu[n] = 0
    else:
        mu[n] = -mu[m]

is_prime = np.zeros(N_MAX + 1, dtype=bool)
is_prime[2:] = (spf[2:] == np.arange(2, N_MAX + 1, dtype=np.int32))

# 2. metade(v) = sum_{d | v, d^2 <= v} mu(d)  e  L(v) = sum_{d | v, d^2 < v} lam(d)
met = np.zeros(N_MAX + 1, dtype=np.int32)
L = np.zeros(N_MAX + 1, dtype=np.int32)
for d in range(1, lim + 1):
    if mu[d] != 0:
        met[d * d::d] += mu[d]
    start = d * (d + 1)
    if start <= N_MAX:
        L[start::d] += lam[d]

# Controles exatos de GemeosRegraDaLetra.lean:
assert np.all(met[is_prime] == 1), 'FALHA: metade(p) != 1!'
# Para livre de quadrados com mu(v) = 1 (omega par > 0), metade(v) == 0:
sqfree_even = (mu[:100_001] == 1)
sqfree_even[0] = False
sqfree_even[1] = False
assert np.all(met[:100_001][sqfree_even] == 0), 'FALHA: metade(v) != 0 em livre de quadrados par!'

met64 = met.astype(np.int64)
L64 = L.astype(np.int64)
D_mu_cum = np.cumsum(met64 * met64)

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz(f'Preparacao (N_MAX={N_MAX:,}): {time.time() - t0:.2f} s')
diz('Controles exatos: metade(p)=1 OK; metade(v)=0 em livre de quadrados par OK.\n')

diz('=== 1. Diagonal D_mu(x) = sum_{v<=x} metade(v)^2 ===')
diz(f'{"x":>12s}  {"D_mu(x)":>14s}  {"D_mu(x)/x":>12s}')
for e in (4, 5, 6, 7):
    for mult in ([1, 2, 5] if e < 7 else [1]):
        x = mult * (10 ** e)
        dx = int(D_mu_cum[x])
        diz(f'{x:12,d}  {dx:14,d}  {dx/x:12.6f}')

# Distribuicao de metade(v) em [1, 10^7]
ms = met[1:X_MAX + 1]
diz(f'\nDistribuicao de metade(v) em [1, 10^7]:')
for val in (-2, -1, 0, 1, 2):
    diz(f'  metade(v) = {val:+2d} : {int(np.sum(ms == val)):10d}')
diz(f'  max |metade(v)|: {int(np.max(np.abs(ms)))}')

# Correlacao entre metade(n) e L(n)
dot_mL = float(np.dot(met64[1:X_MAX + 1], L64[1:X_MAX + 1]))
D_L = float(np.dot(L64[1:X_MAX + 1], L64[1:X_MAX + 1]))
D_m = float(D_mu_cum[X_MAX])
diz(f'\nCorrelacao entre metade(n) e L(n) em [1, 10^7]:')
diz(f'  (1/x) sum metade(n)*L(n) = {dot_mL / X_MAX:.6f}')
diz(f'  corr(metade, L)          = {dot_mL / math.sqrt(D_m * D_L):.6f}')
diz(f'  (1/x) sum (L(n) - metade(n))^2 = {(D_L + D_m - 2*dot_mL)/X_MAX:.6f}')

# 3. Formula analitica teorica C_diag^(mu) com psi(k) de Dedekind
diz('\n=== 2. Formula analitica C_diag^(mu)(M) = -(6/pi^2) sum_{a,b<=M, (a,b)=1} mu(a)mu(b)/(psi(a)psi(b)) ln(max(a,b)) ===')
M_MAX = 2000
psi = np.arange(M_MAX + 1, dtype=np.float64)
for p in range(2, M_MAX + 1):
    if is_prime[p]:
        psi[p::p] *= (1.0 + 1.0 / p)

c6 = 6.0 / (math.pi ** 2)
for M in (50, 100, 200, 500, 1000, 2000):
    a = np.arange(1, M + 1, dtype=np.int64)
    fa = mu[1:M + 1].astype(np.float64) / psi[1:M + 1]
    cop = (np.gcd(a[:, None], a[None, :]) == 1)
    val = (fa[:, None] * fa[None, :]) * np.log(np.maximum(a[:, None], a[None, :]))
    C_M = -c6 * float(np.sum(val[cop]))
    S0 = float(np.sum((fa[:, None] * fa[None, :])[cop]))
    diz(f'  M = {M:5d}: C_diag^(mu)(M) = {C_M:+.6f},   S0_psi(M) = {S0:+.6f}')

# 4. Ortogonalidade fora da diagonal S_{2h}^(mu)(x) para h = 1..123 em x = 10^6 e 10^7
for X in (1_000_000, 10_000_000):
    mx = met64[1:X + 1]
    Px = is_prime[1:X + 1]
    Shs = np.zeros(H_MAX, dtype=np.float64)
    Phs = np.zeros(H_MAX, dtype=np.float64)
    for h in range(1, H_MAX + 1):
        d = 2 * h
        Shs[h - 1] = float(np.dot(mx, met64[1 + d:X + 1 + d]))
        Phs[h - 1] = float(np.sum(Px & is_prime[1 + d:X + 1 + d]))
    diz(f'\n=== 3. Familia fora da diagonal S_{{2h}}^(mu)(x) (h = 1..123) em x = {X:,} ===')
    diz(f'  Soma_h P_h(x)                 : {int(Phs.sum()):12d}')
    diz(f'  Soma_h S_{{2h}}^(mu)(x)         : {int(Shs.sum()):+12d}  (razao Soma S / Soma P = {Shs.sum()/Phs.sum():+.6f})')
    diz(f'  Soma_h |S_{{2h}}^(mu)| / Soma P : {np.abs(Shs).sum()/Phs.sum():.6f}')
    diz(f'  mediana |S| / sqrt(x)         : {float(np.median(np.abs(Shs))/math.sqrt(X)):.4f}')
    diz(f'  max |S| / sqrt(x)             : {float(np.max(np.abs(Shs))/math.sqrt(X)):.4f}')
    diz('  Primeiros 6 valores (h, S_2h^(mu), P_h, S/P):')
    for h in range(1, 7):
        diz(f'    h={h:2d} (2h={2*h:2d}): S={int(Shs[h-1]):+9d}  P={int(Phs[h-1]):8d}  S/P={Shs[h-1]/Phs[h-1]:+.5f}')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
