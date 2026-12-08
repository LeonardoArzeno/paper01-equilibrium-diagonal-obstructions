# -*- coding: utf-8 -*-
"""
Costura Adelica — Teste real das 3 Vias Ineditas:
  Via 1: Familia bidimensional S_{alpha, beta}(x) = sum_{n<=x} L_alpha(n) * L_beta(n+2)
         (corte na raiz cubica alpha = 1/3 vs raiz quadrada beta = 1/2), em x = 10^5 e 10^6.
  Via 2: Teste algebrico da existencia de curva eliptica de 2-torcao cubica ciclica (FIMR)
         com discriminante suportado em n(n+2) para n = 6k - 1 (obstrucao de Kronecker-Weber).
  Via 3: Levantamento metapletico / corte conjunto L(m^2 - 1) = sum_{d | m^2-1, d < m} lam(d)
         para m = 6k <= X (X = 10^5 e 5*10^5): verifica a assimetria exata (PE = -2, PP = EP = EE = 0!)
         e o comportamento da soma sum_{m <= X} L(m^2 - 1) e sum L(m^2 - 1)^2.
"""
import math
import os
import time
from collections import Counter
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'teste_tres_vias_ineditas_saida.txt')

t0 = time.time()
linhas = []
def diz(s):
    linhas.append(s)
    print(s)

# ==============================================================================
# VIA 1: Familia bidimensional S_{alpha, beta}(x) em x = 10^6
# ==============================================================================
X1 = 1_000_000
N1 = X1 + 4
spf = np.arange(N1 + 1, dtype=np.int32)
for i in range(2, math.isqrt(N1) + 1):
    if spf[i] == i:
        spf[i * i::i] = np.minimum(spf[i * i::i], i)

om = np.zeros(N1 + 1, dtype=np.int8)
for n in range(2, N1 + 1):
    om[n] = om[n // spf[n]] + 1
lam = np.where((om & 1) == 0, 1, -1).astype(np.int8)
lam[0] = 0
is_prime = np.zeros(N1 + 1, dtype=bool)
is_prime[2:] = (spf[2:] == np.arange(2, N1 + 1, dtype=np.int32))

def build_L_alpha(X, alpha):
    N = X + 2
    L = np.zeros(N + 1, dtype=np.int32)
    dmax = int(N ** alpha) + 1
    for d in range(1, dmax + 1):
        # d < n^alpha  <=>  d^(1/alpha) < n
        thr = int(math.floor(d ** (1.0 / alpha))) + 1
        # menor multiplo de d >= thr
        start = ((thr + d - 1) // d) * d
        if start <= N:
            L[start::d] += lam[d]
    return L.astype(np.int64)

L_half = build_L_alpha(X1, 0.5)
L_third = build_L_alpha(X1, 1.0 / 3.0)
L_quarter = build_L_alpha(X1, 0.25)
L_45 = build_L_alpha(X1, 0.45)

# Controle: L_half deve reproduzir S_{1/2, 1/2}(10^6) == -39
assert int(np.dot(L_half[1:X1 + 1], L_half[3:X1 + 3])) == -39

diz('=== VIA 1: Familia bidimensional S_{alpha, beta}(x) = sum_{n<=x} L_alpha(n) * L_beta(n+2) ===')
pares_ab = [
    ('1/2, 1/2', L_half, L_half),
    ('1/3, 1/2', L_third, L_half),
    ('1/2, 1/3', L_half, L_third),
    ('1/3, 1/3', L_third, L_third),
    ('1/4, 1/2', L_quarter, L_half),
    ('0.45, 0.5', L_45, L_half),
]
for x in (100_000, 1_000_000):
    P1 = int(np.sum(is_prime[1:x + 1] & is_prime[3:x + 3]))
    diz(f'  x = {x:,} (gemeos P_1 = {P1}):')
    for nome, La, Lb in pares_ab:
        S = int(np.dot(La[1:x + 1], Lb[3:x + 3]))
        D_a = int(np.dot(La[1:x + 1], La[1:x + 1]))
        diz(f'    ({nome:9s}): S = {S:+10d}  (S/x = {S/x:+.6f}, S/P_1 = {S/P1:+.4f}, D_alpha/x = {D_a/x:.4f})')

# ==============================================================================
# VIA 2: Obstrucao de Kronecker-Weber para curva de 2-torcao cubica ciclica
# ==============================================================================
diz('\n=== VIA 2: Curva eliptica de 2-torcao cubica ciclica (FIMR) no par (6k-1, 6k+1) ===')
# Um discriminante de corpo cubico ciclico so e divisivel por p=3 e primos p = 1 mod 3.
# Verificamos quantos n = 6k-1 <= 10^5 tem TODOS os fatores primos (de expoente impar) em {3} U {p=1 mod 3}:
ok_kw = 0
tot_col = 0
for n in range(5, 100_000, 6):
    tot_col += 1
    # Todo n = 5 mod 6 satisfaz n = 2 mod 3, logo tem obrigatoriamente algum fator primo p = 2 mod 3 com expoente impar!
    m = n
    has_2mod3_odd = False
    while m > 1:
        p = int(spf[m])
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if p % 3 == 2 and (e % 2 == 1):
            has_2mod3_odd = True
            break
    if not has_2mod3_odd:
        ok_kw += 1
diz(f'  Colunas n = 6k - 1 <= 100,000 testadas: {tot_col:,}')
diz(f'  Colunas compativeis com condutor de corpo cubico ciclico (norma de Z[omega]): {ok_kw} de {tot_col:,} (0% — IMPOSSIVEL por mod 3!)')

# ==============================================================================
# VIA 3: Corte conjunto L(m^2 - 1) = sum_{d | m^2-1, d < m} lam(d)
# ==============================================================================
diz('\n=== VIA 3: Corte conjunto L(m^2 - 1) = sum_{d | m^2-1, d < m} lam(d) (m = 6k) ===')
# Como m-1 e m+1 sao coprimos para m par (m = 6k), os divisores de m^2 - 1 = (m-1)(m+1)
# sao produtos d = d1 * d2 com d1 | (m-1) e d2 | (m+1), e lam(d1*d2) = lam(d1)*lam(d2)!
# Isso permite calcular L(m^2 - 1) EXATO sem fatorar m^2 - 1 (apenas os divisores de m-1 e m+1 <= X3)!
X3 = 120_000  # m = 6, 12, ..., 120.000 (20.000 colunas)

def get_divs(n):
    divs = [1]
    m = n
    while m > 1:
        p = int(spf[m])
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                cur.append(d * pe)
            pe *= p
        divs = cur
    return divs

# Conferencia no topo Sc(X3) e soma total sobre m = 6k <= X3
r3 = math.isqrt(X3)
vals_topo = {'PP': Counter(), 'PE': Counter(), 'EP': Counter(), 'EE': Counter()}
sum_L = 0
sum_L2 = 0
n_cols = 0
sum_by_X = {}

for m in range(6, X3 + 1, 6):
    n_cols += 1
    d1s = get_divs(m - 1)
    d2s = get_divs(m + 1)
    # soma lam(d1)*lam(d2) para d1*d2 < m
    d2s.sort()
    s = 0
    for d1 in d1s:
        l1 = int(lam[d1])
        lim2 = (m - 1) // d1  # d1 * d2 <= m - 1  <=>  d1 * d2 < m
        for d2 in d2s:
            if d2 > lim2:
                break
            s += l1 * int(lam[d2])
    sum_L += s
    sum_L2 += s * s
    if m in (6000, 12000, 30000, 60000, 120000):
        sum_by_X[m] = (n_cols, sum_L, sum_L2)
    if m - 1 > r3 and (int(spf[m - 1]) ** 3 > X3) and (int(spf[m + 1]) ** 3 > X3):
        p1 = bool(is_prime[m - 1])
        p2 = bool(is_prime[m + 1])
        tp = {(True, True): 'PP', (True, False): 'PE', (False, True): 'EP', (False, False): 'EE'}[(p1, p2)]
        vals_topo[tp][s] += 1

diz(f'  1. Valores exatos de L(m^2 - 1) no topo Sc({X3:,}):')
for tp in ('PP', 'PE', 'EP', 'EE'):
    diz(f'     {tp}: {dict(sorted(vals_topo[tp].items()))}')

diz(f'  2. Somas sobre m = 6k <= M:')
diz(f'     {"M":>8s} | {"#col":>6s} | {"sum L(m^2-1)":>14s} | {"media L":>10s} | {"media L^2":>10s}')
for M_val, (nc, sL, sL2) in sum_by_X.items():
    diz(f'     {M_val:8,d} | {nc:6d} | {sL:+14d} | {sL/nc:+10.5f} | {sL2/nc:10.5f}')

diz(f'\nTempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
