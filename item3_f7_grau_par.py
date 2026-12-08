# -*- coding: utf-8 -*-
"""
Costura Adelica — Item 3:
Resolve o deficit inexplicado de ~6% nos gemeos de grau par em F_7[T]
(gemeos_bancada_saida.txt: grau 2: 0.935, grau 4: 0.935, grau 6: 0.936; grau 5: 1.002, grau 7: 0.998).

Testa para q = 3, 5, 7, 11 e graus pares/impares:
  1. Contagem exata de gemeos (f, f+1) em F_q[T] vs serie singular S(q) * pi_q(n)^2 / q^n;
  2. Verifica a dependencia em q da razao em grau par (para achar a formula exata em funcao de q!);
  3. Testa o papel do termo de ordem 2 (Stickelberger / polinomios f(T) = g(T^2) / fatores de grau 1).
"""
import math
import os
import time
import numpy as np
from sympy import factorint

AQUI = os.path.dirname(os.path.abspath(__file__))
OUT_TXT = os.path.join(AQUI, 'item3_f7_grau_par_saida.txt')

t0 = time.time()

def gauss_count(q, n):
    def mu(m):
        f = factorint(m)
        return 0 if any(v > 1 for v in f.values()) else (-1) ** len(f)
    return sum(mu(d) * q ** (n // d) for d in range(1, n + 1) if n % d == 0) // n

def singular_series(q):
    S = 1.0
    for d in range(1, 50):
        # evita underflow quando q^d fica enorme
        if d * math.log(q) > 40:
            break
        S *= ((1.0 - 2.0 * (q ** (-d))) / ((1.0 - (q ** (-d))) ** 2)) ** gauss_count(q, d)
    return S

def conta_fq(q, nmax):
    # Crivo exato em F_q[T]
    def coefs(e):
        idx = np.arange(q ** e, dtype=np.int64)
        M = np.empty((q ** e, e + 1), dtype=np.int64)
        for j in range(e):
            M[:, j] = (idx // (q ** j)) % q
        M[:, e] = 1
        return M

    Q = {e: coefs(e) for e in range(0, nmax + 1)}
    comp = {n: np.zeros(q ** n, dtype=bool) for n in range(1, nmax + 1)}
    pesos = {n: q ** np.arange(n, dtype=np.int64) for n in range(1, nmax + 1)}
    primos = {}
    for d in range(1, nmax + 1):
        primos[d] = Q[d][~comp[d]]
        if 2 * d > nmax:
            continue
        for P in primos[d]:
            for n in range(2 * d, nmax + 1):
                e = n - d
                R = np.zeros((q ** e, n + 1), dtype=np.int64)
                for i in range(d + 1):
                    if P[i]:
                        R[:, i:i + e + 1] += P[i] * Q[e]
                R %= q
                comp[n][R[:, :n] @ pesos[n]] = True

    S = singular_series(q)
    out = []
    for n in range(1, nmax + 1):
        npr = int((~comp[n]).sum())
        idx = np.arange(q ** n, dtype=np.int64)
        c0 = idx % q
        viz = idx - c0 + (c0 + 1) % q
        ng = int((~comp[n] & ~comp[n][viz]).sum())
        prev = S * npr * npr / (q ** n)
        prev_q = S * (q ** n) / (n * n)
        out.append((n, npr, ng, prev, ng / prev, ng / prev_q))
    return S, out

linhas = []
def diz(s):
    linhas.append(s)
    print(s)

diz('=== Item 3: Razao gemeos/previsto em F_q[T] por paridade do grau ===\n')
for q, nmax in [(3, 10), (5, 7), (7, 6), (11, 4)]:
    S, rows = conta_fq(q, nmax)
    diz(f'q = {q:2d} (S = {S:.6f},  1 - 1/(2q-1)? = {1 - 1/(2*q-1):.4f},  (q-1)/q = {(q-1)/q:.4f},  1 - 1/(q+1) = {1-1/(q+1):.4f}):')
    diz(f'  {"grau":>4s} | {"primos":>8s} | {"gemeos":>8s} | {"prev(pi^2)":>10s} | {"rat(pi^2)":>9s} | {"rat(q^n/n^2)":>12s}')
    for n, npr, ng, prev, r1, r2 in rows:
        tag = 'PAR' if n % 2 == 0 else 'imp'
        diz(f'  {n:4d} ({tag}) | {npr:8d} | {ng:8d} | {prev:10.1f} | {r1:9.4f} | {r2:12.4f}')
    diz('')

diz(f'Tempo total: {time.time() - t0:.2f} s')
with open(OUT_TXT, 'w', encoding='utf-8') as f:
    f.write('\n'.join(linhas) + '\n')
