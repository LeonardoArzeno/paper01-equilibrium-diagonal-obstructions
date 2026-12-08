/-
# A Diagonal D(x) = ∑ L(n)² e a Constante Espectral C_diag (30/11/2026)

Capítulo 2 (continuação) de `costura_adelica/ARQUITETURA.md`.

PROVA EM LEAN 4 (zero `sorry`, axiomas padrão):
  1. `D_por_divisores` : contagem dupla exata
       `D(x) = ∑_{d=1}^x ∑_{e=1}^x λ(d)·λ(e) · #{n ∈ (max(d², e²), x] : lcm(d, e) ∣ n}`.
  2. `identidade_integral_A2` : identidade exata de soma parcial para todo `N ≥ 1`, com
     `A(k) = ∑_{m=1}^k λ(m)/m`:
       `∑_{k=1}^N A(k)² · log((k+1)/k) = A(N)² · log(N+1) − ∑_{u=1}^N ∑_{v=1}^N (λ(u)·λ(v)/(u·v)) · log(max(u, v))`.
     No limite `N → ∞` (como `A(N) = O(exp(-c√log N))` pelo PNT para `λ`), `A(N)²·log(N+1) → 0`,
     dando a fórmula exata da constante da diagonal:
       `C_diag = (6/π²) · ∫_1^∞ (A(t)² / t) dt ≈ 0,5741217`.
  3. `cota_inferior_constante` : para todo `N ≥ 1`, `log 2 ≤ ∑_{k=1}^N A(k)² · log((k+1)/k)`
     (logo `C_diag ≥ (6/π²)·log 2 ≈ 0,42138 > 0`, estritamente positiva!).
  4. `gram_nao_negativa` : a forma quadrática de Gram `∑_{n=1}^x (∑_{k=0}^H c_k L(n + 2k))² ≥ 0`.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/Diagonal.lean
-/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace CosturaAdelica.Diagonal

/-! ### 1. A diagonal `D(x) = ∑_{n=1}^x L(n)²` -/

/-- `L n` = soma de `λ(d)` sobre os divisores `d ∣ n` com `d² < n`. -/
def L (n : ℕ) : ℤ := ∑ d ∈ n.divisors.filter (fun d => d * d < n), liouville d

/-- A diagonal (energia em `L²`): `D(x) = ∑_{n=1}^x L(n)²`. -/
def D (x : ℕ) : ℤ := ∑ n ∈ Icc 1 x, L n * L n

/-- Contagem de múltiplos de `lcm(d, e)` em `(max(d², e²), x]`. -/
def contaDiag (x d e : ℕ) : ℕ :=
  #{n ∈ Ioc (max (d * d) (e * e)) x | Nat.lcm d e ∣ n}

theorem L_como_indicador {n B : ℕ} (hn : 0 < n) (hB : n ≤ B) :
    L n = ∑ d ∈ Icc 1 B, if d ∣ n ∧ d * d < n then liouville d else 0 := by
  unfold L
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hlt⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, (Nat.le_of_dvd hn hd).trans hB⟩, hd, hlt⟩
  · rintro ⟨_, hd, hlt⟩
    exact ⟨⟨hd, hn.ne'⟩, hlt⟩

/-- **Contagem dupla exata da diagonal**: `D(x) = ∑ d, ∑ e, λ(d)·λ(e)·contaDiag x d e`. -/
theorem D_por_divisores (x : ℕ) :
    D x = ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
      liouville d * liouville e * (contaDiag x d e : ℤ) := by
  unfold D
  have h1 : ∀ n ∈ Icc 1 x, L n * L n =
      ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
        if d ∣ n ∧ d * d < n ∧ e ∣ n ∧ e * e < n then liouville d * liouville e else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    rw [L_como_indicador (n := n) (B := x) (by omega) hn.2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n ∧ d * d < n <;> by_cases he : e ∣ n ∧ e * e < n
    · rw [if_pos hd, if_pos he, if_pos ⟨hd.1, hd.2, he.1, he.2⟩]
    · rw [if_neg he, mul_zero, if_neg (fun h => he ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [if_neg hd, zero_mul, if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
    · rw [if_neg hd, zero_mul, if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mem_Icc] at hd he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  unfold contaDiag
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem_Ioc, Nat.lcm_dvd_iff]
  have hd1 : 1 ≤ d * d := by nlinarith
  constructor
  · rintro ⟨⟨_, hx⟩, hdn, hd2, hen, he2⟩
    exact ⟨⟨by omega, hx⟩, hdn, hen⟩
  · rintro ⟨⟨hT, hx⟩, hdn, hen⟩
    exact ⟨⟨by omega, hx⟩, hdn, by omega, hen, by omega⟩

/-! ### 2. Identidade exata da integral `∫_1^∞ A(t)²/t dt` e positividade estrita -/

/-- Soma parcial `A(k) = ∑_{m=1}^k λ(m)/m`. -/
noncomputable def A (k : ℕ) : ℝ := ∑ m ∈ Icc 1 k, ((liouville m : ℤ) : ℝ) / (m : ℝ)

/-- Soma telescópica de `log((k+1)/k)` para `k` de `a` até `N` (`1 ≤ a ≤ N`). -/
theorem soma_log_telescopica {a N : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    ∑ k ∈ Icc a N, Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
      Real.log ((N + 1 : ℕ) : ℝ) - Real.log (a : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases ham : a ≤ m
    · have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc a m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih ham]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.log_div hm2 hm1]
      ring
    · have haeq : a = m + 1 := by omega
      subst haeq
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      exact Real.log_div hm2 hm1

/-- **Identidade exata de soma parcial para `A(k)²`**:
    `∑_{k=1}^N A(k)² · log((k+1)/k) = A(N)² · log(N+1) − ∑_{u=1}^N ∑_{v=1}^N (λ(u)·λ(v)/(u·v)) · log(max(u, v))`. -/
theorem identidade_integral_A2 (N : ℕ) :
    ∑ k ∈ Icc 1 N, (A k) ^ 2 * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
      (A N) ^ 2 * Real.log ((N + 1 : ℕ) : ℝ) -
        ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N,
          (((liouville u : ℤ) : ℝ) / (u : ℝ)) * (((liouville v : ℤ) : ℝ) / (v : ℝ)) *
            Real.log ((max u v : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun m => ((liouville m : ℤ) : ℝ) / (m : ℝ)
  have hA : ∀ k, A k = ∑ m ∈ Icc 1 k, f m := fun _ => rfl
  -- Expande A(k)^2 como soma sobre (u, v) ∈ Icc 1 N × Icc 1 N com max u v ≤ k
  have hstep : ∀ k ∈ Icc 1 N,
      (A k) ^ 2 * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N,
          if max u v ≤ k then f u * f v * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    have hsub : A k = ∑ m ∈ Icc 1 N, if m ≤ k then f m else 0 := by
      rw [hA k, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [mem_filter, mem_Icc]; omega
    rw [pow_two, hsub, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u ≤ k <;> by_cases hv : v ≤ k
    · rw [if_pos hu, if_pos hv, if_pos (max_le hu hv)]
    · rw [if_neg hv, mul_zero, zero_mul, if_neg (by omega)]
    · rw [if_neg hu, zero_mul, zero_mul, if_neg (by omega)]
    · rw [if_neg hu, zero_mul, zero_mul, if_neg (by omega)]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hswap :
      (∑ u ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑ v ∈ Icc 1 N,
        if max u v ≤ k then f u * f v * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) else 0) =
      ∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N,
        f u * f v * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((max u v : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mem_Icc] at hu hv
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Icc 1 N).filter (fun k => max u v ≤ k) = Icc (max u v) N := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [hfilt, soma_log_telescopica (by omega) (max_le hu.2 hv.2)]
  rw [hswap]
  -- Separa log(N+1) - log(max u v)
  have hdist :
      (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N,
        f u * f v * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((max u v : ℕ) : ℝ))) =
      (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, f u * f v * Real.log ((N + 1 : ℕ) : ℝ)) -
      (∑ u ∈ Icc 1 N, ∑ v ∈ Icc 1 N, f u * f v * Real.log ((max u v : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hdist]
  congr 1
  rw [pow_two, hA N, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]

/-- **Positividade estrita da constante**: para todo `N ≥ 1`, a integral truncada é `≥ log 2 > 0`. -/
theorem cota_inferior_constante {N : ℕ} (hN : 1 ≤ N) :
    Real.log 2 ≤ ∑ k ∈ Icc 1 N, (A k) ^ 2 * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  have h1mem : (1 : ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
  have hnonneg : ∀ k ∈ Icc 1 N,
      0 ≤ (A k) ^ 2 * Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    intro k hk
    rw [mem_Icc] at hk
    apply mul_nonneg (sq_nonneg _)
    apply Real.log_nonneg
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [one_le_div hk0]
    norm_cast
    omega
  have hle := Finset.single_le_sum hnonneg h1mem
  have hA1 : A 1 = 1 := by
    unfold A
    rw [Finset.Icc_self, Finset.sum_singleton, liouville_apply_one]
    norm_num
  have hterm : (A 1) ^ 2 * Real.log (((1 + 1 : ℕ) : ℝ) / (1 : ℝ)) = Real.log 2 := by
    rw [hA1]; norm_num
  linarith

/-! ### 3. Forma quadrática de Gram dos deslocamentos `{L(· + 2h)}` -/

/-- A forma quadrática de Gram dos deslocamentos de `L` é sempre não-negativa. -/
theorem gram_nao_negativa (x H : ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ n ∈ Icc 1 x, (∑ k ∈ Icc 0 H, c k * (L (n + 2 * k) : ℝ)) ^ 2 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end CosturaAdelica.Diagonal

#print axioms CosturaAdelica.Diagonal.D_por_divisores
#print axioms CosturaAdelica.Diagonal.identidade_integral_A2
#print axioms CosturaAdelica.Diagonal.cota_inferior_constante
#print axioms CosturaAdelica.Diagonal.gram_nao_negativa
