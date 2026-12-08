/-
# Lei de Equilíbrio do Determinante para Δ = 2h arbitrário (30/11/2026)

Capítulo 2 de `costura_adelica/ARQUITETURA.md`.
Estende a estrutura exata de `GemeosEquilibrio.lean` (que trata Δ = 2) para qualquer deslocamento
`Δ : ℕ` (em particular `Δ = 2 * h` para `h ≥ 1`, incluindo a família `h = 1..123` de Polymath8b).

O QUE ESTE ARQUIVO PROVA (zero `sorry`, axiomas padrão):
  * `L_primo`, `metade_de_cima`, `soma_zero`, `L_zero_de_par`: propriedades exatas de `L n`.
  * `par_primo_entra_com_um`: `p` e `p + Δ` primos ⟹ `L p * L (p + Δ) = 1`.
  * `S_por_divisores`: contagem dupla exata `S_delta Δ x = ∑ d, ∑ e, λ(d)·λ(e)·conta Δ x d e`.
  * `conta_determinante`, `S_determinante`: `S_delta Δ x` é exatamente a soma de `λ(d)·λ(e)` sobre
    as soluções de `e·l − d·k = Δ` com `d < k`, `e < l`, `d·k ≤ x`.
  * `resto_limitado`: `|(conta Δ x d e : ℚ) - principal Δ x d e| ≤ 1` para todo `Δ ≥ 1`, `d, e > 0`.
  * `S_decomposta`: `(S_delta Δ x : ℚ) = M_delta Δ x + E_delta Δ x`.
  * `S_pares_primos_mais_resto`: `S_delta (2 * h) x = (P_h h x : ℤ) + R_h h x`.
  * `soma_familia_decomposta`, `soma_familia_primos`: decomposição exata da família `h = 1..H`
    (em particular `H = 123`, conectando o Capítulo 2 a `GemeosPelaEscala.lean`).

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/EquilibrioFamilia.lean
-/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace CosturaAdelica.EquilibrioFamilia

/-! ### 1. O peso `L(n)` e suas propriedades exatas -/

/-- `L n` = soma de `λ(d)` sobre os divisores `d ∣ n` com `d² < n`. -/
def L (n : ℕ) : ℤ := ∑ d ∈ n.divisors.filter (fun d => d * d < n), liouville d

theorem L_primo {p : ℕ} (hp : p.Prime) : L p = 1 := by
  unfold L
  rw [hp.divisors]
  have h2 := hp.two_le
  have hf : ({1, p} : Finset ℕ).filter (fun d => d * d < p) = {1} := by
    ext d
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, hlt⟩
      · exact h
      · subst h; exfalso; nlinarith
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  rw [hf, sum_singleton, liouville_apply_one]

theorem liouville_quadrado {k : ℕ} (hk : k ≠ 0) : liouville k * liouville k = 1 := by
  rw [liouville_apply hk, ← mul_pow]
  norm_num

theorem metade_de_cima {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => n < d * d), liouville d = liouville n * L n := by
  unfold L
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, _⟩, hlt⟩ := hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
    have hk0 : 0 < n / d := Nat.pos_of_ne_zero (by
      intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm)
    have hk : n / d < d := by
      by_contra hcon
      have := Nat.mul_le_mul_left d (Nat.le_of_not_lt hcon)
      omega
    calc n / d * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hk hk0
      _ = n := hmul
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, _⟩, hlt⟩ := hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
    have hk0 : 0 < n / d := Nat.pos_of_ne_zero (by
      intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm)
    have hk : d < n / d := by
      by_contra hcon
      have := Nat.mul_le_mul_left d (Nat.le_of_not_lt hcon)
      omega
    calc n = d * (n / d) := hmul.symm
      _ < n / d * (n / d) := Nat.mul_lt_mul_of_pos_right hk hk0
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hn
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hn
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, _⟩ := hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hk0 : n / d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hn hmul.symm
    have hq := liouville_quadrado hk0
    calc liouville d = liouville d * (liouville (n / d) * liouville (n / d)) := by rw [hq, mul_one]
      _ = liouville (d * (n / d)) * liouville (n / d) := by rw [liouville_apply_mul]; ring
      _ = liouville n * liouville (n / d) := by rw [hmul]

theorem soma_potencia_primo {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, liouville d = if Even k then 1 else 0 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have h : ∀ j, liouville (p ^ j) = (-1) ^ j := by
    intro j
    rw [liouville_apply (pow_ne_zero j hp.ne_zero), cardFactors_apply_prime_pow hp]
  simp only [Function.Embedding.coeFn_mk, h]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with hk | hk
    · have h1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      rw [if_pos hk, if_neg h1, hk.add_one.neg_one_pow]; norm_num
    · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      rw [if_neg h0, if_pos hk.add_one, hk.add_one.neg_one_pow]; norm_num

theorem soma_zero {n : ℕ} (hn : n ≠ 0) (hq : ¬ IsSquare n) :
    ∑ d ∈ n.divisors, liouville d = 0 := by
  have hmult : (liouville * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  have hval : ∀ m, (liouville * (zeta : ArithmeticFunction ℤ)) m = ∑ d ∈ m.divisors, liouville d :=
    fun m => coe_mul_zeta_apply
  obtain ⟨p, hp⟩ : ∃ p, Odd (n.factorization p) := by
    by_contra hcon
    apply hq
    refine ⟨n.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    have hev : Even (n.factorization p) := by
      by_contra h; exact hcon ⟨p, Nat.not_even_iff_odd.mp h⟩
    obtain ⟨r, hr⟩ := hev
    omega
  have hpsupp : p ∈ n.factorization.support := by
    rw [Finsupp.mem_support_iff]
    intro h0; rw [h0] at hp; exact absurd hp (by decide)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hpsupp)
  rw [← hval, IsMultiplicative.multiplicative_factorization _ hmult hn, Finsupp.prod]
  apply Finset.prod_eq_zero hpsupp
  rw [hval, soma_potencia_primo hpp, if_neg (Nat.not_even_iff_odd.mpr hp)]

/-- Para `n` não-quadrado com `λ(n) = 1` (número par de fatores primos), `L n = 0`. -/
theorem L_zero_de_par {n : ℕ} (hn : n ≠ 0) (hq : ¬ IsSquare n) (hpar : liouville n = 1) :
    L n = 0 := by
  have hpart : n.divisors =
      n.divisors.filter (fun d => d * d < n) ∪ n.divisors.filter (fun d => n < d * d) := by
    ext d
    simp only [mem_union, mem_filter]
    constructor
    · intro hd
      have hne : d * d ≠ n := fun h => hq ⟨d, h.symm⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨hd, h⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint (n.divisors.filter (fun d => d * d < n))
      (n.divisors.filter (fun d => n < d * d)) := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2; omega
  have htot := soma_zero hn hq
  rw [hpart, Finset.sum_union hdisj, metade_de_cima hn, hpar, one_mul] at htot
  unfold L at htot ⊢
  omega

/-- Todo par primo `(p, p + Δ)` entra com peso exato `1` em `S_delta Δ x`. -/
theorem par_primo_entra_com_um {p Δ : ℕ} (h1 : p.Prime) (h2 : (p + Δ).Prime) :
    L p * L (p + Δ) = 1 := by
  rw [L_primo h1, L_primo h2, one_mul]

/-! ### 2. Operador `S_delta Δ x` e equação do determinante `e·l − d·k = Δ` -/

/-- Operador de equilíbrio no deslocamento `Δ`: `S_delta Δ x = ∑_{n=1}^x L(n)·L(n + Δ)`. -/
def S_delta (Δ x : ℕ) : ℤ := ∑ n ∈ Icc 1 x, L n * L (n + Δ)

/-- `conta Δ x d e`: quantos `n ∈ [1, x]` têm `d ∣ n`, `d² < n`, `e ∣ n + Δ`, `e² < n + Δ`. -/
def conta (Δ x d e : ℕ) : ℕ :=
  #{n ∈ Icc 1 x | d ∣ n ∧ d * d < n ∧ e ∣ n + Δ ∧ e * e < n + Δ}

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

/-- **Contagem dupla exata (qualquer `Δ`)**: `S_delta Δ x = ∑ d, ∑ e, λ(d)·λ(e)·conta Δ x d e`. -/
theorem S_por_divisores (Δ x : ℕ) :
    S_delta Δ x = ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 (x + Δ),
      liouville d * liouville e * (conta Δ x d e : ℤ) := by
  unfold S_delta conta
  have h1 : ∀ n ∈ Icc 1 x, L n * L (n + Δ) =
      ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 (x + Δ),
        if d ∣ n ∧ d * d < n ∧ e ∣ n + Δ ∧ e * e < n + Δ then liouville d * liouville e
        else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    rw [L_como_indicador (n := n) (B := x) (by omega) hn.2,
      L_como_indicador (n := n + Δ) (B := x + Δ) (by omega) (by omega), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n ∧ d * d < n <;> by_cases he : e ∣ n + Δ ∧ e * e < n + Δ
    · rw [if_pos hd, if_pos he, if_pos ⟨hd.1, hd.2, he.1, he.2⟩]
    · rw [if_neg he, mul_zero, if_neg (fun h => he ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [if_neg hd, zero_mul, if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
    · rw [if_neg hd, zero_mul, if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Contagem pela equação do determinante `d·k + Δ = e·l`. -/
theorem conta_determinante {Δ x d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    conta Δ x d e = #{q ∈ Icc 1 x ×ˢ Icc 1 (x + Δ) |
      d * q.1 + Δ = e * q.2 ∧ d < q.1 ∧ e < q.2 ∧ d * q.1 ≤ x} := by
  unfold conta
  refine Finset.card_nbij' (fun n => (n / d, (n + Δ) / e)) (fun q => d * q.1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq, mem_product] at hn ⊢
    obtain ⟨⟨h1, hx⟩, hdn, hlt, hen, hlt2⟩ := hn
    have hk : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hl : e * ((n + Δ) / e) = n + Δ := Nat.mul_div_cancel' hen
    have hk1 : d < n / d := by
      by_contra hcon
      have := Nat.mul_le_mul_left d (Nat.le_of_not_lt hcon)
      omega
    have hl1 : e < (n + Δ) / e := by
      by_contra hcon
      have := Nat.mul_le_mul_left e (Nat.le_of_not_lt hcon)
      omega
    refine ⟨⟨⟨by omega, (Nat.div_le_self n d).trans hx⟩, by omega,
      (Nat.div_le_self (n + Δ) e).trans (by omega)⟩, by omega, hk1, hl1, by omega⟩
  · intro q hq
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq, mem_product] at hq ⊢
    obtain ⟨⟨⟨hk1, _⟩, _, _⟩, heq, hdk, hel, hx⟩ := hq
    have h1 : d * d < d * q.1 := Nat.mul_lt_mul_of_pos_left hdk hd
    have h2 : e * e < e * q.2 := Nat.mul_lt_mul_of_pos_left hel he
    have h3 : 0 < d * q.1 := Nat.mul_pos hd (by omega)
    refine ⟨⟨by omega, hx⟩, Dvd.intro _ rfl, h1, ?_, by omega⟩
    rw [heq]
    exact Dvd.intro _ rfl
  · intro n hn
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hn
    exact Nat.mul_div_cancel' hn.2.1
  · intro q hq
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq, mem_product] at hq
    obtain ⟨_, heq, _, _, _⟩ := hq
    refine Prod.ext ?_ ?_
    · exact Nat.mul_div_cancel_left q.1 hd
    · show (d * q.1 + Δ) / e = q.2
      rw [heq]
      exact Nat.mul_div_cancel_left q.2 he

/-- Soluções de `e·l − d·k = Δ` com `d < k`, `e < l`, `d·k ≤ x`. -/
def solucoes (Δ x : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {s ∈ (Icc 1 x ×ˢ Icc 1 (x + Δ)) ×ˢ (Icc 1 x ×ˢ Icc 1 (x + Δ)) |
    s.1.1 * s.2.1 + Δ = s.1.2 * s.2.2 ∧ s.1.1 < s.2.1 ∧ s.1.2 < s.2.2 ∧ s.1.1 * s.2.1 ≤ x}

/-- **Forma exata do determinante (qualquer `Δ`)**. -/
theorem S_determinante (Δ x : ℕ) :
    S_delta Δ x = ∑ s ∈ solucoes Δ x, liouville s.1.1 * liouville s.1.2 := by
  rw [S_por_divisores]
  unfold solucoes
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  rw [mem_Icc] at hd he
  rw [conta_determinante (by omega) (by omega), Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-! ### 3. Termo principal `M_delta`, erro `E_delta` e cota exata `|resto| ≤ 1` -/

/-- Limiar `T(Δ, d, e) = max(d², e² − Δ)`. -/
def limiar (Δ d e : ℕ) : ℕ := max (d * d) (e * e - Δ)

/-- Contribuição principal de um par `(d, e)` no deslocamento `Δ`. -/
def principal (Δ x d e : ℕ) : ℚ :=
  if Nat.gcd d e ∣ Δ ∧ limiar Δ d e ≤ x then
    (Nat.gcd d e : ℚ) * ((x : ℚ) - (limiar Δ d e : ℚ)) / ((d : ℚ) * (e : ℚ))
  else 0

theorem conta_zero_mdc {Δ x d e : ℕ} (hg : ¬ Nat.gcd d e ∣ Δ) : conta Δ x d e = 0 := by
  unfold conta
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n _ h
  apply hg
  have h1 : Nat.gcd d e ∣ n := (Nat.gcd_dvd_left d e).trans h.1
  have h2 : Nat.gcd d e ∣ n + Δ := (Nat.gcd_dvd_right d e).trans h.2.2.1
  exact (Nat.dvd_add_right h1).mp h2

theorem conta_zero_limiar {Δ x d e : ℕ} (hT : x ≤ limiar Δ d e) : conta Δ x d e = 0 := by
  unfold conta
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn h
  rw [mem_Icc] at hn
  unfold limiar at hT
  omega

theorem conta_eq_Ioc {Δ x d e : ℕ} (hd : 0 < d) :
    conta Δ x d e = #{n ∈ Ioc (limiar Δ d e) x | d ∣ n ∧ e ∣ n + Δ} := by
  unfold conta
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem_Ioc, limiar]
  constructor
  · rintro ⟨⟨_, hx⟩, hdn, hd2, hen, he2⟩
    exact ⟨⟨by omega, hx⟩, hdn, hen⟩
  · rintro ⟨⟨hT, hx⟩, hdn, hen⟩
    have hd1 : 1 ≤ d * d := by nlinarith
    exact ⟨⟨by omega, hx⟩, hdn, by omega, hen, by omega⟩

/-- **Cota exata do resto por par `(d, e)` (qualquer `Δ ≥ 1`)**: `|conta − principal| ≤ 1`. -/
theorem resto_limitado {Δ x d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    |(conta Δ x d e : ℚ) - principal Δ x d e| ≤ 1 := by
  unfold principal
  by_cases hg : Nat.gcd d e ∣ Δ
  swap
  · rw [conta_zero_mdc hg, if_neg (fun h => hg h.1)]
    simp
  by_cases hT : limiar Δ d e ≤ x
  swap
  · rw [conta_zero_limiar (by omega), if_neg (fun h => hT h.2)]
    simp
  rw [if_pos ⟨hg, hT⟩]
  -- Classe r: r ≡ 0 (mod d) e r + Δ ≡ 0 (mod e)
  have hcomp : 0 ≡ Δ * e - Δ [MOD Nat.gcd d e] := by
    rw [Nat.ModEq.comm, Nat.modEq_zero_iff_dvd]
    have h2 : Δ * e - Δ = Δ * (e - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h2]
    exact Dvd.dvd.mul_right hg _
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder' hcomp
  have hr2' : r + Δ ≡ 0 [MOD e] := by
    have h := hr2.add_right Δ
    have h2 : Δ * e - Δ + Δ = Δ * e := by
      have : Δ ≤ Δ * e := Nat.le_mul_of_pos_right Δ he
      omega
    rw [h2] at h
    exact h.trans ((Nat.modEq_zero_iff_dvd).mpr (Dvd.intro_left Δ rfl))
  have hm : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hset : {n ∈ Ioc (limiar Δ d e) x | d ∣ n ∧ e ∣ n + Δ} =
      {n ∈ Ioc (limiar Δ d e) x | n ≡ r [MOD Nat.lcm d e]} := by
    refine Finset.filter_congr fun n _ => ?_
    constructor
    · rintro ⟨hdn, hen⟩
      refine Nat.mod_lcm ?_ ?_
      · exact ((Nat.modEq_zero_iff_dvd).mpr hdn).trans hr1.symm
      · have h := ((Nat.modEq_zero_iff_dvd).mpr hen).trans hr2'.symm
        exact Nat.ModEq.add_right_cancel' Δ h
    · intro h
      constructor
      · have h1 := (h.of_dvd (Nat.dvd_lcm_left d e)).trans hr1
        exact (Nat.modEq_zero_iff_dvd).mp h1
      · have h1 := ((h.of_dvd (Nat.dvd_lcm_right d e)).add_right Δ).trans hr2'
        exact (Nat.modEq_zero_iff_dvd).mp h1
  rw [conta_eq_Ioc hd, hset]
  have hmQ : (0 : ℚ) < (Nat.lcm d e : ℚ) := by exact_mod_cast hm
  have hgm : (Nat.gcd d e : ℚ) * (Nat.lcm d e : ℚ) = (d : ℚ) * (e : ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hg0 : (0 : ℚ) < (Nat.gcd d e : ℚ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left e hd
  have hprin : (Nat.gcd d e : ℚ) * ((x : ℚ) - (limiar Δ d e : ℚ)) / ((d : ℚ) * (e : ℚ)) =
      ((x : ℚ) - (limiar Δ d e : ℚ)) / (Nat.lcm d e : ℚ) := by
    rw [← hgm]
    field_simp
  have hTQ : (limiar Δ d e : ℚ) ≤ (x : ℚ) := by exact_mod_cast hT
  have hAB : ((limiar Δ d e : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ) ≤
      ((x : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ) :=
    div_le_div_of_nonneg_right (by linarith) hmQ.le
  have hfl := Int.floor_le_floor hAB
  have hcard := Nat.Ioc_filter_modEq_card (limiar Δ d e) x hm r
  rw [max_eq_left (sub_nonneg.mpr hfl)] at hcard
  have hcardQ : (#{n ∈ Ioc (limiar Δ d e) x | n ≡ r [MOD Nat.lcm d e]} : ℚ) =
      (⌊((x : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ)⌋ : ℚ) -
        (⌊((limiar Δ d e : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ)⌋ : ℚ) := by
    have h' := congrArg (fun z : ℤ => (z : ℚ)) hcard
    simpa using h'
  rw [hcardQ, hprin]
  have hBA : ((x : ℚ) - (limiar Δ d e : ℚ)) / (Nat.lcm d e : ℚ) =
      ((x : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ) -
        ((limiar Δ d e : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ) := by ring
  rw [hBA]
  have h1 := Int.floor_le (((limiar Δ d e : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ))
  have h2 := Int.lt_floor_add_one (((limiar Δ d e : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ))
  have h3 := Int.floor_le (((x : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ))
  have h4 := Int.lt_floor_add_one (((x : ℚ) - (r : ℚ)) / (Nat.lcm d e : ℚ))
  rw [abs_le]
  constructor <;> linarith

/-- Termo principal `M_delta Δ x`. -/
def M_delta (Δ x : ℕ) : ℚ :=
  ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 (x + Δ),
    ((liouville d : ℤ) : ℚ) * ((liouville e : ℤ) : ℚ) * principal Δ x d e

/-- Termo de erro `E_delta Δ x`. -/
def E_delta (Δ x : ℕ) : ℚ :=
  ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 (x + Δ),
    ((liouville d : ℤ) : ℚ) * ((liouville e : ℤ) : ℚ) * ((conta Δ x d e : ℚ) - principal Δ x d e)

/-- **Decomposição exata (qualquer `Δ`)**: `S_delta Δ x = M_delta Δ x + E_delta Δ x`. -/
theorem S_decomposta (Δ x : ℕ) : (S_delta Δ x : ℚ) = M_delta Δ x + E_delta Δ x := by
  rw [S_por_divisores]
  unfold M_delta E_delta
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-! ### 4. Ponte com a família `h = 1..H` (`Δ = 2 * h`) e `GemeosPelaEscala` -/

/-- Pares primos `p ∈ [1, x]` a distância `2 * h`: `p` e `p + 2h` ambos primos. -/
def P_h (h x : ℕ) : ℕ := #{n ∈ Icc 1 x | n.Prime ∧ (n + 2 * h).Prime}

/-- Resto da soma de equilíbrio no deslocamento `2 * h` (pares não ambos primos). -/
def R_h (h x : ℕ) : ℤ :=
  ∑ n ∈ (Icc 1 x).filter (fun n => ¬ (n.Prime ∧ (n + 2 * h).Prime)), L n * L (n + 2 * h)

/-- **Separação exata pares primos + resto** em qualquer deslocamento `2 * h`. -/
theorem S_pares_primos_mais_resto (h x : ℕ) :
    S_delta (2 * h) x = (P_h h x : ℤ) + R_h h x := by
  unfold S_delta P_h R_h
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 x) (fun n => n.Prime ∧ (n + 2 * h).Prime)]
  congr 1
  have h1 : ∀ n ∈ (Icc 1 x).filter (fun n => n.Prime ∧ (n + 2 * h).Prime),
      L n * L (n + 2 * h) = 1 := by
    intro n hn
    rw [mem_filter] at hn
    exact par_primo_entra_com_um hn.2.1 hn.2.2
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Decomposição exata da família `h = 1..H`** (ex.: `H = 123` de Polymath8b):
    `∑ S_{2h}(x) = ∑ M_{2h}(x) + ∑ E_{2h}(x)`. -/
theorem soma_familia_decomposta (H x : ℕ) :
    ∑ h ∈ Icc 1 H, (S_delta (2 * h) x : ℚ) =
      (∑ h ∈ Icc 1 H, M_delta (2 * h) x) + (∑ h ∈ Icc 1 H, E_delta (2 * h) x) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => S_decomposta (2 * h) x

/-- **Pares primos da família `h = 1..H`**: `∑ S_{2h}(x) = ∑ P_h(x) + ∑ R_h(x)`. -/
theorem soma_familia_primos (H x : ℕ) :
    ∑ h ∈ Icc 1 H, S_delta (2 * h) x =
      (∑ h ∈ Icc 1 H, (P_h h x : ℤ)) + (∑ h ∈ Icc 1 H, R_h h x) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => S_pares_primos_mais_resto h x

end CosturaAdelica.EquilibrioFamilia

#print axioms CosturaAdelica.EquilibrioFamilia.L_zero_de_par
#print axioms CosturaAdelica.EquilibrioFamilia.S_determinante
#print axioms CosturaAdelica.EquilibrioFamilia.resto_limitado
#print axioms CosturaAdelica.EquilibrioFamilia.S_decomposta
#print axioms CosturaAdelica.EquilibrioFamilia.S_pares_primos_mais_resto
#print axioms CosturaAdelica.EquilibrioFamilia.soma_familia_decomposta
#print axioms CosturaAdelica.EquilibrioFamilia.soma_familia_primos
