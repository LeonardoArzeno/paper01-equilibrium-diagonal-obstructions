/-
# Teorema de Aniquilação de Paridade no Corte Conjunto L(m² - 1) (30/11/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) dos resultados exatos da Via 3
(`teste_tres_vias_ineditas.py`):

  1. `nao_quadrado_m2_sub_1` : para todo `m ≥ 2`, `m² - 1` não é quadrado perfeito.
  2. `L_meio_par_eq_zero` : para todo `N ≥ 2` não-quadrado com `λ(N) = 1`,
       `L_meio(N) = ∑_{d ∣ N, d² < N} λ(d) = 0` identicamente.
  3. `L_meio_m2_sub_1_par` : para todo `m ≥ 2`, se `λ(m² - 1) = 1`, então `L_meio(m² - 1) = 0`
     (aniquila simultaneamente `PP`, `EE` e toda a classe de mesma paridade).
  4. `L_meio_PP` : se `m - 1` e `m + 1` são primos, `L_meio(m² - 1) = 0`.
  5. `L_meio_PE` : se `m - 1 = p` (primo) e `m + 1 = q₁·q₂` (`q₁ < q₂` primos),
     então `L_meio(m² - 1) = -2`.
  6. `L_meio_EP` : se `m - 1 = p₁·p₂` (`p₁ < p₂` primos) e `m + 1 = q` (primo),
     então `L_meio(m² - 1) = 0`.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/CorteConjunto.lean
-/
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace CosturaAdelica.CorteConjunto

/-- Soma truncada na raiz quadrada: `L_meio(N) = ∑_{d ∣ N, d² < N} λ(d)`. -/
def L_meio (N : ℕ) : ℤ :=
  ∑ d ∈ N.divisors.filter (fun d => d * d < N), liouville d

/-- Identidade em `ℕ`: para `m ≥ 1`, `m² - 1 = (m - 1) * (m + 1)`. -/
private lemma m2_sub_1_eq_mul {m : ℕ} (hm : 1 ≤ m) : m ^ 2 - 1 = (m - 1) * (m + 1) := by
  rcases m with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have : (k + 1) ^ 2 = k * (k + 1 + 1) + 1 := by ring
    omega

/-- Desigualdade em `ℕ`: para `m ≥ 2`, `(m - 1)² < m² - 1`. -/
private lemma m_sub_1_sq_lt {m : ℕ} (hm : 2 ≤ m) : (m - 1) * (m - 1) < m ^ 2 - 1 := by
  rw [m2_sub_1_eq_mul (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- **Lema 1:** Para todo `m ≥ 2`, `m² - 1` nunca é quadrado perfeito. -/
theorem nao_quadrado_m2_sub_1 {m : ℕ} (hm : 2 ≤ m) : ¬ IsSquare (m ^ 2 - 1) := by
  rintro ⟨k, hk⟩
  have h1 : k * k = m ^ 2 - 1 := hk.symm
  have hlt : k < m := by
    by_contra hge
    have hle_m : m ≤ k := Nat.le_of_not_lt hge
    have hkm : m * m ≤ k * k := Nat.mul_le_mul hle_m hle_m
    have hm2 : m * m = m ^ 2 := by ring
    have : 1 ≤ m ^ 2 := by nlinarith
    omega
  have hle : k ≤ m - 1 := by omega
  have hsq : k * k ≤ (m - 1) * (m - 1) := Nat.mul_le_mul hle hle
  have hstrict := m_sub_1_sq_lt hm
  omega

/-- Valor de `λ` em primo: `liouville p = -1`. -/
lemma liouville_primo {p : ℕ} (hp : Nat.Prime p) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

/-- `λ(k)² = 1` para `k ≠ 0`. -/
lemma liouville_sq_eq_one {k : ℕ} (hk : k ≠ 0) : liouville k * liouville k = 1 := by
  rw [liouville_apply hk, ← mul_pow]
  norm_num

/-- Soma de `λ` sobre divisores de `p^k`. -/
lemma sum_liouville_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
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

/-- Soma completa de `λ(d)` sobre todos os divisores de um não-quadrado é `0`. -/
lemma sum_liouville_divisors_eq_zero {N : ℕ} (hN : N ≠ 0) (hnsq : ¬ IsSquare N) :
    ∑ d ∈ N.divisors, (liouville d : ℤ) = 0 := by
  have hmult : (liouville * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  have hval : ∀ m, (liouville * (zeta : ArithmeticFunction ℤ)) m = ∑ d ∈ m.divisors, liouville d :=
    fun m => coe_mul_zeta_apply
  obtain ⟨p, hp⟩ : ∃ p, Odd (N.factorization p) := by
    by_contra hcon
    apply hnsq
    refine ⟨N.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    have hev : Even (N.factorization p) := by
      by_contra h; exact hcon ⟨p, Nat.not_even_iff_odd.mp h⟩
    obtain ⟨r, hr⟩ := hev
    omega
  have hpsupp : p ∈ N.factorization.support := by
    rw [Finsupp.mem_support_iff]
    intro h0; rw [h0] at hp; exact absurd hp (by decide)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization N ▸ hpsupp)
  rw [← hval, IsMultiplicative.multiplicative_factorization _ hmult hN, Finsupp.prod]
  apply Finset.prod_eq_zero hpsupp
  rw [hval, sum_liouville_prime_pow hpp, if_neg (Nat.not_even_iff_odd.mpr hp)]

/-- **Teorema 2 (Aniquilação de Paridade):** para todo `N ≥ 2` não-quadrado com `λ(N) = 1`,
`L_meio(N) = 0` identicamente. -/
theorem L_meio_par_eq_zero {N : ℕ} (hN : 2 ≤ N) (hnsq : ¬ IsSquare N)
    (hpar : liouville N = 1) : L_meio N = 0 := by
  have htot : ∑ d ∈ N.divisors, (liouville d : ℤ) = 0 :=
    sum_liouville_divisors_eq_zero (by omega) hnsq
  set S_lo := N.divisors.filter (fun d => d * d < N)
  set S_hi := N.divisors.filter (fun d => ¬ (d * d < N))
  have hsplit : ∑ d ∈ N.divisors, (liouville d : ℤ) =
      (∑ d ∈ S_lo, liouville d) + (∑ d ∈ S_hi, liouville d) := by
    rw [← Finset.sum_filter_add_sum_filter_not N.divisors (fun d => d * d < N)]
  have hbij : ∑ d ∈ S_hi, (liouville d : ℤ) = ∑ d ∈ S_lo, (liouville d : ℤ) := by
    refine Finset.sum_nbij' (fun d => N / d) (fun d => N / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [S_hi, S_lo, mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hN0⟩, hge⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      have hne_sq : d * d ≠ N := fun h => hnsq ⟨d, h.symm⟩
      have hgt : N < d * d := by omega
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hN0⟩, ?_⟩
      nlinarith
    · intro d hd
      simp only [S_lo, S_hi, mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hN0⟩, hlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hN0⟩, ?_⟩
      nlinarith
    · intro d hd
      simp only [S_hi, mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro d hd
      simp only [S_lo, mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro d hd
      simp only [S_hi, mem_filter, Nat.mem_divisors] at hd
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd.1.1
      have hq0 : N / d ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmul; omega
      have hsq := liouville_sq_eq_one hq0
      calc liouville d = liouville d * (liouville (N / d) * liouville (N / d)) := by rw [hsq, mul_one]
        _ = liouville (d * (N / d)) * liouville (N / d) := by rw [liouville_apply_mul]; ring
        _ = liouville N * liouville (N / d) := by rw [hmul]
        _ = liouville (N / d) := by rw [hpar, one_mul]
  unfold L_meio
  linarith

/-- **Corolário 3:** Para todo `m ≥ 2`, se `λ(m² - 1) = 1`, então `L_meio(m² - 1) = 0`. -/
theorem L_meio_m2_sub_1_par {m : ℕ} (hm : 2 ≤ m) (hpar : liouville (m ^ 2 - 1) = 1) :
    L_meio (m ^ 2 - 1) = 0 := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  exact L_meio_par_eq_zero (by omega) (nao_quadrado_m2_sub_1 hm) hpar

/-- **Teorema 4 (`PP`):** Se `m - 1` e `m + 1` são primos, `L_meio(m² - 1) = 0`. -/
theorem L_meio_PP {m : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime (m - 1)) (hq : Nat.Prime (m + 1)) :
    L_meio (m ^ 2 - 1) = 0 := by
  apply L_meio_m2_sub_1_par hm
  rw [m2_sub_1_eq_mul (by omega), liouville_apply_mul, liouville_primo hp, liouville_primo hq]
  norm_num

/-- **Teorema 5 (`PE`):** Se `m - 1 = p` (primo) e `m + 1 = q₁·q₂` (`q₁ < q₂` primos),
então `L_meio(m² - 1) = -2`. -/
theorem L_meio_PE {m p q₁ q₂ : ℕ} (hm : 2 ≤ m)
    (hp : Nat.Prime p) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hlt : q₁ < q₂)
    (h1 : m - 1 = p) (h2 : m + 1 = q₁ * q₂) :
    L_meio (m ^ 2 - 1) = -2 := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hfac : m ^ 2 - 1 = p * (q₁ * q₂) := by
    rw [m2_sub_1_eq_mul (by omega), h1, h2]
  have hp_lt_m : p < m := by omega
  have hq₁_gt1 : 1 < q₁ := hq₁.one_lt
  have hq₂_gt1 : 1 < q₂ := hq₂.one_lt
  have hq₁_lt_m : q₁ < m := by nlinarith
  have hq₂_lt_m : q₂ < m := by nlinarith
  have hp_ne_q₁ : p ≠ q₁ := by
    intro heq
    have h2eq : m + 1 - (m - 1) = 2 := by omega
    have hdvd : p ∣ 2 := by
      have ha : p ∣ (m + 1) := ⟨q₂, by rw [h2, heq]⟩
      have hb : p ∣ (m - 1) := ⟨1, by omega⟩
      have := Nat.dvd_sub ha hb
      rwa [h2eq] at this
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    have : q₁ * q₂ = 4 := by omega
    nlinarith [hq₁.two_le, hq₂.two_le]
  have hp_ne_q₂ : p ≠ q₂ := by
    intro heq
    have h2eq : m + 1 - (m - 1) = 2 := by omega
    have hdvd : p ∣ 2 := by
      have ha : p ∣ (m + 1) := ⟨q₁, by rw [h2, heq]; ring⟩
      have hb : p ∣ (m - 1) := ⟨1, by omega⟩
      have := Nat.dvd_sub ha hb
      rwa [h2eq] at this
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    have : q₁ * q₂ = 4 := by omega
    nlinarith [hq₁.two_le, hq₂.two_le]
  have hfilt : (m ^ 2 - 1).divisors.filter (fun d => d * d < m ^ 2 - 1) = {1, p, q₁, q₂} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdlt⟩
      rw [hfac] at hdvd
      rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, hd_eq⟩
      rcases hp.eq_one_or_self_of_dvd a ha with ha1 | hap
      · rcases Nat.dvd_mul.mp hb with ⟨c, e, hc, he, hb_eq⟩
        rcases hq₁.eq_one_or_self_of_dvd c hc with hc1 | hcq
        · rcases hq₂.eq_one_or_self_of_dvd e he with he1 | heq2
          · left; rw [← hd_eq, ha1, ← hb_eq, hc1, he1]
          · right; right; right; rw [← hd_eq, ha1, ← hb_eq, hc1, heq2]; ring
        · rcases hq₂.eq_one_or_self_of_dvd e he with he1 | heq2
          · right; right; left; rw [← hd_eq, ha1, ← hb_eq, hcq, he1]; ring
          · have hd_val : d = m + 1 := by rw [← hd_eq, ha1, ← hb_eq, hcq, heq2, one_mul, h2]
            have hge : m ≤ d := by omega
            have hsq : m * m ≤ d * d := Nat.mul_le_mul hge hge
            have : m * m = m ^ 2 := by ring
            omega
      · rcases Nat.dvd_mul.mp hb with ⟨c, e, hc, he, hb_eq⟩
        rcases hq₁.eq_one_or_self_of_dvd c hc with hc1 | hcq
        · rcases hq₂.eq_one_or_self_of_dvd e he with he1 | heq2
          · right; left; rw [← hd_eq, hap, ← hb_eq, hc1, he1]; ring
          · have hd_val : d = p * q₂ := by rw [← hd_eq, hap, ← hb_eq, hc1, heq2]; ring
            have h2p : p * 2 ≤ p * q₂ := Nat.mul_le_mul_left p hq₂.two_le
            have hge : m ≤ d := by omega
            have hsq : m * m ≤ d * d := Nat.mul_le_mul hge hge
            have : m * m = m ^ 2 := by ring
            omega
        · rcases hq₂.eq_one_or_self_of_dvd e he with he1 | heq2
          · have hd_val : d = p * q₁ := by rw [← hd_eq, hap, ← hb_eq, hcq, he1]; ring
            have h2p : p * 2 ≤ p * q₁ := Nat.mul_le_mul_left p hq₁.two_le
            have hge : m ≤ d := by omega
            have hsq : m * m ≤ d * d := Nat.mul_le_mul hge hge
            have : m * m = m ^ 2 := by ring
            omega
          · have hd_val : d = m ^ 2 - 1 := by rw [← hd_eq, hap, ← hb_eq, hcq, heq2, ← hfac]
            rw [hd_val] at hdlt
            have h3 : 3 ≤ m ^ 2 - 1 := by omega
            have : (m ^ 2 - 1) * 1 < (m ^ 2 - 1) * (m ^ 2 - 1) :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            omega
    · intro hmem
      have hstrict := m_sub_1_sq_lt hm
      rcases hmem with hd1 | hdp | hdq1 | hdq2
      · rw [hd1]; refine ⟨⟨one_dvd _, by omega⟩, by omega⟩
      · rw [hdp]; refine ⟨⟨by rw [hfac]; exact dvd_mul_right p _, by omega⟩, ?_⟩
        rwa [← h1]
      · rw [hdq1]; refine ⟨⟨by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_mul_right q₁ q₂) p, by omega⟩, ?_⟩
        have : q₁ ≤ m - 1 := by omega
        have : q₁ * q₁ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul this this
        omega
      · rw [hdq2]; refine ⟨⟨by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_mul_left q₂ q₁) p, by omega⟩, ?_⟩
        have : q₂ ≤ m - 1 := by omega
        have : q₂ * q₂ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul this this
        omega
  unfold L_meio
  rw [hfilt]
  have h1p : (1 : ℕ) ∉ ({p, q₁, q₂} : Finset ℕ) := by
    simp [hp.ne_one.symm, hq₁.ne_one.symm, hq₂.ne_one.symm]
  have hpq : p ∉ ({q₁, q₂} : Finset ℕ) := by simp [hp_ne_q₁, hp_ne_q₂]
  have hq12 : q₁ ≠ q₂ := ne_of_lt hlt
  rw [Finset.sum_insert h1p, Finset.sum_insert hpq, Finset.sum_pair hq12]
  rw [liouville_apply_one, liouville_primo hp, liouville_primo hq₁, liouville_primo hq₂]
  norm_num

/-- **Teorema 6 (`EP`):** Se `m - 1 = p₁·p₂` (`p₁ < p₂` primos) e `m + 1 = q` (primo),
então `L_meio(m² - 1) = 0`. -/
theorem L_meio_EP {m p₁ p₂ q : ℕ} (hm : 2 ≤ m)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hq : Nat.Prime q) (hlt : p₁ < p₂)
    (h1 : m - 1 = p₁ * p₂) (h2 : m + 1 = q) :
    L_meio (m ^ 2 - 1) = 0 := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hfac : m ^ 2 - 1 = (p₁ * p₂) * q := by
    rw [m2_sub_1_eq_mul (by omega), h1, h2]
  have hfilt : (m ^ 2 - 1).divisors.filter (fun d => d * d < m ^ 2 - 1) = {1, p₁, p₂, p₁ * p₂} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdlt⟩
      rw [hfac] at hdvd
      rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, hd_eq⟩
      rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq
      · rcases Nat.dvd_mul.mp ha with ⟨c, e, hc, he, ha_eq⟩
        rcases hp₁.eq_one_or_self_of_dvd c hc with hc1 | hcp1
        · rcases hp₂.eq_one_or_self_of_dvd e he with he1 | hep2
          · left; rw [← hd_eq, hb1, ← ha_eq, hc1, he1]
          · right; right; left; rw [← hd_eq, hb1, ← ha_eq, hc1, hep2]; ring
        · rcases hp₂.eq_one_or_self_of_dvd e he with he1 | hep2
          · right; left; rw [← hd_eq, hb1, ← ha_eq, hcp1, he1]; ring
          · right; right; right; rw [← hd_eq, hb1, ← ha_eq, hcp1, hep2]; ring
      · have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha (Nat.mul_pos hp₁.pos hp₂.pos)
        have hd_ge : m + 1 ≤ d := by
          rw [← hd_eq, hbq, ← h2]
          exact Nat.le_mul_of_pos_left _ ha_pos
        have hge : m ≤ d := by omega
        have hsq : m * m ≤ d * d := Nat.mul_le_mul hge hge
        have : m * m = m ^ 2 := by ring
        omega
    · intro hmem
      have hstrict := m_sub_1_sq_lt hm
      rcases hmem with hd1 | hdp1 | hdp2 | hdpp
      · rw [hd1]; refine ⟨⟨one_dvd _, by omega⟩, by omega⟩
      · rw [hdp1]; refine ⟨⟨by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) q, by omega⟩, ?_⟩
        have : p₁ ≤ m - 1 := by nlinarith [hp₁.two_le, hp₂.two_le]
        have : p₁ * p₁ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul this this
        omega
      · rw [hdp2]; refine ⟨⟨by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) q, by omega⟩, ?_⟩
        have : p₂ ≤ m - 1 := by nlinarith [hp₁.two_le, hp₂.two_le]
        have : p₂ * p₂ ≤ (m - 1) * (m - 1) := Nat.mul_le_mul this this
        omega
      · rw [hdpp]; refine ⟨⟨by rw [hfac]; exact dvd_mul_right _ q, by omega⟩, ?_⟩
        rwa [← h1]
  unfold L_meio
  rw [hfilt]
  have h1_not : (1 : ℕ) ∉ ({p₁, p₂, p₁ * p₂} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hp₁.ne_one.symm, hp₂.ne_one.symm, by nlinarith [hp₁.two_le, hp₂.two_le]⟩
  have hp1_not : p₁ ∉ ({p₂, p₁ * p₂} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ne_of_lt hlt, by nlinarith [hp₁.two_le, hp₂.two_le]⟩
  have hp2_ne : p₂ ≠ p₁ * p₂ := by nlinarith [hp₁.two_le, hp₂.two_le]
  rw [Finset.sum_insert h1_not, Finset.sum_insert hp1_not, Finset.sum_pair hp2_ne]
  rw [liouville_apply_one, liouville_apply_mul, liouville_primo hp₁, liouville_primo hp₂]
  norm_num

#print axioms nao_quadrado_m2_sub_1
#print axioms L_meio_par_eq_zero
#print axioms L_meio_m2_sub_1_par
#print axioms L_meio_PP
#print axioms L_meio_PE
#print axioms L_meio_EP

end CosturaAdelica.CorteConjunto
