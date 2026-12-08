/-
# Obstrução Mod 3 em Normas de Eisenstein (Via 2) e Invariância em μ (Item 5) (30/11/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) de dois resultados estruturais:

  1. `norma_eisenstein_mod3` : para quaisquer `a b : ℤ`, `(a² - a·b + b²) % 3 ≠ 2`.
  2. `coluna_6k_sub_1_nao_norma` : para todo `k : ℤ`, `6·k - 1` nunca é norma de `ℤ[ω]`
     (explica exatamente o 0% de compatibilidade da Via 2 para condutores cúbicos cíclicos).
  3. `moebius_mul_four` : `μ(4·n) = 0` para todo `n : ℕ`.
  4. `gcd_mul_two_eq_of_odd` : para `d, e` ímpares e `h : ℕ`, `gcd(d, e) ∣ 2·h ↔ gcd(d, e) ∣ h`
     (a razão aritmética exata da invariância de dobramento `h ↦ 2h` no termo principal `M_h^(μ)`).

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/Invariancias.lean
-/
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open ArithmeticFunction

namespace CosturaAdelica.Invariancias

/-- **Teorema 1:** Toda norma de Eisenstein `N(a + bω) = a² - a·b + b²` satisfaz `N % 3 ≠ 2`. -/
theorem norma_eisenstein_mod3 (a b : ℤ) : (a ^ 2 - a * b + b ^ 2) % 3 ≠ 2 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : (a ^ 2 - a * b + b ^ 2) % 3 =
      ((a % 3) ^ 2 - (a % 3) * (b % 3) + (b % 3) ^ 2) % 3 := by
    have h1 : a = 3 * (a / 3) + a % 3 := (Int.mul_ediv_add_emod a 3).symm
    have h2 : b = 3 * (b / 3) + b % 3 := (Int.mul_ediv_add_emod b 3).symm
    conv_lhs => rw [h1, h2]
    ring_nf
    omega
  rw [hmod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]

/-- **Corolário 2 (Obstrução da Via 2):** `6·k - 1` nunca é norma em `ℤ[ω]`. -/
theorem coluna_6k_sub_1_nao_norma (k : ℤ) :
    ¬ ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = 6 * k - 1 := by
  rintro ⟨a, b, h⟩
  have h1 := norma_eisenstein_mod3 a b
  rw [h] at h1
  have h2 : (6 * k - 1) % 3 = 2 := by omega
  exact h1 h2

/-- **Teorema 3:** `μ(4·n) = 0` para todo `n : ℕ`. -/
theorem moebius_mul_four (n : ℕ) : moebius (4 * n) = 0 := by
  have hnsf : ¬ Squarefree (4 * n) := by
    intro hsf
    have h2 : 2 * 2 ∣ 4 * n := ⟨n, by ring⟩
    exact absurd (hsf 2 h2) (by decide)
  simp [ArithmeticFunction.moebius, hnsf]

/-- **Teorema 4 (Chave da invariância de dobramento em `M_h^(μ)`):**
Para `d` e `e` ímpares, `gcd(d, e) ∣ 2·h ↔ gcd(d, e) ∣ h`. -/
theorem gcd_mul_two_iff_of_odd {d e h : ℕ} (hd : Odd d) :
    Nat.gcd d e ∣ 2 * h ↔ Nat.gcd d e ∣ h := by
  have hcop : Nat.Coprime (Nat.gcd d e) 2 := by
    have hodd_g : Odd (Nat.gcd d e) := Odd.of_dvd_nat hd (Nat.gcd_dvd_left d e)
    exact Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 (by
      intro h2
      rcases hodd_g with ⟨k, hk⟩
      rcases h2 with ⟨m, hm⟩
      omega))
  constructor
  · intro hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro hdvd
    exact dvd_mul_of_dvd_right hdvd 2

#print axioms norma_eisenstein_mod3
#print axioms coluna_6k_sub_1_nao_norma
#print axioms moebius_mul_four
#print axioms gcd_mul_two_iff_of_odd

end CosturaAdelica.Invariancias
