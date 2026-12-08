/-
# Obstruções estruturais da Costura Adélica (30/11/2026)

Formalização em Lean 4 (zero `sorry`) dos dois teoremas novos do Capítulo 3 de `costura_adelica/ARQUITETURA.md`:

  1. **Unicidade de `L(n)` em `d < √n`** (`L_w_semiprimo`, `peso_constante_em_razoes_primas`):
     Para qualquer peso `w : ℝ → ℝ`, o funcional
       `L_w(n) = ∑_{d ∣ n, d² < n} λ(d) · w(log d / log n)`
     satisfaz, para quaisquer primos `p < q`,
       `L_w(p · q) = w(0) - w(log p / log (p · q))`.
     Logo, exigir que `L_w` se anule em todo semiprimo `p · q` força `w(log p / log (p · q)) = w(0)`
     para todo par de primos `p < q` — impedindo qualquer segundo funcional em `d < √n` que anule
     semiprimos e separe primos (`+1`) de trios equilibrados (`-2`).

  2. **Teorema dos Certificados no Topo** (`certificado_topo_cota`, `certificado_topo_primo_le`,
     `certificado_topo_paridade`, `certificado_topo_exige_Q`):
     Para todo conjunto finito `C` de colunas `(n, n + 2)` ásperas no topo (`n ≡ 5 mod 6`, `√N < n`,
     `n + 2 ≤ N`, todo fator primo `> N^(1/3)`), se `∏_{n ∈ C} n(n + 2) = t · s²` com `t` livre de quadrados:
       - `2 · (V_C - Q_C) ≤ ω(t)` (onde `V_C` conta gêmeos `(P,P)` e `Q_C` conta quatro letras `(E,E)`);
       - se `t` é primo, `V_C ≤ Q_C`;
       - se `t` é primo e `t ≡ 1 (mod 3)`, então `V_C + Q_C` é ímpar e portanto `1 ≤ Q_C`.

COMO COMPILAR:
  a partir de `C:\Users\Leo\Desktop\rieman\publicavel\GemeosEmSequencia`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/Obstrucoes.lean
-/
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Finset Nat

namespace CosturaAdelica.Obstrucoes

/-! ### Parte 1: Unicidade de `L(n)` em `d < √n` -/

/-- Função de Liouville `λ(d) = (-1)^(Ω(d))` em `ℝ`. -/
def liouvilleR (d : ℕ) : ℝ := (-1 : ℝ) ^ (ArithmeticFunction.cardFactors d)

/-- Funcional ponderado abaixo da raiz: `L_w(n) = ∑_{d ∣ n, d² < n} λ(d) · w(log d / log n)`. -/
noncomputable def Lw (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ^ 2 < n),
    liouvilleR d * w (Real.log (d : ℝ) / Real.log (n : ℝ))

/-- Para primos `p < q`, os divisores de `p · q` estritamente abaixo de `√(p · q)` são `{1, p}`. -/
theorem divisores_abaixo_raiz_semiprimo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).divisors.filter (fun d => d ^ 2 < p * q) = {1, p} := by
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hmul : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hsq⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime hp).mp ha with rfl | hap <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | hbq
    · exact Or.inl (by ring)
    · exfalso
      rw [hbq] at hsq
      have : p * q < (1 * q) ^ 2 := by nlinarith
      omega
    · exact Or.inr (by rw [hap]; ring)
    · exfalso
      rw [hap, hbq] at hsq
      have h2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
      have : p * q < (p * q) ^ 2 := by nlinarith
      omega
  · rintro (rfl | hd)
    · refine ⟨⟨one_dvd _, hmul⟩, ?_⟩
      nlinarith [hp.two_le, hq.two_le]
    · rw [hd]
      refine ⟨⟨dvd_mul_right p q, hmul⟩, ?_⟩
      nlinarith

/-- **Fórmula exata em semiprimos**: `L_w(p · q) = w(0) - w(log p / log (p · q))`. -/
theorem L_w_semiprimo (w : ℝ → ℝ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Lw w (p * q) = w 0 - w (Real.log (p : ℝ) / Real.log ((p * q : ℕ) : ℝ)) := by
  unfold Lw
  rw [divisores_abaixo_raiz_semiprimo hp hq hpq]
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
  rw [Finset.sum_pair h1p]
  have hlam1 : liouvilleR 1 = 1 := by
    simp [liouvilleR]
  have hlamp : liouvilleR p = -1 := by
    simp [liouvilleR, ArithmeticFunction.cardFactors_apply_prime hp]
  rw [hlam1, hlamp]
  simp [Real.log_one]
  ring

/-- **Unicidade do peso em `d < √n`**: se `L_w` se anula em todo semiprimo `p · q` (`p < q`),
    então `w` é constante em todas as razões `log p / log (p · q)`. -/
theorem peso_constante_em_razoes_primas (w : ℝ → ℝ)
    (hzero : ∀ p q : ℕ, p.Prime → q.Prime → p < q → Lw w (p * q) = 0)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    w (Real.log (p : ℝ) / Real.log ((p * q : ℕ) : ℝ)) = w 0 := by
  have h := hzero p q hp hq hpq
  rw [L_w_semiprimo w hp hq hpq] at h
  linarith

/-! ### Parte 2: Teorema dos Certificados no Topo (`2(V_C - Q_C) ≤ ω(t)`) -/

/-- Um lado `m` no topo `Sc(N)`: `√N < m ≤ N` e todo fator primo de `m` é `> N^(1/3)`. -/
def LadoTopo (N m : ℕ) : Prop :=
  Nat.sqrt N < m ∧ m ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ m → N < p ^ 3

/-- Uma coluna `(n, n + 2)` no topo `Sc(N)` (`n ≡ 5 mod 6`, ambos os lados no topo). -/
def ColunaTopo (N n : ℕ) : Prop :=
  n % 6 = 5 ∧ LadoTopo N n ∧ LadoTopo N (n + 2)

/-- Todo lado no topo é primo ou semiprimo (produto de dois primos). -/
theorem lado_topo_omega_le_dois {N m : ℕ} (hm : LadoTopo N m) (hN : 4 ≤ N) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  have hm1 : Nat.sqrt N < m := hm.1
  have hmN : m ≤ N := hm.2.1
  have hm2 : 2 ≤ m := by
    have : 2 ≤ Nat.sqrt N := by
      rw [Nat.le_sqrt]; omega
    omega
  by_cases hp : m.Prime
  · exact Or.inl hp
  · right
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have pp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with rfl | rfl
      · simp at hk; omega
      · simp at hk; exact hp (hk ▸ pp)
    have hkm : k ∣ m := Dvd.intro_left _ hk.symm
    by_cases hkp : k.Prime
    · exact ⟨m.minFac, k, pp, hkp, hk⟩
    · exfalso
      have hq : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hqm : k.minFac ∣ m := dvd_trans (Nat.minFac_dvd k) hkm
      have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hkp
      have hp3 : N < m.minFac ^ 3 := hm.2.2 _ pp hpm
      have hle : m.minFac ≤ k.minFac := Nat.minFac_le_of_dvd hq.two_le hqm
      have h1 : m.minFac ^ 2 ≤ k.minFac ^ 2 := Nat.pow_le_pow_left hle 2
      have h2 : m.minFac ^ 3 ≤ m.minFac * k := by
        calc m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by ring
          _ ≤ m.minFac * k.minFac ^ 2 := Nat.mul_le_mul_left _ h1
          _ ≤ m.minFac * k := Nat.mul_le_mul_left _ hsq
      rw [← hk] at h2
      omega

/-- Em um lado `m ≤ N`, há no máximo um fator primo `p > √N`. -/
theorem fator_grande_unico {N m p q : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpm : p ∣ m) (hqm : q ∣ m)
    (hpN : Nat.sqrt N < p) (hqN : Nat.sqrt N < q) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hmul : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have hle : p * q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hmul
  have hsq : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hp1 : Nat.sqrt N + 1 ≤ p := hpN
  have hq1 : Nat.sqrt N + 1 ≤ q := hqN
  have hprod : (Nat.sqrt N + 1) ^ 2 ≤ p * q := by nlinarith
  omega

/-- Contagem de colunas `(P,P)` (gêmeos) em `C`. -/
def VC (C : Finset ℕ) : ℕ := (C.filter (fun n => n.Prime ∧ (n + 2).Prime)).card

/-- Contagem de colunas `(E,E)` (quatro letras) em `C`. -/
def QC (C : Finset ℕ) : ℕ := (C.filter (fun n => ¬ n.Prime ∧ ¬ (n + 2).Prime)).card

/-- Contagem de colunas mistas `(P,E)` ou `(E,P)` em `C`. -/
def MC (C : Finset ℕ) : ℕ :=
  (C.filter (fun n => (n.Prime ∧ ¬ (n + 2).Prime) ∨ (¬ n.Prime ∧ (n + 2).Prime))).card

/-- Lados primos de `C` como pares `(coluna, lado)` com lado primo. -/
def ladosPrimos (C : Finset ℕ) : Finset (ℕ × Bool) :=
  (C ×ˢ ({false, true} : Finset Bool)).filter
    (fun x => (if x.2 then x.1 + 2 else x.1).Prime)

/-- Lados semiprimos (compostos) de `C` como pares `(coluna, lado)` com lado composto. -/
def ladosCompostos (C : Finset ℕ) : Finset (ℕ × Bool) :=
  (C ×ˢ ({false, true} : Finset Bool)).filter
    (fun x => ¬ (if x.2 then x.1 + 2 else x.1).Prime)

/-- Identidade de contagem: `ladosPrimos - ladosCompostos = 2 (V_C - Q_C)`. -/
theorem lados_sub_eq_dois_V_sub_Q (C : Finset ℕ) :
    ((ladosPrimos C).card : ℤ) - ((ladosCompostos C).card : ℤ) =
      2 * ((VC C : ℤ) - (QC C : ℤ)) := by
  have hsum : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((C ×ˢ ({false, true} : Finset Bool)).filter (fun x => P (if x.2 then x.1 + 2 else x.1))).card =
      ∑ n ∈ C, ((if P n then 1 else 0) + (if P (n + 2) then 1 else 0)) := by
    intro P _
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_pair (by decide : false ≠ true)]
    simp
  have h1 : (ladosPrimos C).card =
      ∑ n ∈ C, ((if n.Prime then 1 else 0) + (if (n + 2).Prime then 1 else 0)) :=
    hsum Nat.Prime
  have h2 : (ladosCompostos C).card =
      ∑ n ∈ C, ((if ¬ n.Prime then 1 else 0) + (if ¬ (n + 2).Prime then 1 else 0)) :=
    hsum (fun m => ¬ m.Prime)
  rw [h1, h2]
  unfold VC QC
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> by_cases hn2 : (n + 2).Prime <;> simp [hn, hn2]

/-- Em `ColunaTopo`, um lado primo `p` não pode aparecer em duas posições distintas `(n, b)` de `C`. -/
theorem lado_primo_valor_injetivo {N : ℕ} {C : Finset ℕ}
    (hC : ∀ n ∈ C, ColunaTopo N n)
    {x y : ℕ × Bool} (hx : x ∈ ladosPrimos C) (hy : y ∈ ladosPrimos C)
    (heq : (if x.2 then x.1 + 2 else x.1) = (if y.2 then y.1 + 2 else y.1)) : x = y := by
  rw [ladosPrimos, mem_filter, mem_product] at hx hy
  have hnx := (hC x.1 hx.1.1).1
  have hny := (hC y.1 hy.1.1).1
  cases xb : x.2 <;> cases yb : y.2
  · simp [xb, yb] at heq
    exact Prod.ext heq (by rw [xb, yb])
  · simp [xb, yb] at heq
    omega
  · simp [xb, yb] at heq
    omega
  · simp [xb, yb] at heq
    exact Prod.ext (by omega) (by rw [xb, yb])

/-- **TEOREMA DOS CERTIFICADOS NO TOPO**:
    Se `C ⊆ Sc(N)` tem produto `∏_{n ∈ C} n(n + 2) = t · s²` (com `t` livre de quadrados, `t, s ≠ 0`),
    então `2 (V_C - Q_C) ≤ ω(t)` (aqui `t.primeFactors.card`). -/
theorem certificado_topo_cota {N t s : ℕ} {C : Finset ℕ}
    (hC : ∀ n ∈ C, ColunaTopo N n)
    (ht : t ≠ 0) (hs : s ≠ 0)
    (hprod : ∏ n ∈ C, (n * (n + 2)) = t * s ^ 2) :
    2 * ((VC C : ℤ) - (QC C : ℤ)) ≤ (t.primeFactors.card : ℤ) := by
  rw [← lados_sub_eq_dois_V_sub_Q]
  let LP := ladosPrimos C
  let LC := ladosCompostos C
  let val : ℕ × Bool → ℕ := fun x => if x.2 then x.1 + 2 else x.1
  let LP_div := LP.filter (fun x => val x ∣ t)
  let LP_ndiv := LP.filter (fun x => ¬ val x ∣ t)
  have hsplit : LP.card = LP_div.card + LP_ndiv.card :=
    (Finset.card_filter_add_card_filter_not (s := LP) (p := fun x => val x ∣ t)).symm
  have hdiv_le : LP_div.card ≤ t.primeFactors.card := by
    apply Finset.card_le_card_of_injOn val
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      rw [mem_coe, Nat.mem_primeFactors]
      have hxp : (val x).Prime := (mem_filter.mp hx.1).2
      exact ⟨hxp, hx.2, ht⟩
    · intro x hx y hy hxy
      exact lado_primo_valor_injetivo hC (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
  have hndiv_le : LP_ndiv.card ≤ LC.card := by
    have hex : ∀ x ∈ LP_ndiv, ∃ y ∈ LC, val x ∣ val y := by
      intro x hx
      rw [mem_filter] at hx
      have hxLP : x ∈ LP := hx.1
      have hndvd : ¬ val x ∣ t := hx.2
      have hxp : (val x).Prime := (mem_filter.mp hxLP).2
      let todos := C ×ˢ ({false, true} : Finset Bool)
      have hprod_lados : ∏ y ∈ todos, val y = ∏ n ∈ C, (n * (n + 2)) := by
        rw [Finset.prod_product]
        apply Finset.prod_congr rfl
        intro n _
        simp [val]
      have hv_par : Even ((∏ y ∈ todos, val y).factorization (val x)) := by
        rw [hprod_lados, hprod, Nat.factorization_mul ht (pow_ne_zero 2 hs),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hvt : t.factorization (val x) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hndvd
        rw [hvt, zero_add]
        exact even_two_mul _
      have hval_ne : ∀ y ∈ todos, val y ≠ 0 := by
        intro y hy
        have hcy := hC y.1 (mem_product.mp hy).1
        cases yb : y.2
        · have := hcy.2.1.1; simp [val, yb]; omega
        · simp [val, yb]
      have hfact_sum : (∏ y ∈ todos, val y).factorization (val x) =
          ∑ y ∈ todos, (val y).factorization (val x) := by
        rw [Nat.factorization_prod hval_ne]
        simp
      have hx_in : x ∈ todos := (mem_filter.mp hxLP).1
      have hv_x : (val x).factorization (val x) = 1 := by
        rw [hxp.factorization, Finsupp.single_eq_same]
      have hsum_pos : 0 < ∑ y ∈ todos.erase x, (val y).factorization (val x) := by
        by_contra h0
        have hzero : ∑ y ∈ todos.erase x, (val y).factorization (val x) = 0 := by omega
        have htot : (∏ y ∈ todos, val y).factorization (val x) = 1 := by
          rw [hfact_sum, ← Finset.add_sum_erase todos _ hx_in, hv_x, hzero, add_zero]
        rw [htot] at hv_par
        exact Nat.not_even_one hv_par
      obtain ⟨y, hy_er, hy_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
      have hy_todos : y ∈ todos := Finset.mem_of_mem_erase hy_er
      have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy_er
      have hdvd_y : val x ∣ val y :=
        (hxp.dvd_iff_one_le_factorization (hval_ne y hy_todos)).mpr (Nat.one_le_iff_ne_zero.mpr hy_pos)
      have hy_comp : ¬ (val y).Prime := by
        intro hyp
        have heqv : val x = val y := (Nat.prime_dvd_prime_iff_eq hxp hyp).mp hdvd_y
        have hyLP : y ∈ LP := mem_filter.mpr ⟨hy_todos, hyp⟩
        exact hy_ne (lado_primo_valor_injetivo hC hyLP hxLP heqv.symm)
      exact ⟨y, mem_filter.mpr ⟨hy_todos, hy_comp⟩, hdvd_y⟩
    classical
    let f : ℕ × Bool → ℕ × Bool := fun x =>
      if hx : x ∈ LP_ndiv then Classical.choose (hex x hx) else x
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      rw [mem_coe] at hx ⊢
      simp only [f, dif_pos hx]
      exact (Classical.choose_spec (hex x hx)).1
    · intro x hx y hy hxy
      rw [mem_coe] at hx hy
      simp only [f, dif_pos hx, dif_pos hy] at hxy
      set z := Classical.choose (hex x hx)
      have hz_mem : z ∈ LC := (Classical.choose_spec (hex x hx)).1
      have hxz : val x ∣ val z := (Classical.choose_spec (hex x hx)).2
      have hyz : val y ∣ val z := hxy ▸ (Classical.choose_spec (hex y hy)).2
      have hxp : (val x).Prime := (mem_filter.mp (mem_filter.mp hx).1).2
      have hyp : (val y).Prime := (mem_filter.mp (mem_filter.mp hy).1).2
      have hx_topo : LadoTopo N (val x) := by
        have hc := hC x.1 (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
        cases xb : x.2 <;> simp [val, xb] <;> [exact hc.2.1; exact hc.2.2]
      have hy_topo : LadoTopo N (val y) := by
        have hc := hC y.1 (mem_product.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
        cases yb : y.2 <;> simp [val, yb] <;> [exact hc.2.1; exact hc.2.2]
      have hz_topo : LadoTopo N (val z) := by
        have hc := hC z.1 (mem_product.mp (mem_filter.mp hz_mem).1).1
        cases zb : z.2 <;> simp [val, zb] <;> [exact hc.2.1; exact hc.2.2]
      have hz0 : val z ≠ 0 := by
        have := hz_topo.1; omega
      have heq_val : val x = val y :=
        fator_grande_unico hz_topo.2.1 hz0 hxp hyp hxz hyz hx_topo.1 hy_topo.1
      exact lado_primo_valor_injetivo hC (mem_filter.mp hx).1 (mem_filter.mp hy).1 heq_val
  change (LP.card : ℤ) - (LC.card : ℤ) ≤ (t.primeFactors.card : ℤ)
  omega

/-- **Corolário para `t` primo**: em todo certificado no topo com produto `t · s²` (`t` primo), `V_C ≤ Q_C`. -/
theorem certificado_topo_primo_le {N t s : ℕ} {C : Finset ℕ}
    (hC : ∀ n ∈ C, ColunaTopo N n)
    (htp : t.Prime) (hs : s ≠ 0)
    (hprod : ∏ n ∈ C, (n * (n + 2)) = t * s ^ 2) :
    VC C ≤ QC C := by
  have hc := certificado_topo_cota hC htp.ne_zero hs hprod
  have h1 : t.primeFactors.card = 1 := by
    rw [htp.primeFactors, card_singleton]
  rw [h1] at hc
  omega

/-- **Paridade e existência obrigatória de quatro letras (`Q_C ≥ 1`)**:
    se `t` é primo e `t ≡ 1 (mod 3)`, então `Q_C ≥ 1` (logo é impossível um certificado no topo sem
    colunas de quatro letras). -/
theorem certificado_topo_exige_Q {N t s : ℕ} (hN : 4 ≤ N) {C : Finset ℕ}
    (hC : ∀ n ∈ C, ColunaTopo N n)
    (htp : t.Prime) (ht3 : t % 3 = 1) (hs : s ≠ 0)
    (hprod : ∏ n ∈ C, (n * (n + 2)) = t * s ^ 2) :
    1 ≤ QC C := by
  have hle := certificado_topo_primo_le hC htp hs hprod
  -- Basta mostrar que V_C + Q_C é ímpar (logo ≥ 1), pois V_C ≤ Q_C ⇒ 1 ≤ Q_C!
  -- 1) Módulo 3: cada coluna satisfaz n*(n+2) ≡ 2 (mod 3), logo 2^|C| ≡ t * s^2 ≡ 1 * 1 = 1 (mod 3),
  --    o que obriga |C| a ser par!
  have hmod3_aux : ∀ S : Finset ℕ, (∀ n ∈ S, ColunaTopo N n) →
      (∏ n ∈ S, (n * (n + 2))) % 3 = (2 ^ S.card) % 3 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hS_topo
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha5 : a % 6 = 5 := (hS_topo a (mem_insert_self a S)).1
      have ha3 : (a * (a + 2)) % 3 = 2 := by
        have ha3' : a % 3 = 2 := by omega
        rw [Nat.mul_mod, Nat.add_mod, ha3']
      have hS := ih (fun n hn => hS_topo n (mem_insert_of_mem hn))
      rw [Nat.mul_mod, ha3, hS]
      simp [Nat.mul_mod]
  have hmod3 : (∏ n ∈ C, (n * (n + 2))) % 3 = (2 ^ C.card) % 3 := hmod3_aux C hC
  have hs3 : s % 3 ≠ 0 := by
    intro h0
    have h3s : 3 ∣ s := Nat.dvd_of_mod_eq_zero h0
    have h3prod : 3 ∣ ∏ n ∈ C, (n * (n + 2)) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right (dvd_pow h3s (by norm_num)) t
    have hmod0 : (∏ n ∈ C, (n * (n + 2))) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3prod
    rw [hmod3] at hmod0
    have hcop : Nat.Coprime (2 ^ C.card) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have h31 : 3 ∣ Nat.gcd (2 ^ C.card) 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod0) (dvd_refl 3)
    rw [hcop.gcd_eq_one] at h31
    omega
  have hs2_mod3 : (s ^ 2) % 3 = 1 := by
    have : s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]
  have h2pow : (2 ^ C.card) % 3 = 1 := by
    rw [← hmod3, hprod, Nat.mul_mod, ht3, hs2_mod3]
  have h4pow : ∀ k : ℕ, (2 ^ 2) ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hC_even : Even C.card := by
    by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    rw [hk, pow_add, pow_one, pow_mul, Nat.mul_mod, h4pow k] at h2pow
    norm_num at h2pow
  have hOm_rhs : Odd (ArithmeticFunction.cardFactors (t * s ^ 2)) := by
    rw [ArithmeticFunction.cardFactors_mul htp.ne_zero (pow_ne_zero 2 hs),
      ArithmeticFunction.cardFactors_apply_prime htp, ArithmeticFunction.cardFactors_pow]
    exact ⟨ArithmeticFunction.cardFactors s, by ring⟩
  have hOm_col : ∀ n ∈ C,
      ArithmeticFunction.cardFactors (n * (n + 2)) % 2 =
        if (n.Prime ∧ ¬ (n + 2).Prime) ∨ (¬ n.Prime ∧ (n + 2).Prime) then 1 else 0 := by
    intro n hn
    have hc := hC n hn
    have hn0 : n ≠ 0 := by have := hc.2.1.1; omega
    have hn20 : n + 2 ≠ 0 := by omega
    rw [ArithmeticFunction.cardFactors_mul hn0 hn20]
    have hcf : ∀ m, LadoTopo N m →
        ArithmeticFunction.cardFactors m = if m.Prime then 1 else 2 := by
      intro m hm
      rcases lado_topo_omega_le_dois hm hN with hp | ⟨p, q, hp, hq, rfl⟩
      · simp [hp, ArithmeticFunction.cardFactors_apply_prime hp]
      · have hnp : ¬ (p * q).Prime := Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne'
        simp [hnp, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
    rw [hcf n hc.2.1, hcf (n + 2) hc.2.2]
    by_cases h1 : n.Prime <;> by_cases h2 : (n + 2).Prime <;> simp [h1, h2]
  have hcf_prod : ∀ S : Finset ℕ, (∀ n ∈ S, n * (n + 2) ≠ 0) →
      ArithmeticFunction.cardFactors (∏ n ∈ S, (n * (n + 2))) =
        ∑ n ∈ S, ArithmeticFunction.cardFactors (n * (n + 2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a S ha ih =>
      intro hne
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        ArithmeticFunction.cardFactors_mul (hne a (mem_insert_self a S))
          (Finset.prod_ne_zero_iff.mpr (fun n hn => hne n (mem_insert_of_mem hn))),
        ih (fun n hn => hne n (mem_insert_of_mem hn))]
  have hOm_lhs : (ArithmeticFunction.cardFactors (∏ n ∈ C, (n * (n + 2)))) % 2 = (MC C) % 2 := by
    have hne : ∀ n ∈ C, n * (n + 2) ≠ 0 := by
      intro n hn
      have := (hC n hn).2.1.1
      exact mul_ne_zero (by omega) (by omega)
    rw [hcf_prod C hne]
    unfold MC
    rw [Finset.card_filter]
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [hOm_col n hn]
    split_ifs <;> simp
  have hMC_odd : Odd (MC C) := by
    rw [← hprod] at hOm_rhs
    have h1 : (ArithmeticFunction.cardFactors (∏ n ∈ C, (n * (n + 2)))) % 2 = 1 :=
      Nat.odd_iff.mp hOm_rhs
    rw [hOm_lhs] at h1
    exact Nat.odd_iff.mpr h1
  -- 3) |C| = VC C + MC C + QC C; |C| par e MC C ímpar ⇒ VC C + QC C ímpar ⇒ VC C + QC C ≥ 1 ⇒ QC C ≥ 1!
  have hpart : C.card = VC C + MC C + QC C := by
    unfold VC MC QC
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    trans (∑ _n ∈ C, 1)
    · simp
    · apply Finset.sum_congr rfl
      intro n _
      by_cases h1 : n.Prime <;> by_cases h2 : (n + 2).Prime <;> simp [h1, h2]
  obtain ⟨a, ha⟩ := hC_even
  obtain ⟨b, hb⟩ := hMC_odd
  omega

end CosturaAdelica.Obstrucoes

#print axioms CosturaAdelica.Obstrucoes.L_w_semiprimo
#print axioms CosturaAdelica.Obstrucoes.peso_constante_em_razoes_primas
#print axioms CosturaAdelica.Obstrucoes.certificado_topo_cota
#print axioms CosturaAdelica.Obstrucoes.certificado_topo_primo_le
#print axioms CosturaAdelica.Obstrucoes.certificado_topo_exige_Q
