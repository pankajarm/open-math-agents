import OMAStatements.S_arxiv_2608_09183
import Mathlib

namespace OMA.W263B

open Polynomial OMA.S_arxiv_2608_09183

noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

noncomputable def v (d : ℕ) (P : ℚ[X]) : ℕ :=
  rootMultiplicity (zeta d) (P.map (algebraMap ℚ ℂ))

lemma map_ne {P : ℚ[X]} (hP : P ≠ 0) : P.map (algebraMap ℚ ℂ) ≠ 0 :=
  (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hP

lemma v_mul (d : ℕ) {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    v d (P * Q) = v d P + v d Q := by
  unfold v
  rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero (map_ne hP) (map_ne hQ))]

lemma v_one (d : ℕ) : v d 1 = 0 := by
  unfold v
  simp

lemma v_pow (d : ℕ) {P : ℚ[X]} (hP : P ≠ 0) (k : ℕ) : v d (P ^ k) = k * v d P := by
  induction k with
  | zero => simp [v_one]
  | succ k ih =>
    rw [pow_succ, v_mul d (pow_ne_zero _ hP) hP, ih]
    ring

lemma v_prod (d : ℕ) (s : Finset ℕ) (f : ℕ → ℚ[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    v d (∏ i ∈ s, f i) = ∑ i ∈ s, v d (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      v_mul d (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

noncomputable def r (d : ℕ) : ℕ := v d (cyclotomic d ℚ)

lemma r_pos {d : ℕ} (hd : 1 ≤ d) : 0 < r d := by
  unfold r v
  rw [map_cyclotomic, rootMultiplicity_pos (cyclotomic_ne_zero _ _),
    isRoot_cyclotomic_iff_charZero (by omega)]
  exact Complex.isPrimitiveRoot_exp d (by omega)

lemma v_cyc {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    v d (cyclotomic e ℚ) = if e = d then r d else 0 := by
  split_ifs with h
  · subst h; rfl
  · unfold v
    apply rootMultiplicity_eq_zero
    rw [map_cyclotomic, isRoot_cyclotomic_iff_charZero (by omega)]
    intro hprim
    exact h ((Complex.isPrimitiveRoot_exp d (by omega)).unique hprim).symm

lemma qFact_ne (n : ℕ) : qFact n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (cyclotomic_ne_zero _ _)

lemma den_ne (n : ℕ) (b : ℕ → ℕ) : denominator n b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (qFact_ne _)

lemma v_qFact {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : v d (qFact n) = (n / d) * r d := by
  unfold qFact
  rw [v_prod d _ _ (fun _ _ => pow_ne_zero _ (cyclotomic_ne_zero _ _))]
  have : ∀ e ∈ Finset.Icc 2 n, v d (cyclotomic e ℚ ^ (n / e)) =
      if d = e then (n / e) * r d else 0 := by
    intro e he
    rw [Finset.mem_Icc] at he
    rw [v_pow d (cyclotomic_ne_zero _ _), v_cyc (by omega) (by omega)]
    by_cases h : d = e
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h
    have : n / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [this, zero_mul]

lemma v_den {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (b : ℕ → ℕ) :
    v d (denominator n b) = (∑ i ∈ Finset.range n, b i * (i / d)) * r d := by
  unfold denominator
  rw [v_prod d _ _ (fun _ _ => pow_ne_zero _ (qFact_ne _)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [v_pow d (qFact_ne _), v_qFact hd]
  ring

lemma G_eq_zero (n m : ℕ) (b : ℕ → ℕ) (h : n ≤ m) :
    ∑ i ∈ Finset.range n, b i * (i / m) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.div_eq_of_lt (by omega), mul_zero]

end OMA.W263B

open OMA.W263B OMA.S_arxiv_2608_09183 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09183.main := by
  intro n m b c hb hc heq
  have key : ∀ d, 2 ≤ d → n / d + ∑ i ∈ Finset.range m, c i * (i / d) =
      m / d + ∑ i ∈ Finset.range n, b i * (i / d) := by
    intro d hd
    have h := congrArg (v d) heq
    rw [v_mul d (qFact_ne _) (den_ne _ _), v_mul d (qFact_ne _) (den_ne _ _),
      v_qFact hd, v_qFact hd, v_den hd, v_den hd, ← add_mul, ← add_mul] at h
    exact Nat.eq_of_mul_eq_mul_right (r_pos (by omega)) h
  have hnm : n = m := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := key m hc.1
      rw [Nat.div_eq_of_lt h, Nat.div_self (by omega), G_eq_zero m m c le_rfl,
        G_eq_zero n m b h.le] at this
      omega
    · have := key n hb.1
      rw [Nat.div_eq_of_lt h, Nat.div_self (by omega), G_eq_zero n n b le_rfl,
        G_eq_zero m n c h.le] at this
      omega
  subst hnm
  have hG : ∀ d, 1 ≤ d → ∑ i ∈ Finset.range n, b i * (i / d) =
      ∑ i ∈ Finset.range n, c i * (i / d) := by
    intro d hd
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 1 := by omega
      subst this
      have h1 := hb.2.2.2
      have h2 := hc.2.2.2
      simp only [Nat.div_one]
      rw [Finset.sum_congr rfl (fun i _ => mul_comm (b i) i),
        Finset.sum_congr rfl (fun i _ => mul_comm (c i) i), h1, h2]
    · have := key d h
      omega
  have hall : ∀ t d, n ≤ d + t → b d = c d := by
    intro t
    induction t with
    | zero =>
      intro d hd
      rw [hb.2.2.1 d (by omega), hc.2.2.1 d (by omega)]
    | succ t ih =>
      intro d hd
      by_cases hdn : n ≤ d
      · rw [hb.2.2.1 d hdn, hc.2.2.1 d hdn]
      by_cases hd0 : d = 0
      · subst hd0; rw [hb.2.1, hc.2.1]
      have hdn' : d < n := by omega
      have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range n, f i * (i / d) =
          f d + ∑ i ∈ (Finset.range n).erase d, f i * (i / d) := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hdn'), Nat.div_self (by omega),
          mul_one]
      have hrest : ∑ i ∈ (Finset.range n).erase d, b i * (i / d) =
          ∑ i ∈ (Finset.range n).erase d, c i * (i / d) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_erase] at hi
        rcases Nat.lt_or_gt_of_ne hi.1 with h | h
        · rw [Nat.div_eq_of_lt h, mul_zero, mul_zero]
        · rw [ih i (by omega)]
      have := hG d (by omega)
      rw [hsplit b, hsplit c, hrest] at this
      omega
  have hbc : b = c := funext fun d => hall n d (by omega)
  subst hbc
  exact ⟨⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩⟩
