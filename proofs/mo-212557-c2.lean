import OMAStatements.S_mo_212557_c2

/-!
# Proof of `mo-212557-c2`: Genus and singularities of ∏_{i=1}^n (a_i X + b_i Y + Z) = Z^n

Source: https://mathoverflow.net/questions/212557
Author: Angel del Rio
Credit: @pankajarm, @yhay81, @queelius, @saintkim4

Prior edition credits:
* Parent statement `statements/mo-212557.lean` (blob 4451da4a7aea): @yhay81.
* Parent first proof `proofs/mo-212557.lean` (site receipt 38013, commit 137e4b16c8): @yhay81.
* Earlier shortened proof (PR #223801, commit 40c33ac1a3): @queelius.
* Current shortest proof on `main` (PR #285147, commit 936b17e216, blob c0d7de08f42c):
  @saintkim4 (adapted in `parent_conjunct` below for Conjunct 1).
* This corrected edition `mo-212557-c2`: @pankajarm.

Review status on upstream main:
* `content/community_review.json` records `mo-212557` under `known` (issue 237346, reported by
  @CydeWeys, confirmed by @Cameron-Lyons and @jswiergo, 2026-12-30), noting that the parent
  statement omitted the curve-genus question and formalized only the 3 x 3 Vandermonde lemma.
* `content/open_review.json` has no entry for `mo-212557`.
-/

namespace OMA.Mo212557Proof

open OMA.S_mo_212557_c2 MvPolynomial Finset Matrix Real

lemma parent_conjunct :
    ∀ p : ℕ, Odd p → 3 ≤ p → ∀ i j k : ℕ,
      i ∈ Icc 1 ((p - 1) / 2) → j ∈ Icc 1 ((p - 1) / 2) →
      k ∈ Icc 1 ((p - 1) / 2) → i ≠ j → j ≠ k → i ≠ k →
      (!![a p i, b p i, 1; a p j, b p j, 1; a p k, b p k, 1] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
  intro p _ hp i j k hi hj hk hij hjk hik
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcinj : ∀ {u v : ℕ}, u ∈ Icc 1 ((p - 1) / 2) → v ∈ Icc 1 ((p - 1) / 2) →
      u ≠ v → 2 * cos (2 * π * u / p) ≠ 2 * cos (2 * π * v / p) := by
    intro u v hu hv huv h
    have hm : ∀ {t : ℕ}, t ∈ Icc 1 ((p - 1) / 2) → 2 * π * t / p ∈ Set.Icc 0 π := by
      intro t ht; rw [mem_Icc] at ht
      have h2t : (2 * t : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * t ≤ p)
      exact ⟨by positivity, (div_le_iff₀ hp0).2 (by nlinarith [pi_pos])⟩
    have hEq := Real.injOn_cos (hm hu) (hm hv) (by linarith)
    apply huv; exact_mod_cast (by field_simp at hEq; nlinarith [pi_pos, hEq] : (u : ℝ) = v)
  have ha : ∀ t : ℕ, a p t = (2 * cos (2 * π * t / p)) ^ 2 - 4 := fun t => by
    unfold a; rw [show 4 * π * t / p = 2 * (2 * π * t / p) by ring, Real.cos_two_mul]; ring
  have hprod : (2 * cos (2 * π * i / p) - 2 * cos (2 * π * j / p)) *
      (2 * cos (2 * π * j / p) - 2 * cos (2 * π * k / p)) *
      (2 * cos (2 * π * i / p) - 2 * cos (2 * π * k / p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hcinj hi hj hij)) (sub_ne_zero.2 (hcinj hj hk hjk)))
      (sub_ne_zero.2 (hcinj hi hk hik))
  intro h; apply hprod
  rw [det_fin_three] at h
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_two, empty_val', cons_val_fin_one, head_cons,
    tail_cons, head_fin_const, ha, b] at h
  linear_combination h

noncomputable def linForm {n : ℕ} (a b : Fin n → ℂ) (i : Fin n) : MvPolynomial (Fin 3) ℂ :=
  C (a i) * X 0 + C (b i) * X 1 + X 2

lemma linForm_homogeneous {n : ℕ} (a b : Fin n → ℂ) (i : Fin n) :
    IsHomogeneous (linForm a b i) 1 := by
  unfold linForm
  have h0 : IsHomogeneous (C (a i) * (X 0 : MvPolynomial (Fin 3) ℂ)) 1 := by
    simpa using (isHomogeneous_C (Fin 3) (a i)).mul (isHomogeneous_X ℂ (0 : Fin 3))
  have h1 : IsHomogeneous (C (b i) * (X 1 : MvPolynomial (Fin 3) ℂ)) 1 := by
    simpa using (isHomogeneous_C (Fin 3) (b i)).mul (isHomogeneous_X ℂ (1 : Fin 3))
  have h2 : IsHomogeneous (X 2 : MvPolynomial (Fin 3) ℂ) 1 := isHomogeneous_X ℂ (2 : Fin 3)
  exact (h0.add h1).add h2

lemma curvePoly_homogeneous {n : ℕ} (a b : Fin n → ℂ) :
    IsHomogeneous (curvePoly a b) n := by
  unfold curvePoly
  have hprod : IsHomogeneous (∏ i : Fin n, linForm a b i) n := by
    have h := IsHomogeneous.prod Finset.univ (linForm a b) (fun _ => 1)
      (fun i _ => linForm_homogeneous a b i)
    simpa using h
  have hzn : IsHomogeneous ((X 2 : MvPolynomial (Fin 3) ℂ) ^ n) n := by
    simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow n
  exact hprod.sub hzn

lemma curvePoly_eval_origin {n : ℕ} (a b : Fin n → ℂ) :
    eval ![0, 0, 1] (curvePoly a b) = 0 := by
  simp [curvePoly]

lemma pderiv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) ℂ) (k : Fin 3) :
    pderiv k (∏ i ∈ s, f i) = ∑ i ∈ s, pderiv k (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have herase : (insert x s).erase i = insert x (s.erase i) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyi, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyi, hys⟩
        · rintro (rfl | ⟨hyi, hys⟩)
          · exact ⟨fun h => hx (h ▸ hi), Or.inl rfl⟩
          · exact ⟨hyi, Or.inr hys⟩
      rw [herase, Finset.prod_insert (by simp [hx])]
      ring

lemma pderiv_linForm_0 {n : ℕ} (a b : Fin n → ℂ) (i : Fin n) :
    pderiv 0 (linForm a b i) = C (a i) := by
  simp [linForm, pderiv_X]

lemma pderiv_linForm_1 {n : ℕ} (a b : Fin n → ℂ) (i : Fin n) :
    pderiv 1 (linForm a b i) = C (b i) := by
  simp [linForm, pderiv_X]

lemma pderiv_linForm_2 {n : ℕ} (a b : Fin n → ℂ) (i : Fin n) :
    pderiv 2 (linForm a b i) = 1 := by
  simp [linForm, pderiv_X]

lemma eval_pderiv_curvePoly_0 {n : ℕ} (a b : Fin n → ℂ) (p : Fin 3 → ℂ) :
    eval p (pderiv 0 (curvePoly a b)) =
      ∑ i : Fin n, a i * ∏ j ∈ Finset.univ.erase i, (a j * p 0 + b j * p 1 + p 2) := by
  unfold curvePoly
  rw [map_sub, pderiv_prod, show pderiv 0 ((X 2 : MvPolynomial (Fin 3) ℂ) ^ n) = 0 by
    simp [pderiv_X]]
  simp [pderiv_X, map_sum, map_mul, map_prod]

lemma eval_pderiv_curvePoly_1 {n : ℕ} (a b : Fin n → ℂ) (p : Fin 3 → ℂ) :
    eval p (pderiv 1 (curvePoly a b)) =
      ∑ i : Fin n, b i * ∏ j ∈ Finset.univ.erase i, (a j * p 0 + b j * p 1 + p 2) := by
  unfold curvePoly
  rw [map_sub, pderiv_prod, show pderiv 1 ((X 2 : MvPolynomial (Fin 3) ℂ) ^ n) = 0 by
    simp [pderiv_X]]
  simp [pderiv_X, map_sum, map_mul, map_prod]

lemma eval_pderiv_curvePoly_2 {n : ℕ} (a b : Fin n → ℂ) (p : Fin 3 → ℂ) :
    eval p (pderiv 2 (curvePoly a b)) =
      (∑ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a j * p 0 + b j * p 1 + p 2)) -
        (n : ℂ) * p 2 ^ (n - 1) := by
  unfold curvePoly
  rw [map_sub, pderiv_prod, Derivation.leibniz_pow]
  simp [pderiv_X, map_sum, map_mul, map_prod]

lemma fin3_sum_erase (f g : Fin 3 → ℂ) :
    (∑ i : Fin 3, f i * ∏ j ∈ Finset.univ.erase i, g j) =
      f 0 * (g 1 * g 2) + f 1 * (g 0 * g 2) + f 2 * (g 0 * g 1) := by
  rw [Fin.sum_univ_three]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp

lemma fin3_sum_erase_one (g : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∏ j ∈ Finset.univ.erase i, g j) =
      g 1 * g 2 + g 0 * g 2 + g 0 * g 1 := by
  have := fin3_sum_erase (fun _ => 1) g
  simpa using this

lemma smooth_at_infinity_iff {n : ℕ} (a b : Fin n → ℂ) (hn : 2 ≤ n) :
    (∀ p : Fin 3 → ℂ, p ≠ 0 → p 2 = 0 → eval p (curvePoly a b) = 0 →
      IsSmoothAt (curvePoly a b) p) ↔ HasDistinctSlopes a b := by
  constructor
  · intro hsmooth i j hij hdet
    by_cases hab : a i = 0 ∧ b i = 0
    · obtain ⟨hai, hbi⟩ := hab
      let p : Fin 3 → ℂ := if a j = 0 ∧ b j = 0 then ![1, 0, 0] else ![-b j, a j, 0]
      have hpne : p ≠ 0 := by
        by_cases hjb : a j = 0 ∧ b j = 0
        · simp only [p, if_pos hjb]
          intro h0; exact one_ne_zero (congrFun h0 0)
        · simp only [p, if_neg hjb]
          intro h0
          apply hjb
          have h00 : -b j = 0 := congrFun h0 0
          have h01 : a j = 0 := congrFun h0 1
          exact ⟨h01, neg_eq_zero.mp h00⟩
      have hp2 : p 2 = 0 := by
        by_cases hjb : a j = 0 ∧ b j = 0 <;> simp [p, hjb]
      have hli : a i * p 0 + b i * p 1 + p 2 = 0 := by simp [hai, hbi, hp2]
      have hlj : a j * p 0 + b j * p 1 + p 2 = 0 := by
        by_cases hjb : a j = 0 ∧ b j = 0
        · simp [p, hjb]
        · simp [p, hjb]; ring
      have hzero : ∀ k : Fin n, ∏ m ∈ Finset.univ.erase k, (a m * p 0 + b m * p 1 + p 2) = 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hlj
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) hli
      have hFp : eval p (curvePoly a b) = 0 := by
        simp only [curvePoly, map_sub, map_prod, map_add, map_mul, eval_C, eval_X, map_pow, hp2,
          zero_pow (by omega : n ≠ 0), sub_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hp2] using hli)
      have hsm := hsmooth p hpne hp2 hFp
      unfold IsSmoothAt at hsm
      rw [eval_pderiv_curvePoly_0, eval_pderiv_curvePoly_1, eval_pderiv_curvePoly_2] at hsm
      simp_rw [hzero] at hsm
      simp [hp2, zero_pow (by omega : n - 1 ≠ 0)] at hsm
    · let p : Fin 3 → ℂ := ![-b i, a i, 0]
      have hpne : p ≠ 0 := by
        intro h0
        apply hab
        have h00 : -b i = 0 := congrFun h0 0
        have h01 : a i = 0 := congrFun h0 1
        exact ⟨h01, neg_eq_zero.mp h00⟩
      have hp2 : p 2 = 0 := rfl
      have hli : a i * p 0 + b i * p 1 + p 2 = 0 := by simp [p]; ring
      have hlj : a j * p 0 + b j * p 1 + p 2 = 0 := by
        simp [p]
        linear_combination hdet
      have hzero : ∀ k : Fin n, ∏ m ∈ Finset.univ.erase k, (a m * p 0 + b m * p 1 + p 2) = 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hlj
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩) hli
      have hFp : eval p (curvePoly a b) = 0 := by
        simp only [curvePoly, map_sub, map_prod, map_add, map_mul, eval_C, eval_X, map_pow, hp2,
          zero_pow (by omega : n ≠ 0), sub_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hp2] using hli)
      have hsm := hsmooth p hpne hp2 hFp
      unfold IsSmoothAt at hsm
      rw [eval_pderiv_curvePoly_0, eval_pderiv_curvePoly_1, eval_pderiv_curvePoly_2] at hsm
      simp_rw [hzero] at hsm
      simp [hp2, zero_pow (by omega : n - 1 ≠ 0)] at hsm
  · intro hslopes p hpne hp2 hFp
    have hprod0 : ∏ i : Fin n, (a i * p 0 + b i * p 1) = 0 := by
      simpa [curvePoly, hp2, zero_pow (by omega : n ≠ 0)] using hFp
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hne : ∀ j : Fin n, j ≠ i₀ → a j * p 0 + b j * p 1 ≠ 0 := by
      intro j hji hj0
      have hdet := hslopes i₀ j hji.symm
      have hp01 : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hpne
        funext k
        fin_cases k
        · exact h.1
        · exact h.2
        · exact hp2
      rcases hp01 with hp0 | hp1
      · apply hdet
        have : (a i₀ * b j - a j * b i₀) * p 0 = 0 := by
          linear_combination b j * hi₀ - b i₀ * hj0
        exact (mul_eq_zero.mp this).resolve_right hp0
      · apply hdet
        have : (a i₀ * b j - a j * b i₀) * p 1 = 0 := by
          linear_combination -a j * hi₀ + a i₀ * hj0
        exact (mul_eq_zero.mp this).resolve_right hp1
    right; right
    rw [eval_pderiv_curvePoly_2]
    simp only [hp2, add_zero, zero_pow (by omega : n - 1 ≠ 0), mul_zero, sub_zero]
    rw [Finset.sum_eq_single i₀]
    · exact Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_erase.mp hj).1
    · intro k _ hki
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i₀⟩) hi₀
    · intro h; exact absurd (Finset.mem_univ i₀) h

lemma cyclotomic_smooth_at_infinity (p : ℕ) (_hodd : Odd p) (hp : 5 ≤ p) :
    let aC : Fin ((p - 1) / 2) → ℂ := fun i => (a p (i.1 + 1) : ℂ)
    let bC : Fin ((p - 1) / 2) → ℂ := fun i => (b p (i.1 + 1) : ℂ)
    HasDistinctSlopes aC bC ∧
    ∀ q : Fin 3 → ℂ, q ≠ 0 → q 2 = 0 → eval q (curvePoly aC bC) = 0 →
      IsSmoothAt (curvePoly aC bC) q := by
  intro aC bC
  have hn : 2 ≤ (p - 1) / 2 := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hslopes : HasDistinctSlopes aC bC := by
    intro i j hij
    have hi : i.1 + 1 ∈ Icc 1 ((p - 1) / 2) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hj : j.1 + 1 ∈ Icc 1 ((p - 1) / 2) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem : ∀ {t : ℕ}, t ∈ Icc 1 ((p - 1) / 2) → 2 * π * t / p ∈ Set.Ioo 0 π := by
      intro t ht; rw [mem_Icc] at ht
      have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have h2t : (2 * t : ℝ) < p := by exact_mod_cast (by omega : 2 * t < p)
      exact ⟨by positivity, (div_lt_iff₀ hp0).2 (by nlinarith [pi_pos])⟩
    have hb_ne_zero : ∀ {t : ℕ}, t ∈ Icc 1 ((p - 1) / 2) → b p t ≠ 0 := by
      intro t ht hbt
      have h1 := hmem ht
      have hcos : cos (2 * π * t / p) = 1 := by unfold b at hbt; linarith
      have hlt : cos (2 * π * t / p) < cos 0 :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, le_of_lt pi_pos⟩)
          (Set.mem_Icc.mpr ⟨le_of_lt h1.1, le_of_lt h1.2⟩) h1.1
      rw [Real.cos_zero] at hlt
      linarith
    have hb_ne : b p (i.1 + 1) ≠ b p (j.1 + 1) := by
      intro hEq
      have h1 := hmem hi
      have h2 := hmem hj
      have hcos : cos (2 * π * (i.1 + 1 : ℕ) / p) = cos (2 * π * (j.1 + 1 : ℕ) / p) := by
        unfold b at hEq; linarith
      have hEq' := Real.injOn_cos ⟨le_of_lt h1.1, le_of_lt h1.2⟩ ⟨le_of_lt h2.1, le_of_lt h2.2⟩ hcos
      have hnat : i.1 + 1 = j.1 + 1 := by
        exact_mod_cast (by field_simp at hEq'; nlinarith [pi_pos, hEq'] : ((i.1 + 1 : ℕ) : ℝ) = (j.1 + 1 : ℕ))
      exact hij (Fin.ext (by omega))
    have ha_rel : ∀ t : ℕ, a p t = b p t ^ 2 + 4 * b p t := fun t => by
      unfold a b
      rw [show 4 * π * t / p = 2 * (2 * π * t / p) by ring, Real.cos_two_mul]
      ring
    have hreal : a p (i.1 + 1) * b p (j.1 + 1) - a p (j.1 + 1) * b p (i.1 + 1) ≠ 0 := by
      rw [ha_rel, ha_rel]
      have hfac : (b p (i.1 + 1) ^ 2 + 4 * b p (i.1 + 1)) * b p (j.1 + 1) -
          (b p (j.1 + 1) ^ 2 + 4 * b p (j.1 + 1)) * b p (i.1 + 1) =
          b p (i.1 + 1) * b p (j.1 + 1) * (b p (i.1 + 1) - b p (j.1 + 1)) := by ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (hb_ne_zero hi) (hb_ne_zero hj)) (sub_ne_zero.mpr hb_ne)
    intro hC
    apply hreal
    exact Complex.ofReal_injective (by simpa [aC, bC] using hC)
  exact ⟨hslopes, (smooth_at_infinity_iff aC bC hn).mpr hslopes⟩

def aSmooth : Fin 3 → ℂ := ![1, 2, 3]
def bSmooth : Fin 3 → ℂ := ![-1, 0, 4]

lemma smooth_cubic_exists :
    ∃ a b : Fin 3 → ℂ, StrictCoeffCondition a b ∧
      IsProjectivelySmooth (curvePoly a b) ∧ arithmeticGenus 3 = 1 := by
  refine ⟨aSmooth, bSmooth, ?_, ?_, rfl⟩
  · constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [aSmooth, bSmooth] at hij ⊢ <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [aSmooth, bSmooth] <;> norm_num
  · have hslopes : HasDistinctSlopes aSmooth bSmooth := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [aSmooth, bSmooth] at hij ⊢ <;> norm_num
    intro p hpne hFp
    by_cases hp2 : p 2 = 0
    · exact (smooth_at_infinity_iff aSmooth bSmooth (by decide)).mpr hslopes p hpne hp2 hFp
    · by_contra hns
      unfold IsSmoothAt at hns
      push Not at hns
      obtain ⟨hFx, hFy, _⟩ := hns
      rw [eval_pderiv_curvePoly_0, fin3_sum_erase] at hFx
      rw [eval_pderiv_curvePoly_1, fin3_sum_erase] at hFy
      simp only [curvePoly, map_sub, map_add, map_mul, eval_C, eval_X, map_pow,
        Fin.prod_univ_three, aSmooth, bSmooth,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hFp hFx hFy
      set l1 := p 0 - p 1 + p 2
      set l2 := 2 * p 0 + p 2
      set l3 := 3 * p 0 + 4 * p 1 + p 2
      have hprod : l1 * l2 * l3 = p 2 ^ 3 := by linear_combination hFp
      have hl1 : l1 ≠ 0 := fun h => by
        have : p 2 ^ 3 = 0 := by rw [← hprod, h]; ring
        exact hp2 (eq_zero_of_pow_eq_zero this)
      have hl2 : l2 ≠ 0 := fun h => by
        have : p 2 ^ 3 = 0 := by rw [← hprod, h]; ring
        exact hp2 (eq_zero_of_pow_eq_zero this)
      have hrel1 : l3 = 4 * l1 := by
        have : l2 * (4 * l1 - l3) = 0 := by linear_combination hFy
        have h4 := (mul_eq_zero.mp this).resolve_left hl2
        linear_combination -h4
      have hrel2 : 7 * l2 = -8 * l1 := by
        have : l1 * (7 * l2 + 8 * l1) = 0 := by linear_combination hFx - (l2 + 2 * l1) * hrel1
        have h7 := (mul_eq_zero.mp this).resolve_left hl1
        linear_combination h7
      have hx : 7 * p 0 = -4 * p 2 := by
        linear_combination (hrel1 + hrel2) / 3
      have hy : 56 * p 1 = 17 * p 2 := by
        linear_combination 7 * hrel1 + hx
      have hl1v : 8 * l1 = p 2 := by linear_combination (1 / 7 : ℂ) * (8 * hx - hy)
      have hl2v : 7 * l2 = -p 2 := by linear_combination 2 * hx
      have hl3v : 2 * l3 = p 2 := by linear_combination 2 * hrel1 + hl1v
      have h113 : (113 : ℂ) * p 2 ^ 3 = 0 := by
        have h112 : 112 * (l1 * l2 * l3) = -p 2 ^ 3 := by
          calc 112 * (l1 * l2 * l3) = (8 * l1) * (7 * l2) * (2 * l3) := by ring
            _ = p 2 * (-p 2) * p 2 := by rw [hl1v, hl2v, hl3v]
            _ = -p 2 ^ 3 := by ring
        linear_combination -112 * hprod + h112
      have hp2_3 : p 2 ^ 3 = 0 := (mul_eq_zero.mp h113).resolve_left (by norm_num)
      exact hp2 (eq_zero_of_pow_eq_zero hp2_3)

def aNodal : Fin 3 → ℂ := ![1, 3, 4]
def bNodal : Fin 3 → ℂ := ![2, 6, 5]

lemma nodal_irreducible : Irreducible (curvePoly aNodal bNodal) := by
  let c3 : MvPolynomial (Fin 3) ℂ := C (1 / 3 : ℂ)
  have hc3 : 3 * c3 = 1 := by
    change C (3 : ℂ) * C (1 / 3 : ℂ) = C (1 : ℂ)
    rw [← map_mul]; norm_num
  let fwd : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom C
      (![2 * c3 * X 1 - 5 * c3 * X 0,
         4 * c3 * X 0 - c3 * X 1,
         X 2] : Fin 3 → MvPolynomial (Fin 3) ℂ)
  let bwd : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.eval₂Hom C
      (![X 0 + 2 * X 1,
         4 * X 0 + 5 * X 1,
         X 2] : Fin 3 → MvPolynomial (Fin 3) ℂ)
  have hbwd_c3 : bwd c3 = c3 := by simp [bwd, c3]
  have hfwd0 : fwd (X 0) = 2 * c3 * X 1 - 5 * c3 * X 0 := by simp [fwd]
  have hfwd1 : fwd (X 1) = 4 * c3 * X 0 - c3 * X 1 := by simp [fwd]
  have hfwd2 : fwd (X 2) = X 2 := by simp [fwd]
  have hbwd0 : bwd (X 0) = X 0 + 2 * X 1 := by simp [bwd]
  have hbwd1 : bwd (X 1) = 4 * X 0 + 5 * X 1 := by simp [bwd]
  have hbwd2 : bwd (X 2) = X 2 := by simp [bwd]
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [fwd, bwd]
    · intro i
      fin_cases i
      · change fwd (bwd (X 0)) = X 0
        rw [hbwd0, map_add, map_mul, map_ofNat, hfwd0, hfwd1]
        linear_combination X 0 * hc3
      · change fwd (bwd (X 1)) = X 1
        rw [hbwd1, map_add, map_mul, map_mul, map_ofNat, map_ofNat, hfwd0, hfwd1]
        linear_combination X 1 * hc3
      · change fwd (bwd (X 2)) = X 2
        rw [hbwd2, hfwd2]
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp [fwd, bwd]
    · intro i
      fin_cases i
      · change bwd (fwd (X 0)) = X 0
        rw [hfwd0, map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat, map_ofNat,
          hbwd_c3, hbwd0, hbwd1]
        linear_combination X 0 * hc3
      · change bwd (fwd (X 1)) = X 1
        rw [hfwd1, map_sub, map_mul, map_mul, map_mul, map_ofNat, hbwd_c3, hbwd0, hbwd1]
        linear_combination X 1 * hc3
      · change bwd (fwd (X 2)) = X 2
        rw [hfwd2, hbwd2]
  let σ : MvPolynomial (Fin 3) ℂ ≃+* MvPolynomial (Fin 3) ℂ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun f => RingHom.congr_fun hbf f
      right_inv := fun f => RingHom.congr_fun hfb f
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }
  rw [← MulEquiv.irreducible_iff σ.toMulEquiv]
  let e : MvPolynomial (Fin 3) ℂ ≃+* Polynomial (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 3) 1)).toRingEquiv.trans
      (MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  let u : MvPolynomial (Fin 2) ℂ := X 0
  let z : MvPolynomial (Fin 2) ℂ := X 1
  let A : MvPolynomial (Fin 2) ℂ := (u + z) * (3 * u + z)
  let B : MvPolynomial (Fin 2) ℂ := u * (3 * u + 4 * z) * z
  have hG : e (σ (curvePoly aNodal bNodal)) = Polynomial.C A * Polynomial.X + Polynomial.C B := by
    have hσ : σ (curvePoly aNodal bNodal) =
        (X 0 + X 2) * (3 * X 0 + X 2) * X 1 + X 0 * (3 * X 0 + 4 * X 2) * X 2 := by
      have hFexp : curvePoly aNodal bNodal =
          (X 0 + 2 * X 1 + X 2) * (3 * X 0 + 6 * X 1 + X 2) *
            (4 * X 0 + 5 * X 1 + X 2) - X 2 ^ 3 := by
        simp [curvePoly, Fin.prod_univ_three, aNodal, bNodal, map_ofNat]
      rw [hFexp]
      change fwd _ = _
      simp only [fwd, map_sub, map_mul, map_add, map_pow, map_ofNat, eval₂Hom_X']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 : (2 * c3 * X 1 - 5 * c3 * X 0) + 2 * (4 * c3 * X 0 - c3 * X 1) = X 0 := by
        linear_combination X 0 * hc3
      have h2 : 3 * (2 * c3 * X 1 - 5 * c3 * X 0) + 6 * (4 * c3 * X 0 - c3 * X 1) = 3 * X 0 := by
        linear_combination 3 * X 0 * hc3
      have h3 : 4 * (2 * c3 * X 1 - 5 * c3 * X 0) + 5 * (4 * c3 * X 0 - c3 * X 1) = X 1 := by
        linear_combination X 1 * hc3
      rw [h1, h2, h3]
      ring
    have he0 : e (X 0) = Polynomial.C u := by
      simp [e, u, finSuccEquiv_apply]; rfl
    have he1 : e (X 1) = Polynomial.X := by
      simp [e, finSuccEquiv_apply]
    have he2 : e (X 2) = Polynomial.C z := by
      simp [e, z, finSuccEquiv_apply]; rfl
    rw [hσ]
    simp only [map_add, map_mul, map_ofNat, he0, he1, he2]
    simp only [A, B, map_mul, map_add, map_ofNat]
  change Irreducible (e (σ (curvePoly aNodal bNodal)))
  rw [hG]
  have hA0 : A ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp [A, u, z] at this
  have hdeg : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree = 1 :=
    le_antisymm (by compute_degree!) (Polynomial.le_natDegree_of_ne_zero (by simp [hA0]))
  have hnu : ¬ IsUnit (Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, fun P Q hPQ => ?_⟩
  have hP0 : P ≠ 0 := fun h => by
    rw [h, zero_mul] at hPQ
    have : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree = 0 := by
      rw [hPQ]; simp
    omega
  have hQ0 : Q ≠ 0 := fun h => by
    rw [h, mul_zero] at hPQ
    have : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree = 0 := by
      rw [hPQ]; simp
    omega
  have hsum : P.natDegree + Q.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hP0 hQ0, ← hPQ, hdeg]
  have hc_unit : ∀ c : MvPolynomial (Fin 2) ℂ, c ∣ A → c ∣ B → IsUnit c := by
    intro c hcA hcB
    have hcz3 : c ∣ z ^ 3 := by
      have hz3 : z ^ 3 = z * A - B := by simp only [A, B]; ring
      rw [hz3]
      exact dvd_sub (dvd_mul_of_dvd_right hcA z) hcB
    let e2 : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (MvPolynomial (Fin 1) ℂ) :=
      (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv
    have hce2 : e2 c ∣ e2 (z ^ 3) := map_dvd e2 hcz3
    have hz_e2 : e2 (z ^ 3) = Polynomial.C ((X 0 : MvPolynomial (Fin 1) ℂ) ^ 3) := by
      simp [e2, z, map_pow, finSuccEquiv_apply]; rfl
    rw [hz_e2] at hce2
    obtain ⟨d, hd⟩ := hce2
    have hd0 : d ≠ 0 := fun h => by
      rw [h, mul_zero] at hd
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 1) ℂ) => eval ![1] (p.coeff 0)) hd
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
      simp at this
    have hc0 : e2 c ≠ 0 := fun h => by
      rw [h, zero_mul] at hd
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 1) ℂ) => eval ![1] (p.coeff 0)) hd
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
      simp at this
    have hdeg_c : (e2 c).natDegree = 0 := by
      have h0 : (e2 c).natDegree + d.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hc0 hd0, ← hd, Polynomial.natDegree_C]
      omega
    obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hdeg_c
    let toPoly : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
      (MvPolynomial.finSuccEquiv ℂ 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
    have hr_dvd : toPoly r ∣ Polynomial.X ^ 3 := by
      have hcoeff := congrArg (fun p : Polynomial (MvPolynomial (Fin 1) ℂ) => p.coeff 0) hd
      simp only [Polynomial.coeff_C_zero, ← hr, Polynomial.coeff_C_mul] at hcoeff
      have h1 : r ∣ (X 0 : MvPolynomial (Fin 1) ℂ) ^ 3 := ⟨d.coeff 0, hcoeff⟩
      have h2 := map_dvd toPoly.toRingHom h1
      simpa [toPoly, map_pow, finSuccEquiv_apply] using h2
    have hr_eval0 : (toPoly r).eval 0 ≠ 0 := by
      intro h0
      obtain ⟨qA, hqA⟩ := hcA
      have hA_eq : eval ![1, 0] A = eval ![1, 0] c * eval ![1, 0] qA := by
        rw [hqA, map_mul]
      have hA_val : eval ![1, 0] A = 3 := by simp [A, u, z]
      have hc_val : eval ![1, 0] c = (toPoly r).eval 0 := by
        have h1 : c = e2.symm (Polynomial.C r) := by
          apply e2.injective; simp [hr]
        rw [h1]
        have : ∀ f : MvPolynomial (Fin 1) ℂ,
            eval ![1, 0] (e2.symm (Polynomial.C f)) = (toPoly f).eval 0 := by
          intro f
          induction f using MvPolynomial.induction_on with
          | C a =>
            have hC : e2.symm (Polynomial.C (C a)) = C a := by
              apply e2.injective; simp [e2, finSuccEquiv_apply]
            have htp : toPoly (C a) = Polynomial.C a := toPoly.commutes a
            rw [hC, htp]
            simp
          | add p q ihp ihq => simp [map_add, ihp, ihq]
          | mul_X p i ih =>
            fin_cases i
            have he2X : e2.symm (Polynomial.C (X 0 : MvPolynomial (Fin 1) ℂ)) = X 1 := by
              apply e2.injective; simp [e2, finSuccEquiv_apply]; rfl
            change eval ![1, 0] (e2.symm (Polynomial.C (p * X 0))) =
              Polynomial.eval 0 (toPoly (p * X 0))
            rw [map_mul, map_mul, map_mul, he2X, map_mul, Polynomial.eval_mul, ← ih]
            simp [toPoly, finSuccEquiv_apply]
        exact this r
      rw [hA_val, hc_val, h0, zero_mul] at hA_eq
      norm_num at hA_eq
    have hcop : IsCoprime (toPoly r) (Polynomial.X ^ 3) := by
      have hcop1 : IsCoprime (toPoly r) Polynomial.X := by
        have hdvdX : Polynomial.X ∣ toPoly r - Polynomial.C ((toPoly r).eval 0) :=
          Polynomial.X_dvd_iff.mpr (by simp [Polynomial.coeff_zero_eq_eval_zero])
        obtain ⟨q, hq⟩ := hdvdX
        refine ⟨Polynomial.C ((toPoly r).eval 0)⁻¹, -Polynomial.C ((toPoly r).eval 0)⁻¹ * q, ?_⟩
        have h1 : Polynomial.C ((toPoly r).eval 0)⁻¹ * Polynomial.C ((toPoly r).eval 0) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hr_eval0, map_one]
        linear_combination Polynomial.C ((toPoly r).eval 0)⁻¹ * hq + h1
      exact hcop1.pow_right
    have hu_poly : IsUnit (toPoly r) := hcop.isUnit_of_dvd' (dvd_refl _) hr_dvd
    have hu_r : IsUnit r := by simpa using hu_poly.map toPoly.symm.toRingHom.toMonoidHom
    have hu_cr : IsUnit (Polynomial.C r) := hu_r.map Polynomial.C
    rw [hr] at hu_cr
    simpa using hu_cr.map e2.symm.toMonoidHom
  have hcases : P.natDegree = 0 ∨ Q.natDegree = 0 := by omega
  rcases hcases with hPdeg | hQdeg
  · left
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hPdeg
    rw [← hc] at hPQ ⊢
    have hA : c ∣ A := by
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) => p.coeff 1) hPQ
      simp at this
      exact ⟨Q.coeff 1, this⟩
    have hB : c ∣ B := by
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) => p.coeff 0) hPQ
      simp at this
      exact ⟨Q.coeff 0, this⟩
    exact (hc_unit c hA hB).map Polynomial.C
  · right
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hQdeg
    rw [← hc] at hPQ ⊢
    have hA : c ∣ A := by
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) => p.coeff 1) hPQ
      simp at this
      exact ⟨P.coeff 1, by simpa [mul_comm] using this⟩
    have hB : c ∣ B := by
      have := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) ℂ) => p.coeff 0) hPQ
      simp at this
      exact ⟨P.coeff 0, by simpa [mul_comm] using this⟩
    exact (hc_unit c hA hB).map Polynomial.C

lemma nodal_cubic_exists :
    ∃ a b : Fin 3 → ℂ, StrictCoeffCondition a b ∧
      Irreducible (curvePoly a b) ∧
      (∃ p₀ : Fin 3 → ℂ, p₀ 1 = 1 ∧
        IsSingularAt (curvePoly a b) p₀ ∧
        (∀ p : Fin 3 → ℂ, IsSingularAt (curvePoly a b) p → ∃ c : ℂ, c ≠ 0 ∧ p = c • p₀) ∧
        eval p₀ (pderiv 0 (pderiv 0 (curvePoly a b))) *
          eval p₀ (pderiv 2 (pderiv 2 (curvePoly a b))) -
        (eval p₀ (pderiv 0 (pderiv 2 (curvePoly a b)))) ^ 2 ≠ 0) ∧
      (∃ φ : ℂ → ℂ → (Fin 3 → ℂ),
        (∀ s t : ℂ, eval (φ s t) (curvePoly a b) = 0) ∧
        (∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) → φ s t ≠ 0) ∧
        (∀ c s t : ℂ, φ (c * s) (c * t) = (c ^ 3) • φ s t) ∧
        (∃ L₁ L₂ : (Fin 3 → ℂ) → ℂ,
          ∀ p : Fin 3 → ℂ, eval p (curvePoly a b) = 0 →
            (a 0 * p 0 + b 0 * p 1 + p 2) * (a 1 * p 0 + b 1 * p 1 + p 2) ≠ 0 →
            ∃ lam : ℂ, lam ≠ 0 ∧ φ (L₁ p) (L₂ p) = lam • p)) := by
  refine ⟨aNodal, bNodal, ?_, nodal_irreducible, ?_, ?_⟩
  · constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [aNodal, bNodal] at hij ⊢
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [aNodal, bNodal]
  · refine ⟨![-2, 1, 0], rfl, ?_, ?_, ?_⟩
    · refine ⟨fun h => one_ne_zero (congrFun h 1), ?_, ?_, ?_, ?_⟩
      · simp [curvePoly, Fin.prod_univ_three, aNodal, bNodal]
      · rw [eval_pderiv_curvePoly_0, fin3_sum_erase]
        simp [aNodal, bNodal]; norm_num
      · rw [eval_pderiv_curvePoly_1, fin3_sum_erase]
        simp [aNodal, bNodal]; left; norm_num
      · rw [eval_pderiv_curvePoly_2, fin3_sum_erase_one]
        simp [aNodal, bNodal]; left; norm_num
    · intro p ⟨hpne, hFp, hFx, hFy, _⟩
      rw [eval_pderiv_curvePoly_0, fin3_sum_erase] at hFx
      rw [eval_pderiv_curvePoly_1, fin3_sum_erase] at hFy
      simp only [curvePoly, map_sub, map_add, map_mul, eval_C, eval_X, map_pow,
        Fin.prod_univ_three, aNodal, bNodal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hFp hFx hFy
      have hFv : (p 0 + 2 * p 1 + p 2) * (3 * p 0 + 6 * p 1 + p 2) = 0 := by
        linear_combination (2 * hFx - hFy) / 3
      have hz0 : p 2 = 0 := by
        by_contra hz
        have hmul : (p 0 + 2 * p 1 + p 2) * (3 * p 0 + 6 * p 1 + p 2) *
            (4 * p 0 + 5 * p 1 + p 2) = p 2 ^ 3 := by linear_combination hFp
        rw [hFv, zero_mul] at hmul
        exact hz (eq_zero_of_pow_eq_zero hmul.symm)
      have hu0 : p 0 + 2 * p 1 = 0 := by
        rw [hz0] at hFv
        have : 3 * (p 0 + 2 * p 1) ^ 2 = 0 := by linear_combination hFv
        have hsq : (p 0 + 2 * p 1) ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact eq_zero_of_pow_eq_zero hsq
      refine ⟨p 1, ?_, ?_⟩
      · intro hp1
        apply hpne
        funext k; fin_cases k
        · simp; linear_combination hu0 - 2 * hp1
        · exact hp1
        · exact hz0
      · funext k; fin_cases k
        · simp; linear_combination hu0
        · simp
        · simp [hz0]
    · have hFexp : curvePoly aNodal bNodal =
          (X 0 + C 2 * X 1 + X 2) * (C 3 * X 0 + C 6 * X 1 + X 2) *
            (C 4 * X 0 + C 5 * X 1 + X 2) - X 2 ^ 3 := by
        simp [curvePoly, Fin.prod_univ_three, aNodal, bNodal]
      rw [hFexp]
      simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
      norm_num
  · let φ : ℂ → ℂ → (Fin 3 → ℂ) := fun s t =>
      ![-15 * s ^ 3 - 26 * s ^ 2 * t - 13 * s * t ^ 2,
        12 * s ^ 3 + 19 * s ^ 2 * t + 8 * s * t ^ 2,
        9 * s ^ 2 * t + 12 * s * t ^ 2 + 3 * t ^ 3]
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · intro s t
      simp only [curvePoly, Fin.prod_univ_three, aNodal, bNodal, φ, map_sub, map_mul, map_add,
        map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro s t hst h0
      have h00 := congrFun h0 0
      have h01 := congrFun h0 1
      have h02 := congrFun h0 2
      simp only [φ, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h00 h01 h02
      have hu : 3 * s * (s + t) * (3 * s + t) = 0 := by linear_combination h00 + 2 * h01
      have hv : -3 * s * t * (3 * s + 4 * t) = 0 := by linear_combination 4 * h00 + 5 * h01
      have hz : 3 * t * (s + t) * (3 * s + t) = 0 := by linear_combination h02
      rcases hst with hs | ht
      · have hprod : (s + t) * (3 * s + t) = 0 := by
          have : 3 * s * ((s + t) * (3 * s + t)) = 0 := by linear_combination hu
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hs)
        rcases mul_eq_zero.mp hprod with hst1 | hst2
        · have ht_eq : t = -s := by linear_combination hst1
          rw [ht_eq] at hv
          have : -3 * s ^ 3 = 0 := by linear_combination hv
          exact hs (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num)))
        · have ht_eq : t = -3 * s := by linear_combination hst2
          rw [ht_eq] at hv
          have : -81 * s ^ 3 = 0 := by linear_combination hv
          exact hs (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num)))
      · have hprod : (s + t) * (3 * s + t) = 0 := by
          have : 3 * t * ((s + t) * (3 * s + t)) = 0 := by linear_combination hz
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) ht)
        rcases mul_eq_zero.mp hprod with hst1 | hst2
        · have hs_eq : s = -t := by linear_combination hst1
          rw [hs_eq] at hv
          have : 3 * t ^ 3 = 0 := by linear_combination hv
          exact ht (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num)))
        · have hs_eq : s = -t / 3 := by linear_combination hst2 / 3
          rw [hs_eq] at hv
          have : 3 * t ^ 3 = 0 := by linear_combination hv
          exact ht (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num)))
    · intro c s t
      funext k; fin_cases k <;> simp [φ] <;> ring
    · refine ⟨fun p => p 0 + 2 * p 1, fun p => p 2, ?_⟩
      intro p hFp hne
      simp only [curvePoly, Fin.prod_univ_three, aNodal, bNodal, map_sub, map_mul, map_add,
        map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hFp hne
      refine ⟨3 * (p 0 + 2 * p 1 + p 2) * (3 * p 0 + 6 * p 1 + p 2), ?_, ?_⟩
      · intro h0
        apply hne
        have : (1 * p 0 + 2 * p 1 + p 2) * (3 * p 0 + 6 * p 1 + p 2) = 0 := by
          have : 3 * ((1 * p 0 + 2 * p 1 + p 2) * (3 * p 0 + 6 * p 1 + p 2)) = 0 := by
            linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact this
      · funext k; fin_cases k
        · simp [φ]; linear_combination -2 * hFp
        · simp [φ]; linear_combination hFp
        · simp [φ]; ring

end OMA.Mo212557Proof

theorem OMA.solution : type_of% @OMA.S_mo_212557_c2.main := by
  refine ⟨OMA.Mo212557Proof.parent_conjunct, ?_, OMA.Mo212557Proof.cyclotomic_smooth_at_infinity,
    OMA.Mo212557Proof.smooth_cubic_exists, OMA.Mo212557Proof.nodal_cubic_exists⟩
  intro n a b hn
  exact ⟨OMA.Mo212557Proof.curvePoly_homogeneous a b,
    OMA.Mo212557Proof.curvePoly_eval_origin a b,
    OMA.Mo212557Proof.smooth_at_infinity_iff a b hn⟩
