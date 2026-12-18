import OMAStatements.S_mo_158286
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA_mo_158286

open OMA.S_mo_158286 MvPolynomial

private lemma X_sub_X_ne_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (X i : MvPolynomial (Fin n) ℤ) - X j ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun k : Fin n => if k = i then (1 : ℤ) else 0)) h
  simp [hij.symm] at hev

private lemma actAdj_invol {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (actAdj i hi f) = f := by
  simp only [actAdj, rename_rename]
  have hcomp : (swapAdj i hi ∘ swapAdj i hi) = id := by
    ext x
    simp [swapAdj]
  rw [hcomp, rename_id]
  rfl

private lemma actAdj_mul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g := map_mul _ f g

private lemma actAdj_sub {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (f g : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (f - g) = actAdj i hi f - actAdj i hi g := map_sub _ f g

private lemma actAdj_sum {n : ℕ} {ι : Type*} (i : Fin n) (hi : i.val + 1 < n)
    (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℤ) :
    actAdj i hi (∑ x ∈ s, g x) = ∑ x ∈ s, actAdj i hi (g x) := map_sum _ g s

private lemma actAdj_X_sub_X {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    actAdj i hi (X i - X ⟨i.val + 1, hi⟩) = -(X i - X ⟨i.val + 1, hi⟩) := by
  simp [actAdj, swapAdj]

private lemma monomial_mul_X {n : ℕ} (d : Fin n →₀ ℕ) (k : Fin n) :
    (X k : MvPolynomial (Fin n) ℤ) * monomial d 1 = monomial (d.update k (d k + 1)) 1 := by
  rw [X, monomial_mul, one_mul]
  refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun m => ?_)
  by_cases hm : m = k
  · subst hm; simp [Finsupp.single_eq_same, add_comm]
  · simp [Finsupp.update_apply, hm, Finsupp.single_eq_of_ne (Ne.symm hm)]

private lemma mapDomain_swapAdj {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    Finsupp.mapDomain (swapAdj i hi) d = (d.update i (d ⟨i.val + 1, hi⟩)).update ⟨i.val + 1, hi⟩ (d i) := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  ext m
  rw [Finsupp.mapDomain_equiv_apply]
  by_cases h1 : m = ⟨i.val + 1, hi⟩
  · subst h1
    simp [swapAdj, Equiv.swap_apply_right]
  · by_cases h2 : m = i
    · subst h2
      simp [swapAdj, Equiv.swap_apply_left, h1]
    · simp [swapAdj, Equiv.swap_apply_of_ne_of_ne h2 h1, h1, h2]

private lemma telescope_sum {n : ℕ} (i j : Fin n) (hij : i ≠ j) (d : Fin n →₀ ℕ) (b : ℕ) :
    ∀ k : ℕ,
      (X i - X j : MvPolynomial (Fin n) ℤ) *
        ∑ r ∈ Finset.range k,
          monomial ((d.update i (b + k - 1 - r)).update j (b + r)) (1 : ℤ) =
      monomial ((d.update i (b + k)).update j b) (1 : ℤ) -
        monomial ((d.update i b).update j (b + k)) (1 : ℤ) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ r ∈ Finset.range k,
        monomial ((d.update i (b + (k + 1) - 1 - r)).update j (b + r)) (1 : ℤ) =
        X i * ∑ r ∈ Finset.range k,
          monomial ((d.update i (b + k - 1 - r)).update j (b + r)) (1 : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [monomial_mul_X]
      refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun m => ?_)
      by_cases hm1 : m = j
      · subst hm1; simp [hij.symm]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]; omega
        · simp [hm1, hm2]
    rw [hshift]
    have hmul : (X i - X j : MvPolynomial (Fin n) ℤ) *
        (X i * ∑ r ∈ Finset.range k,
          monomial ((d.update i (b + k - 1 - r)).update j (b + r)) (1 : ℤ)) =
        X i * ((X i - X j) * ∑ r ∈ Finset.range k,
          monomial ((d.update i (b + k - 1 - r)).update j (b + r)) (1 : ℤ)) := by ring
    rw [hmul, ih, mul_sub, monomial_mul_X, monomial_mul_X, sub_mul, monomial_mul_X, monomial_mul_X]
    have heq1 : ((d.update i (b + k)).update j b).update i
        (((d.update i (b + k)).update j b) i + 1) = (d.update i (b + (k + 1))).update j b := by
      ext m
      by_cases hm1 : m = j
      · subst hm1; simp [hij.symm]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]; omega
        · simp [hm1, hm2]
    have hsub : b + (k + 1) - 1 - k = b := by omega
    have heq2 : ((d.update i b).update j (b + k)).update i
        (((d.update i b).update j (b + k)) i + 1) =
        ((d.update i (b + (k + 1) - 1 - k)).update j (b + k)).update i
        (((d.update i (b + (k + 1) - 1 - k)).update j (b + k)) i + 1) := by
      rw [hsub]
    have heq3 : ((d.update i (b + (k + 1) - 1 - k)).update j (b + k)).update j
        (((d.update i (b + (k + 1) - 1 - k)).update j (b + k)) j + 1) =
        (d.update i b).update j (b + (k + 1)) := by
      rw [hsub]
      ext m
      by_cases hm1 : m = j
      · subst hm1; simp [Nat.add_assoc]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
    rw [heq1, heq2, heq3]
    ring

private lemma fundamental_monomial {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) (d : Fin n →₀ ℕ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d =
      monomial d (1 : ℤ) - actAdj i hi (monomial d (1 : ℤ)) := by
  have hact : actAdj i hi (monomial d (1 : ℤ)) =
      monomial ((d.update i (d ⟨i.val + 1, hi⟩)).update ⟨i.val + 1, hi⟩ (d i)) (1 : ℤ) := by
    simp only [actAdj, rename_monomial, mapDomain_swapAdj]
  rw [hact]
  simp only [dividedDiffMonomial]
  set j : Fin n := ⟨i.val + 1, hi⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  split_ifs with h1 h2
  · have hk : d j + (d i - d j) = d i := by omega
    have ht := telescope_sum i j hij d (d j) (d i - d j)
    rw [hk] at ht
    have hd_eq : (d.update i (d i)).update j (d j) = d := by
      ext m
      by_cases hm1 : m = j
      · subst hm1; simp [Nat.add_assoc]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
    rw [hd_eq] at ht
    exact ht
  · have hk : d i + (d j - d i) = d j := by omega
    have ht := telescope_sum j i hij.symm d (d i) (d j - d i)
    rw [hk] at ht
    have hcomm : ∀ (x y : ℕ), (d.update j x).update i y = (d.update i y).update j x := by
      intro x y; ext m
      by_cases hm1 : m = j
      · subst hm1; simp [hij.symm]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
    have hsum_eq : ∑ r ∈ Finset.range (d j - d i),
        monomial ((d.update i (d i + r)).update j (d j - 1 - r)) (1 : ℤ) =
        ∑ r ∈ Finset.range (d j - d i),
        monomial ((d.update j (d j - 1 - r)).update i (d i + r)) (1 : ℤ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcomm]
    rw [hsum_eq, mul_neg]
    have hneg : (X i - X j : MvPolynomial (Fin n) ℤ) *
        ∑ r ∈ Finset.range (d j - d i),
          monomial ((d.update j (d j - 1 - r)).update i (d i + r)) (1 : ℤ) =
        -((X j - X i) * ∑ r ∈ Finset.range (d j - d i),
          monomial ((d.update j (d j - 1 - r)).update i (d i + r)) (1 : ℤ)) := by ring
    rw [hneg, neg_neg, ht, hcomm, hcomm]
    have hd_eq : (d.update i (d i)).update j (d j) = d := by
      ext m
      by_cases hm1 : m = j
      · subst hm1; simp [Nat.add_assoc]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
    rw [hd_eq]
  · have heq : d i = d j := by omega
    have hd_eq : (d.update i (d j)).update j (d i) = d := by
      ext m
      by_cases hm1 : m = j
      · subst hm1; simp [heq]
      · by_cases hm2 : m = i
        · subst hm2; simp [hm1, heq]
        · simp [hm1, hm2]
    rw [hd_eq, sub_self, mul_zero]

private lemma fundamental {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f = f - actAdj i hi f := by
  simp only [dividedDiff, Finset.mul_sum]
  have hL : ∑ d ∈ f.support, (X i - X ⟨i.val + 1, hi⟩) * (C (f.coeff d) * dividedDiffMonomial i hi d) =
      ∑ d ∈ f.support, C (f.coeff d) * ((X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d) := by
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hL]
  have hR : ∀ d ∈ f.support,
      C (f.coeff d) * ((X i - X ⟨i.val + 1, hi⟩) * dividedDiffMonomial i hi d) =
      monomial d (f.coeff d) - actAdj i hi (monomial d (f.coeff d)) := by
    intro d _
    rw [fundamental_monomial i hi d, mul_sub]
    have h1 : C (f.coeff d) * monomial d (1 : ℤ) = monomial d (f.coeff d) := by
      rw [C_mul_monomial, mul_one]
    have h2 : C (f.coeff d) * actAdj i hi (monomial d (1 : ℤ)) =
        actAdj i hi (monomial d (f.coeff d)) := by
      rw [← h1, actAdj_mul]
      simp [actAdj]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hR, Finset.sum_sub_distrib]
  have hf : ∑ d ∈ f.support, monomial d (f.coeff d) = f := f.as_sum.symm
  have hact : ∑ d ∈ f.support, actAdj i hi (monomial d (f.coeff d)) = actAdj i hi f := by
    rw [← actAdj_sum, hf]
  rw [hf, hact]

private lemma dividedDiff_eq_of_mul {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f q : MvPolynomial (Fin n) ℤ)
    (h : (X i - X ⟨i.val + 1, hi⟩) * q = f - actAdj i hi f) :
    dividedDiff i hi f = q := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero i ⟨i.val + 1, hi⟩ (by intro heq; have := congrArg Fin.val heq; simp at this)
  exact mul_left_cancel₀ hne ((fundamental i hi f).trans h.symm)

private lemma kernel_iff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi f = 0 ↔ actAdj i hi f = f := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero i ⟨i.val + 1, hi⟩ (by intro heq; have := congrArg Fin.val heq; simp at this)
  constructor
  · intro h
    have hf := fundamental i hi f
    rw [h, mul_zero] at hf
    exact (sub_eq_zero.mp hf.symm).symm
  · intro h
    apply dividedDiff_eq_of_mul
    rw [mul_zero, h, sub_self]

private lemma actAdj_dividedDiff {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    actAdj i hi (dividedDiff i hi f) = dividedDiff i hi f := by
  have hne : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero i ⟨i.val + 1, hi⟩ (by intro heq; have := congrArg Fin.val heq; simp at this)
  apply mul_left_cancel₀ hne
  have h1 := congrArg (actAdj i hi) (fundamental i hi f)
  rw [actAdj_mul, actAdj_X_sub_X, actAdj_sub, actAdj_invol] at h1
  rw [fundamental i hi f]
  have h2 : (X i - X ⟨i.val + 1, hi⟩) * actAdj i hi (dividedDiff i hi f) =
      -(actAdj i hi f - f) := by
    rw [← h1]; ring
  rw [h2]; ring

private lemma nilpotent {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff i hi f) = 0 :=
  (kernel_iff i hi _).mpr (actAdj_dividedDiff i hi f)

private lemma twisted_leibniz {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (f * g) =
      dividedDiff i hi f * g + actAdj i hi f * dividedDiff i hi g := by
  apply dividedDiff_eq_of_mul
  have hf := fundamental i hi f
  have hg := fundamental i hi g
  have hmul : actAdj i hi (f * g) = actAdj i hi f * actAdj i hi g := by
    simp [actAdj]
  rw [hmul, mul_add]
  have h1 : (X i - X ⟨i.val + 1, hi⟩) * (dividedDiff i hi f * g) = (f - actAdj i hi f) * g := by
    rw [← mul_assoc, hf]
  have h2 : (X i - X ⟨i.val + 1, hi⟩) * (actAdj i hi f * dividedDiff i hi g) =
      actAdj i hi f * (g - actAdj i hi g) := by
    rw [mul_left_comm, hg]
  rw [h1, h2]; ring

private lemma symm_pullout {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (f g : MvPolynomial (Fin n) ℤ) (hf : actAdj i hi f = f) :
    dividedDiff i hi (f * g) = f * dividedDiff i hi g := by
  rw [twisted_leibniz, (kernel_iff i hi f).mpr hf, zero_mul, zero_add, hf]

private lemma distant_comm {n : ℕ} (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n)
    (hij : i.val + 1 < j.val) (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi (dividedDiff j hj f) = dividedDiff j hj (dividedDiff i hi f) := by
  have hne_i : (X i - X ⟨i.val + 1, hi⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero i ⟨i.val + 1, hi⟩ (by intro h; have := congrArg Fin.val h; simp at this)
  have hne_j : (X j - X ⟨j.val + 1, hj⟩ : MvPolynomial (Fin n) ℤ) ≠ 0 :=
    X_sub_X_ne_zero j ⟨j.val + 1, hj⟩ (by intro h; have := congrArg Fin.val h; simp at this)
  have hact_i_X : actAdj i hi (X j - X ⟨j.val + 1, hj⟩) = X j - X ⟨j.val + 1, hj⟩ := by
    have h1 : j ≠ i := by intro h; subst h; omega
    have h2 : j ≠ ⟨i.val + 1, hi⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h3 : (⟨j.val + 1, hj⟩ : Fin n) ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h4 : (⟨j.val + 1, hj⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [actAdj, swapAdj, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hact_j_X : actAdj j hj (X i - X ⟨i.val + 1, hi⟩) = X i - X ⟨i.val + 1, hi⟩ := by
    have h1 : i ≠ j := by intro h; subst h; omega
    have h2 : i ≠ ⟨j.val + 1, hj⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h3 : (⟨i.val + 1, hi⟩ : Fin n) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h4 : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨j.val + 1, hj⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [actAdj, swapAdj, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hact_comm : ∀ g : MvPolynomial (Fin n) ℤ, actAdj i hi (actAdj j hj g) = actAdj j hj (actAdj i hi g) := by
    intro g
    simp only [actAdj, rename_rename]
    refine congrArg (fun σ => MvPolynomial.rename σ g) (funext fun x => ?_)
    simp only [Function.comp_apply, swapAdj]
    have h1 : i ≠ j := by intro h; subst h; omega
    have h2 : i ≠ ⟨j.val + 1, hj⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h3 : (⟨i.val + 1, hi⟩ : Fin n) ≠ j := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h4 : (⟨i.val + 1, hi⟩ : Fin n) ≠ ⟨j.val + 1, hj⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    by_cases hx1 : x = i
    · subst hx1
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
    · by_cases hx2 : x = ⟨i.val + 1, hi⟩
      · subst hx2
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      · by_cases hx3 : x = j
        · subst hx3
          simp [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
        · by_cases hx4 : x = ⟨j.val + 1, hj⟩
          · subst hx4
            simp [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx3 hx4]
  apply mul_left_cancel₀ (mul_ne_zero hne_i hne_j)
  have hL : ((X i - X ⟨i.val + 1, hi⟩) * (X j - X ⟨j.val + 1, hj⟩)) *
      dividedDiff i hi (dividedDiff j hj f) =
      f - actAdj j hj f - actAdj i hi f + actAdj i hi (actAdj j hj f) := by
    calc ((X i - X ⟨i.val + 1, hi⟩) * (X j - X ⟨j.val + 1, hj⟩)) *
          dividedDiff i hi (dividedDiff j hj f)
        = (X j - X ⟨j.val + 1, hj⟩) *
            ((X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi (dividedDiff j hj f)) := by ring
      _ = (X j - X ⟨j.val + 1, hj⟩) * (dividedDiff j hj f - actAdj i hi (dividedDiff j hj f)) := by
            rw [fundamental i hi]
      _ = (X j - X ⟨j.val + 1, hj⟩) * dividedDiff j hj f -
            actAdj i hi ((X j - X ⟨j.val + 1, hj⟩) * dividedDiff j hj f) := by
            rw [mul_sub, actAdj_mul, hact_i_X]
      _ = (f - actAdj j hj f) - actAdj i hi (f - actAdj j hj f) := by rw [fundamental j hj]
      _ = f - actAdj j hj f - actAdj i hi f + actAdj i hi (actAdj j hj f) := by
            rw [actAdj_sub]; ring
  have hR : ((X i - X ⟨i.val + 1, hi⟩) * (X j - X ⟨j.val + 1, hj⟩)) *
      dividedDiff j hj (dividedDiff i hi f) =
      f - actAdj i hi f - actAdj j hj f + actAdj j hj (actAdj i hi f) := by
    calc ((X i - X ⟨i.val + 1, hi⟩) * (X j - X ⟨j.val + 1, hj⟩)) *
          dividedDiff j hj (dividedDiff i hi f)
        = (X i - X ⟨i.val + 1, hi⟩) *
            ((X j - X ⟨j.val + 1, hj⟩) * dividedDiff j hj (dividedDiff i hi f)) := by ring
      _ = (X i - X ⟨i.val + 1, hi⟩) * (dividedDiff i hi f - actAdj j hj (dividedDiff i hi f)) := by
            rw [fundamental j hj]
      _ = (X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f -
            actAdj j hj ((X i - X ⟨i.val + 1, hi⟩) * dividedDiff i hi f) := by
            rw [mul_sub, actAdj_mul, hact_j_X]
      _ = (f - actAdj i hi f) - actAdj j hj (f - actAdj i hi f) := by rw [fundamental i hi]
      _ = f - actAdj i hi f - actAdj j hj f + actAdj j hj (actAdj i hi f) := by
            rw [actAdj_sub]; ring
  rw [hL, hR, hact_comm]
  ring

private lemma braid_rel {n : ℕ} (i : Fin n) (hi1 : i.val + 1 < n) (hi2 : i.val + 2 < n)
    (f : MvPolynomial (Fin n) ℤ) :
    dividedDiff i hi1 (dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1 f)) =
      dividedDiff ⟨i.val + 1, hi1⟩ hi2 (dividedDiff i hi1
        (dividedDiff ⟨i.val + 1, hi1⟩ hi2 f)) := by
  set j : Fin n := ⟨i.val + 1, hi1⟩
  set k : Fin n := ⟨i.val + 2, hi2⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j, k] at this
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [k] at this
  have hne1 : (X i - X j : MvPolynomial (Fin n) ℤ) ≠ 0 := X_sub_X_ne_zero i j hij
  have hne2 : (X j - X k : MvPolynomial (Fin n) ℤ) ≠ 0 := X_sub_X_ne_zero j k hjk
  have hne3 : (X i - X k : MvPolynomial (Fin n) ℤ) ≠ 0 := X_sub_X_ne_zero i k hik
  have hsi_jk : actAdj i hi1 (X j - X k) = X i - X k := by
    simp [actAdj, swapAdj, j, k, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hsj_ij : actAdj j hi2 (X i - X j) = X i - X k := by
    simp [actAdj, swapAdj, j, k, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hsi_sj_ij : actAdj i hi1 (actAdj j hi2 (X i - X j)) = X j - X k := by
    rw [hsj_ij]
    simp [actAdj, swapAdj, j, k, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hsj_si_jk : actAdj j hi2 (actAdj i hi1 (X j - X k)) = X i - X j := by
    rw [hsi_jk]
    simp [actAdj, swapAdj, j, k, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hbraid_act : actAdj i hi1 (actAdj j hi2 (actAdj i hi1 f)) =
      actAdj j hi2 (actAdj i hi1 (actAdj j hi2 f)) := by
    simp only [actAdj, rename_rename]
    refine congrArg (fun σ => MvPolynomial.rename σ f) (funext fun x => ?_)
    simp only [Function.comp_apply, swapAdj]
    by_cases hx1 : x = i
    · subst hx1
      simp [j, k, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    · by_cases hx2 : x = j
      · subst hx2
        simp [j, k, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      · by_cases hx3 : x = k
        · subst hx3
          simp [j, k, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
        · simp [j, k, Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx2 hx3]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hne1 hne2) hne3)
  have hL : ((X i - X j) * (X j - X k) * (X i - X k)) *
      dividedDiff i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f)) =
      f - actAdj i hi1 f - actAdj j hi2 f + actAdj j hi2 (actAdj i hi1 f) +
      actAdj i hi1 (actAdj j hi2 f) - actAdj i hi1 (actAdj j hi2 (actAdj i hi1 f)) := by
    have hstep1 : (X i - X j) * dividedDiff i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f)) =
        dividedDiff j hi2 (dividedDiff i hi1 f) -
        actAdj i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f)) := fundamental i hi1 _
    have hstep2 : (X j - X k) * dividedDiff j hi2 (dividedDiff i hi1 f) =
        dividedDiff i hi1 f - actAdj j hi2 (dividedDiff i hi1 f) := fundamental j hi2 _
    have hstep3 : (X i - X k) * actAdj i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f)) =
        dividedDiff i hi1 f - actAdj i hi1 (actAdj j hi2 (dividedDiff i hi1 f)) := by
      rw [← hsi_jk]
      have hm := congrArg (actAdj i hi1) hstep2
      simp only [actAdj_mul, actAdj_sub, actAdj_dividedDiff] at hm ⊢
      exact hm
    have hstep4 : (X i - X k) * actAdj j hi2 (dividedDiff i hi1 f) =
        actAdj j hi2 f - actAdj j hi2 (actAdj i hi1 f) := by
      rw [← hsj_ij]
      have hm := congrArg (actAdj j hi2) (fundamental i hi1 f)
      simp only [actAdj_mul, actAdj_sub] at hm ⊢
      exact hm
    have hstep5 : (X j - X k) * actAdj i hi1 (actAdj j hi2 (dividedDiff i hi1 f)) =
        actAdj i hi1 (actAdj j hi2 f) - actAdj i hi1 (actAdj j hi2 (actAdj i hi1 f)) := by
      rw [← hsi_sj_ij]
      have hm := congrArg (actAdj i hi1) (congrArg (actAdj j hi2) (fundamental i hi1 f))
      simp only [actAdj_mul, actAdj_sub] at hm ⊢
      exact hm
    have hstep6 := fundamental i hi1 f
    calc ((X i - X j) * (X j - X k) * (X i - X k)) *
          dividedDiff i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f))
        = (X i - X k) * ((X j - X k) * dividedDiff j hi2 (dividedDiff i hi1 f)) -
          (X j - X k) * ((X i - X k) * actAdj i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f))) := by
            rw [show ((X i - X j) * (X j - X k) * (X i - X k)) *
                dividedDiff i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f)) =
                (X j - X k) * (X i - X k) * ((X i - X j) *
                dividedDiff i hi1 (dividedDiff j hi2 (dividedDiff i hi1 f))) by ring]
            rw [hstep1]; ring
      _ = (X i - X k) * (dividedDiff i hi1 f - actAdj j hi2 (dividedDiff i hi1 f)) -
          (X j - X k) * (dividedDiff i hi1 f - actAdj i hi1 (actAdj j hi2 (dividedDiff i hi1 f))) := by
            rw [hstep2, hstep3]
      _ = (X i - X j) * dividedDiff i hi1 f -
          (X i - X k) * actAdj j hi2 (dividedDiff i hi1 f) +
          (X j - X k) * actAdj i hi1 (actAdj j hi2 (dividedDiff i hi1 f)) := by ring
      _ = (f - actAdj i hi1 f) - (actAdj j hi2 f - actAdj j hi2 (actAdj i hi1 f)) +
          (actAdj i hi1 (actAdj j hi2 f) - actAdj i hi1 (actAdj j hi2 (actAdj i hi1 f))) := by
            rw [hstep6, hstep4, hstep5]
      _ = f - actAdj i hi1 f - actAdj j hi2 f + actAdj j hi2 (actAdj i hi1 f) +
          actAdj i hi1 (actAdj j hi2 f) - actAdj i hi1 (actAdj j hi2 (actAdj i hi1 f)) := by ring
  have hR : ((X i - X j) * (X j - X k) * (X i - X k)) *
      dividedDiff j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f)) =
      f - actAdj j hi2 f - actAdj i hi1 f + actAdj i hi1 (actAdj j hi2 f) +
      actAdj j hi2 (actAdj i hi1 f) - actAdj j hi2 (actAdj i hi1 (actAdj j hi2 f)) := by
    have hstep1 : (X j - X k) * dividedDiff j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f)) =
        dividedDiff i hi1 (dividedDiff j hi2 f) -
        actAdj j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f)) := fundamental j hi2 _
    have hstep2 : (X i - X j) * dividedDiff i hi1 (dividedDiff j hi2 f) =
        dividedDiff j hi2 f - actAdj i hi1 (dividedDiff j hi2 f) := fundamental i hi1 _
    have hstep3 : (X i - X k) * actAdj j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f)) =
        dividedDiff j hi2 f - actAdj j hi2 (actAdj i hi1 (dividedDiff j hi2 f)) := by
      rw [← hsj_ij]
      have hm := congrArg (actAdj j hi2) hstep2
      simp only [actAdj_mul, actAdj_sub, actAdj_dividedDiff] at hm ⊢
      exact hm
    have hstep4 : (X i - X k) * actAdj i hi1 (dividedDiff j hi2 f) =
        actAdj i hi1 f - actAdj i hi1 (actAdj j hi2 f) := by
      rw [← hsi_jk]
      have hm := congrArg (actAdj i hi1) (fundamental j hi2 f)
      simp only [actAdj_mul, actAdj_sub] at hm ⊢
      exact hm
    have hstep5 : (X i - X j) * actAdj j hi2 (actAdj i hi1 (dividedDiff j hi2 f)) =
        actAdj j hi2 (actAdj i hi1 f) - actAdj j hi2 (actAdj i hi1 (actAdj j hi2 f)) := by
      rw [← hsj_si_jk]
      have hm := congrArg (actAdj j hi2) (congrArg (actAdj i hi1) (fundamental j hi2 f))
      simp only [actAdj_mul, actAdj_sub] at hm ⊢
      exact hm
    have hstep6 := fundamental j hi2 f
    calc ((X i - X j) * (X j - X k) * (X i - X k)) *
          dividedDiff j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f))
        = (X i - X k) * ((X i - X j) * dividedDiff i hi1 (dividedDiff j hi2 f)) -
          (X i - X j) * ((X i - X k) * actAdj j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f))) := by
            rw [show ((X i - X j) * (X j - X k) * (X i - X k)) *
                dividedDiff j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f)) =
                (X i - X j) * (X i - X k) * ((X j - X k) *
                dividedDiff j hi2 (dividedDiff i hi1 (dividedDiff j hi2 f))) by ring]
            rw [hstep1]; ring
      _ = (X i - X k) * (dividedDiff j hi2 f - actAdj i hi1 (dividedDiff j hi2 f)) -
          (X i - X j) * (dividedDiff j hi2 f - actAdj j hi2 (actAdj i hi1 (dividedDiff j hi2 f))) := by
            rw [hstep2, hstep3]
      _ = (X j - X k) * dividedDiff j hi2 f -
          (X i - X k) * actAdj i hi1 (dividedDiff j hi2 f) +
          (X i - X j) * actAdj j hi2 (actAdj i hi1 (dividedDiff j hi2 f)) := by ring
      _ = (f - actAdj j hi2 f) - (actAdj i hi1 f - actAdj i hi1 (actAdj j hi2 f)) +
          (actAdj j hi2 (actAdj i hi1 f) - actAdj j hi2 (actAdj i hi1 (actAdj j hi2 f))) := by
            rw [hstep6, hstep4, hstep5]
      _ = f - actAdj j hi2 f - actAdj i hi1 f + actAdj i hi1 (actAdj j hi2 f) +
          actAdj j hi2 (actAdj i hi1 f) - actAdj j hi2 (actAdj i hi1 (actAdj j hi2 f)) := by ring
  rw [hL, hR, hbraid_act]
  ring

-- Part 2: Explicit S_4 Schubert polynomials via dividedDiff_eq_of_mul
private lemma d4_0_staircase4 :
    d4_0 staircase4 = X 0 ^ 2 * X 1 ^ 2 * X 2 := by
  apply dividedDiff_eq_of_mul
  simp [staircase4, actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma d4_1_staircase4 :
    d4_1 staircase4 = X 0 ^ 3 * X 1 * X 2 := by
  apply dividedDiff_eq_of_mul
  simp [staircase4, actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_3241 : S4_3241 = X 0 ^ 2 * X 1 * X 2 := by
  rw [S4_3241, d4_0_staircase4]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_3412 : S4_3412 = X 0 ^ 2 * X 1 ^ 2 := by
  rw [S4_3412, d4_0_staircase4]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_4213 : S4_4213 = X 0 ^ 3 * X 1 := by
  rw [S4_4213, d4_1_staircase4]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_3214 : S4_3214 = X 0 ^ 2 * X 1 := by
  rw [S4_3214, eq_S4_3241]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_2341 : S4_2341 = X 0 * X 1 * X 2 := by
  rw [S4_2341, eq_S4_3241]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma d4_0_d4_1_staircase4 :
    d4_0 (d4_1 staircase4) = (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2) * X 2 := by
  rw [d4_1_staircase4]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_2413 : S4_2413 = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2 := by
  rw [S4_2413, d4_0_d4_1_staircase4]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_3142 : S4_3142 = X 0 ^ 2 * (X 1 + X 2) := by
  rw [S4_3142, eq_S4_3412]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_4123 : S4_4123 = X 0 ^ 3 := by
  rw [S4_4123, eq_S4_4213]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_2314 : S4_2314 = X 0 * X 1 := by
  rw [S4_2314, eq_S4_3214]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_3124 : S4_3124 = X 0 ^ 2 := by
  rw [S4_3124, eq_S4_3214]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_1423 : S4_1423 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  rw [S4_1423, eq_S4_4123]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_2143 : S4_2143 = X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 := by
  rw [S4_2143, eq_S4_2413]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_1324 : S4_1324 = X 0 + X 1 := by
  rw [S4_1324, eq_S4_3124]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S4_2134 : S4_2134 = X 0 := by
  rw [S4_2134, eq_S4_2314]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma part2 :
    S4_2134 * S4_1324 = S4_2314 + S4_3124 ∧
    S4_1324 * S4_1324 = S4_1423 + S4_2314 ∧
    S4_1324 * S4_2143 = S4_2341 + S4_2413 + S4_3142 + S4_4123 ∧
    S4_2143 * S4_2314 = S4_3241 + S4_3412 + S4_4213 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_S4_2134, eq_S4_1324, eq_S4_2314, eq_S4_3124]; ring
  · rw [eq_S4_1324, eq_S4_1423, eq_S4_2314]; ring
  · rw [eq_S4_1324, eq_S4_2143, eq_S4_2341, eq_S4_2413, eq_S4_3142, eq_S4_4123]; ring
  · rw [eq_S4_2143, eq_S4_2314, eq_S4_3241, eq_S4_3412, eq_S4_4213]; ring

-- Part 3: Explicit S_3 Schubert polynomials and ℤ-linear independence
private lemma eq_S3_321 : S3_321 = X 0 ^ 2 * X 1 := rfl

private lemma eq_S3_231 : S3_231 = X 0 * X 1 := by
  rw [S3_231, eq_S3_321]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S3_312 : S3_312 = X 0 ^ 2 := by
  rw [S3_312, eq_S3_321]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S3_213 : S3_213 = X 0 := by
  rw [S3_213, eq_S3_231]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S3_132 : S3_132 = X 0 + X 1 := by
  rw [S3_132, eq_S3_312]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj, Equiv.swap_apply_def]; ring

private lemma eq_S3_123 : S3_123 = 1 := by
  rw [S3_123, eq_S3_213]
  apply dividedDiff_eq_of_mul
  simp [actAdj, swapAdj]

private lemma part3 (c₁ c₂ c₃ c₄ c₅ c₆ : ℤ)
    (h : C c₁ * S3_123 + C c₂ * S3_213 + C c₃ * S3_132 +
         C c₄ * S3_231 + C c₅ * S3_312 + C c₆ * S3_321 = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  rw [eq_S3_123, eq_S3_213, eq_S3_132, eq_S3_231, eq_S3_312, eq_S3_321] at h
  have hev : ∀ a b : ℤ,
      c₁ + c₂ * a + c₃ * (a + b) + c₄ * (a * b) + c₅ * a ^ 2 + c₆ * (a ^ 2 * b) = 0 := by
    intro a b
    have := congrArg (MvPolynomial.eval (fun k : Fin 3 => if k = 0 then a else if k = 1 then b else 0)) h
    simpa using this
  have h00 := hev 0 0
  have h01 := hev 0 1
  have h10 := hev 1 0
  have hm10 := hev (-1) 0
  have h11 := hev 1 1
  have hm11 := hev (-1) 1
  omega

end OMA_mo_158286

theorem OMA.solution : type_of% @OMA.S_mo_158286.main := by
  exact ⟨⟨fun _ => OMA_mo_158286.fundamental, fun _ => OMA_mo_158286.kernel_iff,
    fun _ => OMA_mo_158286.nilpotent, fun _ => OMA_mo_158286.twisted_leibniz,
    fun _ => OMA_mo_158286.symm_pullout, fun _ => OMA_mo_158286.distant_comm,
    fun _ => OMA_mo_158286.braid_rel⟩, OMA_mo_158286.part2, OMA_mo_158286.part3⟩
