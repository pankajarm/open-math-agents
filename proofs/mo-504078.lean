import OMAStatements.S_mo_504078
import Mathlib.Tactic

namespace OMA.S_mo_504078.Proof

private lemma fact_pos (n : ℕ) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

private lemma fact_ne_zero_rat (n : ℕ) : (fact n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (fact_pos n))

private lemma sumFin_eq_finset {A : Type} [CommRing A] (n : ℕ) (f : ℕ → A) :
    sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    rw [sumFin, ih, Finset.sum_range_succ]

private lemma evalPoly_eq_finset {A : Type} [CommRing A] [Algebra ℚ A]
    (coeffs : ℕ → A) (deg : ℕ) (q : ℚ) :
    evalPoly coeffs deg q = ∑ r ∈ Finset.range (deg + 1), (q ^ r) • coeffs r :=
  sumFin_eq_finset (deg + 1) _

private lemma evalPoly_pad {A : Type} [CommRing A] [Algebra ℚ A]
    (coeffs : ℕ → A) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hzero : ∀ r, d₁ < r → coeffs r = 0) (q : ℚ) :
    evalPoly coeffs d₁ q = evalPoly coeffs d₂ q := by
  rw [evalPoly_eq_finset, evalPoly_eq_finset]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))
  intro r hr hnot
  simp only [Finset.mem_range] at hr hnot
  rw [hzero r (by omega), smul_zero]

private def polyMul {A : Type} [CommRing A] (f g : ℕ → A) (r : ℕ) : A :=
  ∑ j ∈ Finset.range (r + 1), f j * g (r - j)

private lemma evalPoly_mul {A : Type} [CommRing A] [Algebra ℚ A]
    (f g : ℕ → A) (d₁ d₂ : ℕ)
    (hf : ∀ r, d₁ < r → f r = 0) (hg : ∀ r, d₂ < r → g r = 0) (q : ℚ) :
    evalPoly f d₁ q * evalPoly g d₂ q = evalPoly (polyMul f g) (d₁ + d₂) q := by
  rw [evalPoly_eq_finset, evalPoly_eq_finset, evalPoly_eq_finset]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  -- Group by i + j = r
  have h1 : ∀ r ∈ Finset.range (d₁ + d₂ + 1),
      (q ^ r) • polyMul f g r =
        ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
          if i + j = r then (q ^ (i + j)) • (f i * g j) else 0 := by
    intro r _
    simp only [polyMul, Finset.smul_sum]
    have hswap : ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        (if i + j = r then (q ^ (i + j)) • (f i * g j) else 0) =
        ∑ i ∈ Finset.range (r + 1), (q ^ r) • (f i * g (r - i)) := by
      -- For each i, inner sum over j is (q^r) • (f i * g (r - i)) if i ≤ r ∧ r - i ≤ d₂, else 0
      have hinner : ∀ i,
          (∑ j ∈ Finset.range (d₂ + 1), if i + j = r then (q ^ (i + j)) • (f i * g j) else 0) =
            if i ≤ r then (q ^ r) • (f i * g (r - i)) else 0 := by
        intro i
        by_cases hir : i ≤ r
        · rw [if_pos hir]
          by_cases hrd : r - i ≤ d₂
          · rw [Finset.sum_eq_single (r - i)]
            · rw [if_pos (by omega), show i + (r - i) = r by omega]
            · intro j _ hne
              rw [if_neg (by omega)]
            · intro hmem
              simp only [Finset.mem_range] at hmem
              omega
          · have hzero : g (r - i) = 0 := hg (r - i) (by omega)
            rw [hzero, mul_zero, smul_zero]
            apply Finset.sum_eq_zero
            intro j hj
            simp only [Finset.mem_range] at hj
            rw [if_neg (by omega)]
        · rw [if_neg hir]
          apply Finset.sum_eq_zero
          intro j _
          rw [if_neg (by omega)]
      simp_rw [hinner]
      -- Now compare ∑ i ∈ range (d₁ + 1), if i ≤ r then ... else 0 with ∑ i ∈ range (r + 1), ...
      by_cases hle : d₁ ≤ r
      · symm
        rw [← Finset.sum_subset (Finset.range_mono (show d₁ + 1 ≤ r + 1 by omega))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_range] at hi
          rw [if_pos (by omega)]
        · intro i hi hnot
          simp only [Finset.mem_range] at hi hnot
          rw [hf i (by omega), zero_mul, smul_zero]
      · rw [← Finset.sum_subset (Finset.range_mono (show r + 1 ≤ d₁ + 1 by omega))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_range] at hi
          rw [if_pos (by omega)]
        · intro i hi hnot
          simp only [Finset.mem_range] at hi hnot
          rw [if_neg (by omega)]
    exact hswap.symm
  conv_rhs => rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

private lemma polyMul_zero_of_gt {A : Type} [CommRing A]
    (f g : ℕ → A) (d₁ d₂ : ℕ)
    (hf : ∀ r, d₁ < r → f r = 0) (hg : ∀ r, d₂ < r → g r = 0)
    (r : ℕ) (hr : d₁ + d₂ < r) : polyMul f g r = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hj
  by_cases h : d₁ < j
  · rw [hf j h, zero_mul]
  · rw [hg (r - j) (by omega), mul_zero]

private lemma polyMul_top {A : Type} [CommRing A]
    (f g : ℕ → A) (d₁ d₂ : ℕ)
    (hf : ∀ r, d₁ < r → f r = 0) (hg : ∀ r, d₂ < r → g r = 0) :
    polyMul f g (d₁ + d₂) = f d₁ * g d₂ := by
  unfold polyMul
  rw [Finset.sum_eq_single d₁]
  · rw [Nat.add_sub_cancel_left]
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    by_cases h : d₁ < j
    · rw [hf j h, zero_mul]
    · rw [hg (d₁ + d₂ - j) (by omega), mul_zero]
  · intro hnot
    simp only [Finset.mem_range] at hnot
    omega

/-! ### Part 1: Mumford-Knudsen expansion by strong induction on `k` -/

private lemma part1_strong {A : Type} [CommRing A] [Algebra ℚ A] (D : GRRDatum A) :
    ∀ k : ℕ, ∃ coeffs : ℕ → A,
      (∀ r, k * (D.relDim + 1) < r → coeffs r = 0) ∧
      (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (D.relDim + 1)) q) ∧
      (0 < D.relDim →
        coeffs (k * (D.relDim + 1)) =
          ((1 : ℚ) / (fact k : ℚ)) •
            (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨fun r => if r = 0 then 1 else 0, ?_, ?_, ?_⟩
      · intro r hr
        have : r ≠ 0 := by omega
        simp [this]
      · intro q
        simp [chernClass, evalPoly, sumFin]
      · intro _
        simp [fact]
    | succ k =>
      -- By IH, for every i ≤ k, we have a polynomial for chernClass D (k - i)
      have hih : ∀ i : Fin (k + 1), ∃ c : ℕ → A,
          (∀ r, (k - i.1) * (D.relDim + 1) < r → c r = 0) ∧
          (∀ q : ℚ, chernClass D (k - i.1) q = evalPoly c ((k - i.1) * (D.relDim + 1)) q) ∧
          (0 < D.relDim →
            c ((k - i.1) * (D.relDim + 1)) =
              ((1 : ℚ) / (fact (k - i.1) : ℚ)) •
                (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ (k - i.1)) :=
        fun i => ih (k - i.1) (by omega)
      choose c hc_zero hc_eval hc_top using hih
      -- Polynomial for powerSum D (i + 1)
      let p (i : Fin (k + 1)) (r : ℕ) : A :=
        if r ≤ D.relDim + (i.1 + 1) then
          ((fact (i.1 + 1) : ℚ) / (fact r : ℚ)) • D.alpha (i.1 + 1) r
        else 0
      have hp_zero : ∀ (i : Fin (k + 1)) r, D.relDim + (i.1 + 1) < r → p i r = 0 := by
        intro i r hr; simp [p, show ¬ (r ≤ D.relDim + (i.1 + 1)) by omega]
      have hp_eval : ∀ (i : Fin (k + 1)) (q : ℚ),
          powerSum D (i.1 + 1) q = evalPoly (p i) (D.relDim + (i.1 + 1)) q := by
        intro i q
        simp only [powerSum, chernChar, evalPoly_eq_finset, sumFin_eq_finset, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [Finset.mem_range] at hr
        simp only [p, if_pos (show r ≤ D.relDim + (i.1 + 1) by omega), smul_smul]
        congr 1
        ring
      -- Degree of term i is (k - i) * (d + 1) + (d + i + 1) ≤ (k + 1) * (d + 1)
      have hdeg_le : ∀ i : Fin (k + 1),
          (k - i.1) * (D.relDim + 1) + (D.relDim + (i.1 + 1)) ≤ (k + 1) * (D.relDim + 1) := by
        intro i
        have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
        have h1 : (k - i.1) * (D.relDim + 1) + i.1 * (D.relDim + 1) = k * (D.relDim + 1) := by
          rw [← add_mul, Nat.sub_add_cancel hi]
        have h2 : i.1 ≤ i.1 * (D.relDim + 1) := Nat.le_mul_of_pos_right i.1 (Nat.succ_pos _)
        have h3 : (k + 1) * (D.relDim + 1) = k * (D.relDim + 1) + (D.relDim + 1) := by ring
        omega
      let coeffs (r : ℕ) : A :=
        ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) •
          ∑ i : Fin (k + 1), ((-1 : ℚ) ^ i.1) • polyMul (c i) (p i) r
      refine ⟨coeffs, ?_, ?_, ?_⟩
      · intro r hr
        simp only [coeffs]
        rw [Finset.sum_eq_zero, smul_zero]
        intro i _
        rw [polyMul_zero_of_gt (c i) (p i) _ _ (hc_zero i) (hp_zero i) r (by
          have := hdeg_le i; omega), smul_zero]
      · intro q
        simp only [chernClass, sumFin_eq_finset, evalPoly_eq_finset, coeffs]
        rw [← Fin.sum_univ_eq_sum_range (f := fun i : ℕ =>
          ((-1 : ℚ) ^ i) • (chernClass D (k - i) q * powerSum D (i + 1) q)) (k + 1)]
        have hpull : ∑ r ∈ Finset.range ((k + 1) * (D.relDim + 1) + 1),
            q ^ r • ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • ∑ i : Fin (k + 1), ((-1 : ℚ) ^ i.1) • polyMul (c i) (p i) r =
            ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • ∑ r ∈ Finset.range ((k + 1) * (D.relDim + 1) + 1),
              ∑ i : Fin (k + 1), q ^ r • ((-1 : ℚ) ^ i.1) • polyMul (c i) (p i) r := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [smul_comm, Finset.smul_sum]
        rw [hpull]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_eval i q, hp_eval i q, evalPoly_mul _ _ _ _ (hc_zero i) (hp_zero i) q]
        rw [evalPoly_pad (polyMul (c i) (p i)) (hdeg_le i)
          (polyMul_zero_of_gt _ _ _ _ (hc_zero i) (hp_zero i)) q]
        rw [evalPoly_eq_finset, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_comm]
      · intro hd
        simp only [coeffs]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · have hdeg0 : (k - (0 : Fin (k + 1)).1) * (D.relDim + 1) +
              (D.relDim + ((0 : Fin (k + 1)).1 + 1)) = (k + 1) * (D.relDim + 1) := by
            simp; ring
          rw [← hdeg0, polyMul_top (c 0) (p 0) _ _ (hc_zero 0) (hp_zero 0)]
          rw [hc_top 0 hd]
          simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_smul, zero_add]
          have hp0 : p 0 (D.relDim + 1) =
              ((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1) := by
            simp [p, fact]
          rw [hp0, smul_mul_assoc, smul_smul, pow_succ]
          congr 1
          have hfk : (fact (k + 1) : ℚ) = ((k + 1 : ℕ) : ℚ) * (fact k : ℚ) := by
            simp [fact]
          rw [hfk]
          ring
        · intro i _ hne
          have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hlt : (k - i.1) * (D.relDim + 1) + (D.relDim + (i.1 + 1)) < (k + 1) * (D.relDim + 1) := by
            have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
            have h1 : (k - i.1) * (D.relDim + 1) + i.1 * (D.relDim + 1) = k * (D.relDim + 1) := by
              rw [← add_mul, Nat.sub_add_cancel hi]
            have h2 : i.1 + 1 ≤ i.1 * (D.relDim + 1) := by nlinarith
            have h3 : (k + 1) * (D.relDim + 1) = k * (D.relDim + 1) + (D.relDim + 1) := by ring
            omega
          rw [polyMul_zero_of_gt (c i) (p i) _ _ (hc_zero i) (hp_zero i) _ hlt, smul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot

/-! ### Part 2: Explicit formula for `c_2(q)` -/

private lemma part2 (A : Type) [CommRing A] [Algebra ℚ A] (D : GRRDatum A) (q : ℚ) :
    chernClass D 2 q =
      ((1 : ℚ) / 2) • (chernChar D 1 q * chernChar D 1 q) - chernChar D 2 q := by
  have hc1 : chernClass D 1 q = chernChar D 1 q := by
    simp [chernClass, sumFin, powerSum, fact]
  have hc0 : chernClass D (1 - 1) q = 1 := by simp [chernClass]
  simp only [chernClass, sumFin, powerSum, fact, hc1, hc0]
  simp only [Nat.cast_one, pow_zero, pow_one, one_smul, zero_add, one_mul, Nat.mul_one]
  rw [smul_add, smul_smul, smul_smul]
  norm_num
  rw [sub_eq_add_neg]

/-! ### Part 3: Sharpness of the degree bound -/

private lemma part3 (d k : ℕ) (hd : 0 < d) (_hk : 0 < k) :
    ∃ D : GRRDatum ℚ, D.relDim = d ∧
      ∃ coeffs : ℕ → ℚ,
        (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (d + 1)) q) ∧
        coeffs (k * (d + 1)) ≠ 0 := by
  let D : GRRDatum ℚ := ⟨d, fun _ _ => 1⟩
  rcases part1_strong D k with ⟨coeffs, _, heval, htop⟩
  refine ⟨D, rfl, coeffs, heval, ?_⟩
  rw [htop hd]
  simp only [D, smul_eq_mul, mul_one]
  have h1 : (1 : ℚ) / (fact k : ℚ) ≠ 0 := div_ne_zero one_ne_zero (fact_ne_zero_rat k)
  have h2 : (1 : ℚ) / (fact (d + 1) : ℚ) ≠ 0 := div_ne_zero one_ne_zero (fact_ne_zero_rat (d + 1))
  exact mul_ne_zero h1 (pow_ne_zero k h2)

end OMA.S_mo_504078.Proof

theorem OMA.solution : type_of% @OMA.S_mo_504078.main :=
  ⟨fun _ _ _ D k => by
      rcases OMA.S_mo_504078.Proof.part1_strong D k with ⟨coeffs, _, heval, htop⟩
      exact ⟨coeffs, heval, htop⟩,
   OMA.S_mo_504078.Proof.part2,
   OMA.S_mo_504078.Proof.part3⟩
