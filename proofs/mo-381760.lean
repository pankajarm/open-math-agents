import OMAStatements.S_mo_381760

open scoped BigOperators

namespace OMA.S_mo_381760

/-! ### Helper lemmas for `dot`, `stdBasis`, and linear maps -/

private lemma dot_comm {K : Type*} [CommRing K] {m : ℕ} (u v : Fin m → K) :
    dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

private lemma dot_add_left {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_mul (u i) (v i) (w i)

private lemma dot_add_right {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

private lemma dot_sub_left {K : Type*} [CommRing K] {m : ℕ} (u v w : Fin m → K) :
    dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => sub_mul (u i) (v i) (w i)

private lemma dot_smul_left {K : Type*} [CommRing K] {m : ℕ} (c : K) (u v : Fin m → K) :
    dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => mul_assoc c (u i) (v i)

private lemma dot_smul_right {K : Type*} [CommRing K] {m : ℕ} (c : K) (u v : Fin m → K) :
    dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma dot_stdBasis_right {K : Type*} [CommRing K] {m : ℕ} (u : Fin m → K) (i : Fin m) :
    dot u (stdBasis i) = u i := by
  unfold dot stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isLinearMap_zero {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) : L 0 = 0 := by
  have h := hL.2 0 0
  have hz1 : (0 : K) • (0 : Fin m → K) = 0 := by funext i; simp
  have hz2 : (0 : K) • L 0 = 0 := by funext i; simp
  rw [hz1, hz2] at h; exact h

private lemma isLinearMap_neg {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) (X : Fin m → K) :
    L (-X) = -L X :=
  eq_neg_of_add_eq_zero_left (by rw [← hL.1, neg_add_cancel, isLinearMap_zero hL])

private lemma isLinearMap_sub {K : Type*} [CommRing K] {m : ℕ}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) (X Y : Fin m → K) :
    L (X - Y) = L X - L Y :=
  eq_sub_of_add_eq (by rw [← hL.1, sub_add_cancel])

private lemma isLinearMap_sum {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    {L : (Fin m → K) → (Fin m → K)} (hL : isLinearMap L) (s : Finset ι) (f : ι → Fin m → K) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isLinearMap_zero hL]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hL.1, ih, Finset.sum_insert ha]

private lemma isSkewSymm_eq_neg {K : Type*} [CommRing K] {m : ℕ}
    {D : (Fin m → K) → (Fin m → K)} (hD : isSkewSymm D) (X Y : Fin m → K) :
    dot (D X) Y = -dot X (D Y) :=
  eq_neg_of_add_eq_zero_left (hD X Y)

/-! ### Part 1: Gordon-Wilson normal modification -/

private lemma part1 {K : Type*} [CommRing K] {m : ℕ}
    {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hLie : isLieAlgebra br) (hMod : isNormalMod br φ) :
    isLieAlgebra (modBracket br φ) ∧
    (∀ X Y Z, φ (modBracket br φ X Y) Z = 0) := by
  rcases hLie with ⟨⟨hbrR, hbrL⟩, hbrSelf, hbrJac⟩
  rcases hMod with ⟨⟨hφR, hφL⟩, hφDer, hφBr, hφφ0, hφComm⟩
  have hbr_addR : ∀ A B C, br A (B + C) = br A B + br A C := fun A B C => (hbrR A).1 B C
  have hbr_smulR : ∀ c A B, br A (c • B) = c • br A B := fun c A B => (hbrR A).2 c B
  have hbr_addL : ∀ A B C, br (A + B) C = br A C + br B C := fun A B C => (hbrL C).1 A B
  have hbr_smulL : ∀ c A B, br (c • A) B = c • br A B := fun c A B => (hbrL B).2 c A
  have hbr_subL : ∀ A B C, br (A - B) C = br A C - br B C := fun A B C => isLinearMap_sub (hbrL C) A B
  have hφ_addR : ∀ A B C, φ A (B + C) = φ A B + φ A C := fun A B C => (hφR A).1 B C
  have hφ_smulR : ∀ c A B, φ A (c • B) = c • φ A B := fun c A B => (hφR A).2 c B
  have hφ_subR : ∀ A B C, φ A (B - C) = φ A B - φ A C := fun A B C => isLinearMap_sub (hφR A) B C
  have hφ_addL : ∀ A B C, φ (A + B) C = φ A C + φ B C := fun A B C => (hφL C).1 A B
  have hφ_smulL : ∀ c A B, φ (c • A) B = c • φ A B := fun c A B => (hφL B).2 c A
  have hφ_subL : ∀ A B C, φ (A - B) C = φ A C - φ B C := fun A B C => isLinearMap_sub (hφL C) A B
  have hφMod : ∀ X Y Z, φ (modBracket br φ X Y) Z = 0 := by
    intro X Y Z
    unfold modBracket
    rw [hφ_subL, hφ_addL, hφBr, hφφ0, hφφ0, add_zero, sub_zero]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hφMod⟩
  · intro X
    refine ⟨fun Y Z => ?_, fun c Y => ?_⟩
    · dsimp only [modBracket]
      rw [hbr_addR, hφ_addR, hφ_addL]
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, neg_add_rev,
        add_assoc, add_comm, add_left_comm]
    · dsimp only [modBracket]
      rw [hbr_smulR, hφ_smulR, hφ_smulL]
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub]
  · intro Y
    refine ⟨fun X Z => ?_, fun c X => ?_⟩
    · dsimp only [modBracket]
      rw [hbr_addL, hφ_addL, hφ_addR]
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, neg_add_rev,
        add_assoc, add_comm, add_left_comm]
    · dsimp only [modBracket]
      rw [hbr_smulL, hφ_smulL, hφ_smulR]
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub]
  · intro X
    unfold modBracket
    rw [hbrSelf X, zero_add, sub_self]
  · intro X Y Z
    have hexp : ∀ A B C,
        modBracket br φ (modBracket br φ A B) C =
        br (br A B) C + br (φ A B) C - br (φ B A) C -
          φ C (br A B) - φ C (φ A B) + φ C (φ B A) := by
      intro A B C
      change br (modBracket br φ A B) C + φ (modBracket br φ A B) C - φ C (modBracket br φ A B) = _
      rw [hφMod A B C, add_zero]
      unfold modBracket
      rw [hbr_subL, hbr_addL, hφ_subR, hφ_addR]
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg, neg_add_rev,
        neg_neg, add_assoc, add_comm, add_left_comm]
    rw [hexp X Y Z, hexp Y Z X, hexp Z X Y]
    rw [(hφDer Z).2 X Y, (hφDer X).2 Y Z, (hφDer Y).2 Z X]
    have hanti : ∀ A B, br A B = -br B A := by
      intro A B
      have h0 := hbrSelf (A + B)
      rw [hbr_addL, hbr_addR, hbr_addR, hbrSelf A, hbrSelf B, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have h4 : br (φ Y X) Z = -br Z (φ Y X) := hanti _ _
    have h5 : br (φ Z Y) X = -br X (φ Z Y) := hanti _ _
    have h6 : br (φ X Z) Y = -br Y (φ X Z) := hanti _ _
    have hc1 : φ Z (φ X Y) = φ X (φ Z Y) := hφComm Z X Y
    have hc2 : φ X (φ Y Z) = φ Y (φ X Z) := hφComm X Y Z
    have hc3 : φ Y (φ Z X) = φ Z (φ Y X) := hφComm Y Z X
    funext i
    have hjac := congrFun (hbrJac X Y Z) i
    simp only [Pi.add_apply, Pi.zero_apply] at hjac
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    have h4i := congrFun h4 i; have h5i := congrFun h5 i; have h6i := congrFun h6 i
    have hc1i := congrFun hc1 i; have hc2i := congrFun hc2 i; have hc3i := congrFun hc3 i
    simp only [Pi.neg_apply] at h4i h5i h6i
    rw [h4i, h5i, h6i, hc1i, hc2i, hc3i]
    have hcancel : ∀ (j1 j2 j3 a1 a2 a3 b1 b2 b3 c1 c2 c3 : K),
        j1 + j2 + j3 = 0 →
        (j1 + a1 - -b1 - (a3 + b2) - c1 + c3) +
        (j2 + a2 - -b2 - (a1 + b3) - c2 + c1) +
        (j3 + a3 - -b3 - (a2 + b1) - c3 + c2) = 0 := by
      intro j1 j2 j3 a1 a2 a3 b1 b2 b3 c1 c2 c3 hj
      have hsub :
          (j1 + a1 - -b1 - (a3 + b2) - c1 + c3) +
          (j2 + a2 - -b2 - (a1 + b3) - c2 + c1) +
          (j3 + a3 - -b3 - (a2 + b1) - c3 + c2) =
          (j1 + j2 + j3) +
          ((a1 + -a1) + (a2 + -a2) + (a3 + -a3)) +
          ((b1 + -b1) + (b2 + -b2) + (b3 + -b3)) +
          ((c1 + -c1) + (c2 + -c2) + (c3 + -c3)) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
      rw [hsub, hj, add_neg_cancel, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, add_neg_cancel, add_neg_cancel]
      simp only [add_zero]
    exact hcancel _ _ _ _ _ _ _ _ _ _ _ _ hjac

/-! ### Part 2: Levi-Civita shift and Riemann curvature invariance -/

private lemma half_add_self {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K) :
    (1 / 2 : K) * (a + a) = a := by
  have h2 : (2 : K) ≠ 0 := ne_of_gt zero_lt_two
  rw [← two_mul, one_div, inv_mul_cancel_left₀ h2]

private lemma dot_leviCivita {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hbr : isBilinearOp br)
    (X Y W : Fin m → K) :
    dot (leviCivita br X Y) W =
      (1 / 2 : K) * (dot (br X Y) W - dot (br Y W) X + dot (br W X) Y) := by
  unfold dot leviCivita
  have h1 : ∑ i : Fin m,
      (1 / 2 : K) * (dot (br X Y) (stdBasis i) - dot (br Y (stdBasis i)) X +
        dot (br (stdBasis i) X) Y) * W i =
      (1 / 2 : K) * (∑ i : Fin m,
        (dot (br X Y) (W i • stdBasis i) - dot (br Y (W i • stdBasis i)) X +
          dot (br (W i • stdBasis i) X) Y)) := by
    have hsmulR : ∀ c u v, br u (c • v) = c • br u v := fun c u v => (hbr.1 u).2 c v
    have hsmulL : ∀ c u v, br (c • u) v = c • br u v := fun c u v => (hbr.2 v).2 c u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsmulR, hsmulL, dot_smul_right, dot_smul_left, dot_smul_left]
    rw [mul_assoc, mul_comm _ (W i), mul_add, mul_sub]
  rw [h1]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → Fin m → K) (j : Fin m),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    intro s f j; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
  have hW : ∑ i : Fin m, W i • stdBasis i = W := by
    funext j
    rw [hsum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, stdBasis]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum_dot_r : ∀ (u : Fin m → K) (s : Finset (Fin m)) (f : Fin m → Fin m → K),
      ∑ i ∈ s, dot u (f i) = dot u (∑ i ∈ s, f i) := by
    intro u s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [dot]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_right, ih]
  have hsum_dot_l : ∀ (u : Fin m → K) (s : Finset (Fin m)) (f : Fin m → Fin m → K),
      ∑ i ∈ s, dot (f i) u = dot (∑ i ∈ s, f i) u := by
    intro u s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [dot]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih]
  rw [hsum_dot_r, hW, hsum_dot_l, ← isLinearMap_sum (hbr.1 Y), hW,
    hsum_dot_l, ← isLinearMap_sum (hbr.2 X), hW]
  rfl

private lemma leviCivita_add_left {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hbr : isBilinearOp br)
    (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 + X2) Y = leviCivita br X1 Y + leviCivita br X2 Y := by
  funext i
  simp only [leviCivita, Pi.add_apply, (hbr.2 Y).1, (hbr.1 (stdBasis i)).1,
    dot_add_left, dot_add_right]
  rw [← mul_add]
  congr 1
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]

private lemma leviCivita_sub_left {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hbr : isBilinearOp br)
    (X1 X2 Y : Fin m → K) :
    leviCivita br (X1 - X2) Y = leviCivita br X1 Y - leviCivita br X2 Y :=
  eq_sub_of_add_eq (by rw [← leviCivita_add_left hbr, sub_add_cancel])

private lemma leviCivita_add_right {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hbr : isBilinearOp br)
    (X Y1 Y2 : Fin m → K) :
    leviCivita br X (Y1 + Y2) = leviCivita br X Y1 + leviCivita br X Y2 := by
  funext i
  simp only [leviCivita, Pi.add_apply, (hbr.1 X).1, (hbr.2 (stdBasis i)).1,
    dot_add_left, dot_add_right]
  rw [← mul_add]
  congr 1
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]

private lemma leviCivita_modBracket {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hSkew : ∀ X, isSkewSymm (φ X)) (X Y : Fin m → K) :
    leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y := by
  funext i
  simp only [leviCivita, modBracket, Pi.add_apply, dot_add_left, dot_sub_left]
  have hs1 : dot (φ Y X) (stdBasis i) = -dot X (φ Y (stdBasis i)) :=
    isSkewSymm_eq_neg (hSkew Y) X (stdBasis i)
  have hs2 : dot (φ Y (stdBasis i)) X = dot X (φ Y (stdBasis i)) := dot_comm _ _
  have hs3 : dot (φ (stdBasis i) Y) X = -dot Y (φ (stdBasis i) X) :=
    isSkewSymm_eq_neg (hSkew (stdBasis i)) Y X
  have hs4 : dot (φ (stdBasis i) X) Y = dot Y (φ (stdBasis i) X) := dot_comm _ _
  have hs5 : dot (φ X (stdBasis i)) Y = -dot (stdBasis i) (φ X Y) :=
    isSkewSymm_eq_neg (hSkew X) (stdBasis i) Y
  have hs6 : dot (stdBasis i) (φ X Y) = dot (φ X Y) (stdBasis i) := dot_comm _ _
  rw [hs1, hs2, hs3, hs4, hs5, hs6, dot_stdBasis_right]
  have hcomb : ∀ (a b c d e f : K),
      (1 / 2 : K) * ((a + d - -e) - (b + e - -f) + (c + f - -d)) =
      (1 / 2 : K) * (a - b + c) + (1 / 2 : K) * (d + d) := by
    intro a b c d e f
    rw [← mul_add]
    congr 1
    have hcancel : (a + d - -e) - (b + e - -f) + (c + f - -d) =
        (a - b + c) + (d + d) + (e + -e) + (f + -f) := by
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
    rw [hcancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero]
  rw [hcomb, half_add_self, dot_stdBasis_right]

private lemma skew_derivation_leviCivita {K : Type*} [Field K] {m : ℕ}
    {br : (Fin m → K) → (Fin m → K) → (Fin m → K)} (hbr : isBilinearOp br)
    {D : (Fin m → K) → (Fin m → K)} (hDer : isDerivation br D) (hSkew : isSkewSymm D)
    (Y Z : Fin m → K) :
    D (leviCivita br Y Z) = leviCivita br (D Y) Z + leviCivita br Y (D Z) := by
  funext i
  rw [← dot_stdBasis_right (D (leviCivita br Y Z)) i, isSkewSymm_eq_neg hSkew,
    dot_leviCivita hbr Y Z (D (stdBasis i))]
  simp only [Pi.add_apply, leviCivita]
  rw [← mul_add, ← mul_neg]
  congr 1
  have h1 : dot (br Y Z) (D (stdBasis i)) = -dot (D (br Y Z)) (stdBasis i) := by
    rw [dot_comm, isSkewSymm_eq_neg hSkew, dot_comm]
  have h2 : dot (br Z (D (stdBasis i))) Y = dot (D (br Z (stdBasis i))) Y - dot (br (D Z) (stdBasis i)) Y :=
    eq_sub_of_add_eq' (by rw [← dot_add_left, ← hDer.2])
  have h3 : dot (br (D (stdBasis i)) Y) Z = dot (D (br (stdBasis i) Y)) Z - dot (br (stdBasis i) (D Y)) Z :=
    eq_sub_of_add_eq (by rw [← dot_add_left, ← hDer.2])
  have h1' : dot (D (br Y Z)) (stdBasis i) = dot (br (D Y) Z) (stdBasis i) + dot (br Y (D Z)) (stdBasis i) := by
    rw [hDer.2, dot_add_left]
  have h2' : dot (D (br Z (stdBasis i))) Y = -dot (br Z (stdBasis i)) (D Y) :=
    isSkewSymm_eq_neg hSkew _ _
  have h3' : dot (D (br (stdBasis i) Y)) Z = -dot (br (stdBasis i) Y) (D Z) :=
    isSkewSymm_eq_neg hSkew _ _
  rw [h1, h1', h2, h2', h3, h3']
  simp only [mul_add, sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]

private lemma part2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
    {br φ : (Fin m → K) → (Fin m → K) → (Fin m → K)}
    (hLie : isLieAlgebra br) (hMod : isNormalMod br φ) (hSkew : ∀ X, isSkewSymm (φ X)) :
    (∀ X Y, leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y) ∧
    (∀ X Y Z, riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z) ∧
    (∀ X Y, dot (riemannCurv (modBracket br φ) X Y Y) X ≤ 0 ↔
            dot (riemannCurv br X Y Y) X ≤ 0) := by
  have hLC : ∀ X Y, leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y :=
    leviCivita_modBracket hSkew
  have hRiem : ∀ X Y Z, riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z := by
    intro X Y Z
    unfold riemannCurv
    rw [hLC, hLC, hLC, hLC, hLC]
    rw [leviCivita_add_right hLie.1, leviCivita_add_right hLie.1]
    have hφ_add : ∀ A B C, φ A (B + C) = φ A B + φ A C := fun A B C => (hMod.1.1 A).1 B C
    rw [hφ_add, hφ_add]
    rw [(part1 hLie hMod).2 X Y Z, add_zero]
    unfold modBracket
    rw [leviCivita_sub_left hLie.1, leviCivita_add_left hLie.1]
    have hdX := skew_derivation_leviCivita hLie.1 (hMod.2.1 X) (hSkew X) Y Z
    have hdY := skew_derivation_leviCivita hLie.1 (hMod.2.1 Y) (hSkew Y) X Z
    have hcomm := hMod.2.2.2.2 X Y Z
    rw [hdX, hdY, hcomm]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    have hcancel : ∀ (a b c d e f g h : K),
        (a + d + (e + f + h)) - (b + f + (g + d + h)) - (c + e - g) = a - b - c := by
      intro a b c d e f g h
      have hsub :
          (a + d + (e + f + h)) - (b + f + (g + d + h)) - (c + e - g) =
          (a - b - c) + (d + -d) + (e + -e) + (f + -f) + (g + -g) + (h + -h) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
      rw [hsub, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_neg_cancel]
      simp only [add_zero]
    exact hcancel _ _ _ _ _ _ _ _
  exact ⟨hLC, hRiem, fun X Y => by rw [hRiem]⟩

/-! ### Part 3: Global metric isometry for semidirect products -/

private lemma part3 {A N D : Type*} [AddCommGroup A] [Group N]
    {σ κ : A → N → N} {d : (A × N) → (A × N) → D}
    (hσ : isGroupActionByAut σ) (hκ : isGroupActionByAut κ)
    (hcomm : ∀ a b v, σ a (κ b v) = κ b (σ a v))
    (hL : ∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
                     (sdpMul (fun a v => σ a (κ a v)) p r) = d q r)
    (hκ_isom : ∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r) :
    isGroupActionByAut (fun a v => σ a (κ a v)) ∧
    (∀ p q r, sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r)) ∧
    (∀ p, sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p) ∧
    (∀ p, ∃ q, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1)) ∧
    (∀ p q r, d (sdpMul σ p q) (sdpMul σ p r) = d q r) := by
  have hσ1 : ∀ a, σ a 1 = 1 := by
    intro a
    have h := hσ.2.2 a 1 1
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only; rw [hκ.1, hσ.1]
  · intro a b v; dsimp only; rw [hκ.2.1, hcomm, hσ.2.1, ← hcomm]
  · intro a u v; dsimp only; rw [hκ.2.2, hσ.2.2]
  · intro ⟨a1, u1⟩ ⟨a2, u2⟩ ⟨a3, u3⟩
    simp only [sdpMul, Prod.mk.injEq, add_assoc, hσ.2.2, hσ.2.1, mul_assoc, and_self]
  · intro ⟨a, u⟩
    simp only [sdpMul, zero_add, add_zero, one_mul, mul_one, hσ.1, hσ1, and_self]
  · intro ⟨a, u⟩
    refine ⟨(-a, σ (-a) u⁻¹), ?_, ?_⟩
    · simp only [sdpMul, Prod.mk.injEq, add_neg_cancel, true_and]
      rw [← hσ.2.1, add_neg_cancel, hσ.1, mul_inv_cancel]
    · simp only [sdpMul, Prod.mk.injEq, neg_add_cancel, true_and]
      rw [← hσ.2.2, inv_mul_cancel, hσ1]
  · intro p q r
    have hq : sdpMul (fun a v => σ a (κ a v)) p (q.1, κ (-p.1) q.2) = sdpMul σ p q := by
      simp only [sdpMul, Prod.mk.injEq, true_and]
      rw [← hκ.2.1, add_neg_cancel, hκ.1]
    have hr : sdpMul (fun a v => σ a (κ a v)) p (r.1, κ (-p.1) r.2) = sdpMul σ p r := by
      simp only [sdpMul, Prod.mk.injEq, true_and]
      rw [← hκ.2.1, add_neg_cancel, hκ.1]
    rw [← hq, ← hr, hL, hκ_isom]

/-! ### Part 4a: General semidirect solvable Lie algebras `a ⋉_{S+K} n` -/

set_option maxHeartbeats 800000 in
private lemma part4a {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k n : ℕ)
    (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hLieN : isLieAlgebra brN)
    (hS_add : ∀ a b u, S (a + b) u = S a u + S b u)
    (hS_smul : ∀ (c : K) a u, S (c • a) u = c • S a u)
    (hS_der : ∀ a, isDerivation brN (S a))
    (hK_add : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (hK_smul : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (hK_der : ∀ a, isDerivation brN (Kact a))
    (hK_skew : ∀ a, isSkewSymm (Kact a))
    (hSS : ∀ a b u, S a (S b u) = S b (S a u))
    (hKK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
    (hSK : ∀ a b u, S a (Kact b u) = Kact b (S a u)) :
    let Dfull : (Fin k → K) → (Fin n → K) → (Fin n → K) := fun a u => S a u + Kact a u
    isLieAlgebra (sdpBracket brN Dfull) ∧
    isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) ∧
    (∀ X, isSkewSymm (sdpModMap Kact X)) ∧
    modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S ∧
    (∀ X Y Z, riemannCurv (sdpBracket brN S) X Y Z =
              riemannCurv (sdpBracket brN Dfull) X Y Z) := by
  intro Dfull
  let projK : (Fin (k + n) → K) → (Fin k → K) := fun X i => X ⟨i.val, by omega⟩
  let projN : (Fin (k + n) → K) → (Fin n → K) := fun X j => X ⟨k + j.val, by omega⟩
  have hD_addL : ∀ a b u, Dfull (a + b) u = Dfull a u + Dfull b u := fun a b u => by
    simp only [Dfull, hS_add, hK_add]
    funext j; simp only [Pi.add_apply, add_comm, add_left_comm]
  have hD_smulL : ∀ (c : K) a u, Dfull (c • a) u = c • Dfull a u := fun c a u => by
    simp only [Dfull, hS_smul, hK_smul]
    funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  have hD_der : ∀ a, isDerivation brN (Dfull a) := fun a =>
    ⟨⟨fun u v => by
        simp only [Dfull, (hS_der a).1.1, (hK_der a).1.1]
        funext j; simp only [Pi.add_apply, add_comm, add_left_comm],
      fun c u => by
        simp only [Dfull, (hS_der a).1.2, (hK_der a).1.2]
        funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]⟩,
     fun u v => by
       simp only [Dfull, (hS_der a).2, (hK_der a).2, (hLieN.1.1 u).1, (hLieN.1.2 v).1]
       funext j; simp only [Pi.add_apply, add_comm, add_left_comm]⟩
  have hD_comm : ∀ a b u, Dfull a (Dfull b u) = Dfull b (Dfull a u) := fun a b u => by
    simp only [Dfull, (hS_der a).1.1, (hK_der a).1.1, (hS_der b).1.1, (hK_der b).1.1,
      hSS a b u, hKK a b u, hSK a b u, hSK b a u]
    funext j; simp only [Pi.add_apply, add_comm, add_left_comm]
  have hD_zero : ∀ u, Dfull 0 u = 0 := fun u => by
    have h := hD_smulL 0 0 u
    have hzk : (0 : K) • (0 : Fin k → K) = 0 := by funext i; simp
    have hzn : (0 : K) • Dfull 0 u = 0 := by funext j; simp
    rw [hzk, hzn] at h; exact h
  have hK_zero : ∀ u, Kact 0 u = 0 := fun u => by
    have h := hK_smul 0 0 u
    have hzk : (0 : K) • (0 : Fin k → K) = 0 := by funext i; simp
    have hzn : (0 : K) • Kact 0 u = 0 := by funext j; simp
    rw [hzk, hzn] at h; exact h
  have hprojK_sdp : ∀ X Y, projK (sdpBracket brN Dfull X Y) = 0 := by
    intro X Y; funext i; simp [projK, sdpBracket, i.isLt]
  have hprojN_sdp : ∀ X Y, projN (sdpBracket brN Dfull X Y) =
      brN (projN X) (projN Y) + Dfull (projK X) (projN Y) - Dfull (projK Y) (projN X) := by
    intro X Y; funext j
    have hlt : ¬ (k + j.val < k) := by omega
    have hidx : (⟨k + j.val - k, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    simp only [projN, sdpBracket, hlt, dif_neg, not_false_eq_true, hidx, Pi.add_apply, Pi.sub_apply]
    rfl
  have hprojK_mod : ∀ X Y, projK (sdpModMap Kact X Y) = 0 := by
    intro X Y; funext i; simp [projK, sdpModMap, i.isLt]
  have hprojN_mod : ∀ X Y, projN (sdpModMap Kact X Y) = -Kact (projK X) (projN Y) := by
    intro X Y; funext j
    have hlt : ¬ (k + j.val < k) := by omega
    have hidx : (⟨k + j.val - k, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    simp only [projN, sdpModMap, hlt, dif_neg, not_false_eq_true, hidx, Pi.neg_apply, zero_sub]
    rfl
  have hLieFull : isLieAlgebra (sdpBracket brN Dfull) := by
    have hbrN_addR : ∀ u v w, brN u (v + w) = brN u v + brN u w := fun u v w => (hLieN.1.1 u).1 v w
    have hbrN_smulR : ∀ c u v, brN u (c • v) = c • brN u v := fun c u v => (hLieN.1.1 u).2 c v
    have hbrN_addL : ∀ u v w, brN (u + v) w = brN u w + brN v w := fun u v w => (hLieN.1.2 w).1 u v
    have hbrN_smulL : ∀ c u w, brN (c • u) w = c • brN u w := fun c u w => (hLieN.1.2 w).2 c u
    have hrearr6 : ∀ (a1 a2 b1 b2 c1 c2 : K),
        a1 + a2 + (b1 + b2) - (c1 + c2) = a1 + b1 - c1 + (a2 + b2 - c2) := by
      intro a1 a2 b1 b2 c1 c2
      simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
      ac_rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro X
      refine ⟨fun Y Z => ?_, fun c Y => ?_⟩
      · funext r; unfold sdpBracket; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (Y + Z) ⟨i.val, by omega⟩) = projK Y + projK Z := rfl
          have h2 : (fun j : Fin n => (Y + Z) ⟨k + j.val, by omega⟩) = projN Y + projN Z := rfl
          rw [h1, h2, hbrN_addR, (hD_der _).1.1, hD_addL]
          simp only [Pi.add_apply, hr, dif_neg, not_false_eq_true]
          exact hrearr6 _ _ _ _ _ _
      · funext r; unfold sdpBracket; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (c • Y) ⟨i.val, by omega⟩) = c • projK Y := rfl
          have h2 : (fun j : Fin n => (c • Y) ⟨k + j.val, by omega⟩) = c • projN Y := rfl
          rw [h1, h2, hbrN_smulR, (hD_der _).1.2, hD_smulL]
          simp only [Pi.smul_apply, smul_eq_mul, hr, dif_neg, not_false_eq_true, mul_add, mul_sub]; rfl
    · intro Y
      refine ⟨fun X Z => ?_, fun c X => ?_⟩
      · funext r; unfold sdpBracket; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (X + Z) ⟨i.val, by omega⟩) = projK X + projK Z := rfl
          have h2 : (fun j : Fin n => (X + Z) ⟨k + j.val, by omega⟩) = projN X + projN Z := rfl
          rw [h1, h2, hbrN_addL, hD_addL, (hD_der _).1.1]
          simp only [Pi.add_apply, hr, dif_neg, not_false_eq_true]
          exact hrearr6 _ _ _ _ _ _
      · funext r; unfold sdpBracket; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (c • X) ⟨i.val, by omega⟩) = c • projK X := rfl
          have h2 : (fun j : Fin n => (c • X) ⟨k + j.val, by omega⟩) = c • projN X := rfl
          rw [h1, h2, hbrN_smulL, hD_smulL, (hD_der _).1.2]
          simp only [Pi.smul_apply, smul_eq_mul, hr, dif_neg, not_false_eq_true, mul_add, mul_sub]; rfl
    · intro X
      funext r; unfold sdpBracket; by_cases hr : r.val < k
      · simp [hr]
      · simp only [hr, dif_neg, not_false_eq_true, hLieN.2.1]; simp
    · intro X Y Z
      funext r
      by_cases hr : r.val < k
      · simp [sdpBracket, hr]
      · let idx : Fin n := ⟨r.val - k, by omega⟩
        have hstep : ∀ A B C,
            sdpBracket brN Dfull (sdpBracket brN Dfull A B) C r =
            (brN (brN (projN A) (projN B)) (projN C) +
             brN (Dfull (projK A) (projN B)) (projN C) -
             brN (Dfull (projK B) (projN A)) (projN C) -
             Dfull (projK C) (brN (projN A) (projN B)) -
             Dfull (projK C) (Dfull (projK A) (projN B)) +
             Dfull (projK C) (Dfull (projK B) (projN A))) idx := by
          intro A B C
          have hr' : ¬ (r.val < k) := hr
          simp only [sdpBracket, hr', dif_neg, not_false_eq_true]
          change (brN (projN (sdpBracket brN Dfull A B)) (projN C) +
            Dfull (projK (sdpBracket brN Dfull A B)) (projN C) -
            Dfull (projK C) (projN (sdpBracket brN Dfull A B))) idx = _
          rw [hprojK_sdp, hD_zero, add_zero, hprojN_sdp]
          have haddL : ∀ u v w, brN (u + v) w = brN u w + brN v w := fun u v w => (hLieN.1.2 w).1 u v
          have hsubL : ∀ u v w, brN (u - v) w = brN u w - brN v w :=
            fun u v w => isLinearMap_sub (hLieN.1.2 w) u v
          rw [hsubL, haddL, isLinearMap_sub (hD_der _).1, (hD_der _).1.1]
          simp only [Pi.add_apply, Pi.sub_apply]
          have hrearr : ∀ (a b c d e f : K),
              a + b - c - (d + e - f) = a + b - c - d - e + f := by
            intro a b c d e f
            simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
            ac_rfl
          exact hrearr _ _ _ _ _ _
        simp only [Pi.add_apply, Pi.zero_apply, hstep]
        rw [(hD_der (projK Z)).2, (hD_der (projK X)).2, (hD_der (projK Y)).2]
        have hanti : ∀ u v, brN u v = -brN v u := by
          intro u v
          have h0 := hLieN.2.1 (u + v)
          rw [hbrN_addL, hbrN_addR, hbrN_addR,
            hLieN.2.1 u, hLieN.2.1 v, zero_add, add_zero] at h0
          exact eq_neg_of_add_eq_zero_left h0
        have h4 := congrFun (hanti (Dfull (projK Y) (projN X)) (projN Z)) idx
        have h5 := congrFun (hanti (Dfull (projK Z) (projN Y)) (projN X)) idx
        have h6 := congrFun (hanti (Dfull (projK X) (projN Z)) (projN Y)) idx
        have hc1 := congrFun (hD_comm (projK Z) (projK X) (projN Y)) idx
        have hc2 := congrFun (hD_comm (projK X) (projK Y) (projN Z)) idx
        have hc3 := congrFun (hD_comm (projK Y) (projK Z) (projN X)) idx
        have hjac := congrFun (hLieN.2.2 (projN X) (projN Y) (projN Z)) idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h4 h5 h6 hjac ⊢
        rw [h4, h5, h6, hc1, hc2, hc3]
        have hcancel : ∀ (j1 j2 j3 a1 a2 a3 b1 b2 b3 c1 c2 c3 : K),
            j1 + j2 + j3 = 0 →
            (j1 + a1 - -b1 - (a3 + b2) - c1 + c3) +
            (j2 + a2 - -b2 - (a1 + b3) - c2 + c1) +
            (j3 + a3 - -b3 - (a2 + b1) - c3 + c2) = 0 := by
          intro j1 j2 j3 a1 a2 a3 b1 b2 b3 c1 c2 c3 hj
          have hsub :
              (j1 + a1 - -b1 - (a3 + b2) - c1 + c3) +
              (j2 + a2 - -b2 - (a1 + b3) - c2 + c1) +
              (j3 + a3 - -b3 - (a2 + b1) - c3 + c2) =
              (j1 + j2 + j3) +
              ((a1 + -a1) + (a2 + -a2) + (a3 + -a3)) +
              ((b1 + -b1) + (b2 + -b2) + (b3 + -b3)) +
              ((c1 + -c1) + (c2 + -c2) + (c3 + -c3)) := by
            simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
          rw [hsub, hj, add_neg_cancel, add_neg_cancel, add_neg_cancel,
            add_neg_cancel, add_neg_cancel, add_neg_cancel,
            add_neg_cancel, add_neg_cancel, add_neg_cancel]
          simp only [add_zero]
        exact hcancel _ _ _ _ _ _ _ _ _ _ _ _ hjac
  have hMod : isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro X
      refine ⟨fun Y Z => ?_, fun c Y => ?_⟩
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h2 : (fun j : Fin n => (Y + Z) ⟨k + j.val, by omega⟩) = projN Y + projN Z := rfl
          rw [h2, (hK_der _).1.1]
          simp only [Pi.add_apply, hr, dif_neg, not_false_eq_true, zero_sub, neg_add_rev, add_comm]; rfl
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h2 : (fun j : Fin n => (c • Y) ⟨k + j.val, by omega⟩) = c • projN Y := rfl
          rw [h2, (hK_der _).1.2]
          simp only [Pi.smul_apply, smul_eq_mul, hr, dif_neg, not_false_eq_true, zero_sub, mul_neg]; rfl
    · intro Y
      refine ⟨fun X Z => ?_, fun c X => ?_⟩
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (X + Z) ⟨i.val, by omega⟩) = projK X + projK Z := rfl
          rw [h1, hK_add]
          simp only [Pi.add_apply, hr, dif_neg, not_false_eq_true, zero_sub, neg_add_rev, add_comm]; rfl
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h1 : (fun i : Fin k => (c • X) ⟨i.val, by omega⟩) = c • projK X := rfl
          rw [h1, hK_smul]
          simp only [Pi.smul_apply, smul_eq_mul, hr, dif_neg, not_false_eq_true, zero_sub, mul_neg]; rfl
    · intro X
      refine ⟨⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y Z => ?_⟩
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h2 : (fun j : Fin n => (Y + Z) ⟨k + j.val, by omega⟩) = projN Y + projN Z := rfl
          rw [h2, (hK_der _).1.1]
          simp only [Pi.add_apply, hr, dif_neg, not_false_eq_true, zero_sub, neg_add_rev, add_comm]; rfl
      · funext r; unfold sdpModMap; by_cases hr : r.val < k
        · simp [hr]
        · simp only [hr, dif_neg, not_false_eq_true]
          have h2 : (fun j : Fin n => (c • Y) ⟨k + j.val, by omega⟩) = c • projN Y := rfl
          rw [h2, (hK_der _).1.2]
          simp only [Pi.smul_apply, smul_eq_mul, hr, dif_neg, not_false_eq_true, zero_sub, mul_neg]; rfl
      · funext r
        by_cases hr : r.val < k
        · simp [sdpModMap, sdpBracket, hr]
        · let idx : Fin n := ⟨r.val - k, by omega⟩
          simp only [Pi.add_apply, sdpModMap, sdpBracket, hr, dif_neg, not_false_eq_true]
          change (0 - Kact (projK X) (projN (sdpBracket brN Dfull Y Z)) idx) =
            (brN (projN (sdpModMap Kact X Y)) (projN Z) idx +
              Dfull (projK (sdpModMap Kact X Y)) (projN Z) idx -
              Dfull (projK Z) (projN (sdpModMap Kact X Y)) idx) +
            (brN (projN Y) (projN (sdpModMap Kact X Z)) idx +
              Dfull (projK Y) (projN (sdpModMap Kact X Z)) idx -
              Dfull (projK (sdpModMap Kact X Z)) (projN Y) idx)
          rw [hprojN_sdp, hprojK_mod, hprojN_mod, hprojK_mod, hprojN_mod, hD_zero, hD_zero]
          have hneg1 : ∀ u v, brN (-u) v = -brN u v := fun u v => isLinearMap_neg (hLieN.1.2 v) u
          have hneg2 : ∀ u v, brN u (-v) = -brN u v := fun u v => isLinearMap_neg (hLieN.1.1 u) v
          have hnegD : ∀ a u, Dfull a (-u) = -Dfull a u := fun a u => isLinearMap_neg (hD_der a).1 u
          rw [hneg1, hneg2, hnegD, hnegD, isLinearMap_sub (hK_der _).1, (hK_der _).1.1,
            (hK_der _).2]
          have hDK : ∀ a b u, Kact a (Dfull b u) = Dfull b (Kact a u) := fun a b u => by
            simp only [Dfull, (hK_der a).1.1, hSK b a u, hKK a b u]
          rw [hDK, hDK]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
            zero_sub, add_zero, sub_zero]
          have hder_alg : ∀ (a b c d : K),
              -(a + b + c - d) = (-a - -d) + (-b + -c) := by
            intro a b c d
            simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
          exact hder_alg _ _ _ _
    · intro X Y Z; funext r
      by_cases hr : r.val < k
      · simp [sdpModMap, hr]
      · simp only [sdpModMap, hr, dif_neg, not_false_eq_true, Pi.zero_apply]
        change 0 - Kact (projK (sdpBracket brN Dfull X Y)) (projN Z) ⟨r.val - k, _⟩ = 0
        rw [hprojK_sdp, hK_zero]; simp
    · intro X Y Z; funext r
      by_cases hr : r.val < k
      · simp [sdpModMap, hr]
      · simp only [sdpModMap, hr, dif_neg, not_false_eq_true, Pi.zero_apply]
        change 0 - Kact (projK (sdpModMap Kact X Y)) (projN Z) ⟨r.val - k, _⟩ = 0
        rw [hprojK_mod, hK_zero]; simp
    · intro X Y Z; funext r
      by_cases hr : r.val < k
      · simp [sdpModMap, hr]
      · simp only [sdpModMap, hr, dif_neg, not_false_eq_true]
        change 0 - Kact (projK X) (projN (sdpModMap Kact Y Z)) ⟨r.val - k, _⟩ =
          0 - Kact (projK Y) (projN (sdpModMap Kact X Z)) ⟨r.val - k, _⟩
        rw [hprojN_mod, hprojN_mod]
        have hnegK : ∀ a u, Kact a (-u) = -Kact a u := fun a u => isLinearMap_neg (hK_der a).1 u
        rw [hnegK, hnegK, hKK]
  have hSkew : ∀ X, isSkewSymm (sdpModMap Kact X) := by
    intro X Y Z
    unfold dot
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hfirst1 : ∑ i : Fin k, sdpModMap Kact X Y (Fin.castAdd n i) * Z (Fin.castAdd n i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [sdpModMap, i.isLt]
    have hfirst2 : ∑ i : Fin k, Y (Fin.castAdd n i) * sdpModMap Kact X Z (Fin.castAdd n i) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [sdpModMap, i.isLt]
    rw [hfirst1, hfirst2, zero_add, zero_add]
    have hsec1 : ∑ j : Fin n, sdpModMap Kact X Y (Fin.natAdd k j) * Z (Fin.natAdd k j) =
        -dot (Kact (projK X) (projN Y)) (projN Z) := by
      unfold dot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : ¬ (k + j.val < k) := by omega
      have hidx : (⟨k + j.val - k, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [sdpModMap, Fin.val_natAdd, hlt, dif_neg, not_false_eq_true, hidx, zero_sub, neg_mul]
      rfl
    have hsec2 : ∑ j : Fin n, Y (Fin.natAdd k j) * sdpModMap Kact X Z (Fin.natAdd k j) =
        -dot (projN Y) (Kact (projK X) (projN Z)) := by
      unfold dot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : ¬ (k + j.val < k) := by omega
      have hidx : (⟨k + j.val - k, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [sdpModMap, Fin.val_natAdd, hlt, dif_neg, not_false_eq_true, hidx, zero_sub, mul_neg]
      rfl
    rw [hsec1, hsec2, ← neg_add, hK_skew (projK X) (projN Y) (projN Z), neg_zero]
  have hModEq : modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S := by
    funext X Y r
    unfold modBracket sdpBracket sdpModMap
    by_cases hr : r.val < k
    · simp [hr]
    · simp only [Pi.add_apply, Pi.sub_apply, Dfull, hr, dif_neg, not_false_eq_true,
        sub_eq_add_neg, neg_add_rev, neg_neg, zero_add]
      have hcancel : ∀ (a b c d e : K), a + (b + c) + (-e + -d) + -c + e = a + b + -d := by
        intro a b c d e
        have h : a + (b + c) + (-e + -d) + -c + e =
            (a + b + -d) + (c + -c) + (e + -e) := by
          simp only [add_assoc, add_comm, add_left_comm]
        rw [h, add_neg_cancel, add_neg_cancel, add_zero, add_zero]
      exact hcancel _ _ _ _ _
  refine ⟨hLieFull, hMod, hSkew, hModEq, fun X Y Z => ?_⟩
  rw [← hModEq]
  exact (part2 hLieFull hMod hSkew).2.1 X Y Z

/-! ### Part 4b: Concrete 3D spiral-Heintze family -/

private lemma spiral_mod_eq_sdp {K : Type*} [CommRing K] (β : K) :
    spiralModMap β =
      sdpModMap (k := 1) (n := 2)
        (fun a u => fun j => if j.val = 0 then -(a 0 * (β * u 1)) else a 0 * (β * u 0)) := by
  funext X Y ⟨r, hr⟩
  match r with
  | 0 => simp [spiralModMap, sdpModMap]
  | 1 => simp [spiralModMap, sdpModMap]
  | 2 => simp [spiralModMap, sdpModMap]
  | n + 3 => omega

private lemma spiral0_leviCivita {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    leviCivita (spiralHeintzeBracket α 0) X Y 0 = α * (X 1 * Y 1 + X 2 * Y 2) ∧
    leviCivita (spiralHeintzeBracket α 0) X Y 1 = -(α * X 1 * Y 0) ∧
    leviCivita (spiralHeintzeBracket α 0) X Y 2 = -(α * X 2 * Y 0) := by
  have hhalf_neg : ∀ a : K, (1 / 2 : K) * (-a + -a) = -a := fun a => by
    rw [← neg_add, mul_neg, half_add_self]
  refine ⟨?_, ?_, ?_⟩
  · unfold leviCivita dot
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [spiralHeintzeBracket, stdBasis, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_ne_zero, ite_true, ite_false, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
      mul_one, one_mul, Fin.reduceEq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have h : -(-(α * Y 1) * X 1 + -(α * Y 2) * X 2) + (α * X 1 * Y 1 + α * X 2 * Y 2) =
        α * (X 1 * Y 1 + X 2 * Y 2) + α * (X 1 * Y 1 + X 2 * Y 2) := by
      simp only [mul_neg, neg_add_rev, neg_neg, mul_add, mul_left_comm, mul_comm, add_comm]
    rw [h, half_add_self]
  · unfold leviCivita dot
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [spiralHeintzeBracket, stdBasis, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_ne_zero, ite_true, ite_false, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
      mul_one, one_mul, Fin.reduceEq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have h : X 0 * (α * Y 1) - Y 0 * (α * X 1) - Y 0 * α * X 1 + -(X 0 * α) * Y 1 =
        -(α * X 1 * Y 0) + -(α * X 1 * Y 0) := by
      have hc : X 0 * (α * Y 1) + -(X 0 * α * Y 1) = 0 := by
        rw [mul_assoc, add_neg_cancel]
      have hre : X 0 * (α * Y 1) - Y 0 * (α * X 1) - Y 0 * α * X 1 + -(X 0 * α) * Y 1 =
          (X 0 * (α * Y 1) + -(X 0 * α * Y 1)) + (-(α * X 1 * Y 0) + -(α * X 1 * Y 0)) := by
        simp only [sub_eq_add_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm,
          add_assoc, add_comm, add_left_comm]
      rw [hre, hc, zero_add]
    rw [h, hhalf_neg]
  · unfold leviCivita dot
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [spiralHeintzeBracket, stdBasis, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_ne_zero, ite_true, ite_false, zero_mul, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
      mul_one, one_mul, Fin.reduceEq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have h : X 0 * (α * Y 2) - Y 0 * (α * X 2) - Y 0 * α * X 2 + -(X 0 * α) * Y 2 =
        -(α * X 2 * Y 0) + -(α * X 2 * Y 0) := by
      have hc : X 0 * (α * Y 2) + -(X 0 * α * Y 2) = 0 := by
        rw [mul_assoc, add_neg_cancel]
      have hre : X 0 * (α * Y 2) - Y 0 * (α * X 2) - Y 0 * α * X 2 + -(X 0 * α) * Y 2 =
          (X 0 * (α * Y 2) + -(X 0 * α * Y 2)) + (-(α * X 2 * Y 0) + -(α * X 2 * Y 0)) := by
        simp only [sub_eq_add_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm,
          add_assoc, add_comm, add_left_comm]
      rw [hre, hc, zero_add]
    rw [h, hhalf_neg]

set_option maxHeartbeats 800000 in
private lemma spiral0_curv {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
    dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X ≤ 0 := by
  have hLC := spiral0_leviCivita α
  have hR0 : riemannCurv (spiralHeintzeBracket α 0) X Y Y 0 =
      -(α * α) * (X 0 * (Y 1 * Y 1 + Y 2 * Y 2) - Y 0 * (X 1 * Y 1 + X 2 * Y 2)) := by
    unfold riemannCurv
    simp only [Pi.sub_apply, (hLC _ _).1, (hLC _ _).2.1, (hLC _ _).2.2,
      spiralHeintzeBracket, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_ne_zero, ite_false, zero_mul, sub_zero, zero_add, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have hc1 : α * (X 1 * -(α * Y 1 * Y 0) + X 2 * -(α * Y 2 * Y 0)) -
        α * (Y 1 * -(α * X 1 * Y 0) + Y 2 * -(α * X 2 * Y 0)) = 0 := by
      have h1 : α * (X 1 * -(α * Y 1 * Y 0) + X 2 * -(α * Y 2 * Y 0)) =
          α * (Y 1 * -(α * X 1 * Y 0) + Y 2 * -(α * X 2 * Y 0)) := by
        congr 1; congr 1
        · simp only [mul_neg, mul_left_comm, mul_comm]
        · simp only [mul_neg, mul_left_comm, mul_comm]
      rw [h1, sub_self]
    rw [hc1, zero_sub]
    have h0 : ∀ (a x0 x1 x2 y0 y1 y2 : K),
        -(a * ((x0 * (a * y1) - y0 * (a * x1)) * y1 + (x0 * (a * y2) - y0 * (a * x2)) * y2)) =
        -(a * a) * (x0 * (y1 * y1 + y2 * y2) - y0 * (x1 * y1 + x2 * y2)) := by
      intro a x0 x1 x2 y0 y1 y2
      rw [neg_mul]
      congr 1
      simp only [mul_add, mul_neg, mul_left_comm, mul_comm,
        sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
    exact h0 α (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)
  have hR1 : riemannCurv (spiralHeintzeBracket α 0) X Y Y 1 =
      -(α * α) * (X 1 * (Y 0 * Y 0 + Y 2 * Y 2) - Y 1 * (X 0 * Y 0 + X 2 * Y 2)) := by
    unfold riemannCurv
    simp only [Pi.sub_apply, (hLC _ _).1, (hLC _ _).2.1,
      spiralHeintzeBracket, Fin.isValue, Fin.val_one,
      one_ne_zero, ite_true, ite_false, zero_mul, sub_zero, zero_add]
    have hcancel : ∀ (a b c d e : K),
        -(a + b) - -(a + c) - -(d - e) = -(e + b - (d + c)) := by
      intro a b c d e
      have h : -(a + b) - -(a + c) - -(d - e) = (a + -a) + -(e + b - (d + c)) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
      rw [h, add_neg_cancel, zero_add]
    have hL : -(α * X 1 * (α * (Y 1 * Y 1 + Y 2 * Y 2))) -
        -(α * Y 1 * (α * (X 1 * Y 1 + X 2 * Y 2))) -
        -(α * (X 0 * (α * Y 1) - Y 0 * (α * X 1)) * Y 0) =
        -(α * α * X 1 * (Y 1 * Y 1) + α * α * X 1 * (Y 2 * Y 2)) -
        -(α * α * X 1 * (Y 1 * Y 1) + α * α * Y 1 * (X 2 * Y 2)) -
        -(α * α * Y 1 * (X 0 * Y 0) - α * α * X 1 * (Y 0 * Y 0)) := by
      simp only [mul_add, mul_sub, mul_assoc, mul_left_comm, mul_comm]
    rw [hL, hcancel]
    have h1 : ∀ (a x0 x1 x2 y0 y1 y2 : K),
        -(a * a * x1 * (y0 * y0) + a * a * x1 * (y2 * y2) -
          (a * a * y1 * (x0 * y0) + a * a * y1 * (x2 * y2))) =
        -(a * a) * (x1 * (y0 * y0 + y2 * y2) - y1 * (x0 * y0 + x2 * y2)) := by
      intro a x0 x1 x2 y0 y1 y2
      rw [neg_mul]
      congr 1
      simp only [mul_add, mul_sub, mul_assoc]
    exact h1 α (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)
  have hR2 : riemannCurv (spiralHeintzeBracket α 0) X Y Y 2 =
      -(α * α) * (X 2 * (Y 0 * Y 0 + Y 1 * Y 1) - Y 2 * (X 0 * Y 0 + X 1 * Y 1)) := by
    unfold riemannCurv
    simp only [Pi.sub_apply, (hLC _ _).1, (hLC _ _).2.2,
      spiralHeintzeBracket, Fin.isValue, Fin.val_two,
      ite_false, zero_mul, sub_zero, zero_add, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    have hcancel : ∀ (a b c d e : K),
        -(b + a) - -(c + a) - -(d - e) = -(e + b - (d + c)) := by
      intro a b c d e
      have h : -(b + a) - -(c + a) - -(d - e) = (a + -a) + -(e + b - (d + c)) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
      rw [h, add_neg_cancel, zero_add]
    have hL : -(α * X 2 * (α * (Y 1 * Y 1 + Y 2 * Y 2))) -
        -(α * Y 2 * (α * (X 1 * Y 1 + X 2 * Y 2))) -
        -(α * (X 0 * (α * Y 2) - Y 0 * (α * X 2)) * Y 0) =
        -(α * α * X 2 * (Y 1 * Y 1) + α * α * X 2 * (Y 2 * Y 2)) -
        -(α * α * Y 2 * (X 1 * Y 1) + α * α * X 2 * (Y 2 * Y 2)) -
        -(α * α * Y 2 * (X 0 * Y 0) - α * α * X 2 * (Y 0 * Y 0)) := by
      simp only [mul_add, mul_sub, mul_assoc, mul_left_comm, mul_comm]
    rw [hL, hcancel]
    have h1 : ∀ (a x0 x1 x2 y0 y1 y2 : K),
        -(a * a * x1 * (y0 * y0) + a * a * x1 * (y2 * y2) -
          (a * a * y1 * (x0 * y0) + a * a * y1 * (x2 * y2))) =
        -(a * a) * (x1 * (y0 * y0 + y2 * y2) - y1 * (x0 * y0 + x2 * y2)) := by
      intro a x0 x1 x2 y0 y1 y2
      rw [neg_mul]
      congr 1
      simp only [mul_add, mul_sub, mul_assoc]
    exact h1 α (X 0) (X 2) (X 1) (Y 0) (Y 2) (Y 1)
  have hlag_pair : ∀ (x0 x1 x2 y0 y1 y2 : K),
      (x0 * (y1 * y1 + y2 * y2) - y0 * (x1 * y1 + x2 * y2)) * x0 +
      (x1 * (y0 * y0 + y2 * y2) - y1 * (x0 * y0 + x2 * y2)) * x1 +
      (x2 * (y0 * y0 + y1 * y1) - y2 * (x0 * y0 + x1 * y1)) * x2 =
      (x0 * y1 - x1 * y0) * (x0 * y1 - x1 * y0) +
      (x0 * y2 - x2 * y0) * (x0 * y2 - x2 * y0) +
      (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) := by
    intro x0 x1 x2 y0 y1 y2
    have hsq : ∀ (a b c d : K),
        (a * d - b * c) * (a * d - b * c) =
        a * (d * d) * a + b * (c * c) * b - c * (b * d) * a - d * (a * c) * b := by
      intro a b c d
      rw [sub_mul, mul_sub, mul_sub]
      simp only [mul_left_comm, mul_comm, sub_eq_add_neg, neg_add_rev, neg_neg,
        add_assoc, add_comm, add_left_comm]
    rw [hsq x0 x1 y0 y1, hsq x0 x2 y0 y2, hsq x1 x2 y1 y2]
    have h1 : (x0 * (y1 * y1 + y2 * y2) - y0 * (x1 * y1 + x2 * y2)) * x0 =
        x0 * (y1 * y1) * x0 + x0 * (y2 * y2) * x0 - y0 * (x1 * y1) * x0 - y0 * (x2 * y2) * x0 := by
      simp only [mul_add, add_mul, neg_mul, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm]
    have h2 : (x1 * (y0 * y0 + y2 * y2) - y1 * (x0 * y0 + x2 * y2)) * x1 =
        x1 * (y0 * y0) * x1 + x1 * (y2 * y2) * x1 - y1 * (x0 * y0) * x1 - y1 * (x2 * y2) * x1 := by
      simp only [mul_add, add_mul, neg_mul, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm]
    have h3 : (x2 * (y0 * y0 + y1 * y1) - y2 * (x0 * y0 + x1 * y1)) * x2 =
        x2 * (y0 * y0) * x2 + x2 * (y1 * y1) * x2 - y2 * (x0 * y0) * x2 - y2 * (x1 * y1) * x2 := by
      simp only [mul_add, add_mul, neg_mul, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm]
    rw [h1, h2, h3]
    have hre : ∀ (a b c d e f g h i j k l : K),
        (a + b - c - d) + (e + f - g - h) + (i + j - k - l) =
        (a + e - c - g) + (b + i - d - k) + (f + j - h - l) := by
      intro a b c d e f g h i j k l
      simp only [sub_eq_add_neg, add_assoc, add_left_comm]
    exact hre _ _ _ _ _ _ _ _ _ _ _ _
  have hlag := hlag_pair (X 0) (X 1) (X 2) (Y 0) (Y 1) (Y 2)
  have hlag2 :
      dot X X * dot Y Y - dot X Y * dot X Y =
      (X 0 * Y 1 - X 1 * Y 0) * (X 0 * Y 1 - X 1 * Y 0) +
      (X 0 * Y 2 - X 2 * Y 0) * (X 0 * Y 2 - X 2 * Y 0) +
      (X 1 * Y 2 - X 2 * Y 1) * (X 1 * Y 2 - X 2 * Y 1) := by
    rw [← hlag]
    unfold dot
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hdiag : ∀ (a b c d e f g h i j k l : K),
        (a + b + c + d + e + f + g + h + i) - (a + e + i + j + j + k + k + l + l) =
        (b + c - (j + k)) + (d + f - (j + l)) + (g + h - (k + l)) := by
      intro a b c d e f g h i j k l
      have hs : (a + b + c + d + e + f + g + h + i) - (a + e + i + j + j + k + k + l + l) =
          (a + -a) + (e + -e) + (i + -i) +
          ((b + c - (j + k)) + (d + f - (j + l)) + (g + h - (k + l))) := by
        simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
      rw [hs, add_neg_cancel, add_neg_cancel, add_neg_cancel, zero_add, zero_add, zero_add]
    have hL :
        (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) * (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2) -
        (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) =
        (X 0 * X 0 * (Y 0 * Y 0) + X 0 * (Y 1 * Y 1) * X 0 + X 0 * (Y 2 * Y 2) * X 0 +
          X 1 * (Y 0 * Y 0) * X 1 + X 1 * X 1 * (Y 1 * Y 1) + X 1 * (Y 2 * Y 2) * X 1 +
          X 2 * (Y 0 * Y 0) * X 2 + X 2 * (Y 1 * Y 1) * X 2 + X 2 * X 2 * (Y 2 * Y 2)) -
        (X 0 * X 0 * (Y 0 * Y 0) + X 1 * X 1 * (Y 1 * Y 1) + X 2 * X 2 * (Y 2 * Y 2) +
          Y 0 * (X 1 * Y 1) * X 0 + Y 1 * (X 0 * Y 0) * X 1 +
          Y 0 * (X 2 * Y 2) * X 0 + Y 2 * (X 0 * Y 0) * X 2 +
          Y 1 * (X 2 * Y 2) * X 1 + Y 2 * (X 1 * Y 1) * X 2) := by
      simp only [mul_add, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm,
        add_left_comm]
    have h01 : Y 0 * (X 1 * Y 1) * X 0 = Y 1 * (X 0 * Y 0) * X 1 := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    have h02 : Y 0 * (X 2 * Y 2) * X 0 = Y 2 * (X 0 * Y 0) * X 2 := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    have h12 : Y 1 * (X 2 * Y 2) * X 1 = Y 2 * (X 1 * Y 1) * X 2 := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hL, ← h01, ← h02, ← h12, hdiag]
    rw [h01, h02, h12]
    simp only [mul_add, mul_sub, add_mul, mul_assoc, mul_left_comm, mul_comm]
  have heq : dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
    unfold dot
    rw [Fin.sum_univ_three, hR0, hR1, hR2]
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add, hlag, ← hlag2]
    rfl
  refine ⟨heq, ?_⟩
  rw [heq, hlag2]
  have hnn1 : 0 ≤ α * α := mul_self_nonneg α
  have hnn2 : 0 ≤ (X 0 * Y 1 - X 1 * Y 0) * (X 0 * Y 1 - X 1 * Y 0) +
      (X 0 * Y 2 - X 2 * Y 0) * (X 0 * Y 2 - X 2 * Y 0) +
      (X 1 * Y 2 - X 2 * Y 1) * (X 1 * Y 2 - X 2 * Y 1) :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hnn1 hnn2)

private lemma part4b (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α β : K) :
    isLieAlgebra (spiralHeintzeBracket α β) ∧
    isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) ∧
    (∀ X, isSkewSymm (spiralModMap β X)) ∧
    modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 ∧
    (β ≠ 0 → ∀ (lam : K) (v : Fin 3 → K),
      v 0 = 0 → (v 1 ≠ 0 ∨ v 2 ≠ 0) →
      spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v) ∧
    (∀ (X v : Fin 3 → K), v 0 = 0 →
      spiralHeintzeBracket α 0 X v = (α * X 0) • v) ∧
    (∀ X Y,
      dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
        -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
      dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
        -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
      dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X ≤ 0) := by
  let S : (Fin 1 → K) → (Fin 2 → K) → (Fin 2 → K) := fun a u j => a 0 * (α * u j)
  let Kact : (Fin 1 → K) → (Fin 2 → K) → (Fin 2 → K) :=
    fun a u j => if j.val = 0 then -(a 0 * (β * u 1)) else a 0 * (β * u 0)
  have hbrN : isLieAlgebra (K := K) (m := 2) (fun _ _ => 0) := by
    refine ⟨⟨fun _ => ⟨fun _ _ => by funext _; simp, fun _ _ => by funext _; simp⟩,
             fun _ => ⟨fun _ _ => by funext _; simp, fun _ _ => by funext _; simp⟩⟩,
            fun _ => rfl, fun _ _ _ => by funext _; simp⟩
  have hS_add : ∀ a b u, S (a + b) u = S a u + S b u := fun a b u => by
    funext j; simp only [S, Pi.add_apply, add_mul]
  have hS_smul : ∀ (c : K) a u, S (c • a) u = c • S a u := fun c a u => by
    funext j; simp only [S, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hS_der : ∀ a, isDerivation (fun _ _ => 0) (S a) := fun a =>
    ⟨⟨fun u v => by funext j; simp only [S, Pi.add_apply, mul_add],
      fun c u => by funext j; simp only [S, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩,
     fun _ _ => by funext j; simp [S]⟩
  have hK_add : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u := fun a b u => by
    funext ⟨j, hj⟩; match j with
    | 0 => simp [Kact, add_mul, neg_add_rev, add_comm]
    | 1 => simp [Kact, add_mul]
    | n + 2 => omega
  have hK_smul : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u := fun c a u => by
    funext ⟨j, hj⟩; match j with
    | 0 => simp [Kact, mul_assoc, mul_neg]
    | 1 => simp [Kact, mul_assoc]
    | n + 2 => omega
  have hK_der : ∀ a, isDerivation (fun _ _ => 0) (Kact a) := fun a =>
    ⟨⟨fun u v => by
        funext ⟨j, hj⟩; match j with
        | 0 => simp [Kact, mul_add, neg_add_rev, add_comm]
        | 1 => simp [Kact, mul_add]
        | n + 2 => omega,
      fun c u => by
        funext ⟨j, hj⟩; match j with
        | 0 => simp [Kact, mul_left_comm, mul_neg]
        | 1 => simp [Kact, mul_left_comm]
        | n + 2 => omega⟩,
     fun _ _ => by
       funext ⟨j, hj⟩; match j with
       | 0 => simp [Kact]
       | 1 => simp [Kact]
       | n + 2 => omega⟩
  have hK_skew : ∀ a, isSkewSymm (Kact a) := fun a u v => by
    unfold dot
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Kact, Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
      neg_mul, mul_neg]
    have h1 : a 0 * (β * u 0) * v 1 = u 0 * (a 0 * (β * v 1)) := by
      simp only [mul_assoc, mul_left_comm]
    have h2 : a 0 * (β * u 1) * v 0 = u 1 * (a 0 * (β * v 0)) := by
      simp only [mul_assoc, mul_left_comm]
    rw [h1, h2]
    have hcancel : ∀ x y : K, (-y + x) + (-x + y) = 0 := fun x y => by
      rw [add_assoc, ← add_assoc x (-x), add_neg_cancel, zero_add, neg_add_cancel]
    exact hcancel _ _
  have hSS : ∀ a b u, S a (S b u) = S b (S a u) := fun a b u => by
    funext j; simp only [S, mul_left_comm]
  have hKK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u) := fun a b u => by
    funext ⟨j, hj⟩; match j with
    | 0 => simp [Kact, mul_left_comm]
    | 1 => simp [Kact, mul_neg, mul_left_comm]
    | n + 2 => omega
  have hSK : ∀ a b u, S a (Kact b u) = Kact b (S a u) := fun a b u => by
    funext ⟨j, hj⟩; match j with
    | 0 => simp [S, Kact, mul_neg, mul_left_comm]
    | 1 => simp [S, Kact, mul_left_comm]
    | n + 2 => omega
  have h4a := part4a 1 2 (fun _ _ => 0) S Kact hbrN hS_add hS_smul hS_der
    hK_add hK_smul hK_der hK_skew hSS hKK hSK
  have hfull_eq : sdpBracket (k := 1) (n := 2) (fun _ _ => 0) (fun a u => S a u + Kact a u) =
      spiralHeintzeBracket α β := by
    funext X Y ⟨r, hr⟩; match r with
    | 0 => simp [sdpBracket, spiralHeintzeBracket]
    | 1 => simp [sdpBracket, spiralHeintzeBracket, S, Kact, mul_add, mul_neg,
      sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
    | 2 => simp [sdpBracket, spiralHeintzeBracket, S, Kact, mul_add, add_comm]
    | n + 3 => omega
  have hS_eq : sdpBracket (k := 1) (n := 2) (fun _ _ => 0) S = spiralHeintzeBracket α 0 := by
    funext X Y ⟨r, hr⟩; match r with
    | 0 => simp [sdpBracket, spiralHeintzeBracket]
    | 1 => simp [sdpBracket, spiralHeintzeBracket, S]
    | 2 => simp [sdpBracket, spiralHeintzeBracket, S]
    | n + 3 => omega
  have hmod_eq : sdpModMap (k := 1) (n := 2) Kact = spiralModMap β :=
    (spiral_mod_eq_sdp β).symm
  dsimp only at h4a
  rw [hfull_eq, hS_eq, hmod_eq] at h4a
  rcases h4a with ⟨hLie, hMod, hSkew, hModEq, hRiemEq⟩
  refine ⟨hLie, hMod, hSkew, hModEq, ?_, ?_, ?_⟩
  · intro hβ lam v hv0 hvne heig
    have h1 := congrFun heig 1
    have h2 := congrFun heig 2
    simp only [spiralHeintzeBracket, stdBasis, Fin.isValue, Fin.val_one, Fin.val_two,
      one_ne_zero, ite_true, ite_false, hv0, zero_mul, sub_zero, one_mul, Pi.smul_apply,
      smul_eq_mul, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h1 h2
    have he1 : (α - lam) * v 1 = β * v 2 := by
      rw [sub_mul]; exact sub_eq_of_eq_add' (eq_add_of_sub_eq h1)
    have he2 : (α - lam) * v 2 = -(β * v 1) := by
      rw [sub_mul]; exact eq_neg_of_add_eq_zero_left (by
        have := sub_eq_zero.mpr h2
        rw [← this]; simp only [sub_eq_add_neg, add_assoc, add_comm])
    have hsq : β * (v 1 * v 1 + v 2 * v 2) = 0 := by
      have hmul1 := congrArg (· * v 2) he1
      have hmul2 := congrArg (· * v 1) he2
      have heq : β * v 2 * v 2 = -(β * v 1) * v 1 := by
        rw [← hmul1, ← hmul2]; simp only [mul_assoc, mul_comm (v 1) (v 2)]
      have h0 : β * v 2 * v 2 + β * v 1 * v 1 = 0 := by
        rw [heq, neg_mul, neg_add_cancel]
      rw [mul_add, ← mul_assoc, ← mul_assoc, add_comm]
      exact h0
    have hsum0 : v 1 * v 1 + v 2 * v 2 = 0 := (mul_eq_zero.mp hsq).resolve_left hβ
    rcases hvne with hne1 | hne2
    · have hpos : 0 < v 1 * v 1 := mul_self_pos.mpr hne1
      have hnn : 0 ≤ v 2 * v 2 := mul_self_nonneg (v 2)
      exact ne_of_gt (add_pos_of_pos_of_nonneg hpos hnn) hsum0
    · have hpos : 0 < v 2 * v 2 := mul_self_pos.mpr hne2
      have hnn : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
      exact ne_of_gt (add_pos_of_nonneg_of_pos hnn hpos) hsum0
  · intro X v hv0
    funext ⟨r, hr⟩; match r with
    | 0 => simp [spiralHeintzeBracket, hv0]
    | 1 => simp [spiralHeintzeBracket, hv0, mul_assoc, mul_left_comm]
    | 2 => simp [spiralHeintzeBracket, hv0, mul_assoc, mul_left_comm]
    | n + 3 => omega
  · intro X Y
    have h0 := spiral0_curv α X Y
    rw [← hRiemEq X Y Y]
    exact ⟨h0.1, h0.1, h0.2⟩

end OMA.S_mo_381760

open OMA.S_mo_381760 in
theorem OMA.solution : type_of% @OMA.S_mo_381760.main :=
  ⟨fun _ _ _ _ _ hL hM => part1 hL hM,
   fun _ _ _ _ _ _ _ hL hM hS => part2 hL hM hS,
   fun _ _ _ _ _ _ _ _ hσ hκ hc hL hκi => part3 hσ hκ hc hL hκi,
   fun _ _ _ _ k n brN S Kact hL hSa hSs hSd hKa hKs hKd hKsk hSS hKK hSK =>
     part4a k n brN S Kact hL hSa hSs hSd hKa hKs hKd hKsk hSS hKK hSK,
   fun K _ _ _ α β => part4b K α β⟩

