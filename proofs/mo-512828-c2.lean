import OMAStatements.S_mo_512828_c2
import Mathlib

open scoped nonZeroDivisors

namespace DivPf
open OMA.S_mo_512828_c2 WeierstrassCurve.Affine

section group
variable {G : Type} [AddCommGroup G]

/-- Positive weights on `k` nonzero points with weighted sum zero. -/
def Good (G : Type) [AddCommGroup G] (k : ℕ) : Prop :=
  ∃ (A : Finset G) (c : G → ℤ), A.card = k ∧ 0 ∉ A ∧ (∀ g ∈ A, 0 < c g) ∧ ∑ g ∈ A, c g • g = 0

lemma good_step (hfin : {g : G | g + g = 0}.Finite) [Infinite G] {k : ℕ} (h : Good G k) :
    Good G (k + 2) := by
  classical
  obtain ⟨A, c, h1, h2, h3, h4⟩ := h
  obtain ⟨S, hS⟩ := Set.Infinite.nonempty
    (((hfin.union (A.finite_toSet.union (A.image (-·)).finite_toSet))).infinite_compl)
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image,
    not_or, not_exists, not_and] at hS
  obtain ⟨hS1, hS2, hS3⟩ := hS
  have hS3' : -S ∉ A := fun h => hS3 _ h (neg_neg S)
  have hne : S ≠ -S := fun h => hS1 (by nth_rewrite 2 [h]; exact add_neg_cancel S)
  have hS0 : S ≠ 0 := fun h => hS1 (by simp [h])
  have hn1 : S ∉ insert (-S) A := by simp [hne, hS2]
  refine ⟨insert S (insert (-S) A), fun g => if g = S ∨ g = -S then 1 else c g, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hS3', h1]
  · simp only [Finset.mem_insert, not_or]
    exact ⟨hS0.symm, fun h => hS0 (by simpa using h.symm), h2⟩
  · intro g hg
    by_cases hg' : g = S ∨ g = -S
    · simp [hg']
    · simp only [hg', if_false]
      simp only [Finset.mem_insert] at hg
      exact h3 g (by tauto)
  · rw [Finset.sum_insert hn1, Finset.sum_insert hS3']
    have : ∑ g ∈ A, (if g = S ∨ g = -S then 1 else c g) • g = ∑ g ∈ A, c g • g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have : ¬ (g = S ∨ g = -S) := by
        rintro (rfl | rfl)
        · exact hS2 hg
        · exact hS3' hg
      rw [if_neg this]
    rw [this, h4]; simp

lemma good_all [Infinite G] {T : G} (hT : T ≠ 0) {m : ℤ} (hm : 0 < m) (hmT : m • T = 0) (k : ℕ) :
    Good G k := by
  classical
  by_cases hfin : {g : G | g + g = 0}.Finite
  · induction k using Nat.twoStepInduction with
    | zero => exact ⟨∅, 0, by simp⟩
    | one => exact ⟨{T}, fun _ => m, by simp, by simpa using hT.symm, by simpa using hm, by simpa using hmT⟩
    | more k h _ => exact good_step hfin h
  · have h2 : ({g : G | g + g = 0} \ {0}).Infinite := Set.Infinite.diff hfin (Set.finite_singleton 0)
    obtain ⟨A, hA, hk⟩ := h2.exists_subset_card_eq k
    refine ⟨A, fun _ => 2, hk, fun h => (hA h).2 rfl, by simp, Finset.sum_eq_zero fun g hg => ?_⟩
    have := (hA hg).1
    rw [two_zsmul]; exact this

/-- Degree zero, weighted sum zero, support of size `n`. -/
lemma exists_div [Infinite G] {T : G} (hT : T ≠ 0) {m : ℤ} (hm : 0 < m) (hmT : m • T = 0) {n : ℕ}
    (hn : 2 ≤ n) : ∃ D : G →₀ ℤ, D.support.card = n ∧ (D.sum fun _ m => m) = 0 ∧
      (D.sum fun g m => m • g) = 0 := by
  classical
  obtain ⟨A, c, h1, h2, h3, h4⟩ := good_all hT hm hmT (n - 1)
  have hA : A.Nonempty := by rw [← Finset.card_pos]; omega
  have hpos : 0 < ∑ g ∈ A, c g := Finset.sum_pos h3 hA
  let D : G →₀ ℤ := Finsupp.onFinset (insert 0 A)
    (fun g => if g ∈ A then c g else if g = 0 then -∑ g ∈ A, c g else 0) (by
      intro g hg
      by_contra h
      simp only [Finset.mem_insert, not_or] at h
      simp [h.1, h.2] at hg)
  have hs : D.support = insert 0 A := by
    ext g
    simp only [D, Finsupp.mem_support_iff, Finsupp.onFinset_apply, Finset.mem_insert]
    by_cases hg : g ∈ A
    · simp [hg, (h3 g hg).ne']
    · by_cases hg0 : g = 0
      · subst hg0; simp [h2, hpos.ne']
      · simp [hg, hg0]
  have hval : ∀ g ∈ A, D g = c g := fun g hg => by simp [D, hg]
  have hval0 : D 0 = -∑ g ∈ A, c g := by simp [D, h2]
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [hs, Finset.card_insert_of_notMem h2]; omega
  · rw [Finsupp.sum, hs, Finset.sum_insert h2, hval0, Finset.sum_congr rfl hval]; ring
  · rw [Finsupp.sum, hs, Finset.sum_insert h2, smul_zero, zero_add,
      Finset.sum_congr rfl (fun g hg => by rw [hval g hg]), h4]

/-- All translates of one such divisor give infinitely many supports. -/
lemma infinite_supports [Infinite G] {T : G} (hT : T ≠ 0) {m : ℤ} (hm : 0 < m) (hmT : m • T = 0) {n : ℕ}
    (hn : 2 ≤ n) : {Z : Finset G | Z.card = n ∧ ∃ D : G →₀ ℤ, ((D.sum fun _ m => m) = 0 ∧
      (D.sum fun g m => m • g) = 0) ∧ D.support = Z}.Infinite := by
  classical
  obtain ⟨D, h1, h2, h3⟩ := exists_div hT hm hmT hn
  intro hfin
  obtain ⟨t, ht⟩ := (hfin.biUnion fun Z _ => Z.finite_toSet).infinite_compl.nonempty
  obtain ⟨g₀, hg₀⟩ : D.support.Nonempty := by rw [← Finset.card_pos]; omega
  apply ht
  let e : G ↪ G := (Equiv.addRight (t - g₀)).toEmbedding
  have he : ∀ g, e g = g + (t - g₀) := fun g => rfl
  let D' := D.embDomain e
  have hD' : D'.support = D.support.map e := Finsupp.support_embDomain e D
  refine Set.mem_biUnion (x := D'.support) ⟨?_, D', ⟨?_, ?_⟩, rfl⟩ ?_
  · rw [hD', Finset.card_map, h1]
  · rw [Finsupp.sum_embDomain]; exact h2
  · rw [Finsupp.sum_embDomain]
    simp only [he, smul_add]
    rw [Finsupp.sum_add, h3, zero_add, Finsupp.sum, ← Finset.sum_smul]
    change (D.sum fun _ m => m) • _ = 0
    rw [h2, zero_smul]
  · rw [Finset.mem_coe, hD', Finset.mem_map]
    exact ⟨g₀, hg₀, by rw [he]; abel⟩

end group

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)

open Classical in
/-- Abel's theorem, the direction needed here: degree and group sum zero give a principal divisor. -/
lemma principal_of_sum {D : W.Point →₀ ℤ} (h1 : (D.sum fun _ m => m) = 0)
    (h2 : (D.sum fun P m => m • P) = 0) : IsPrincipalDivisor W D := by
  refine ⟨h1, ?_⟩
  have hp : ∀ P : W.Point, ClassGroup.mk W.FunctionField (pointIdeal W P) = (Point.toClass P).toMul := by
    rintro (_ | ⟨x, y, h⟩)
    · exact map_one _
    · rfl
  have h3 : ClassGroup.mk W.FunctionField (D.prod fun P m => pointIdeal W P ^ m) = 1 := by
    have h4 := congrArg (fun z => (Point.toClass z).toMul) h2
    simp only [Finsupp.sum, map_sum, map_zsmul, toMul_sum, toMul_zsmul, map_zero, toMul_zero] at h4
    rw [Finsupp.prod, map_prod, ← h4]
    exact Finset.prod_congr rfl fun P _ => by rw [map_zpow, hp]
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff] at h3
  obtain ⟨f, hf⟩ := h3
  refine ⟨f, ?_, hf⟩
  rintro rfl
  rw [FractionalIdeal.spanSingleton_zero] at hf
  exact Units.ne_zero _ hf

variable [IsAlgClosed F] [W.IsElliptic]

lemma quad_root (b c : F) : ∃ y : F, y ^ 2 + b * y + c = 0 := by
  open Polynomial in
  have hd : (X ^ 2 + C b * X + C c : F[X]).degree = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (by rw [hd]; decide)
  exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩

lemma point_over (x : F) : ∃ y, W.Nonsingular x y := by
  obtain ⟨y, hy⟩ := quad_root (W.a₁ * x + W.a₃) (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))
  refine ⟨y, W.equation_iff_nonsingular.mp ((W.equation_iff x y).mpr ?_)⟩
  linear_combination hy

instance : Infinite W.Point := by
  haveI : Infinite F := IsAlgClosed.instInfinite
  choose y hy using point_over W
  refine Infinite.of_injective (fun x => Point.some x (y x) (hy x)) fun a b h => ?_
  simpa using congrArg (fun P : W.Point => match P with | .zero => 0 | .some x _ _ => x) h

open Classical in
lemma exists_torsion : ∃ (T : W.Point) (m : ℤ), T ≠ 0 ∧ 0 < m ∧ m • T = 0 := by
  by_cases h2 : (2 : F) = 0
  · have h3 : (3 : F) ≠ 0 := by
      intro h3; exact one_ne_zero (α := F) (by linear_combination h3 - h2)
    obtain ⟨x, hx⟩ : ∃ x : F, 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ = 0 := by
      open Polynomial in
      have hd : (C 3 * X ^ 4 + C W.b₂ * X ^ 3 + C (3 * W.b₄) * X ^ 2 + C (3 * W.b₆) * X + C W.b₈
        : F[X]).degree = 4 := by compute_degree!
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (by rw [hd]; decide)
      exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩
    obtain ⟨y, hy⟩ := point_over W x
    have he := (W.equation_iff x y).mp hy.1
    by_cases hn : y = W.negY x y
    · exact ⟨Point.some x y hy, 2, Point.some_ne_zero hy, by norm_num, by
        rw [two_zsmul]; exact Point.add_self_of_Y_eq hn⟩
    · refine ⟨Point.some x y hy, 3, Point.some_ne_zero hy, by norm_num, ?_⟩
      have hX : W.addX x x (W.slope x x y y) = x := by
        rw [slope_of_Y_ne rfl hn, addX]
        have hd : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hn
        rw [negY] at hd ⊢
        have hr := div_mul_cancel₀ (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) hd
        generalize (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (y - (-y - W.a₁ * x - W.a₃)) = r at hr ⊢
        rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hx
        apply mul_left_cancel₀ (pow_ne_zero 2 hd)
        linear_combination (-1 : F) * hx - (W.a₁ ^ 2 + 4 * W.a₂ + 12 * x) * he +
          (r * (y - (-y - W.a₁ * x - W.a₃)) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
            + W.a₁ * (y - (-y - W.a₁ * x - W.a₃))) * hr
      have hs : Point.some x y hy + Point.some x y hy = -Point.some x y hy := by
        rw [Point.add_self_of_Y_ne hn, Point.neg_some]
        congr 1
        rw [addY, negAddY, hX]; ring_nf
      have : (3 : ℤ) • Point.some x y hy = (Point.some x y hy + Point.some x y hy) + Point.some x y hy := by
        rw [← two_zsmul, ← add_one_zsmul]; norm_num
      rw [this, hs, neg_add_cancel]
  · obtain ⟨x, hx⟩ : ∃ x : F, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
      have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      open Polynomial in
      have hd : (C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ : F[X]).degree = 3 := by
        compute_degree!
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ (by rw [hd]; decide)
      exact ⟨y, by simpa [Polynomial.IsRoot] using hy⟩
    let y := -(W.a₁ * x + W.a₃) / 2
    have hy2 : 2 * y = -(W.a₁ * x + W.a₃) := by simp only [y]; field_simp
    have hy : W.Nonsingular x y := by
      refine W.equation_iff_nonsingular.mp ((W.equation_iff x y).mpr ?_)
      rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx
      have h4 : (2 * 2 : F) ≠ 0 := mul_ne_zero h2 h2
      apply mul_left_cancel₀ h4
      linear_combination (2 * y + (W.a₁ * x + W.a₃)) * hy2 - hx
    refine ⟨Point.some x y hy, 2, Point.some_ne_zero hy, by norm_num, ?_⟩
    rw [two_zsmul]
    refine Point.add_self_of_Y_eq ?_
    rw [negY]; linear_combination hy2

end DivPf

open OMA.S_mo_512828_c2 DivPf in
theorem OMA.solution : type_of% @OMA.S_mo_512828_c2.main := by
  classical
  intro F _ _ W _ n hn
  obtain ⟨T, m, hT, hm, hmT⟩ := exists_torsion W
  refine (infinite_supports hT hm hmT hn).mono ?_
  rintro Z ⟨h1, D, ⟨h2, h3⟩, h4⟩
  exact ⟨h1, D, principal_of_sum W h2 h3, h4⟩
