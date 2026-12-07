import OMAStatements.S_mo_251560
import Mathlib
namespace OMA.Aux269

open OMA.S_mo_251560

theorem seg_bounds (x y t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min x y ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

theorem frac01 (a b X : ℝ) (hab : a ≠ b) (h1 : min a b ≤ X) (h2 : X ≤ max a b) :
    0 ≤ (X - a) / (b - a) ∧ (X - a) / (b - a) ≤ 1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le] at h1
    rw [max_eq_right h.le] at h2
    have hp : 0 < b - a := by linarith
    exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩
  · rw [min_eq_right h.le] at h1
    rw [max_eq_left h.le] at h2
    have hp : b - a < 0 := by linarith
    exact ⟨div_nonneg_of_nonpos (by linarith) hp.le, (div_le_one_of_neg hp).2 (by linarith)⟩

theorem oneD (a b c d : ℝ) (hab : a ≠ b) (h : intervalOverlap a b c d) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ a + t * (b - a) = c + s * (d - c) := by
  unfold intervalOverlap at h
  have hab' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  by_cases hcd : c = d
  · subst hcd
    rw [min_self, max_self] at h
    have h1 : min a b ≤ c := le_trans (le_max_left _ _) (le_trans h (min_le_right _ _))
    have h2 : c ≤ max a b := le_trans (le_max_right _ _) (le_trans h (min_le_left _ _))
    obtain ⟨t0, t1⟩ := frac01 a b c hab h1 h2
    refine ⟨(c - a) / (b - a), 0, t0, t1, le_refl _, zero_le_one, ?_⟩
    rw [div_mul_cancel₀ _ hab']
    ring
  have hcd' : d - c ≠ 0 := sub_ne_zero.2 (Ne.symm hcd)
  set X := max (min a b) (min c d) with hX
  obtain ⟨t0, t1⟩ := frac01 a b X hab (le_max_left _ _) (le_trans h (min_le_left _ _))
  obtain ⟨s0, s1⟩ := frac01 c d X hcd (le_max_right _ _) (le_trans h (min_le_right _ _))
  refine ⟨(X - a) / (b - a), (X - c) / (d - c), t0, t1, s0, s1, ?_⟩
  rw [div_mul_cancel₀ _ hab', div_mul_cancel₀ _ hcd']
  ring

theorem closed_to_test (a b c d : Point) (h : closedMeet a b c d) : testMeet a b c d := by
  obtain ⟨t, s, t0, t1, s0, s1, ex, ey⟩ := h
  have bx := seg_bounds a.1 b.1 t t0 t1
  have bx' := seg_bounds c.1 d.1 s s0 s1
  have byy := seg_bounds a.2 b.2 t t0 t1
  have byy' := seg_bounds c.2 d.2 s s0 s1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold intervalOverlap
    rw [ex] at bx
    exact le_trans (max_le bx.1 bx'.1) (le_min bx.2 bx'.2)
  · unfold intervalOverlap
    rw [ey] at byy
    exact le_trans (max_le byy.1 byy'.1) (le_min byy.2 byy'.2)
  · unfold orient
    have key : (1 - s) * ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) +
        s * ((b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1)) = 0 := by
      linear_combination (-(b.1-a.1)) * ey + (b.2-a.2) * ex
    set o1 := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
    set o2 := (b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1)
    have e : o1 * o2 = -(s * o2^2 + (1 - s) * o1^2) := by
      linear_combination (o1 + o2) * key
    rw [e]
    have : 0 ≤ s * o2^2 + (1 - s) * o1^2 := by
      have := mul_nonneg s0 (sq_nonneg o2)
      have := mul_nonneg (sub_nonneg.2 s1) (sq_nonneg o1)
      linarith
    linarith
  · unfold orient
    have key : (1 - t) * ((d.1-c.1)*(a.2-c.2)-(d.2-c.2)*(a.1-c.1)) +
        t * ((d.1-c.1)*(b.2-c.2)-(d.2-c.2)*(b.1-c.1)) = 0 := by
      linear_combination ((d.1-c.1)) * ey - (d.2-c.2) * ex
    set o1 := (d.1-c.1)*(a.2-c.2)-(d.2-c.2)*(a.1-c.1)
    set o2 := (d.1-c.1)*(b.2-c.2)-(d.2-c.2)*(b.1-c.1)
    have e : o1 * o2 = -(t * o2^2 + (1 - t) * o1^2) := by
      linear_combination (o1 + o2) * key
    rw [e]
    have : 0 ≤ t * o2^2 + (1 - t) * o1^2 := by
      have := mul_nonneg t0 (sq_nonneg o2)
      have := mul_nonneg (sub_nonneg.2 t1) (sq_nonneg o1)
      linarith
    linarith

theorem test_to_closed (a b c d : Point) (hab : a ≠ b) (h : testMeet a b c d) :
    closedMeet a b c d := by
  obtain ⟨⟨hx, hy⟩, h1, h2⟩ := h
  unfold orient at h1 h2
  set D := (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) with hD
  by_cases hpar : D = 0
  · -- parallel: all collinear
    have o12 : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) = 0 ∧
        (b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1) = 0 := by
      have e : (b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1) =
          ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)) + D := by rw [hD]; ring
      rw [hpar, add_zero] at e
      rw [e] at h1 ⊢
      have := mul_self_nonneg ((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))
      have : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) = 0 := by nlinarith
      exact ⟨this, this⟩
    obtain ⟨o1, o2⟩ := o12
    by_cases hx1 : a.1 = b.1
    · have hy1 : a.2 ≠ b.2 := fun h => hab (Prod.ext hx1 h)
      obtain ⟨t, s, t0, t1, s0, s1, e⟩ := oneD a.2 b.2 c.2 d.2 hy1 hy
      refine ⟨t, s, t0, t1, s0, s1, ?_, e⟩
      have hb : b.2 - a.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
      apply mul_left_cancel₀ hb
      linear_combination (b.1 - a.1) * e + (1 - s) * o1 + s * o2
    · have hb : b.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
      obtain ⟨t, s, t0, t1, s0, s1, e⟩ := oneD a.1 b.1 c.1 d.1 hx1 hx
      refine ⟨t, s, t0, t1, s0, s1, e, ?_⟩
      apply mul_left_cancel₀ hb
      linear_combination (b.2 - a.2) * e - (1 - s) * o1 - s * o2
  · -- nonparallel
    set o1 := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) with ho1
    set o2 := (b.1-a.1)*(d.2-a.2)-(b.2-a.2)*(d.1-a.1) with ho2
    set o3 := (d.1-c.1)*(a.2-c.2)-(d.2-c.2)*(a.1-c.1) with ho3
    set o4 := (d.1-c.1)*(b.2-c.2)-(d.2-c.2)*(b.1-c.1) with ho4
    have e2 : o2 = o1 + D := by rw [ho1, ho2, hD]; ring
    have e4 : o4 = o3 - D := by rw [ho3, ho4, hD]; ring
    rw [e2] at h1
    rw [e4] at h2
    have hD2 : 0 < D * D := mul_self_pos.2 hpar
    refine ⟨o3 / D, -o1 / D, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show o3 / D = (o3 * D) / (D * D) by field_simp]
      exact div_nonneg (by nlinarith) hD2.le
    · rw [show o3 / D = (o3 * D) / (D * D) by field_simp]
      rw [div_le_one hD2]; nlinarith
    · rw [show -o1 / D = (-o1 * D) / (D * D) by field_simp]
      exact div_nonneg (by nlinarith) hD2.le
    · rw [show -o1 / D = (-o1 * D) / (D * D) by field_simp]
      rw [div_le_one hD2]; nlinarith
    · field_simp
      rw [ho1, ho3, hD]; ring
    · field_simp
      rw [ho1, ho3, hD]; ring

theorem io_symm (a b c d : ℝ) : intervalOverlap a b c d → intervalOverlap c d a b := by
  unfold intervalOverlap
  intro h
  rw [max_comm (min c d), min_comm (max c d)]
  exact h

theorem test_symm (a b c d : Point) (h : testMeet a b c d) : testMeet c d a b := by
  obtain ⟨⟨hx, hy⟩, h1, h2⟩ := h
  exact ⟨⟨io_symm _ _ _ _ hx, io_symm _ _ _ _ hy⟩, h2, h1⟩

theorem closed_symm (a b c d : Point) (h : closedMeet a b c d) : closedMeet c d a b := by
  obtain ⟨t, s, t0, t1, s0, s1, ex, ey⟩ := h
  exact ⟨s, t, s0, s1, t0, t1, ex.symm, ey.symm⟩

theorem meet_iff (a b c d : Point) :
    testMeet a b c d ↔ closedMeet a b c d := by
  refine ⟨fun h => ?_, closed_to_test a b c d⟩
  by_cases hab : a = b
  · by_cases hcd : c = d
    · subst hab hcd
      obtain ⟨⟨hx, hy⟩, -, -⟩ := h
      unfold intervalOverlap at hx hy
      simp only [min_self, max_self] at hx hy
      have e1 : a.1 = c.1 := le_antisymm (le_trans (le_max_left _ _) (le_trans hx (min_le_right _ _)))
        (le_trans (le_max_right _ _) (le_trans hx (min_le_left _ _)))
      have e2 : a.2 = c.2 := le_antisymm (le_trans (le_max_left _ _) (le_trans hy (min_le_right _ _)))
        (le_trans (le_max_right _ _) (le_trans hy (min_le_left _ _)))
      exact ⟨0, 0, le_refl _, zero_le_one, le_refl _, zero_le_one, by simp [e1], by simp [e2]⟩
    · exact closed_symm _ _ _ _ (test_to_closed c d a b hcd (test_symm _ _ _ _ h))
  · exact test_to_closed a b c d hab h

end OMA.Aux269

namespace OMA.Aux269

open OMA.S_mo_251560

theorem card_fix (n : ℕ) (D : Finset (Fin n)) :
    (Finset.univ.filter (fun q : Equiv.Perm (Fin n) => ∀ i ∈ D, q i = i)).card =
      (n - D.card).factorial := by
  classical
  rw [← Fintype.card_subtype]
  have e : {q : Equiv.Perm (Fin n) // ∀ i ∈ D, q i = i} ≃ Equiv.Perm {a : Fin n // a ∉ D} :=
    (Equiv.subtypeEquivRight (fun q => by simp)).trans
      (Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∉ D)).symm
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin]

theorem card_shift (n : ℕ) (D : Finset (Fin n)) (p0 : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i ∈ D, p i = p0 i)).card =
    (Finset.univ.filter (fun q : Equiv.Perm (Fin n) => ∀ i ∈ D, q i = i)).card := by
  apply Finset.card_bij' (fun p _ => p0⁻¹ * p) (fun q _ => p0 * q)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i hi
    rw [Equiv.Perm.mul_apply, hp i hi]
    simp
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    intro i hi
    rw [Equiv.Perm.mul_apply, hq i hi]
  · intro p _
    exact mul_inv_cancel_left p0 p
  · intro q _
    exact inv_mul_cancel_left p0 q

open Classical in
theorem card_fits {n : ℕ} (U : Mask n) (p0 : Equiv.Perm (Fin n)) (hp0 : ∀ m ∈ U, fitsMark p0 m) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m)).card =
      (n - (domain U).card).factorial := by
  classical
  have : Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m) =
      Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i ∈ domain U, p i = p0 i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hi
      unfold domain at hi
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hi
      rcases hi with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
      · exact (h m hm).1.trans (hp0 m hm).1.symm
      · exact (h m hm).2.trans (hp0 m hm).2.symm
    · intro h m hm
      refine ⟨(h _ ?_).trans (hp0 m hm).1, (h _ ?_).trans (hp0 m hm).2⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
  rw [this, card_shift, card_fix]

open Classical in
theorem weight_eq {n : ℕ} (U : Mask n) :
    weight U = (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m)).card := by
  classical
  unfold weight
  split_ifs with h
  · obtain ⟨p0, hp0⟩ := h
    rw [card_fits U p0 hp0]
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact h ⟨p, hp⟩

def emb {n : ℕ} (p : Equiv.Perm (Fin n)) (ij : Pair n) : Mark n := (ij, (p ij.1, p ij.2))

open Classical in
theorem step2 {n : ℕ} (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R)
    (p : Equiv.Perm (Fin n)) :
    ∑ V ∈ (crosses A B p).powerset, ∏ ij ∈ V, (z ij - 1) =
      ∑ U ∈ (geomMask A B).powerset.filter (fun U => ∀ m ∈ U, fitsMark p m),
        ∏ m ∈ U, (z m.1 - 1) := by
  classical
  apply Finset.sum_bij' (fun V _ => V.image (emb p)) (fun U _ => U.image Prod.fst)
  · intro V _
    rw [Finset.image_image]
    exact Finset.image_id'
  · intro U hU
    rw [Finset.mem_filter] at hU
    ext m
    simp only [Finset.mem_image, emb]
    constructor
    · rintro ⟨ij, ⟨m', hm', rfl⟩, rfl⟩
      have f := hU.2 m' hm'
      convert hm' using 1
      exact Prod.ext rfl (Prod.ext f.1 f.2)
    · intro hm
      have f := hU.2 m hm
      exact ⟨m.1, ⟨m, hm, rfl⟩, Prod.ext rfl (Prod.ext f.1 f.2)⟩
  · intro V _
    rw [Finset.prod_image]
    · rfl
    · intro x _ y _ hxy
      exact congrArg Prod.fst hxy


  · intro V hV
    rw [Finset.mem_powerset] at hV
    rw [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨ij, hij, rfl⟩ := hm
      have := hV hij
      unfold crosses at this
      rw [Finset.mem_filter] at this
      unfold geomMask
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨this.2.1, p.injective.ne this.2.1.ne⟩,
        (meet_iff _ _ _ _).2 this.2.2⟩
    · intro m hm
      obtain ⟨ij, _, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨rfl, rfl⟩
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have g := hU.1 hm
    have f := hU.2 m hm
    unfold geomMask at g
    rw [Finset.mem_filter] at g
    unfold crosses
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, g.2.1.1, ?_⟩
    rw [f.1, f.2]
    exact (meet_iff _ _ _ _).1 g.2.2
open Classical in
theorem part1 (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R) :
    ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
      ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1 - 1) := by
  classical
  calc ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij
      = ∑ p : Equiv.Perm (Fin n), ∑ U ∈ (geomMask A B).powerset.filter
          (fun U => ∀ m ∈ U, fitsMark p m), ∏ m ∈ U, (z m.1 - 1) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [show ∏ ij ∈ crosses A B p, z ij = ∏ ij ∈ crosses A B p, ((z ij - 1) + 1) by simp,
          Finset.prod_add_one]
        exact step2 A B R z p
    _ = ∑ p : Equiv.Perm (Fin n), ∑ U ∈ (geomMask A B).powerset,
          if (∀ m ∈ U, fitsMark p m) then ∏ m ∈ U, (z m.1 - 1) else 0 := by
        simp_rw [Finset.sum_filter]
    _ = ∑ U ∈ (geomMask A B).powerset, ∑ p : Equiv.Perm (Fin n),
          if (∀ m ∈ U, fitsMark p m) then ∏ m ∈ U, (z m.1 - 1) else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun U _ => ?_)
        rw [weight_eq U, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end OMA.Aux269

namespace OMA.Aux269

open OMA.S_mo_251560 Polynomial

theorem cp {n : ℕ} (A B : Fin n → Point) :
    crossingPolynomial A B = (profile (geomMask A B)).comp (X - 1) := by
  have h := part1 n A B (Polynomial ℤ) (fun _ => X)
  unfold crossingPolynomial profile
  simp only [Finset.prod_const] at h
  rw [h, Polynomial.sum_comp]
  refine Finset.sum_congr rfl (fun U _ => ?_)
  simp [Polynomial.mul_comp]

open Classical in
theorem attain_eq (n : ℕ) :
    attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) := by
  ext f
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨A, B, hd, rfl⟩
    refine ⟨profile (geomMask A B), ?_, (cp A B).symm⟩
    unfold profiles
    rw [Finset.mem_image]
    refine ⟨geomMask A B, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), A, B, hd, fun m => ?_⟩
    unfold geomMask
    rw [Finset.mem_filter]
    simp
  · rintro ⟨g, hg, rfl⟩
    unfold profiles at hg
    rw [Finset.mem_image] at hg
    obtain ⟨T, hT, rfl⟩ := hg
    rw [Finset.mem_filter] at hT
    obtain ⟨-, A, B, hd, hm⟩ := hT
    have : T = geomMask A B := by
      ext m
      rw [hm m]
      unfold geomMask
      rw [Finset.mem_filter]
      simp
    exact ⟨A, B, hd, by rw [cp, this]⟩

theorem comp_inj : Function.Injective (fun g : Polynomial ℤ => g.comp (X - 1)) := by
  intro g h e
  have := congrArg (fun q : Polynomial ℤ => q.comp (X + 1)) e
  simpa [Polynomial.comp_assoc] using this

theorem univ2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := congrArg (fun q : Equiv.Perm (Fin 2) => q 0) h
    simp at this
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_pair hne]
  rfl

open Classical in
theorem crosses2 (A B : Fin 2 → Point) (p : Equiv.Perm (Fin 2)) :
    crosses A B p = if closedMeet (A 0) (B (p 0)) (A 1) (B (p 1)) then {(0, 1)} else ∅ := by
  ext ⟨i, j⟩
  unfold crosses
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> fin_cases i <;> fin_cases j <;> simp [h]

open Classical in
theorem cp2 (A B : Fin 2 → Point) :
    crossingPolynomial A B = (if closedMeet (A 0) (B 0) (A 1) (B 1) then X else 1) +
      (if closedMeet (A 0) (B 1) (A 1) (B 0) then X else 1) := by
  classical
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have := congrArg (fun q : Equiv.Perm (Fin 2) => q 0) h
    simp at this
  unfold crossingPolynomial
  rw [univ2, Finset.sum_pair hne, crosses2, crosses2]
  have a1 : (1 : Equiv.Perm (Fin 2)) 0 = 0 := rfl
  have a2 : (1 : Equiv.Perm (Fin 2)) 1 = 1 := rfl
  have a3 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left _ _
  have a4 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right _ _
  rw [a1, a2, a3, a4]
  split_ifs <;> simp

open Classical in
theorem part3 : attainable 2 = {(2 : Polynomial ℤ), 1 + X, 2 * X} := by
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, B, -, rfl⟩
    rw [cp2]
    split_ifs
    · right; right; ring
    · right; left; ring
    · right; left; ring
    · left; norm_num
  · rintro (rfl | rfl | rfl)
    · refine ⟨![((0 : ℝ), (0 : ℝ)), (1, 1)], ![((1 : ℝ), (0 : ℝ)), (0, 1)], ?_, ?_⟩
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [Prod.ext_iff] at hxy ⊢
      · have h1 : ¬ closedMeet (![((0 : ℝ), (0 : ℝ)), (1, 1)] 0) (![((1 : ℝ), (0 : ℝ)), (0, 1)] 0)
            (![((0 : ℝ), (0 : ℝ)), (1, 1)] 1) (![((1 : ℝ), (0 : ℝ)), (0, 1)] 1) := by
          rintro ⟨t, s, -, -, -, -, -, ey⟩
          simp at ey
        have h2 : ¬ closedMeet (![((0 : ℝ), (0 : ℝ)), (1, 1)] 0) (![((1 : ℝ), (0 : ℝ)), (0, 1)] 1)
            (![((0 : ℝ), (0 : ℝ)), (1, 1)] 1) (![((1 : ℝ), (0 : ℝ)), (0, 1)] 0) := by
          rintro ⟨t, s, -, -, -, -, ex, -⟩
          simp at ex
        rw [cp2, if_neg h1, if_neg h2]
        norm_num
    · refine ⟨![((0 : ℝ), (0 : ℝ)), (0, 1)], ![((1 : ℝ), (0 : ℝ)), (1, 1)], ?_, ?_⟩
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [Prod.ext_iff] at hxy ⊢
      · have h1 : ¬ closedMeet (![((0 : ℝ), (0 : ℝ)), (0, 1)] 0) (![((1 : ℝ), (0 : ℝ)), (1, 1)] 0)
            (![((0 : ℝ), (0 : ℝ)), (0, 1)] 1) (![((1 : ℝ), (0 : ℝ)), (1, 1)] 1) := by
          rintro ⟨t, s, -, -, -, -, -, ey⟩
          simp at ey
        have h2 : closedMeet (![((0 : ℝ), (0 : ℝ)), (0, 1)] 0) (![((1 : ℝ), (0 : ℝ)), (1, 1)] 1)
            (![((0 : ℝ), (0 : ℝ)), (0, 1)] 1) (![((1 : ℝ), (0 : ℝ)), (1, 1)] 0) := by
          refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
            simp <;> norm_num
        rw [cp2, if_neg h1, if_pos h2]
    · refine ⟨![((0 : ℝ), (0 : ℝ)), (1, 0)], ![((2 : ℝ), (0 : ℝ)), (3, 0)], ?_, ?_⟩
      · intro x y hxy
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [Prod.ext_iff] at hxy ⊢ <;> norm_num at hxy
      · have h1 : closedMeet (![((0 : ℝ), (0 : ℝ)), (1, 0)] 0) (![((2 : ℝ), (0 : ℝ)), (3, 0)] 0)
            (![((0 : ℝ), (0 : ℝ)), (1, 0)] 1) (![((2 : ℝ), (0 : ℝ)), (3, 0)] 1) := by
          refine ⟨1/2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
            simp <;> norm_num
        have h2 : closedMeet (![((0 : ℝ), (0 : ℝ)), (1, 0)] 0) (![((2 : ℝ), (0 : ℝ)), (3, 0)] 1)
            (![((0 : ℝ), (0 : ℝ)), (1, 0)] 1) (![((2 : ℝ), (0 : ℝ)), (3, 0)] 0) := by
          refine ⟨1/3, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
            simp <;> norm_num
        rw [cp2, if_pos h1, if_pos h2]
        ring

end OMA.Aux269

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_251560.main := by
  refine ⟨OMA.Aux269.part1, fun n => ⟨OMA.Aux269.attain_eq n, ?_⟩, OMA.Aux269.part3⟩
  rw [OMA.Aux269.attain_eq n, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ OMA.Aux269.comp_inj]
