import OMAStatements.S_mo_386810
import Mathlib
-- Credit: @pankajarm

/-- A Mathlib additive commutative group structure built from the core one. -/
abbrev OMA.helper_386810_acg (A : Type) [Lean.Grind.AddCommGroup A] : AddCommGroup A where
  add := fun x y => x + y
  zero := 0
  neg := fun x => -x
  sub := fun x y => x - y
  add_assoc := Lean.Grind.AddCommMonoid.add_assoc
  zero_add := fun a => by
    show (0 : A) + a = a
    rw [Lean.Grind.AddCommMonoid.add_comm, Lean.Grind.AddCommMonoid.add_zero]
  add_zero := Lean.Grind.AddCommMonoid.add_zero
  add_comm := Lean.Grind.AddCommMonoid.add_comm
  neg_add_cancel := Lean.Grind.AddCommGroup.neg_add_cancel
  sub_eq_add_neg := Lean.Grind.AddCommGroup.sub_eq_add_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem OMA.helper_386810_l1 (M : Type) [AddCommGroup M] (a x : M) (h : x = 0) :
    0 + a + x = a := by rw [h]; abel
theorem OMA.helper_386810_l2 (M : Type) [AddCommGroup M] (a x : M) (h : x = 0) :
    a + 0 + x = a := by rw [h]; abel
theorem OMA.helper_386810_l3 (M : Type) [AddCommGroup M] (a x : M) :
    a + (-a - x) + x = 0 := by abel
theorem OMA.helper_386810_l4 (M : Type) [AddCommGroup M] (a x y p q : M)
    (h : x + p = y + q) (hp : p = 0) (hq : q = 0) :
    (-a - x) + a + y = 0 := by
  rw [hp, hq, add_zero, add_zero] at h; rw [h]; abel
theorem OMA.helper_386810_l5 (M : Type) [AddCommGroup M] (a b d x y z w : M)
    (h : x + y = z + w) :
    a + b + x + d + y = a + (b + d + z) + w := by
  calc a + b + x + d + y = a + b + d + (x + y) := by abel
    _ = a + b + d + (z + w) := by rw [h]
    _ = a + (b + d + z) + w := by abel
theorem OMA.helper_386810_l6 (M : Type) [AddCommGroup M] (x : M) :
    0 + 0 + x = x := by abel
theorem OMA.helper_386810_l7 (M : Type) [AddCommGroup M] (p q x w r : M) :
    p + q + x = w + r ↔ w = (p + q + x) - r := by
  rw [eq_sub_iff_add_eq, eq_comm]

theorem OMA.solution : type_of% @OMA.S_mo_386810.main := by
  intro X I A _ U c hN
  obtain ⟨h0, hc⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x i j hi hj a
    have h1 := h0 x i j hi hj
    have h2 := hc x i j i j hi hj hi hj
    exact ⟨@OMA.helper_386810_l1 A (OMA.helper_386810_acg A) a _ h1.1,
      @OMA.helper_386810_l2 A (OMA.helper_386810_acg A) a _ h1.2, _,
      @OMA.helper_386810_l3 A (OMA.helper_386810_acg A) a (c i j i),
      @OMA.helper_386810_l4 A (OMA.helper_386810_acg A) a (c i j i) (c j i j) _ _ h2 h1.1 h1.2⟩
  · intro x i j k l hi hj hk hl a b d
    exact @OMA.helper_386810_l5 A (OMA.helper_386810_acg A) a b d _ _ _ _ (hc x i j k l hi hj hk hl)
  · intro i j k
    exact @OMA.helper_386810_l6 A (OMA.helper_386810_acg A) _
  · intro s i j k w
    exact @OMA.helper_386810_l7 A (OMA.helper_386810_acg A) _ _ _ _ _
