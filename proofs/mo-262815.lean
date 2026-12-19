import OMAStatements.S_mo_262815
import Mathlib
-- Credit: @pankajarm

theorem OMA.x286w3_l1 {M : Type} [AddCommGroup M] (a b c d e : M) (h : a + b + c = d + e) :
    d - a = b - e + c :=
  calc d - a = (d + e) - a - e := by abel
    _ = (a + b + c) - a - e := by rw [h]
    _ = b - e + c := by abel

theorem OMA.x286w3_l2 {M : Type} [AddCommGroup M] (a b c d e : M) (h : d - a = b - e + c) :
    a + b + c = d + e :=
  calc a + b + c = a + (b - e + c) + e := by abel
    _ = a + (d - a) + e := by rw [h]
    _ = d + e := by abel

open OMA.S_mo_262815 in
theorem OMA.x286w3_window (T : Window) :
      (∀ t, differential T (boundary T t) = 0) ∧
      (∀ z : Raw T, (∃ x : Descent T, forgetData x = z) ↔ differential T z = 0) ∧
      (∀ x y, Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    have h1 := T.squareB u
    have h2 := T.squareA v
    have h3 := T.naturality v
    simp only [differential, boundary, Prod.mk_eq_zero]
    refine ⟨?_, h2⟩
    rw [map_add, h1, h3]; simp
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := x.iso.target
      have h2 := x.coherence
      simp only [differential, forgetData, Prod.mk_eq_zero, AddMonoidHom.sub_apply]
      constructor
      · rw [sub_sub, sub_eq_zero]; exact h1.symm
      · rw [h2, sub_self]
    · intro h
      simp only [differential, Prod.mk_eq_zero, AddMonoidHom.sub_apply] at h
      obtain ⟨h1, h2⟩ := h
      rw [sub_sub, sub_eq_zero] at h1
      exact ⟨⟨z.1, ⟨z.2, h1.symm⟩, sub_eq_zero.mp h2⟩, rfl⟩
  · intro x y
    constructor
    · rintro ⟨c⟩
      refine ⟨(c.obj, c.iso.label), ?_⟩
      have h1 := c.iso.target
      have h2 := c.commutes
      simp only [boundary, AddMonoidHom.sub_apply]
      ext
      · simp only [Prod.fst_sub]
        exact OMA.x286w3_l1 _ _ _ _ _ h1
      · simp only [Prod.snd_sub]
        have := OMA.x286w3_l1 x.2 (T.v₀ c.iso.label) 0 y.2 (T.v₁ c.iso.label)
          (by rw [add_zero]; exact h2)
        rw [add_zero] at this; exact this
    · rintro ⟨⟨u, v⟩, h⟩
      simp only [boundary, AddMonoidHom.sub_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨⟨u, ⟨v, OMA.x286w3_l2 _ _ _ _ _ h1⟩, ?_⟩⟩
      have := OMA.x286w3_l2 x.2 (T.v₀ v) 0 y.2 (T.v₁ v) (by rw [add_zero]; exact h2)
      rw [add_zero] at this; exact this

open OMA.S_mo_262815 in
theorem OMA.x286w3_cyc (T : Window) (z : Raw T) (h : differential T z = 0) :
    T.b₁ z.1 + T.e z.2 = T.b₀ z.1 ∧ T.a₀ z.2 = T.a₁ z.2 := by
  simp only [differential, Prod.mk_eq_zero, AddMonoidHom.sub_apply] at h
  obtain ⟨h1, h2⟩ := h
  rw [sub_sub, sub_eq_zero] at h1
  exact ⟨h1.symm, sub_eq_zero.mp h2⟩

open OMA.S_mo_262815 in
def OMA.x286w3_eqv {J : Type} (T : J → Window) :
    (Σ i, Descent (T i)) ≃ (Σ i, Cycles (T i)) where
  toFun x := ⟨x.1, ⟨forgetData x.2, ((OMA.x286w3_window (T x.1)).2.1 _).1 ⟨x.2, rfl⟩⟩⟩
  invFun y := ⟨y.1, ⟨y.2.1.1, ⟨y.2.1.2, (OMA.x286w3_cyc _ _ y.2.2).1⟩,
    (OMA.x286w3_cyc _ _ y.2.2).2⟩⟩
  left_inv x := by
    obtain ⟨i, ⟨o, ⟨l, t⟩, c⟩⟩ := x
    rfl
  right_inv y := by
    obtain ⟨i, ⟨⟨a, b⟩, h⟩⟩ := y
    rfl

open OMA.S_mo_262815 in
theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨OMA.x286w3_window, ?_⟩
  intro J T r
  refine ⟨Quot.congr (OMA.x286w3_eqv T) ?_, ?_⟩
  · intro a b
    simp only [descRel, cohomRel, OMA.x286w3_eqv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨k, f, g, hf, hg, hc⟩
      exact ⟨k, f, g, hf, hg, ((OMA.x286w3_window (T k)).2.2 _ _).1 hc⟩
    · rintro ⟨k, f, g, hf, hg, hc⟩
      exact ⟨k, f, g, hf, hg, ((OMA.x286w3_window (T k)).2.2 _ _).2 hc⟩
  · intro i x
    exact ⟨_, rfl⟩
