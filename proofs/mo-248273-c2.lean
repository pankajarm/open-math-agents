import OMAStatements.S_mo_248273_c2

open OMA.S_mo_248273_c2

namespace RelativeForms
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
private lemma dp (A : Forms X) (x : X) : A.p (A.d x) = A.p (A.q x) := by
  simp [Forms.d, A.pp]

private lemma dq (A : Forms X) (x : X) : A.q (A.d x) = -A.p (A.q x) := by
  simp [Forms.d, A.qq, A.anti]

private def square (V : Type) [AddCommGroup V] [Module ℂ V] :
    Forms (V × V × V × V) where
  p := { toFun := fun x => (0, x.1, 0, x.2.2.1)
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp }
  q := { toFun := fun x => (0, 0, x.1, -x.2.1)
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp }
  pp := by intros; rfl
  qq := by intros; simp
  anti := by intros; simp

private def corner (V : Type) [AddCommGroup V] [Module ℂ V] :
    Forms (V × V × V) where
  p := { toFun := fun x => (0, x.1, 0)
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp }
  q := { toFun := fun x => (0, 0, x.1)
         map_add' := by intros; simp [add_comm]
         map_smul' := by intros; simp }
  pp := by intros; rfl
  qq := by intros; rfl
  anti := by intros; simp

end
end RelativeForms

open RelativeForms
theorem OMA.solution : type_of% @OMA.S_mo_248273_c2.main := by
  constructor
  · intro X Y _ _ _ _ A B r hr sur hB
    have rd (y) : r (B.d y) = A.d (r y) := by
      simp only [Forms.d, LinearMap.add_apply, map_add, hr.1, hr.2]
    have criterion : DD A ↔ ∀ y, r (B.p (B.q y)) = 0 →
        ∃ z, A.d (r z) = 0 ∧ B.p (B.q z) = B.p (B.q y) := by
      constructor
      · intro hA y hy
        rw [hr.1, hr.2] at hy
        obtain ⟨x, hx⟩ := hA (r y) (by rw [dp,hy]) (by rw [dq,hy,neg_zero])
        obtain ⟨w, hw⟩ := sur x
        refine ⟨y - B.q w, ?_, ?_⟩
        · rw [map_sub, hr.2, hw, map_sub, ← hx]
          simp only [Forms.d, LinearMap.add_apply, A.qq, add_zero, sub_self]
        · rw [map_sub, B.qq, sub_zero]
      · intro cond x hp _
        obtain ⟨y, rfl⟩ := sur x
        obtain ⟨z, hz, he⟩ := cond y (by rw [hr.1, hr.2, ← dp]; exact hp)
        have h : B.p (B.q (y-z)) = 0 := by rw [map_sub, map_sub, he, sub_self]
        obtain ⟨w, hw⟩ := hB (y-z) (by rw [dp,h]) (by rw [dq,h,neg_zero])
        use r w
        rw [← hr.2, ← hr.1, hw, rd, map_sub, map_sub, hz, sub_zero]
    have sufficient : relativeBC B r → DD A := by
      intro bc
      apply criterion.mpr
      intro y hy
      obtain ⟨z, hz, he⟩ := bc y hy
      exact ⟨z, by rw [hz, map_zero], he⟩
    refine ⟨criterion, sufficient, fun lift => ⟨?_, sufficient⟩, ?_⟩
    · intro hA y hy
      obtain ⟨z, hz, he⟩ := criterion.mp hA y hy
      obtain ⟨w, hw, hd⟩ := lift (r z) hz
      refine ⟨z-w, by rw [map_sub, hw, sub_self], ?_⟩
      rw [map_sub, map_sub, he, ← dp B w, hd, map_zero, sub_zero]
    · intro s hs inv
      apply sufficient
      intro y hy
      refine ⟨y-s (r y), by rw [map_sub, inv (r y), sub_self], ?_⟩
      rw [map_sub, map_sub, ← hs.2, ← hs.1, ← hr.2, ← hr.1, hy, map_zero, sub_zero]
  · intro V _ _ _
    let r : (V × V × V × V) →ₗ[ℂ] (V × V × V) :=
      { toFun := fun x => (x.1, x.2.1, x.2.2.1)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine ⟨corner V, square V, r, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun x => ⟨(x.1,x.2.1,x.2.2,0),rfl⟩, ?_, ?_⟩
    · rintro ⟨a,b,c,d⟩ h _
      rw [dp] at h
      have ha : a = 0 := congrArg (fun x : V × V × V × V => x.2.2.2) h
      use (c + -b, 0, 0, 0)
      simp [Forms.d, square, ha]
    · intro h
      obtain ⟨a, ha⟩ := exists_ne (0 : V)
      obtain ⟨z, hz⟩ := h (a,0,0) (by rw [dp]; rfl) (by rw [dq]; simp [corner])
      have h0 := congrArg (fun x : V × V × V => x.2.1) hz
      simp [Forms.d, corner] at h0
      exact ha h0.symm
