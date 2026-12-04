import OMAStatements.S_mo_92986
import Mathlib

namespace OMA.S_mo_92986.Sol

open OMA.S_mo_92986

lemma incl_int (p : ℕ) (m : ℤ) :
    inclusion p (m : ZMod p) = (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) := by
  unfold inclusion
  rw [ZMod.lift_coe]
  simp [nsmul_eq_mul]

lemma incl_eq (p : ℕ) (x : ZMod p) :
    inclusion p x = (p : ZMod (p ^ 2)) * (((ZMod.cast x : ℤ)) : ZMod (p ^ 2)) := by
  conv_lhs => rw [← ZMod.intCast_zmod_cast x]
  exact incl_int p _

lemma hdvd (p : ℕ) : p ∣ p ^ 2 := by rw [pow_two]; exact dvd_mul_right p p

lemma proj_apply (p : ℕ) (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * (ZMod.cast x : ZMod p) := by
  simp [projection]

lemma proj_int (p : ℕ) (i : ZMod p) (m : ℤ) :
    projection p i (m : ZMod (p ^ 2)) = i * (m : ZMod p) := by
  rw [proj_apply, ZMod.cast_intCast (hdvd p)]

lemma proj_incl (p : ℕ) (i : ZMod p) : (projection p i).comp (inclusion p) = 0 := by
  ext x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
  rw [incl_eq]
  have : (p : ZMod (p ^ 2)) * (((ZMod.cast x : ℤ)) : ZMod (p ^ 2))
      = (((p : ℤ) * (ZMod.cast x : ℤ) : ℤ) : ZMod (p ^ 2)) := by push_cast; ring
  rw [this, proj_int]
  simp

lemma hom_one {n : ℕ} [NeZero n] {F : Type} [FunLike F (ZMod n) (ZMod n)]
    [AddMonoidHomClass F (ZMod n) (ZMod n)] (f : F) (x : ZMod n) : f x = x * f 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← nsmul_one, map_nsmul, nsmul_eq_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]

lemma proj_surj (p : ℕ) [Fact p.Prime] (i : (ZMod p)ˣ) :
    Function.Surjective (projection p (i : ZMod p)) := by
  intro y
  refine ⟨(((i⁻¹ : (ZMod p)ˣ) * y : ZMod p).val : ZMod (p ^ 2)), ?_⟩
  rw [proj_apply, ZMod.cast_natCast (hdvd p), ZMod.natCast_zmod_val]
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem sol : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : NeZero p := ⟨hp0⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [incl_eq] at hx
    have h2 : (((p : ℤ) * (ZMod.cast x : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast; exact hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 : (p : ℤ) ∣ (ZMod.cast x : ℤ) := by
      have : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p := by push_cast; ring
      rw [this] at h2
      exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp0) h2
    rw [← ZMod.intCast_zmod_cast x, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h3
  · intro i
    refine ⟨proj_incl p _, ?_⟩
    intro D _ g hg
    have hgp : g.comp (Int.castAddHom (ZMod (p ^ 2))) (p : ℤ) = 0 := by
      have := congrArg (fun f => f 1) hg
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at this
      have h1 : inclusion p 1 = (p : ZMod (p ^ 2)) := by
        have := incl_int p 1
        simpa using this
      rw [h1] at this
      simpa using this
    let v : ZMod p →+ D := ZMod.lift p ⟨g.comp (Int.castAddHom (ZMod (p ^ 2))), hgp⟩
    have hv : ∀ x : ZMod (p ^ 2), v (ZMod.cast x) = g x := by
      intro x
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
      rw [ZMod.cast_intCast (hdvd p)]
      simp only [v, ZMod.lift_coe]
      rfl
    let u : ZMod p →+ D := v.comp (AddMonoidHom.mulLeft ((i⁻¹ : (ZMod p)ˣ) : ZMod p))
    refine ⟨u, ?_, ?_⟩
    · ext x
      simp only [u, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
      rw [proj_apply, ← mul_assoc, Units.inv_mul, one_mul, hv]
    · intro w hw
      have hs := proj_surj p i
      have : w.comp (projection p i) = u.comp (projection p i) := by
        rw [hw]
        ext x
        simp only [u, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
        rw [proj_apply, ← mul_assoc, Units.inv_mul, one_mul, hv]
      exact (AddMonoidHom.cancel_right hs).1 this
  · intro i j
    refine ⟨?_, ?_⟩
    · let c : (ZMod p)ˣ := j * i⁻¹
      let e : ZMod p ≃+ ZMod p :=
        { toFun := fun x => (c : ZMod p) * x
          invFun := fun x => ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * x
          left_inv := fun x => by show _ * (_ * x) = x; rw [← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun x => by show _ * (_ * x) = x; rw [← mul_assoc, Units.mul_inv, one_mul]
          map_add' := fun x y => mul_add _ _ _ }
      refine ⟨e, ?_⟩
      ext x
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      show (c : ZMod p) * projection p i x = projection p j x
      rw [proj_apply, proj_apply, ← mul_assoc]
      congr 1
      simp only [c, Units.val_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]
    · constructor
      · rintro ⟨e, he1, he2⟩
        set c := e (1 : ZMod (p ^ 2)) with hc
        have hcp : c * (p : ZMod (p ^ 2)) = p := by
          have := congrArg (fun f => f 1) he1
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at this
          have h1 : inclusion p 1 = (p : ZMod (p ^ 2)) := by
            have := incl_int p 1
            simpa using this
          rw [h1, hom_one e] at this
          rw [mul_comm]; exact this
        have hji : (j : ZMod p) * (ZMod.cast c : ZMod p) = i := by
          have := congrArg (fun f => f 1) he2
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at this
          rw [proj_apply, proj_apply] at this
          rw [this, ZMod.cast_one (hdvd p), mul_one]
        have hc1 : (ZMod.cast c : ZMod p) = 1 := by
          rw [← ZMod.intCast_zmod_cast c, ZMod.cast_intCast (hdvd p)]
          have h2 : ((((ZMod.cast c : ℤ) - 1) * p : ℤ) : ZMod (p ^ 2)) = 0 := by
            push_cast; rw [sub_mul, hcp, one_mul, sub_self]
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
          have : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p := by push_cast; ring
          rw [this] at h2
          have h3 := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hp0) h2
          rw [← sub_eq_zero]
          have : (((ZMod.cast c : ℤ) - 1 : ℤ) : ZMod p) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h3
          push_cast at this; exact this
        rw [hc1, mul_one] at hji
        exact Units.ext hji.symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, by ext x; rfl, by ext x; rfl⟩

end OMA.S_mo_92986.Sol

theorem OMA.solution : type_of% @OMA.S_mo_92986.main := OMA.S_mo_92986.Sol.sol
