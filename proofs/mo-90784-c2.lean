import OMAStatements.S_mo_90784_c2
open OMA.S_mo_90784_c2

theorem OMA.solution : type_of% @OMA.S_mo_90784_c2.main := by
  intro G K _ _ _ _ χ
  let A (f : G → K) := (∑ y : G, χ y⁻¹ * f y) / (Fintype.card G : K)
  let P : (G → K) →ₗ[K] (G → K) :=
    { toFun := fun f x => χ x * A f
      map_add' := by
        intro f h
        funext x
        simp only [A, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := by
        intro r f
        funext x
        change χ x * A (r • f) = r * (χ x * A f)
        have e : A (r • f) = r * A f := by
          simp only [A,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        rw [e,mul_left_comm] }
  have fix (c : K) : P (fun x => c * χ x) = fun x => c * χ x := by
    have e : A (fun x => c * χ x) = c := by
      have h (x : G) : χ x⁻¹ * (c * χ x) = c := by
        rw [mul_left_comm, ← map_mul, inv_mul_cancel,map_one,mul_one]
      have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [A,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact (mul_div_cancel_left₀ c hn)
    funext x
    change χ x * A (fun y => c * χ y) = c * χ x
    rw [e,mul_comm]
  have form (f : G → K) : P f = fun x => A f * χ x :=
    funext fun x => mul_comm _ _
  have trans (g : G) (f : G → K) : A (translate g f) = χ g * A f := by
    unfold A
    rw [← mul_div_assoc,← Equiv.sum_comp (Equiv.mulRight g) (fun x => χ x⁻¹ * f x), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change χ x⁻¹ * f (x*g) = χ g * (χ (x*g)⁻¹ * f (x*g))
    rw [← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  have eig (g : G) (f : G → K) (hf : P f = f) : translate g f = χ g • f := by
    rw [←hf,form]
    funext x
    simp only [translate,map_mul,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨P,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro f
    rw [form f]
    exact fix _
  · intro g f
    funext x
    change χ x * A (translate g f) = χ (x*g) * A f
    rw [trans,map_mul,mul_assoc]
  · intro f
    constructor
    · intro hf
      refine ⟨A f,hf.symm.trans (form f),?_⟩
      intro c hc
      have h := congrFun (hc.symm.trans (hf.symm.trans (form f))) 1
      simpa using h
    · rintro ⟨c,rfl,_⟩
      exact fix c
  · intro I Fr
    constructor
    · intro h f hf
      refine ⟨?_,eig Fr f hf⟩
      intro g hg
      rw [eig g f hf,h g hg,one_smul]
    · rintro ⟨g,hg,hn⟩ f hf hI
      funext x
      have e := congrFun ((eig g f hf).symm.trans (hI g hg)) x
      change χ g * f x = f x at e
      exact (mul_eq_zero.mp (show (χ g - 1) * f x = 0 by
        rw [sub_mul,e,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)
