import OMAStatements.S_mo_331596_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_331596_c2

private lemma recovers (τ : ℂ) (hτ : 0 < τ.im) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (z : ℂ) :
    higgs τ u v = z ↔ character τ z (1,0) = u ∧ character τ z (0,1) = v := by
  have logeq (x y : ℝ) (hy : 0 < y) : Real.exp x = y ↔ x = Real.log y := by
    conv_lhs => rhs; rw [← Real.exp_log hy]
    exact Real.exp_injective.eq_iff
  rw [Complex.ext_iff]
  simp only [character, logeq _ _ hu, logeq _ _ hv, Int.cast_one,Int.cast_zero,
    zero_mul,one_mul,add_zero,zero_add,mul_one,Complex.mul_re,higgs]
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hτ.ne')]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith [congrArg (· * τ.re) a]

theorem OMA.solution : type_of% @OMA.S_mo_331596_c2.main := by
  intro τ hτ
  refine ⟨?_,recovers τ hτ,?_,?_⟩
  · intro z p q
    refine ⟨Real.exp_pos _,?_⟩
    unfold character
    rw [← Real.exp_add,Prod.fst_add,Prod.snd_add,Int.cast_add,Int.cast_add]
    have e : z * (((p.1 : ℂ) + q.1) + (p.2 + (q.2 : ℂ)) * τ) =
        z * (p.1 + p.2 * τ) + z * (q.1 + q.2 * τ) := by ring
    rw [e,Complex.add_re,mul_add]
  · intro σ hσ h
    have same (z : ℂ) : (z * σ).re = (z * τ).re := by
      have hu : 0 < character τ z (1,0) := Real.exp_pos _
      have hv : 0 < character τ z (0,1) := Real.exp_pos _
      have key := (recovers σ hσ _ _ hu hv z).mp
        ((h _ _ hu hv).symm.trans ((recovers τ hτ _ _ hu hv z).mpr ⟨rfl,rfl⟩))
      have hr := Real.exp_injective key.2
      simp only [Int.cast_zero,Int.cast_one,one_mul,zero_add] at hr
      linarith
    apply Complex.ext
    · simpa using (same 1).symm
    simpa using (same Complex.I).symm
  intro σ z a b c d hσ eq
  apply (recovers σ hσ _ _ (Real.exp_pos _) (Real.exp_pos _) _).mpr
  simp only [character, Int.cast_zero,Int.cast_one,zero_mul,one_mul,add_zero,zero_add,mul_one]
  rw [mul_assoc z, add_mul,eq]
  exact ⟨trivial,rfl⟩
