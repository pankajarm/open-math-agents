import OMAStatements.S_mo_290586_c2
open OMA.S_mo_290586_c2

private lemma nonsplit (n : ℕ) : ∀ (u v w : ℤ), w.natAbs = n → w ≠ 0 →
    u^2 - 3*v^2 ≠ 2*w^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v w hw hw0 e
    have test : ∀ x z : ZMod 3, x^2 = 2*z^2 → x = 0 ∧ z = 0 := by decide
    have e₃ := congrArg (Int.cast : ℤ → ZMod 3) e
    push_cast at e₃
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, sub_zero] at e₃
    obtain ⟨xu, xw⟩ := test _ _ e₃
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp xu
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp xw
    norm_num at ha hc
    subst u w
    have eq : v^2 = 3*(a^2 - 2*c^2) := by linarith
    have v3 : (3 : ℤ) ∣ v := by
      have e3 := congrArg (Int.cast : ℤ → ZMod 3) eq
      push_cast at e3
      rw [show (3 : ZMod 3) = 0 by decide,zero_mul] at e3
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp
      exact (test v 0 (by simpa using e3)).1
    obtain ⟨b, rfl⟩ := v3
    rw [Int.natAbs_mul] at hw
    have hc0 : c ≠ 0 := right_ne_zero_of_mul hw0
    have hcpos := Int.natAbs_pos.mpr hc0
    norm_num at hw
    apply ih c.natAbs (by omega) a b c rfl hc0
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_290586_c2.main := by
  intro t ht ht1
  have hpar : 1 < par t := by unfold par; nlinarith
  have hp : (E t).toAffine.Equation 2 t := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (t^2 + 0*2*t + 0*t : ℚ) = 2^3 + -(1+par t)*2^2 + par t*2 + 0
    unfold par
    ring
  have hq : (E t).toAffine.Equation 1 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0^2 + 0*1*0 + 0*0 : ℚ) = 1^3 + -(1+par t)*1^2 + par t*1 + 0
    ring
  refine ⟨⟨isUnit_iff_ne_zero.mpr ?_⟩,hp,hq,?_⟩
  · have e : (E t).Δ = 16 * par t ^ 2 * (par t - 1)^2 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈,E]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by linarith)))
      (pow_ne_zero _ (by linarith))
  intro A N K _ _ _ r i ev s α hc hi he hs hin
  have hs1 : s 1 = 0 := (hs 1 (by norm_num)).mpr ⟨1,0,1,by norm_num,by norm_num⟩
  have hs2 : s 2 ≠ 0 := by
    intro h
    obtain ⟨u,v,w,hw,eq⟩ := (hs 2 (by norm_num)).mp h
    exact nonsplit _ u v w rfl hw (by exact_mod_cast eq)
  obtain ⟨b, hb⟩ := hin
  change (r b : A ⧸ i.range) = (α : A ⧸ i.range) at hb
  obtain ⟨c, hc'⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hb
  have val (x y : ℚ) (p : (E t).toAffine.Equation x y) (hx : x ≠ 0) : c = -s x := by
    have e := congrArg (ev x y p) hc'
    rwa [hc,map_sub,hi,he _ _ _ hx,zero_sub] at e
  apply hs2
  have eq := (val 2 t hp (by norm_num)).symm.trans (val 1 0 hq (by norm_num))
  exact (neg_injective eq).trans hs1
