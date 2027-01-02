import OMAStatements.S_mo_37212_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_37212_c2 WeierstrassCurve

private theorem forward (R : Subring ℚ) (fin : FixedDiscriminant R) : MordellFinite R := by
  intro a ha
  let D : ℚ := -1728 * a
  have hd : D ≠ 0 := mul_ne_zero (by norm_num) ha
  let key : ℚ × ℚ → ℚ := fun P => (144 * P.1)^3 / D
  apply Set.Finite.of_finite_fibers key
  · apply (fin D hd).subset
    rintro _ ⟨⟨x,y⟩,⟨hx,hy,h⟩,rfl⟩
    change y^2 = x^3 + a at h
    refine ⟨-3*x, R.mul_mem (R.neg_mem (by simpa using R.natCast_mem 3)) hx, 2*y,
      R.mul_mem (by simpa using R.natCast_mem 2) hy, ?_, ?_⟩
    · simp only [shortModel, Δ, b₂, b₄, b₆, b₈, D]
      linear_combination -1728 * h
    · simp only [key, shortModel, c₄, b₂, b₄]
      ring
  · rintro _ ⟨⟨x,y⟩,⟨_,_,h⟩,rfl⟩
    change y^2 = x^3 + a at h
    apply (Set.finite_singleton (x, -y) |>.insert (x,y)).subset
    rintro ⟨z,w⟩ ⟨⟨_,_,hw⟩,hkey⟩
    change w^2 = z^3 + a at hw
    change (144*z)^3 / D = (144*x)^3 / D at hkey
    have eq : 144*z = 144*x :=
      (show Odd 3 by decide).pow_inj.mp ((div_left_inj' hd).mp hkey)
    have hz : z = x := mul_left_cancel₀ (by norm_num : (144:ℚ) ≠ 0) eq
    subst z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans h.symm) with rfl|rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_37212_c2.main := by
  intro R
  refine ⟨forward R, ?_⟩
  intro h₂ h₃ fin D hd
  have hne : D / (-1728) ≠ 0 := div_ne_zero hd (by norm_num)
  apply ((fin _ hne).image (fun p => (144 * p.1)^3 / D)).subset
  rintro _ ⟨A,hA,B,hB,hΔ,rfl⟩
  refine ⟨(-A * (3 : ℚ)⁻¹, B * (2 : ℚ)⁻¹), ⟨R.mul_mem (R.neg_mem hA) h₃,
    R.mul_mem hB h₂, ?_⟩, ?_⟩
  · simp only [shortModel, Δ, b₂, b₄, b₆, b₈] at hΔ
    dsimp only
    linear_combination (-1 / 1728) * hΔ
  · simp only [shortModel, c₄, b₂, b₄]
    ring
