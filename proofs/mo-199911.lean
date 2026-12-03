import OMAStatements.S_mo_199911
import Mathlib

lemma OMA.S_mo_199911.aux_snd (x : ℂ × ℂ) (n : ℤ) :
    ((OMA.S_mo_199911.shear ^ n) x).2 = x.2 := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, ih]
    rfl
  | pred k ih =>
    rw [zpow_sub_one, LinearEquiv.mul_apply, ih]
    obtain ⟨y, rfl⟩ := OMA.S_mo_199911.shear.surjective x
    rw [show OMA.S_mo_199911.shear⁻¹ (OMA.S_mo_199911.shear y) = y from
      OMA.S_mo_199911.shear.symm_apply_apply y]
    rfl

lemma OMA.S_mo_199911.aux_mem (U : Submodule ℂ (ℂ × ℂ)) (hU : U ≠ ⊥)
    (hs : OMA.S_mo_199911.stableUnderShear U) : ((1 : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have h1 : (x.2, (0 : ℂ)) ∈ U := by
    have := U.sub_mem (hs x hx) hx
    convert this using 1
    ext <;> simp [OMA.S_mo_199911.shear]
  by_cases h2 : x.2 = 0
  · have h3 : x.1 ≠ 0 := by
      intro h; apply hx0; ext <;> simp [h, h2]
    have := U.smul_mem (x.1)⁻¹ hx
    convert this using 1
    ext <;> simp [h2, h3]
  · have := U.smul_mem (x.2)⁻¹ h1
    convert this using 1
    ext <;> simp [h2]

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  refine ⟨⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h] at this
    simp at this
  · intro h
    have : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by rw [h]; trivial
    simp at this
  · rintro ⟨g, hg⟩ x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    simp only [LinearMap.mem_ker, LinearMap.snd_apply] at hx ⊢
    rw [OMA.S_mo_199911.aux_snd, hx]
  · intro U V hU hV hsU hsV hd
    have h1 := OMA.S_mo_199911.aux_mem U hU hsU
    have h2 := OMA.S_mo_199911.aux_mem V hV hsV
    have := (Submodule.disjoint_def.mp hd) _ h1 h2
    simp at this
