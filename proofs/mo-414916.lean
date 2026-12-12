import OMAStatements.S_mo_414916
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_414916 in
theorem OMA.S_mo_414916_bdd (τ : ℂ) (hτ : 0 < τ.im) (F : Torus τ → ℂ) (hF : IsHol τ F) :
    Bornology.IsBounded (Set.range (fun z : ℂ => F (QuotientAddGroup.mk z))) := by
  set φ := fun z : ℂ => F (QuotientAddGroup.mk z) with hφ
  have hc : Continuous φ := hF.continuous
  let g : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * τ
  have hg : Continuous g := by fun_prop
  have hK : IsCompact (g '' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hg
  refine ((hK.image hc).isBounded).subset ?_
  rintro _ ⟨z, rfl⟩
  set b : ℝ := z.im / τ.im with hb
  set a : ℝ := z.re - b * τ.re with ha
  have hz : z = (a : ℂ) + (b : ℂ) * τ := by
    apply Complex.ext
    · simp [ha]
    · simp [hb]; field_simp
  refine ⟨g (a - ⌊a⌋, b - ⌊b⌋), ⟨(a - ⌊a⌋, b - ⌊b⌋), ⟨⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩,
    ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩⟩, rfl⟩, ?_⟩
  simp only [hφ]
  congr 1
  rw [QuotientAddGroup.eq]
  have h1 : ((⌊a⌋ : ℤ) : ℂ) ∈ lattice τ := by
    have : ((⌊a⌋ : ℤ) : ℂ) = (⌊a⌋ : ℤ) • (1 : ℂ) := by simp
    rw [this]; exact zsmul_mem (AddSubgroup.subset_closure (by simp)) _
  have h2 : ((⌊b⌋ : ℤ) : ℂ) * τ ∈ lattice τ := by
    have : ((⌊b⌋ : ℤ) : ℂ) * τ = (⌊b⌋ : ℤ) • τ := by simp
    rw [this]; exact zsmul_mem (AddSubgroup.subset_closure (by simp)) _
  have : -g (a - ⌊a⌋, b - ⌊b⌋) + z = ((⌊a⌋ : ℤ) : ℂ) + ((⌊b⌋ : ℤ) : ℂ) * τ := by
    simp only [g, hz]; push_cast; ring
  rw [this]
  exact add_mem h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  refine ⟨⟨fun _ => 1, differentiable_const _, fun g hg _ => ⟨g, hg, by simp⟩⟩, ?_⟩
  rintro ⟨F, hF, -, hd⟩
  apply hd
  have hconst : (fun z : ℂ => F (QuotientAddGroup.mk z)) = fun _ => F (QuotientAddGroup.mk 0) := by
    funext z
    exact hF.apply_eq_apply_of_bounded (OMA.S_mo_414916_bdd τ hτ F hF) z 0
  rw [hconst]
  exact deriv_const _ _
