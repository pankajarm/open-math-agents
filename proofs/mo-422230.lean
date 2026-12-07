import OMAStatements.S_mo_422230
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s radicalBasis socleBasis
  have : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  have : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  -- Fitting: every endomorphism is nilpotent or a unit
  have fit : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f ∨ IsUnit f := by
    intro f
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp f.eventually_isCompl_ker_pow_range_pow
    have hc := hn (n + 1) (by omega)
    rcases hind _ _ hc with h | h
    · right
      have hr : LinearMap.range (f ^ (n + 1)) = ⊤ := by
        have := hc.codisjoint
        rw [h, codisjoint_iff, bot_sup_eq] at this
        exact this
      have hu : IsUnit (f ^ (n + 1)) := by
        rw [Module.End.isUnit_iff]
        exact ⟨LinearMap.ker_eq_bot.mp h, LinearMap.range_eq_top.mp hr⟩
      exact (isUnit_pow_iff (by omega)).mp hu
    · left
      exact ⟨n + 1, LinearMap.range_eq_bot.mp h⟩
  have notunit_nil : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → ¬ IsUnit f := by
    intro f hf hu
    obtain ⟨k, hk⟩ := hf
    have := hu.pow k
    rw [hk] at this
    exact not_isUnit_zero this
  have J1 : ∀ f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M), IsNilpotent f := by
    intro f hf
    rcases fit f with h | h
    · exact h
    · exfalso
      have := Ring.jacobson_lt_top (R := Module.End Aᵐᵒᵖ M)
      exact this.ne (Ideal.eq_top_of_isUnit_mem _ hf h)
  have J2 : ∀ f : Module.End Aᵐᵒᵖ M, IsNilpotent f → f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := by
    intro f hf
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro I hI
    by_contra hfI
    have hlt : I < I ⊔ Submodule.span (Module.End Aᵐᵒᵖ M) {f} :=
      lt_of_le_of_ne le_sup_left (fun h => hfI (h ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self f)))
    have htop := hI.1.2 _ hlt
    have h1 : (1 : Module.End Aᵐᵒᵖ M) ∈ I ⊔ Submodule.span (Module.End Aᵐᵒᵖ M) {f} := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨i, hi, y, hy, hiy⟩ := Submodule.mem_sup.mp h1
    obtain ⟨g, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hgf : IsNilpotent (g • f) := by
      rcases fit (g • f) with h | h
      · exact h
      · exfalso
        rw [smul_eq_mul] at h
        obtain ⟨u, hu⟩ := h
        have hl : ((↑u⁻¹ : Module.End Aᵐᵒᵖ M) * g) * f = 1 := by
          rw [mul_assoc, ← hu]; simp
        have hinj : Function.Injective f := by
          intro a b hab
          have ha : a = ((↑u⁻¹ : Module.End Aᵐᵒᵖ M) * g * f) a := by rw [hl]; rfl
          have hb : b = ((↑u⁻¹ : Module.End Aᵐᵒᵖ M) * g * f) b := by rw [hl]; rfl
          rw [ha, hb, Module.End.mul_apply, hab, ← Module.End.mul_apply]
        obtain ⟨k, hk⟩ := hf
        have hinjk : Function.Injective (f ^ k) := by
          rw [Module.End.coe_pow]; exact hinj.iterate k
        rw [hk] at hinjk
        obtain ⟨a, b, hab⟩ := exists_pair_ne M
        exact hab (hinjk (by simp))
    have hiu : IsUnit i := by
      have : i = 1 - g • f := by rw [← hiy]; abel
      rw [this]
      exact hgf.isUnit_one_sub
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hiu)
  constructor
  · intro H i j
    exact LinearMap.mem_ker.mp (H _ (J1 _ (radicalBasis i).2) (socleBasis j).2)
  · intro H f hf x hx
    rw [LinearMap.mem_ker]
    have hfJ := J2 f hf
    let fJ : (Ring.jacobson (Module.End Aᵐᵒᵖ M)).restrictScalars K := ⟨f, hfJ⟩
    let xS : (OMA.S_mo_422230.moduleSocle Aᵐᵒᵖ M).restrictScalars K := ⟨x, hx⟩
    have ef : f = ∑ i, radicalBasis.repr fJ i • (radicalBasis i : Module.End Aᵐᵒᵖ M) := by
      have := congrArg Subtype.val (radicalBasis.sum_repr fJ)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    have ex : x = ∑ j, socleBasis.repr xS j • (socleBasis j : M) := by
      have := congrArg Subtype.val (socleBasis.sum_repr xS)
      rw [Submodule.coe_sum] at this
      simpa using this.symm
    rw [ef, ex]
    simp [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, LinearMap.map_smul_of_tower, H]
