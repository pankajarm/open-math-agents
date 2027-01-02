import OMAStatements.S_mo_372720_c2
open OMA.S_mo_372720_c2

theorem OMA.solution : type_of% @OMA.S_mo_372720_c2.main := by
  intro K G V _ _ _ _ ρ φ τ hn hf gen
  let N := ρ τ - 1
  have allStable (he : ρ τ = 1) (U : Submodule K V)
      (hu : U ∈ (ρ φ).invtSubmodule) : stable ρ U := by
    apply gen U hu
    rw [he, Module.End.mem_invtSubmodule]
    exact fun _ h => h
  constructor
  · intro hs
    obtain ⟨W,hw,hi⟩ := hs _ hf
    have closed (v : V) (hv : v ∈ W) : N v ∈ W := by
      have ht : ρ τ v ∈ W := (Module.End.mem_invtSubmodule _).mp (hw τ) hv
      exact W.sub_mem ht hv
    have kill (k : ℕ) : ∀ v ∈ W, (N^k) v = 0 → v = 0 := by
      induction k with
      | zero => intro v _ h; simpa using h
      | succ k ih =>
        intro v hv h
        rw [pow_succ, Module.End.mul_apply] at h
        have hzero := ih _ (closed v hv) h
        exact Submodule.disjoint_def.mp hi.disjoint v (LinearMap.mem_ker.mpr hzero) hv
    obtain ⟨k,hk⟩ := hn
    have he : ρ τ = 1 := by
      apply sub_eq_zero.mp
      ext v
      have hv : v ∈ LinearMap.ker N ⊔ W := hi.sup_eq_top.symm ▸ (show v ∈ (⊤ : Submodule K V) from trivial)
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
      have eq := kill k y hy (by rw [show N^k = 0 from hk]; rfl)
      rw [eq, add_zero]
      exact LinearMap.mem_ker.mp hx
    refine ⟨he, Module.End.isSemisimple_iff.mpr ?_⟩
    intro U hu
    obtain ⟨Q,hQ,hc⟩ := hs U (allStable he U hu)
    exact ⟨Q,hQ φ,hc⟩
  · rintro ⟨he,hφ⟩ U hu
    obtain ⟨W,hw,hc⟩ := Module.End.isSemisimple_iff.mp hφ U (hu φ)
    exact ⟨W,allStable he W hw,hc⟩
