import OMAStatements.S_mo_435249_c2

open OMA.S_mo_435249_c2

theorem OMA.solution : type_of% @OMA.S_mo_435249_c2.main := by
  intro G I _ _ _ Γ ρ N L hN _ maximal hL hinv E
  have at1 (v : I) : E v 1 = L v := by
    change L (ρ 1 v) = L v
    rw [map_one,Module.End.one_apply]
  have action (v : I) (g h : G) : E v (g*h) = E (ρ h v) g := by
    change L (ρ (g*h) v) = _
    rw [map_mul]
    rfl
  constructor
  · intro v g h γ hγ
    rw [action,action]
    exact hinv γ hγ _
  have hker : LinearMap.ker E ≤ N := by
    apply maximal
    · intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      funext h
      rw [← action,hv]
      rfl
    · intro h
      apply hL
      apply LinearMap.ext
      intro v
      have hz : E v = 0 := LinearMap.mem_ker.mp (show v ∈ LinearMap.ker E by simp [h])
      rw [← at1,hz]
      rfl
  have sub : LinearMap.ker E ≤ LinearMap.ker N.mkQ := by rwa [Submodule.ker_mkQ]
  let π := ((LinearMap.ker E).liftQ N.mkQ sub).comp E.quotKerEquivRange.symm.toLinearMap
  have fac (v : I) : π (E.rangeRestrict v) = N.mkQ v := by
    have eq : E.rangeRestrict v = E.quotKerEquivRange (Submodule.Quotient.mk v) := rfl
    rw [eq]
    simp [π]
  have onto : Function.Surjective E.rangeRestrict := by
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  refine ⟨π,⟨fac,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := N.mkQ_surjective x
    exact ⟨_,fac v⟩
  · constructor
    · intro hj v hv
      have hv' : N.mkQ v = 0 := by
        apply LinearMap.mem_ker.mp
        rwa [Submodule.ker_mkQ]
      have hz : E.rangeRestrict v = 0 := hj (by rw [fac,hv',map_zero])
      rw [← at1]
      exact congrArg (fun x : E.range => x.val 1) hz
    · intro zero
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨v,rfl⟩ := onto x
      rw [LinearMap.mem_ker,fac,← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
      apply Subtype.ext
      exact funext (fun g => zero _ (hN g v hx))
  · intro π' h
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := onto x
    rw [h.1,fac]
