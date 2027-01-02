import OMAStatements.S_mo_366203_c2
open OMA.S_mo_366203_c2

theorem OMA.solution : type_of% @OMA.S_mo_366203_c2.main := by
  intro I J H _ _ _ _ _ endpt δ hc hd he
  let v : I ⊕ J := .inl (Classical.arbitrary I)
  let c : ℚ →ₗ[ℚ] ((I ⊕ J) → ℚ) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ci : Function.Injective c := by
    intro x y h
    exact congrFun h v
  have hk : LinearMap.ker (incidence endpt) = LinearMap.range c := by
    ext f
    constructor
    · intro hf
      change incidence endpt f = 0 at hf
      have hs : {x | f x = f v} = Set.univ := by
        apply hc
        · intro j ε
          have h : f (.inl (endpt j ε)) - f (.inr j) = 0 := congrFun hf (j,ε)
          change f (.inl (endpt j ε)) = f v ↔ f (.inr j) = f v
          rw [sub_eq_zero.mp h]
        · exact ⟨v,rfl⟩
      refine ⟨f v, ?_⟩
      funext x
      have hx : x ∈ {x | f x = f v} := by rw [hs]; exact Set.mem_univ _
      exact Eq.symm hx
    · rintro ⟨a,rfl⟩
      rw [LinearMap.mem_ker]
      funext b
      exact sub_self a
  have hr := (incidence endpt).finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj ci, Module.finrank_self, Module.finrank_pi,
      Fintype.card_sum] at hr
  have hδ := δ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd, finrank_top, he, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_bool] at hδ
  let : FiniteDimensional ℚ H := FiniteDimensional.of_surjective δ hd
  refine ⟨inferInstance, by omega, ?_⟩
  intro hI
  have hi : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I, fun _ => Subsingleton.elim _ _⟩
  have hh : Module.finrank ℚ H = Fintype.card J := by omega
  have hiδ : Function.Injective (δ.comp (onFirstBranch J)) := by
    intro a b hab
    have hk' : onFirstBranch J (a - b) ∈ LinearMap.ker δ := by
      rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
      exact hab
    rw [he] at hk'
    obtain ⟨f,hf⟩ := hk'
    funext j
    have ht : f (.inl (endpt j true)) - f (.inr j) = a j - b j :=
      congrFun hf (j,true)
    have hf' : f (.inl (endpt j false)) - f (.inr j) = 0 := congrFun hf (j,false)
    rw [Subsingleton.elim (endpt j true) (endpt j false), hf'] at ht
    exact sub_eq_zero.mp ht.symm
  refine ⟨hh, hiδ, ?_⟩
  have heq : Module.finrank ℚ (J → ℚ) = Module.finrank ℚ H := by
    rw [Module.finrank_pi, hh]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hiδ
