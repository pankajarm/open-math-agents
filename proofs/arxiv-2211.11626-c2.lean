import OMAStatements.S_arxiv_2211_11626_c2
import Mathlib


namespace QSum
open OMA.S_arxiv_2211_11626_c2 Module

lemma fmi {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (hf : Function.Injective f) (p : Submodule k V) :
    finrank k (p.map f) = finrank k p :=
  (Submodule.equivMapOfInjective f hf p).finrank_eq.symm

section rk
variable {F K V W : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Module K W] [IsScalarTower F K W]

noncomputable def rk (K : Type) [Field K] [Algebra F K] [Module K W] (g : V →ₗ[F] W)
    (U : Submodule F V) : ℕ := finrank K (Submodule.span K (g '' (U : Set V)))

lemma image_le_span_basis (g : V →ₗ[F] W) (U : Submodule F V) {ι : Type} (b : Basis ι F U) :
    Submodule.span K (g '' (U : Set V)) = Submodule.span K (Set.range fun i => g (b i)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (⟨x, hx⟩ : U) ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
    have h2 : (g ∘ₗ U.subtype) ⟨x, hx⟩ ∈ (Submodule.span F (Set.range b)).map (g ∘ₗ U.subtype) :=
      Submodule.mem_map_of_mem h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact Submodule.span_le_restrictScalars F K _ h2
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (b i).2, rfl⟩

variable [FiniteDimensional F V] [FiniteDimensional K W]

lemma rk_le (g : V →ₗ[F] W) (U : Submodule F V) : rk K g U ≤ finrank F U := by
  unfold rk
  rw [image_le_span_basis (K := K) g U (finBasis F U)]
  exact (finrank_range_le_card _).trans (by simp)

lemma rk_sup (g : V →ₗ[F] W) (U Y : Submodule F V) : rk K g (U ⊔ Y) ≤ rk K g U + rk K g Y := by
  unfold rk
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨y, hy, rfl⟩)
    (Submodule.subset_span ⟨z, hz, rfl⟩)

lemma exists_compl (X U : Submodule F V) (h : X ≤ U) :
    ∃ Y, X ⊔ Y = U ∧ finrank F Y = finrank F U - finrank F X := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl X
  have h1 : X ⊔ C ⊓ U = U := by rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]
  refine ⟨C ⊓ U, h1, ?_⟩
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq X (C ⊓ U)
  have h3 : X ⊓ (C ⊓ U) = ⊥ := by rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  rw [h1, h3, finrank_bot] at h2
  omega

lemma rk_drop (g : V →ₗ[F] W) (X U : Submodule F V) (h : X ≤ U) :
    rk K g U ≤ rk K g X + (finrank F U - finrank F X) := by
  obtain ⟨Y, hY, hd⟩ := exists_compl X U h
  rw [← hd]
  calc rk K g U = rk K g (X ⊔ Y) := by rw [hY]
    _ ≤ rk K g X + rk K g Y := rk_sup g X Y
    _ ≤ _ := Nat.add_le_add_left (rk_le g Y) _

lemma rank_drop (M : QMatroid F V) (X U : Submodule F V) (h : X ≤ U) :
    M.rank U ≤ M.rank X + (finrank F U - finrank F X) := by
  obtain ⟨Y, hY, hd⟩ := exists_compl X U h
  have h1 := M.submodular X Y
  have h2 := M.rank_le Y
  rw [hY] at h1
  omega

end rk

section
variable {F K V W : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Module K W] [IsScalarTower F K W]
  [FiniteDimensional F V] [FiniteDimensional K W]

lemma rep_of (ρ : Submodule F V → ℕ) (g : V →ₗ[F] W) (h : ∀ U, ρ U = rk K g U) :
    RepresentableOver F K ρ := by
  let e : W ≃ₗ[K] (Fin (finrank K W) → K) := (finBasis K W).equivFun
  refine ⟨finrank K W, (e.toLinearMap.restrictScalars F) ∘ₗ g, fun U => ?_⟩
  rw [h U, rk, ← LinearEquiv.finrank_map_eq e, Submodule.map_span, Set.image_image]
  rfl

end

section base
variable {F K V : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {n : ℕ}

/-- Extend the scalars of a representation over `F`. -/
noncomputable def ext (K : Type) [Field K] [Algebra F K] (f : V →ₗ[F] (Fin n → F)) :
    V →ₗ[F] (Fin n → K) := (LinearMap.compLeft (Algebra.linearMap F K) (Fin n)) ∘ₗ f

lemma rk_self (f : V →ₗ[F] (Fin n → F)) (U : Submodule F V) :
    rk F f U = finrank F (U.map f) := by
  unfold rk
  rw [← Submodule.map_coe, Submodule.span_eq]

lemma rk_ext (f : V →ₗ[F] (Fin n → F)) (U : Submodule F V) :
    rk K (ext K f) U = finrank F (U.map f) := by
  have h1 : rk K (ext K f) U = finrank K (Submodule.span K
      ((LinearMap.compLeft (Algebra.linearMap F K) (Fin n)) '' (U.map f : Set (Fin n → F)))) := by
    unfold rk ext
    rw [Submodule.map_coe, Set.image_image]
    rfl
  let b := finBasis F (U.map f)
  rw [h1, image_le_span_basis (K := K) _ _ b]
  have h2 : LinearIndependent F (fun i => (b i : Fin n → F)) :=
    b.linearIndependent.map' (U.map f).subtype (Submodule.ker_subtype _)
  have h3 : LinearIndependent K (fun i => algebraMap F K ∘ (b i : Fin n → F)) :=
    linearIndependent_algebraMap_comp_iff.2 h2
  have h4 := finrank_span_eq_card h3
  rw [Fintype.card_fin] at h4
  exact h4

end base

section sum
variable {F K V₁ V₂ : Type} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    (M₁ : QMatroid F V₁) (M₂ : QMatroid F V₂)

lemma sumRank_le (U X : Submodule F (V₁ × V₂)) (h : X ≤ U) : sumRank M₁ M₂ U ≤
    M₁.rank (X.map (LinearMap.fst F V₁ V₂)) + M₂.rank (X.map (LinearMap.snd F V₁ V₂)) +
      (finrank F U - finrank F X) :=
  ciInf_le (OrderBot.bddBelow _)
    (⟨X, h⟩ : {X : Submodule F (V₁ × V₂) // X ≤ U})

lemma le_sumRank (U : Submodule F (V₁ × V₂)) (c : ℕ) (h : ∀ X ≤ U, c ≤
    M₁.rank (X.map (LinearMap.fst F V₁ V₂)) + M₂.rank (X.map (LinearMap.snd F V₁ V₂)) +
      (finrank F U - finrank F X)) : c ≤ sumRank M₁ M₂ U := by
  have : Nonempty {X : Submodule F (V₁ × V₂) // X ≤ U} := ⟨⟨U, le_rfl⟩⟩
  exact le_ciInf fun X => h X.1 X.2

lemma rank_bot {V : Type} [AddCommGroup V] [Module F V] (M : QMatroid F V) : M.rank ⊥ = 0 := by
  have := M.rank_le ⊥
  simpa using this

lemma sumRank_inl (U : Submodule F V₁) :
    sumRank M₁ M₂ (U.map (LinearMap.inl F V₁ V₂)) = M₁.rank U := by
  have hfst : (U.map (LinearMap.inl F V₁ V₂)).map (LinearMap.fst F V₁ V₂) = U := by
    rw [← Submodule.map_comp, LinearMap.fst_comp_inl, Submodule.map_id]
  have hsnd : (U.map (LinearMap.inl F V₁ V₂)).map (LinearMap.snd F V₁ V₂) = ⊥ := by
    rw [← Submodule.map_comp, LinearMap.snd_comp_inl, Submodule.map_zero]
  apply le_antisymm
  · have := sumRank_le M₁ M₂ _ _ (le_refl (U.map (LinearMap.inl F V₁ V₂)))
    rw [hfst, hsnd, rank_bot] at this
    simpa using this
  · apply le_sumRank
    intro X hX
    have h1 : X.map (LinearMap.fst F V₁ V₂) ≤ U := by
      rw [← hfst]; exact Submodule.map_mono hX
    have h2 : finrank F (X.map (LinearMap.fst F V₁ V₂)) ≤ finrank F X := Submodule.finrank_map_le _ _
    have h3 : finrank F (U.map (LinearMap.inl F V₁ V₂)) = finrank F U :=
      fmi _ LinearMap.inl_injective U
    have h5 : X = (X.map (LinearMap.fst F V₁ V₂)).map (LinearMap.inl F V₁ V₂) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, _, rfl⟩ := hX hx
        exact ⟨u, ⟨_, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨u, _, rfl⟩ := hX hy
        exact hy
    have h6 : finrank F X ≤ finrank F (X.map (LinearMap.fst F V₁ V₂)) := by
      conv_lhs => rw [h5]
      exact Submodule.finrank_map_le _ _
    have h4 := rank_drop M₁ _ _ h1
    rw [h3]
    omega

lemma sumRank_inr (U : Submodule F V₂) :
    sumRank M₁ M₂ (U.map (LinearMap.inr F V₁ V₂)) = M₂.rank U := by
  have hsnd : (U.map (LinearMap.inr F V₁ V₂)).map (LinearMap.snd F V₁ V₂) = U := by
    rw [← Submodule.map_comp, LinearMap.snd_comp_inr, Submodule.map_id]
  have hfst : (U.map (LinearMap.inr F V₁ V₂)).map (LinearMap.fst F V₁ V₂) = ⊥ := by
    rw [← Submodule.map_comp, LinearMap.fst_comp_inr, Submodule.map_zero]
  apply le_antisymm
  · have := sumRank_le M₁ M₂ _ _ (le_refl (U.map (LinearMap.inr F V₁ V₂)))
    rw [hfst, hsnd, rank_bot] at this
    simpa using this
  · apply le_sumRank
    intro X hX
    have h1 : X.map (LinearMap.snd F V₁ V₂) ≤ U := by
      rw [← hsnd]; exact Submodule.map_mono hX
    have h2 : finrank F (X.map (LinearMap.snd F V₁ V₂)) ≤ finrank F X := Submodule.finrank_map_le _ _
    have h3 : finrank F (U.map (LinearMap.inr F V₁ V₂)) = finrank F U :=
      fmi _ LinearMap.inr_injective U
    have h5 : X = (X.map (LinearMap.snd F V₁ V₂)).map (LinearMap.inr F V₁ V₂) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, _, rfl⟩ := hX hx
        exact ⟨u, ⟨_, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨u, _, rfl⟩ := hX hy
        exact hy
    have h6 : finrank F X ≤ finrank F (X.map (LinearMap.snd F V₁ V₂)) := by
      conv_lhs => rw [h5]
      exact Submodule.finrank_map_le _ _
    have h4 := rank_drop M₂ _ _ h1
    rw [h3]
    omega

lemma summands (h : RepresentableOver F K (sumRank M₁ M₂)) :
    RepresentableOver F K M₁.rank ∧ RepresentableOver F K M₂.rank := by
  obtain ⟨N, g, hg⟩ := h
  refine ⟨⟨N, g ∘ₗ LinearMap.inl F V₁ V₂, fun U => ?_⟩, ⟨N, g ∘ₗ LinearMap.inr F V₁ V₂, fun U => ?_⟩⟩
  · rw [← sumRank_inl M₁ M₂ U, hg, Submodule.map_coe, Set.image_image]; rfl
  · rw [← sumRank_inr M₁ M₂ U, hg, Submodule.map_coe, Set.image_image]; rfl

variable {n N : ℕ}

lemma rk_prod_le (g₁ : V₁ →ₗ[F] (Fin n → K)) (g₂ : V₂ →ₗ[F] (Fin N → K))
    (X : Submodule F (V₁ × V₂)) : rk K (g₁.prodMap g₂) X ≤
      rk K g₁ (X.map (LinearMap.fst F V₁ V₂)) + rk K g₂ (X.map (LinearMap.snd F V₁ V₂)) := by
  unfold rk
  set A := Submodule.span K (g₁ '' (X.map (LinearMap.fst F V₁ V₂) : Set V₁))
  set B := Submodule.span K (g₂ '' (X.map (LinearMap.snd F V₁ V₂) : Set V₂))
  have h1 : Submodule.span K ((g₁.prodMap g₂) '' (X : Set (V₁ × V₂))) ≤
      A.map (LinearMap.inl K (Fin n → K) (Fin N → K)) ⊔
        B.map (LinearMap.inr K (Fin n → K) (Fin N → K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have h : (g₁.prodMap g₂) x = LinearMap.inl K (Fin n → K) (Fin N → K) (g₁ x.1) +
        LinearMap.inr K (Fin n → K) (Fin N → K) (g₂ x.2) := by simp
    rw [h]
    exact Submodule.add_mem_sup
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩))
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩))
  calc _ ≤ _ := Submodule.finrank_mono h1
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := Nat.add_le_add (Submodule.finrank_map_le _ _) (Submodule.finrank_map_le _ _)

lemma rk_prod_ge (f : V₁ →ₗ[F] (Fin n → F)) (g₂ : V₂ →ₗ[F] (Fin N → K))
    (U : Submodule F (V₁ × V₂)) : ∃ X ≤ U,
      rk K (ext K f) (X.map (LinearMap.fst F V₁ V₂)) + rk K g₂ (X.map (LinearMap.snd F V₁ V₂)) +
        (finrank F U - finrank F X) ≤ rk K ((ext K f).prodMap g₂) U := by
  let φ : (V₁ × V₂) →ₗ[F] (Fin n → F) := f ∘ₗ LinearMap.fst F V₁ V₂
  refine ⟨U ⊓ LinearMap.ker φ, inf_le_left, ?_⟩
  set X := U ⊓ LinearMap.ker φ with hX
  have h1 : rk K (ext K f) (X.map (LinearMap.fst F V₁ V₂)) = 0 := by
    rw [rk_ext, ← Submodule.map_comp]
    have : X.map (f ∘ₗ LinearMap.fst F V₁ V₂) = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap]; exact fun x hx => hx.2
    rw [this, finrank_bot]
  -- rank-nullity for `φ` on `U`
  have h2 : finrank F (U.map φ) + finrank F X = finrank F U := by
    have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
    have e1 : LinearMap.range (φ.domRestrict U) = U.map φ := LinearMap.range_domRestrict U φ
    have e2 : (LinearMap.ker (φ.domRestrict U)).map U.subtype = X := by
      rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    rw [e1] at h
    rw [← e2, fmi U.subtype U.injective_subtype]
    exact h
  set P := Submodule.span K (((ext K f).prodMap g₂) '' (U : Set (V₁ × V₂))) with hP
  let p := LinearMap.fst K (Fin n → K) (Fin N → K)
  have h3 : finrank K (P.map p) = finrank F (U.map φ) := by
    have : U.map φ = (U.map (LinearMap.fst F V₁ V₂)).map f := Submodule.map_comp _ _ _
    rw [this, ← rk_ext (K := K) f (U.map (LinearMap.fst F V₁ V₂)), rk, hP, Submodule.map_span, Submodule.map_coe, Set.image_image,
      Set.image_image]
    rfl
  have h4 : rk K g₂ (X.map (LinearMap.snd F V₁ V₂)) ≤ finrank K (LinearMap.ker (p.domRestrict P)) := by
    unfold rk
    set B := Submodule.span K (g₂ '' (X.map (LinearMap.snd F V₁ V₂) : Set V₂))
    have h5 : B.map (LinearMap.inr K (Fin n → K) (Fin N → K)) ≤
        (LinearMap.ker (p.domRestrict P)).map P.subtype := by
      rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨Submodule.subset_span ⟨x, hx.1, ?_⟩, by simp [p]⟩
      have hx2 : f x.1 = 0 := hx.2
      have : ext K f x.1 = 0 := by
        unfold ext; rw [LinearMap.comp_apply, hx2, map_zero]
      simp [this]
    have h6 := Submodule.finrank_mono h5
    rw [fmi (LinearMap.inr K (Fin n → K) (Fin N → K)) LinearMap.inr_injective,
      fmi P.subtype P.injective_subtype] at h6
    exact h6
  have h7 := LinearMap.finrank_range_add_finrank_ker (p.domRestrict P)
  rw [LinearMap.range_domRestrict, h3] at h7
  have h8 : rk K ((ext K f).prodMap g₂) U = finrank K P := rfl
  rw [h1, h8]
  omega

lemma sum_rep (h₁ : RepresentableOver F F M₁.rank) (h₂ : RepresentableOver F K M₂.rank) :
    RepresentableOver F K (sumRank M₁ M₂) := by
  obtain ⟨n, f, hf⟩ := h₁
  obtain ⟨N, g₂, hg⟩ := h₂
  have e1 : ∀ U, M₁.rank U = rk K (ext K f) U := fun U => by
    rw [rk_ext, ← rk_self]; exact hf U
  have e2 : ∀ U, M₂.rank U = rk K g₂ U := hg
  apply rep_of (W := (Fin n → K) × (Fin N → K)) _ ((ext K f).prodMap g₂)
  intro U
  apply le_antisymm
  · obtain ⟨X, hX, h⟩ := rk_prod_ge (K := K) f g₂ U
    refine (sumRank_le M₁ M₂ U X hX).trans ?_
    rw [e1, e2]; exact h
  · apply le_sumRank
    intro X hX
    rw [e1, e2]
    exact (rk_drop _ X U hX).trans (Nat.add_le_add_right (rk_prod_le _ _ X) _)

end sum
end QSum

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626_c2.main := by
  intro F K V₁ V₂ _ _ _ _ _ _ _ _ _ M₁ M₂
  exact ⟨QSum.summands M₁ M₂, fun h₁ => ⟨fun h => (QSum.summands M₁ M₂ h).2, QSum.sum_rep M₁ M₂ h₁⟩⟩
