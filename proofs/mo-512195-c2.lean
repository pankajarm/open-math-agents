import OMAStatements.S_mo_512195_c2
import Mathlib

namespace Y3_512195
open MvPolynomial OMA.S_mo_512195_c2

section lin
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma exSub (C : Submodule K V) (k : ℕ) (hk : k ≤ Module.finrank K C) :
    ∃ W : Submodule K V, W ≤ C ∧ Module.finrank K W = k := by
  let b := Module.finBasis K C
  have hli : LinearIndependent K (fun i : Fin k => ((b (Fin.castLE hk i) : C) : V)) := by
    have h1 := b.linearIndependent.comp _ (Fin.castLE_injective hk)
    exact h1.map' C.subtype C.ker_subtype
  refine ⟨Submodule.span K (Set.range fun i : Fin k => ((b (Fin.castLE hk i) : C) : V)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b _).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma exEquiv (W U : Submodule K V) (h : Module.finrank K W = Module.finrank K U) :
    ∃ g : V ≃ₗ[K] V, W.map g.toLinearMap = U := by
  obtain ⟨W', hW⟩ := W.exists_isCompl
  obtain ⟨U', hU⟩ := U.exists_isCompl
  have h' : Module.finrank K W' = Module.finrank K U' := by
    have a := Submodule.finrank_add_eq_of_isCompl hW
    have b := Submodule.finrank_add_eq_of_isCompl hU
    omega
  let e := LinearEquiv.ofFinrankEq W U h
  let e' := LinearEquiv.ofFinrankEq W' U' h'
  let g := (Submodule.prodEquivOfIsCompl W W' hW).symm.trans
    ((e.prodCongr e').trans (Submodule.prodEquivOfIsCompl U U' hU))
  have hg : ∀ x : W, g x = e x := by
    intro x
    simp [g]
  refine ⟨g, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have := hg ⟨x, hx⟩
    simp only at this
    simp only [LinearEquiv.coe_coe, this]
    exact (e _).2
  · rw [LinearEquiv.finrank_map_eq, h]

lemma partb (W₁ W₂ : Submodule K V) :
    ∃ g : V ≃ₗ[K] V, W₁.map g.toLinearMap ⊓ W₂ = ⊥ ∨ W₁.map g.toLinearMap ⊔ W₂ = ⊤ := by
  obtain ⟨C, hC⟩ := W₂.exists_isCompl
  rcases le_total (Module.finrank K W₁) (Module.finrank K C) with h | h
  · obtain ⟨C', h1, h2⟩ := exSub C _ h
    obtain ⟨g, hg⟩ := exEquiv W₁ C' h2.symm
    refine ⟨g, Or.inl ?_⟩
    rw [hg, inf_comm]
    exact (hC.disjoint.mono_right h1).eq_bot
  · obtain ⟨C', h1, h2⟩ := exSub W₁ _ h
    obtain ⟨g, hg⟩ := exEquiv C' C h2
    refine ⟨g, Or.inr ?_⟩
    rw [sup_comm]
    refine top_le_iff.1 (hC.sup_eq_top.ge.trans (sup_le_sup_left ?_ _))
    rw [← hg]
    exact Submodule.map_mono h1

lemma partc (W₁ W₂ U₁ U₂ : Submodule K V) (hW : W₁ ⊔ W₂ = ⊤) (hU : U₁ ⊔ U₂ = ⊤)
    (h1 : Module.finrank K W₁ = Module.finrank K U₁) (h2 : Module.finrank K W₂ = Module.finrank K U₂) :
    ∃ g : V ≃ₗ[K] V, (W₁ ⊓ W₂).map g.toLinearMap = U₁ ⊓ U₂ := by
  apply exEquiv
  have a := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have b := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  rw [hW] at a; rw [hU] at b
  omega
end lin

section div
variable {K : Type} [Field K] {n : ℕ}

lemma const0 {P : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : IsSubvariety P) {f} (hf : f ∈ P) :
    constantCoeff f = 0 := by
  obtain ⟨hp, hh, -⟩ := h
  have h0 := hh f hf 0
  rw [homogeneousComponent_zero] at h0
  by_contra hc
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h0
    ((isUnit_iff_ne_zero.2 (by simpa [constantCoeff_eq] using hc)).map C))

noncomputable def lf : (Fin (n + 1) → K) →ₗ[K] MvPolynomial (Fin (n + 1)) K :=
  Fintype.linearCombination K (fun i => (X i : MvPolynomial (Fin (n + 1)) K))

lemma lf_hom (c : Fin (n + 1) → K) : (lf c).IsHomogeneous 1 := by
  rw [lf, Fintype.linearCombination_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isHomogeneous_C (Fin (n+1)) (c i)).mul (isHomogeneous_X K i)

lemma meets {P : Ideal (MvPolynomial (Fin (n + 1)) K)} (h : IsSubvariety P)
    {l : MvPolynomial (Fin (n + 1)) K} (hl : l.IsHomogeneous 1) (hlP : l ∉ P) : MeetsProperly l P := by
  refine ⟨hlP, ?_, ?_⟩
  · intro ht
    have h1 : (1 : MvPolynomial (Fin (n + 1)) K) ∈ P ⊔ Ideal.span {l} := ht ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have hl0 : constantCoeff l = 0 := by
      rw [constantCoeff_eq]
      exact hl.coeff_eq_zero (by simp)
    have := congrArg constantCoeff hab
    simp [const0 h ha, hl0] at this
  · intro q hq
    have := h.1
    have hqp : q.IsPrime := hq.1.1
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq) ?_
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    have : Ideal.Quotient.mk P l ∈ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K ⧸ P)) :=
      hq.1.2 (Ideal.mem_span_singleton_self _)
    exact hlP (Ideal.Quotient.eq_zero_iff_mem.1 this)

lemma parta [Infinite K] (m : ℕ) (P : Fin m → Ideal (MvPolynomial (Fin (n + 1)) K))
    (hP : ∀ j, IsSubvariety (P j)) :
    ∃ l : MvPolynomial (Fin (n + 1)) K, l ≠ 0 ∧ l.IsHomogeneous 1 ∧ ∀ j, MeetsProperly l (P j) := by
  let Q : Option (Fin m) → Ideal (MvPolynomial (Fin (n + 1)) K) := fun o => o.elim ⊥ P
  have hQ : ∀ o, ∃ i, X i ∉ Q o := by
    rintro (_ | j)
    · exact ⟨0, fun h => X_ne_zero (R := K) (0 : Fin (n+1)) (by simpa [Q] using h)⟩
    · exact (hP j).2.2
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun o => ((Q o).restrictScalars K).comap lf) (fun o ht => by
      obtain ⟨i, hi⟩ := hQ o
      have : Pi.single i (1:K) ∈ ((Q o).restrictScalars K).comap lf := ht ▸ Submodule.mem_top
      apply hi
      simpa [lf, Fintype.linearCombination_apply_single] using this)
  refine ⟨lf c, fun h => hc none ?_, lf_hom c, fun j => meets (hP j) (lf_hom c) (hc (some j))⟩
  simp [h]
end div

end Y3_512195

open Y3_512195 in
theorem OMA.solution : type_of% @OMA.S_mo_512195_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ n m P hP
    obtain ⟨l, h1, h2, h3⟩ := parta m P hP
    exact ⟨l, h1, h2, h3, fun e => by simpa using h2.pow e⟩
  · intro K V _ _ _ _ W₁ W₂
    exact partb W₁ W₂
  · intro K V _ _ _ _ W₁ W₂ U₁ U₂ a b c d
    exact partc W₁ W₂ U₁ U₂ a b c d
