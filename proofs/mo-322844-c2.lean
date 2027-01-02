import OMAStatements.S_mo_322844_c2
import Mathlib

namespace GGPS
open OMA.S_mo_322844_c2 Module

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : G →* (V ≃ₗᵢ[ℂ] V)}

/-- closed span of the orbit -/
noncomputable def orb (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) : Submodule ℂ V :=
  (Submodule.span ℂ (Set.range fun g => ρ g v)).topologicalClosure

lemma orb_le {W : Submodule ℂ V} (hW : ClosedInvariant ρ W) {v : V} (hv : v ∈ W) : orb ρ v ≤ W := by
  refine Submodule.topologicalClosure_minimal _ ?_ hW.1
  rw [Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hW.2 g v hv

lemma mem_orb (v : V) : v ∈ orb ρ v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩)

lemma closure_inv {W : Submodule ℂ V} (h : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : ClosedInvariant ρ W.topologicalClosure := by
  refine ⟨W.isClosed_topologicalClosure, fun g w hw => ?_⟩
  have h1 : Set.MapsTo (ρ g) (W : Set V) W := fun x hx => h g x hx
  exact h1.closure (ρ g).continuous hw

lemma orb_inv (v : V) : ClosedInvariant ρ (orb ρ v) := by
  apply closure_inv
  intro g w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact Submodule.subset_span ⟨g * k, by simp⟩
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

lemma orth_inv {W : Submodule ℂ V} (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : ClosedInvariant ρ Wᗮ := by
  refine ⟨W.isClosed_orthogonal, fun g x hx => ?_⟩
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  have h := hx (ρ g⁻¹ u) (hW _ u hu)
  rw [← (ρ g).inner_map_map] at h
  have : ρ g (ρ g⁻¹ u) = u := by
    have : (ρ g * ρ g⁻¹) u = u := by rw [← map_mul]; simp
    exact this
  rwa [this] at h

lemma inf_inv {U W : Submodule ℂ V} (hU : ClosedInvariant ρ U) (hW : ClosedInvariant ρ W) :
    ClosedInvariant ρ (U ⊓ W) :=
  ⟨hU.1.inter hW.1, fun g w hw => ⟨hU.2 g w hw.1, hW.2 g w hw.2⟩⟩

variable [CompleteSpace V]

lemma exists_irr {S : Set (V →L[ℂ] V)} (h1 : ∀ T ∈ S, IsCompactOperator T ∧ IsSelfAdjoint T)
    (h2 : ∀ T ∈ S, ∀ v, T v ∈ orb ρ v) (h3 : ∀ v, v ≠ 0 → ∃ T ∈ S, T v ≠ 0)
    {W : Submodule ℂ V} (hW : ClosedInvariant ρ W) (hW0 : W ≠ ⊥) : ∃ M ≤ W, Irreducible ρ M := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨T, hT, hTw⟩ := h3 w hw0
  obtain ⟨hc, hs⟩ := h1 T hT
  have pres : ∀ U, ClosedInvariant ρ U → ∀ u ∈ U, T u ∈ U := fun U hU u hu => orb_le hU hu (h2 T hT u)
  haveI : CompleteSpace W := hW.1.completeSpace_coe
  have hsym : (T : V →ₗ[ℂ] V).IsSymmetric := hs.isSymmetric
  let R : W →L[ℂ] W := T.restrict (pres W hW)
  have hRc : IsCompactOperator R := hc.restrict' (f := (T : V →ₗ[ℂ] V)) (pres W hW)
  have hRs : (R : W →ₗ[ℂ] W).IsSymmetric := hsym.restrict_invariant (pres W hW)
  obtain ⟨c, hc1, hc0⟩ : ∃ c, End.HasEigenvalue (R : End ℂ W) c ∧ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hRc hRs).mp hcon
    apply hTw
    have h4 := congrArg Subtype.val (DFunLike.congr_fun this ⟨w, hw⟩)
    exact h4
  obtain ⟨e, he⟩ := hc1.exists_hasEigenvector
  let E := End.eigenspace (T : V →ₗ[ℂ] V) c
  have mE : ∀ x, x ∈ E ↔ T x = c • x := fun x => End.mem_eigenspace_iff
  haveI : FiniteDimensional ℂ E := ContinuousLinearMap.finite_dimensional_eigenspace hc c hc0
  have heE : (e : V) ∈ E := by
    rw [mE]
    exact congrArg Subtype.val he.apply_eq_smul
  have he0 : (e : V) ≠ 0 := fun h => he.2 (Subtype.ext h)
  have fdi : ∀ U : Submodule ℂ V, FiniteDimensional ℂ (U ⊓ E : Submodule ℂ V) := fun U =>
    Submodule.finiteDimensional_of_le (S₂ := E) inf_le_right
  let P : ℕ → Prop := fun n => ∃ U ≤ W, ClosedInvariant ρ U ∧ U ⊓ E ≠ ⊥ ∧ finrank ℂ (U ⊓ E : Submodule ℂ V) = n
  have hP : ∃ n, P n := ⟨_, W, le_rfl, hW, fun h => he0 (by
    have : (e : V) ∈ W ⊓ E := ⟨e.2, heE⟩
    rw [h] at this; exact this), rfl⟩
  classical
  obtain ⟨U, hUW, hU, hU0, hUn⟩ := Nat.find_spec hP
  have hmin : ∀ N ≤ U, ClosedInvariant ρ N → N ⊓ E ≠ ⊥ → N ⊓ E = U ⊓ E := by
    intro N hN hNi hN0
    haveI := fdi U
    refine Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ hN) ?_
    rw [hUn]
    exact Nat.find_min' hP ⟨N, hN.trans hUW, hNi, hN0, rfl⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have hMU : orb ρ v ≤ U := orb_le hU hv.1
  refine ⟨orb ρ v, hMU.trans hUW, ?_, orb_inv v, ?_⟩
  · intro h; have := mem_orb (ρ := ρ) v; rw [h] at this; exact hv0 this
  intro N hN hNi
  haveI : CompleteSpace N := hNi.1.completeSpace_coe
  have hNo := orth_inv (ρ := ρ) hNi.2
  obtain ⟨n, hn, n', hn', hvn⟩ : ∃ n ∈ N, ∃ n' ∈ Nᗮ, v = n + n' := by
    obtain ⟨y, hy, z, hz, h⟩ := N.exists_add_mem_mem_orthogonal v
    exact ⟨y, hy, z, hz, h⟩
  have hTv : T v = c • v := (mE v).mp hv.2
  have hTn : T n = c • n := by
    have h5 : T n - c • n ∈ N := sub_mem (pres N hNi n hn) (N.smul_mem c hn)
    have h6 : T n - c • n = -(T n' - c • n') := by
      have : T n + T n' = c • n + c • n' := by rw [← map_add, ← smul_add, ← hvn, hTv]
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
    have h7 : T n - c • n ∈ Nᗮ := by
      rw [h6]; exact neg_mem (sub_mem (pres _ hNo n' hn') (Nᗮ.smul_mem c hn'))
    have h8 : T n - c • n ∈ N ⊓ Nᗮ := ⟨h5, h7⟩
    rw [N.inf_orthogonal_eq_bot] at h8
    exact sub_eq_zero.mp h8
  by_cases hn0 : n = 0
  · left
    have hvN : v ∈ Nᗮ := by rw [hvn, hn0, zero_add]; exact hn'
    have : N ≤ Nᗮ := hN.trans (orb_le hNo hvN)
    rw [eq_bot_iff, ← N.inf_orthogonal_eq_bot]
    exact le_inf le_rfl this
  · right
    have h9 := hmin N (hN.trans hMU) hNi (fun h => hn0 (by
      have : n ∈ N ⊓ E := ⟨hn, (mE n).mpr hTn⟩
      rw [h] at this; exact this))
    have : v ∈ N ⊓ E := by rw [h9]; exact hv
    exact le_antisymm hN (orb_le hNi this.1)

lemma decomp {S : Set (V →L[ℂ] V)} (h1 : ∀ T ∈ S, IsCompactOperator T ∧ IsSelfAdjoint T)
    (h2 : ∀ T ∈ S, ∀ v, T v ∈ orb ρ v) (h3 : ∀ v, v ≠ 0 → ∃ T ∈ S, T v ≠ 0) :
    ∃ F : Set (Submodule ℂ V), (∀ W ∈ F, Irreducible ρ W) ∧
      IsHilbertSum ℂ (fun W : F => (W : Submodule ℂ V)) (fun W => (W : Submodule ℂ V).subtypeₗᵢ) := by
  obtain ⟨F, hF⟩ := zorn_subset {F : Set (Submodule ℂ V) | (∀ W ∈ F, Irreducible ρ W) ∧
      F.Pairwise (fun A B => A ⟂ B)} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro W ⟨s, hs, hW⟩; exact (hc hs).1 W hW
    · exact (Set.pairwise_sUnion hch.directedOn).mpr fun s hs => (hc hs).2)
  obtain ⟨⟨hFi, hFp⟩, hmax⟩ := hF
  refine ⟨F, hFi, ?_⟩
  haveI : ∀ W : F, CompleteSpace (W : Submodule ℂ V) := fun W => (hFi W W.2).2.1.1.completeSpace_coe
  refine IsHilbertSum.mkInternal _ ?_ ?_
  · refine OrthogonalFamily.of_pairwise ?_
    intro A B hAB
    exact hFp A.2 B.2 (fun h => hAB (Subtype.ext h))
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff]
    by_contra hne
    set Z : Submodule ℂ V := ⨆ W : F, (W : Submodule ℂ V)
    have hZ : ∀ g, ∀ w ∈ Z, ρ g w ∈ Z := by
      intro g w hw
      have : Z ≤ Z.comap ((ρ g).toLinearEquiv : V →ₗ[ℂ] V) :=
        iSup_le fun W x hx => Submodule.mem_iSup_of_mem W ((hFi W W.2).2.1.2 g x hx)
      exact this hw
    obtain ⟨M, hM, hMi⟩ := exists_irr h1 h2 h3 (orth_inv hZ) hne
    have hperp : ∀ W ∈ F, W ⟂ M := by
      intro W hW
      have : W ≤ Z := le_iSup (fun W : F => (W : Submodule ℂ V)) ⟨W, hW⟩
      exact (Submodule.isOrtho_iff_le.mpr (this.trans (Submodule.le_orthogonal_orthogonal Z))).mono_right hM
    have hMF : M ∈ F := by
      apply hmax (y := insert M F) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _)
      refine ⟨?_, ?_⟩
      · rintro W (rfl | hW)
        · exact hMi
        · exact hFi W hW
      · refine hFp.insert fun W hW _ => ⟨(hperp W hW).symm, hperp W hW⟩
    exact hMi.1 (Submodule.isOrtho_self.mp (hperp M hMF))

end GGPS

open GGPS in
theorem OMA.solution : type_of% @OMA.S_mo_322844_c2.main := by
  intro G V _ _ _ _ ρ S h1 h2 h3
  exact decomp h1 h2 h3
