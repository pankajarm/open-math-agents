import OMAStatements.S_mo_415554
import Mathlib
-- Credit: @pankajarm

open Topology Filter

namespace OMA.S_mo_415554.X

theorem atlas_ne (n : ℕ) (S : Set (Fin n → ℝ)) : Nonempty (MultufoldAtlas S) := by
  let c : MultufoldChart S :=
    { dim := n
      source := Set.univ
      isOpen_source := isOpen_univ
      target := S
      toHomeomorph := Homeomorph.Set.univ S }
  exact ⟨{ ι := Unit
           chart := fun _ => c
           covers := fun x => ⟨(), Set.mem_univ x⟩
           smooth_transition := fun _ _ => ⟨Set.univ, Set.univ, id, isOpen_univ, isOpen_univ,
             contDiffOn_id, fun x hi hj => ⟨Set.mem_univ _, rfl, Set.mem_univ _⟩⟩ }⟩

theorem dim_le {m k : ℕ} (F : (Fin m → ℝ) → (Fin k → ℝ)) (G : (Fin k → ℝ) → (Fin m → ℝ))
    (p : Fin m → ℝ) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G (F p))
    (hGF : ∀ᶠ y in 𝓝 p, G (F y) = y) : m ≤ k := by
  have h1 := hG.hasFDerivAt.comp p hF.hasFDerivAt
  have h2 : HasFDerivAt (G ∘ F) (ContinuousLinearMap.id ℝ (Fin m → ℝ)) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (hGF.mono fun y hy => hy)
  have h3 := h1.unique h2
  have inj : Function.Injective (fderiv ℝ F p : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) := by
    intro a b hab
    have ea : (fderiv ℝ G (F p)).comp (fderiv ℝ F p) a = a := by rw [h3]; rfl
    have eb : (fderiv ℝ G (F p)).comp (fderiv ℝ F p) b = b := by rw [h3]; rfl
    rw [← ea, ← eb]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    simp only [ContinuousLinearMap.coe_coe] at hab
    rw [hab]
  have := LinearMap.finrank_le_finrank_of_injective inj
  simpa using this

theorem dim_le' (X : Type) [TopologicalSpace X] (A : OpenChartAtlas X) (i j : A.ι) (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    (A.chart i).dim ≤ (A.chart j).dim := by
  obtain ⟨F, hF⟩ := A.diff_transition i j
  obtain ⟨G, hG⟩ := A.diff_transition j i
  set ei := (A.chart i).toHomeomorph
  set ej := (A.chart j).toHomeomorph
  have hFp : F (ei ⟨x, hi⟩).1 = (ej ⟨x, hj⟩).1 := (hF x hi hj).2 x hi hj
  have hGd : DifferentiableAt ℝ G (F (ei ⟨x, hi⟩).1) := by
    rw [hFp]; exact (hG x hj hi).1
  apply dim_le F G _ (hF x hi hj).1 hGd
  let V : Set (A.chart i).source := {s | s.1 ∈ (A.chart j).source}
  have hV : IsOpen V := (A.chart j).isOpen_source.preimage continuous_subtype_val
  let W : Set (Fin (A.chart i).dim → ℝ) := Subtype.val '' (ei '' V)
  have hW : IsOpen W := (A.isOpen_target i).isOpenMap_subtype_val _ (ei.isOpenMap _ hV)
  have hpW : (ei ⟨x, hi⟩).1 ∈ W := ⟨ei ⟨x, hi⟩, ⟨⟨x, hi⟩, hj, rfl⟩, rfl⟩
  filter_upwards [hW.mem_nhds hpW] with y hy
  obtain ⟨t, ⟨s, hs, rfl⟩, rfl⟩ := hy
  have e1 : F (ei s).1 = (ej ⟨s.1, hs⟩).1 := (hF x hi hj).2 s.1 s.2 hs
  have e2 : G (ej ⟨s.1, hs⟩).1 = (ei ⟨s.1, s.2⟩).1 := (hG x hj hi).2 s.1 hs s.2
  rw [e1, e2]

theorem dim_eq (X : Type) [TopologicalSpace X] (A : OpenChartAtlas X) (i j : A.ι) (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    (A.chart i).dim = (A.chart j).dim :=
  le_antisymm (dim_le' X A i j x hi hj) (dim_le' X A j i x hj hi)

theorem conn (X : Type) [TopologicalSpace X] (A : OpenChartAtlas X) [ConnectedSpace X]
    (i j : A.ι) (hi : (A.chart i).source.Nonempty) (hj : (A.chart j).source.Nonempty) :
    (A.chart i).dim = (A.chart j).dim := by
  let c : X → A.ι := fun x => (A.covers x).choose
  have hc : ∀ x, x ∈ (A.chart (c x)).source := fun x => (A.covers x).choose_spec
  let d : X → ℕ := fun x => (A.chart (c x)).dim
  have hd : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(A.chart (c x)).source, (A.chart (c x)).isOpen_source, hc x, fun y hy => ?_⟩
    exact dim_eq X A (c y) (c x) y (hc y) hy
  obtain ⟨xi, hxi⟩ := hi
  obtain ⟨xj, hxj⟩ := hj
  have := hd.apply_eq_of_preconnectedSpace xi xj
  rw [dim_eq X A i (c xi) xi hxi (hc xi), dim_eq X A j (c xj) xj hxj (hc xj)]
  exact this

end OMA.S_mo_415554.X

theorem OMA.solution : type_of% @OMA.S_mo_415554.main :=
  ⟨OMA.S_mo_415554.X.atlas_ne, fun X _ A =>
    ⟨fun i j x hi hj => OMA.S_mo_415554.X.dim_eq X A i j x hi hj,
     fun i j hi hj => OMA.S_mo_415554.X.conn X A i j hi hj⟩⟩
