import OMAStatements.S_mo_211496_c2
import Mathlib

namespace P211496
open OMA.S_mo_211496_c2 ContinuousMap

variable {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {m : M} {n : N} {y : Y}

lemma pre_cont (u : C(M, N)) (hu : u m = n) : Continuous (pre Y y u hu) :=
  ((continuous_precomp u).comp continuous_subtype_val).subtype_mk _

def preC (Y : Type) [TopologicalSpace Y] (y : Y) (u : C(M, N)) (hu : u m = n) : C(BMap N Y n y, BMap M Y m y) :=
  ⟨pre Y y u hu, pre_cont u hu⟩

/-- Slicing C(I × M, Y) × I → C(M, Y) is continuous, for every space M. -/
lemma slice_cont : Continuous fun p : unitInterval × C(unitInterval × M, Y) => p.2.curry p.1 := by
  rw [continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t, g⟩ hg
  have hsub : ({t} : Set unitInterval) ×ˢ K ⊆ g ⁻¹' U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    obtain rfl : s = t := hs
    exact hg hx
  obtain ⟨V, W, hV, _, htV, hKW, hVW⟩ := generalized_tube_lemma isCompact_singleton hK
    (hU.preimage g.continuous) hsub
  obtain ⟨C, hC, htC, hCV⟩ := exists_compact_subset hV (htV rfl)
  have h1 : {g' : C(unitInterval × M, Y) | Set.MapsTo g' (C ×ˢ K) U} ∈ nhds g :=
    (isOpen_setOfPred_mapsTo (hC.prod hK) hU).mem_nhds fun z hz => hVW ⟨hCV hz.1, hKW hz.2⟩
  have h2 : interior C ∈ nhds t := isOpen_interior.mem_nhds htC
  filter_upwards [prod_mem_nhds h2 h1]
  rintro ⟨s, g'⟩ ⟨hs, hg'⟩ x hx
  exact hg' ⟨interior_subset hs, hx⟩

/-- A based self-homotopy of M from w to the identity induces a homotopy of the mapping space. -/
lemma pre_homotopic (w : C(M, M)) (hw : w m = m) (h : HomotopicRel w (ContinuousMap.id M) {m}) :
    Homotopic (preC Y y w hw) (ContinuousMap.id (BMap M Y m y)) := by
  obtain ⟨H⟩ := h
  have hbase : ∀ t, H (t, m) = m := by
    intro t
    have := H.eq_fst t (Set.mem_singleton m)
    rw [this, hw]
  let K : C(unitInterval × M, M) := H.toContinuousMap
  have hK : ∀ t x, K (t, x) = H (t, x) := fun _ _ => rfl
  have hc : Continuous fun p : unitInterval × BMap M Y m y => (p.2.1.comp K).curry p.1 := by
    exact slice_cont.comp (continuous_fst.prodMk
      ((continuous_precomp K).comp (continuous_subtype_val.comp continuous_snd)))
  have hb : ∀ p : unitInterval × BMap M Y m y, (p.2.1.comp K).curry p.1 m = y := by
    intro p
    change p.2.1 (H (p.1, m)) = y
    rw [hbase, p.2.2]
  let F : C(unitInterval × BMap M Y m y, BMap M Y m y) :=
    ⟨fun p => ⟨(p.2.1.comp K).curry p.1, hb p⟩, hc.subtype_mk hb⟩
  refine ⟨⟨F, ?_, ?_⟩⟩
  · intro f
    apply Subtype.ext
    ext x
    change f.1 (H (0, x)) = f.1 (w x)
    rw [H.apply_zero]
  · intro f
    apply Subtype.ext
    ext x
    change f.1 (H (1, x)) = f.1 x
    rw [H.apply_one]; rfl

theorem part1 (u : C(M, N)) (v : C(N, M)) (hu : u m = n) (hv : v n = m)
    (h1 : HomotopicRel (v.comp u) (ContinuousMap.id M) {m})
    (h2 : HomotopicRel (u.comp v) (ContinuousMap.id N) {n}) :
    ∃ e : BMap N Y n y ≃ₕ BMap M Y m y, ∀ f, e f = pre Y y u hu f :=
  ⟨⟨preC Y y u hu, preC Y y v hv,
    pre_homotopic (u.comp v) (by rw [comp_apply, hv, hu]) h2,
    pre_homotopic (v.comp u) (by rw [comp_apply, hu, hv]) h1⟩, fun _ => rfl⟩

section vec
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- M × E deformation retracts to M × 0. -/
lemma retract (m : M) : HomotopicRel
    ((⟨fun x => (x, 0), by fun_prop⟩ : C(M, M × E)).comp (⟨Prod.fst, continuous_fst⟩ : C(M × E, M)))
    (ContinuousMap.id (M × E)) {(m, 0)} := by
  refine ⟨⟨⟨⟨fun p => (p.2.1, (p.1 : ℝ) • p.2.2), by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨x, e⟩
    simp
  · rintro ⟨x, e⟩
    simp
  · rintro t _ rfl
    simp

theorem part3 (m : M) : Nonempty (BMap (M × E) Y (m, 0) y ≃ₕ BMap M Y m y) := by
  obtain ⟨e, _⟩ := part1 (Y := Y) (y := y) (m := (m, (0 : E))) (n := m)
    (⟨Prod.fst, continuous_fst⟩ : C(M × E, M)) ⟨fun x => (x, 0), by fun_prop⟩ rfl rfl (retract m)
    (by
      have : (⟨Prod.fst, continuous_fst⟩ : C(M × E, M)).comp ⟨fun x => (x, 0), by fun_prop⟩ =
        ContinuousMap.id M := rfl
      rw [this]
      exact HomotopicRel.refl _)
  exact ⟨e.symm⟩

theorem part2 : ContractibleSpace (BMap E Y 0 y) := by
  have hr : HomotopicRel ((⟨fun _ => 0, continuous_const⟩ : C(Unit, E)).comp ⟨fun _ => (), continuous_const⟩)
      (ContinuousMap.id E) {0} := by
    refine ⟨⟨⟨⟨fun p => (p.1 : ℝ) • p.2, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro e; simp
    · intro e; simp
    · rintro t _ rfl; simp
  obtain ⟨e, _⟩ := part1 (Y := Y) (y := y) (m := (0 : E)) (n := ()) ⟨fun _ => (), continuous_const⟩
    ⟨fun _ => 0, continuous_const⟩ rfl rfl hr
    (by
      have : (⟨fun _ => (), continuous_const⟩ : C(E, Unit)).comp ⟨fun _ => 0, continuous_const⟩ =
        ContinuousMap.id Unit := rfl
      rw [this]
      exact HomotopicRel.refl _)
  let q : BMap Unit Y () y ≃ₜ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨fun _ => y, continuous_const⟩, rfl⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext x
        exact f.2.symm
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have : ContractibleSpace (BMap Unit Y () y) := q.contractibleSpace
  exact e.symm.contractibleSpace
end vec

end P211496

theorem OMA.solution : type_of% @OMA.S_mo_211496_c2.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ u v hu hv h1 h2 => P211496.part1 u v hu hv h1 h2,
    fun _ _ _ _ _ _ _ _ => P211496.part2, fun _ _ _ _ _ _ _ _ _ m _ => P211496.part3 m⟩
