import OMAStatements.S_mo_267820
import Mathlib
-- Credit: @pankajarm

open Topology Set

namespace OMA.P_mo_267820

open OMA.S_mo_267820

theorem rep_false (x : ℝ) :
    representative (false, x) = if 0 < x then (true, x ^ 2) else (false, x) := by
  unfold representative lift
  by_cases hx : 0 < x <;> simp [hx]

theorem rep_true (y : ℝ) : representative (true, y) = (true, y) := by
  simp [representative]

theorem mk_eq (p q : Bool × ℝ) :
    (Quot.mk Identified p = Quot.mk Identified q) ↔ Identified p q := by
  have hE : Equivalence Identified :=
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  rw [Quot.eq]
  exact hE.eqvGen_iff

theorem sheet_iff (x y : ℝ) : sheet false x = sheet true y ↔ 0 < x ∧ y = lift x := by
  unfold sheet
  rw [mk_eq]
  unfold Identified
  rw [rep_false, rep_true]
  unfold lift
  by_cases hx : 0 < x
  · simp only [hx, if_true, true_and, Prod.mk.injEq]
    exact eq_comm
  · simp [hx]

theorem sheet_inj (b : Bool) : Function.Injective (sheet b) := by
  intro x y h
  unfold sheet at h
  rw [mk_eq] at h
  unfold Identified at h
  cases b
  · rw [rep_false, rep_false] at h
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp [hx, hy] at h
    · nlinarith [h]
    · exact h
  · rw [rep_true, rep_true] at h
    simpa using h

theorem sheet_cont (b : Bool) : Continuous (sheet b) :=
  continuous_quot_mk.comp (Continuous.prodMk continuous_const continuous_id)

theorem isOpen_of_slices (S : Set (Bool × ℝ)) (h0 : IsOpen {x | (false, x) ∈ S})
    (h1 : IsOpen {x | (true, x) ∈ S}) : IsOpen S := by
  have : S = (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' {x | (false, x) ∈ S}) ∪
      (Prod.fst ⁻¹' {true} ∩ Prod.snd ⁻¹' {x | (true, x) ∈ S}) := by
    ext ⟨b, x⟩
    cases b <;> simp
  rw [this]
  exact ((isOpen_discrete _).preimage continuous_fst |>.inter (h0.preimage continuous_snd)).union
    ((isOpen_discrete _).preimage continuous_fst |>.inter (h1.preimage continuous_snd))

theorem slice_same (b : Bool) (U : Set ℝ) :
    {x | (b, x) ∈ Quot.mk Identified ⁻¹' (sheet b '' U)} = U := by
  ext x
  simp only [mem_preimage, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, h⟩
    have := sheet_inj b h
    rw [← this]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem sheet_openMap (b : Bool) : IsOpenMap (sheet b) := by
  intro U hU
  rw [isOpen_coinduced]
  apply isOpen_of_slices
  · cases b
    · rw [slice_same]; exact hU
    · have : {x | (false, x) ∈ Quot.mk Identified ⁻¹' (sheet true '' U)} =
          Ioi 0 ∩ lift ⁻¹' U := by
        ext x
        simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_inter_iff, mem_Ioi]
        constructor
        · rintro ⟨y, hy, h⟩
          have h' := (sheet_iff x y).mp h.symm
          rw [← h'.2]; exact ⟨h'.1, hy⟩
        · rintro ⟨hx, hx2⟩
          exact ⟨lift x, hx2, ((sheet_iff x (lift x)).mpr ⟨hx, rfl⟩).symm⟩
      rw [this]
      exact isOpen_Ioi.inter (hU.preimage (by unfold lift; fun_prop))
  · cases b
    · have : {x | (true, x) ∈ Quot.mk Identified ⁻¹' (sheet false '' U)} =
          Ioi 0 ∩ Real.sqrt ⁻¹' U := by
        ext x
        simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_inter_iff, mem_Ioi]
        constructor
        · rintro ⟨y, hy, h⟩
          have h' := (sheet_iff y x).mp h
          rw [h'.2]
          unfold lift
          rw [Real.sqrt_sq h'.1.le]
          exact ⟨pow_pos h'.1 2, hy⟩
        · rintro ⟨hx, hx2⟩
          refine ⟨Real.sqrt x, hx2, (sheet_iff _ _).mpr ⟨Real.sqrt_pos.mpr hx, ?_⟩⟩
          unfold lift
          rw [Real.sq_sqrt hx.le]
      rw [this]; exact isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)
    · rw [slice_same]; exact hU

theorem sheet_emb (b : Bool) : IsOpenEmbedding (sheet b) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (sheet_cont b) (sheet_inj b)
    (sheet_openMap b)

theorem sheet_cover (p : Glued) : ∃ b x, sheet b x = p := by
  induction p using Quot.ind with
  | mk q =>
    obtain ⟨b, x⟩ := q
    exact ⟨b, x, rfl⟩

theorem no_metric : ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g := by
  rintro ⟨g, hc, hnz, h⟩
  have hd : ∀ x : ℝ, deriv lift x = 2 * x := fun x => by unfold lift; simp
  have c1 := hc false
  have c2 := hc true
  have hcont : Continuous (fun x : ℝ => (2 * x) ^ 2 * g true (x ^ 2)) := by fun_prop
  have t1 : Filter.Tendsto (g false) (𝓝[>] 0) (𝓝 (g false 0)) :=
    c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun x : ℝ => (2 * x) ^ 2 * g true (x ^ 2)) (𝓝[>] 0)
      (𝓝 ((2 * 0) ^ 2 * g true (0 ^ 2))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t3 : Filter.Tendsto (g false) (𝓝[>] 0) (𝓝 ((2 * 0) ^ 2 * g true (0 ^ 2))) := by
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h x hx, hd]
    rfl
  have := tendsto_nhds_unique t1 t3
  exact hnz false 0 (by simpa using this)

theorem not_t2 : ¬ T2Space Glued := by
  intro hT
  have hne : sheet false 0 ≠ sheet true 0 := by
    intro h
    exact lt_irrefl _ ((sheet_iff 0 0).mp h).1
  obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation hne
  have hu' : IsOpen (sheet false ⁻¹' u) := hu.preimage (sheet_cont false)
  have hv' : IsOpen (sheet true ⁻¹' v) := hv.preimage (sheet_cont true)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu' 0 hpu
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.mp hv' 0 hqv
  set x : ℝ := min (min (ε / 2) (δ / 2)) (1 / 2) with hx
  have hx0 : 0 < x := by positivity
  have hxe : x ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hxd : x ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hxh : x ≤ 1 / 2 := min_le_right _ _
  have m1 : x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith
  have m2 : lift x ∈ Metric.ball (0 : ℝ) δ := by
    unfold lift
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; nlinarith
  have k1 := hεu m1
  have k2 := hδv m2
  simp only [mem_preimage] at k1 k2
  rw [(sheet_iff x (lift x)).mpr ⟨hx0, rfl⟩] at k1
  exact Set.disjoint_left.mp huv k1 k2

theorem main_proof :
    (∀ b : Bool, Topology.IsOpenEmbedding (sheet b)) ∧
      (∀ p : Glued, ∃ b x, sheet b x = p) ∧
      (∀ x y : ℝ, sheet false x = sheet true y ↔ 0 < x ∧ y = lift x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) lift (Ioi 0) ∧
      MapsTo lift (Ioi 0) (Ioi 0) ∧ MapsTo Real.sqrt (Ioi 0) (Ioi 0) ∧
      (∀ x ∈ Ioi (0 : ℝ), Real.sqrt (lift x) = x ∧ lift (Real.sqrt x) = x) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) ∧
      ¬ T2Space Glued ∧
      ¬ ∃ g : Bool → ℝ → ℝ, IsMetricTensor g := by
  refine ⟨sheet_emb, sheet_cover, sheet_iff, ?_, ?_, ?_, ?_, ?_, not_t2, no_metric⟩
  · unfold lift
    exact (contDiff_id.pow 2).contDiffOn
  · intro x hx
    unfold lift
    exact pow_pos (mem_Ioi.mp hx) 2
  · intro x hx
    exact Real.sqrt_pos.mpr (mem_Ioi.mp hx)
  · intro x hx
    have hx' : (0 : ℝ) < x := mem_Ioi.mp hx
    unfold lift
    exact ⟨Real.sqrt_sq hx'.le, Real.sq_sqrt hx'.le⟩
  · intro x hx
    exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt

end OMA.P_mo_267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := OMA.P_mo_267820.main_proof
