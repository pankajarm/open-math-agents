import OMAStatements.S_mo_267820
import Mathlib
-- Credit: @pankajarm

open Topology Set

theorem OMA.mo_267820_equiv : Equivalence OMA.S_mo_267820.GlueRel := by
  refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
  · rintro a b (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  · rintro a b c (h | ⟨h1, h2, h3⟩) (k | ⟨k1, k2, k3⟩)
    · exact Or.inl (h.trans k)
    · subst h; exact Or.inr ⟨k1, k2, k3⟩
    · subst k; exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, k2, h3.trans k3⟩

theorem OMA.mo_267820_eq (a b : Bool × ℝ) :
    (Quot.mk OMA.S_mo_267820.GlueRel a = Quot.mk _ b) ↔ OMA.S_mo_267820.GlueRel a b := by
  rw [Quot.eq]
  exact OMA.mo_267820_equiv.eqvGen_iff

theorem OMA.mo_267820_iff (x y : ℝ) :
    OMA.S_mo_267820.chartInv false x = OMA.S_mo_267820.chartInv true y ↔ 0 < x ∧ y = x ^ 2 := by
  unfold OMA.S_mo_267820.chartInv
  rw [OMA.mo_267820_eq]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · simp at h
    · simp at h3
      exact ⟨h1, h3.symm⟩
  · rintro ⟨h1, rfl⟩
    exact Or.inr ⟨h1, by positivity, by simp⟩

theorem OMA.mo_267820_isOpen (S : Set (Bool × ℝ)) (h0 : IsOpen {x | (false, x) ∈ S})
    (h1 : IsOpen {x | (true, x) ∈ S}) : IsOpen S := by
  have : S = (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' {x | (false, x) ∈ S}) ∪
      (Prod.fst ⁻¹' {true} ∩ Prod.snd ⁻¹' {x | (true, x) ∈ S}) := by
    ext ⟨b, x⟩
    cases b <;> simp
  rw [this]
  exact ((isOpen_discrete _).preimage continuous_fst |>.inter (h0.preimage continuous_snd)).union
    ((isOpen_discrete _).preimage continuous_fst |>.inter (h1.preimage continuous_snd))

theorem OMA.mo_267820_cont (b : Bool) : Continuous (OMA.S_mo_267820.chartInv b) :=
  continuous_quot_mk.comp (Continuous.prodMk continuous_const continuous_id)

theorem OMA.mo_267820_inj (b : Bool) : Function.Injective (OMA.S_mo_267820.chartInv b) := by
  intro x y h
  unfold OMA.S_mo_267820.chartInv at h
  rw [OMA.mo_267820_eq] at h
  rcases h with h | ⟨h1, h2, h3⟩
  · simpa using h
  · cases b
    · simp at h3
      nlinarith
    · simpa using h3

theorem OMA.mo_267820_openMap (b : Bool) : IsOpenMap (OMA.S_mo_267820.chartInv b) := by
  intro U hU
  rw [isOpen_coinduced]
  apply OMA.mo_267820_isOpen
  · cases b
    · have : {x | (false, x) ∈ Quot.mk OMA.S_mo_267820.GlueRel ⁻¹' (OMA.S_mo_267820.chartInv false '' U)} = U := by
        ext x
        simp only [mem_preimage, mem_image, mem_setOf_eq]
        constructor
        · rintro ⟨y, hy, h⟩
          have := OMA.mo_267820_inj false h
          rw [← this]; exact hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [this]; exact hU
    · have : {x | (false, x) ∈ Quot.mk OMA.S_mo_267820.GlueRel ⁻¹' (OMA.S_mo_267820.chartInv true '' U)} = Ioi 0 ∩ (fun x : ℝ => x ^ 2) ⁻¹' U := by
        ext x
        simp only [mem_preimage, mem_image, mem_setOf_eq, mem_inter_iff, mem_Ioi]
        constructor
        · rintro ⟨y, hy, h⟩
          have h' := ((OMA.mo_267820_iff x y).mp h.symm)
          rw [← h'.2]; exact ⟨h'.1, hy⟩
        · rintro ⟨hx, hx2⟩
          exact ⟨x ^ 2, hx2, ((OMA.mo_267820_iff x (x ^ 2)).mpr ⟨hx, rfl⟩).symm⟩
      rw [this]; exact isOpen_Ioi.inter (hU.preimage (continuous_pow 2))
  · cases b
    · have : {x | (true, x) ∈ Quot.mk OMA.S_mo_267820.GlueRel ⁻¹' (OMA.S_mo_267820.chartInv false '' U)} = Ioi 0 ∩ Real.sqrt ⁻¹' U := by
        ext x
        simp only [mem_preimage, mem_image, mem_setOf_eq, mem_inter_iff, mem_Ioi]
        constructor
        · rintro ⟨y, hy, h⟩
          have h' := ((OMA.mo_267820_iff y x).mp h)
          rw [h'.2, Real.sqrt_sq h'.1.le]
          exact ⟨pow_pos h'.1 2, hy⟩
        · rintro ⟨hx, hx2⟩
          refine ⟨Real.sqrt x, hx2, (OMA.mo_267820_iff _ _).mpr ⟨Real.sqrt_pos.mpr hx, ?_⟩⟩
          rw [Real.sq_sqrt hx.le]
      rw [this]; exact isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)
    · have : {x | (true, x) ∈ Quot.mk OMA.S_mo_267820.GlueRel ⁻¹' (OMA.S_mo_267820.chartInv true '' U)} = U := by
        ext x
        simp only [mem_preimage, mem_image, mem_setOf_eq]
        constructor
        · rintro ⟨y, hy, h⟩
          have := OMA.mo_267820_inj true h
          rw [← this]; exact hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [this]; exact hU

theorem OMA.mo_267820_emb (b : Bool) : Topology.IsOpenEmbedding (OMA.S_mo_267820.chartInv b) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (OMA.mo_267820_cont b)
    (OMA.mo_267820_inj b) (OMA.mo_267820_openMap b)

theorem OMA.mo_267820_noMetric (s : ℝ) : ¬ OMA.S_mo_267820.HasMetric s := by
  rintro ⟨g₁, g₂, c1, c2, p1, -, h⟩
  have hd : ∀ x : ℝ, deriv (fun t : ℝ => t ^ 2) x = 2 * x := fun x => by simp
  have hc : Continuous (fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2)) := by fun_prop
  have t1 : Filter.Tendsto g₁ (𝓝[>] 0) (𝓝 (g₁ 0)) := c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun x : ℝ => (2 * x) ^ 2 * g₂ (x ^ 2)) (𝓝[>] 0) (𝓝 ((2 * 0) ^ 2 * g₂ (0 ^ 2))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t3 : Filter.Tendsto g₁ (𝓝[>] 0) (𝓝 ((2 * 0) ^ 2 * g₂ (0 ^ 2))) := by
    refine t2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h x hx, hd]
  have := tendsto_nhds_unique t1 t3
  have := p1 0
  simp_all

theorem OMA.mo_267820_notT2 : ¬ T2Space OMA.S_mo_267820.M := by
  intro hT
  have hne : OMA.S_mo_267820.chartInv false 0 ≠ OMA.S_mo_267820.chartInv true 0 := by
    intro h
    have := ((OMA.mo_267820_iff 0 0).mp h).1
    exact lt_irrefl _ this
  obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation hne
  have hu' : IsOpen (OMA.S_mo_267820.chartInv false ⁻¹' u) := hu.preimage (OMA.mo_267820_cont false)
  have hv' : IsOpen (OMA.S_mo_267820.chartInv true ⁻¹' v) := hv.preimage (OMA.mo_267820_cont true)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu' 0 hpu
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.mp hv' 0 hqv
  set x : ℝ := min (min (ε / 2) (δ / 2)) (1 / 2) with hx
  have hx0 : 0 < x := by positivity
  have hxe : x ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hxd : x ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hxh : x ≤ 1 / 2 := min_le_right _ _
  have m1 : x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith
  have m2 : x ^ 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; nlinarith
  have k1 := hεu m1
  have k2 := hδv m2
  simp only [mem_preimage] at k1 k2
  rw [(OMA.mo_267820_iff x (x ^ 2)).mpr ⟨hx0, rfl⟩] at k1
  exact Set.disjoint_left.mp huv k1 k2

theorem OMA.mo_267820_cover : range (OMA.S_mo_267820.chartInv false) ∪ range (OMA.S_mo_267820.chartInv true) = univ := by
  apply eq_univ_of_forall
  intro m
  induction m using Quot.ind with
  | mk p =>
    obtain ⟨b, x⟩ := p
    cases b
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

open Topology Set in
theorem OMA.mo_267820_aux :
    ∃ (_ : TopologicalSpace OMA.S_mo_267820.M),
      IsOpenEmbedding (OMA.S_mo_267820.chartInv false) ∧ IsOpenEmbedding (OMA.S_mo_267820.chartInv true) ∧
      range (OMA.S_mo_267820.chartInv false) ∪ range (OMA.S_mo_267820.chartInv true) = univ ∧
      (∀ x y, OMA.S_mo_267820.chartInv false x = OMA.S_mo_267820.chartInv true y ↔ 0 < x ∧ y = x ^ 2) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => x ^ 2) (Ioi 0) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) Real.sqrt (Ioi 0) ∧
      ¬ T2Space OMA.S_mo_267820.M ∧ ¬ OMA.S_mo_267820.HasMetric 1 ∧ ¬ OMA.S_mo_267820.HasMetric (-1) := by
  refine ⟨inferInstance, OMA.mo_267820_emb false, OMA.mo_267820_emb true, OMA.mo_267820_cover,
    OMA.mo_267820_iff, (contDiff_id.pow 2).contDiffOn, ?_, OMA.mo_267820_notT2,
    OMA.mo_267820_noMetric 1, OMA.mo_267820_noMetric (-1)⟩
  intro x hx
  exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := OMA.mo_267820_aux
