import OMAStatements.S_mo_500224

open OMA.S_mo_500224

theorem OMA.solution : type_of% @OMA.S_mo_500224.main := by
  intro P ⟨s, hs_ne⟩ ⟨r, hr_pos, hA6⟩
  obtain ⟨y, hy_s⟩ := P.nonempty_side s.val s.property
  have hy_front : y ∈ frontier P.region := by
    rw [P.frontier_eq]
    exact Set.mem_biUnion s.property hy_s
  have hy_clos : y ∈ closure P.region := frontier_subset_closure hy_front
  have hball_nonempty : (Metric.ball y r ∩ P.region).Nonempty := by
    rw [mem_closure_iff] at hy_clos
    obtain ⟨x, hx_reg, hx_dist⟩ := hy_clos (Metric.ball y r) Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    exact ⟨x, hx_reg, hx_dist⟩
  obtain ⟨x, hx_ball, hx_reg⟩ := hball_nonempty
  have hx_clos : x ∈ closure P.region := subset_closure hx_reg
  have hx_not_side : ∀ t : {t // t ∈ P.sides}, x ∉ t.val := by
    intro t hxt
    have hx_front : x ∈ frontier P.region := by
      rw [P.frontier_eq]
      exact Set.mem_biUnion t.property hxt
    exact hx_front.2 (P.isOpen_region.interior_eq.symm ▸ hx_reg)
  have hno_step : ∀ a b : P.Point, P.Step a b → a.2.val ≠ x ∧ b.2.val ≠ x := by
    intro a b ⟨t, hat, _, hbt⟩
    refine ⟨fun h => hx_not_side t (h ▸ hat), fun h => ?_⟩
    have hmem : b.2.val ∈ P.pair t '' t.val := ⟨a.2.val, hat, hbt.symm⟩
    exact hx_not_side ⟨P.pair t '' t.val, P.image_is_side t⟩ (h ▸ hmem)
  let xpt : P.Point := (1, ⟨x, hx_clos⟩)
  have hclass_x : ∀ b : P.Point, b ∈ P.glueClass ⟨1, ⟨x, hx_clos⟩⟩ → b = xpt := by
    intro b hb
    have haux : ∀ a c : P.Point, Relation.EqvGen P.Step a c → (a = xpt ↔ c = xpt) := by
      intro a c h
      induction h with
      | rel u v huv =>
        have ⟨hu, hv⟩ := hno_step u v huv
        constructor
        · intro hux; exact absurd (congrArg (fun p : P.Point => p.2.val) hux) hu
        · intro hvx; exact absurd (congrArg (fun p : P.Point => p.2.val) hvx) hv
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (haux xpt b hb).mp rfl
  have hnbhd_fst : ∀ b : P.Point, b ∈ P.neighborhood ⟨x, hx_clos⟩ r → b.1 = 1 := by
    intro b ⟨a, ha, hba, _⟩
    rw [hba, hclass_x a ha]
  have hy_ball_x : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact Metric.mem_ball.mp hx_ball
  obtain ⟨_, _, hfiber⟩ := hA6 ⟨x, hx_clos⟩
  obtain ⟨a, ha_eq⟩ := hfiber y hy_ball_x
  have hy_in_nbhd : ((1 : P.group), (⟨y, hy_clos⟩ : ↥(closure P.region))) ∈ P.neighborhood ⟨x, hx_clos⟩ r :=
    ⟨xpt, Relation.EqvGen.refl _, rfl, hy_ball_x⟩
  have hy_in_fiber : ((1 : P.group), (⟨y, hy_clos⟩ : ↥(closure P.region))) ∈
      {b ∈ P.neighborhood ⟨x, hx_clos⟩ r | P.eval b = y} := by
    refine ⟨hy_in_nbhd, ?_⟩
    simp [Polygon.eval]
  have hy_in_class : ((1 : P.group), (⟨y, hy_clos⟩ : ↥(closure P.region))) ∈ P.glueClass a := by
    rwa [← ha_eq]
  have hpy_clos : P.pair s y ∈ closure P.region := by
    have hmem : P.pair s y ∈ P.pair s '' s.val := ⟨y, hy_s, rfl⟩
    have hfront : P.pair s y ∈ frontier P.region := by
      rw [P.frontier_eq]
      exact Set.mem_biUnion (P.image_is_side s) hmem
    exact frontier_subset_closure hfront
  have hg_mem : (P.pair s)⁻¹ ∈ P.group :=
    Subgroup.inv_mem P.group (Subgroup.subset_closure ⟨s, rfl⟩)
  let b' : P.Point := (⟨(P.pair s)⁻¹, hg_mem⟩, ⟨P.pair s y, hpy_clos⟩)
  have hstep : P.Step (1, ⟨y, hy_clos⟩) b' :=
    ⟨s, hy_s, by simp [b'], rfl⟩
  have hb'_in_class : b' ∈ P.glueClass a :=
    Relation.EqvGen.trans a (1, ⟨y, hy_clos⟩) b' hy_in_class (Relation.EqvGen.rel _ _ hstep)
  have hb'_in_nbhd : b' ∈ P.neighborhood ⟨x, hx_clos⟩ r := by
    rw [← ha_eq] at hb'_in_class
    exact hb'_in_class.1
  have hb'_fst : b'.1 = 1 := hnbhd_fst b' hb'_in_nbhd
  have hinv_eq : (P.pair s)⁻¹ = 1 := congrArg Subtype.val hb'_fst
  exact hs_ne (inv_eq_one.mp hinv_eq)
