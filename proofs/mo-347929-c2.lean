import OMAStatements.S_mo_347929_c2
open OMA.S_mo_347929_c2 Filter Topology Real

private lemma localBound (X : Type) [MetricSpace X] [CompactSpace X]
    [StronglyLocallyContractibleSpace X] : ∃ r : ℝ, 0 < r ∧ Thick X r := by
  have loc (x : X) : ∃ U : Set X, U ∈ 𝓝 x ∧ ContractibleSpace U := by
    obtain ⟨u,h,_⟩ := (contractible_basis x).mem_iff.mp (Filter.univ_mem (f := 𝓝 x))
    exact ⟨u,h⟩
  choose U hu hc using loc
  have cov : Set.univ ⊆ ⋃ x, interior (U x) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hu x)⟩
  obtain ⟨r,hr,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => isOpen_interior (s := U x)) cov
  refine ⟨r,hr,?_⟩
  intro f hf
  obtain ⟨x,hx⟩ := hball (f 1) (Set.mem_univ _)
  let g : C(Circle, U x) := ⟨fun t => ⟨f t, interior_subset (hx (Metric.mem_ball.mpr (hf t 1)))⟩,
    f.continuous.subtype_mk _⟩
  have hz := (((contractible_iff_id_nullhomotopic _).mp (hc x)).comp_left g).comp_right
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U x,X))
  exact hz

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {e : ℝ}

private lemma rev (h : Near X Y e) : Near Y X e := by
  obtain ⟨f,a,b⟩ := h
  exact ⟨f.symm,b,a⟩

private lemma chain (h : Near X Y (e/2)) (k : Near Y Z (e/2)) : Near X Z e := by
  obtain ⟨f,a,b⟩ := h
  obtain ⟨g,c,d⟩ := k
  have eq : exp (e/2)*exp (e/2) = exp e := by rw [← exp_add,add_halves]
  refine ⟨f.trans g,?_,?_⟩
  · intro i j
    exact (c (f i) (f j)).trans ((mul_le_mul_of_nonneg_left (a i j) (exp_pos _).le).trans
      (by rw [← mul_assoc,eq]))
  · intro i j
    exact (b (g.symm i) (g.symm j)).trans
      ((mul_le_mul_of_nonneg_left (d i j) (exp_pos _).le).trans (by rw [← mul_assoc,eq]))

private lemma pull (h : Near X Y e) {r : ℝ} (k : Thick Y r) : Thick X (r/exp e) := by
  obtain ⟨g,hg,_⟩ := h
  intro f hf
  let u : C(X,Y) := ⟨g,g.continuous⟩
  have hz : (u.comp f).Nullhomotopic := by
    apply k
    intro a b
    exact (hg _ _).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ (exp_pos e)).mp (hf a b))
  have eq : (⟨g.symm,g.symm.continuous⟩ : C(Y,X)).comp (u.comp f) = f := by
    ext t
    exact g.symm_apply_apply _
  rw [← eq]
  exact hz.comp_right _

theorem OMA.solution : type_of% @OMA.S_mo_347929_c2.main := by
  intro M _ _ F _ _ _
  have tail (s : ℕ → M) (h : LCauchy F s) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, Thick (F (s i)) r := by
    obtain ⟨N,hN⟩ := h 1 zero_lt_one
    obtain ⟨r,hr,hb⟩ := localBound (F (s N))
    exact ⟨_, div_pos hr (exp_pos 1), (eventually_ge_atTop N).mono fun i hi =>
      pull (hN i hi N le_rfl) hb⟩
  refine ⟨tail,?_⟩
  intro mum sep compat s
  have compactTail (h : LCauchy F s) : ∃ K : Set M, IsCompact K ∧ ∀ᶠ i in atTop, s i ∈ K := by
    obtain ⟨r,hr,hb⟩ := tail s h
    obtain ⟨K,hK,inc⟩ := mum r hr
    exact ⟨K,hK,hb.mono fun i hi => inc _ hi⟩
  have fromLim (p : M) (h : LConverges F s p) : LCauchy F s := by
    intro a ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (a/2) (half_pos ha))
    exact ⟨N,fun i hi j hj => chain (hN i hi) (rev (hN j hj))⟩
  have back (p : M) (h : LConverges F s p) : Tendsto s atTop (𝓝 p) := by
    obtain ⟨K,hK,hmem⟩ := compactTail (fromLim p h)
    apply tendsto_nhds.mpr
    intro U ho hp
    by_contra hn
    have bad : ∃ᶠ i in atTop, s i ∈ Uᶜ := by
      change ¬ ∀ᶠ i in atTop, ¬ s i ∈ Uᶜ
      simp only [Set.mem_compl_iff, not_not]
      exact hn
    obtain ⟨q,hq,k,hk,hsub⟩ := (hK.inter_right ho.isClosed_compl).tendsto_subseq'
      (show ∃ᶠ i in atTop, s i ∈ K ∩ Uᶜ from (bad.and_eventually hmem).mono fun _ ha => ha.symm)
    have eq : p = q := by
      apply sep
      intro a ha
      have hh := hk.tendsto_atTop.eventually (h _ (half_pos ha))
      obtain ⟨i,hi,hj⟩ := (hh.and (compat _ _ hsub _ (half_pos ha))).exists
      exact chain (rev hi) hj
    exact hq.2 (eq ▸ hp)
  refine ⟨⟨?_,fun ⟨p,hp⟩ => fromLim p (compat s p hp)⟩,fun p => ⟨back p,compat s p⟩⟩
  intro h
  obtain ⟨K,hK,hmem⟩ := compactTail h
  obtain ⟨p,_,k,hk,hk'⟩ := hK.tendsto_subseq' hmem.frequently
  refine ⟨p,back p ?_⟩
  intro a ha
  obtain ⟨N,hN⟩ := h _ (half_pos ha)
  obtain ⟨i,hi,hj⟩ := ((hk.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (compat _ p hk' _ (half_pos ha))).exists
  exact (eventually_ge_atTop N).mono fun j hJ => chain (hN j hJ (k i) hi) hj
