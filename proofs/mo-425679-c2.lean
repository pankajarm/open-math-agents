import OMAStatements.S_mo_425679_c2

namespace OMA.S_mo_425679_c2.Proof

open Filter

/-! ### Part (i): Discontinuity of Shapiro's original map `β` on `deletedTriangle` -/

private lemma b0_eq : beta (p 0, q) 0 = 1 := by
  have c0 : (1 : ℝ) / 4 < 5 / 12 := by norm_num
  have c1 : ¬ ((1 : ℝ) / 3 < 1 / 3 + 0) := by norm_num
  have c2 : ¬ ((5 : ℝ) / 12 < 1 / 4 - 0) := by norm_num
  simp only [beta, p, q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [c0, c1, c2, if_true, if_false]
  norm_num

private lemma be_eq (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    beta (p ε, q) 0 = (5 / 12) / (3 / 4 + ε) := by
  have c0 : (1 : ℝ) / 4 < 5 / 12 := by norm_num
  have c1 : (1 : ℝ) / 3 < 1 / 3 + ε := by linarith
  have c2 : ¬ ((5 : ℝ) / 12 < 1 / 4 - ε) := by intro h; linarith
  simp only [beta, p, q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [c0, c1, c2, if_true, if_false]
  congr 1
  ring

private lemma mem_deletedTriangle (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1 / 4) :
    (p ε, q) ∈ deletedTriangle := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [p] <;> linarith
    · simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [q]
      all_goals norm_num
    · simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      norm_num
  · intro h
    have h0' := congrFun h 0
    simp [p, q] at h0'
    norm_num at h0'

private theorem part1_discontinuous : ¬ ContinuousWithinAt beta deletedTriangle (p 0, q) := by
  intro h
  have hg : Tendsto (fun ε : ℝ => (p ε, q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (p 0, q) deletedTriangle) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun ε : ℝ => (p ε, q)) := by
        refine Continuous.prodMk ?_ continuous_const
        unfold p
        refine continuous_pi (fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hIoo] with ε hε
      exact mem_deletedTriangle ε hε.1.le hε.2
  have h1 : Tendsto (fun ε : ℝ => beta (p ε, q) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (beta (p 0, q) 0)) :=
    ((continuous_apply 0).tendsto _).comp (h.tendsto.comp hg)
  rw [b0_eq] at h1
  have h2 : Tendsto (fun ε : ℝ => beta (p ε, q) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 12) / (3 / 4 + 0))) := by
    have hc : Tendsto (fun ε : ℝ => (5 / 12 : ℝ) / (3 / 4 + ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((5 / 12) / (3 / 4 + 0))) := by
      have hca : ContinuousAt (fun ε : ℝ => (5 / 12 : ℝ) / (3 / 4 + ε)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    have hIoo : Set.Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with ε hε
    exact (be_eq ε hε.1 hε.2).symm
  have huniq := tendsto_nhds_unique h1 h2
  norm_num at huniq

/-! ### Part (ii): Shapiro's Lemma 2.1 for every finite simplicial complex `K` -/

private lemma mem_barySupport {V : Type*} [Fintype V] {x : V → ℝ} {v : V} :
    v ∈ barySupport x ↔ 0 < x v := by
  simp [barySupport]

private lemma exists_gt_of_stdSimplex_ne {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) (hne : x ≠ y) :
    ∃ v : V, y v < x v := by
  by_contra hall
  push Not at hall
  apply hne
  have hsum : ∑ v : V, (y v - x v) = 0 := by
    rw [Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
  have hnonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ y v - x v :=
    fun v _ => sub_nonneg.mpr (hall v)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  ext v
  have hv := hzero v (Finset.mem_univ v)
  linarith

private lemma posPart_nonneg {V : Type*} (x y : V → ℝ) (v : V) :
    0 ≤ posPart x y v :=
  le_max_right _ _

private lemma sum_posPart_pos {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) (hne : x ≠ y) :
    0 < ∑ w : V, posPart x y w := by
  obtain ⟨v, hv⟩ := exists_gt_of_stdSimplex_ne hx hy hne
  refine Finset.sum_pos' (fun w _ => posPart_nonneg x y w) ⟨v, Finset.mem_univ v, ?_⟩
  exact lt_max_of_lt_left (sub_pos.mpr hv)

private lemma normPosPart_mem_stdSimplex {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) (hne : x ≠ y) :
    normPosPart x y ∈ stdSimplex ℝ V := by
  have hD : 0 < ∑ w : V, posPart x y w := sum_posPart_pos hx hy hne
  refine ⟨fun v => div_nonneg (posPart_nonneg x y v) hD.le, ?_⟩
  simp only [normPosPart, ← Finset.sum_div]
  exact div_self hD.ne'

private lemma barySupport_normPosPart_subset {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) (hne : x ≠ y) :
    barySupport (normPosPart x y) ⊆ barySupport x := by
  have hD : 0 < ∑ w : V, posPart x y w := sum_posPart_pos hx hy hne
  intro v hv
  rw [mem_barySupport] at hv ⊢
  have hpos : 0 < posPart x y v := (div_pos_iff_of_pos_right hD).mp hv
  have hlt : y v < x v := by
    by_contra hle
    push Not at hle
    have : posPart x y v = 0 := max_eq_right (sub_nonpos.mpr hle)
    linarith
  linarith [hy.1 v]

private lemma disjoint_barySupport_normPosPart {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V) (hne : x ≠ y) :
    Disjoint (barySupport (normPosPart x y)) (barySupport (normPosPart y x)) := by
  have hD1 : 0 < ∑ w : V, posPart x y w := sum_posPart_pos hx hy hne
  have hD2 : 0 < ∑ w : V, posPart y x w := sum_posPart_pos hy hx hne.symm
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_barySupport] at hv1 hv2
  have h1 : 0 < posPart x y v := (div_pos_iff_of_pos_right hD1).mp hv1
  have h2 : 0 < posPart y x v := (div_pos_iff_of_pos_right hD2).mp hv2
  have hlt1 : y v < x v := by
    by_contra hle; push Not at hle
    have : posPart x y v = 0 := max_eq_right (sub_nonpos.mpr hle)
    linarith
  have hlt2 : x v < y v := by
    by_contra hle; push Not at hle
    have : posPart y x v = 0 := max_eq_right (sub_nonpos.mpr hle)
    linarith
  linarith

private lemma normPosPart_eq_self_of_disjoint {V : Type*} [Fintype V] {x y : V → ℝ}
    (hx : x ∈ stdSimplex ℝ V) (hy : y ∈ stdSimplex ℝ V)
    (hdisj : Disjoint (barySupport x) (barySupport y)) :
    normPosPart x y = x := by
  have hpos_eq : posPart x y = x := by
    ext v
    by_cases hxv : 0 < x v
    · have hvx : v ∈ barySupport x := mem_barySupport.mpr hxv
      have hvy : v ∉ barySupport y := Finset.disjoint_left.mp hdisj hvx
      have hyv_le : y v ≤ 0 := not_lt.mp (mt mem_barySupport.mpr hvy)
      have hyv : y v = 0 := le_antisymm hyv_le (hy.1 v)
      simp [posPart, hyv, hxv.le]
    · have hxv0 : x v = 0 := le_antisymm (not_lt.mp hxv) (hx.1 v)
      simp [posPart, hxv0, hy.1 v]
  ext v
  simp only [normPosPart, hpos_eq, hx.2, div_one]

private lemma combDeletedProd_subset {V : Type*} [Fintype V] (K : SimplicialComplex V) :
    combDeletedProd K ⊆ topDeletedProd K := by
  rintro ⟨x, y⟩ ⟨hx, hy, hdisj⟩
  refine ⟨hx, hy, ?_⟩
  intro heq
  change x = y at heq
  subst heq
  have hpos : ∃ v : V, 0 < x v := by
    by_contra hall
    push Not at hall
    have hzero : ∀ v : V, x v = 0 := fun v => le_antisymm (hall v) (hx.1.1 v)
    have hsum : ∑ v : V, x v = 0 := Finset.sum_eq_zero fun v _ => hzero v
    linarith [hx.1.2]
  obtain ⟨v, hv⟩ := hpos
  exact Finset.disjoint_left.mp hdisj (mem_barySupport.mpr hv) (mem_barySupport.mpr hv)

private lemma homotopy_mem_topDeletedProd {V : Type*} [Fintype V] (K : SimplicialComplex V)
    (t : unitInterval) {pq : (V → ℝ) × (V → ℝ)} (hpq : pq ∈ topDeletedProd K) :
    ((1 - (t : ℝ)) • pq.1 + (t : ℝ) • normPosPart pq.1 pq.2,
     (1 - (t : ℝ)) • pq.2 + (t : ℝ) • normPosPart pq.2 pq.1) ∈ topDeletedProd K := by
  rcases pq with ⟨x, y⟩
  rcases hpq with ⟨⟨hxS, hxF⟩, ⟨hyS, hyF⟩, hne⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hx'S : normPosPart x y ∈ stdSimplex ℝ V := normPosPart_mem_stdSimplex hxS hyS hne
  have hy'S : normPosPart y x ∈ stdSimplex ℝ V := normPosPart_mem_stdSimplex hyS hxS hne.symm
  have hsupp_x : barySupport ((1 - (t : ℝ)) • x + (t : ℝ) • normPosPart x y) ⊆ barySupport x := by
    intro v hv
    rw [mem_barySupport] at hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    by_cases hxv : 0 < x v
    · exact mem_barySupport.mpr hxv
    · have hxv0 : x v = 0 := le_antisymm (not_lt.mp hxv) (hxS.1 v)
      rw [hxv0, mul_zero, zero_add] at hv
      have hx'pos : 0 < normPosPart x y v := by
        by_contra hle
        push Not at hle
        have h0 : normPosPart x y v = 0 := le_antisymm hle (hx'S.1 v)
        rw [h0, mul_zero] at hv
        exact lt_irrefl 0 hv
      exact barySupport_normPosPart_subset hxS hyS hne (mem_barySupport.mpr hx'pos)
  have hsupp_y : barySupport ((1 - (t : ℝ)) • y + (t : ℝ) • normPosPart y x) ⊆ barySupport y := by
    intro v hv
    rw [mem_barySupport] at hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    by_cases hyv : 0 < y v
    · exact mem_barySupport.mpr hyv
    · have hyv0 : y v = 0 := le_antisymm (not_lt.mp hyv) (hyS.1 v)
      rw [hyv0, mul_zero, zero_add] at hv
      have hy'pos : 0 < normPosPart y x v := by
        by_contra hle
        push Not at hle
        have h0 : normPosPart y x v = 0 := le_antisymm hle (hy'S.1 v)
        rw [h0, mul_zero] at hv
        exact lt_irrefl 0 hv
      exact barySupport_normPosPart_subset hyS hxS hne.symm (mem_barySupport.mpr hy'pos)
  have hxtS : (1 - (t : ℝ)) • x + (t : ℝ) • normPosPart x y ∈ stdSimplex ℝ V := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht1 (hxS.1 v)) (mul_nonneg ht0 (hx'S.1 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hxS.2, hx'S.2]
      ring
  have hytS : (1 - (t : ℝ)) • y + (t : ℝ) • normPosPart y x ∈ stdSimplex ℝ V := by
    refine ⟨fun v => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht1 (hyS.1 v)) (mul_nonneg ht0 (hy'S.1 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hyS.2, hy'S.2]
      ring
  have hne_t : (1 - (t : ℝ)) • x + (t : ℝ) • normPosPart x y ≠
      (1 - (t : ℝ)) • y + (t : ℝ) • normPosPart y x := by
    obtain ⟨v, hv⟩ := exists_gt_of_stdSimplex_ne hxS hyS hne
    have hD : 0 < ∑ w : V, posPart x y w := sum_posPart_pos hxS hyS hne
    have hx'v : 0 < normPosPart x y v :=
      div_pos (lt_max_of_lt_left (sub_pos.mpr hv)) hD
    have hy'v : normPosPart y x v = 0 := by
      simp only [normPosPart, posPart, max_eq_right (sub_nonpos.mpr hv.le), zero_div]
    intro heq
    have hv_eq := congrFun heq v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy'v, mul_zero, add_zero] at hv_eq
    have hdiff : (1 - (t : ℝ)) * (x v - y v) + (t : ℝ) * normPosPart x y v = 0 := by linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · rw [← ht_zero] at hdiff
      linarith
    · have h1 : 0 ≤ (1 - (t : ℝ)) * (x v - y v) := mul_nonneg ht1 (sub_nonneg.mpr hv.le)
      have h2 : 0 < (t : ℝ) * normPosPart x y v := mul_pos ht_pos hx'v
      linarith
  exact ⟨⟨hxtS, K.down_closed hxF hsupp_x⟩, ⟨hytS, K.down_closed hyF hsupp_y⟩, hne_t⟩

private lemma continuous_normPosPart_on {V : Type*} [Fintype V]
    {S : Set ((V → ℝ) × (V → ℝ))}
    (hS : ∀ pq ∈ S, pq.1 ∈ stdSimplex ℝ V ∧ pq.2 ∈ stdSimplex ℝ V ∧ pq.1 ≠ pq.2) :
    Continuous (fun x : ↥S => normPosPart x.1.1 x.1.2) := by
  refine continuous_pi fun v => ?_
  have hnum : Continuous (fun x : ↥S => posPart x.1.1 x.1.2 v) := by
    unfold posPart
    refine Continuous.max ?_ continuous_const
    exact ((continuous_apply v).comp (continuous_fst.comp continuous_subtype_val)).sub
      ((continuous_apply v).comp (continuous_snd.comp continuous_subtype_val))
  have hden : Continuous (fun x : ↥S => ∑ w : V, posPart x.1.1 x.1.2 w) := by
    refine continuous_finsetSum Finset.univ fun w _ => ?_
    unfold posPart
    refine Continuous.max ?_ continuous_const
    exact ((continuous_apply w).comp (continuous_fst.comp continuous_subtype_val)).sub
      ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val))
  refine hnum.div hden fun x => ?_
  obtain ⟨hx, hy, hne⟩ := hS x.1 x.2
  exact (sum_posPart_pos hx hy hne).ne'

private theorem part2_shapiro :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (K : SimplicialComplex V),
      combDeletedProd K ⊆ topDeletedProd K ∧
      (∀ x ∈ topDeletedProd K, Prod.swap x ∈ topDeletedProd K) ∧
      (∀ y ∈ combDeletedProd K, Prod.swap y ∈ combDeletedProd K) ∧
      ∃ (incl : ↥(combDeletedProd K) → ↥(topDeletedProd K))
        (r : ↥(topDeletedProd K) → ↥(combDeletedProd K))
        (H : unitInterval × ↥(topDeletedProd K) → ↥(topDeletedProd K)),
        (∀ y, (incl y).1 = y.1) ∧
        Continuous incl ∧
        Continuous r ∧
        Continuous H ∧
        (∀ y, r (incl y) = y) ∧
        (∀ x, H (0, x) = x) ∧
        (∀ x, H (1, x) = incl (r x)) ∧
        (∀ t y, H (t, incl y) = incl y) ∧
        (∀ x₁ x₂ : ↥(topDeletedProd K), x₂.1 = Prod.swap x₁.1 →
          (r x₂).1 = Prod.swap (r x₁).1) ∧
        (∀ (t : unitInterval) (x₁ x₂ : ↥(topDeletedProd K)), x₂.1 = Prod.swap x₁.1 →
          (H (t, x₂)).1 = Prod.swap (H (t, x₁)).1) := by
  intro V _ _ K
  refine ⟨combDeletedProd_subset K, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, hne⟩
    exact ⟨hy, hx, hne.symm⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, hdisj⟩
    exact ⟨hy, hx, hdisj.symm⟩
  let incl : ↥(combDeletedProd K) → ↥(topDeletedProd K) :=
    fun y => ⟨y.1, combDeletedProd_subset K y.2⟩
  let r : ↥(topDeletedProd K) → ↥(combDeletedProd K) :=
    fun x =>
      ⟨(normPosPart x.1.1 x.1.2, normPosPart x.1.2 x.1.1), by
        rcases x with ⟨⟨x1, x2⟩, ⟨⟨hx1S, hx1F⟩, ⟨hx2S, hx2F⟩, hne⟩⟩
        exact ⟨⟨normPosPart_mem_stdSimplex hx1S hx2S hne,
            K.down_closed hx1F (barySupport_normPosPart_subset hx1S hx2S hne)⟩,
          ⟨normPosPart_mem_stdSimplex hx2S hx1S hne.symm,
            K.down_closed hx2F (barySupport_normPosPart_subset hx2S hx1S hne.symm)⟩,
          disjoint_barySupport_normPosPart hx1S hx2S hne⟩⟩
  let H : unitInterval × ↥(topDeletedProd K) → ↥(topDeletedProd K) :=
    fun tx =>
      ⟨((1 - (tx.1 : ℝ)) • tx.2.1.1 + (tx.1 : ℝ) • normPosPart tx.2.1.1 tx.2.1.2,
        (1 - (tx.1 : ℝ)) • tx.2.1.2 + (tx.1 : ℝ) • normPosPart tx.2.1.2 tx.2.1.1),
        homotopy_mem_topDeletedProd K tx.1 tx.2.2⟩
  have hr1_cont : Continuous (fun x : ↥(topDeletedProd K) => normPosPart x.1.1 x.1.2) :=
    continuous_normPosPart_on (fun pq hpq => ⟨hpq.1.1, hpq.2.1.1, hpq.2.2⟩)
  have hr2_cont : Continuous (fun x : ↥(topDeletedProd K) => normPosPart x.1.2 x.1.1) := by
    let swapTop : ↥(topDeletedProd K) → ↥(topDeletedProd K) :=
      fun x => ⟨Prod.swap x.1, ⟨x.2.2.1, x.2.1, x.2.2.2.symm⟩⟩
    have hswap_cont : Continuous swapTop :=
      Continuous.subtype_mk (continuous_swap.comp continuous_subtype_val) _
    exact hr1_cont.comp hswap_cont
  have hincl_cont : Continuous incl :=
    Continuous.subtype_mk continuous_subtype_val _
  have hr_cont : Continuous r :=
    Continuous.subtype_mk (hr1_cont.prodMk hr2_cont) _
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · have ht : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => (tx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have h1t : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => 1 - (tx.1 : ℝ)) :=
        continuous_const.sub ht
      have hp1 : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => tx.2.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have hnp1 : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) =>
          normPosPart tx.2.1.1 tx.2.1.2) :=
        hr1_cont.comp continuous_snd
      exact (h1t.smul hp1).add (ht.smul hnp1)
    · have ht : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => (tx.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have h1t : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => 1 - (tx.1 : ℝ)) :=
        continuous_const.sub ht
      have hp2 : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) => tx.2.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      have hnp2 : Continuous (fun tx : unitInterval × ↥(topDeletedProd K) =>
          normPosPart tx.2.1.2 tx.2.1.1) :=
        hr2_cont.comp continuous_snd
      exact (h1t.smul hp2).add (ht.smul hnp2)
  refine ⟨incl, r, H, fun _ => rfl, hincl_cont, hr_cont, hH_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    rcases y with ⟨⟨y1, y2⟩, ⟨hy1, hy2, hdisj⟩⟩
    apply Subtype.ext
    exact Prod.ext
      (normPosPart_eq_self_of_disjoint hy1.1 hy2.1 hdisj)
      (normPosPart_eq_self_of_disjoint hy2.1 hy1.1 hdisj.symm)
  · intro x
    apply Subtype.ext
    change ((1 - (0 : ℝ)) • x.1.1 + (0 : ℝ) • normPosPart x.1.1 x.1.2,
      (1 - (0 : ℝ)) • x.1.2 + (0 : ℝ) • normPosPart x.1.2 x.1.1) = x.1
    ext v <;> simp
  · intro x
    apply Subtype.ext
    change ((1 - (1 : ℝ)) • x.1.1 + (1 : ℝ) • normPosPart x.1.1 x.1.2,
      (1 - (1 : ℝ)) • x.1.2 + (1 : ℝ) • normPosPart x.1.2 x.1.1) =
      (normPosPart x.1.1 x.1.2, normPosPart x.1.2 x.1.1)
    ext v <;> simp
  · intro t y
    rcases y with ⟨⟨y1, y2⟩, ⟨hy1, hy2, hdisj⟩⟩
    apply Subtype.ext
    have h1 : normPosPart y1 y2 = y1 := normPosPart_eq_self_of_disjoint hy1.1 hy2.1 hdisj
    have h2 : normPosPart y2 y1 = y2 := normPosPart_eq_self_of_disjoint hy2.1 hy1.1 hdisj.symm
    change ((1 - (t : ℝ)) • y1 + (t : ℝ) • normPosPart y1 y2,
      (1 - (t : ℝ)) • y2 + (t : ℝ) • normPosPart y2 y1) = (y1, y2)
    rw [h1, h2]
    ext v <;> simp <;> ring
  · intro x₁ x₂ hswap
    rcases x₁ with ⟨⟨a, b⟩, _⟩
    rcases x₂ with ⟨⟨c, d⟩, _⟩
    have hc : c = b := congrArg Prod.fst hswap
    have hd : d = a := congrArg Prod.snd hswap
    subst hc hd
    rfl
  · intro t x₁ x₂ hswap
    rcases x₁ with ⟨⟨a, b⟩, _⟩
    rcases x₂ with ⟨⟨c, d⟩, _⟩
    have hc : c = b := congrArg Prod.fst hswap
    have hd : d = a := congrArg Prod.snd hswap
    subst hc hd
    rfl

/-! ### Part (iii): Continuity of `normPosPart` on `deletedTriangle` -/

private theorem part3_continuousOn_deletedTriangle :
    ContinuousOn (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => normPosPart pq.1 pq.2) deletedTriangle ∧
    ContinuousWithinAt (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => normPosPart pq.1 pq.2)
      deletedTriangle (p 0, q) := by
  have hcont : ContinuousOn (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => normPosPart pq.1 pq.2)
      deletedTriangle := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_normPosPart_on (fun pq hpq => hpq)
  exact ⟨hcont, hcont (p 0, q) (mem_deletedTriangle 0 le_rfl (by norm_num))⟩

end OMA.S_mo_425679_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_425679_c2.main :=
  ⟨OMA.S_mo_425679_c2.Proof.part1_discontinuous,
   OMA.S_mo_425679_c2.Proof.part2_shapiro,
   OMA.S_mo_425679_c2.Proof.part3_continuousOn_deletedTriangle⟩
