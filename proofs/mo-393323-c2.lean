import OMAStatements.S_mo_393323_c2

/-!
Proof of `OMA.S_mo_393323_c2.main` (full resolution of MathOverflow 393323: cofinite dense
Hamel bases in every infinite-dimensional real normed space, forward implication to discontinuity
of all coordinate functionals, and non-equivalence via hyperplane shear).

Credit: @pankajarm (corrected edition); parent statement `mo-393323` by @faddat (PR #94272);
parent proof `mo-393323` by @caa1982 (PR #96421). The transfinite-recursion construction in
`part2` follows Bill Johnson's 2021 MathOverflow comments.
-/

noncomputable section

namespace OMA.Mo393323C2

universe u

private lemma part3 :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (s : Set X) (b : Module.Basis s ℝ X),
      (∀ i : s, b i = (i : X)) →
      (∀ N : Finset s, Dense (Submodule.span ℝ (b '' ((N : Set s)ᶜ)) : Set X)) →
      ∀ i : s, ¬ Continuous (b.coord i) := by
  intro X _ _ s b _ hdense i hc
  let N : Finset s := {i}
  have hsub : (Submodule.span ℝ (b '' ((N : Set s)ᶜ)) : Set X) ⊆ (b.coord i) ⁻¹' {0} := by
    have hker : Submodule.span ℝ (b '' ((N : Set s)ᶜ)) ≤ LinearMap.ker (b.coord i) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ i := by
        simpa [N] using hj
      change b.coord i (b j) = 0
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne)]
    exact hker
  have hcl : Set.univ ⊆ (b.coord i) ⁻¹' {0} := by
    rw [← (hdense N).closure_eq]
    exact (isClosed_singleton.preimage hc).closure_subset_iff.mpr hsub
  have h0 : b.coord i (b i) = 0 := hcl (Set.mem_univ (b i))
  have h1 : b.coord i (b i) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero (h1.symm.trans h0)

private lemma part2 :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ¬ FiniteDimensional ℝ X →
      ∃ (s : Set X) (b : Module.Basis s ℝ X), (∀ i : s, b i = (i : X)) ∧
        ∀ N : Finset s,
          Dense (b '' ((N : Set s)ᶜ)) ∧
          Dense (Submodule.span ℝ (b '' ((N : Set s)ᶜ)) : Set X) := by
  intro X _ _ hX
  classical
  let b0 := Module.Basis.ofVectorSpace ℝ X
  let ι : Type u := Module.Basis.ofVectorSpaceIndex ℝ X
  have hι_inf : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hX (Module.Finite.of_basis b0)
  let κ : Cardinal.{u} := Cardinal.mk ι
  have hκ_rank : κ = Module.rank ℝ X := b0.mk_eq_rank''
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_mk ι
  let D : Type u := ι →₀ ℚ
  let evalD : D → X := fun c => c.sum fun i q => (q : ℝ) • b0 i
  have hevalD_add : ∀ c₁ c₂ : D, evalD (c₁ + c₂) = evalD c₁ + evalD c₂ := by
    intro c₁ c₂
    dsimp only [evalD]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by simp [add_smul])
  have hevalD_zero : evalD 0 = 0 := by
    simp [evalD]
  have hevalD_single : ∀ (i : ι) (q : ℚ), evalD (Finsupp.single i q) = (q : ℝ) • b0 i := by
    intro i q
    dsimp only [evalD]
    exact Finsupp.sum_single_index (by simp)
  have hevalD_finset_sum : ∀ {γ : Type u} (t : Finset γ) (g : γ → D),
      evalD (∑ x ∈ t, g x) = ∑ x ∈ t, evalD (g x) := by
    intro γ t g
    induction t using Finset.cons_induction with
    | empty => simp [hevalD_zero]
    | cons a s ha ih => rw [Finset.sum_cons, hevalD_add, ih, Finset.sum_cons]
  have hD_dense : DenseRange evalD := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    let F : Finset ι := (b0.repr x).support
    let g : (F → ℝ) → X := fun r => ∑ i : F, (r i) • b0 (i : ι)
    have hg_cont : Continuous g :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
    let r0 : F → ℝ := fun i => b0.repr x (i : ι)
    have hg_r0 : g r0 = x := by
      dsimp only [g, r0]
      rw [Finset.sum_coe_sort F (fun i => (b0.repr x i) • b0 i)]
      exact b0.linearCombination_repr x
    have hopen : IsOpen (g ⁻¹' Metric.ball x ε) := Metric.isOpen_ball.preimage hg_cont
    have hr0_mem : r0 ∈ g ⁻¹' Metric.ball x ε := by
      simp [hg_r0, hε]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen r0 hr0_mem
    have hq_ex : ∀ i : F, ∃ q : ℚ, dist (q : ℝ) (r0 i) < δ := by
      intro i
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r0 i - δ < r0 i + δ by linarith)
      refine ⟨q, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    choose q hq using hq_ex
    have hq_ball : (fun i : F => (q i : ℝ)) ∈ Metric.ball r0 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      exact hq
    have hgq : g (fun i : F => (q i : ℝ)) ∈ Metric.ball x ε := hball hq_ball
    let c : D := ∑ i : F, Finsupp.single (i : ι) (q i)
    have hc_eq : evalD c = g (fun i : F => (q i : ℝ)) := by
      dsimp only [c, g]
      rw [hevalD_finset_sum]
      refine Finset.sum_congr rfl fun i _ => hevalD_single (i : ι) (q i)
    refine ⟨evalD c, ⟨c, rfl⟩, ?_⟩
    rw [dist_comm, ← Metric.mem_ball, hc_eq]
    exact hgq
  let J : Type u := D × ULift.{u} ℕ × ULift.{u} ℕ
  have hD_card : Cardinal.mk D = κ := by
    have hq_card : Cardinal.lift.{u, 0} (Cardinal.mk ℚ) = Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_denumerable ℚ, Cardinal.lift_aleph0]
    have h1 := Cardinal.mk_finsupp_lift_of_infinite ι ℚ
    rw [Cardinal.lift_uzero, hq_card] at h1
    rw [h1, max_eq_left hκ_inf]
  have hJ_card : Cardinal.mk J = κ := by
    have hnat : Cardinal.mk (ULift.{u} ℕ) = Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    have h1 : Cardinal.mk J = Cardinal.mk D * (Cardinal.mk (ULift.{u} ℕ) * Cardinal.mk (ULift.{u} ℕ)) := by
      simp [J, Cardinal.mk_prod]
    rw [h1, hD_card, hnat, Cardinal.aleph0_mul_aleph0,
      Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero]
  let α : Type u := κ.ord.ToType
  have hα_card : Cardinal.mk α = κ := by
    rw [← Ordinal.card_type (fun x y : α => x < y), Ordinal.type_toType, Cardinal.card_ord]
  let e : α ≃ J := Classical.choice (Cardinal.eq.mp (hα_card.trans hJ_card.symm))
  have hcard_lt : ∀ a : α, Cardinal.mk {b : α // b < a} < κ := by
    intro a
    let o : Ordinal.{u} := Ordinal.typein (fun x y : α => x < y) a
    have ho_lt : o < κ.ord := Ordinal.typein_lt_self a
    have hcard_o : o.card < κ := Cardinal.lt_ord.mp ho_lt
    let emb : {b : α // b < a} → Set.Iio o := fun p =>
      ⟨Ordinal.typein (fun x y : α => x < y) p.1,
        (Ordinal.typein (fun x y : α => x < y)).toRelEmbedding.map_rel_iff.mpr p.2⟩
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : Ordinal.typein (fun x y : α => x < y) p₁.1 =
          Ordinal.typein (fun x y : α => x < y) p₂.1 := congrArg Subtype.val h
      exact Subtype.ext ((Ordinal.typein (fun x y : α => x < y)).toRelEmbedding.injective h1)
    have hle_lift : Cardinal.lift.{u + 1, u} (Cardinal.mk {b : α // b < a}) ≤
        Cardinal.lift.{u + 1, u} o.card := by
      rw [← Cardinal.mk_Iio_ordinal o]
      exact Cardinal.mk_le_of_injective (f := fun x : ULift.{u + 1} {b : α // b < a} => emb x.down)
        (fun x y h => ULift.ext _ _ (hemb_inj h))
    exact lt_of_le_of_lt (Cardinal.lift_le.mp hle_lift) hcard_o
  have hstep : ∀ (a : α) (prev : ∀ b : α, b < a → X) (center : X) (r : ℝ), 0 < r →
      ∃ y ∈ Metric.ball center r,
        y ∉ Submodule.span ℝ (Set.range fun p : {b : α // b < a} => prev p.1 p.2) := by
    intro a prev center r hr
    let W : Submodule ℝ X :=
      Submodule.span ℝ (Set.range fun p : {b : α // b < a} => prev p.1 p.2)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hrank_le : Module.rank ℝ W ≤ Cardinal.mk {b : α // b < a} :=
        (rank_span_le _).trans Cardinal.mk_range_le
      have hrank_eq : Module.rank ℝ W = κ := by
        rw [htop, rank_top, hκ_rank]
      rw [hrank_eq] at hrank_le
      exact not_lt_of_ge hrank_le (hcard_lt a)
    have hv_ex : ∃ v : X, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hW_ne_top
      ext v
      simp only [Submodule.mem_top, iff_true]
      exact hall v
    obtain ⟨v, hv⟩ := hv_ex
    have hv_ne : v ≠ 0 := fun h0 => hv (h0 ▸ W.zero_mem)
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    by_cases hc : center ∈ W
    · let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := by positivity
      refine ⟨center + t • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have heq : t * ‖v‖ = r / 2 := by
          dsimp only [t]
          field_simp [ne_of_gt hnorm_pos]
        rw [heq]
        linarith
      · intro hmem
        have htv : t • v ∈ W := by
          simpa [add_sub_cancel_left] using W.sub_mem hmem hc
        have hvW : v ∈ W := by
          have := W.smul_mem t⁻¹ htv
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at this
        exact hv hvW
    · exact ⟨center, Metric.mem_ball_self hr, hc⟩
  let f : α → X := WellFoundedLT.fix fun a prev =>
    Classical.choose (hstep a prev (evalD (e a).1) (1 / (((e a).2.1.down : ℝ) + 1)) (by positivity))
  have hf_spec : ∀ a : α,
      f a ∈ Metric.ball (evalD (e a).1) (1 / (((e a).2.1.down : ℝ) + 1)) ∧
      f a ∉ Submodule.span ℝ (Set.range fun p : {b : α // b < a} => f p.1) := by
    intro a
    have heq : f a = Classical.choose
        (hstep a (fun b _ => f b) (evalD (e a).1) (1 / (((e a).2.1.down : ℝ) + 1)) (by positivity)) :=
      WellFoundedLT.fix_eq _ a
    rw [heq]
    exact Classical.choose_spec
      (hstep a (fun b _ => f b) (evalD (e a).1) (1 / (((e a).2.1.down : ℝ) + 1)) (by positivity))
  have hf_indep : LinearIndependent ℝ f := by
    rw [linearIndependent_iff']
    intro t c hsum
    by_contra hall
    push Not at hall
    let t' : Finset α := t.filter fun a => c a ≠ 0
    have ht'_ne : t'.Nonempty := by
      obtain ⟨a, hat, hca⟩ := hall
      exact ⟨a, Finset.mem_filter.mpr ⟨hat, hca⟩⟩
    let m : α := t'.max' ht'_ne
    have hm_mem : m ∈ t' := Finset.max'_mem t' ht'_ne
    have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum_t' : ∑ a ∈ t', c a • f a = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun a hat ha => ?_
      have hca : c a = 0 := by
        by_contra hne
        exact ha (Finset.mem_filter.mpr ⟨hat, hne⟩)
      rw [hca, zero_smul]
    have hsplit : c m • f m + ∑ a ∈ t'.erase m, c a • f a = 0 := by
      rwa [Finset.add_sum_erase t' (fun a => c a • f a) hm_mem]
    have hfm_eq : f m = ∑ a ∈ t'.erase m, (-(c m)⁻¹ * c a) • f a := by
      have hcm_fm : c m • f m = -(∑ a ∈ t'.erase m, c a • f a) := eq_neg_of_add_eq_zero_left hsplit
      calc f m = (c m)⁻¹ • (c m • f m) := by rw [smul_smul, inv_mul_cancel₀ hcm_ne, one_smul]
        _ = (c m)⁻¹ • -(∑ a ∈ t'.erase m, c a • f a) := by rw [hcm_fm]
        _ = -(c m)⁻¹ • ∑ a ∈ t'.erase m, c a • f a := by rw [smul_neg, neg_smul]
        _ = ∑ a ∈ t'.erase m, (-(c m)⁻¹ * c a) • f a := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul]
    have hfm_span : f m ∈ Submodule.span ℝ (Set.range fun p : {b : α // b < m} => f p.1) := by
      rw [hfm_eq]
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
      have ha_ne : a ≠ m := (Finset.mem_erase.mp ha).1
      have ha_t' : a ∈ t' := (Finset.mem_erase.mp ha).2
      have ha_le : a ≤ m := Finset.le_max' t' a ha_t'
      have ha_lt : a < m := lt_of_le_of_ne ha_le ha_ne
      exact Submodule.subset_span ⟨⟨a, ha_lt⟩, rfl⟩
    exact (hf_spec m).2 hfm_span
  have hf_inj : Function.Injective f := hf_indep.injective
  have hs_indep : LinearIndepOn ℝ id (Set.range f) := by
    let heqv : α ≃ Set.range f := Equiv.ofBijective (fun a => ⟨f a, Set.mem_range_self a⟩)
      ⟨fun a₁ a₂ h => hf_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    have hfun : (fun x : Set.range f => id (x : X)) = f ∘ heqv.symm :=
      funext fun x => (congrArg Subtype.val (heqv.apply_symm_apply x)).symm
    rw [LinearIndepOn, hfun]
    exact hf_indep.comp heqv.symm heqv.symm.injective
  let s : Set X := hs_indep.extend (Set.subset_univ (Set.range f))
  let b : Module.Basis s ℝ X := Module.Basis.extend hs_indep
  have hrange_sub : Set.range f ⊆ s := hs_indep.subset_extend (Set.subset_univ (Set.range f))
  refine ⟨s, b, fun i => Module.Basis.extend_apply_self hs_indep i, fun N => ?_⟩
  have hdense_compl : Dense (b '' ((N : Set s)ᶜ)) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨d, hd_ball⟩ : ∃ d : D, evalD d ∈ Metric.ball x (ε / 2) := by
      have hopen : IsOpen (Metric.ball x (ε / 2)) := Metric.isOpen_ball
      have hne : (Metric.ball x (ε / 2)).Nonempty := ⟨x, Metric.mem_ball_self (half_pos hε)⟩
      exact hD_dense.exists_mem_open hopen hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    let gseq : ℕ → α := fun k => e.symm (d, ULift.up n, ULift.up k)
    have hgseq_inj : Function.Injective (fun k : ℕ => f (gseq k)) := by
      intro k₁ k₂ h
      have h1 : gseq k₁ = gseq k₂ := hf_inj h
      have h2 := e.symm.injective h1
      have h3 := congrArg (fun p : J => p.2.2.down) h2
      exact h3
    have hinf_range : (Set.range (fun k : ℕ => f (gseq k))).Infinite :=
      Set.infinite_range_of_injective hgseq_inj
    have hN_fin : (b '' (N : Set s)).Finite := N.finite_toSet.image b
    obtain ⟨y, ⟨k, rfl⟩, hyN⟩ := hinf_range.exists_notMem_finite hN_fin
    let a : α := gseq k
    have hfa_s : f a ∈ s := hrange_sub ⟨a, rfl⟩
    let i : s := ⟨f a, hfa_s⟩
    have hbi : b i = f a := Module.Basis.extend_apply_self hs_indep i
    have hi_notN : i ∉ (N : Set s) := fun hiN => hyN ⟨i, hiN, hbi⟩
    have hea : e a = (d, ULift.up n, ULift.up k) := e.apply_symm_apply _
    have hfa_ball : f a ∈ Metric.ball (evalD d) (1 / ((n : ℝ) + 1)) := by
      have h := (hf_spec a).1
      rw [hea] at h
      exact h
    refine ⟨b i, ?_, ⟨i, hi_notN, rfl⟩⟩
    rw [hbi, Metric.mem_ball]
    calc dist (f a) x
        ≤ dist (f a) (evalD d) + dist (evalD d) x := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + ε / 2 :=
          add_lt_add (Metric.mem_ball.mp hfa_ball) (Metric.mem_ball.mp hd_ball)
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact ⟨hdense_compl, hdense_compl.mono Submodule.subset_span⟩

private lemma part1 :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ¬ FiniteDimensional ℝ X →
      ∃ (s : Set X) (b : Module.Basis s ℝ X), (∀ i : s, b i = (i : X)) ∧
        ∀ i : s, ¬ Continuous (b.coord i) := by
  intro X _ _ _ hX
  obtain ⟨s, b, hb, hdense⟩ := part2 X hX
  exact ⟨s, b, hb, part3 X s b hb fun N => (hdense N).2⟩

private lemma part4 :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ¬ FiniteDimensional ℝ X →
      ∃ (s : Set X) (b : Module.Basis s ℝ X), (∀ i : s, b i = (i : X)) ∧
        (∀ i : s, ¬ Continuous (b.coord i)) ∧
        ∃ N : Finset s, N.card = 2 ∧
          ¬ Dense (Submodule.span ℝ (b '' ((N : Set s)ᶜ)) : Set X) := by
  intro X _ _ hX
  classical
  have hnt : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hX inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨φ, -, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hφv_ne : φ v ≠ 0 := by
    rw [hφv]
    exact norm_ne_zero_iff.mpr hv
  let e₁ : X := (φ v)⁻¹ • v
  have hφe₁ : φ e₁ = 1 := by
    simp [e₁, inv_mul_cancel₀ hφv_ne]
  let K : Submodule ℝ X := LinearMap.ker φ.toLinearMap
  have hK_inf : ¬ FiniteDimensional ℝ K := by
    intro hKfin
    have hsup : K ⊔ Submodule.span ℝ {e₁} = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hdecomp : x = (x - φ x • e₁) + φ x • e₁ := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · change φ (x - φ x • e₁) = 0
        simp [hφe₁]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))
    have hfin_span : FiniteDimensional ℝ (Submodule.span ℝ {e₁}) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton e₁)
    have hfin_top : FiniteDimensional ℝ (⊤ : Submodule ℝ X) := by
      rw [← hsup]
      exact Submodule.finiteDimensional_sup K (Submodule.span ℝ {e₁})
    exact hX (Module.Finite.equiv Submodule.topEquiv)
  obtain ⟨sK, bK, hbK, hdenseK⟩ := part2 K hK_inf
  have hdiscK : ∀ j : sK, ¬ Continuous (bK.coord j) :=
    part3 K sK bK hbK fun N => (hdenseK N).2
  have hsK_ne : Nonempty sK := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hK_inf (Module.Finite.of_basis bK)
  obtain ⟨j₀⟩ := hsK_ne
  let piK : X →ₗ[ℝ] K :=
    { toFun := fun x => ⟨x - φ x • e₁, by change φ (x - φ x • e₁) = 0; simp [hφe₁]⟩
      map_add' := fun x y => by
        ext
        change (x + y) - φ (x + y) • e₁ = (x - φ x • e₁) + (y - φ y • e₁)
        rw [map_add, add_smul]
        abel
      map_smul' := fun r x => by
        ext
        simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply,
          SetLike.val_smul, smul_sub] }
  let Ψ : X ≃ₗ[ℝ] ℝ × K :=
    { toFun := fun x => (φ x - bK.coord j₀ (piK x), piK x)
      invFun := fun p => (p.1 + bK.coord j₀ p.2) • e₁ + (p.2 : X)
      map_add' := fun x y => by
        ext
        · simp only [Prod.fst_add, map_add]
          ring
        · simp only [Prod.snd_add, map_add]
      map_smul' := fun r x => by
        ext
        · simp only [Prod.smul_fst, map_smul, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Prod.smul_snd, map_smul, RingHom.id_apply]
      left_inv := fun x => by
        simp only [sub_add_cancel, piK, LinearMap.coe_mk, AddHom.coe_mk]
        abel
      right_inv := fun ⟨r, y⟩ => by
        have hφy : φ (y : X) = 0 := y.2
        have hpi : piK ((r + bK.coord j₀ y) • e₁ + (y : X)) = y := by
          ext
          change (r + bK.coord j₀ y) • e₁ + (y : X) -
            φ ((r + bK.coord j₀ y) • e₁ + (y : X)) • e₁ = (y : X)
          simp only [map_add, map_smul, hφe₁, hφy, smul_eq_mul, mul_one, add_zero,
            add_sub_cancel_left]
        ext
        · simp only [hpi, map_add, map_smul, hφe₁, hφy, smul_eq_mul, mul_one, add_zero,
            add_sub_cancel_right]
        · exact congrArg Subtype.val hpi }
  let b_prod : Module.Basis (Unit ⊕ sK) ℝ (ℝ × K) :=
    (Module.Basis.singleton Unit ℝ).prod bK
  let b1 : Module.Basis (Unit ⊕ sK) ℝ X := b_prod.map Ψ.symm
  let s : Set X := Set.range b1
  let b : Module.Basis s ℝ X := b1.reindexRange
  have hb_self : ∀ i : s, b i = (i : X) := fun i => b1.reindexRange_apply i
  have hcoord_inl : ∀ x : X, b1.coord (Sum.inl ()) x = φ x - bK.coord j₀ (piK x) := by
    intro x
    rw [Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, Module.Basis.prod_repr_inl]
    simp [Module.Basis.singleton_repr, Ψ]
  have hcoord_inr : ∀ (j : sK) (x : X), b1.coord (Sum.inr j) x = bK.coord j (piK x) := by
    intro j x
    rw [Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, Module.Basis.prod_repr_inr]
    rfl
  have hpiK_sub : ∀ y : K, piK (y : X) = y := by
    intro y
    ext
    have hφy : φ (y : X) = 0 := y.2
    simp [piK, hφy]
  refine ⟨s, b, hb_self, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩ hc
    have hc1 : Continuous (b1.coord k) := by
      have hfun : (b1.coord k : X → ℝ) = (b.coord ⟨b1 k, Set.mem_range_self k⟩ : X → ℝ) := by
        ext x
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply]
        exact (b1.reindexRange_repr x k).symm
      rw [hfun]
      exact hc
    cases k with
    | inl u =>
      have hu : u = () := rfl
      subst hu
      have hcomp : Continuous fun y : K => -(b1.coord (Sum.inl ()) (y : X)) :=
        (hc1.comp continuous_subtype_val).neg
      have hEq : (fun y : K => -(b1.coord (Sum.inl ()) (y : X))) = fun y : K => bK.coord j₀ y := by
        ext y
        have hφy : φ (y : X) = 0 := y.2
        rw [hcoord_inl, hpiK_sub, hφy, zero_sub, neg_neg]
      rw [hEq] at hcomp
      exact hdiscK j₀ hcomp
    | inr j =>
      have hcomp : Continuous fun y : K => b1.coord (Sum.inr j) (y : X) :=
        hc1.comp continuous_subtype_val
      have hEq : (fun y : K => b1.coord (Sum.inr j) (y : X)) = fun y : K => bK.coord j y := by
        ext y
        rw [hcoord_inr, hpiK_sub]
      rw [hEq] at hcomp
      exact hdiscK j hcomp
  · let i₁ : s := ⟨b1 (Sum.inl ()), Set.mem_range_self _⟩
    let i₂ : s := ⟨b1 (Sum.inr j₀), Set.mem_range_self _⟩
    have hi12 : i₁ ≠ i₂ := by
      intro h
      have h1 := b1.injective (congrArg Subtype.val h)
      cases h1
    let N : Finset s := {i₁, i₂}
    refine ⟨N, Finset.card_pair hi12, ?_⟩
    have hsubK : (Submodule.span ℝ (b '' ((N : Set s)ᶜ)) : Set X) ⊆ (K : Set X) := by
      have hle : Submodule.span ℝ (b '' ((N : Set s)ᶜ)) ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨_, k, rfl⟩, hk, rfl⟩
        rw [hb_self]
        cases k with
        | inl u =>
          have hu : u = () := rfl
          subst hu
          exfalso
          apply hk
          exact Finset.mem_coe.mpr (by simp [N, i₁])
        | inr j =>
          have hj_ne : j ≠ j₀ := by
            intro hj
            subst hj
            apply hk
            exact Finset.mem_coe.mpr (by simp [N, i₂])
          have hb1j : b1 (Sum.inr j) = (bK j : X) := by
            simp [b1, b_prod, Ψ, Finsupp.single_eq_of_ne (Ne.symm hj_ne)]
          change b1 (Sum.inr j) ∈ K
          rw [hb1j]
          exact (bK j).2
      exact hle
    have hK_closed : IsClosed (K : Set X) := isClosed_singleton.preimage φ.continuous
    intro hdense
    have hcl : Set.univ ⊆ (K : Set X) := by
      rw [← hdense.closure_eq]
      exact hK_closed.closure_subset_iff.mpr hsubK
    have he1K : e₁ ∈ K := hcl (Set.mem_univ e₁)
    have h0 : φ e₁ = 0 := he1K
    exact one_ne_zero (hφe₁.symm.trans h0)

end OMA.Mo393323C2

theorem OMA.solution : type_of% @OMA.S_mo_393323_c2.main :=
  ⟨OMA.Mo393323C2.part1, OMA.Mo393323C2.part2, OMA.Mo393323C2.part3, OMA.Mo393323C2.part4⟩
