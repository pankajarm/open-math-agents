import OMAStatements.S_arxiv_2408_09910_c2
import Mathlib

namespace RotatingProof

open Real OMA.S_arxiv_2408_09910_c2

instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The lift of the circle map. -/
noncomputable def lift (D : Data) (t : ℝ) : ℝ := t + (D.α₂ + D.δ₂ * log (D.Ψ₃ t))

lemma lift_coe (D : Data) (t : ℝ) : D.F₃ (t : Circ) = (lift D t : Circ) := by
  simp [Data.F₃, lift]

lemma lift_mono {D : Data} (H : D.Admissible) : StrictMono (lift D) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => D.Ψ₃ t) (deriv (fun t : ℝ => D.Ψ₃ t) t) t := fun t =>
    (H.smooth₃.differentiable (by norm_num) t).hasDerivAt
  have h1 : ∀ t : ℝ, HasDerivAt (lift D) (1 + D.δ₂ * (deriv (fun t : ℝ => D.Ψ₃ t) t / D.Ψ₃ t)) t := fun t =>
    (hasDerivAt_id t).add ((((hd t).log (H.pos₃ t).ne').const_mul D.δ₂).const_add D.α₂)
  apply strictMono_of_deriv_pos
  intro t
  rw [(h1 t).deriv]
  have h2 := (abs_lt.mp (H.h5 t)).1
  have h3 := mul_lt_mul_of_pos_left h2 H.δ₂_pos
  have h4 : D.δ₂ * -(1 / D.δ₂) = -1 := by field_simp [H.δ₂_pos.ne']
  linarith

lemma cont3 {D : Data} (H : D.Admissible) : Continuous D.Ψ₃ :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr H.smooth₃.continuous

lemma contF3 {D : Data} (H : D.Admissible) : Continuous D.F₃ := by
  unfold Data.F₃
  refine continuous_id.add ((AddCircle.continuous_mk' _).comp ?_)
  exact continuous_const.add (continuous_const.mul ((cont3 H).log fun t => (H.pos₃ t).ne'))

lemma lift_surj {D : Data} (H : D.Admissible) : Function.Surjective (lift D) := by
  have hc : Continuous fun t : Circ => D.α₂ + D.δ₂ * log (D.Ψ₃ t) :=
    continuous_const.add (continuous_const.mul ((cont3 H).log fun t => (H.pos₃ t).ne'))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hB' : ∀ t : ℝ, |D.α₂ + D.δ₂ * log (D.Ψ₃ t)| ≤ B := fun t => hB t trivial
  have hl : Continuous (lift D) := continuous_id.add (hc.comp (AddCircle.continuous_mk' _))
  refine hl.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono (f := fun t => t - B) (fun t => ?_)
      (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
    have := (abs_le.mp (hB' t)).1
    unfold lift; linarith
  · refine Filter.tendsto_atBot_mono (f := fun t => t + B) (g := lift D) (fun t => ?_)
      (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)
    have := (abs_le.mp (hB' t)).2
    unfold lift; linarith

lemma F3_bij {D : Data} (H : D.Admissible) : Function.Bijective D.F₃ := by
  constructor
  · intro s t
    induction s using QuotientAddGroup.induction_on with | _ s
    induction t using QuotientAddGroup.induction_on with | _ t
    intro h
    change D.F₃ (s : Circ) = D.F₃ (t : Circ) at h
    change (s : Circ) = (t : Circ)
    rw [lift_coe, lift_coe] at h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hc : ((t + k • (2 * π) : ℝ) : Circ) = (t : Circ) := by
      rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have h1 : lift D (t + k • (2 * π)) = lift D s := by
      have : lift D (t + k • (2 * π)) = lift D t + k • (2 * π) := by
        unfold lift; rw [hc]; ring
      rw [this, hk]; ring
    rw [← (lift_mono H).injective h1, hc]
  · intro s
    induction s using QuotientAddGroup.induction_on with | _ s
    obtain ⟨t, ht⟩ := lift_surj H s
    exact ⟨(t : Circ), by rw [lift_coe, ht]⟩

lemma part1 {D : Data} (H : D.Admissible) : ∃ e : Circ ≃ₜ Circ, ∀ t, e t = D.F₃ t := by
  let e := Equiv.ofBijective D.F₃ (F3_bij H)
  have he : Continuous e := contF3 H
  exact ⟨he.homeoOfEquivCompactToT2, fun t => rfl⟩

lemma dense_nsmul {a : ℝ} (ha : Irrational (a / (2 * π))) : DenseRange fun n : ℕ => n • (a : Circ) :=
  denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr ha)

lemma iter_rot (a s : Circ) (n : ℕ) : (fun x => x + a)^[n] s = s + n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]

lemma dense_rot {a : ℝ} (ha : Irrational (a / (2 * π))) (s : Circ) :
    Dense (Set.range fun n : ℕ => s + n • (a : Circ)) := by
  have := (Homeomorph.addLeft s).surjective.denseRange.comp (dense_nsmul ha) (Homeomorph.addLeft s).continuous
  exact this

/-- Topological transitivity gives a residual set of dense forward orbits. -/
lemma residual_dense {X : Type} [TopologicalSpace X] [BaireSpace X] [SecondCountableTopology X] {F : X → X}
    (hF : Continuous F)
    (ht : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → ∃ n, ∃ x ∈ U, F^[n] x ∈ V) :
    {x | Dense (Set.range fun n : ℕ => F^[n] x)} ∈ residual X := by
  let B := TopologicalSpace.countableBasis X
  have hB := TopologicalSpace.isBasis_countableBasis X
  have h1 : ∀ V ∈ B, (⋃ n : ℕ, F^[n] ⁻¹' V) ∈ residual X := by
    intro V hV
    refine residual_of_dense_open (isOpen_iUnion fun n => (hB.isOpen hV).preimage (hF.iterate n)) ?_
    rw [dense_iff_inter_open]
    intro U hU hUn
    obtain ⟨n, x, hx, hx'⟩ := ht U V hU (hB.isOpen hV) hUn (TopologicalSpace.nonempty_of_mem_countableBasis hV)
    exact ⟨x, hx, Set.mem_iUnion.mpr ⟨n, hx'⟩⟩
  have h2 := (countable_bInter_mem (TopologicalSpace.countable_countableBasis X)).mpr h1
  refine Filter.mem_of_superset h2 fun x hx => ?_
  show Dense _
  rw [hB.dense_iff]
  intro V hV _
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter₂.mp hx V hV)
  exact ⟨_, hn, n, rfl⟩

lemma contT {D : Data} (H : D.Admissible) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (D.T ε) (Set.univ ×ˢ Set.Ici 1) := by
  have c1 := H.cont₁
  have c2 := H.cont₂
  have c3 := H.contg
  have hlog : ContinuousOn (fun z : Circ × ℝ => log ((z.2 - 1) + ε * D.Ψ₂ z)) (Set.univ ×ˢ Set.Ici 1) := by
    refine ContinuousOn.log (by fun_prop) ?_
    intro z hz
    have h1 : 1 ≤ z.2 := hz.2
    have := mul_pos hε (H.pos₂ z)
    linarith
  have hδ : 0 ≤ D.δ := by linarith [H.δ_gt]
  have hpow : Continuous fun z : Circ × ℝ => 1 + ((z.2 - 1) + ε * D.g z) ^ D.δ :=
    continuous_const.add (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hδ)
  refine ContinuousOn.prodMk (continuousOn_fst.add ((AddCircle.continuous_mk' _).comp_continuousOn ?_)) hpow.continuousOn
  exact (continuous_const.add (continuous_const.mul c1)).continuousOn.add (continuousOn_const.mul hlog)

lemma F_eq (D : Data) (ε : ℝ) (p : (Circ × ℝ) × Circ) : D.F ε 0 p = (D.T ε p.1, D.F₃ p.2) := by
  simp [Data.F, Data.T]

lemma F_iter (D : Data) (ε : ℝ) (p : (Circ × ℝ) × Circ) (n : ℕ) :
    (D.F ε 0)^[n] p = ((D.T ε)^[n] p.1, D.F₃^[n] p.2) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, F_eq]

lemma part2 (D : Data) (ε₁ b a : ℝ) (Ω : Set (Circ × ℝ)) (h : Circ ≃ₜ Circ) (H : D.Admissible) (hε : 0 < ε₁)
    (ha : Irrational (a / (2 * π))) (hconj : ∀ t, h (D.F₃ t) = h t + (a : Circ))
    (hΩ : Ω ⊆ Set.univ ×ˢ Set.Icc 1 (1 + b)) (hc : IsCompact Ω) (hT : Set.MapsTo (D.T ε₁) Ω Ω)
    (hmix : MixingOn (D.T ε₁) Ω) :
    {p : ↥(Ω ×ˢ (Set.univ : Set Circ)) |
        Ω ×ˢ Set.univ ⊆ closure (Set.range fun n : ℕ => (D.F ε₁ 0)^[n] p)} ∈ residual _ := by
  have hF : Set.MapsTo (D.F ε₁ 0) (Ω ×ˢ (Set.univ : Set Circ)) (Ω ×ˢ Set.univ) := by
    intro p hp; rw [F_eq]; exact ⟨hT hp.1, trivial⟩
  have hcF : ContinuousOn (D.F ε₁ 0) (Ω ×ˢ (Set.univ : Set Circ)) := by
    have e : D.F ε₁ 0 = fun p => (D.T ε₁ p.1, D.F₃ p.2) := funext (F_eq D ε₁)
    rw [e]
    refine ContinuousOn.prodMk ?_ ((contF3 H).comp continuous_snd).continuousOn
    exact (contT H hε).comp continuousOn_fst fun p hp => ⟨trivial, (hΩ hp.1).2.1⟩
  have : CompactSpace ↥(Ω ×ˢ (Set.univ : Set Circ)) := isCompact_iff_compactSpace.mp (hc.prod isCompact_univ)
  have hit : ∀ (n : ℕ) (p : ↥(Ω ×ˢ (Set.univ : Set Circ))),
      ((hF.restrict _ _ _)^[n] p : (Circ × ℝ) × Circ) = (D.F ε₁ 0)^[n] p := by
    intro n p
    rw [hF.iterate_restrict]; rfl
  have key := residual_dense (F := hF.restrict (D.F ε₁ 0) _ _) (hcF.mapsToRestrict hF) ?_
  · refine Filter.mem_of_superset key fun p hp => ?_
    intro q hq
    have h1 := hp ⟨q, hq⟩
    have h2 := map_mem_closure continuous_subtype_val h1 (t := Set.range fun n : ℕ => (D.F ε₁ 0)^[n] p) ?_
    · exact h2
    · rintro _ ⟨n, rfl⟩
      exact ⟨n, (hit n p).symm⟩
  · rintro U V hU hV ⟨⟨⟨u, r⟩, hu⟩, huU⟩ ⟨⟨⟨v, s⟩, hv⟩, hvV⟩
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
    obtain ⟨A, I, hA, hI, huA, hrI, hAI⟩ := isOpen_prod_iff.mp hU' u r huU
    obtain ⟨B, J, hB, hJ, hvB, hsJ, hBJ⟩ := isOpen_prod_iff.mp hV' v s hvV
    obtain ⟨N, hN⟩ := hmix A B hA hB ⟨u, hu.1, huA⟩ ⟨v, hv.1, hvB⟩
    have hco : ∀ (n : ℕ) (t : Circ), h (D.F₃^[n] t) = h t + n • (a : Circ) := by
      intro n t
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hconj, ih, succ_nsmul, add_assoc]
    obtain ⟨_, hm, m, rfl⟩ := (dense_rot ha (h r + N • (a : Circ))).inter_open_nonempty (h.symm ⁻¹' J)
      (hJ.preimage h.symm.continuous) ⟨h s, by simpa using hsJ⟩
    obtain ⟨x, hx, hx'⟩ := hN (N + m) (Nat.le_add_right _ _)
    refine ⟨N + m, ⟨(x, r), hx.1, trivial⟩, hAI ⟨hx.2, hrI⟩, ?_⟩
    show ((hF.restrict _ _ _)^[N + m] _ : (Circ × ℝ) × Circ) ∈ V'
    rw [hit, F_iter]
    refine hBJ ⟨hx'.2, ?_⟩
    have : D.F₃^[N + m] r = h.symm (h r + N • (a : Circ) + m • (a : Circ)) := by
      rw [Homeomorph.eq_symm_apply, hco, add_nsmul, add_assoc]
    show D.F₃^[N + m] r ∈ J
    rw [this]; exact hm

lemma part3 (a : ℝ) (p : Circ × Circ) :
    ¬ Dense (Set.range fun n : ℕ => (fun z : Circ × Circ => (z.1 + (a : Circ), z.2 + (a : Circ)))^[n] p) := by
  intro hd
  have hcl : IsClosed {z : Circ × Circ | z.1 - z.2 = p.1 - p.2} :=
    isClosed_eq (continuous_fst.sub continuous_snd) continuous_const
  have hsub : (Set.range fun n : ℕ => (fun z : Circ × Circ => (z.1 + (a : Circ), z.2 + (a : Circ)))^[n] p) ⊆
      {z : Circ × Circ | z.1 - z.2 = p.1 - p.2} := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Set.mem_ofPred_eq, Function.iterate_succ_apply', add_sub_add_right_eq_sub] at ih ⊢
      exact ih
  have huniv := (hd.mono hsub).closure_eq
  rw [hcl.closure_eq] at huniv
  have hall : ∀ c : Circ, c = p.1 - p.2 := fun c => by
    have : ((c, 0) : Circ × Circ) ∈ {z : Circ × Circ | z.1 - z.2 = p.1 - p.2} := huniv ▸ trivial
    simpa using this
  have h1 : ((π : ℝ) : Circ) = ((0 : ℝ) : Circ) := (hall _).trans (hall _).symm
  rw [AddCircle.coe_zero, AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨pi_pos.le, by linarith [pi_pos]⟩] at h1
  exact pi_pos.ne' h1

end RotatingProof

open RotatingProof OMA.S_arxiv_2408_09910_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910_c2.main := by
  refine ⟨fun D H => part1 H, ?_, ?_⟩
  · intro D ε₁ b a Ω h H hε _ ha hconj hΩ hc hne hT hmix
    have hres := part2 D ε₁ b a Ω h H hε ha hconj hΩ hc hT hmix
    refine ⟨F_eq D ε₁, fun p hp => by rw [F_eq]; exact ⟨hT hp.1, trivial⟩, hres, ?_⟩
    have : CompactSpace ↥(Ω ×ˢ (Set.univ : Set Circ)) := isCompact_iff_compactSpace.mp (hc.prod isCompact_univ)
    obtain ⟨z, hz⟩ := hne
    have : Nonempty ↥(Ω ×ˢ (Set.univ : Set Circ)) := ⟨⟨(z, 0), hz, trivial⟩⟩
    obtain ⟨p, hp⟩ := (dense_of_mem_residual hres).nonempty
    exact ⟨p, p.2, hp⟩
  · intro a ha
    refine ⟨fun s => ?_, part3 a⟩
    simp only [iter_rot]
    exact dense_rot ha s
