import OMAStatements.S_mo_287127_c2
import Mathlib



namespace OMA.S_mo_287127_c2

/-- The projection from nonzero vectors to lines. -/
noncomputable def pr (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (v : {v : V // v ≠ 0}) :
    Projectivization ℂ V := Projectivization.mk ℂ v.1 v.2

theorem pr_open (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsOpenQuotientMap (pr V) := by
  refine ⟨fun y => ⟨⟨y.rep, y.rep_nonzero⟩, y.mk_rep⟩, continuous_coinduced_rng, fun U hU => ?_⟩
  refine isOpen_coinduced.2 ?_
  have : (pr V) ⁻¹' (pr V '' U) =
      ⋃ a : ℂˣ, (fun v : {v : V // v ≠ 0} =>
        (⟨a • v.1, (smul_ne_zero_iff_ne a).2 v.2⟩ : {v : V // v ≠ 0})) ⁻¹' U := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ w.2 v.2).1 h
      exact ⟨a, by convert hw⟩
    · rintro ⟨a, ha⟩
      exact ⟨_, ha, (Projectivization.mk_eq_mk_iff ℂ _ _ _ v.2).2 ⟨a, rfl⟩⟩
  change IsOpen ((pr V) ⁻¹' (pr V '' U))
  rw [this]
  refine isOpen_iUnion fun a => hU.preimage ?_
  exact Continuous.subtype_mk (continuous_subtype_val.const_smul a) _

theorem quot_restrict {T V : Type} [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (S : Set (T × Projectivization ℂ V)) :
    Topology.IsQuotientMap (S.restrictPreimage (Prod.map (id : T → T) (pr V))) := by
  have h : IsOpenQuotientMap (Prod.map (id : T → T) (pr V)) := IsOpenQuotientMap.id.prodMap (pr_open V)
  exact (h.isOpenMap.restrictPreimage S).isQuotientMap (h.continuous.restrictPreimage)
    (Set.restrictPreimage_surjective S h.surjective)

theorem ne_pair {m : ℕ} {u : E m} (hu : u ≠ 0) (t : ℂ) : ((u, t) : E m × ℂ) ≠ 0 :=
  fun h => hu (congrArg Prod.fst h)

theorem mem_outer {m : ℕ} (p : E m × ℂ) (hp : p ≠ 0) :
    (¬ ∃ v : E m, ‖v‖ < 1 ∧ Projectivization.mk ℂ p hp = affine v) ↔ ‖p.2‖ ≤ ‖p.1‖ := by
  rw [← not_lt, not_iff_not]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h
    rw [← ha]
    have h0 : 0 < ‖(a : ℂ)‖ := norm_pos_iff.2 a.ne_zero
    simp only [Prod.smul_mk, Units.smul_def, norm_smul, norm_one, mul_one]
    nlinarith
  · intro h
    have h0 : p.2 ≠ 0 := fun h1 => by rw [h1, norm_zero] at h; exact absurd h (norm_nonneg _).not_gt
    refine ⟨p.2⁻¹ • p.1, ?_, ?_⟩
    · rw [norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 h0), mul_one]; exact h
    · refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨Units.mk0 _ h0, ?_⟩
      ext1
      · simp [Units.smul_def, smul_smul, h0]
      · simp [Units.smul_def]

theorem fst_ne {m : ℕ} {p : E m × ℂ} (hp : p ≠ 0) (h : ‖p.2‖ ≤ ‖p.1‖) : p.1 ≠ 0 := by
  intro h1
  rw [h1, norm_zero] at h
  exact hp (Prod.ext h1 (norm_le_zero_iff.1 h))

/-- The vector `conj(t) u / ‖u‖²`. -/
noncomputable def vec {m : ℕ} (p : E m × ℂ) : E m :=
  ((starRingEnd ℂ) p.2 / ((‖p.1‖ ^ 2 : ℝ) : ℂ)) • p.1

theorem vec_smul {m : ℕ} (a : ℂˣ) (p : E m × ℂ) : vec (a • p) = vec p := by
  by_cases hp : p.1 = 0
  · simp [vec, hp]
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  have h1 : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp
  have h2 : ((‖(a : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have h3 : (starRingEnd ℂ) (a : ℂ) * (a : ℂ) = ((‖(a : ℂ)‖ : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [vec, Prod.smul_fst, Prod.smul_snd, Units.smul_def, smul_smul, smul_eq_mul, map_mul,
    norm_smul]
  congr 1
  push_cast
  field_simp
  linear_combination (starRingEnd ℂ) p.2 * h3

theorem inner_vec {m : ℕ} (p : E m × ℂ) (hp : p.1 ≠ 0) : inner ℂ (vec p) p.1 = p.2 := by
  have h1 : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hp
  rw [vec, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  push_cast
  field_simp
  simp

theorem norm_vec {m : ℕ} (p : E m × ℂ) (hp : p.1 ≠ 0) (h : ‖p.2‖ ≤ ‖p.1‖) : ‖vec p‖ ≤ 1 := by
  have h1 : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  rw [vec, norm_smul, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith

theorem vec_inner {m : ℕ} (u x : E m) (hu : u ≠ 0) (hx : x ∈ Submodule.span ℂ {u}) :
    vec (u, inner ℂ x u) = x := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h1 : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  simp only [vec]
  congr 1
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp only [map_mul, Complex.conj_conj, map_pow]
  simp only [Complex.coe_algebraMap, Complex.conj_ofReal]
  push_cast
  field_simp

/-- The map from the blow up to the completion. -/
noncomputable def toY {W : Type} {m : ℕ} (q : BlowUp W m) : Completion W m :=
  (q.1.1.1, Projectivization.mk ℂ (q.1.2.rep, inner ℂ q.1.1.2 q.1.2.rep) (ne_pair q.1.2.rep_nonzero _))

theorem toY_eq {W : Type} {m : ℕ} (q : BlowUp W m) (u : E m) (hu : u ≠ 0)
    (h : q.1.2 = Projectivization.mk ℂ u hu) :
    toY q = (q.1.1.1, Projectivization.mk ℂ (u, inner ℂ q.1.1.2 u) (ne_pair hu _)) := by
  have h1 : Projectivization.mk ℂ q.1.2.rep q.1.2.rep_nonzero = Projectivization.mk ℂ u hu := by
    rw [Projectivization.mk_rep, h]
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h1
  unfold toY
  congr 1
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨a, ?_⟩
  rw [← ha]
  simp [Units.smul_def]

theorem toY_cont (W : Type) [TopologicalSpace W] (m : ℕ) :
    Continuous (toY : BlowUp W m → Completion W m) := by
  refine (quot_restrict (T := W × E m) (V := E m) {q | q.1.2 ∈ q.2.submodule}).continuous_iff.2 ?_
  have e : (toY : BlowUp W m → Completion W m) ∘
      (Set.restrictPreimage {q : (W × E m) × Projectivization ℂ (E m) | q.1.2 ∈ q.2.submodule}
        (Prod.map (id : W × E m → W × E m) (pr (E m)))) =
      fun z => (z.1.1.1, pr (E m × ℂ) ⟨(z.1.2.1, inner ℂ z.1.1.2 z.1.2.1), ne_pair z.1.2.2 _⟩) := by
    ext1 z
    exact toY_eq _ z.1.2.1 z.1.2.2 rfl
  rw [e]
  refine Continuous.prodMk (by fun_prop) ((pr_open _).continuous.comp (Continuous.subtype_mk ?_ _))
  fun_prop

theorem outer_rep {W : Type} {m : ℕ} (b : OuterY W m) : ‖b.1.2.rep.2‖ ≤ ‖b.1.2.rep.1‖ := by
  refine (mem_outer _ b.1.2.rep_nonzero).1 ?_
  rw [Projectivization.mk_rep]; exact b.2

theorem vec_mem {m : ℕ} (p : E m × ℂ) (h : p.1 ≠ 0) :
    vec p ∈ (Projectivization.mk ℂ p.1 h).submodule := by
  rw [Projectivization.submodule_mk]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The map from the outer part of the completion to the blow up. -/
noncomputable def ofY {W : Type} {m : ℕ} (b : OuterY W m) : BlowUp W m :=
  ⟨((b.1.1, vec b.1.2.rep), Projectivization.mk ℂ b.1.2.rep.1 (fst_ne b.1.2.rep_nonzero (outer_rep b))),
    vec_mem _ _⟩

theorem ofY_eq {W : Type} {m : ℕ} (b : OuterY W m) (p : E m × ℂ) (hp : p ≠ 0) (h1 : p.1 ≠ 0)
    (h : b.1.2 = Projectivization.mk ℂ p hp) :
    ofY b = ⟨((b.1.1, vec p), Projectivization.mk ℂ p.1 h1), vec_mem _ _⟩ := by
  have h2 : Projectivization.mk ℂ b.1.2.rep b.1.2.rep_nonzero = Projectivization.mk ℂ p hp := by
    rw [Projectivization.mk_rep, h]
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h2
  apply Subtype.ext
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change vec b.1.2.rep = vec p
    rw [← ha, vec_smul]
  · exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨a, congrArg Prod.fst ha⟩

theorem ofY_cont (W : Type) [TopologicalSpace W] (m : ℕ) :
    Continuous (ofY : OuterY W m → BlowUp W m) := by
  refine (quot_restrict (T := W) (V := E m × ℂ)
    {y | ¬ ∃ v : E m, ‖v‖ < 1 ∧ y.2 = affine v}).continuous_iff.2 ?_
  refine continuous_induced_rng.2 ?_
  have hz : ∀ z : (Prod.map (id : W → W) (pr (E m × ℂ))) ⁻¹'
      {y : Completion W m | ¬ ∃ v : E m, ‖v‖ < 1 ∧ y.2 = affine v}, z.1.2.1.1 ≠ 0 := fun z =>
    fst_ne z.1.2.2 ((mem_outer _ z.1.2.2).1 z.2)
  have e : (Subtype.val ∘ (ofY : OuterY W m → BlowUp W m) ∘
      (Set.restrictPreimage {y : Completion W m | ¬ ∃ v : E m, ‖v‖ < 1 ∧ y.2 = affine v}
        (Prod.map (id : W → W) (pr (E m × ℂ))))) =
      fun z => ((z.1.1, vec z.1.2.1), pr (E m) ⟨z.1.2.1.1, hz z⟩) := by
    ext1 z
    exact congrArg Subtype.val (ofY_eq _ z.1.2.1 z.1.2.2 (hz z) rfl)
  rw [e]
  refine Continuous.prodMk (Continuous.prodMk (by fun_prop) ?_)
    ((pr_open _).continuous.comp (Continuous.subtype_mk (by fun_prop) _))
  unfold vec
  refine Continuous.fun_smul ?_ (by fun_prop)
  refine Continuous.div ?_ ?_ ?_
  · exact Complex.continuous_conj.comp (by fun_prop)
  · exact Complex.continuous_ofReal.comp (by fun_prop)
  intro z
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (hz z))

theorem toY_ofY {W : Type} {m : ℕ} (b : OuterY W m) : toY (ofY b) = b.1 := by
  have h1 := fst_ne b.1.2.rep_nonzero (outer_rep b)
  rw [toY_eq (ofY b) b.1.2.rep.1 h1 rfl]
  refine Prod.ext rfl ?_
  have : inner ℂ (ofY b).1.1.2 b.1.2.rep.1 = b.1.2.rep.2 := inner_vec _ h1
  simp only [this]
  exact b.1.2.mk_rep

theorem ofY_norm {W : Type} {m : ℕ} (b : OuterY W m) : ‖(ofY b).1.1.2‖ ≤ 1 :=
  norm_vec _ (fst_ne b.1.2.rep_nonzero (outer_rep b)) (outer_rep b)

theorem mem_rep {W : Type} {m : ℕ} (q : BlowUp W m) :
    q.1.1.2 ∈ Submodule.span ℂ {q.1.2.rep} := by
  have := q.2
  rwa [Projectivization.submodule_eq] at this

theorem toY_outer {W : Type} {m : ℕ} (q : BlowUp W m) (h : ‖q.1.1.2‖ ≤ 1) :
    ¬ ∃ v : E m, ‖v‖ < 1 ∧ (toY q).2 = affine v := by
  refine (mem_outer _ (ne_pair q.1.2.rep_nonzero _)).2 ?_
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [norm_nonneg q.1.2.rep]

theorem ofY_toY {W : Type} {m : ℕ} (q : BlowUp W m) (h : ‖q.1.1.2‖ ≤ 1) :
    ofY ⟨toY q, toY_outer q h⟩ = q := by
  rw [ofY_eq _ (q.1.2.rep, inner ℂ q.1.1.2 q.1.2.rep) (ne_pair q.1.2.rep_nonzero _)
    q.1.2.rep_nonzero rfl]
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (vec_inner _ _ q.1.2.rep_nonzero (mem_rep q))) q.1.2.mk_rep

theorem outer_ne {W : Type} {m : ℕ} (a : OuterX W m) : a.1.2 ≠ 0 := by
  intro h
  have := a.2
  rw [h, norm_zero] at this
  linarith

/-- The map from the outer part of `X` to the blow up. -/
noncomputable def ofX {W : Type} {m : ℕ} (a : OuterX W m) : BlowUp W m :=
  ⟨(a.1, Projectivization.mk ℂ a.1.2 (outer_ne a)), by
    rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _⟩

theorem ofX_cont (W : Type) [TopologicalSpace W] (m : ℕ) :
    Continuous (ofX : OuterX W m → BlowUp W m) := by
  refine continuous_induced_rng.2 (Continuous.prodMk continuous_subtype_val ?_)
  exact (pr_open (E m)).continuous.comp
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) outer_ne)

theorem ofX_unique {W : Type} {m : ℕ} (q : BlowUp W m) (h : 1 ≤ ‖q.1.1.2‖) : ofX ⟨q.1.1, h⟩ = q := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  have h0 : q.1.1.2 ≠ 0 := outer_ne ⟨q.1.1, h⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_rep q)
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [← hc, zero_smul])
  rw [← q.1.2.mk_rep]
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨Units.mk0 c hc0, hc⟩

theorem toY_ofX {W : Type} {m : ℕ} (a : OuterX W m) (h : ‖a.1.2‖ = 1) :
    toY (ofX a) = (a.1.1, affine a.1.2) := by
  rw [toY_eq (ofX a) a.1.2 (outer_ne a) rfl]
  refine Prod.ext rfl ?_
  have : inner ℂ (ofX a).1.1.2 a.1.2 = (1 : ℂ) := by
    change inner ℂ a.1.2 a.1.2 = (1 : ℂ)
    rw [inner_self_eq_norm_sq_to_K, h]; simp
  simp only [this]
  rfl

/-- The comparison map. -/
noncomputable def comp (W : Type) (m : ℕ) : Glued W m → BlowUp W m :=
  Quot.lift (Sum.elim ofX ofY) (by
    rintro _ _ ⟨a, b, ha, hb⟩
    change ofX a = ofY b
    have h1 : ‖(ofX a).1.1.2‖ ≤ 1 := le_of_eq ha
    rw [← ofY_toY (ofX a) h1]
    congr 1
    exact Subtype.ext ((toY_ofX a ha).trans hb.symm))

theorem comp_inj (W : Type) (m : ℕ) : Function.Injective (comp W m) := by
  have key : ∀ (a : OuterX W m) (b : OuterY W m), ofX a = ofY b →
      (Quot.mk _ (Sum.inl a) : Glued W m) = Quot.mk _ (Sum.inr b) := by
    intro a b h
    have h1 : ‖a.1.2‖ = 1 := by
      refine le_antisymm ?_ a.2
      have := ofY_norm b
      rw [← h] at this
      exact this
    refine Quot.sound (Glue.sphere a b h1 ?_)
    rw [← toY_ofY b, ← h, toY_ofX a h1]
  rintro ⟨a | b⟩ ⟨a' | b'⟩ h
  · have : a = a' := Subtype.ext (congrArg (fun q : BlowUp W m => q.1.1) h)
    rw [this]
  · exact key a b' h
  · exact (key a' b h.symm).symm
  · have h1 : ofY b = ofY b' := h
    have : b = b' := Subtype.ext (by rw [← toY_ofY b, h1, toY_ofY])
    rw [this]

theorem comp_surj (W : Type) (m : ℕ) : Function.Surjective (comp W m) := by
  intro q
  rcases le_total 1 ‖q.1.1.2‖ with h | h
  · exact ⟨Quot.mk _ (Sum.inl ⟨q.1.1, h⟩), ofX_unique q h⟩
  · exact ⟨Quot.mk _ (Sum.inr ⟨toY q, toY_outer q h⟩), ofY_toY q h⟩

theorem comp_cont (W : Type) [TopologicalSpace W] (m : ℕ) : Continuous (comp W m) :=
  continuous_quot_lift _ ((ofX_cont W m).sumElim (ofY_cont W m))

theorem ofX_closed (W : Type) [TopologicalSpace W] (m : ℕ) :
    IsClosedMap (ofX : OuterX W m → BlowUp W m) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
  have hc : Continuous fun q : BlowUp W m => q.1.1 := by fun_prop
  have : ofX '' (Subtype.val ⁻¹' D : Set (OuterX W m)) =
      {q : BlowUp W m | 1 ≤ ‖q.1.1.2‖} ∩ (fun q : BlowUp W m => q.1.1) ⁻¹' D := by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨q.1.1, h1⟩, h2, ofX_unique q h1⟩
  rw [this]
  exact (isClosed_le continuous_const (by fun_prop)).inter (hD.preimage hc)

theorem ofY_closed (W : Type) [TopologicalSpace W] (m : ℕ) :
    IsClosedMap (ofY : OuterY W m → BlowUp W m) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
  have : ofY '' (Subtype.val ⁻¹' D : Set (OuterY W m)) =
      {q : BlowUp W m | ‖q.1.1.2‖ ≤ 1} ∩ toY ⁻¹' D := by
    ext q
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨ofY_norm b, ?_⟩
      change toY (ofY b) ∈ D
      rw [toY_ofY]; exact hb
    · rintro ⟨h1, h2⟩; exact ⟨⟨toY q, toY_outer q h1⟩, h2, ofY_toY q h1⟩
  rw [this]
  exact (isClosed_le (by fun_prop) continuous_const).inter (hD.preimage (toY_cont W m))

theorem comp_closed (W : Type) [TopologicalSpace W] (m : ℕ) : IsClosedMap (comp W m) := by
  intro C hC
  have h1 : IsClosed ((Quot.mk (Glue W m)) ⁻¹' C) := hC.preimage continuous_quot_mk
  have h2 := ((ofX_closed W m).sumElim (ofY_closed W m)) _ h1
  convert h2 using 1
  ext q
  constructor
  · rintro ⟨⟨x⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨Quot.mk _ x, hx, rfl⟩

end OMA.S_mo_287127_c2

open OMA.S_mo_287127_c2

theorem OMA.solution : type_of% @OMA.S_mo_287127_c2.main := by
  intro m W _
  refine ⟨(Equiv.ofBijective (comp W m) ⟨comp_inj W m, comp_surj W m⟩).toHomeomorphOfContinuousClosed
    (comp_cont W m) (comp_closed W m), fun a => rfl, fun b u hu h => ?_⟩
  change (ofY b).1 = _
  rw [ofY_eq b (u, 0) (ne_pair hu 0) hu h]
  simp [vec]
