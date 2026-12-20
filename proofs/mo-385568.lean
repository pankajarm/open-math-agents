import OMAStatements.S_mo_385568
import Mathlib

namespace OMA.W3045

open MeasureTheory Filter Topology Set

abbrev Ω := ℤ → Bool

noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance coin_prob : IsProbabilityMeasure coin := by
  unfold coin; infer_instance

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

noncomputable def bern : Measure Ω := Measure.infinitePi (fun _ : ℤ => coin)

instance bern_prob : IsProbabilityMeasure bern := by
  unfold bern; infer_instance

def shift (k : ℤ) (w : Ω) : Ω := fun i => w (i + k)

lemma shift_shift (a b : ℤ) (w : Ω) : shift a (shift b w) = shift (a + b) w := by
  funext i; simp [shift, add_assoc]

lemma shift_zero (w : Ω) : shift 0 w = w := by
  funext i; simp [shift]

lemma shift_measurable (k : ℤ) : Measurable (shift k) := by
  unfold shift; fun_prop

lemma bern_shift (k : ℤ) : bern.map (shift k) = bern := by
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => coin) (Equiv.addRight k).symm
  have e : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => Bool) (Equiv.addRight k).symm)) = shift k := by
    funext w i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, shift]
    exact eq_rec_constant _ _
  rw [e] at h
  exact h

noncomputable def T (t : ℝ) (x : Ω × ℝ) : Ω × ℝ :=
  (shift (⌊x.2 + t⌋ - ⌊x.2⌋) x.1, Int.fract (x.2 + t) + (⌊x.2⌋ : ℝ))

lemma T_measurable (t : ℝ) : Measurable (T t) := by
  unfold T
  refine Measurable.prodMk ?_ ?_
  · have hg : Measurable (fun q : Ω × ℤ => shift q.2 q.1) :=
      measurable_from_prod_countable_left (fun k => shift_measurable k)
    have hk : Measurable (fun x : Ω × ℝ => (x.1, ⌊x.2 + t⌋ - ⌊x.2⌋)) := by
      refine measurable_fst.prodMk ?_
      have h2 : Measurable (fun x : Ω × ℝ => (⌊x.2 + t⌋, ⌊x.2⌋)) :=
        ((measurable_snd.add_const t).floor).prodMk measurable_snd.floor
      exact (measurable_of_countable (fun q : ℤ × ℤ => q.1 - q.2)).comp h2
    exact hg.comp hk
  · exact ((measurable_snd.add_const t).fract).add
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_snd.floor)

lemma T_zero : T 0 = id := by
  funext x
  obtain ⟨w, s⟩ := x
  simp [T, shift_zero, Int.fract_add_floor]

lemma T_add (s t : ℝ) : T (s + t) = T s ∘ T t := by
  funext x
  obtain ⟨w, u⟩ := x
  simp only [T, Function.comp]
  have h1 : ⌊Int.fract (u + t) + (⌊u⌋ : ℝ)⌋ = ⌊u⌋ := by
    rw [Int.floor_add_intCast, Int.floor_fract, zero_add]
  have h2 : Int.fract (u + t) + (⌊u⌋ : ℝ) + s = u + (s + t) + ((⌊u⌋ - ⌊u + t⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [h1, h2, Int.floor_add_intCast, Int.fract_add_intCast, shift_shift]
  congr 2
  ring

noncomputable def U : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)

instance U_prob : IsProbabilityMeasure U := by
  constructor
  simp [U, Real.volume_Ico]

noncomputable def μ0 : Measure (Ω × ℝ) := bern.prod U

instance μ0_prob : IsProbabilityMeasure μ0 := by
  unfold μ0; infer_instance

lemma vol_Ico_map (a b r : ℝ) :
    (volume.restrict (Ico a b)).map (· + r) = volume.restrict (Ico (a + r) (b + r)) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) r).restrict_preimage
    (measurableSet_Ico : MeasurableSet (Ico (a + r) (b + r)))
  rw [Set.preimage_add_const_Ico, add_sub_cancel_right, add_sub_cancel_right] at h
  exact h.map_eq

lemma ae_snd_mem {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(bern.prod (volume.restrict S)), x.2 ∈ S := by
  rw [ae_iff]
  have : {x : Ω × ℝ | ¬ x.2 ∈ S} = univ ×ˢ Sᶜ := by ext; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply hS.compl, Set.compl_inter_self]
  simp

lemma T_mp_aux (r : ℝ) (m : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MeasurePreserving (T (r + m)) μ0 μ0 := by
  refine ⟨T_measurable _, ?_⟩
  have hU : U = volume.restrict (Ico 0 (1 - r)) + volume.restrict (Ico (1 - r) 1) := by
    rw [U, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico] <;> linarith
  have e1 : (bern.prod (volume.restrict (Ico 0 (1 - r)))).map (T (r + m))
      = bern.prod (volume.restrict (Ico r 1)) := by
    have hae : T (r + m) =ᵐ[bern.prod (volume.restrict (Ico 0 (1 - r)))]
        Prod.map (shift m) (· + r) := by
      filter_upwards [ae_snd_mem measurableSet_Ico] with x hx
      obtain ⟨w, s⟩ := x
      simp only [mem_Ico] at hx
      have hs0 : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx.1, by linarith [hx.2]⟩
      have hsr : ⌊s + r⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfr : Int.fract (s + r) = s + r := Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [T, Prod.map]
      rw [hs0, ← add_assoc, Int.floor_add_intCast, hsr, Int.fract_add_intCast, hfr]
      simp
    rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ (shift_measurable m)
      (measurable_add_const r), bern_shift, vol_Ico_map]
    congr 3 <;> ring
  have e2 : (bern.prod (volume.restrict (Ico (1 - r) 1))).map (T (r + m))
      = bern.prod (volume.restrict (Ico 0 r)) := by
    have hae : T (r + m) =ᵐ[bern.prod (volume.restrict (Ico (1 - r) 1))]
        Prod.map (shift (m + 1)) (· + (r - 1)) := by
      filter_upwards [ae_snd_mem measurableSet_Ico] with x hx
      obtain ⟨w, s⟩ := x
      simp only [mem_Ico] at hx
      have hs0 : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsr : ⌊s + r - 1⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfr : Int.fract (s + r - 1) = s + r - 1 :=
        Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsplit : s + (r + (m : ℝ)) = (s + r - 1) + ((m + 1 : ℤ) : ℝ) := by push_cast; ring
      simp only [T, Prod.map]
      rw [hs0, hsplit, Int.floor_add_intCast, hsr, Int.fract_add_intCast, hfr]
      simp only [zero_add, sub_zero, Int.cast_zero, add_zero]
      congr 1
      ring
    rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ (shift_measurable (m + 1))
      (measurable_add_const (r - 1)), bern_shift, vol_Ico_map]
    congr 3 <;> ring
  have hμ : μ0 = bern.prod (volume.restrict (Ico 0 (1 - r)))
      + bern.prod (volume.restrict (Ico (1 - r) 1)) := by
    unfold μ0; rw [hU, Measure.prod_add]
  have hμ' : μ0 = bern.prod (volume.restrict (Ico r 1)) + bern.prod (volume.restrict (Ico 0 r)) := by
    unfold μ0 U
    rw [← Measure.prod_add, add_comm, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico hr0 hr1.le]
  conv_lhs => rw [hμ]
  rw [Measure.map_add _ _ (T_measurable _), e1, e2, ← hμ']

lemma T_mp (t : ℝ) : MeasurePreserving (T t) μ0 μ0 := by
  have h := T_mp_aux (Int.fract t) ⌊t⌋ (Int.fract_nonneg t) (Int.fract_lt_one t)
  rwa [Int.fract_add_floor] at h


lemma T_one (x : Ω × ℝ) : T 1 x = (shift 1 x.1, x.2) := by
  obtain ⟨w, s⟩ := x
  simp only [T, Int.floor_add_one, Int.fract_add_one, Int.fract_add_floor]
  congr 2
  ring

lemma T_one_iter (i : ℕ) (x : Ω × ℝ) : (T 1)^[i] x = (shift i x.1, x.2) := by
  induction i with
  | zero => simp [shift_zero]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, T_one, shift_shift]
    congr 2
    push_cast
    ring

def Cyl (n : ℕ) (v : Fin n → Bool) : Set Ω := {w | ∀ i : Fin n, w ((i : ℕ) : ℤ) = v i}

lemma bern_cyl (n : ℕ) (v : Fin n → Bool) : bern (Cyl n v) = (2⁻¹) ^ n := by
  classical
  let emb : Fin n ↪ ℤ := ⟨fun i => ((i : ℕ) : ℤ), fun a b h => Fin.ext (by
    exact_mod_cast (show ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) from h))⟩
  let tt : ℤ → Set Bool := fun j => {b | ∀ i : Fin n, ((i : ℕ) : ℤ) = j → b = v i}
  have hC : Cyl n v = Set.pi (↑(Finset.univ.map emb)) tt := by
    ext w
    simp only [Cyl, mem_ofPred_eq, Set.mem_pi, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, tt]
    constructor
    · intro h i i' hi
      have : i' = i := Fin.ext (by
        exact_mod_cast (show ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) from hi))
      subst this
      exact h i'
    · intro h i
      exact h i i rfl
  have htt : ∀ i : Fin n, tt (emb i) = {v i} := by
    intro i
    ext b
    simp only [tt, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h; exact h i rfl
    · intro h i' hi'
      have : i' = i := Fin.ext (by
        exact_mod_cast (show ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) from hi'))
      subst this
      exact h
  rw [hC, bern, Measure.infinitePi_pi _ (fun j _ => (Set.toFinite (tt j)).measurableSet),
    Finset.prod_map]
  simp only [htt, coin_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

noncomputable def pp (x : Ω × ℝ) : Bool := x.1 0

lemma pp_measurable : Measurable pp := by
  unfold pp; fun_prop

lemma cell_eq (n : ℕ) (v : Fin n → Bool) :
    {x : Ω × ℝ | ∀ i : Fin n, pp ((T 1)^[(i : ℕ)] x) = v i} = Cyl n v ×ˢ univ := by
  ext x
  simp [pp, T_one_iter, shift, Cyl]

lemma joinEntropy_eq (n : ℕ) :
    OMA.S_mo_385568.joinEntropy μ0 (T 1) pp n = n * Real.log 2 := by
  unfold OMA.S_mo_385568.joinEntropy
  have h : ∀ v : Fin n → Bool,
      μ0.real {x : Ω × ℝ | ∀ i : Fin n, pp ((T 1)^[(i : ℕ)] x) = v i} = (2⁻¹ : ℝ) ^ n := by
    intro v
    rw [cell_eq, measureReal_def, μ0, Measure.prod_prod, bern_cyl, measure_univ, mul_one]
    simp
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_pow, Real.log_inv]
  push_cast
  have : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination ((n : ℝ) * Real.log 2) * this

lemma entropy_tendsto :
    Tendsto (fun n : ℕ => OMA.S_mo_385568.joinEntropy μ0 (T 1) pp n / n) atTop
      (𝓝 (Real.log 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [joinEntropy_eq]
  have : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

lemma fract_half (u : ℝ) : Int.fract (u + 1 / 2) < 1 / 2 ↔ ¬ (Int.fract u < 1 / 2) := by
  have hu : u + 1 / 2 = (Int.fract u + 1 / 2) + (⌊u⌋ : ℝ) := by
    rw [Int.fract]; ring
  rw [hu, Int.fract_add_intCast]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  by_cases hf : Int.fract u < 1 / 2
  · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor
    · intro h; linarith
    · intro h; exact absurd hf h
  · have e : Int.fract u + 1 / 2 = (Int.fract u - 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
    constructor
    · intro _; exact hf
    · intro _; linarith

lemma T_half (n : ℕ) (x : Ω × ℝ) :
    Int.fract (T ((n : ℝ) + 1 / 2) x).2 < 1 / 2 ↔ ¬ (Int.fract x.2 < 1 / 2) := by
  obtain ⟨w, s⟩ := x
  simp only [T]
  rw [Int.fract_add_intCast, Int.fract_fract]
  have : s + ((n : ℝ) + 1 / 2) = (s + 1 / 2) + (n : ℝ) := by ring
  rw [this, Int.fract_add_natCast]
  exact fract_half s

lemma not_mixing (ν : Measure (Ω × ℝ)) [IsProbabilityMeasure ν] :
    ¬ OMA.S_mo_385568.IsMixing ν T := by
  intro h
  let A : Set (Ω × ℝ) := {x | Int.fract x.2 < 1 / 2}
  have hA : MeasurableSet A := measurableSet_lt (measurable_snd.fract) measurable_const
  have hpre : ∀ n : ℕ, T ((n : ℝ) + 1 / 2) ⁻¹' A = Aᶜ := by
    intro n; ext x
    simp only [A, mem_preimage, mem_ofPred_eq, mem_compl_iff]
    exact T_half n x
  have hpre' : ∀ n : ℕ, T ((n : ℝ) + 1 / 2) ⁻¹' Aᶜ = A := by
    intro n; rw [Set.preimage_compl, hpre, compl_compl]
  have htend : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := (h A A hA hA).comp htend
  have h2 := (h Aᶜ Aᶜ hA.compl hA.compl).comp htend
  have e1 : (fun t => ν.real (A ∩ T t ⁻¹' A)) ∘ (fun n : ℕ => (n : ℝ) + 1 / 2) = fun _ => 0 := by
    funext n
    simp only [Function.comp, hpre n, inter_compl_self, measureReal_empty]
  have e2 : (fun t => ν.real (Aᶜ ∩ T t ⁻¹' Aᶜ)) ∘ (fun n : ℕ => (n : ℝ) + 1 / 2) = fun _ => 0 := by
    funext n
    simp only [Function.comp, hpre' n, compl_inter_self, measureReal_empty]
  rw [e1] at h1
  rw [e2] at h2
  have z1 := tendsto_nhds_unique tendsto_const_nhds h1
  have z2 := tendsto_nhds_unique tendsto_const_nhds h2
  have hsum : ν.real A + ν.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA]; simp
  have a1 : ν.real A = 0 := by
    have := mul_self_eq_zero.1 z1.symm
    exact this
  have a2 : ν.real Aᶜ = 0 := mul_self_eq_zero.1 z2.symm
  rw [a1, a2] at hsum
  norm_num at hsum

theorem final : ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : ℝ → X → X),
    IsProbabilityMeasure μ ∧ OMA.S_mo_385568.IsMPFlow μ T ∧
    (∃ p : X → Bool, Measurable p ∧
      Tendsto (fun n : ℕ => OMA.S_mo_385568.joinEntropy μ (T 1) p n / n) atTop
        (𝓝 (Real.log 2))) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → (∀ t, MeasurePreserving (T t) ν ν) →
      ¬ OMA.S_mo_385568.IsMixing ν T) ∧
    (∀ S : Set X, MeasurableSet S → (∀ t, T t ⁻¹' S = S) → μ S ≠ 0 →
      ¬ OMA.S_mo_385568.IsMixing ((μ S)⁻¹ • μ.restrict S) T) := by
  refine ⟨Ω × ℝ, inferInstance, μ0, T, μ0_prob, ⟨T_zero, T_add, T_mp⟩,
    ⟨pp, pp_measurable, entropy_tendsto⟩, ?_, ?_⟩
  · intro ν hν _
    exact not_mixing ν
  · intro S _ _ hS0
    have : IsProbabilityMeasure ((μ0 S)⁻¹ • μ0.restrict S) := by
      constructor
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hS0 (measure_ne_top μ0 S)]
    exact not_mixing _

end OMA.W3045

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_385568.main := OMA.W3045.final
