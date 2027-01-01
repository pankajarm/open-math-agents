import OMAStatements.S_arxiv_2211_02778_c2
import Mathlib

namespace OMAProof.S_arxiv_2211_02778_c2

open OMA.S_arxiv_2211_02778_c2
open MeasureTheory

theorem sum_low {d : ℕ} (g : Fin d → ℝ) (hg : Monotone g) (S : Finset (Fin d)) :
    (∑ i : Fin d, if i.val < S.card then g i else 0) ≤ ∑ i ∈ S, g i := by
  classical
  rw [← Finset.sum_filter]
  set A := Finset.univ.filter fun i : Fin d => i.val < S.card with hA
  have hSd : S.card ≤ d := by simpa using Finset.card_le_univ S
  have hc : A.card = S.card := by
    have : A = (Finset.univ : Finset (Fin S.card)).map (Fin.castLEEmb hSd) := by
      ext i
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h; exact ⟨⟨i.val, h⟩, by ext; simp⟩
      · rintro ⟨a, rfl⟩; simp
    rw [this]; simp
  have h1 := (Finset.sum_inter_add_sum_sdiff A S g)
  have h2 := (Finset.sum_inter_add_sum_sdiff S A g)
  rw [Finset.inter_comm] at h2
  have hcc : (A \ S).card = (S \ A).card := Finset.card_sdiff_comm hc
  have key : ∑ i ∈ A \ S, g i ≤ ∑ i ∈ S \ A, g i := by
    by_cases hd : S.card < d
    · have a1 := Finset.sum_le_card_nsmul (A \ S) g (g ⟨S.card, hd⟩) (by
        intro i hi
        have : i.val < S.card := by simpa [hA] using (Finset.mem_sdiff.1 hi).1
        exact hg (le_of_lt (by exact this)))
      have a2 := Finset.card_nsmul_le_sum (S \ A) g (g ⟨S.card, hd⟩) (by
        intro i hi
        have : ¬ i.val < S.card := by simpa [hA] using (Finset.mem_sdiff.1 hi).2
        exact hg (by simpa [Fin.le_def] using this))
      rw [hcc] at a1; exact a1.trans a2
    · have : S \ A = ∅ := by
        ext i; simp [hA]; intro _; omega
      have h3 : A \ S = ∅ := by rw [← Finset.card_eq_zero, hcc, this]; rfl
      rw [this, h3]
  linarith

theorem khat_spec {d : ℕ} (c lam : ℝ) (P : Fin d → ℝ) :
    Khat c lam P ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P (Khat c lam P) := by
  have hne : {K | K ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P K}.Nonempty := by
    obtain ⟨K, hK, h⟩ := Finset.exists_max_image (Finset.range (d+1)) (score c lam P) ⟨0, by simp⟩
    exact ⟨K, by simpa [Nat.lt_succ_iff] using hK, fun K' h' => h K' (by simpa [Nat.lt_succ_iff] using h')⟩
  exact Nat.sInf_mem hne

/-- posterior gain of a decision vector -/
noncomputable def gain {d : ℕ} (c lam : ℝ) (P : Fin d → ℝ) (t : Fin d → Bool) : ℝ :=
  rej t * c - (c + lam / max (rej t : ℝ) 1) * ∑ j ∈ Finset.univ.filter (fun j => t j = true), P j

theorem gain_le {d : ℕ} (c lam : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ lam) (P : Fin d → ℝ) (t : Fin d → Bool) :
    gain c lam P t ≤ score c lam P (Khat c lam P) := by
  classical
  refine le_trans ?_ ((khat_spec c lam P).2 (rej t) (by simpa [rej] using Finset.card_le_univ (Finset.univ.filter fun j => t j = true)))
  unfold gain score
  have h := sum_low (P ∘ Tuple.sort P) (Tuple.monotone_sort P)
    ((Finset.univ.filter fun j => t j = true).map (Tuple.sort P).symm.toEmbedding)
  rw [Finset.card_map, Finset.sum_map] at h
  simp only [Function.comp, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
  have hpos : 0 ≤ c + lam / max (rej t : ℝ) 1 := by positivity
  have := mul_le_mul_of_nonneg_left h hpos
  unfold rej at *
  linarith

theorem card_lt {d K : ℕ} (h : K ≤ d) : (Finset.univ.filter fun i : Fin d => i.val < K).card = K := by
  have : (Finset.univ.filter fun i : Fin d => i.val < K) = (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, by ext; simp⟩
    · rintro ⟨a, rfl⟩; simp
  rw [this]; simp

theorem gain_eq {d : ℕ} (c lam : ℝ) (P : Fin d → ℝ) (K : ℕ) (hK : K ≤ d) :
    gain c lam P (fun j => decide (((Tuple.sort P).symm j).val < K)) = score c lam P K := by
  classical
  have e : (Finset.univ.filter fun j => decide (((Tuple.sort P).symm j).val < K) = true)
      = (Finset.univ.filter fun i : Fin d => i.val < K).map (Tuple.sort P).toEmbedding := by
    ext j
    simp [Finset.mem_map_equiv]
  have hr : rej (fun j => decide (((Tuple.sort P).symm j).val < K)) = K := by
    unfold rej; rw [e, Finset.card_map, card_lt hK]
  unfold gain score
  rw [hr, e, Finset.sum_map, Finset.sum_filter]
  rfl

theorem meas_sort {d : ℕ} (σ : Equiv.Perm (Fin d)) : MeasurableSet {P : Fin d → ℝ | Tuple.sort P = σ} := by
  have : {P : Fin d → ℝ | Tuple.sort P = σ} = {P | (∀ i j, i ≤ j → P (σ i) ≤ P (σ j)) ∧
      ∀ i j, i < j → P (σ i) = P (σ j) → σ i < σ j} := by
    ext P
    change Tuple.sort P = σ ↔ _
    rw [eq_comm, Tuple.eq_sort_iff]; rfl
  rw [this]
  have hm : ∀ i : Fin d, Measurable fun P : Fin d → ℝ => P i := fun i => measurable_pi_apply i
  have e : {P : Fin d → ℝ | (∀ i j, i ≤ j → P (σ i) ≤ P (σ j)) ∧ ∀ i j, i < j → P (σ i) = P (σ j) → σ i < σ j} =
      (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {P : Fin d → ℝ | P (σ i) ≤ P (σ j)}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i < j), ⋂ (_ : ¬ σ i < σ j), {P : Fin d → ℝ | P (σ i) = P (σ j)}ᶜ) := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => not_imp_not.symm)
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm _) (hm _)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (measurableSet_eq_fun (hm (σ i)) (hm (σ j))).compl

theorem meas_score {d : ℕ} (c lam : ℝ) (K : ℕ) : Measurable fun P : Fin d → ℝ => score c lam P K := by
  unfold score
  refine measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_))
  by_cases h : i.val < K
  · simp only [h, if_true]
    have : (fun P : Fin d → ℝ => P (Tuple.sort P i)) =
        fun P => ∑ σ : Equiv.Perm (Fin d), if Tuple.sort P = σ then P (σ i) else 0 := by
      funext P; simp
    rw [this]
    exact Finset.measurable_sum _ fun σ _ => Measurable.ite (meas_sort σ) (measurable_pi_apply _) measurable_const
  · simp only [h, if_false]; exact measurable_const

theorem meas_khat {d : ℕ} (c lam : ℝ) : Measurable (Khat c lam : (Fin d → ℝ) → ℕ) := by
  refine measurable_to_countable' fun K => ?_
  have hopt : ∀ K, MeasurableSet {P : Fin d → ℝ | K ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P K} := by
    intro K
    have e : {P : Fin d → ℝ | K ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P K} =
        {_P : Fin d → ℝ | K ≤ d} ∩ ⋂ K', ⋂ (_ : K' ≤ d), {P : Fin d → ℝ | score c lam P K' ≤ score c lam P K} := by
      ext P
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    exact MeasurableSet.iInter fun K' => MeasurableSet.iInter fun _ => measurableSet_le (meas_score c lam K') (meas_score c lam K)
  have : (Khat c lam : (Fin d → ℝ) → ℕ) ⁻¹' {K} =
      {P : Fin d → ℝ | K ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P K} ∩
      ⋂ k, ⋂ (_ : k < K), {P : Fin d → ℝ | k ≤ d ∧ ∀ K' ≤ d, score c lam P K' ≤ score c lam P k}ᶜ := by
    ext P
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨khat_spec c lam P, fun k hk h => absurd (Nat.sInf_le h) (not_le.2 hk)⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm (Nat.sInf_le h1) ?_
      by_contra hlt
      exact h2 _ (not_le.1 hlt) (khat_spec c lam P)
  rw [this]
  exact (hopt K).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hopt k).compl)

theorem meas_lfdr {n d : ℕ} (Pr : Measure (Par d)) [IsProbabilityMeasure Pr] (Q : Measure (Dat n d))
    [IsProbabilityMeasure Q] : Measurable (lfdr Pr Q) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold lfdr Measure.real
  exact (ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)).ennreal_toReal

theorem meas_cpop {n d : ℕ} (Pr : Measure (Par d)) [IsProbabilityMeasure Pr] (Q : Measure (Dat n d))
    [IsProbabilityMeasure Q] (lam : ℝ) : Measurable (CPoP Pr Q lam) := by
  refine measurable_pi_lambda _ fun j => ?_
  have h : Measurable fun P : Fin d → ℝ => decide (((Tuple.sort P).symm j).val < Khat (nonNull Pr)⁻¹ lam P) := by
    refine measurable_to_bool ?_
    have : (fun P : Fin d → ℝ => decide (((Tuple.sort P).symm j).val < Khat (nonNull Pr)⁻¹ lam P)) ⁻¹' {true} =
        ⋃ σ : Equiv.Perm (Fin d), {P | Tuple.sort P = σ} ∩ Khat (nonNull Pr)⁻¹ lam ⁻¹' {k | (σ.symm j).val < k} := by
      ext P; simp
    rw [this]
    exact MeasurableSet.iUnion fun σ => (meas_sort σ).inter (meas_khat _ _ (MeasurableSet.of_discrete))
  exact h.comp (meas_lfdr Pr Q)

theorem meas_obs {n d : ℕ} : Measurable fun p : Par d × Dat n d => obs p.1 p.2 := by
  unfold obs; fun_prop

theorem rej_eq {d : ℕ} (t : Fin d → Bool) : (rej t : ℝ) = ∑ j, if t j = true then 1 else 0 := by
  simp [rej]

theorem meas_TD {d : ℕ} : Measurable fun q : (Fin d → Bool) × Par d => TD q.1 q.2 := by
  unfold TD
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
    (measurableSet_eq_fun (f := fun q : (Fin d → Bool) × Par d => q.2 j) (by fun_prop) measurable_const).compl

theorem meas_FD {d : ℕ} : Measurable fun q : (Fin d → Bool) × Par d => FD q.1 q.2 := by
  unfold FD
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact MeasurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
    (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem meas_FDP {d : ℕ} : Measurable fun q : (Fin d → Bool) × Par d => FDP q.1 q.2 := by
  unfold FDP
  refine meas_FD.div (Measurable.max ?_ measurable_const)
  exact (measurable_from_top (f := fun t : Fin d → Bool => (rej t : ℝ)) |>.mono (by
    intro s _; exact MeasurableSet.of_discrete) le_rfl).comp measurable_fst

theorem TD_bd {d : ℕ} (t : Fin d → Bool) (b : Par d) : 0 ≤ TD t b ∧ TD t b ≤ d := by
  constructor
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  · calc TD t b ≤ ∑ j : Fin d, (1:ℝ) := Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
      _ = d := by simp

theorem FD_bd {d : ℕ} (t : Fin d → Bool) (b : Par d) : 0 ≤ FD t b ∧ FD t b ≤ rej t := by
  constructor
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  · rw [rej_eq]
    exact Finset.sum_le_sum fun j _ => by by_cases h : t j = true <;> by_cases h' : b j = 0 <;> simp [h, h']

theorem FDP_bd {d : ℕ} (t : Fin d → Bool) (b : Par d) : 0 ≤ FDP t b ∧ FDP t b ≤ 1 := by
  have h := FD_bd t b
  have hm : (0:ℝ) < max (rej t : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact ⟨div_nonneg h.1 hm.le, (div_le_one hm).2 (h.2.trans (le_max_left _ _))⟩

theorem int_bd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h x).1]; exact (h x).2)

theorem post_gain {d : ℕ} (ν : Measure (Par d)) [IsProbabilityMeasure ν] (c lam : ℝ) (t : Fin d → Bool) :
    ∫ b, (c * TD t b - lam * FDP t b) ∂ν = gain c lam (fun j => ν.real {b | b j = 0}) t := by
  have hmt : Measurable fun b : Par d => TD t b := meas_TD.comp (measurable_const.prodMk measurable_id)
  have hmf : Measurable fun b : Par d => FDP t b := meas_FDP.comp (measurable_const.prodMk measurable_id)
  have hms : ∀ j, MeasurableSet {b : Par d | b j = 0} := fun j =>
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  rw [integral_sub ((int_bd ν _ hmt d (TD_bd t)).const_mul c) ((int_bd ν _ hmf 1 (FDP_bd t)).const_mul lam),
    integral_const_mul, integral_const_mul]
  have hFD : ∫ b, FD t b ∂ν = ∑ j ∈ Finset.univ.filter (fun j => t j = true), ν.real {b | b j = 0} := by
    unfold FD
    have : ∀ b : Par d, (∑ j, if t j = true ∧ b j = 0 then (1:ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j => t j = true), Set.indicator {b : Par d | b j = 0} (fun _ => (1:ℝ)) b := by
      intro b
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : t j = true <;> by_cases h' : b j = 0 <;> simp [h, h']
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => (integrable_const _).indicator (hms j)]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator (hms j)]; simp
  have hTD : ∀ b, TD t b = rej t - FD t b := by
    intro b
    rw [rej_eq, TD, FD, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : t j = true <;> by_cases h' : b j = 0 <;> simp [h, h']
  have hmfd : Measurable fun b : Par d => FD t b := meas_FD.comp (measurable_const.prodMk measurable_id)
  have h1 : ∫ b, TD t b ∂ν = rej t - ∫ b, FD t b ∂ν := by
    simp_rw [hTD]
    rw [integral_sub (integrable_const _) (int_bd ν _ hmfd _ (FD_bd t))]; simp
  have h2 : ∫ b, FDP t b ∂ν = (∫ b, FD t b ∂ν) / max (rej t : ℝ) 1 := by
    unfold FDP; rw [integral_div]
  rw [h1, h2, hFD]; unfold gain; ring

/-- the utility of a seedless test is the mean posterior gain -/
theorem util_eq {n d : ℕ} (Pr : Measure (Par d)) [IsProbabilityMeasure Pr] (Q : Measure (Dat n d))
    [IsProbabilityMeasure Q] (c lam : ℝ) (S : Dat n d → Fin d → Bool) (hS : Measurable S) :
    (∫ p, (c * TD (S (obs p.1 p.2)) p.1 - lam * FDP (S (obs p.1 p.2)) p.1) ∂(Pr.prod Q)) =
      ∫ z, gain c lam (lfdr Pr Q z) (S z) ∂((Pr.prod Q).map fun p => obs p.1 p.2) := by
  have hm : Measurable fun q : Dat n d × Par d => c * TD (S q.1) q.2 - lam * FDP (S q.1) q.2 :=
    ((meas_TD.comp ((hS.comp measurable_fst).prodMk measurable_snd)).const_mul c).sub
      ((meas_FDP.comp ((hS.comp measurable_fst).prodMk measurable_snd)).const_mul lam)
  have hcomp := ProbabilityTheory.compProd_map_condDistrib (X := fun p : Par d × Dat n d => obs p.1 p.2)
    (Y := fun p : Par d × Dat n d => p.1) (μ := Pr.prod Q) (mβ := inferInstance) measurable_fst.aemeasurable
  have hpm : IsProbabilityMeasure ((Pr.prod Q).map fun p => obs p.1 p.2) :=
    Measure.isProbabilityMeasure_map meas_obs.aemeasurable
  have hbd : ∀ (μ : Measure (Dat n d × Par d)) [IsFiniteMeasure μ],
      Integrable (fun q : Dat n d × Par d => c * TD (S q.1) q.2 - lam * FDP (S q.1) q.2) μ := by
    intro μ _
    exact ((int_bd μ _ (meas_TD.comp ((hS.comp measurable_fst).prodMk measurable_snd)) d fun _ => TD_bd _ _).const_mul c).sub
      ((int_bd μ _ (meas_FDP.comp ((hS.comp measurable_fst).prodMk measurable_snd)) 1 fun _ => FDP_bd _ _).const_mul lam)
  have h1 : (∫ p, (c * TD (S (obs p.1 p.2)) p.1 - lam * FDP (S (obs p.1 p.2)) p.1) ∂(Pr.prod Q)) =
      ∫ q, (c * TD (S q.1) q.2 - lam * FDP (S q.1) q.2) ∂((Pr.prod Q).map fun p => (obs p.1 p.2, p.1)) := by
    rw [integral_map (meas_obs.prodMk measurable_fst).aemeasurable hm.aestronglyMeasurable]
  rw [h1, ← hcomp, Measure.integral_compProd (hbd _)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact post_gain _ c lam (S z)

theorem gain_abs {d : ℕ} (c lam : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ lam) (P : Fin d → ℝ) (hP : ∀ j, 0 ≤ P j ∧ P j ≤ 1)
    (t : Fin d → Bool) : |gain c lam P t| ≤ d * c + (c + lam) * d := by
  have hr : (rej t : ℝ) ≤ d := by
    exact_mod_cast (by simpa [rej] using Finset.card_le_univ (Finset.univ.filter fun j => t j = true))
  have h0 : (0:ℝ) ≤ rej t := by positivity
  have s0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => t j = true), P j := Finset.sum_nonneg fun j _ => (hP j).1
  have s1 : ∑ j ∈ Finset.univ.filter (fun j => t j = true), P j ≤ d := by
    refine le_trans (Finset.sum_le_sum fun j _ => (hP j).2) ?_
    simpa [rej] using hr
  have l0 : 0 ≤ lam / max (rej t : ℝ) 1 := by positivity
  have l1 : lam / max (rej t : ℝ) 1 ≤ lam := div_le_self hl (le_max_right _ _)
  have a1 : (rej t : ℝ) * c ≤ d * c := mul_le_mul_of_nonneg_right hr hc
  have a2 : (c + lam / max (rej t : ℝ) 1) * ∑ j ∈ Finset.univ.filter (fun j => t j = true), P j ≤ (c + lam) * d :=
    mul_le_mul (by linarith) s1 s0 (by linarith)
  have a3 : 0 ≤ (c + lam / max (rej t : ℝ) 1) * ∑ j ∈ Finset.univ.filter (fun j => t j = true), P j :=
    mul_nonneg (by linarith) s0
  have a4 : 0 ≤ (rej t : ℝ) * c := mul_nonneg h0 hc
  unfold gain
  rw [abs_le]; constructor <;> linarith

theorem meas_gain0 {d : ℕ} (c lam : ℝ) (t : Fin d → Bool) : Measurable fun P : Fin d → ℝ => gain c lam P t := by
  unfold gain
  exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))

theorem meas_gain {n d : ℕ} (Pr : Measure (Par d)) [IsProbabilityMeasure Pr] (Q : Measure (Dat n d))
    [IsProbabilityMeasure Q] (c lam : ℝ) (S : Dat n d → Fin d → Bool) (hS : Measurable S) :
    Measurable fun z => gain c lam (lfdr Pr Q z) (S z) := by
  have hL := meas_lfdr Pr Q
  generalize lfdr Pr Q = L at hL ⊢
  have e : (fun z => gain c lam (L z) (S z)) =
      fun z => ∑ t : Fin d → Bool, Set.indicator (S ⁻¹' {t}) (fun z => gain c lam (L z) t) z := by
    funext z
    rw [Finset.sum_eq_single (S z)]
    · simp
    · intro t _ h; exact Set.indicator_of_notMem (fun h' => h h'.symm) _
    · simp
  rw [e]
  exact Finset.measurable_sum _ fun t _ => ((meas_gain0 c lam t).comp hL).indicator (hS (MeasurableSet.singleton t))

theorem util_le {n d : ℕ} (Pr : Measure (Par d)) [IsProbabilityMeasure Pr] (Q : Measure (Dat n d))
    [IsProbabilityMeasure Q] (lam : ℝ) (hl : 0 ≤ lam) (S : Dat n d → Fin d → Bool) (hS : Measurable S) :
    (∫ p, ((nonNull Pr)⁻¹ * TD (S (obs p.1 p.2)) p.1 - lam * FDP (S (obs p.1 p.2)) p.1) ∂(Pr.prod Q)) ≤
      ∫ p, ((nonNull Pr)⁻¹ * TD (CPoP Pr Q lam (obs p.1 p.2)) p.1 - lam * FDP (CPoP Pr Q lam (obs p.1 p.2)) p.1)
        ∂(Pr.prod Q) := by
  have hN : 0 ≤ (nonNull Pr)⁻¹ := by
    refine inv_nonneg.2 (integral_nonneg fun b => Finset.sum_nonneg fun j _ => ?_)
    split_ifs <;> norm_num
  have hpm : IsProbabilityMeasure ((Pr.prod Q).map fun p => obs p.1 p.2) :=
    Measure.isProbabilityMeasure_map meas_obs.aemeasurable
  rw [util_eq Pr Q _ lam S hS, util_eq Pr Q _ lam _ (meas_cpop Pr Q lam)]
  have hi : ∀ S : Dat n d → Fin d → Bool, Measurable S → Integrable (fun z => gain (nonNull Pr)⁻¹ lam (lfdr Pr Q z) (S z))
      ((Pr.prod Q).map fun p => obs p.1 p.2) := fun S hS =>
    Integrable.of_bound (meas_gain Pr Q _ lam S hS).aestronglyMeasurable _ (.of_forall fun z =>
      gain_abs _ lam hN hl _ (fun j => ⟨measureReal_nonneg, measureReal_le_one⟩) _)
  refine integral_mono (hi S hS) (hi _ (meas_cpop Pr Q lam)) fun z => ?_
  refine (gain_le _ lam hN hl (lfdr Pr Q z) (S z)).trans (le_of_eq ?_)
  exact (gain_eq _ lam (lfdr Pr Q z) _ (khat_spec _ lam _).1).symm

/-- rewriting an iterated integral with a seed -/
theorem swap {n d : ℕ} {U : Type} [MeasurableSpace U] (Pr : Measure (Par d)) [IsProbabilityMeasure Pr]
    (Q : Measure (Dat n d)) [IsProbabilityMeasure Q] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (f : Par d → Dat n d × U → ℝ) (hf : Measurable fun q : Par d × (Dat n d × U) => f q.1 q.2) (C : ℝ)
    (hb : ∀ b p, 0 ≤ f b p ∧ f b p ≤ C) :
    ∫ b, ∫ p, f b p ∂(Q.prod ρ) ∂Pr = ∫ u, ∫ q, f q.1 (q.2, u) ∂(Pr.prod Q) ∂ρ := by
  have hi : Integrable (fun q : Par d × (Dat n d × U) => f q.1 q.2) (Pr.prod (Q.prod ρ)) :=
    int_bd _ _ hf C fun _ => hb _ _
  rw [← integral_prod _ hi]
  have hmp := measurePreserving_prodAssoc Pr Q ρ
  rw [← hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding, integral_prod_symm]
  · rfl
  · exact hmp.integrable_comp_of_integrable hi

theorem util_split {n d : ℕ} {U : Type} [MeasurableSpace U] (Pr : Measure (Par d)) [IsProbabilityMeasure Pr]
    (Q : Measure (Dat n d)) [IsProbabilityMeasure Q] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (lam : ℝ) (T : Dat n d × U → Fin d → Bool) (hT : Measurable T) :
    mTPR Pr Q ρ T - lam * BFDR Pr Q ρ T = ∫ u, ∫ p, ((nonNull Pr)⁻¹ * TD (T (obs p.1 p.2, u)) p.1 -
      lam * FDP (T (obs p.1 p.2, u)) p.1) ∂(Pr.prod Q) ∂ρ ∧
    Integrable (fun u => ∫ p, ((nonNull Pr)⁻¹ * TD (T (obs p.1 p.2, u)) p.1 -
      lam * FDP (T (obs p.1 p.2, u)) p.1) ∂(Pr.prod Q)) ρ := by
  have hm1 : Measurable fun q : Par d × (Dat n d × U) => (T (obs q.1 q.2.1, q.2.2), q.1) :=
    (hT.comp ((meas_obs.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))).prodMk measurable_fst
  have hm2 : Measurable fun q : U × (Par d × Dat n d) => (T (obs q.2.1 q.2.2, q.1), q.2.1) :=
    (hT.comp ((meas_obs.comp measurable_snd).prodMk measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
  have i1 := int_bd (ρ.prod (Pr.prod Q)) _ (meas_TD.comp hm2) d fun _ => TD_bd _ _
  have i2 := int_bd (ρ.prod (Pr.prod Q)) _ (meas_FDP.comp hm2) 1 fun _ => FDP_bd _ _
  have s1 := swap Pr Q ρ (fun b p => TD (T (obs b p.1, p.2)) b) (meas_TD.comp hm1) d fun _ _ => TD_bd _ _
  have s2 := swap Pr Q ρ (fun b p => FDP (T (obs b p.1, p.2)) b) (meas_FDP.comp hm1) 1 fun _ _ => FDP_bd _ _
  have hu : ∀ u : U, ∫ p, ((nonNull Pr)⁻¹ * TD (T (obs p.1 p.2, u)) p.1 - lam * FDP (T (obs p.1 p.2, u)) p.1) ∂(Pr.prod Q)
      = (nonNull Pr)⁻¹ * (∫ p, TD (T (obs p.1 p.2, u)) p.1 ∂(Pr.prod Q)) -
        lam * ∫ p, FDP (T (obs p.1 p.2, u)) p.1 ∂(Pr.prod Q) := by
    intro u
    have hmu : Measurable fun p : Par d × Dat n d => (T (obs p.1 p.2, u), p.1) := hm2.comp (measurable_const.prodMk measurable_id)
    have a1 : Integrable (fun p : Par d × Dat n d => TD (T (obs p.1 p.2, u)) p.1) (Pr.prod Q) :=
      int_bd _ _ (meas_TD.comp hmu) d fun _ => TD_bd _ _
    have a2 : Integrable (fun p : Par d × Dat n d => FDP (T (obs p.1 p.2, u)) p.1) (Pr.prod Q) :=
      int_bd _ _ (meas_FDP.comp hmu) 1 fun _ => FDP_bd _ _
    rw [integral_sub (a1.const_mul _) (a2.const_mul _), integral_const_mul, integral_const_mul]
  have j1 := i1.integral_prod_left.const_mul (nonNull Pr)⁻¹
  have j2 := i2.integral_prod_left.const_mul lam
  constructor
  · simp_rw [hu]
    refine Eq.trans ?_ (integral_sub j1 j2).symm
    rw [integral_const_mul, integral_const_mul]
    unfold mTPR BFDR FDR
    rw [s1, s2, div_eq_inv_mul]; rfl
  · simp_rw [hu]; exact j1.sub j2


theorem aux : type_of% @OMA.S_arxiv_2211_02778_c2.main := by
  intro n d Pr _ Q _ lam hl
  refine ⟨meas_cpop Pr Q lam, ?_⟩
  intro U _ ρ _ T hT α
  have hbi : Integrable (FDR Q ρ T) Pr := by
    have hm1 : Measurable fun q : Par d × (Dat n d × U) => (T (obs q.1 q.2.1, q.2.2), q.1) :=
      (hT.comp ((meas_obs.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))).prodMk measurable_fst
    exact (int_bd (Pr.prod (Q.prod ρ)) _ (meas_FDP.comp hm1) 1 fun _ => FDP_bd _ _).integral_prod_left
  constructor
  · intro h
    have := integral_mono hbi (integrable_const α) h
    simpa [BFDR] using this
  · intro h
    have hC : Measurable fun p : Dat n d × U => CPoP Pr Q lam p.1 := (meas_cpop Pr Q lam).comp measurable_fst
    obtain ⟨e1, k1⟩ := util_split Pr Q ρ lam T hT
    obtain ⟨e2, k2⟩ := util_split Pr Q ρ lam _ hC
    have hle := integral_mono k1 k2 fun u => util_le Pr Q lam hl (fun z => T (z, u)) (hT.comp (measurable_id.prodMk measurable_const))
    rw [← e1, ← e2] at hle
    have := mul_le_mul_of_nonneg_left h hl
    linarith

end OMAProof.S_arxiv_2211_02778_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778_c2.main := OMAProof.S_arxiv_2211_02778_c2.aux
