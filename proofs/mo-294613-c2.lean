import OMAStatements.S_mo_294613_c2
import Mathlib

namespace P294613

open IsDedekindDomain NumberField OMA.S_mo_294613_c2 Filter Topology

/-! ### products of series -/

lemma pi_fin (n : ℕ) : ∀ u : Fin n → ℕ → ℂ, (∀ j, Summable fun m => ‖u j m‖) →
    (Summable fun e : Fin n → ℕ => ‖∏ j, u j (e j)‖) ∧ ∑' e : Fin n → ℕ, ∏ j, u j (e j) = ∏ j, ∑' m, u j m := by
  induction n with
  | zero => intro u _; exact ⟨Summable.of_finite, by simp⟩
  | succ n ih =>
    intro u hu
    obtain ⟨h1, h2⟩ := ih (fun j => u j.succ) fun j => hu _
    have e1 : ∀ x : ℕ × (Fin n → ℕ), ∏ j, u j (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ) x j) =
        u 0 x.1 * ∏ j : Fin n, u j.succ (x.2 j) := by
      intro x; simp [Fin.consEquiv, Fin.prod_univ_succ]
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff]
      refine ((hu 0).mul_norm h1).congr fun x => ?_
      rw [Function.comp, e1]
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).tsum_eq, tsum_congr e1, Fin.prod_univ_succ, ← h2,
        tsum_mul_tsum_of_summable_norm (hu 0) h1]

lemma pi_type {ι : Type} [Fintype ι] (u : ι → ℕ → ℂ) (hu : ∀ j, Summable fun m => ‖u j m‖) :
    (Summable fun e : ι → ℕ => ‖∏ j, u j (e j)‖) ∧ ∑' e : ι → ℕ, ∏ j, u j (e j) = ∏ j, ∑' m, u j m := by
  let σ := Fintype.equivFin ι
  obtain ⟨h1, h2⟩ := pi_fin _ (fun j => u (σ.symm j)) fun j => hu _
  let E : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := σ.arrowCongr (Equiv.refl ℕ)
  have e1 : ∀ e : ι → ℕ, ∏ j, u (σ.symm j) (E e j) = ∏ j, u j (e j) := by
    intro e
    rw [← σ.prod_comp]
    simp [E]
  constructor
  · rw [← E.summable_iff] at h1
    exact h1.congr fun e => by rw [Function.comp, e1]
  · rw [← E.tsum_eq, tsum_congr e1] at h2
    rw [h2, ← σ.symm.prod_comp]

lemma finsupp_T {ι : Type} (φ : ι → ℕ → ℂ) (h0 : ∀ p, φ p 0 = 1) (hφ : ∀ p, Summable fun m => ‖φ p m‖) (T : Finset ι) :
    (Summable fun e : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T} => ‖e.1.prod φ‖) ∧
      ∑' e : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T}, e.1.prod φ = ∏ p ∈ T, ∑' m, φ p m := by
  classical
  obtain ⟨h1, h2⟩ := pi_type (fun p : T => φ p) fun p => hφ p
  let E : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T} ≃ (T → ℕ) :=
    (Finsupp.restrictSupportEquiv (T : Set ι) ℕ).trans Finsupp.equivFunOnFinite
  have e1 : ∀ e, ∏ p : T, φ p (E e p) = e.1.prod φ := by
    intro e
    rw [Finsupp.prod_of_support_subset e.1 (by exact_mod_cast e.2) φ fun p _ => h0 p, ← Finset.prod_coe_sort T]
    rfl
  constructor
  · rw [← E.summable_iff] at h1
    exact h1.congr fun e => by rw [Function.comp, e1]
  · rw [← E.tsum_eq, tsum_congr e1] at h2
    rw [h2, Finset.prod_coe_sort T fun p => ∑' m, φ p m]

lemma euler {ι : Type} (φ : ι → ℕ → ℂ) (B : ι → ℝ) (h0 : ∀ p, φ p 0 = 1) (hφ : ∀ p, Summable fun m => ‖φ p m‖)
    (hB : ∀ p, ∑' m, ‖φ p m‖ ≤ 1 + B p) (hB0 : ∀ p, 0 ≤ B p) (hBs : Summable B) :
    (Summable fun e : ι →₀ ℕ => ‖e.prod φ‖) ∧ HasProd (fun p => ∑' m, φ p m) (∑' e : ι →₀ ℕ, e.prod φ) := by
  classical
  have hs : Summable fun e : ι →₀ ℕ => ‖e.prod φ‖ := by
    refine summable_of_sum_le (c := Real.exp (∑' p, B p)) (fun e => norm_nonneg _) fun U => ?_
    let T : Finset ι := U.biUnion fun e => e.support
    let φ' : ι → ℕ → ℂ := fun p m => (‖φ p m‖ : ℂ)
    have hφ' : ∀ p, Summable fun m => ‖φ' p m‖ := fun p => by simpa [φ'] using hφ p
    obtain ⟨h1, h2⟩ := finsupp_T φ' (fun p => by simp [φ', h0]) hφ' T
    have e1 : ∀ e : ι →₀ ℕ, e.prod φ' = ((‖e.prod φ‖ : ℝ) : ℂ) := by
      intro e; simp [Finsupp.prod, φ']
    have h1' : Summable fun e : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T} => ‖e.1.prod φ‖ :=
      h1.congr fun e => by rw [e1]; simp
    have h3 : ∑' e : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T}, ‖e.1.prod φ‖ = ∏ p ∈ T, ∑' m, ‖φ p m‖ := by
      have : ((∑' e : {e : ι →₀ ℕ // (e.support : Set ι) ⊆ T}, ‖e.1.prod φ‖ : ℝ) : ℂ) =
          ((∏ p ∈ T, ∑' m, ‖φ p m‖ : ℝ) : ℂ) := by
        push_cast
        rw [← h2]
        exact tsum_congr fun e => (e1 _).symm
      exact_mod_cast this
    have hU : ∀ e ∈ U, (e.support : Set ι) ⊆ T := fun e he => by
      exact_mod_cast Finset.subset_biUnion_of_mem (fun e : ι →₀ ℕ => e.support) he
    calc ∑ e ∈ U, ‖e.prod φ‖ = ∑ e ∈ U.subtype (fun e => (e.support : Set ι) ⊆ T), ‖e.1.prod φ‖ := by
          exact (Eq.trans (Finset.sum_subtype_eq_sum_filter (s := U) (p := fun e : ι →₀ ℕ => (e.support : Set ι) ⊆ T)
            (fun e => ‖e.prod φ‖)) (by rw [Finset.filter_true_of_mem hU])).symm
      _ ≤ ∏ p ∈ T, ∑' m, ‖φ p m‖ := by
          rw [← h3]; exact h1'.sum_le_tsum _ fun _ _ => norm_nonneg _
      _ ≤ ∏ p ∈ T, Real.exp (B p) := Finset.prod_le_prod (fun p _ => tsum_nonneg fun _ => norm_nonneg _)
          fun p _ => (hB p).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
      _ = Real.exp (∑ p ∈ T, B p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (hBs.sum_le_tsum _ fun p _ => hB0 p)
  refine ⟨hs, ?_⟩
  have h1 : ∀ T : Finset ι, ∏ p ∈ T, ∑' m, φ p m =
      ∑' e : ι →₀ ℕ, {e : ι →₀ ℕ | (e.support : Set ι) ⊆ T}.indicator (fun e => e.prod φ) e := by
    intro T
    rw [← (finsupp_T φ h0 hφ T).2, ← tsum_subtype]
    rfl
  change Tendsto (fun T : Finset ι => ∏ p ∈ T, ∑' m, φ p m) atTop _
  simp_rw [h1]
  refine tendsto_tsum_of_dominated_convergence hs (fun e => ?_) (Eventually.of_forall fun T e => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop e.support] with T hT
    rw [Set.indicator_of_mem]
    exact_mod_cast hT
  · exact Set.indicator_le_self' (f := fun e : ι →₀ ℕ => ‖e.prod φ‖) (fun _ _ => norm_nonneg _) e |>.trans' (by
      rw [← norm_indicator_eq_indicator_norm])

/-! ### the local factor -/

lemma geom (n : ℕ) (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ < 1) :
    (Summable fun e : Fin n → ℕ => ‖∏ j, u j ^ e j‖) ∧ ∑' e : Fin n → ℕ, ∏ j, u j ^ e j = ∏ j, (1 - u j)⁻¹ := by
  have := pi_fin n (fun j m => u j ^ m) fun j => by
    simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) (hu j)
  refine ⟨this.1, this.2.trans ?_⟩
  exact Finset.prod_congr rfl fun j _ => tsum_geometric_of_norm_lt_one (hu j)

lemma hom_fib {n : ℕ} (a : Fin n → ℂ) (x : ℂ) (m : ℕ) :
    hom a m * x ^ m = ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ∏ j, (a j * x) ^ e j := by
  rw [hom, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at he
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he]

lemma fib_sum {n : ℕ} {R : Type} [AddCommMonoid R] [TopologicalSpace R] [T2Space R] (f : (Fin n → ℕ) → R) (m : ℕ) :
    ∑' e : {e : Fin n → ℕ // ∑ j, e j = m}, f e = ∑ e ∈ Finset.Nat.antidiagonalTuple n m, f e := by
  have : ∑' e : {e : Fin n → ℕ // e ∈ Finset.Nat.antidiagonalTuple n m}, f e = _ := Finset.tsum_subtype _ f
  rw [← this]
  exact (Equiv.subtypeEquivRight fun e => by rw [Finset.Nat.mem_antidiagonalTuple]).tsum_eq
    (fun e : {e : Fin n → ℕ // e ∈ Finset.Nat.antidiagonalTuple n m} => f e)

lemma loc {n : ℕ} (a : Fin n → ℂ) (x : ℂ) (t : ℝ) (ht : t ≤ 1 / 2) (ht0 : 0 ≤ t) (ha : ∀ j, ‖a j * x‖ ≤ t) :
    (Summable fun m => ‖hom a m * x ^ m‖) ∧ ∑' m, hom a m * x ^ m = ∏ j, (1 - a j * x)⁻¹ ∧
      ∑' m, ‖hom a m * x ^ m‖ ≤ 1 + 2 * n * Real.exp n * t := by
  have hlt : ∀ j, ‖a j * x‖ < 1 := fun j => (ha j).trans_lt (by linarith)
  obtain ⟨h1, h2⟩ := geom n (fun j => a j * x) hlt
  let E := Equiv.sigmaFiberEquiv fun e : Fin n → ℕ => ∑ j, e j
  have s1 := E.summable_iff.2 h1
  have s2 := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).1 s1
  have e1 : ∀ m, ∑' e : {e : Fin n → ℕ // ∑ j, e j = m}, ‖∏ j, (a j * x) ^ e.1 j‖ =
      ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ‖∏ j, (a j * x) ^ e j‖ := fib_sum (fun e => ‖∏ j, (a j * x) ^ e j‖)
  have s3 : Summable fun m => ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ‖∏ j, (a j * x) ^ e j‖ :=
    s2.2.congr fun m => e1 m
  have b1 : ∀ m, ‖hom a m * x ^ m‖ ≤ ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ‖∏ j, (a j * x) ^ e j‖ := fun m => by
    rw [hom_fib]; exact norm_sum_le _ _
  have s4 : Summable fun m => ‖hom a m * x ^ m‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b1 s3
  refine ⟨s4, ?_, ?_⟩
  · rw [← h2, ← E.tsum_eq, Summable.tsum_sigma (f := fun c => ∏ j, (a j * x) ^ (E c) j) (by
      have := s1.of_norm; exact this)]
    exact tsum_congr fun m => (hom_fib a x m).trans (fib_sum (fun e => ∏ j, (a j * x) ^ e j) m).symm
  · have h3 : ∑' m, ∑ e ∈ Finset.Nat.antidiagonalTuple n m, ‖∏ j, (a j * x) ^ e j‖ = ∏ j, (1 - ‖a j * x‖)⁻¹ := by
      rw [← tsum_congr e1]
      refine (Summable.tsum_sigma (f := fun c => ‖∏ j, (a j * x) ^ (E c) j‖) s1).symm.trans ?_
      rw [E.tsum_eq fun e => ‖∏ j, (a j * x) ^ e j‖]
      have := (geom n (fun j => (‖a j * x‖ : ℂ)) fun j => by rw [Complex.norm_real, norm_norm]; exact hlt j).2
      have h5 : ((∑' e : Fin n → ℕ, ‖∏ j, (a j * x) ^ e j‖ : ℝ) : ℂ) = ((∏ j, (1 - ‖a j * x‖)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [← this]
        exact tsum_congr fun e => by simp
      exact_mod_cast h5
    calc ∑' m, ‖hom a m * x ^ m‖ ≤ ∏ j, (1 - ‖a j * x‖)⁻¹ := h3 ▸ s4.tsum_le_tsum b1 s3
      _ ≤ ∏ _j : Fin n, Real.exp (2 * t) := by
        refine Finset.prod_le_prod (fun j _ => inv_nonneg.2 (by linarith [hlt j])) fun j _ => ?_
        have hj := ha j
        have h6 : (1 - ‖a j * x‖)⁻¹ ≤ 2 * t + 1 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith [norm_nonneg (a j * x)]
        exact h6.trans (Real.add_one_le_exp _)
      _ = Real.exp (n * (2 * t)) := by rw [Finset.prod_const, ← Real.exp_nat_mul]; simp
      _ ≤ _ := by
        set y := (n : ℝ) * (2 * t) with hy
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have hy0 : 0 ≤ y := by positivity
        have hyn : y ≤ n := by rw [hy]; nlinarith
        have h7 : Real.exp y ≤ 1 + y * Real.exp y := by
          have := Real.add_one_le_exp (-y)
          have h8 := mul_le_mul_of_nonneg_right this (Real.exp_pos y).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h8
          linarith
        have h9 : y * Real.exp y ≤ y * Real.exp n := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hyn) hy0
        calc _ ≤ 1 + y * Real.exp n := by linarith
          _ = _ := by rw [hy]; ring

/-! ### ideals -/

variable {F : Type} [Field F] [NumberField F]

noncomputable def idl (e : Pr F →₀ ℕ) : Ideal (𝓞 F) := e.prod fun p m => p.asIdeal ^ m

lemma idl_ne (e : Pr F →₀ ℕ) : idl e ≠ ⊥ := by
  rw [idl, Finsupp.prod, ← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun p _ => pow_ne_zero _ p.ne_bot

lemma idl_eq (e : Pr F →₀ ℕ) : idl e = ((Finsupp.toMultiset e).map fun p => p.asIdeal).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, idl, Finsupp.prod_mapDomain_index] <;> simp [pow_add]

lemma asIdeal_inj : Function.Injective fun p : Pr F => p.asIdeal := fun _ _ h => HeightOneSpectrum.ext h

lemma expo_idl (e : Pr F →₀ ℕ) (p : Pr F) : expo p (idl e) = e p := by
  classical
  rw [expo, idl_eq, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime]
  · rw [Multiset.count_map_eq_count' (fun p : Pr F => p.asIdeal) _ asIdeal_inj, Finsupp.count_toMultiset]
  · intro q hq
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hq
    exact p.prime

lemma idl_surj (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : ∃ e, idl e = I := by
  classical
  have key : ∀ m : Multiset (Ideal (𝓞 F)), (∀ q ∈ m, Prime q) → ∃ M : Multiset (Pr F), M.map (fun p => p.asIdeal) = m := by
    intro m
    induction m using Multiset.induction with
    | empty => intro _; exact ⟨0, rfl⟩
    | cons a m ih =>
      intro h
      obtain ⟨M, hM⟩ := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
      have ha := h a (Multiset.mem_cons_self a m)
      exact ⟨⟨a, Ideal.isPrime_of_prime ha, ha.ne_zero⟩ ::ₘ M, by rw [Multiset.map_cons, hM]⟩
  obtain ⟨M, hM⟩ := key (UniqueFactorizationMonoid.normalizedFactors I) fun q hq =>
    UniqueFactorizationMonoid.prime_of_normalized_factor q hq
  refine ⟨Multiset.toFinsupp M, ?_⟩
  rw [idl_eq, Multiset.toFinsupp_toMultiset, hM]
  exact associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI)

noncomputable def idlEquiv : (Pr F →₀ ℕ) ≃ {I : Ideal (𝓞 F) // I ≠ ⊥} :=
  Equiv.ofBijective (fun e => ⟨idl e, idl_ne e⟩) ⟨fun e e' h => by
    ext p
    have : idl e = idl e' := congrArg Subtype.val h
    rw [← expo_idl, this, expo_idl], fun I => by
    obtain ⟨e, he⟩ := idl_surj I.1 I.2
    exact ⟨e, Subtype.ext he⟩⟩

lemma hom_zero {n : ℕ} (a : Fin n → ℂ) : hom a 0 = 1 := by
  simp [hom, Finset.Nat.antidiagonalTuple_zero_right]

lemma coeff_idl {n : ℕ} (α : Fin n → Pr F → ℂ) (e : Pr F →₀ ℕ) :
    coeff α (idl e) = e.prod fun p m => hom (fun j => α j p) m := by
  rw [coeff, Finsupp.prod]
  simp_rw [expo_idl]
  refine finprod_eq_prod_of_mulSupport_subset _ fun p hp => ?_
  by_contra h
  refine hp ?_
  have : e p = 0 := by simpa using h
  change hom _ (e p) = 1
  rw [this, hom_zero]

noncomputable def npow (s : ℂ) : ℕ →* ℂ where
  toFun m := (m : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' a b := by rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

lemma norm_idl (s : ℂ) (e : Pr F →₀ ℕ) :
    (Ideal.absNorm (idl e) : ℂ) ^ (-s) = e.prod fun p m => ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ m := by
  change npow s (Ideal.absNorm (idl e)) = e.prod fun p m => (npow s (Ideal.absNorm p.asIdeal)) ^ m
  rw [idl, Finsupp.prod, map_prod, map_prod]
  simp_rw [map_pow]
  rfl

lemma summable_norm (r : ℝ) (hr : 1 < r) : Summable fun p : Pr F => (Ideal.absNorm p.asIdeal : ℝ) ^ (-r) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = k} : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    have h1 := ((NumberField.Ideal.tendsto_norm_le_div_atTop F).comp tendsto_natCast_atTop_atTop).isBigO_one ℝ
    have h2 : (fun n : ℕ => (Nat.card {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ n} : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
      have := h1.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
      refine this.congr' ?_ (Eventually.of_forall fun n => by simp)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      simp only [Function.comp]
      field_simp
    simp_rw [Real.rpow_one]
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_norm_le fun n => ?_) h2
    rw [Real.norm_of_nonneg (by positivity), ← Nat.cast_sum]
    refine Nat.cast_le.2 ?_
    have hf : ∀ k, Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = k} := fun k => Ideal.finite_setOfPred_absNorm_eq k
    rw [← Finset.sum_coe_sort, ← Nat.card_sigma]
    have hfin : Finite {I : Ideal (𝓞 F) // (Ideal.absNorm I : ℝ) ≤ n} := by
      simp_rw [Nat.cast_le]; exact Ideal.finite_setOfPred_absNorm_le n
    refine Nat.card_le_card_of_injective (fun x => ⟨x.2.1, by
      rw [x.2.2]; exact_mod_cast (Finset.mem_Icc.1 x.1.2).2⟩) ?_
    rintro ⟨⟨k, hk⟩, ⟨I, hI⟩⟩ ⟨⟨k', hk'⟩, ⟨I', hI'⟩⟩ h
    have h4 : I = I' := congrArg Subtype.val h
    subst h4
    obtain rfl : k = k' := hI.symm.trans hI'
    rfl
  have h1 := LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _) zero_le_one
    (s := (r : ℂ)) (by simpa using hr)
  have h2 : Summable fun n : ℕ => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) * (if n = 0 then 0 else (n : ℝ) ^ (-r)) := by
    refine h1.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · rw [LSeries.term_of_ne_zero hn, if_neg hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      simp [div_eq_mul_inv]
  have h3 : Summable fun I : Ideal (𝓞 F) => if Ideal.absNorm I = 0 then (0 : ℝ) else (Ideal.absNorm I : ℝ) ^ (-r) := by
    rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 F) => Ideal.absNorm I).summable_iff, summable_sigma_of_nonneg]
    · have hc : ∀ n (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}),
          (if Ideal.absNorm I.1 = 0 then (0 : ℝ) else (Ideal.absNorm I.1 : ℝ) ^ (-r)) = if n = 0 then 0 else (n : ℝ) ^ (-r) := by
        intro n I; rw [I.2]
      have hf : ∀ k, Finite {I : Ideal (𝓞 F) // Ideal.absNorm I = k} := fun k => Ideal.finite_setOfPred_absNorm_eq k
      refine ⟨fun n => Summable.of_finite, ?_⟩
      refine h2.congr fun n => ?_
      refine Eq.trans ?_ (tsum_congr fun I => (hc n I).symm)
      rw [tsum_const, nsmul_eq_mul]
    · intro x
      simp only [Function.comp]
      split_ifs
      · exact le_rfl
      · positivity
  refine (h3.comp_injective asIdeal_inj).congr fun p => ?_
  have : Ideal.absNorm p.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact p.ne_bot
  simp [this]

lemma two_le (p : Pr F) : 2 ≤ Ideal.absNorm p.asIdeal := by
  have h0 : Ideal.absNorm p.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact p.ne_bot
  have h1 : Ideal.absNorm p.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact p.isPrime.ne_top
  omega

lemma part1 {n : ℕ} (α : Fin n → Pr F → ℂ) (θ : ℝ) (s : ℂ) (hα : ∀ j p, ‖α j p‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ θ)
    (hs : 1 + θ < s.re) :
    (Summable fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} => ‖coeff α I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)‖) ∧
      HasProd (fun p : Pr F => ∏ j, (1 - α j p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹)
        (∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, coeff α I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)) := by
  let t : Pr F → ℝ := fun p => (Ideal.absNorm p.asIdeal : ℝ) ^ (-(s.re - θ))
  have ht0 : ∀ p, 0 ≤ t p := fun p => by positivity
  have hpos : ∀ p : Pr F, (0 : ℝ) < Ideal.absNorm p.asIdeal := fun p => by
    have := two_le p; exact_mod_cast (by omega : 0 < Ideal.absNorm p.asIdeal)
  have ht : ∀ p, t p ≤ 1 / 2 := by
    intro p
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by exact_mod_cast two_le p
    calc t p ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-1 : ℝ) := 
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hx : ∀ j p, ‖α j p * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ ≤ t p := by
    intro j p
    have h3 : ‖(Ideal.absNorm p.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hpos p), Complex.neg_re]
    rw [norm_mul, h3]
    calc _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ θ * (Ideal.absNorm p.asIdeal : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hα j p) (by positivity)
      _ = t p := by rw [← Real.rpow_add (hpos p)]; congr 1; ring
  have hl := fun p => loc (fun j => α j p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) (t p) (ht p) (ht0 p) fun j => hx j p
  have hts : Summable t := summable_norm _ (by linarith)
  obtain ⟨h1, h2⟩ := euler (fun p m => hom (fun j => α j p) m * ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ m)
    (fun p => 2 * n * Real.exp n * t p) (fun p => by simp [hom_zero]) (fun p => (hl p).1) (fun p => (hl p).2.2)
    (fun p => by have := ht0 p; positivity) (hts.mul_left _)
  have e1 : ∀ e : Pr F →₀ ℕ, coeff α (idl e) * (Ideal.absNorm (idl e) : ℂ) ^ (-s) =
      e.prod fun p m => hom (fun j => α j p) m * ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ m := by
    intro e
    rw [coeff_idl, norm_idl, ← Finsupp.prod_mul]
  constructor
  · rw [← idlEquiv.summable_iff]
    exact h1.congr fun e => by rw [← e1]; rfl
  · rw [← idlEquiv.tsum_eq]
    have e2 : ∑' e, coeff α (idlEquiv e : {I : Ideal (𝓞 F) // I ≠ ⊥}).1 * (Ideal.absNorm (idlEquiv e : {I : Ideal (𝓞 F) // I ≠ ⊥}).1 : ℂ) ^ (-s) = _ :=
      tsum_congr e1
    rw [e2]
    convert h2 using 2 with p
    exact (hl p).2.1.symm

lemma part2 {n : ℕ} (α : Fin n → Pr F → ℂ) (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hc : IsCoprime I J) :
    coeff α (I * J) = coeff α I * coeff α J := by
  classical
  obtain ⟨e, rfl⟩ := idl_surj I hI
  obtain ⟨e', rfl⟩ := idl_surj J hJ
  have hle : ∀ (e : Pr F →₀ ℕ) p, p ∈ e.support → idl e ≤ p.asIdeal := by
    intro e p hp
    rw [idl, Finsupp.prod, ← Ideal.dvd_iff_le]
    refine (dvd_pow_self _ ?_).trans (Finset.dvd_prod_of_mem _ hp)
    simpa using hp
  have hd : Disjoint e.support e'.support := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    refine p.isPrime.ne_top (top_le_iff.1 ?_)
    rw [← Ideal.isCoprime_iff_sup_eq.1 hc]
    exact sup_le (hle _ _ hp) (hle _ _ hp')
  have hm : idl e * idl e' = idl (e + e') := by
    rw [idl, idl, idl, Finsupp.prod_add_index_of_disjoint hd]
  rw [hm, coeff_idl, coeff_idl, coeff_idl, Finsupp.prod_add_index_of_disjoint hd]

lemma coeff_pow {n : ℕ} (α : Fin n → Pr F → ℂ) (p : Pr F) (m : ℕ) :
    coeff α (p.asIdeal ^ m) = hom (fun j => α j p) m := by
  have : p.asIdeal ^ m = idl (Finsupp.single p m) := by 
    exact (Finsupp.prod_single_index (h := fun (p : Pr F) (m : ℕ) => p.asIdeal ^ m) (pow_zero _)).symm
  rw [this, coeff_idl]
  exact Finsupp.prod_single_index (h := fun (p : Pr F) (m : ℕ) => hom (fun j => α j p) m) (hom_zero _)

lemma hom_two (a : Fin 2 → ℂ) (m : ℕ) : hom a m = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, a 0 ^ x.1 * a 1 ^ x.2 := by
  rw [hom, Finset.Nat.antidiagonalTuple_two, Finset.sum_map]
  simp

end P294613

open P294613 OMA.S_mo_294613_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_294613_c2.main := by
  intro F _ _
  refine ⟨fun n α θ s => part1 α θ s, fun n α I J => part2 α I J, fun α p m => ?_⟩
  have h1 := coeff_pow α p 1
  rw [pow_one] at h1
  rw [h1, coeff_pow, coeff_pow, coeff_pow]
  simp only [hom_two]
  have r1 : ∀ k, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), α 0 p ^ x.1 * α 1 p ^ x.2 =
      α 1 p ^ (k + 1) + α 0 p * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, α 0 p ^ x.1 * α 1 p ^ x.2 := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring
  have r0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal 1, α 0 p ^ x.1 * α 1 p ^ x.2 = α 1 p + α 0 p := by
    refine (r1 0).trans ?_; simp
  rw [r0, r1 (m + 1), r1 m]
  ring
