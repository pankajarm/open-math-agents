import OMAStatements.S_mo_292600_c2
import Mathlib

/-! Orders of `ζ` at the integers from the residue at `1`, nonvanishing on `re ≥ 1` and the functional equation. -/

namespace P292600
open OMA.S_mo_292600_c2 Filter Topology

/-- a simple pole from a limit -/
lemma order_pole {f : ℂ → ℂ} {c a : ℂ} (ha : a ≠ 0) (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (ht : Tendsto (fun s => (s - c) * f s) (𝓝[≠] c) (𝓝 a)) : meromorphicOrderAt f c = ((-1 : ℤ) : WithTop ℤ) := by
  classical
  set g := Function.update (fun s => (s - c) * f s) c a with hg
  have hev : ∀ z, z ≠ c → g z = (z - c) * f z := fun z hz => by rw [hg, Function.update_of_ne hz]
  have hgc : g c = a := by rw [hg, Function.update_self]
  have han : AnalyticAt ℂ g c := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hf, self_mem_nhdsWithin] with z hz hz'
      have : g =ᶠ[𝓝 z] fun s => (s - c) * f s := by
        filter_upwards [isOpen_ne.mem_nhds hz'] with y hy using hev y hy
      exact (((differentiableAt_id.sub_const c).mul hz).congr_of_eventuallyEq this)
    · rw [hg, continuousAt_update_same]; exact ht
  have e : ∀ᶠ z in 𝓝[≠] c, f z = (z - c) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - c ≠ 0 := sub_ne_zero.2 hz
    rw [hev z hz, smul_eq_mul, zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ hz', one_mul]
  have hm : MeromorphicAt f c := by
    refine MeromorphicAt.congr (f := fun z => (z - c) ^ (-1 : ℤ) • g z) ?_ (e.mono fun _ h => h.symm)
    exact (((MeromorphicAt.id c).sub (MeromorphicAt.const c c)).zpow _).smul han.meromorphicAt
  exact (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, han, by rwa [hgc], e⟩

lemma order_zero {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (h : f c ≠ 0) :
    meromorphicOrderAt f c = ((0 : ℤ) : WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_zero.2 h]; rfl

lemma an {f : ℂ → ℂ} {c : ℂ} {s : Set ℂ} (hs : IsOpen s) (hc : c ∈ s) (h : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f c :=
  (DifferentiableOn.analyticAt (fun z hz => (h z hz).differentiableWithinAt) (hs.mem_nhds hc))

lemma zeta_an {c : ℂ} (hc : c ≠ 1) : AnalyticAt ℂ riemannZeta c :=
  an isOpen_ne hc fun _ hz => differentiableAt_riemannZeta hz

lemma ord_one : meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) :=
  order_pole one_ne_zero (by filter_upwards [self_mem_nhdsWithin] with z hz using differentiableAt_riemannZeta hz)
    riemannZeta_residue_one

lemma ord_big (m : ℕ) (hm : 1 ≤ m) : meromorphicOrderAt riemannZeta (1 + m) = ((0 : ℤ) : WithTop ℤ) := by
  have h : (1 + m : ℂ) ≠ 1 := by simp; omega
  exact order_zero (zeta_an h) (riemannZeta_ne_zero_of_one_le_re (by simp))

lemma ord_neg (n : ℕ) (hn : 2 ≤ n) : meromorphicOrderAt riemannZeta (1 - n)
    = ((if Odd n then 1 else 0 : ℤ) : WithTop ℤ) := by
  set A : ℂ → ℂ := fun z => 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) * riemannZeta (1 - z) with hA
  set B : ℂ → ℂ := fun z => Complex.cos (Real.pi * (1 - z) / 2) with hB
  have h1n : (1 : ℂ) - (1 - n) = n := by ring
  have hU : IsOpen {z : ℂ | 1 < (1 - z).re} := isOpen_lt continuous_const (by fun_prop)
  have hm : (1 - n : ℂ) ∈ {z : ℂ | 1 < (1 - z).re} := by
    simp only [Set.mem_ofPred_eq, h1n, Complex.natCast_re]; exact_mod_cast hn
  have hne : ∀ z ∈ {z : ℂ | 1 < (1 - z).re}, (∀ k : ℕ, (1 - z) ≠ -k) ∧ (1 - z) ≠ 1 := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    refine ⟨fun k h => ?_, fun h => ?_⟩
    · rw [h] at hz; simp at hz; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    · rw [h] at hz; simp at hz
  have pi0 : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : riemannZeta =ᶠ[𝓝[≠] (1 - n : ℂ)] A * B := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hU.mem_nhds hm] with z hz
    have := riemannZeta_one_sub (hne z hz).1 (hne z hz).2
    rw [sub_sub_cancel] at this
    simp only [this, hA, hB, Pi.mul_apply]; ring
  have hAa : AnalyticAt ℂ A (1 - n) := by
    refine an hU hm fun z hz => ?_
    have s1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z := by fun_prop
    refine ((DifferentiableAt.const_mul ?_ _).mul ?_).mul ?_
    · exact s1.neg.const_cpow (Or.inl pi0)
    · exact (Complex.differentiableAt_Gamma _ (hne z hz).1).comp z s1
    · exact (differentiableAt_riemannZeta (hne z hz).2).comp z s1
  have hA0 : A (1 - n) ≠ 0 := by
    simp only [hA, h1n]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_
    · rw [Complex.cpow_def_of_ne_zero pi0]; exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp; omega)
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; omega)
  have hBd : ∀ z, HasDerivAt B (-Complex.sin (Real.pi * (1 - z) / 2) * (-(Real.pi / 2))) z := by
    intro z
    have : HasDerivAt (fun z : ℂ => (Real.pi * (1 - z) / 2 : ℂ)) (-(Real.pi / 2)) z := by
      have := (((hasDerivAt_id z).const_sub 1).const_mul (Real.pi : ℂ)).div_const 2
      exact this.congr_deriv (by ring)
    exact this.ccos
  have hBa : AnalyticAt ℂ B (1 - n) := an isOpen_univ trivial fun z _ => (hBd z).differentiableAt
  rw [meromorphicOrderAt_congr e, meromorphicOrderAt_mul_of_ne_zero hAa hA0]
  split_ifs with ho
  · obtain ⟨k, hk⟩ := ho
    have arg : (Real.pi * (1 - (1 - n)) / 2 : ℂ) = k * Real.pi + Real.pi / 2 := by rw [hk]; push_cast; ring
    have b0 : B (1 - n) = 0 := by
      simp only [hB, arg]
      rw [Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
    have b1 : deriv B (1 - n) ≠ 0 := by
      rw [(hBd _).deriv, arg, Complex.sin_add_pi_div_two]
      refine mul_ne_zero (neg_ne_zero.2 ?_) (by simp [Real.pi_ne_zero])
      intro h
      have := Complex.sin_sq_add_cos_sq (k * Real.pi)
      rw [h, Complex.sin_nat_mul_pi] at this; simp at this
    rw [hBa.meromorphicOrderAt_eq, hBa.analyticOrderAt_eq_one_of_zero_deriv_ne_zero b0 b1]; rfl
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 ho
    refine order_zero hBa ?_
    have arg : (Real.pi * (1 - (1 - n)) / 2 : ℂ) = k * Real.pi := by rw [hk]; push_cast; ring
    simp only [hB, arg]
    intro h
    have := Complex.sin_sq_add_cos_sq (k * Real.pi)
    rw [h, Complex.sin_nat_mul_pi] at this; simp at this

/-- Euler characteristic for `Spec ℤ`, with any long enough range -/
lemma chiZ (n N : ℕ) (hN : 2 * n + 1 ≤ N) : ∑ i ∈ Finset.range N, (-1) ^ i * rkZ n i
    = if n = 0 then 1 else if 2 ≤ n ∧ Odd n then -1 else 0 := by
  by_cases h0 : n = 0
  · subst h0
    rw [Finset.sum_eq_single 0 (by intro b _ hb; simp [rkZ, hb]) (by intro h; simp at h; omega)]
    simp [rkZ]
  · by_cases h1 : 2 ≤ n ∧ Odd n
    · have h3 : 3 ≤ n := by obtain ⟨k, hk⟩ := h1.2; omega
      rw [Finset.sum_eq_single (2 * n - 1) (by intro b _ hb; simp [rkZ, hb, h0]) (by intro h; simp at h; omega)]
      have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
      simp [rkZ, h0, h1, h3, hodd.neg_one_pow]
    · rw [if_neg h0, if_neg h1]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬ (3 ≤ n ∧ Odd n ∧ i = 2 * n - 1) := fun h => h1 ⟨by omega, h.2.1⟩
      simp [rkZ, h0, this]

lemma ord_all (n : ℕ) : meromorphicOrderAt riemannZeta (1 - n)
    = ((-(if n = 0 then 1 else if 2 ≤ n ∧ Odd n then -1 else 0) : ℤ) : WithTop ℤ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simpa using ord_one
    · simp only [Nat.cast_one, sub_self]
      refine (order_zero (zeta_an zero_ne_one) ?_).trans (by simp)
      rw [riemannZeta_zero]; norm_num
  · have hn0 : n ≠ 0 := by omega
    rw [ord_neg n h]
    by_cases ho : Odd n <;> simp [ho, h, hn0]

lemma chi_eq (d n : ℕ) : chi d n = ∑ k ∈ Finset.range (d + 1),
    if k ≤ n then (if n - k = 0 then 1 else if 2 ≤ n - k ∧ Odd (n - k) then -1 else 0) else 0 := by
  simp only [chi, rkP, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  all_goals first
    | (rw [chiZ (n - k) _ (by omega)]; simp [*])
    | simp

lemma lam (z : ℂ) : completedRiemannZeta z = (completedRiemannZeta ∘ fun z => 1 - z) z := by
  simp [completedRiemannZeta_one_sub]

lemma lam_refl (c : ℂ) : meromorphicOrderAt completedRiemannZeta c = meromorphicOrderAt completedRiemannZeta (1 - c) := by
  have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1) c := by simpa using (hasDerivAt_id c).const_sub 1
  have := meromorphicOrderAt_comp_of_deriv_ne_zero (f := completedRiemannZeta) (g := fun z : ℂ => 1 - z) (x := c)
    (an isOpen_univ trivial fun z _ => by fun_prop) (by rw [hd.deriv]; norm_num)
  rw [← this]; congr 1; funext z; exact lam z

lemma lam_one : meromorphicOrderAt completedRiemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  refine order_pole one_ne_zero ?_ completedRiemannZeta_residue_one
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)))] with z hz hz0
  exact differentiableAt_completedZeta hz0 hz

lemma lam_all (n : ℕ) : meromorphicOrderAt completedRiemannZeta (1 - n)
    = ((if n ≤ 1 then -1 else 0 : ℤ) : WithTop ℤ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simpa using lam_one
    · rw [lam_refl]; simpa using lam_one
  · rw [lam_refl, sub_sub_cancel, if_neg (by omega)]
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have n1 : (n : ℂ) ≠ 1 := by exact_mod_cast (by omega : n ≠ 1)
    refine order_zero (an (s := {z | z ≠ 0} ∩ {z | z ≠ 1}) (isOpen_ne.inter isOpen_ne) ⟨n0, n1⟩
      fun z hz => differentiableAt_completedZeta hz.1 hz.2) ?_
    intro h0
    have := riemannZeta_ne_zero_of_one_le_re (s := (n : ℂ)) (by simp; omega)
    rw [riemannZeta_def_of_ne_zero n0, h0, zero_div] at this
    exact this rfl

end P292600

open P292600 OMA.S_mo_292600_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292600_c2.main := by
  have L : ∀ n : ℕ, meromorphicOrderAt completedRiemannZeta (((0 + 1 : ℕ) : ℂ) - n)
      = ((if n ≤ 1 then -1 else 0 : ℤ) : WithTop ℤ) := by
    intro n; simpa using lam_all n
  refine ⟨?_, L, ?_⟩
  · intro d n
    have tr : ∀ j ∈ Finset.range (d + 1), meromorphicOrderAt (fun s => riemannZeta (s - j)) (((d + 1 : ℕ) : ℂ) - n)
        = ((-(if d - j ≤ n then (if n - (d - j) = 0 then 1 else if 2 ≤ n - (d - j) ∧ Odd (n - (d - j)) then -1 else 0)
          else 0) : ℤ) : WithTop ℤ) := by
      intro j hj
      have hj' : j ≤ d := by simpa [Nat.lt_succ_iff] using hj
      have := meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt (f := riemannZeta) (c := (j : ℂ))
        (x := ((d + 1 : ℕ) : ℂ) - n)
      refine this.trans ?_
      by_cases h : d - j ≤ n
      · rw [if_pos h, ← ord_all]
        congr 1; push_cast [Nat.cast_sub h, Nat.cast_sub hj']; ring
      · rw [if_neg h, neg_zero, ← ord_big (d - j - n) (by omega)]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub hj']; push_cast; ring
    have mer : ∀ j ∈ Finset.range (d + 1), MeromorphicAt (fun s => riemannZeta (s - j)) (((d + 1 : ℕ) : ℂ) - n) := by
      intro j hj
      by_contra hc
      have h1 := meromorphicOrderAt_of_not_meromorphicAt hc
      by_cases hz : (((d + 1 : ℕ) : ℂ) - n) - j = 1
      · have h2 := meromorphicOrderAt_comp_sub_const_eq_meromorphicOrderAt (f := riemannZeta) (c := (j : ℂ))
          (x := ((d + 1 : ℕ) : ℂ) - n)
        rw [hz, ord_one] at h2
        have h3 : meromorphicOrderAt (fun s => riemannZeta (s - j)) (((d + 1 : ℕ) : ℂ) - n) = _ := h2
        rw [h1] at h3; exact absurd h3 (by decide)
      · exact hc (((zeta_an hz).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).meromorphicAt)
    have := meromorphicOrderAt_fun_prod mer
    change meromorphicOrderAt (fun s => ∏ j ∈ Finset.range (d + 1), riemannZeta (s - j)) _ = _
    rw [this, Finset.sum_congr rfl tr, chi_eq, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_range_reflect]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := by simpa [Nat.lt_succ_iff] using hj
    have e1 : d - (d + 1 - 1 - j) = j := by omega
    have e2 : d - (d - j) = j := by omega
    simp only [e1, e2, Nat.add_sub_cancel]
  · intro n
    rw [L, chi_eq]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.zero_le, if_true, Nat.sub_zero]
    rw [WithTop.coe_inj]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have hn0 : n ≠ 0 := by omega
      have hn1 : ¬ n ≤ 1 := by omega
      by_cases ho : Odd n
      · have he : ¬ Even n := Nat.not_even_iff_odd.2 ho
        simp [ho, h, hn0, hn1, he]
      · have he := Nat.not_odd_iff_even.1 ho
        simp [ho, h, hn0, hn1, he]
