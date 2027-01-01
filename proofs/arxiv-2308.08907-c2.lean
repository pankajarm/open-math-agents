import OMAStatements.S_arxiv_2308_08907_c2
import Mathlib

namespace KentZ1a
open OMA.S_arxiv_2308_08907_c2

lemma cw (d n p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) (hd : 1 ≤ d) (hn : d < n) :
    ∃ w : Fin n → ZMod p, w ≠ 0 ∧ ∑ i, a i * w i ^ d = 0 := by
  classical
  let f : MvPolynomial (Fin n) (ZMod p) := ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i ^ d
  have hdeg : f.totalDegree < Fintype.card (Fin n) := by
    refine lt_of_le_of_lt ?_ (by simpa using hn)
    refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro i _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X_pow]
  have h := char_dvd_card_solutions p hdeg
  have hev : ∀ x, MvPolynomial.eval x f = ∑ i, a i * x i ^ d := by intro x; simp [f]
  have h0 : MvPolynomial.eval 0 f = 0 := by
    rw [hev]; simp [show d ≠ 0 by omega]
  have hpos : 0 < Fintype.card {x : Fin n → ZMod p // MvPolynomial.eval x f = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
  have h1 : 1 < Fintype.card {x : Fin n → ZMod p // MvPolynomial.eval x f = 0} :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos h)
  obtain ⟨⟨w, hw⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card h1 ⟨0, h0⟩
  exact ⟨w, fun h => hne (Subtype.ext h), by rw [← hev]; exact hw⟩

lemma lt_one_iff (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma solve (d n p : ℕ) [Fact p.Prime] (a : Fin n → ℤ) (hd : 1 ≤ d) (hn : d < n)
    (hp : ¬ (p : ℤ) ∣ d * ∏ i, a i) (u : ℤ_[p]) (hu : ‖u‖ < 1) :
    ∃ z : Fin n → ℤ_[p], ∑ i, (a i : ℤ_[p]) * z i ^ d = u := by
  classical
  obtain ⟨w, hw0, hw⟩ := cw d n p (fun i => (a i : ZMod p)) hd hn
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hw0
  choose y hy using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (w i)
  have hda : ((d : ℤ) : ZMod p) ≠ 0 ∧ ((a i0 : ℤ) : ZMod p) ≠ 0 := by
    constructor
    · intro h
      exact hp (Dvd.dvd.mul_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h) _)
    · intro h
      exact hp (Dvd.dvd.mul_left (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0))) _)
  let c : ℤ_[p] := ∑ i ∈ Finset.univ.erase i0, (a i : ℤ_[p]) * y i ^ d - u
  let F : Polynomial ℤ_[p] := Polynomial.C (a i0 : ℤ_[p]) * Polynomial.X ^ d + Polynomial.C c
  have hF : ∀ t, F.aeval t = (a i0 : ℤ_[p]) * t ^ d + c := by intro t; simp [F]
  have hF' : F.derivative.aeval (y i0) = (a i0 : ℤ_[p]) * (d * y i0 ^ (d - 1)) := by
    simp [F, Polynomial.derivative_X_pow]
  have h1 : ‖F.aeval (y i0)‖ < 1 := by
    rw [lt_one_iff, hF]
    have hu' := (lt_one_iff p u).1 hu
    have : (a i0 : ℤ_[p]) * y i0 ^ d + c = ∑ i, (a i : ℤ_[p]) * y i ^ d - u := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; simp only [c]; ring
    rw [this]
    simp [hu', hy, hw]
  have h2 : ‖F.derivative.aeval (y i0)‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 ?_)
    rw [lt_one_iff, hF']
    have h3 : (d : ZMod p) ≠ 0 := by simpa using hda.1
    have hi0' : w i0 ≠ 0 := hi0
    simp [hy, h3, hda.2, hi0']
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := y i0) (by rw [h2]; simpa using h1)
  refine ⟨Function.update y i0 z, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [hF] at hz
  have : ∑ i ∈ Finset.univ.erase i0, (a i : ℤ_[p]) * Function.update y i0 z i ^ d
      = ∑ i ∈ Finset.univ.erase i0, (a i : ℤ_[p]) * y i ^ d := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  simp only [c] at hz
  linear_combination hz

lemma close (d n p : ℕ) [Fact p.Prime] (a : Fin n → ℤ) (hd : 1 ≤ d) (hn : d < n)
    (hp : ¬ (p : ℤ) ∣ d * ∏ i, a i) (u : ℚ_[p]) (hu : ‖u‖ < 1) :
    u ∈ closure (Set.range fun x : Fin n → ℤ => (((∑ i, a i * x i ^ d : ℤ)) : ℚ_[p])) := by
  obtain ⟨z, hz⟩ := solve d n p a hd hn hp ⟨u, hu.le⟩ hu
  have hdr : DenseRange (fun x : Fin n → ℤ => fun i => ((x i : ℤ) : ℤ_[p])) :=
    DenseRange.piMap fun _ => PadicInt.denseRange_intCast
  let g : (Fin n → ℤ_[p]) → ℚ_[p] := fun z => ((∑ i, (a i : ℤ_[p]) * z i ^ d : ℤ_[p]) : ℚ_[p])
  have hg : Continuous g := by
    have h : Continuous fun z : Fin n → ℤ_[p] => (∑ i, (a i : ℤ_[p]) * z i ^ d : ℤ_[p]) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).pow d)
    exact continuous_subtype_val.comp h
  have hm := image_closure_subset_closure_image hg (Set.mem_image_of_mem g (hdr z))
  have hgz : g z = u := by simp only [g]; rw [hz]
  rw [hgz, ← Set.range_comp] at hm
  convert hm using 3
  ext x
  simp [g]

lemma dense_of (p : ℕ) [Fact p.Prime] {N : ℕ} (F : MvPolynomial (Fin N) ℤ)
    (V : Set ℤ) (hV : ∀ v ∈ V, ∃ x, MvPolynomial.eval x F = v)
    (h : ∀ u : ℚ_[p], ‖u‖ < 1 → u ∈ closure ((fun v : ℤ => (v : ℚ_[p])) '' V)) :
    Dense (ratioSet p F) := by
  intro c
  have hlim : Filter.Tendsto (fun m : ℕ => ‖(p : ℚ_[p]) ^ m‖ * (‖c‖ + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => ‖(p : ℚ_[p])‖ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one
    simpa [norm_pow] using h1.mul_const (‖c‖ + 1)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  set v : ℚ_[p] := (p : ℚ_[p]) ^ m with hv
  have hv0 : v ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hvn := norm_nonneg v
  have hcn := norm_nonneg c
  have hv1 : ‖v‖ < 1 := by nlinarith
  have hu1 : ‖c * v‖ < 1 := by rw [norm_mul]; nlinarith
  obtain ⟨s, hs, hsl⟩ := mem_closure_iff_seq_limit.1 (h _ hu1)
  obtain ⟨t, ht, htl⟩ := mem_closure_iff_seq_limit.1 (h _ hv1)
  have hq := hsl.div htl hv0
  rw [mul_div_cancel_right₀ _ hv0] at hq
  refine mem_closure_of_tendsto hq ?_
  filter_upwards [htl.eventually_ne hv0] with k hk
  obtain ⟨s', hs', hse⟩ := hs k
  obtain ⟨t', ht', hte⟩ := ht k
  obtain ⟨x, hx⟩ := hV _ hs'
  obtain ⟨y, hy⟩ := hV _ ht'
  refine ⟨x, y, ?_, ?_⟩
  · rw [hy]; rintro rfl; apply hk; rw [← hte]; simp
  · rw [hx, hy]; simp only [Pi.div_apply, ← hse, ← hte]

lemma partA (d n N : ℕ) (F : MvPolynomial (Fin N) ℤ) (L : Fin n → Fin N → ℤ) (a : Fin n → ℤ)
    (hd : 1 ≤ d) (hn : d < n) (h : RestrictsToDiagonal F d L a) (p : ℕ) [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ d * ∏ i, a i) : Dense (ratioSet p F) := by
  refine dense_of p F (Set.range fun x : Fin n → ℤ => ∑ i, a i * x i ^ d) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, h x⟩
  · intro u hu
    rw [← Set.range_comp]
    exact close d n p a hd hn hp u hu

lemma even_val (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (x y : ℤ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    Even (padicValInt p (x ^ 2 + y ^ 2)) := by
  have h1 : (x ^ 2 + y ^ 2).natAbs = x.natAbs ^ 2 + y.natAbs ^ 2 := by
    zify; rw [abs_of_nonneg (by positivity)]; simp
  rw [padicValInt, h1]
  have h2 := (Nat.eq_sq_add_sq_iff (n := x.natAbs ^ 2 + y.natAbs ^ 2)).1 ⟨_, _, rfl⟩
  by_cases hm : p ∈ (x.natAbs ^ 2 + y.natAbs ^ 2).primeFactors
  · exact h2 p hm hp
  · have : ¬ p ∣ x.natAbs ^ 2 + y.natAbs ^ 2 := fun hdv =>
      hm (Nat.mem_primeFactors.2 ⟨Fact.out, hdv, by rw [← h1]; simpa using h⟩)
    rw [padicValNat.eq_zero_of_not_dvd this]; exact Even.zero

lemma partB (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ Dense (ratioSet p (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) ℤ)) := by
  intro hD
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨q, hq, ⟨x, y, hy, rfl⟩⟩ :=
    Metric.dense_iff.1 hD (p : ℚ_[p]) ‖(p : ℚ_[p])‖ (norm_pos_iff.2 hp0)
  simp only [map_add, map_pow, MvPolynomial.eval_X] at hy hq
  set A := x 0 ^ 2 + x 1 ^ 2 with hA
  set B := y 0 ^ 2 + y 1 ^ 2 with hB
  rw [mem_ball_iff_norm] at hq
  have hn : ‖((A : ℤ) : ℚ_[p]) / (B : ℤ)‖ = ‖(p : ℚ_[p])‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hq.ne
    rw [sub_add_cancel, max_eq_right hq.le] at this
    exact this
  have hB0 : ((B : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hy
  have hA0' : ((A : ℤ) : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, zero_div, norm_zero] at hn; exact hp0 (norm_eq_zero.1 hn.symm)
  have hA0 : A ≠ 0 := by rintro h0; apply hA0'; rw [h0]; simp
  have e1 : ((A : ℤ) : ℚ_[p]) / (B : ℤ) ≠ 0 := div_ne_zero hA0' hB0
  rw [Padic.norm_eq_zpow_neg_valuation e1, Padic.norm_eq_zpow_neg_valuation hp0] at hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv := zpow_right_injective₀ (by linarith) hp1.ne' hn
  rw [div_eq_mul_inv, Padic.valuation_mul hA0' (inv_ne_zero hB0), Padic.valuation_inv,
    Padic.valuation_intCast, Padic.valuation_intCast, Padic.valuation_p] at hv
  obtain ⟨r, hr⟩ := even_val p hp (x 0) (x 1) hA0
  obtain ⟨s, hs⟩ := even_val p hp (y 0) (y 1) hy
  rw [← hA] at hr
  rw [← hB] at hs
  rw [hr, hs] at hv
  push_cast at hv
  omega

end KentZ1a

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08907_c2.main := by
  refine ⟨?_, fun p _ hp => KentZ1a.partB p hp⟩
  intro d n N F L a hd hn ha h
  have hA : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ d * ∏ i, a i →
      Dense (OMA.S_arxiv_2308_08907_c2.ratioSet p F) :=
    fun p _ hp => KentZ1a.partA d n N F L a hd hn h p hp
  refine ⟨hA, ?_⟩
  have h0 : ((d : ℤ) * ∏ i, a i) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : d ≠ 0)) (Finset.prod_ne_zero_iff.2 fun i _ => ha i)
  refine (Set.finite_le_nat ((d : ℤ) * ∏ i, a i).natAbs).subset ?_
  rintro p ⟨hpr, hp⟩
  by_contra hlt
  refine hp (hA p fun hdv => hlt ?_)
  exact Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.1 hdv)
