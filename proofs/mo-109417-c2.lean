import OMAStatements.S_mo_109417_c2
import Mathlib

namespace Pmo_109417_c2
open OMA.S_mo_109417_c2 Filter Topology

noncomputable def a (p d : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 d, (p : ℝ) / ((p : ℝ) ^ j - 1)
noncomputable def F (p : ℕ) (x : ℝ) : ℝ := ∑' d, a p d * x ^ d

lemma den_pos {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : 1 ≤ j) : (0 : ℝ) < (p : ℝ) ^ j - 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : (1 : ℝ) < (p : ℝ) ^ j := one_lt_pow₀ (by linarith) (by omega)
  linarith

lemma a_zero (p : ℕ) : a p 0 = 1 := by simp [a]

lemma a_succ (p d : ℕ) : a p (d + 1) = a p d * ((p : ℝ) / ((p : ℝ) ^ (d + 1) - 1)) := by
  rw [a, Finset.prod_Icc_succ_top (by omega)]; rfl

lemma a_pos {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : 0 < a p d := by
  refine Finset.prod_pos fun j hj => div_pos ?_ (den_pos hp (Finset.mem_Icc.1 hj).1)
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

lemma a_rec {p : ℕ} (hp : 2 ≤ p) (d : ℕ) :
    a p (d + 1) * (p : ℝ) ^ (d + 1) = a p (d + 1) + p * a p d := by
  have h := (den_pos hp (show 1 ≤ d + 1 by omega)).ne'
  have : a p (d + 1) * ((p : ℝ) ^ (d + 1) - 1) = p * a p d := by
    rw [a_succ]; field_simp
  linarith

lemma summ {p : ℕ} (hp : 2 ≤ p) (x : ℝ) : Summable fun d => a p d * x ^ d := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
    rw [zero_pow (by simpa using hd), mul_zero]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) one_pos
    (Eventually.of_forall fun d => mul_ne_zero (a_pos hp d).ne' (pow_ne_zero _ hx)) ?_
  have e : ∀ d, ‖a p (d + 1) * x ^ (d + 1)‖ / ‖a p d * x ^ d‖ =
      (p * |x|) / ((p : ℝ) ^ (d + 1) - 1) := by
    intro d
    have h1 := (a_pos hp d).ne'
    have h3 := den_pos hp (show 1 ≤ d + 1 by omega)
    have h4 : |x| ^ d ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 hx)
    rw [a_succ]
    simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos (a_pos hp d), abs_of_pos h3,
      abs_of_pos (show (0 : ℝ) < p by linarith)]
    field_simp
    ring
  simp_rw [e]
  refine Tendsto.const_div_atTop ?_ _
  refine tendsto_atTop_add_const_right _ _ ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).comp (tendsto_add_atTop_nat 1)

lemma func {p : ℕ} (hp : 2 ≤ p) (y : ℝ) : F p (p * y) = (1 + p * y) * F p y := by
  have h1 := (summ hp (p * y)).tsum_eq_zero_add
  have h2 := (summ hp y).tsum_eq_zero_add
  have s1 := (summable_nat_add_iff 1).2 (summ hp y)
  have s2 := (summ hp y).mul_left (p * y)
  have : ∀ d, a p (d + 1) * (p * y) ^ (d + 1) = a p (d + 1) * y ^ (d + 1) +
      p * y * (a p d * y ^ d) := by
    intro d
    rw [mul_pow, ← mul_assoc, a_rec hp]; ring
  simp_rw [this] at h1
  rw [s1.tsum_add s2, tsum_mul_left] at h1
  unfold F
  rw [h1]
  simp only [pow_zero, mul_one] at h2 ⊢
  linear_combination -h2

lemma F_neg {p : ℕ} (hp : 2 ≤ p) : F p (-1) = 0 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h := func hp (-1 / p)
  rw [mul_div_cancel₀ _ (by linarith : (p : ℝ) ≠ 0)] at h
  rw [h]; ring

lemma F_prod {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    F p 1 = (∏ j ∈ Finset.range n, (1 + 1 / (p : ℝ) ^ j)) * F p (1 / (p : ℝ) ^ n) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have h := func hp (1 / (p : ℝ) ^ (n + 1))
    have e : (p : ℝ) * (1 / (p : ℝ) ^ (n + 1)) = 1 / (p : ℝ) ^ n := by field_simp; ring
    rw [e] at h
    rw [ih, h, Finset.prod_range_succ]; ring

lemma F_near {p : ℕ} (hp : 2 ≤ p) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    |F p y - 1| ≤ y * F p 1 := by
  have e := (summ hp y).tsum_eq_zero_add
  have e1 := (summ hp 1).tsum_eq_zero_add
  have s1 := (summable_nat_add_iff 1).2 (summ hp y)
  have s2 := (summable_nat_add_iff 1).2 (summ hp 1)
  have le : ∑' d, a p (d + 1) * y ^ (d + 1) ≤ ∑' d, y * (a p (d + 1) * 1 ^ (d + 1)) := by
    refine s1.tsum_le_tsum (fun d => ?_) (s2.mul_left y)
    have h3 := (a_pos hp (d + 1)).le
    have h4 : y ^ (d + 1) ≤ y := by
      rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
    rw [one_pow]; nlinarith
  have nn : 0 ≤ ∑' d, a p (d + 1) * y ^ (d + 1) :=
    tsum_nonneg fun d => mul_nonneg (a_pos hp _).le (pow_nonneg h0 _)
  rw [tsum_mul_left] at le
  unfold F
  rw [a_zero] at e e1
  simp only [pow_zero, mul_one] at e e1
  rw [e, e1, add_sub_cancel_left, abs_of_nonneg nn]
  simp only [one_pow, mul_one] at le ⊢
  nlinarith

lemma F_one {p : ℕ} (hp : 2 ≤ p) : ∏' j : ℕ, (1 + 1 / (p : ℝ) ^ j) = F p 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : Summable fun j : ℕ => 1 / (p : ℝ) ^ j := by
    simpa [one_div] using summable_geometric_of_lt_one (r := ((p : ℝ))⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))
  have hm : Multipliable fun j : ℕ => (1 + 1 / (p : ℝ) ^ j) :=
    Real.multipliable_one_add_of_summable hs
  have t1 := hm.hasProd.tendsto_prod_nat
  have t0 : Tendsto (fun n : ℕ => 1 / (p : ℝ) ^ n) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have t2 : Tendsto (fun n : ℕ => F p (1 / (p : ℝ) ^ n)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (show Tendsto (fun n : ℕ => 1 / (p : ℝ) ^ n * F p 1) atTop (𝓝 0) by
      have := t0.mul_const (F p 1)
      rwa [zero_mul] at this)
    rw [Real.dist_eq]
    refine F_near hp (by positivity) ?_
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have t3 := t1.mul t2
  simp_rw [← F_prod hp] at t3
  rw [mul_one] at t3
  exact tendsto_nhds_unique t3 tendsto_const_nhds

lemma F_pos {p : ℕ} (hp : 2 ≤ p) : 0 < F p 1 :=
  (summ hp 1).tsum_pos (fun d => mul_nonneg (a_pos hp d).le (by simp)) 0 (by simp [a_zero])

lemma mass_eq {p : ℕ} (hp : 2 ≤ p) (d : ℕ) : mass p d = (F p 1)⁻¹ * a p d := by
  rw [mass, F_one hp]; rfl

lemma part1 {p : ℕ} (hp : 2 ≤ p) : HasSum (mass p) 1 ∧ HasSum (fun d => mass p (2 * d)) (1 / 2) ∧
      HasSum (fun d => mass p (2 * d + 1)) (1 / 2) := by
  have hF := F_pos hp
  have s : Summable (a p) := by simpa using summ hp 1
  have se : Summable fun d => a p (2 * d) :=
    s.comp_injective (i := fun d => 2 * d) (fun x y h => by simpa using h)
  have so : Summable fun d => a p (2 * d + 1) :=
    s.comp_injective (i := fun d => 2 * d + 1) (fun x y h => by simpa using h)
  have h1 : F p 1 = ∑' d, a p (2 * d) + ∑' d, a p (2 * d + 1) := by
    rw [tsum_even_add_odd se so]; simp [F]
  have h2 : F p (-1) = ∑' d, a p (2 * d) - ∑' d, a p (2 * d + 1) := by
    have := tsum_even_add_odd (f := fun d => a p d * (-1) ^ d) (by simpa using se)
      (by simpa [pow_succ] using so.neg)
    unfold F
    rw [← this]
    simp [pow_succ, tsum_neg, sub_eq_add_neg]
  rw [F_neg hp] at h2
  have m : mass p = fun d => (F p 1)⁻¹ * a p d := funext (mass_eq hp)
  rw [m]
  refine ⟨?_, ?_, ?_⟩
  · have := s.hasSum.mul_left (F p 1)⁻¹
    rwa [show ∑' d, a p d = F p 1 by simp [F], inv_mul_cancel₀ hF.ne'] at this
  · have := se.hasSum.mul_left (F p 1)⁻¹
    rwa [show ∑' d, a p (2 * d) = F p 1 / 2 by linarith,
      show (F p 1)⁻¹ * (F p 1 / 2) = 1 / 2 by field_simp] at this
  · have := so.hasSum.mul_left (F p 1)⁻¹
    rwa [show ∑' d, a p (2 * d + 1) = F p 1 / 2 by linarith,
      show (F p 1)⁻¹ * (F p 1 / 2) = 1 / 2 by field_simp] at this

lemma part2 {p : ℕ} (hp : p.Prime) :
    HasSum (fun d => mass p d * (p : ℝ) ^ d) (∑ k ∈ p.divisors, (k : ℝ)) := by
  have h2 := hp.two_le
  have hF := F_pos h2
  have := (summ h2 p).hasSum.mul_left (F p 1)⁻¹
  have h := func h2 1
  rw [mul_one] at h
  have e : ∑ k ∈ p.divisors, (k : ℝ) = (F p 1)⁻¹ * ∑' d, a p d * (p : ℝ) ^ d := by
    change _ = (F p 1)⁻¹ * F p p
    rw [h, hp.sum_divisors]; field_simp; push_cast; ring
  rw [e]
  refine this.congr_fun fun d => ?_
  rw [mass_eq h2]; ring

lemma fin (N : ℕ) : {E : Curve | height E < N}.Finite := by
  have : ((Set.Icc (-(N : ℤ)) N ×ˢ Set.Icc (-(N : ℤ)) N)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (this.preimage (f := fun E : Curve => E.1) Subtype.val_injective.injOn).subset ?_
  intro E hE
  have h := max_lt_iff.1 (show max (4 * |E.1.1| ^ 3) (27 * E.1.2 ^ 2) < (N : ℤ) from hE)
  have h1 : |E.1.1| ≤ |E.1.1| ^ 3 := by
    rcases (abs_nonneg E.1.1).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · exact le_self_pow₀ h0 (by norm_num)
  have h2 : |E.1.2| ≤ E.1.2 ^ 2 := by
    rw [← sq_abs]
    rcases (abs_nonneg E.1.2).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · exact le_self_pow₀ h0 (by norm_num)
  have h0 := abs_nonneg E.1.1
  have h0' := abs_nonneg E.1.2
  refine ⟨Set.mem_Icc.2 (abs_le.1 ?_), Set.mem_Icc.2 (abs_le.1 ?_)⟩
  · linarith [h.1]
  · linarith [h.2]

/-- The proportion. -/
noncomputable def prop (P : Curve → Prop) (N : ℕ) : ℝ :=
  ({E : Curve | height E < N ∧ P E}.ncard : ℝ) / ({E : Curve | height E < N}.ncard : ℝ)

lemma finP (P : Curve → Prop) (N : ℕ) : {E : Curve | height E < N ∧ P E}.Finite :=
  (fin N).subset fun _ h => h.1

lemma lower (sel : Curve → ℕ) (P B : Curve → Prop) (g : ℕ → ℕ) (hg : Function.Injective g)
    (h : ∀ d E, sel E = g d → P E ∨ B E) (K N : ℕ) :
    ∑ d ∈ Finset.range K, prop (fun E => sel E = g d) N ≤ prop P N + prop B N := by
  unfold prop
  rw [← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  have hd : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun d => (finP (fun E => sel E = g d) N).toFinset := by
    intro d _ d' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro E h1 h2
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
    exact hne (hg (h1.2.symm.trans h2.2))
  simp_rw [Set.ncard_eq_toFinset_card _ (finP _ N)]
  classical
  rw [← Finset.card_biUnion hd]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro E hE
  simp only [Finset.mem_biUnion, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hE ⊢
  obtain ⟨d, -, h1, h2⟩ := hE
  rcases h d E h2 with h3 | h3
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3⟩

lemma upper (P Q : Curve → Prop) (h : ∀ E, ¬ (P E ∧ Q E)) (N : ℕ) : prop P N + prop Q N ≤ 1 := by
  unfold prop
  rw [← add_div]
  refine div_le_one_of_le₀ ?_ (by positivity)
  norm_cast
  rw [← Set.ncard_union_eq ?_ (finP P N) (finP Q N)]
  · refine Set.ncard_le_ncard ?_ (fin N)
    rintro E (h | h) <;> exact h.1
  · rw [Set.disjoint_left]
    exact fun E h1 h2 => h E ⟨h1.2, h2.2⟩

lemma ev_lower {m : ℕ → ℝ} (sel : Curve → ℕ) (P B : Curve → Prop) (g : ℕ → ℕ)
    (hg : Function.Injective g) (h : ∀ d E, sel E = g d → P E ∨ B E)
    (hs : ∀ d, HasDensity (fun E => sel E = d) (m d)) (hB : HasDensity B 0)
    (hm : HasSum (fun d => m (g d)) (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, 1 / 2 - ε < prop P N := by
  obtain ⟨K, hK⟩ := ((hm.tendsto_sum_nat).eventually
    (lt_mem_nhds (show 1 / 2 - ε / 2 < 1 / 2 by linarith))).exists
  have t1 : Tendsto (fun N => ∑ d ∈ Finset.range K, prop (fun E => sel E = g d) N) atTop
      (𝓝 (∑ d ∈ Finset.range K, m (g d))) := tendsto_finsetSum _ fun d _ => hs (g d)
  have t2 : Tendsto (prop B) atTop (𝓝 0) := hB
  filter_upwards [t1.eventually (lt_mem_nhds hK), t2.eventually (gt_mem_nhds (half_pos hε))]
    with N h1 h2
  have := lower sel P B g hg h K N
  linarith

theorem sol : ∀ p : ℕ, p.Prime →
    (HasSum (mass p) 1 ∧ HasSum (fun d => mass p (2 * d)) (1 / 2) ∧
      HasSum (fun d => mass p (2 * d + 1)) (1 / 2)) ∧
    HasSum (fun d => mass p d * (p : ℝ) ^ d) (∑ k ∈ p.divisors, (k : ℝ)) ∧
    ∀ (sel : Curve → ℕ) (w : Curve → ℤ),
      (∀ d, HasDensity (fun E => sel E = d) (mass p d)) →
      HasDensity (fun E => w E ≠ (-1) ^ sel E) 0 →
      HasDensity (fun E => w E = 1) (1 / 2) ∧ HasDensity (fun E => w E = -1) (1 / 2) := by
  intro p hp
  refine ⟨part1 hp.two_le, part2 hp, fun sel w hs hw => ?_⟩
  obtain ⟨-, he, ho⟩ := part1 hp.two_le
  have l1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, 1 / 2 - ε < prop (fun E => w E = 1) N := fun ε hε =>
    ev_lower sel _ _ (fun d => 2 * d) (fun x y h => by simpa using h)
      (fun d E h => by
        by_cases h' : w E = (-1) ^ sel E
        · left; rw [h', h]; simp
        · exact Or.inr h') hs hw he hε
  have l2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, 1 / 2 - ε < prop (fun E => w E = -1) N := fun ε hε =>
    ev_lower sel _ _ (fun d => 2 * d + 1) (fun x y h => by simpa using h)
      (fun d E h => by
        by_cases h' : w E = (-1) ^ sel E
        · left; rw [h', h]; simp [pow_succ]
        · exact Or.inr h') hs hw ho hε
  have u := upper (fun E => w E = 1) (fun E => w E = -1) (fun E h => by
    have := h.1.symm.trans h.2; norm_num at this)
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [l1 ε hε, l2 ε hε] with N h1 h2
    have := u N
    change |prop _ N - 1 / 2| < ε
    rw [abs_lt]; constructor <;> linarith
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [l1 ε hε, l2 ε hε] with N h1 h2
    have := u N
    change |prop _ N - 1 / 2| < ε
    rw [abs_lt]; constructor <;> linarith
end Pmo_109417_c2


theorem OMA.solution : type_of% @OMA.S_mo_109417_c2.main := Pmo_109417_c2.sol
