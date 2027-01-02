import OMAStatements.S_mo_251196_c2
import Mathlib

/-!
Proof of mo-251196-c2.

Adapts the 75-line finite omega-limit proof on main from proofs/mo-251196.lean by
@julianibarz (blob 7c7e810c08d2; first solved by @faddat, receipt /r/21383, and shortened
by @HesselTjeerdsma, PR #192193, commit 9193bbc7d5ec) for conjunct (i), then proves:
- (ii) Bullet 5 (and Bullet 1 = no): Ian Morris's squaring-map example z -> z^2 on Circle
  at x = Circle.exp (2 pi * sum_{k>=1} 2^(-k^2)) has forward omega-limit set equal to
  {1} union {Circle.exp (2 pi * 2^(-d)) | d >= 1}, which is countably infinite.
- (iii) Bullet 2: the continuous folded doubling map f(u + iv) = (2 u^2 - 1) + i (2 |u| v)
  on Circle satisfies f (fold z) = fold (z^2) for fold(u + iv) = u + i |v|; applying fold
  to a dense orbit of z -> z^2 yields forward omega-limit set equal to the closed upper
  semicircle {z | 0 <= z.im}, which has nonempty interior and is not all of Circle.
- (iv) Bullet 3: under z -> z^4, an explicit base-4 expansion interleaving all finite
  {0, 2}-words with well-isolated single digits 1 produces a hybrid forward omega-limit set
  K union P, the disjoint union of the base-4 {0, 2}-Cantor set K (closed, perfect,
  nonempty, nowhere dense, uncountable) and the countably infinite set P of isolated points
  {Circle.exp (2 pi / 4^(k+1)) | k in N}.
- (v) Homeomorphism follow-up: every homeomorphism of R has forward omega-limit sets of
  cardinality at most 2 (since h^[2] is strictly increasing), and every homeomorphism of
  Circle has forward omega-limit sets that are either finite (when a periodic point exists,
  by reducing to Circle \ {a} homeomorphic to R) or perfect and uncountable (when no
  periodic point exists, since any isolated point would yield a periodic boundary of a
  complementary arc).
-/

namespace OMA.S_mo_251196_c2_Proof

open Filter Function Set OMA.S_mo_251196_c2

/-! ### Common helpers -/

private noncomputable def buildSeq {P : ℕ → ℕ → Prop}
    (h : ∀ k N : ℕ, ∃ n, N ≤ n ∧ P k n) : ℕ → ℕ
  | 0 => Classical.choose (h 0 0)
  | k + 1 => Classical.choose (h (k + 1) (buildSeq h k + 1))

private lemma exists_strictMono_of_forall_exists {P : ℕ → ℕ → Prop}
    (h : ∀ k N : ℕ, ∃ n, N ≤ n ∧ P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  refine ⟨buildSeq h, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
  · have hge := (Classical.choose_spec (h (k + 1) (buildSeq h k + 1))).1
    have heq : buildSeq h (k + 1) = Classical.choose (h (k + 1) (buildSeq h k + 1)) := rfl
    omega
  · cases k with
    | zero => exact (Classical.choose_spec (h 0 0)).2
    | succ k => exact (Classical.choose_spec (h (k + 1) (buildSeq h k + 1))).2

private lemma mem_omegaLimit_iff_subseq {X : Type*} [MetricSpace X]
    (f : X → X) (x y : X) :
    y ∈ omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x} ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f^[φ k] x) atTop (nhds y) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  constructor
  · intro hfreq
    have hstep : ∀ (k N : ℕ), ∃ n, N ≤ n ∧ dist (f^[n] x) y < 1 / ((k : ℝ) + 1) := by
      intro k N
      exact (hfreq _ (Metric.ball_mem_nhds y (by positivity))).forall_exists_of_atTop N
    obtain ⟨φ, hφ, hdist⟩ := exists_strictMono_of_forall_exists hstep
    refine ⟨φ, hφ, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk => ?_⟩
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact (hdist k).trans_le (hle.trans hK.le)
  · rintro ⟨φ, hφ, htend⟩ s hs
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend hs)
    refine ⟨φ (max K N), ?_, hK (max K N) (le_max_left _ _)⟩
    exact (le_max_right K N).trans (hφ.id_le _)

private lemma mem_forwardLimit_iff_subseq (f : Circle → Circle) (x y : Circle) :
    y ∈ forwardLimit f x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ f^[φ k] x) atTop (nhds y) :=
  mem_omegaLimit_iff_subseq f x y

private lemma circle_exp_pow (t : ℝ) (n : ℕ) :
    (Circle.exp t) ^ n = Circle.exp ((n : ℝ) * t) := by
  induction n with
  | zero => simp [Circle.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← Circle.exp_add]
    congr 1
    push_cast
    ring

private lemma circle_exp_add_nat_two_pi (t : ℝ) (k : ℕ) :
    Circle.exp (2 * Real.pi * (t + (k : ℝ))) = Circle.exp (2 * Real.pi * t) := by
  rw [Circle.exp_eq_exp]
  refine ⟨(k : ℤ), ?_⟩
  push_cast
  ring

private lemma pow_iterate (d n : ℕ) (z : Circle) :
    (fun w : Circle ↦ w ^ d)^[n] z = z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ, pow_mul]

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  rw [Complex.norm_def, Real.sqrt_eq_one] at h
  simpa [Complex.normSq_apply, sq] using h

private lemma dist_circle_exp_le (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  show dist (Circle.exp a : ℂ) (Circle.exp b : ℂ) ≤ |a - b|
  rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp, Complex.norm_def]
  have hsq : Complex.normSq (Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)) ≤
      (a - b) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [Real.cos_sub_cos, Real.sin_sub_sin]
    have htrig : Real.sin ((a + b) / 2) ^ 2 + Real.cos ((a + b) / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hsin_le : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
      have h1 : |Real.sin ((a - b) / 2)| ^ 2 ≤ |(a - b) / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      simpa [sq_abs] using h1
    have hid : (-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)) *
        (-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)) +
        (2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2)) *
        (2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2)) =
        4 * Real.sin ((a - b) / 2) ^ 2 *
          (Real.sin ((a + b) / 2) ^ 2 + Real.cos ((a + b) / 2) ^ 2) := by ring
    rw [hid, htrig, mul_one]
    linarith
  calc Real.sqrt (Complex.normSq (Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)))
      ≤ Real.sqrt ((a - b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |a - b| := Real.sqrt_sq_eq_abs _

private lemma uncountable_of_inj_nat_bool {α : Type*} {s : Set α}
    (f : (ℕ → Bool) → α) (hr : Set.range f ⊆ s) (hi : Function.Injective f) :
    ¬ s.Countable := by
  classical
  intro hc
  have hne : s.Nonempty := ⟨f (fun _ => false), hr ⟨_, rfl⟩⟩
  obtain ⟨g, hg⟩ := hc.exists_eq_range hne
  let b : ℕ → Bool := fun n =>
    if h : ∃ c : ℕ → Bool, f c = g n then !(Classical.choose h n) else true
  have hfb : f b ∈ Set.range g := by
    rw [← hg]
    exact hr ⟨b, rfl⟩
  obtain ⟨n, hn⟩ := hfb
  have hex : ∃ c : ℕ → Bool, f c = g n := ⟨b, hn.symm⟩
  have hch : Classical.choose hex = b := hi ((Classical.choose_spec hex).trans hn)
  have hbn : b n = !(b n) := by
    change (if h : ∃ c : ℕ → Bool, f c = g n then !(Classical.choose h n) else true) = !(b n)
    rw [dif_pos hex, hch]
  cases hb : b n <;> simp [hb] at hbn

/-! ### Part 1: Bullet 4 (parent theorem verbatim) -/

private lemma part1_finite_orbit : ∀ (f : Circle → Circle), Continuous f → ∀ x : Circle,
    (forwardLimit f x).Finite →
    ∃ (a : Circle) (p : ℕ), 0 < p ∧ f^[p] a = a ∧
      forwardLimit f x = Set.range (fun n : ℕ ↦ f^[n] a) := by
  intro f hf x hfinite
  let L := forwardLimit f x
  let orbit (n : ℕ) := f^[n] x
  have hnonempty : L.Nonempty :=
    nonempty_omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x} (singleton_nonempty x)
  have hinvariant : MapsTo f L L := by
    refine (mapsTo_omegaLimit (f := atTop) (ϕ := fun n : ℕ ↦ f^[n])
      (ϕ' := fun n : ℕ ↦ f^[n + 1]) {x}
      (mapsTo_id {x}) (fun n y ↦ (iterate_succ_apply' f n y).symm) hf).mono_right ?_
    exact omegaLimit_subset_of_tendsto (fun n : ℕ ↦ f^[n]) {x} (tendsto_add_atTop_nat 1)
  obtain ⟨b, hb⟩ := hnonempty
  have hbIter (n : ℕ) : f^[n] b ∈ L := (hinvariant.iterate n) hb
  have : Finite L := hfinite
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨f^[n] b, hbIter n⟩ : L))
  have heq' : f^[i] b = f^[j] b := congrArg Subtype.val heq
  have hperiod {m n : ℕ} (hlt : m < n) (h : f^[m] b = f^[n] b) :
      ∃ (a : Circle) (p : ℕ), a ∈ L ∧ 0 < p ∧ f^[p] a = a := by
    refine ⟨f^[m] b, n - m, hbIter m, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, h]
  obtain ⟨a, p, ha, hp, hpa⟩ := (lt_or_gt_of_ne hij).elim
    (fun h ↦ hperiod h heq') (fun h ↦ hperiod h heq'.symm)
  refine ⟨a, p, hp, hpa, ?_⟩
  let C := range (fun n : ℕ ↦ f^[n] a)
  have haC : a ∈ C := ⟨0, rfl⟩
  have hCL : C ⊆ L := by
    rintro _ ⟨n, rfl⟩
    exact (hinvariant.iterate n) ha
  have hCC : MapsTo f C C := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, iterate_succ_apply' f n a⟩
  obtain ⟨U, V, hU, hV, hCU, hLV, hUV⟩ :=
    normal_separation (hfinite.subset hCL).isClosed
      (hfinite.subset (sdiff_subset : L \ C ⊆ L)).isClosed disjoint_sdiff_right
  let W := (U ∩ f ⁻¹' U) ∪ V
  have hW : IsOpen W := (hU.inter (hU.preimage hf)).union hV
  have hLW : L ⊆ W := by
    intro y hy
    by_cases hyC : y ∈ C
    · exact Or.inl ⟨hCU hyC, hCU (hCC hyC)⟩
    · exact Or.inr (hLV ⟨hy, hyC⟩)
  have hEventually : ∀ᶠ n in atTop, orbit n ∈ W := by
    filter_upwards [eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop
      (fun n : ℕ ↦ f^[n]) {x} hW hLW] with n hn
    exact hn (mem_singleton x)
  have hFrequently (y : Circle) (hy : y ∈ L) (A : Set Circle)
      (hA : IsOpen A) (hyA : y ∈ A) : ∃ᶠ n in atTop, orbit n ∈ A :=
    mapClusterPt_iff_frequently.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ f^[n]) x y).mp hy)
      A (hA.mem_nhds hyA)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  obtain ⟨m, hm, hmU⟩ := (hFrequently a ha U hU (hCU haC)).forall_exists_of_atTop N
  have hTail (k : ℕ) (hk : m ≤ k) : orbit k ∈ U := by
    induction k, hk using Nat.le_induction with
    | base => exact hmU
    | succ k hk ih =>
        rcases hN k (hm.trans hk) with hkU | hkV
        · change f^[k + 1] x ∈ U
          rw [iterate_succ_apply']
          exact hkU.2
        · exact (Set.disjoint_left.mp hUV ih hkV).elim
  apply Subset.antisymm _ hCL
  intro y hy
  by_contra hyC
  obtain ⟨k, hk, hkV⟩ := (hFrequently y hy V hV (hLV ⟨hy, hyC⟩)).forall_exists_of_atTop m
  exact Set.disjoint_left.mp hUV (hTail k hk) hkV

/-! ### Part 2: Bullet 5 (countably infinite omega-limit set for z -> z^2) -/

private noncomputable def alphaSq : ℝ := ∑' k : ℕ, (1 / 2 : ℝ) ^ ((k + 1) ^ 2)

private lemma summable_alphaSq : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((k + 1) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (summable_geometric_two)
  have hk : k ≤ (k + 1) ^ 2 := by nlinarith
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hk

private noncomputable def tailSq (m : ℕ) : ℝ :=
  ∑' r : ℕ, (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((Nat.sqrt m + 2 + r) ^ 2)

private lemma tailSq_bounds (m : ℕ) :
    0 ≤ tailSq m ∧ tailSq m ≤ (1 / 2 : ℝ) ^ (2 * Nat.sqrt m + 1) := by
  set j := Nat.sqrt m
  have hmlt : m < (j + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  have hterm : ∀ r : ℕ,
      (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((j + 2 + r) ^ 2) ≤
        (1 / 2 : ℝ) ^ (2 * j + 2) * (1 / 2 : ℝ) ^ r := by
    intro r
    have hexp : m + (2 * j + 2 + r) ≤ (j + 2 + r) ^ 2 := by
      have : (j + 1) ^ 2 + (2 * j + 2 + r) ≤ (j + 2 + r) ^ 2 := by nlinarith
      omega
    have hpow : (1 / 2 : ℝ) ^ ((j + 2 + r) ^ 2) ≤ (1 / 2 : ℝ) ^ (m + (2 * j + 2 + r)) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hexp
    calc (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((j + 2 + r) ^ 2)
        ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + (2 * j + 2 + r)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ (2 * j + 2) * (1 / 2 : ℝ) ^ r) := by
          rw [pow_add, pow_add]; ring
      _ = (1 / 2 : ℝ) ^ (2 * j + 2) * (1 / 2 : ℝ) ^ r := by
          rw [← mul_pow]; norm_num
  have hsum_dom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (2 * j + 2) * (1 / 2 : ℝ) ^ r) :=
    summable_geometric_two.mul_left _
  have hsum_tail : Summable (fun r : ℕ ↦ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((j + 2 + r) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hsum_dom
  constructor
  · exact tsum_nonneg fun _ => by positivity
  · calc tailSq m
        ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (2 * j + 2) * (1 / 2 : ℝ) ^ r :=
          hsum_tail.tsum_le_tsum hterm hsum_dom
      _ = (1 / 2 : ℝ) ^ (2 * j + 2) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ (2 * j + 2) * 2 := by rw [tsum_geometric_two]
      _ = (1 / 2 : ℝ) ^ (2 * j + 1) := by rw [pow_succ]; ring

private lemma iterate_sq_alphaSq (m : ℕ) :
    (fun z : Circle ↦ z ^ 2)^[m] (Circle.exp (2 * Real.pi * alphaSq)) =
      Circle.exp (2 * Real.pi * ((1 / 2 : ℝ) ^ ((Nat.sqrt m + 1) ^ 2 - m) + tailSq m)) := by
  set j := Nat.sqrt m
  have hjm : j ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
  have hmlt : m < (j + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  rw [pow_iterate, circle_exp_pow]
  have hmul_sum : ((2 ^ m : ℕ) : ℝ) * (2 * Real.pi * alphaSq) =
      2 * Real.pi * ((2 : ℝ) ^ m * alphaSq) := by push_cast; ring
  rw [hmul_sum]
  have hsplit := summable_alphaSq.sum_add_tsum_nat_add (j + 1)
  have hsplit2 : alphaSq =
      (∑ k ∈ Finset.range j, (1 / 2 : ℝ) ^ ((k + 1) ^ 2)) +
      (1 / 2 : ℝ) ^ ((j + 1) ^ 2) +
      (∑' r : ℕ, (1 / 2 : ℝ) ^ ((j + 1 + r + 1) ^ 2)) := by
    unfold alphaSq
    rw [← hsplit, Finset.sum_range_succ]
    have hcomm : (∑' r : ℕ, (1 / 2 : ℝ) ^ ((r + (j + 1) + 1) ^ 2)) =
        ∑' r : ℕ, (1 / 2 : ℝ) ^ ((j + 1 + r + 1) ^ 2) :=
      tsum_congr fun r => by rw [add_comm r (j + 1)]
    rw [hcomm]
  have hscaled : (2 : ℝ) ^ m * alphaSq =
      ((1 / 2 : ℝ) ^ ((j + 1) ^ 2 - m) + tailSq m) +
      ((∑ k ∈ Finset.range j, 2 ^ (m - (k + 1) ^ 2) : ℕ) : ℝ) := by
    rw [hsplit2, mul_add, mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hfin : ∑ k ∈ Finset.range j, (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((k + 1) ^ 2) =
        ((∑ k ∈ Finset.range j, 2 ^ (m - (k + 1) ^ 2) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k + 1 ≤ j := Finset.mem_range.mp hk
      have hle : (k + 1) ^ 2 ≤ m := (Nat.pow_le_pow_left hkj 2).trans hjm
      have hEq : m = (m - (k + 1) ^ 2) + (k + 1) ^ 2 := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hEq, pow_add]
      rw [mul_assoc, ← mul_pow]
      norm_num
    have hmid : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((j + 1) ^ 2) =
        (1 / 2 : ℝ) ^ ((j + 1) ^ 2 - m) := by
      have hEq : (j + 1) ^ 2 = m + ((j + 1) ^ 2 - m) := (Nat.add_sub_cancel' hmlt.le).symm
      conv_lhs => rw [hEq, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    have htail : (∑' r : ℕ, (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((j + 1 + r + 1) ^ 2)) = tailSq m := by
      unfold tailSq
      refine tsum_congr fun r => ?_
      congr 3
      omega
    rw [hfin, hmid, htail]
    ring
  rw [hscaled]
  exact circle_exp_add_nat_two_pi _ _

private lemma tendsto_tailSq_comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ tailSq (φ k)) atTop (nhds 0) := by
  refine squeeze_zero (fun k => (tailSq_bounds (φ k)).1) (fun k => (tailSq_bounds (φ k)).2) ?_
  have hsq : Tendsto (fun k ↦ 2 * Nat.sqrt (φ k) + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun k hk => ?_⟩
    have h1 : b ^ 2 ≤ φ k := hk.trans (hφ.id_le k)
    have h2 : b ≤ Nat.sqrt (φ k) := Nat.le_sqrt.mpr (by simpa [sq] using h1)
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).comp hsq

private lemma part2_countable_infinite :
    ∃ (f : Circle → Circle) (x : Circle), Continuous f ∧
      (forwardLimit f x).Countable ∧ (forwardLimit f x).Infinite ∧
      forwardLimit f x =
        {1} ∪ Set.range (fun d : ℕ ↦ Circle.exp (2 * Real.pi * (1 / 2 : ℝ) ^ (d + 1))) := by
  let f : Circle → Circle := fun z ↦ z ^ 2
  let x : Circle := Circle.exp (2 * Real.pi * alphaSq)
  let target : Set Circle :=
    {1} ∪ Set.range (fun d : ℕ ↦ Circle.exp (2 * Real.pi * (1 / 2 : ℝ) ^ (d + 1)))
  have hcont : Continuous f := continuous_pow 2
  have heq : forwardLimit f x = target := by
    ext y
    constructor
    · intro hy
      obtain ⟨φ, hφ, htend⟩ := (mem_forwardLimit_iff_subseq f x y).mp hy
      have htail := tendsto_tailSq_comp hφ
      let gap : ℕ → ℕ := fun k ↦ (Nat.sqrt (φ k) + 1) ^ 2 - φ k
      have hgap_pos : ∀ k, 1 ≤ gap k := fun k => by
        have hlt : φ k < (Nat.sqrt (φ k) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (φ k)
        dsimp only [gap]
        omega
      by_cases hbdd : ∃ D : ℕ, ∀ k, gap k ≤ D
      · obtain ⟨D, hD⟩ := hbdd
        have hinf : ∃ d ∈ Finset.range (D + 1), {k : ℕ | gap k = d}.Infinite := by
          have hunion : (⋃ d ∈ (Finset.range (D + 1) : Set ℕ), {k : ℕ | gap k = d}) = Set.univ := by
            ext k
            simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
            exact ⟨gap k, Nat.lt_succ_of_le (hD k), rfl⟩
          have hfin : (Finset.range (D + 1) : Set ℕ).Finite := Finset.finite_toSet _
          by_contra hall
          push Not at hall
          have hfin_u : (Set.univ : Set ℕ).Finite := by
            rw [← hunion]
            exact hfin.biUnion fun d hd => hall d hd
          exact Set.infinite_univ hfin_u
        obtain ⟨d, _, hd_inf⟩ := hinf
        have hstep : ∀ (_r N : ℕ), ∃ k, N ≤ k ∧ gap k = d := fun _ N => by
          obtain ⟨k, hk, hkn⟩ := hd_inf.exists_gt N
          exact ⟨k, hkn.le, hk⟩
        obtain ⟨sub, hsub_mono, hsub_eq⟩ := exists_strictMono_of_forall_exists hstep
        have hd1 : 1 ≤ d := hsub_eq 0 ▸ hgap_pos (sub 0)
        have ht1 : Tendsto (fun r ↦ f^[φ (sub r)] x) atTop (nhds y) :=
          htend.comp hsub_mono.tendsto_atTop
        have ht2 : Tendsto (fun r ↦ f^[φ (sub r)] x) atTop
            (nhds (Circle.exp (2 * Real.pi * (1 / 2 : ℝ) ^ d))) := by
          have harg : Tendsto (fun r ↦ 2 * Real.pi * ((1 / 2 : ℝ) ^ d + tailSq (φ (sub r))))
              atTop (nhds (2 * Real.pi * ((1 / 2 : ℝ) ^ d + 0))) :=
            (tendsto_const_nhds.add (htail.comp hsub_mono.tendsto_atTop)).const_mul _
          rw [add_zero] at harg
          have hexp := Circle.exp.continuous.continuousAt.tendsto.comp harg
          refine hexp.congr fun r => ?_
          change Circle.exp (2 * Real.pi * ((1 / 2 : ℝ) ^ d + tailSq (φ (sub r)))) =
            f^[φ (sub r)] x
          rw [iterate_sq_alphaSq, ← hsub_eq r]
        have hy_eq : y = Circle.exp (2 * Real.pi * (1 / 2 : ℝ) ^ d) := tendsto_nhds_unique ht1 ht2
        right
        refine ⟨d - 1, ?_⟩
        dsimp only
        rw [Nat.sub_add_cancel hd1, hy_eq]
      · push Not at hbdd
        have hstep : ∀ (r N : ℕ), ∃ k, N ≤ k ∧ r ≤ gap k := by
          intro r N
          by_contra hno
          push Not at hno
          let D := max r (Finset.sup (Finset.range N) gap)
          obtain ⟨k, hk⟩ := hbdd D
          by_cases hkN : k < N
          · have hle : gap k ≤ Finset.sup (Finset.range N) gap :=
              Finset.le_sup (f := gap) (Finset.mem_range.mpr hkN)
            have : gap k ≤ D := hle.trans (le_max_right _ _)
            omega
          · have hlt := hno k (by omega)
            have : gap k ≤ D := hlt.le.trans (le_max_left _ _)
            omega
        obtain ⟨sub, hsub_mono, hsub_gap⟩ := exists_strictMono_of_forall_exists hstep
        have hpow0 : Tendsto (fun r ↦ (1 / 2 : ℝ) ^ (gap (sub r))) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (Filter.tendsto_atTop_mono hsub_gap tendsto_id)
        have harg : Tendsto (fun r ↦ 2 * Real.pi * ((1 / 2 : ℝ) ^ (gap (sub r)) + tailSq (φ (sub r))))
            atTop (nhds (2 * Real.pi * (0 + 0))) :=
          (hpow0.add (htail.comp hsub_mono.tendsto_atTop)).const_mul _
        simp only [add_zero, mul_zero] at harg
        have ht2 : Tendsto (fun r ↦ f^[φ (sub r)] x) atTop (nhds (1 : Circle)) := by
          have hexp := Circle.exp.continuous.continuousAt.tendsto.comp harg
          rw [Circle.exp_zero] at hexp
          exact hexp.congr fun r => (iterate_sq_alphaSq (φ (sub r))).symm
        have ht1 : Tendsto (fun r ↦ f^[φ (sub r)] x) atTop (nhds y) :=
          htend.comp hsub_mono.tendsto_atTop
        left
        exact tendsto_nhds_unique ht1 ht2
    · rintro (rfl | ⟨d, rfl⟩)
      · rw [mem_forwardLimit_iff_subseq]
        have hmono_sq : StrictMono (fun j : ℕ ↦ (j + 1) ^ 2) :=
          strictMono_nat_of_lt_succ fun j => by
            have : j + 1 < j + 1 + 1 := by omega
            exact Nat.pow_lt_pow_left this (by norm_num)
        refine ⟨fun j ↦ (j + 1) ^ 2, hmono_sq, ?_⟩
        have htail := tendsto_tailSq_comp hmono_sq
        have hgap : ∀ j : ℕ, (Nat.sqrt ((j + 1) ^ 2) + 1) ^ 2 - (j + 1) ^ 2 = 2 * j + 3 := fun j => by
          have hs : Nat.sqrt ((j + 1) ^ 2) = j + 1 := by rw [sq, Nat.sqrt_eq]
          rw [hs]
          have h1 : (j + 1 + 1) ^ 2 = (j + 1) ^ 2 + (2 * j + 3) := by ring
          omega
        have hpow0 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (2 * j + 3)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (Filter.tendsto_atTop_mono (fun j => by omega : ∀ j, j ≤ 2 * j + 3) tendsto_id)
        have harg : Tendsto (fun j ↦ 2 * Real.pi * ((1 / 2 : ℝ) ^ (2 * j + 3) + tailSq ((j + 1) ^ 2)))
            atTop (nhds (2 * Real.pi * (0 + 0))) := (hpow0.add htail).const_mul _
        simp only [add_zero, mul_zero] at harg
        have hexp := Circle.exp.continuous.continuousAt.tendsto.comp harg
        rw [Circle.exp_zero] at hexp
        exact hexp.congr fun j => by
          change Circle.exp (2 * Real.pi * ((1 / 2 : ℝ) ^ (2 * j + 3) + tailSq ((j + 1) ^ 2))) =
            f^[(j + 1) ^ 2] x
          rw [iterate_sq_alphaSq, hgap j]
      · rw [mem_forwardLimit_iff_subseq]
        let φ : ℕ → ℕ := fun j ↦ (j + d + 2) ^ 2 - (d + 1)
        have hle_sq : ∀ j : ℕ, d + 1 ≤ (j + d + 2) ^ 2 := fun j => by
          have h1 : d + 1 ≤ j + d + 2 := by omega
          have h2 : j + d + 2 ≤ (j + d + 2) * (j + d + 2) := Nat.le_mul_self _
          simpa [sq] using h1.trans h2
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
          dsimp only [φ]
          have h1 := hle_sq j
          have h2 : (j + d + 2) ^ 2 < (j + 1 + d + 2) ^ 2 :=
            Nat.pow_lt_pow_left (by omega) (by norm_num)
          omega
        have hsqrt : ∀ j, Nat.sqrt (φ j) = j + d + 1 := fun j => by
          symm
          rw [Nat.eq_sqrt]
          dsimp only [φ]
          have h1 := hle_sq j
          have hlow : (j + d + 1) * (j + d + 1) + (d + 1) ≤ (j + d + 2) ^ 2 := by
            have : (j + d + 2) ^ 2 = (j + d + 1) * (j + d + 1) + (2 * (j + d + 1) + 1) := by ring
            omega
          have hhi : (j + d + 2) ^ 2 = (j + d + 1 + 1) * (j + d + 1 + 1) := by ring
          omega
        have hgap : ∀ j, (Nat.sqrt (φ j) + 1) ^ 2 - φ j = d + 1 := fun j => by
          rw [hsqrt j]
          dsimp only [φ]
          have h1 := hle_sq j
          have h2 : j + d + 1 + 1 = j + d + 2 := by omega
          rw [h2]
          omega
        have htail := tendsto_tailSq_comp hφ_mono
        have harg : Tendsto (fun j ↦ 2 * Real.pi * ((1 / 2 : ℝ) ^ (d + 1) + tailSq (φ j)))
            atTop (nhds (2 * Real.pi * ((1 / 2 : ℝ) ^ (d + 1) + 0))) :=
          (tendsto_const_nhds.add htail).const_mul _
        rw [add_zero] at harg
        have hexp := Circle.exp.continuous.continuousAt.tendsto.comp harg
        refine ⟨φ, hφ_mono, hexp.congr fun j => ?_⟩
        change Circle.exp (2 * Real.pi * ((1 / 2 : ℝ) ^ (d + 1) + tailSq (φ j))) = f^[φ j] x
        rw [iterate_sq_alphaSq, hgap j]
  refine ⟨f, x, hcont, ?_, ?_, heq⟩
  · rw [heq]
    exact (Set.countable_singleton (1 : Circle)).union (Set.countable_range _)
  · rw [heq]
    refine Set.Infinite.mono Set.subset_union_right ?_
    refine Set.infinite_range_of_injective fun d₁ d₂ h => ?_
    rw [Circle.exp_eq_exp] at h
    obtain ⟨m, hm⟩ := h
    have h1 : 0 < (1 / 2 : ℝ) ^ (d₁ + 1) ∧ (1 / 2 : ℝ) ^ (d₁ + 1) ≤ 1 / 2 :=
      ⟨by positivity, by
        calc (1 / 2 : ℝ) ^ (d₁ + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 2 := pow_one _⟩
    have h2 : 0 < (1 / 2 : ℝ) ^ (d₂ + 1) ∧ (1 / 2 : ℝ) ^ (d₂ + 1) ≤ 1 / 2 :=
      ⟨by positivity, by
        calc (1 / 2 : ℝ) ^ (d₂ + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 2 := pow_one _⟩
    have hm0 : m = 0 := by
      have hm_eq : (1 / 2 : ℝ) ^ (d₁ + 1) - (1 / 2 : ℝ) ^ (d₂ + 1) = (m : ℝ) := by
        have : 2 * Real.pi * ((1 / 2 : ℝ) ^ (d₁ + 1) - (1 / 2 : ℝ) ^ (d₂ + 1) - (m : ℝ)) = 0 := by
          linarith
        have h2pi : 2 * Real.pi ≠ 0 := by positivity
        linarith [(mul_eq_zero.mp this).resolve_left h2pi]
      have hlt1 : |(m : ℝ)| < 1 := by
        rw [← hm_eq, abs_lt]
        constructor <;> linarith
      have hm_int : -1 < m ∧ m < 1 := by
        rw [abs_lt] at hlt1
        exact ⟨by exact_mod_cast hlt1.1, by exact_mod_cast hlt1.2⟩
      omega
    subst hm0
    have heq_pow : (1 / 2 : ℝ) ^ (d₁ + 1) = (1 / 2 : ℝ) ^ (d₂ + 1) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have : 2 * Real.pi * ((1 / 2 : ℝ) ^ (d₁ + 1)) = 2 * Real.pi * ((1 / 2 : ℝ) ^ (d₂ + 1)) := by
        linarith
      exact mul_left_cancel₀ h2pi this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (1 / 2 : ℝ) ^ (d₂ + 1) < (1 / 2 : ℝ) ^ (d₁ + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith
    · have : (1 / 2 : ℝ) ^ (d₁ + 1) < (1 / 2 : ℝ) ^ (d₂ + 1) :=
        pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith

/-! ### Part 3: Bullet 2 (nonempty interior, not the whole circle) -/

private noncomputable def foldCircle (z : Circle) : Circle :=
  ⟨⟨(z : ℂ).re, |(z : ℂ).im|⟩, by
    change (⟨(z : ℂ).re, |(z : ℂ).im|⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one]
    have hz := circle_re_sq_add_im_sq z
    simp only [Complex.normSq_apply]
    have habs : |(z : ℂ).im| * |(z : ℂ).im| = (z : ℂ).im ^ 2 := by rw [← sq, sq_abs]
    nlinarith⟩

private noncomputable def foldedDouble (z : Circle) : Circle :=
  ⟨⟨2 * (z : ℂ).re ^ 2 - 1, 2 * |(z : ℂ).re| * (z : ℂ).im⟩, by
    change (⟨2 * (z : ℂ).re ^ 2 - 1, 2 * |(z : ℂ).re| * (z : ℂ).im⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one]
    have hz := circle_re_sq_add_im_sq z
    simp only [Complex.normSq_apply]
    have habs : |(z : ℂ).re| ^ 2 = (z : ℂ).re ^ 2 := sq_abs _
    nlinarith⟩

private lemma continuous_foldCircle : Continuous foldCircle := by
  have hre : Continuous (fun z : Circle ↦ (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Circle ↦ (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hval : Continuous (fun z : Circle ↦ (foldCircle z : ℂ)) :=
    ((Complex.continuous_ofReal.comp hre).add
      ((Complex.continuous_ofReal.comp (continuous_abs.comp him)).mul
        (continuous_const : Continuous (fun _ : Circle ↦ Complex.I)))).congr
      fun z => by apply Complex.ext <;> simp [foldCircle]
  exact hval.subtype_mk _

private lemma continuous_foldedDouble : Continuous foldedDouble := by
  have hre : Continuous (fun z : Circle ↦ (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous (fun z : Circle ↦ (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have h1 : Continuous (fun z : Circle ↦ 2 * (z : ℂ).re ^ 2 - 1) :=
    (continuous_const.mul (hre.pow 2)).sub continuous_const
  have h2 : Continuous (fun z : Circle ↦ 2 * |(z : ℂ).re| * (z : ℂ).im) :=
    (continuous_const.mul (continuous_abs.comp hre)).mul him
  have hval : Continuous (fun z : Circle ↦ (foldedDouble z : ℂ)) :=
    ((Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp h2).mul
        (continuous_const : Continuous (fun _ : Circle ↦ Complex.I)))).congr
      fun z => by
        apply Complex.ext
        · simp [foldedDouble, -Complex.ofReal_pow]
        · simp [foldedDouble, -Complex.ofReal_pow]
  exact hval.subtype_mk _

private lemma foldedDouble_foldCircle (z : Circle) :
    foldedDouble (foldCircle z) = foldCircle (z ^ 2) := by
  apply Subtype.ext
  apply Complex.ext
  · have hz := circle_re_sq_add_im_sq z
    simp only [foldedDouble, foldCircle, sq, Circle.coe_mul, Complex.mul_re]
    linarith
  · simp only [foldedDouble, foldCircle, sq, Circle.coe_mul, Complex.mul_im]
    rw [show (z : ℂ).re * (z : ℂ).im + (z : ℂ).im * (z : ℂ).re = 2 * ((z : ℂ).re * (z : ℂ).im) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    ring

private lemma foldedDouble_iterate_foldCircle (n : ℕ) (z : Circle) :
    foldedDouble^[n] (foldCircle z) = foldCircle ((fun w : Circle ↦ w ^ 2)^[n] z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, foldedDouble_foldCircle]

private def denseM (j : ℕ) : ℕ := (Nat.unpair (Nat.unpair j).1).1

private def denseP (j : ℕ) : ℕ := (Nat.unpair (Nat.unpair j).1).2 % 2 ^ (denseM j + 1)

private def denseOff : ℕ → ℕ
  | 0 => 0
  | j + 1 => denseOff j + (denseM j + 1) + (j + 2)

private lemma denseOff_strictMono : StrictMono denseOff :=
  strictMono_nat_of_lt_succ fun j => by simp only [denseOff]; omega

private lemma denseOff_le_sub (i j : ℕ) (hij : i < j) :
    denseOff i + (denseM i + 1) ≤ denseOff j := by
  have h1 : denseOff i + (denseM i + 1) ≤ denseOff (i + 1) := by simp only [denseOff]; omega
  exact h1.trans (denseOff_strictMono.monotone hij)

private lemma denseOff_tail_gap (j r : ℕ) :
    denseOff j + (denseM j + 1) + (j + 2) + r ≤ denseOff (j + 1 + r) := by
  induction r with
  | zero => simp only [denseOff, add_zero]; omega
  | succ r ih =>
    have hstep : denseOff (j + 1 + r) + 1 ≤ denseOff (j + 1 + (r + 1)) :=
      denseOff_strictMono (by omega)
    omega

private noncomputable def alphaDense : ℝ :=
  ∑' j : ℕ, (denseP j : ℝ) / (2 : ℝ) ^ (denseOff j + (denseM j + 1))

private lemma denseP_lt (j : ℕ) : denseP j < 2 ^ (denseM j + 1) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private lemma summable_alphaDense :
    Summable (fun j : ℕ ↦ (denseP j : ℝ) / (2 : ℝ) ^ (denseOff j + (denseM j + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) summable_geometric_two
  have hp : (denseP j : ℝ) ≤ (2 : ℝ) ^ (denseM j + 1) := by
    exact_mod_cast (denseP_lt j).le
  have hj : j ≤ denseOff j := denseOff_strictMono.id_le j
  calc (denseP j : ℝ) / (2 : ℝ) ^ (denseOff j + (denseM j + 1))
      ≤ (2 : ℝ) ^ (denseM j + 1) / ((2 : ℝ) ^ (denseOff j) * (2 : ℝ) ^ (denseM j + 1)) := by
        rw [pow_add]
        exact div_le_div_of_nonneg_right hp (by positivity)
    _ = (1 / 2 : ℝ) ^ (denseOff j) := by
        rw [div_mul_cancel_right₀ (by positivity : (2 : ℝ) ^ (denseM j + 1) ≠ 0), one_div, inv_pow]
    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) hj

private lemma dense_orbit_double :
    forwardLimit (fun w : Circle ↦ w ^ 2) (Circle.exp (2 * Real.pi * alphaDense)) = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  obtain ⟨t, ht0, ht1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ Circle.exp (2 * Real.pi * t) = z := by
    let θ := Complex.arg (z : ℂ)
    have hθ := Complex.arg_mem_Ioc (z : ℂ)
    have hpi := Real.pi_pos
    by_cases hnonneg : 0 ≤ θ
    · refine ⟨θ / (2 * Real.pi), div_nonneg hnonneg (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [hθ.2]), ?_⟩
      rw [mul_div_cancel₀ _ (by positivity)]
      apply Subtype.ext
      rw [Circle.coe_exp]
      have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at h
      exact h
    · refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi),
        div_nonneg (by linarith [hθ.1]) (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_add, Circle.exp_two_pi, mul_one]
      apply Subtype.ext
      rw [Circle.coe_exp]
      have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at h
      exact h
  rw [forwardLimit, mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  rw [Filter.frequently_atTop]
  intro N
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < 4 * Real.pi))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set p : ℕ := ⌊t * (2 : ℝ) ^ (m + 1)⌋₊
  have hp_lt : p < 2 ^ (m + 1) := by
    have hlt : t * (2 : ℝ) ^ (m + 1) < ((2 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)]
    exact (Nat.floor_lt (by positivity)).mpr hlt
  have htp : |t - (p : ℝ) / (2 : ℝ) ^ (m + 1)| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have h1 : (p : ℝ) ≤ t * (2 : ℝ) ^ (m + 1) := Nat.floor_le (by positivity)
    have h2 : t * (2 : ℝ) ^ (m + 1) < (p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hrew : t - (p : ℝ) / (2 : ℝ) ^ (m + 1) =
        (t * (2 : ℝ) ^ (m + 1) - (p : ℝ)) / (2 : ℝ) ^ (m + 1) := by
      field_simp [hpow.ne']
    rw [hrew, abs_div, abs_of_pos hpow, one_div_pow, div_le_div_iff_of_pos_right hpow, abs_le]
    constructor <;> linarith
  set j : ℕ := Nat.pair (Nat.pair m p) (max N m)
  have hj_ge_N : N ≤ j := (le_max_left N m).trans (Nat.right_le_pair _ _)
  have hj_ge_m : m ≤ j := (le_max_right N m).trans (Nat.right_le_pair _ _)
  have hMj : denseM j = m := by simp [denseM, j, Nat.unpair_pair]
  have hPj : denseP j = p := by
    simp [denseP, hMj, j, Nat.unpair_pair, Nat.mod_eq_of_lt hp_lt]
  refine ⟨denseOff j, hj_ge_N.trans (denseOff_strictMono.id_le j), hball ?_⟩
  rw [Metric.mem_ball, pow_iterate, circle_exp_pow]
  have hmul : ((2 ^ denseOff j : ℕ) : ℝ) * (2 * Real.pi * alphaDense) =
      2 * Real.pi * ((2 : ℝ) ^ denseOff j * alphaDense) := by push_cast; ring
  rw [hmul]
  have hsplit := summable_alphaDense.sum_add_tsum_nat_add (j + 1)
  let tail : ℝ := ∑' r : ℕ, (2 : ℝ) ^ denseOff j *
    ((denseP (j + 1 + r) : ℝ) / (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1)))
  have hscaled : (2 : ℝ) ^ denseOff j * alphaDense =
      ((p : ℝ) / (2 : ℝ) ^ (m + 1) + tail) +
      ((∑ i ∈ Finset.range j, denseP i * 2 ^ (denseOff j - (denseOff i + (denseM i + 1))) : ℕ) : ℝ) := by
    have h2 : alphaDense =
        (∑ i ∈ Finset.range j, (denseP i : ℝ) / (2 : ℝ) ^ (denseOff i + (denseM i + 1))) +
        (denseP j : ℝ) / (2 : ℝ) ^ (denseOff j + (denseM j + 1)) +
        (∑' r : ℕ, (denseP (j + 1 + r) : ℝ) / (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1))) := by
      unfold alphaDense
      rw [← hsplit, Finset.sum_range_succ]
      have hc : (∑' r : ℕ, (denseP (r + (j + 1)) : ℝ) /
          (2 : ℝ) ^ (denseOff (r + (j + 1)) + (denseM (r + (j + 1)) + 1))) =
          ∑' r : ℕ, (denseP (j + 1 + r) : ℝ) /
          (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1)) :=
        tsum_congr fun r => by rw [add_comm r (j + 1)]
      rw [hc]
    rw [h2, mul_add, mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hfin : ∑ i ∈ Finset.range j,
        (2 : ℝ) ^ denseOff j * ((denseP i : ℝ) / (2 : ℝ) ^ (denseOff i + (denseM i + 1))) =
        ((∑ i ∈ Finset.range j, denseP i * 2 ^ (denseOff j - (denseOff i + (denseM i + 1))) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle := denseOff_le_sub i j (Finset.mem_range.mp hi)
      have hEq : denseOff j = (denseOff j - (denseOff i + (denseM i + 1))) +
          (denseOff i + (denseM i + 1)) := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hEq, pow_add]
      field_simp
    have hmid : (2 : ℝ) ^ denseOff j * ((denseP j : ℝ) / (2 : ℝ) ^ (denseOff j + (denseM j + 1))) =
        (p : ℝ) / (2 : ℝ) ^ (m + 1) := by
      rw [hMj, hPj, pow_add]
      field_simp
    rw [hfin, hmid]
    ring
  rw [hscaled, circle_exp_add_nat_two_pi]
  have htail_bd : 0 ≤ tail ∧ tail ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    have hterm : ∀ r : ℕ,
        (2 : ℝ) ^ denseOff j *
          ((denseP (j + 1 + r) : ℝ) / (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1))) ≤
          (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ r := by
      intro r
      have hp' : (denseP (j + 1 + r) : ℝ) ≤ (2 : ℝ) ^ (denseM (j + 1 + r) + 1) := by
        exact_mod_cast (denseP_lt (j + 1 + r)).le
      have hgap := denseOff_tail_gap j r
      have hle : denseOff j + (j + 2 + r) ≤ denseOff (j + 1 + r) := by omega
      calc (2 : ℝ) ^ denseOff j *
            ((denseP (j + 1 + r) : ℝ) / (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1)))
          ≤ (2 : ℝ) ^ denseOff j *
            ((2 : ℝ) ^ (denseM (j + 1 + r) + 1) /
              ((2 : ℝ) ^ denseOff (j + 1 + r) * (2 : ℝ) ^ (denseM (j + 1 + r) + 1))) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp' (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ denseOff j * (1 / 2 : ℝ) ^ denseOff (j + 1 + r) := by
            rw [div_mul_cancel_right₀ (by positivity : (2 : ℝ) ^ (denseM (j + 1 + r) + 1) ≠ 0),
              one_div, inv_pow]
        _ ≤ (2 : ℝ) ^ denseOff j * (1 / 2 : ℝ) ^ (denseOff j + (j + 2 + r)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) hle) (by positivity)
        _ = ((2 : ℝ) ^ denseOff j * (1 / 2 : ℝ) ^ denseOff j) *
            ((1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ r) := by
            rw [pow_add, pow_add]; ring
        _ = (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    have hdom : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ r) :=
      summable_geometric_two.mul_left _
    have hsum : Summable (fun r : ℕ ↦ (2 : ℝ) ^ denseOff j *
        ((denseP (j + 1 + r) : ℝ) / (2 : ℝ) ^ (denseOff (j + 1 + r) + (denseM (j + 1 + r) + 1)))) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom
    constructor
    · exact tsum_nonneg fun _ => by positivity
    · calc tail
          ≤ ∑' r : ℕ, (1 / 2 : ℝ) ^ (j + 2) * (1 / 2 : ℝ) ^ r := hsum.tsum_le_tsum hterm hdom
        _ = (1 / 2 : ℝ) ^ (j + 2) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
        _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hdist := dist_circle_exp_le (2 * Real.pi * ((p : ℝ) / (2 : ℝ) ^ (m + 1) + tail)) (2 * Real.pi * t)
  have hdiff : |2 * Real.pi * ((p : ℝ) / (2 : ℝ) ^ (m + 1) + tail) - 2 * Real.pi * t| ≤
      2 * Real.pi * ((1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (j + 1)) := by
    have hfac : 2 * Real.pi * ((p : ℝ) / (2 : ℝ) ^ (m + 1) + tail) - 2 * Real.pi * t =
        2 * Real.pi * (((p : ℝ) / (2 : ℝ) ^ (m + 1) - t) + tail) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |((p : ℝ) / (2 : ℝ) ^ (m + 1) - t) + tail|
        ≤ |(p : ℝ) / (2 : ℝ) ^ (m + 1) - t| + |tail| := abs_add_le _ _
      _ = |t - (p : ℝ) / (2 : ℝ) ^ (m + 1)| + tail := by
          rw [abs_sub_comm, abs_of_nonneg htail_bd.1]
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (j + 1) := add_le_add htp htail_bd.2
  have hj_pow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h2m : (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m := by
    rw [pow_succ]; ring
  have hlt_eps : 2 * Real.pi * (1 / 2 : ℝ) ^ m < ε := by
    have : (1 / 2 : ℝ) ^ m < ε / (4 * Real.pi) := hm
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)] at this
    linarith
  nlinarith

private lemma part3_nonempty_interior_proper :
    ∃ (f : Circle → Circle) (x : Circle), Continuous f ∧
      (interior (forwardLimit f x)).Nonempty ∧
      forwardLimit f x ≠ Set.univ := by
  let z₀ : Circle := Circle.exp (2 * Real.pi * alphaDense)
  let H : Set Circle := {z : Circle | 0 ≤ (z : ℂ).im}
  have hL : forwardLimit foldedDouble (foldCircle z₀) = H := by
    ext w
    constructor
    · intro hw
      obtain ⟨φ, _, htend⟩ := (mem_forwardLimit_iff_subseq foldedDouble (foldCircle z₀) w).mp hw
      have hmem : ∀ k, foldedDouble^[φ k] (foldCircle z₀) ∈ H := fun k => by
        rw [foldedDouble_iterate_foldCircle]
        exact abs_nonneg ((fun w : Circle ↦ w ^ 2)^[φ k] z₀ : ℂ).im
      have hcl : IsClosed H := isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
      exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
    · intro hw
      have hw' : 0 ≤ (w : ℂ).im := hw
      have hfw : foldCircle w = w := by
        apply Subtype.ext
        apply Complex.ext
        · rfl
        · simp [foldCircle, abs_of_nonneg hw']
      have hw_dense : w ∈ forwardLimit (fun u : Circle ↦ u ^ 2) z₀ := by
        rw [dense_orbit_double]; trivial
      obtain ⟨φ, hφ, htend⟩ := (mem_forwardLimit_iff_subseq (fun u : Circle ↦ u ^ 2) z₀ w).mp hw_dense
      rw [mem_forwardLimit_iff_subseq]
      refine ⟨φ, hφ, ?_⟩
      have hc := (continuous_foldCircle.continuousAt (x := w)).tendsto.comp htend
      rw [hfw] at hc
      exact hc.congr fun k => (foldedDouble_iterate_foldCircle (φ k) z₀).symm
  refine ⟨foldedDouble, foldCircle z₀, continuous_foldedDouble, ?_, ?_⟩
  · rw [hL]
    let U : Set Circle := {z : Circle | 0 < (z : ℂ).im}
    have hUopen : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    have hUH : U ⊆ H := fun z (hz : 0 < (z : ℂ).im) => le_of_lt hz
    refine ⟨Circle.exp (Real.pi / 2), interior_maximal hUH hUopen ?_⟩
    change 0 < (Circle.exp (Real.pi / 2) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
    norm_num
  · rw [hL]
    intro huniv
    have hmem : Circle.exp (-(Real.pi / 2)) ∈ H := by rw [huniv]; trivial
    change 0 ≤ (Circle.exp (-(Real.pi / 2)) : ℂ).im at hmem
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two] at hmem
    linarith

/-! ### Part 4: Bullet 3 (hybrid omega-limit set K union P under z -> z^4) -/

private noncomputable def cantor4Val (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)

private lemma summable_cantor4 (b : ℕ → Bool) :
    Summable (fun n : ℕ ↦ (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 2))
  have h1 : (if b n then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
  calc (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)
      ≤ 2 / (4 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right h1 (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n := by rw [pow_succ', one_div_pow]; ring

private noncomputable def cantor4Map (b : ℕ → Bool) : Circle :=
  Circle.exp (2 * Real.pi * cantor4Val b)

private noncomputable def K4 : Set Circle := Set.range cantor4Map

private noncomputable def P4 : Set Circle :=
  Set.range (fun k : ℕ ↦ Circle.exp (2 * Real.pi / (4 : ℝ) ^ (k + 1)))

private lemma tsum_inv_four_pow : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma cantor4Val_tail_le (b : ℕ → Bool) (N : ℕ) :
    0 ≤ ∑' r : ℕ, (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1) ∧
    ∑' r : ℕ, (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1) ≤
      (2 / 3 : ℝ) / (4 : ℝ) ^ N := by
  have hterm : ∀ r : ℕ,
      (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1) ≤
        ((1 / 2 : ℝ) / (4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ r := by
    intro r
    have h1 : (if b (N + r) then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
    calc (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)
        ≤ 2 / (4 : ℝ) ^ (N + r + 1) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((1 / 2 : ℝ) / (4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ r := by
          rw [pow_succ, pow_add, one_div_pow]; ring
  have hdom : Summable (fun r : ℕ ↦ ((1 / 2 : ℝ) / (4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
  have hsum : Summable (fun r : ℕ ↦ (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hterm hdom
  constructor
  · exact tsum_nonneg fun _ => by split_ifs <;> positivity
  · calc ∑' r : ℕ, (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)
        ≤ ∑' r : ℕ, ((1 / 2 : ℝ) / (4 : ℝ) ^ N) * (1 / 4 : ℝ) ^ r :=
          hsum.tsum_le_tsum hterm hdom
      _ = ((1 / 2 : ℝ) / (4 : ℝ) ^ N) * (4 / 3) := by rw [tsum_mul_left, tsum_inv_four_pow]
      _ = (2 / 3 : ℝ) / (4 : ℝ) ^ N := by ring

private lemma cantor4Val_gap (b : ℕ → Bool) :
    (0 ≤ cantor4Val b ∧ cantor4Val b ≤ 1 / 6) ∨ (1 / 2 ≤ cantor4Val b ∧ cantor4Val b ≤ 2 / 3) := by
  have hsplit := (summable_cantor4 b).sum_add_tsum_nat_add 1
  have htl := cantor4Val_tail_le b 1
  have hrew : cantor4Val b = (if b 0 then (2 : ℝ) else 0) / 4 +
      ∑' r : ℕ, (if b (1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (1 + r + 1) := by
    unfold cantor4Val
    rw [← hsplit, Finset.sum_range_one]
    congr 1
    · norm_num
    · refine tsum_congr fun r => ?_
      have : r + 1 = 1 + r := by omega
      rw [this]
  rw [hrew]
  cases hb0 : b 0
  · left
    simp only [Bool.false_eq_true, ↓reduceIte, zero_div, zero_add]
    exact ⟨htl.1, by linarith [htl.2]⟩
  · right
    simp only [↓reduceIte]
    exact ⟨by linarith [htl.1], by linarith [htl.2]⟩

private lemma continuous_cantor4Val : Continuous cantor4Val := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hopen : IsOpen {b' : ℕ → Bool | ∀ n < N, b' n = b n} := by
    have heq : {b' : ℕ → Bool | ∀ n < N, b' n = b n} =
        ⋂ n ∈ Finset.range N, (fun b' : ℕ → Bool ↦ b' n) ⁻¹' {b n} := by
      ext b'; simp
    rw [heq]
    exact (Finset.finite_toSet _).isOpen_biInter fun n _ =>
      (isOpen_discrete _).preimage (continuous_apply n)
  have hmem : {b' : ℕ → Bool | ∀ n < N, b' n = b n} ∈ nhds b :=
    hopen.mem_nhds fun _ _ => rfl
  refine Filter.mem_of_superset hmem fun b' hb' => ?_
  change dist (cantor4Val b') (cantor4Val b) < ε
  rw [Real.dist_eq]
  have hs1 := (summable_cantor4 b').sum_add_tsum_nat_add N
  have hs2 := (summable_cantor4 b).sum_add_tsum_nat_add N
  have hfin : ∑ n ∈ Finset.range N, (if b' n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1) =
      ∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1) :=
    Finset.sum_congr rfl fun n hn => by rw [hb' n (Finset.mem_range.mp hn)]
  have hdiff : cantor4Val b' - cantor4Val b =
      (∑' r : ℕ, (if b' (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)) -
      (∑' r : ℕ, (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)) := by
    unfold cantor4Val
    rw [← hs1, ← hs2, hfin]
    have hc1 : (∑' r : ℕ, (if b' (r + N) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + N + 1)) =
        (∑' r : ℕ, (if b' (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)) :=
      tsum_congr fun r => by rw [add_comm r N]
    have hc2 : (∑' r : ℕ, (if b (r + N) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + N + 1)) =
        (∑' r : ℕ, (if b (N + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (N + r + 1)) :=
      tsum_congr fun r => by rw [add_comm r N]
    rw [hc1, hc2]; ring
  rw [hdiff]
  have h1 := cantor4Val_tail_le b' N
  have h2 := cantor4Val_tail_le b N
  have hpow : (2 / 3 : ℝ) / (4 : ℝ) ^ N < ε := by
    have h1' : (1 / 4 : ℝ) ^ N < ε / 2 := hN
    rw [one_div_pow] at h1'
    have h2' : (2 / 3 : ℝ) / (4 : ℝ) ^ N = (2 / 3 : ℝ) * (1 / (4 : ℝ) ^ N) := by ring
    have h3' : 0 < 1 / (4 : ℝ) ^ N := by positivity
    linarith
  rw [abs_lt]
  constructor <;> linarith

private lemma continuous_cantor4Map : Continuous cantor4Map :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_cantor4Val)

private lemma cantor4Map_injective : Function.Injective cantor4Map := by
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ n, b₁ n ≠ b₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let n := Nat.find hex
  have hn : b₁ n ≠ b₂ n := Nat.find_spec hex
  have hprev : ∀ k < n, b₁ k = b₂ k := fun k hk => by
    have := Nat.find_min hex hk
    push Not at this
    exact this
  have hval_diff : ∀ c₁ c₂ : ℕ → Bool, (∀ k < n, c₁ k = c₂ k) → c₁ n = true → c₂ n = false →
      (1 / 3 : ℝ) / (4 : ℝ) ^ n ≤ cantor4Val c₁ - cantor4Val c₂ ∧
      cantor4Val c₁ - cantor4Val c₂ ≤ (2 / 3 : ℝ) / (4 : ℝ) ^ n := by
    intro c₁ c₂ hpr hc1 hc2
    have hs1 := (summable_cantor4 c₁).sum_add_tsum_nat_add (n + 1)
    have hs2 := (summable_cantor4 c₂).sum_add_tsum_nat_add (n + 1)
    have hfin : ∑ k ∈ Finset.range n, (if c₁ k then (2 : ℝ) else 0) / (4 : ℝ) ^ (k + 1) =
        ∑ k ∈ Finset.range n, (if c₂ k then (2 : ℝ) else 0) / (4 : ℝ) ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk => by rw [hpr k (Finset.mem_range.mp hk)]
    have h1 := cantor4Val_tail_le c₁ (n + 1)
    have h2 := cantor4Val_tail_le c₂ (n + 1)
    have hd : cantor4Val c₁ - cantor4Val c₂ =
        (2 : ℝ) / (4 : ℝ) ^ (n + 1) +
        (∑' r : ℕ, (if c₁ (n + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1 + r + 1)) -
        (∑' r : ℕ, (if c₂ (n + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1 + r + 1)) := by
      unfold cantor4Val
      rw [← hs1, ← hs2, Finset.sum_range_succ, Finset.sum_range_succ, hfin, hc1, hc2]
      have ht1 : (∑' r : ℕ, (if c₁ (r + (n + 1)) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + (n + 1) + 1)) =
          (∑' r : ℕ, (if c₁ (n + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1 + r + 1)) :=
        tsum_congr fun r => by rw [add_comm r (n + 1)]
      have ht2 : (∑' r : ℕ, (if c₂ (r + (n + 1)) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + (n + 1) + 1)) =
          (∑' r : ℕ, (if c₂ (n + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1 + r + 1)) :=
        tsum_congr fun r => by rw [add_comm r (n + 1)]
      rw [ht1, ht2]
      simp only [↓reduceIte, Bool.false_eq_true, zero_div]
      ring
    have h4pow : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by rw [pow_succ']
    have h23 : (2 / 3 : ℝ) / (4 : ℝ) ^ (n + 1) = (1 / 6 : ℝ) / (4 : ℝ) ^ n := by rw [h4pow]; ring
    have h24 : (2 : ℝ) / (4 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) / (4 : ℝ) ^ n := by rw [h4pow]; ring
    have h13 : (1 / 3 : ℝ) / (4 : ℝ) ^ n = (1 / 2 : ℝ) / (4 : ℝ) ^ n - (1 / 6 : ℝ) / (4 : ℝ) ^ n := by ring
    have h23' : (2 / 3 : ℝ) / (4 : ℝ) ^ n = (1 / 2 : ℝ) / (4 : ℝ) ^ n + (1 / 6 : ℝ) / (4 : ℝ) ^ n := by ring
    rw [hd, h24, h13, h23']
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h23]
  have hneq_int : ∀ x : ℝ, 0 < x → x < 1 → ¬ ∃ m : ℤ, x = (m : ℝ) := by
    rintro x hx0 hx1 ⟨m, rfl⟩
    have h1 : (0 : ℤ) < m := by exact_mod_cast hx0
    have h2 : m < (1 : ℤ) := by exact_mod_cast hx1
    omega
  rw [cantor4Map, cantor4Map, Circle.exp_eq_exp] at heq
  obtain ⟨m, hm⟩ := heq
  have hdiff_m : cantor4Val b₁ - cantor4Val b₂ = (m : ℝ) := by
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have : 2 * Real.pi * (cantor4Val b₁ - cantor4Val b₂ - (m : ℝ)) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left h2pi]
  have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  cases hb1 : b₁ n <;> cases hb2 : b₂ n
  · exact hn (hb1.trans hb2.symm)
  · have h := hval_diff b₂ b₁ (fun k hk => (hprev k hk).symm) hb2 hb1
    refine hneq_int (cantor4Val b₂ - cantor4Val b₁) ?_ ?_ ⟨-m, by push_cast; linarith⟩
    · exact lt_of_lt_of_le (by positivity) h.1
    · exact h.2.trans_lt (by
        calc (2 / 3 : ℝ) / (4 : ℝ) ^ n ≤ (2 / 3 : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4ge1
          _ < 1 := by norm_num)
  · have h := hval_diff b₁ b₂ hprev hb1 hb2
    refine hneq_int (cantor4Val b₁ - cantor4Val b₂) ?_ ?_ ⟨m, hdiff_m⟩
    · exact lt_of_lt_of_le (by positivity) h.1
    · exact h.2.trans_lt (by
        calc (2 / 3 : ℝ) / (4 : ℝ) ^ n ≤ (2 / 3 : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4ge1
          _ < 1 := by norm_num)
  · exact hn (hb1.trans hb2.symm)

private lemma K4_pow4_inv (z : Circle) (hz : z ∈ K4) : z ^ 4 ∈ K4 := by
  obtain ⟨b, rfl⟩ := hz
  refine ⟨fun n => b (n + 1), ?_⟩
  unfold cantor4Map
  rw [circle_exp_pow]
  have hsplit := (summable_cantor4 b).sum_add_tsum_nat_add 1
  have hval : ((4 : ℕ) : ℝ) * (2 * Real.pi * cantor4Val b) =
      2 * Real.pi * (cantor4Val (fun n => b (n + 1)) + ((if b 0 then 2 else 0 : ℕ) : ℝ)) := by
    have hc : 4 * cantor4Val b =
        cantor4Val (fun n => b (n + 1)) + ((if b 0 then 2 else 0 : ℕ) : ℝ) := by
      unfold cantor4Val
      rw [← hsplit, Finset.sum_range_one, mul_add, ← tsum_mul_left]
      have h1 : 4 * ((if b 0 then (2 : ℝ) else 0) / (4 : ℝ) ^ (0 + 1)) =
          ((if b 0 then 2 else 0 : ℕ) : ℝ) := by
        cases b 0 <;> norm_num
      have h2 : (∑' r : ℕ, 4 * ((if b (r + 1) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + 1 + 1))) =
          ∑' r : ℕ, (if b (r + 1) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + 1) := by
        refine tsum_congr fun r => ?_
        rw [pow_succ (4 : ℝ) (r + 1)]
        ring
      rw [h1, h2, add_comm]
    have h4cast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [h4cast, show (4 : ℝ) * (2 * Real.pi * cantor4Val b) = 2 * Real.pi * (4 * cantor4Val b) by ring, hc]
  rw [hval, circle_exp_add_nat_two_pi]

private lemma K4_pow_four_pow_inv (k : ℕ) (z : Circle) (hz : z ∈ K4) : z ^ (4 ^ k) ∈ K4 := by
  rw [← pow_iterate 4 k z]
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [iterate_succ_apply']
    exact K4_pow4_inv _ ih

private lemma K4_im_le (z : Circle) (hz : z ∈ K4) : (z : ℂ).im ≤ 9 / 10 := by
  obtain ⟨b, rfl⟩ := hz
  unfold cantor4Map
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hpi := Real.pi_pos
  rcases cantor4Val_gap b with ⟨h0, h16⟩ | ⟨h12, h23⟩
  · have hle : 2 * Real.pi * cantor4Val b ≤ Real.pi / 3 := by nlinarith
    have hsin : Real.sin (2 * Real.pi * cantor4Val b) ≤ Real.sin (Real.pi / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) hle
    rw [Real.sin_pi_div_three] at hsin
    have hsqrt : Real.sqrt 3 / 2 ≤ 9 / 10 := by
      have : Real.sqrt 3 ≤ 9 / 5 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    exact hsin.trans hsqrt
  · have hge : Real.pi ≤ 2 * Real.pi * cantor4Val b := by nlinarith
    have hle : 2 * Real.pi * cantor4Val b ≤ 2 * Real.pi := by nlinarith
    have hnonpos : Real.sin (2 * Real.pi * cantor4Val b) ≤ 0 := by
      have hneg : Real.sin (2 * Real.pi * cantor4Val b) =
          -Real.sin (2 * Real.pi * cantor4Val b - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hneg]
      have hpos : 0 ≤ Real.sin (2 * Real.pi * cantor4Val b - Real.pi) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      linarith
    linarith

private lemma P4_pow_im_le {k j : ℕ} (hne : j ≠ k) :
    ((Circle.exp (2 * Real.pi / (4 : ℝ) ^ (j + 1)) ^ (4 ^ k) : Circle) : ℂ).im ≤ 9 / 10 := by
  rw [circle_exp_pow, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have harg : ((4 ^ k : ℕ) : ℝ) * (2 * Real.pi / (4 : ℝ) ^ (j + 1)) =
        ((2 * 4 ^ (k - (j + 1)) : ℕ) : ℝ) * Real.pi := by
      have hEq : k = (k - (j + 1)) + (j + 1) := (Nat.sub_add_cancel hlt).symm
      push_cast
      conv_lhs => rw [hEq, pow_add]
      field_simp
    rw [harg, Real.sin_nat_mul_pi]
    norm_num
  · have harg : ((4 ^ k : ℕ) : ℝ) * (2 * Real.pi / (4 : ℝ) ^ (j + 1)) =
        2 * Real.pi / (4 : ℝ) ^ (j + 1 - k) := by
      have hEq : j + 1 = k + (j + 1 - k) := (Nat.add_sub_cancel' (by omega)).symm
      push_cast
      conv_lhs => rw [hEq, pow_add]
      field_simp
    rw [harg]
    have hpow : (16 : ℝ) ≤ (4 : ℝ) ^ (j + 1 - k) := by
      have h2 : 2 ≤ j + 1 - k := by omega
      have h : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (j + 1 - k) := pow_le_pow_right₀ (by norm_num) h2
      norm_num at h
      exact h
    have hle : 2 * Real.pi / (4 : ℝ) ^ (j + 1 - k) ≤ Real.pi / 3 := by
      calc 2 * Real.pi / (4 : ℝ) ^ (j + 1 - k)
          ≤ 2 * Real.pi / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow
        _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
    have hsin : Real.sin (2 * Real.pi / (4 : ℝ) ^ (j + 1 - k)) ≤ Real.sin (Real.pi / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1 - k))])
        (by linarith [Real.pi_pos]) hle
    rw [Real.sin_pi_div_three] at hsin
    have hsqrt : Real.sqrt 3 / 2 ≤ 9 / 10 := by
      have : Real.sqrt 3 ≤ 9 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    exact hsin.trans hsqrt

private lemma P4_pow_im_eq_one (k : ℕ) :
    ((Circle.exp (2 * Real.pi / (4 : ℝ) ^ (k + 1)) ^ (4 ^ k) : Circle) : ℂ).im = 1 := by
  rw [circle_exp_pow, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have harg : ((4 ^ k : ℕ) : ℝ) * (2 * Real.pi / (4 : ℝ) ^ (k + 1)) = Real.pi / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [harg, Real.sin_pi_div_two]

private lemma K4_properties :
    IsClosed K4 ∧ Perfect K4 ∧ K4.Nonempty ∧ interior K4 = ∅ ∧ ¬ K4.Countable := by
  have hclosed : IsClosed K4 := (isCompact_range continuous_cantor4Map).isClosed
  have hne : K4.Nonempty := ⟨cantor4Map (fun _ => false), ⟨_, rfl⟩⟩
  have hunc : ¬ K4.Countable :=
    uncountable_of_inj_nat_bool cantor4Map subset_rfl cantor4Map_injective
  have hperf : Perfect K4 := by
    refine ⟨hclosed, ?_⟩
    intro z hz
    obtain ⟨b, rfl⟩ := hz
    rw [accPt_iff_nhds]
    intro s hs
    have hcont := continuous_cantor4Map.continuousAt (x := b)
    have hpre : cantor4Map ⁻¹' s ∈ nhds b := hcont hs
    let seq : ℕ → (ℕ → Bool) := fun N => Function.update b N (!b N)
    have htend : Tendsto seq atTop (nhds b) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨i + 1, fun N hN => by
        simp [seq, Function.update_of_ne (by omega : i ≠ N)]⟩)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend hpre)
    refine ⟨cantor4Map (seq N), ⟨hN N le_rfl, ⟨seq N, rfl⟩⟩, ?_⟩
    intro heq
    have hbn := congrFun (cantor4Map_injective heq) N
    simp [seq] at hbn
  have hint : interior K4 = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    have hmem : z ∈ K4 := interior_subset hz
    obtain ⟨b, rfl⟩ := hmem
    have hnhds : K4 ∈ nhds (cantor4Map b) := mem_interior_iff_mem_nhds.mp hz
    let seq : ℕ → Circle := fun N =>
      Circle.exp (2 * Real.pi *
        ((∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) +
          1 / (4 : ℝ) ^ (N + 1)))
    have htend : Tendsto seq atTop (nhds (cantor4Map b)) := by
      have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1))
          atTop (nhds (cantor4Val b)) := (summable_cantor4 b).hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / (4 : ℝ) ^ (N + 1)) atTop (nhds 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).comp
          (tendsto_add_atTop_nat 1)
        exact h.congr fun N => by change (1 / 4 : ℝ) ^ (N + 1) = 1 / (4 : ℝ) ^ (N + 1); rw [one_div_pow]
      have harg : Tendsto (fun N => 2 * Real.pi *
          ((∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) +
            1 / (4 : ℝ) ^ (N + 1))) atTop (nhds (2 * Real.pi * (cantor4Val b + 0))) :=
        (h1.add h2).const_mul _
      rw [add_zero] at harg
      exact Circle.exp.continuous.continuousAt.tendsto.comp harg
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend hnhds)
    have hK : seq N ∈ K4 := hN N le_rfl
    have him_le : ((seq N ^ (4 ^ N) : Circle) : ℂ).im ≤ 9 / 10 :=
      K4_im_le _ (K4_pow_four_pow_inv N _ hK)
    have him_eq : ((seq N ^ (4 ^ N) : Circle) : ℂ).im = 1 := by
      dsimp only [seq]
      rw [circle_exp_pow]
      have harg : ((4 ^ N : ℕ) : ℝ) * (2 * Real.pi *
          ((∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) +
            1 / (4 : ℝ) ^ (N + 1))) =
          2 * Real.pi * ((1 / 4 : ℝ) +
            ((∑ n ∈ Finset.range N, (if b n then 2 else 0) * 4 ^ (N - (n + 1)) : ℕ) : ℝ)) := by
        have hfin : (4 : ℝ) ^ N *
            (∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) =
            ((∑ n ∈ Finset.range N, (if b n then 2 else 0) * 4 ^ (N - (n + 1)) : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun n hn => ?_
          have hle : n + 1 ≤ N := Finset.mem_range.mp hn
          have hEq : N = (N - (n + 1)) + (n + 1) := (Nat.sub_add_cancel hle).symm
          conv_lhs => rw [hEq, pow_add]
          cases b n
          · simp
          · simp; field_simp
        have h4 : (4 : ℝ) ^ N * (1 / (4 : ℝ) ^ (N + 1)) = 1 / 4 := by
          rw [pow_succ]; field_simp
        have hcast : ((4 ^ N : ℕ) : ℝ) = (4 : ℝ) ^ N := by push_cast; rfl
        rw [hcast]
        calc (4 : ℝ) ^ N * (2 * Real.pi *
              ((∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) +
                1 / (4 : ℝ) ^ (N + 1)))
            = 2 * Real.pi * ((4 : ℝ) ^ N *
              (∑ n ∈ Finset.range N, (if b n then (2 : ℝ) else 0) / (4 : ℝ) ^ (n + 1)) +
              (4 : ℝ) ^ N * (1 / (4 : ℝ) ^ (N + 1))) := by ring
          _ = 2 * Real.pi * ((1 / 4 : ℝ) +
              ((∑ n ∈ Finset.range N, (if b n then 2 else 0) * 4 ^ (N - (n + 1)) : ℕ) : ℝ)) := by
              rw [hfin, h4]; ring
      rw [harg, circle_exp_add_nat_two_pi, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      have hpi2 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [hpi2, Real.sin_pi_div_two]
    linarith
  exact ⟨hclosed, hperf, hne, hint, hunc⟩

private lemma P4_disjoint_and_isolated :
    Disjoint K4 P4 ∧ P4.Countable ∧ P4.Infinite ∧
    ∀ p ∈ P4, p ∉ closure ((K4 ∪ P4) \ {p}) := by
  have hdisj : Disjoint K4 P4 := by
    rw [Set.disjoint_left]
    rintro z hzK ⟨k, rfl⟩
    have h1 := K4_im_le _ (K4_pow_four_pow_inv k _ hzK)
    have h2 := P4_pow_im_eq_one k
    linarith
  have hcnt : P4.Countable := Set.countable_range _
  have hinf : P4.Infinite := by
    refine Set.infinite_range_of_injective fun k₁ k₂ h => ?_
    by_contra hne
    have h1 := P4_pow_im_eq_one k₁
    have h2 := P4_pow_im_le (Ne.symm hne)
    rw [h] at h1
    linarith
  have hiso : ∀ p ∈ P4, p ∉ closure ((K4 ∪ P4) \ {p}) := by
    rintro _ ⟨k, rfl⟩ hcl
    let U : Set Circle := {z : Circle | 9 / 10 < ((z ^ (4 ^ k) : Circle) : ℂ).im}
    have hUopen : IsOpen U :=
      isOpen_lt continuous_const
        (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_pow (4 ^ k))))
    have hkU : Circle.exp (2 * Real.pi / (4 : ℝ) ^ (k + 1)) ∈ U := by
      show 9 / 10 < ((Circle.exp (2 * Real.pi / (4 : ℝ) ^ (k + 1)) ^ (4 ^ k) : Circle) : ℂ).im
      rw [P4_pow_im_eq_one k]
      norm_num
    obtain ⟨w, hwU, hwmem, hwne⟩ := mem_closure_iff.mp hcl U hUopen hkU
    have hwU' : 9 / 10 < ((w ^ (4 ^ k) : Circle) : ℂ).im := hwU
    rcases hwmem with hwK | ⟨j, rfl⟩
    · linarith [K4_im_le _ (K4_pow_four_pow_inv k w hwK)]
    · have hjk : j ≠ k := fun h => hwne (by simp [h])
      linarith [P4_pow_im_le hjk]
  exact ⟨hdisj, hcnt, hinf, hiso⟩

private def hybM (s : ℕ) : ℕ := (Nat.unpair (Nat.unpair s).1).1
private def hybP (s : ℕ) : ℕ := (Nat.unpair (Nat.unpair s).1).2 % 2 ^ (hybM s + 1)

private def hybLen (s : ℕ) : ℕ := (hybM s + 1) + (s + 1) + 1 + (s + 1)

private def hybOff : ℕ → ℕ
  | 0 => 0
  | s + 1 => hybOff s + hybLen s

private lemma hybOff_strictMono : StrictMono hybOff :=
  strictMono_nat_of_lt_succ fun s => by simp only [hybOff, hybLen]; omega

private def hybStage (n : ℕ) : ℕ :=
  let rec go (s fuel : ℕ) : ℕ :=
    match fuel with
    | 0 => s
    | fuel + 1 => if n < hybOff (s + 1) then s else go (s + 1) fuel
  go 0 (n + 1)

private lemma hybStage_spec_aux : ∀ (fuel s n : ℕ),
    hybOff s ≤ n → n < hybOff (s + fuel) →
    hybOff (hybStage.go n s fuel) ≤ n ∧ n < hybOff (hybStage.go n s fuel + 1)
  | 0, s, n, h1, h2 => by simp at h2; omega
  | fuel + 1, s, n, h1, h2 => by
    unfold hybStage.go
    split_ifs with hlt
    · exact ⟨h1, hlt⟩
    · have hle : hybOff (s + 1) ≤ n := Nat.le_of_not_lt hlt
      have h2' : n < hybOff (s + 1 + fuel) := by
        have : s + 1 + fuel = s + (fuel + 1) := by omega
        rwa [this]
      exact hybStage_spec_aux fuel (s + 1) n hle h2'

private lemma hybStage_spec (n : ℕ) :
    hybOff (hybStage n) ≤ n ∧ n < hybOff (hybStage n + 1) := by
  apply hybStage_spec_aux (n + 1) 0 n
  · simp [hybOff]
  · simp only [zero_add]
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (hybOff_strictMono.id_le (n + 1))

private lemma hybStage_eq_of_mem {n s : ℕ} (h1 : hybOff s ≤ n) (h2 : n < hybOff (s + 1)) :
    hybStage n = s := by
  have ⟨hs1, hs2⟩ := hybStage_spec n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : hybOff (hybStage n + 1) ≤ hybOff s := hybOff_strictMono.monotone hlt
    omega
  · have : hybOff (s + 1) ≤ hybOff (hybStage n) := hybOff_strictMono.monotone hgt
    omega

private def hybOnePos (s : ℕ) : ℕ := hybOff s + (hybM s + 1) + (s + 1)

private def hybDigit (n : ℕ) : ℕ :=
  let s := hybStage n
  let i := n - hybOff s
  if i < hybM s + 1 then
    if Nat.testBit (hybP s) i then 2 else 0
  else if n = hybOnePos s then 1
  else 0

private lemma hybDigit_le_two (n : ℕ) : hybDigit n ≤ 2 := by
  dsimp only [hybDigit]
  split_ifs <;> norm_num

private lemma hybDigit_at_word (s i : ℕ) (hi : i < hybM s + 1) :
    hybDigit (hybOff s + i) = if Nat.testBit (hybP s) i then 2 else 0 := by
  have hst : hybStage (hybOff s + i) = s := by
    apply hybStage_eq_of_mem (by omega)
    simp only [hybOff, hybLen]; omega
  dsimp only [hybDigit]
  simp only [hst, Nat.add_sub_cancel_left, if_pos hi]

private lemma hybDigit_at_one (s : ℕ) : hybDigit (hybOnePos s) = 1 := by
  have hst : hybStage (hybOnePos s) = s := by
    apply hybStage_eq_of_mem (by unfold hybOnePos; omega)
    simp only [hybOnePos, hybOff, hybLen]; omega
  dsimp only [hybDigit]
  have hnot : ¬ (hybOnePos s - hybOff s < hybM s + 1) := by unfold hybOnePos; omega
  simp only [hst, if_neg hnot, ↓reduceIte]

private lemma hybDigit_eq_one_iff (n : ℕ) : hybDigit n = 1 ↔ n = hybOnePos (hybStage n) := by
  dsimp only [hybDigit]
  constructor
  · intro h
    split_ifs at h with h1 h2 h3 <;> first | exact h3 | omega
  · intro h
    set s := hybStage n
    have hnot : ¬ (n - hybOff s < hybM s + 1) := by
      have : n = hybOnePos s := h
      rw [this]; unfold hybOnePos; omega
    simp only [if_neg hnot, if_pos h]

private lemma hybDigit_zero_around_one (s r : ℕ)
    (hr1 : hybOnePos s - (s + 1) ≤ r) (hr2 : r ≤ hybOnePos s + (s + 1)) (hne : r ≠ hybOnePos s) :
    hybDigit r = 0 := by
  have hst : hybStage r = s := by
    apply hybStage_eq_of_mem
    · unfold hybOnePos at hr1; omega
    · have hoff : hybOff (s + 1) = hybOff s + ((hybM s + 1) + (s + 1) + 1 + (s + 1)) := rfl
      unfold hybOnePos at hr2
      omega
  dsimp only [hybDigit]
  have hnot : ¬ (r - hybOff s < hybM s + 1) := by unfold hybOnePos at hr1; omega
  simp only [hst, if_neg hnot, if_neg hne]

private noncomputable def alphaHyb : ℝ := ∑' j : ℕ, (hybDigit j : ℝ) / (4 : ℝ) ^ (j + 1)

private lemma summable_alphaHyb : Summable (fun j : ℕ ↦ (hybDigit j : ℝ) / (4 : ℝ) ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 2))
  have hd : (hybDigit j : ℝ) ≤ 2 := by exact_mod_cast hybDigit_le_two j
  calc (hybDigit j : ℝ) / (4 : ℝ) ^ (j + 1)
      ≤ 2 / (4 : ℝ) ^ (j + 1) := div_le_div_of_nonneg_right hd (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j := by rw [pow_succ', one_div_pow]; ring

private noncomputable def shiftHyb (n : ℕ) : ℝ :=
  ∑' j : ℕ, (hybDigit (n + j) : ℝ) / (4 : ℝ) ^ (j + 1)

private lemma summable_shiftHyb (n : ℕ) :
    Summable (fun j : ℕ ↦ (hybDigit (n + j) : ℝ) / (4 : ℝ) ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 2))
  have hd : (hybDigit (n + j) : ℝ) ≤ 2 := by exact_mod_cast hybDigit_le_two (n + j)
  calc (hybDigit (n + j) : ℝ) / (4 : ℝ) ^ (j + 1)
      ≤ 2 / (4 : ℝ) ^ (j + 1) := div_le_div_of_nonneg_right hd (by positivity)
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j := by rw [pow_succ', one_div_pow]; ring

private lemma iterate_pow4_alphaHyb (n : ℕ) :
    (fun z : Circle ↦ z ^ 4)^[n] (Circle.exp (2 * Real.pi * alphaHyb)) =
      Circle.exp (2 * Real.pi * shiftHyb n) := by
  rw [pow_iterate, circle_exp_pow]
  have hmul : ((4 ^ n : ℕ) : ℝ) * (2 * Real.pi * alphaHyb) =
      2 * Real.pi * ((4 : ℝ) ^ n * alphaHyb) := by push_cast; ring
  rw [hmul]
  have hsplit := summable_alphaHyb.sum_add_tsum_nat_add n
  have hscaled : (4 : ℝ) ^ n * alphaHyb =
      shiftHyb n + ((∑ j ∈ Finset.range n, hybDigit j * 4 ^ (n - (j + 1)) : ℕ) : ℝ) := by
    unfold alphaHyb shiftHyb
    rw [← hsplit, mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hfin : ∑ j ∈ Finset.range n, (4 : ℝ) ^ n * ((hybDigit j : ℝ) / (4 : ℝ) ^ (j + 1)) =
        ((∑ j ∈ Finset.range n, hybDigit j * 4 ^ (n - (j + 1)) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j + 1 ≤ n := Finset.mem_range.mp hj
      have hEq : n = (n - (j + 1)) + (j + 1) := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hEq, pow_add]
      field_simp
    have htail : (∑' j : ℕ, (4 : ℝ) ^ n * ((hybDigit (j + n) : ℝ) / (4 : ℝ) ^ (j + n + 1))) =
        ∑' j : ℕ, (hybDigit (n + j) : ℝ) / (4 : ℝ) ^ (j + 1) := by
      refine tsum_congr fun j => ?_
      rw [add_comm j n, show n + j + 1 = n + (j + 1) by omega, pow_add]
      field_simp
    rw [hfin, htail, add_comm]
  rw [hscaled]
  exact circle_exp_add_nat_two_pi _ _

private lemma shiftHyb_tail_le (n K : ℕ) :
    0 ≤ ∑' r : ℕ, (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1) ∧
    ∑' r : ℕ, (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1) ≤ (2 / 3 : ℝ) / (4 : ℝ) ^ K := by
  have hterm : ∀ r : ℕ,
      (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1) ≤
        ((1 / 2 : ℝ) / (4 : ℝ) ^ K) * (1 / 4 : ℝ) ^ r := by
    intro r
    have hd : (hybDigit (n + (K + r)) : ℝ) ≤ 2 := by exact_mod_cast hybDigit_le_two _
    calc (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1)
        ≤ 2 / (4 : ℝ) ^ (K + r + 1) := div_le_div_of_nonneg_right hd (by positivity)
      _ = ((1 / 2 : ℝ) / (4 : ℝ) ^ K) * (1 / 4 : ℝ) ^ r := by
          rw [pow_succ, pow_add, one_div_pow]; ring
  have hdom : Summable (fun r : ℕ ↦ ((1 / 2 : ℝ) / (4 : ℝ) ^ K) * (1 / 4 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
  have hsum : Summable (fun r : ℕ ↦ (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hdom
  constructor
  · exact tsum_nonneg fun _ => by positivity
  · calc ∑' r : ℕ, (hybDigit (n + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1)
        ≤ ∑' r : ℕ, ((1 / 2 : ℝ) / (4 : ℝ) ^ K) * (1 / 4 : ℝ) ^ r :=
          hsum.tsum_le_tsum hterm hdom
      _ = ((1 / 2 : ℝ) / (4 : ℝ) ^ K) * (4 / 3) := by rw [tsum_mul_left, tsum_inv_four_pow]
      _ = (2 / 3 : ℝ) / (4 : ℝ) ^ K := by ring

private lemma testBit_add_two_pow (a k j : ℕ) (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit j = if j = k then true else a.testBit j := by
  rw [Nat.testBit, Nat.testBit]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Nat.shiftRight_eq_div_pow]
    have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
    rw [hdiv]; rfl
  · simp only [if_neg hjk, Nat.shiftRight_eq_div_pow]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have hdiv : (a + 2 ^ k) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      rw [hdiv]
      have heven : Even (2 ^ (k - j)) := by
        rw [show k - j = (k - j - 1) + 1 by omega, pow_succ']
        exact ⟨2 ^ (k - j - 1), by ring⟩
      obtain ⟨t, ht⟩ := heven
      rw [ht, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      have : (a / 2 ^ j + (t + t)) % 2 = (a / 2 ^ j) % 2 := by omega
      rw [this]
    · have h1 : a + 2 ^ k < 2 ^ j := by
        have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
        rw [pow_succ'] at h2; omega
      have h2 : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

private lemma part4_hybrid :
    ∃ (f : Circle → Circle) (x : Circle) (K P : Set Circle), Continuous f ∧
      forwardLimit f x = K ∪ P ∧ Disjoint K P ∧
      IsClosed K ∧ Perfect K ∧ K.Nonempty ∧ interior K = ∅ ∧ ¬ K.Countable ∧
      P.Countable ∧ P.Infinite ∧
      (∀ p ∈ P, p ∉ closure (forwardLimit f x \ {p})) := by
  let f : Circle → Circle := fun z ↦ z ^ 4
  let x : Circle := Circle.exp (2 * Real.pi * alphaHyb)
  have hL : forwardLimit f x = K4 ∪ P4 := by
    ext y
    constructor
    · intro hy
      obtain ⟨φ, hφ, htend⟩ := (mem_forwardLimit_iff_subseq f x y).mp hy
      by_cases hone : ∃ k : ℕ, ∃ᶠ r in atTop, hybDigit (φ r + k) = 1
      · obtain ⟨k, hfreq⟩ := hone
        have hstep : ∀ (_t N : ℕ), ∃ r, N ≤ r ∧ hybDigit (φ r + k) = 1 :=
          fun _ N => hfreq.forall_exists_of_atTop N
        obtain ⟨sub, hsub_mono, hsub_one⟩ := exists_strictMono_of_forall_exists hstep
        have hstage_inf : Tendsto (fun t => hybStage (φ (sub t) + k)) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro S
          refine ⟨hybOff S, fun t ht => ?_⟩
          have hle : hybOff S ≤ φ (sub t) + k := by
            have h1 : t ≤ sub t := hsub_mono.id_le t
            have h2 : sub t ≤ φ (sub t) := hφ.id_le (sub t)
            omega
          have hlt := (hybStage_spec (φ (sub t) + k)).2
          by_contra hltS
          have : hybOff (hybStage (φ (sub t) + k) + 1) ≤ hybOff S :=
            hybOff_strictMono.monotone (by omega)
          omega
        have hshift_tend : Tendsto (fun t => shiftHyb (φ (sub t))) atTop
            (nhds (1 / (4 : ℝ) ^ (k + 1))) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
          obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hstage_inf) (max k M))
          refine ⟨T, fun t ht => ?_⟩
          set s := hybStage (φ (sub t) + k)
          have hs_ge : max k M ≤ s := hT t ht
          have hpos_eq : φ (sub t) + k = hybOnePos s :=
            (hybDigit_eq_one_iff _).mp (hsub_one t)
          have hsplit := (summable_shiftHyb (φ (sub t))).sum_add_tsum_nat_add (k + s + 1)
          have hsum_fin : ∑ j ∈ Finset.range (k + s + 1),
              (hybDigit (φ (sub t) + j) : ℝ) / (4 : ℝ) ^ (j + 1) =
              1 / (4 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_eq_single k]
            · rw [hsub_one t]; norm_num
            · intro j hj hjk
              have hjlt : j < k + s + 1 := Finset.mem_range.mp hj
              have h0 : hybDigit (φ (sub t) + j) = 0 := by
                apply hybDigit_zero_around_one s (φ (sub t) + j)
                · have : k ≤ s := le_trans (le_max_left _ _) hs_ge; omega
                · omega
                · omega
              rw [h0]; simp
            · intro hkmem
              exact absurd (Finset.mem_range.mpr (by omega)) hkmem
          have hval : shiftHyb (φ (sub t)) - 1 / (4 : ℝ) ^ (k + 1) =
              ∑' r : ℕ, (hybDigit (φ (sub t) + (k + s + 1 + r)) : ℝ) / (4 : ℝ) ^ (k + s + 1 + r + 1) := by
            unfold shiftHyb
            rw [← hsplit, hsum_fin]
            have hc : (∑' r : ℕ, (hybDigit (φ (sub t) + (r + (k + s + 1))) : ℝ) /
                (4 : ℝ) ^ (r + (k + s + 1) + 1)) =
                ∑' r : ℕ, (hybDigit (φ (sub t) + (k + s + 1 + r)) : ℝ) /
                (4 : ℝ) ^ (k + s + 1 + r + 1) :=
              tsum_congr fun r => by rw [add_comm r (k + s + 1)]
            rw [hc]; ring
          rw [Real.dist_eq, hval]
          have htl := shiftHyb_tail_le (φ (sub t)) (k + s + 1)
          rw [abs_of_nonneg htl.1]
          have hleM : M ≤ k + s + 1 := by have : M ≤ s := le_trans (le_max_right _ _) hs_ge; omega
          calc ∑' r : ℕ, (hybDigit (φ (sub t) + (k + s + 1 + r)) : ℝ) / (4 : ℝ) ^ (k + s + 1 + r + 1)
              ≤ (2 / 3 : ℝ) / (4 : ℝ) ^ (k + s + 1) := htl.2
            _ ≤ (1 / 4 : ℝ) ^ (k + s + 1) := by
                rw [one_div_pow]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ (1 / 4 : ℝ) ^ M := pow_le_pow_of_le_one (by positivity) (by norm_num) hleM
            _ < ε := hM
        have ht1 : Tendsto (fun t => f^[φ (sub t)] x) atTop (nhds y) :=
          htend.comp hsub_mono.tendsto_atTop
        have ht2 : Tendsto (fun t => f^[φ (sub t)] x) atTop
            (nhds (Circle.exp (2 * Real.pi / (4 : ℝ) ^ (k + 1)))) := by
          have harg := hshift_tend.const_mul (2 * Real.pi)
          rw [mul_one_div] at harg
          exact (Circle.exp.continuous.continuousAt.tendsto.comp harg).congr fun t =>
            (iterate_pow4_alphaHyb (φ (sub t))).symm
        right
        exact ⟨k, (tendsto_nhds_unique ht1 ht2).symm⟩
      · push Not at hone
        let seqB : ℕ → (ℕ → Bool) := fun r j => decide (hybDigit (φ r + j) = 2)
        have hcomp : IsCompact (Set.univ : Set (ℕ → Bool)) := isCompact_univ
        obtain ⟨b, _, sub, hsub_mono, hsub_tend⟩ := hcomp.tendsto_subseq (fun r => Set.mem_univ (seqB r))
        have hshift_tend : Tendsto (fun t => shiftHyb (φ (sub t))) atTop (nhds (cantor4Val b)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 2))
            (by norm_num : (1 / 4 : ℝ) < 1)
          have hno1 : ∀ j < K, ∀ᶠ t in atTop, hybDigit (φ (sub t) + j) ≠ 1 := fun j _ =>
            hsub_mono.tendsto_atTop.eventually (hone j)
          have hmatch : ∀ j < K, ∀ᶠ t in atTop, seqB (sub t) j = b j := fun j _ => by
            have ht := (tendsto_pi_nhds.mp hsub_tend) j
            exact ht ((isOpen_discrete {b j}).mem_nhds rfl)
          have hall : ∀ᶠ t in atTop, ∀ j ∈ Finset.range K,
              hybDigit (φ (sub t) + j) = if b j then 2 else 0 := by
            rw [Filter.eventually_all_finset]
            intro j hj
            have hjK := Finset.mem_range.mp hj
            filter_upwards [hno1 j hjK, hmatch j hjK] with t hne1 hm
            have hle2 := hybDigit_le_two (φ (sub t) + j)
            have hdec : decide (hybDigit (φ (sub t) + j) = 2) = b j := hm
            cases hbj : b j
            · rw [hbj, decide_eq_false_iff_not] at hdec
              simp; omega
            · rw [hbj, decide_eq_true_iff] at hdec
              simp [hdec]
          obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hall
          refine ⟨T, fun t ht => ?_⟩
          have hs1 := (summable_shiftHyb (φ (sub t))).sum_add_tsum_nat_add K
          have hs2 := (summable_cantor4 b).sum_add_tsum_nat_add K
          have hfin : ∑ j ∈ Finset.range K, (hybDigit (φ (sub t) + j) : ℝ) / (4 : ℝ) ^ (j + 1) =
              ∑ j ∈ Finset.range K, (if b j then (2 : ℝ) else 0) / (4 : ℝ) ^ (j + 1) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hT t ht j hj]
            cases b j <;> simp
          have hdiff : shiftHyb (φ (sub t)) - cantor4Val b =
              (∑' r : ℕ, (hybDigit (φ (sub t) + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1)) -
              (∑' r : ℕ, (if b (K + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (K + r + 1)) := by
            unfold shiftHyb cantor4Val
            rw [← hs1, ← hs2, hfin]
            have hc1 : (∑' r : ℕ, (hybDigit (φ (sub t) + (r + K)) : ℝ) / (4 : ℝ) ^ (r + K + 1)) =
                ∑' r : ℕ, (hybDigit (φ (sub t) + (K + r)) : ℝ) / (4 : ℝ) ^ (K + r + 1) :=
              tsum_congr fun r => by rw [add_comm r K]
            have hc2 : (∑' r : ℕ, (if b (r + K) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + K + 1)) =
                ∑' r : ℕ, (if b (K + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (K + r + 1) :=
              tsum_congr fun r => by rw [add_comm r K]
            rw [hc1, hc2]; ring
          rw [Real.dist_eq, hdiff]
          have ht1 := shiftHyb_tail_le (φ (sub t)) K
          have ht2 := cantor4Val_tail_le b K
          have hpow : (2 / 3 : ℝ) / (4 : ℝ) ^ K < ε := by
            have h1 : (1 / 4 : ℝ) ^ K < ε / 2 := hK
            rw [one_div_pow] at h1
            have h2 : (2 / 3 : ℝ) / (4 : ℝ) ^ K = (2 / 3 : ℝ) * (1 / (4 : ℝ) ^ K) := by ring
            have h3 : 0 < 1 / (4 : ℝ) ^ K := by positivity
            linarith
          rw [abs_lt]
          constructor <;> linarith
        have ht1 : Tendsto (fun t => f^[φ (sub t)] x) atTop (nhds y) :=
          htend.comp hsub_mono.tendsto_atTop
        have ht2 : Tendsto (fun t => f^[φ (sub t)] x) atTop (nhds (cantor4Map b)) :=
          (Circle.exp.continuous.continuousAt.tendsto.comp
            (hshift_tend.const_mul (2 * Real.pi))).congr fun t =>
            (iterate_pow4_alphaHyb (φ (sub t))).symm
        left
        exact ⟨b, (tendsto_nhds_unique ht1 ht2).symm⟩
    · rintro (⟨b, rfl⟩ | ⟨k, rfl⟩)
      · rw [forwardLimit, mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
        intro U hU
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        rw [Filter.frequently_atTop]
        intro N
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < 4 * Real.pi))
          (by norm_num : (1 / 4 : ℝ) < 1)
        have hsum_two_pow : ∀ K : ℕ, ∑ i ∈ Finset.range K, (2 : ℕ) ^ i + 1 = 2 ^ K := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, pow_succ']
            omega
        let p : ℕ := ∑ i ∈ Finset.range (m + 1), if b i then 2 ^ i else 0
        have hp_lt : p < 2 ^ (m + 1) := by
          have hle : p ≤ ∑ i ∈ Finset.range (m + 1), 2 ^ i :=
            Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
          have hgeo := hsum_two_pow (m + 1)
          omega
        have hp_bit : ∀ i < m + 1, Nat.testBit p i = b i := by
          intro i hi
          have hsum_bit : ∀ (K : ℕ) (g : ℕ → Bool), ∀ j < K,
              Nat.testBit (∑ r ∈ Finset.range K, if g r then 2 ^ r else 0) j = g j := by
            intro K
            induction K with
            | zero => intro _ j hj; omega
            | succ K ih =>
              intro g j hj
              rw [Finset.sum_range_succ]
              have hltK : (∑ r ∈ Finset.range K, if g r then 2 ^ r else 0) < 2 ^ K := by
                have hle : (∑ r ∈ Finset.range K, if g r then 2 ^ r else 0) ≤
                    ∑ r ∈ Finset.range K, 2 ^ r :=
                  Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
                have hgeo := hsum_two_pow K
                omega
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
              · cases hK : g K
                · simp [ih g j hlt]
                · simp only [↓reduceIte]
                  rw [testBit_add_two_pow _ K j hltK, if_neg hlt.ne]
                  exact ih g j hlt
              · cases hK : g j
                · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
                  exact Nat.testBit_lt_two_pow hltK
                · simp only [↓reduceIte]
                  rw [testBit_add_two_pow _ j j hltK, if_pos rfl]
          exact hsum_bit (m + 1) b i hi
        let s : ℕ := Nat.pair (Nat.pair m p) N
        have hsN : N ≤ s := Nat.right_le_pair _ _
        have hMs : hybM s = m := by simp [hybM, s, Nat.unpair_pair]
        have hPs : hybP s = p := by simp [hybP, hMs, s, Nat.unpair_pair, Nat.mod_eq_of_lt hp_lt]
        refine ⟨hybOff s, hsN.trans (hybOff_strictMono.id_le s), hball ?_⟩
        rw [Metric.mem_ball, iterate_pow4_alphaHyb]
        have hs1 := (summable_shiftHyb (hybOff s)).sum_add_tsum_nat_add (m + 1)
        have hs2 := (summable_cantor4 b).sum_add_tsum_nat_add (m + 1)
        have hfin : ∑ i ∈ Finset.range (m + 1),
            (hybDigit (hybOff s + i) : ℝ) / (4 : ℝ) ^ (i + 1) =
            ∑ i ∈ Finset.range (m + 1), (if b i then (2 : ℝ) else 0) / (4 : ℝ) ^ (i + 1) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < hybM s + 1 := by rw [hMs]; exact Finset.mem_range.mp hi
          rw [hybDigit_at_word s i hi', hPs, hp_bit i (Finset.mem_range.mp hi)]
          cases b i <;> simp
        have hdiff : shiftHyb (hybOff s) - cantor4Val b =
            (∑' r : ℕ, (hybDigit (hybOff s + (m + 1 + r)) : ℝ) / (4 : ℝ) ^ (m + 1 + r + 1)) -
            (∑' r : ℕ, (if b (m + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (m + 1 + r + 1)) := by
          unfold shiftHyb cantor4Val
          rw [← hs1, ← hs2, hfin]
          have hc1 : (∑' r : ℕ, (hybDigit (hybOff s + (r + (m + 1))) : ℝ) / (4 : ℝ) ^ (r + (m + 1) + 1)) =
              ∑' r : ℕ, (hybDigit (hybOff s + (m + 1 + r)) : ℝ) / (4 : ℝ) ^ (m + 1 + r + 1) :=
            tsum_congr fun r => by rw [add_comm r (m + 1)]
          have hc2 : (∑' r : ℕ, (if b (r + (m + 1)) then (2 : ℝ) else 0) / (4 : ℝ) ^ (r + (m + 1) + 1)) =
              ∑' r : ℕ, (if b (m + 1 + r) then (2 : ℝ) else 0) / (4 : ℝ) ^ (m + 1 + r + 1) :=
            tsum_congr fun r => by rw [add_comm r (m + 1)]
          rw [hc1, hc2]; ring
        have ht1 := shiftHyb_tail_le (hybOff s) (m + 1)
        have ht2 := cantor4Val_tail_le b (m + 1)
        have hval_bd : |shiftHyb (hybOff s) - cantor4Val b| ≤ (2 / 3 : ℝ) / (4 : ℝ) ^ (m + 1) := by
          rw [hdiff, abs_le]; constructor <;> linarith
        have hdist := dist_circle_exp_le (2 * Real.pi * shiftHyb (hybOff s)) (2 * Real.pi * cantor4Val b)
        have hmul_abs : |2 * Real.pi * shiftHyb (hybOff s) - 2 * Real.pi * cantor4Val b| =
            2 * Real.pi * |shiftHyb (hybOff s) - cantor4Val b| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        have hlt_eps : 2 * Real.pi * ((2 / 3 : ℝ) / (4 : ℝ) ^ (m + 1)) < ε := by
          have : (1 / 4 : ℝ) ^ m < ε / (4 * Real.pi) := hm
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi), one_div_pow] at this
          rw [pow_succ]
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
          have h1 : (2 / 3 : ℝ) / ((4 : ℝ) ^ m * 4) ≤ 1 / (4 : ℝ) ^ m := by
            rw [div_le_div_iff₀ (by positivity) h4pos]; linarith
          have h2 : 2 * Real.pi * ((2 / 3 : ℝ) / ((4 : ℝ) ^ m * 4)) ≤
              2 * Real.pi * (1 / (4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
        exact lt_of_le_of_lt (hdist.trans (by rw [hmul_abs]; exact mul_le_mul_of_nonneg_left hval_bd (by positivity))) hlt_eps
      · rw [mem_forwardLimit_iff_subseq]
        let φ : ℕ → ℕ := fun t ↦ hybOnePos (t + k) - k
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun t => by
          dsimp only [φ]
          have h1 : k ≤ hybOnePos (t + k) := by unfold hybOnePos; omega
          have h2 : hybOnePos (t + k) < hybOnePos (t + 1 + k) := by
            have hstep : hybOnePos (t + k) < hybOff (t + k + 1) := by
              simp only [hybOnePos, hybOff, hybLen]; omega
            have hnext : hybOff (t + k + 1) ≤ hybOnePos (t + 1 + k) := by
              have : t + 1 + k = t + k + 1 := by omega
              rw [this]; unfold hybOnePos; omega
            omega
          omega
        refine ⟨φ, hφ_mono, ?_⟩
        have hshift_tend : Tendsto (fun t => shiftHyb (φ t)) atTop
            (nhds (1 / (4 : ℝ) ^ (k + 1))) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
          refine ⟨M, fun t ht => ?_⟩
          set s := t + k
          have hpos_eq : φ t + k = hybOnePos s := by
            dsimp only [φ, s]; unfold hybOnePos; omega
          have hsplit := (summable_shiftHyb (φ t)).sum_add_tsum_nat_add (k + s + 1)
          have hsum_fin : ∑ j ∈ Finset.range (k + s + 1),
              (hybDigit (φ t + j) : ℝ) / (4 : ℝ) ^ (j + 1) =
              1 / (4 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_eq_single k]
            · rw [hpos_eq, hybDigit_at_one]; norm_num
            · intro j hj hjk
              have hjlt : j < k + s + 1 := Finset.mem_range.mp hj
              have h0 : hybDigit (φ t + j) = 0 := by
                apply hybDigit_zero_around_one s (φ t + j)
                · omega
                · omega
                · omega
              rw [h0]; simp
            · intro hkmem
              exact absurd (Finset.mem_range.mpr (by omega)) hkmem
          have hval : shiftHyb (φ t) - 1 / (4 : ℝ) ^ (k + 1) =
              ∑' r : ℕ, (hybDigit (φ t + (k + s + 1 + r)) : ℝ) / (4 : ℝ) ^ (k + s + 1 + r + 1) := by
            unfold shiftHyb
            rw [← hsplit, hsum_fin]
            have hc : (∑' r : ℕ, (hybDigit (φ t + (r + (k + s + 1))) : ℝ) /
                (4 : ℝ) ^ (r + (k + s + 1) + 1)) =
                ∑' r : ℕ, (hybDigit (φ t + (k + s + 1 + r)) : ℝ) /
                (4 : ℝ) ^ (k + s + 1 + r + 1) :=
              tsum_congr fun r => by rw [add_comm r (k + s + 1)]
            rw [hc]; ring
          rw [Real.dist_eq, hval]
          have htl := shiftHyb_tail_le (φ t) (k + s + 1)
          rw [abs_of_nonneg htl.1]
          calc ∑' r : ℕ, (hybDigit (φ t + (k + s + 1 + r)) : ℝ) / (4 : ℝ) ^ (k + s + 1 + r + 1)
              ≤ (2 / 3 : ℝ) / (4 : ℝ) ^ (k + s + 1) := htl.2
            _ ≤ (1 / 4 : ℝ) ^ (k + s + 1) := by
                rw [one_div_pow]
                exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ (1 / 4 : ℝ) ^ M := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            _ < ε := hM
        have harg := hshift_tend.const_mul (2 * Real.pi)
        rw [mul_one_div] at harg
        exact (Circle.exp.continuous.continuousAt.tendsto.comp harg).congr fun t =>
          (iterate_pow4_alphaHyb (φ t)).symm
  obtain ⟨hclosed, hperf, hne, hint, hunc⟩ := K4_properties
  obtain ⟨hdisj, hcnt, hinf, hiso⟩ := P4_disjoint_and_isolated
  refine ⟨f, x, K4, P4, continuous_pow 4, hL, hdisj, hclosed, hperf, hne, hint, hunc, hcnt, hinf, ?_⟩
  rw [hL]
  exact hiso

/-! ### Part 5: Homeomorphisms of R and Circle have no countably infinite omega-limit sets -/

private lemma omegaLimit_strictMono_subsingleton {g : ℝ → ℝ} (hg : StrictMono g) (x : ℝ) :
    (omegaLimit atTop (fun n : ℕ ↦ g^[n]) {x}).Subsingleton := by
  have hmono_or_anti : Monotone (fun n : ℕ ↦ g^[n] x) ∨ Antitone (fun n : ℕ ↦ g^[n] x) := by
    rcases le_total x (g x) with hle | hge
    · left
      refine monotone_nat_of_le_succ fun n => ?_
      induction n with
      | zero => exact hle
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact hg.monotone ih
    · right
      refine antitone_nat_of_succ_le fun n => ?_
      induction n with
      | zero => exact hge
      | succ n ih =>
        conv_lhs => rw [iterate_succ_apply']
        conv_rhs => rw [iterate_succ_apply']
        exact hg.monotone ih
  intro y₁ hy₁ y₂ hy₂
  by_contra hne
  have hlt : ∀ a b : ℝ, a ∈ omegaLimit atTop (fun n : ℕ ↦ g^[n]) {x} →
      b ∈ omegaLimit atTop (fun n : ℕ ↦ g^[n]) {x} → a < b → False := by
    intro a b ha hb hab
    set m := (a + b) / 2 with hm_def
    have ham : a < m := by rw [hm_def]; linarith
    have hmb : m < b := by rw [hm_def]; linarith
    have hfa := mapClusterPt_iff_frequently.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ g^[n]) x a).mp ha)
      (Set.Iio m) (isOpen_Iio.mem_nhds ham)
    have hfb := mapClusterPt_iff_frequently.mp
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ g^[n]) x b).mp hb)
      (Set.Ioi m) (isOpen_Ioi.mem_nhds hmb)
    rcases hmono_or_anti with hmono | hanti
    · obtain ⟨N, _, hN⟩ := hfb.forall_exists_of_atTop 0
      obtain ⟨k, hkN, hk⟩ := hfa.forall_exists_of_atTop N
      have := hmono hkN
      change m < g^[N] x at hN
      change g^[k] x < m at hk
      linarith
    · obtain ⟨N, _, hN⟩ := hfa.forall_exists_of_atTop 0
      obtain ⟨k, hkN, hk⟩ := hfb.forall_exists_of_atTop N
      have := hanti hkN
      change g^[N] x < m at hN
      change m < g^[k] x at hk
      linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt y₁ y₂ hy₁ hy₂ h
  · exact hlt y₂ y₁ hy₂ hy₁ h

private lemma omegaLimit_iterate_split {X : Type*} [MetricSpace X] (f : X → X) (p : ℕ) (hp : 0 < p) (x : X) :
    omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x} ⊆
      ⋃ r ∈ Finset.range p, omegaLimit atTop (fun k : ℕ ↦ (f^[p])^[k]) {f^[r] x} := by
  intro y hy
  obtain ⟨φ, hφ, htend⟩ := (mem_omegaLimit_iff_subseq f x y).mp hy
  have hinf : ∃ r ∈ Finset.range p, {k : ℕ | φ k % p = r}.Infinite := by
    have hunion : (⋃ r ∈ (Finset.range p : Set ℕ), {k : ℕ | φ k % p = r}) = Set.univ := by
      ext k
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
      exact ⟨φ k % p, Nat.mod_lt _ hp, rfl⟩
    by_contra hall
    push Not at hall
    exact Set.infinite_univ (hunion ▸ (Finset.finite_toSet _).biUnion fun r hr => hall r hr)
  obtain ⟨r, hr, hr_inf⟩ := hinf
  refine Set.mem_biUnion hr ?_
  rw [mem_omegaLimit_iff_subseq]
  have hstep : ∀ (_t N : ℕ), ∃ k, N ≤ k ∧ φ k % p = r := fun _ N => by
    obtain ⟨k, hk, hkn⟩ := hr_inf.exists_gt N
    exact ⟨k, hkn.le, hk⟩
  obtain ⟨sub, hsub_mono, hsub_mod⟩ := exists_strictMono_of_forall_exists hstep
  let ψ : ℕ → ℕ := fun t ↦ φ (sub t) / p
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun t => by
    have hlt : φ (sub t) < φ (sub (t + 1)) := hφ (hsub_mono (Nat.lt_succ_self t))
    have hm1 := hsub_mod t
    have hm2 := hsub_mod (t + 1)
    dsimp only [ψ]
    have hd1 := Nat.div_add_mod (φ (sub t)) p
    have hd2 := Nat.div_add_mod (φ (sub (t + 1))) p
    nlinarith
  refine ⟨ψ, hψ_mono, ?_⟩
  refine (htend.comp hsub_mono.tendsto_atTop).congr fun t => ?_
  change f^[φ (sub t)] x = (f^[p])^[ψ t] (f^[r] x)
  rw [← iterate_mul, ← iterate_add_apply]
  congr 1
  have h1 := Nat.div_add_mod (φ (sub t)) p
  rw [hsub_mod t] at h1
  dsimp only [ψ]
  linarith

private lemma subsingleton_ncard_le_one {s : Set ℝ} (h : s.Subsingleton) : s.ncard ≤ 1 := by
  rcases h.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · simp

private lemma part5_homeo_real (h : ℝ ≃ₜ ℝ) (x : ℝ) :
    (omegaLimit atTop (fun n : ℕ ↦ h^[n]) {x}).Finite ∧
    Set.ncard (omegaLimit atTop (fun n : ℕ ↦ h^[n]) {x}) ≤ 2 := by
  have h2mono : StrictMono (h^[2]) := by
    rcases h.continuous.strictMono_of_inj h.injective with hm | ha
    · intro a b hab; exact hm (hm hab)
    · intro a b hab; exact ha (ha hab)
  have hsub := omegaLimit_iterate_split h 2 (by norm_num) x
  have h0 := omegaLimit_strictMono_subsingleton h2mono x
  have h1 := omegaLimit_strictMono_subsingleton h2mono (h x)
  have hset : (⋃ r ∈ Finset.range 2, omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {h^[r] x}) =
      omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {x} ∪
      omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {h x} := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
    constructor
    · rintro ⟨r, hr, hy⟩
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · left; simpa using hy
      · right; simpa using hy
    · rintro (hy | hy)
      · exact ⟨0, by norm_num, by simpa using hy⟩
      · exact ⟨1, by norm_num, by simpa using hy⟩
  rw [hset] at hsub
  have hfin_u : (omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {x} ∪
      omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {h x}).Finite :=
    h0.finite.union h1.finite
  refine ⟨hfin_u.subset hsub, ?_⟩
  calc Set.ncard (omegaLimit atTop (fun n : ℕ ↦ h^[n]) {x})
      ≤ Set.ncard (omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {x} ∪
          omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {h x}) :=
        Set.ncard_le_ncard hsub hfin_u
    _ ≤ Set.ncard (omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {x}) +
        Set.ncard (omegaLimit atTop (fun k : ℕ ↦ (h^[2])^[k]) {h x}) :=
        Set.ncard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (subsingleton_ncard_le_one h0) (subsingleton_ncard_le_one h1)
    _ = 2 := rfl

private lemma circle_coe_inv_mul (a : Circle) : ((a⁻¹ : Circle) : ℂ) * (a : ℂ) = 1 := by
  have h := congrArg (fun z : Circle => (z : ℂ)) (inv_mul_cancel a)
  rw [Circle.coe_mul, Circle.coe_one] at h
  exact h

private lemma circle_coe_mul_inv (a : Circle) : (a : ℂ) * ((a⁻¹ : Circle) : ℂ) = 1 := by
  have h := congrArg (fun z : Circle => (z : ℂ)) (mul_inv_cancel a)
  rw [Circle.coe_mul, Circle.coe_one] at h
  exact h

private noncomputable def puncturedCircleHomeo (a : Circle) : {z : Circle // z ≠ a} ≃ₜ ℝ where
  toFun z := Real.tan (Complex.arg (-((a⁻¹ * z.1 : Circle) : ℂ)) / 2)
  invFun y := ⟨(-a) * Circle.exp (2 * Real.arctan y), by
    intro heq
    have h1 : Circle.exp (2 * Real.arctan y) = -1 := by
      have hmul : (-a)⁻¹ * ((-a) * Circle.exp (2 * Real.arctan y)) = (-a)⁻¹ * a :=
        congrArg ((-a)⁻¹ * ·) heq
      rw [inv_mul_cancel_left] at hmul
      rw [hmul]
      apply Subtype.ext
      rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one]
      have hinv : ((-a)⁻¹ : Circle) = -(a⁻¹) := by
        apply Subtype.ext
        rw [Circle.coe_inv_eq_conj, Circle.coe_neg, Circle.coe_neg, Circle.coe_inv_eq_conj, map_neg]
      rw [hinv, Circle.coe_neg, neg_mul, circle_coe_inv_mul]
    have hneg1 : (-1 : Circle) = Circle.exp Real.pi := by
      apply Subtype.ext; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
    rw [hneg1, Circle.exp_eq_exp] at h1
    obtain ⟨m, hm⟩ := h1
    have hlt := Real.arctan_lt_pi_div_two y
    have hgt := Real.neg_pi_div_two_lt_arctan y
    have hpi := Real.pi_pos
    have hm_lt : (m : ℝ) < 0 := by nlinarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
    have h1i : m < 0 := by exact_mod_cast hm_lt
    have h2i : -1 < m := by exact_mod_cast hm_gt
    omega⟩
  left_inv z := by
    apply Subtype.ext
    set w : ℂ := -((a⁻¹ * z.1 : Circle) : ℂ)
    have hw_ne : w ≠ -1 := by
      intro h
      apply z.2
      have h1 : ((a⁻¹ * z.1 : Circle) : ℂ) = 1 := by
        dsimp only [w] at h; linear_combination -h
      have h2 : a⁻¹ * z.1 = 1 := Subtype.ext (by rw [h1, Circle.coe_one])
      calc z.1 = a * (a⁻¹ * z.1) := (mul_inv_cancel_left a z.1).symm
        _ = a * 1 := by rw [h2]
        _ = a := mul_one a
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_neg]; exact Circle.norm_coe (a⁻¹ * z.1)
    have harg_mem := Complex.arg_mem_Ioc w
    have harg_lt : w.arg < Real.pi := by
      rcases lt_or_eq_of_le harg_mem.2 with hlt | heq
      · exact hlt
      · exfalso
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hw_norm, Complex.ofReal_one, one_mul, heq, Complex.exp_pi_mul_I] at h
        exact hw_ne h.symm
    have hatan : Real.arctan (Real.tan (w.arg / 2)) = w.arg / 2 :=
      Real.arctan_tan (by linarith [harg_mem.1]) (by linarith)
    dsimp only
    rw [show -((a⁻¹ * z.1 : Circle) : ℂ) = w from rfl, hatan, show 2 * (w.arg / 2) = w.arg by ring]
    apply Subtype.ext
    rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    rw [h]
    dsimp only [w]
    rw [Circle.coe_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, circle_coe_mul_inv, one_mul]
  right_inv y := by
    dsimp only
    have hw : -((a⁻¹ * ((-a) * Circle.exp (2 * Real.arctan y)) : Circle) : ℂ) =
        Complex.exp (↑(2 * Real.arctan y) * Complex.I) := by
      rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_neg, Circle.coe_exp,
        neg_mul, mul_neg, neg_neg, ← mul_assoc, circle_coe_inv_mul, one_mul]
    rw [hw]
    have harg : (Complex.exp (↑(2 * Real.arctan y) * Complex.I)).arg = 2 * Real.arctan y := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.neg_pi_div_two_lt_arctan y],
        by linarith [Real.arctan_lt_pi_div_two y]⟩
    rw [harg, show 2 * Real.arctan y / 2 = Real.arctan y by ring, Real.tan_arctan]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    set w : ℂ := -((a⁻¹ * z.1 : Circle) : ℂ)
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases him : w.im ≠ 0
      · exact Or.inr him
      · push Not at him
        left
        have hnorm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_neg]; exact Circle.norm_coe (a⁻¹ * z.1)
        have hre2 : w.re ^ 2 = 1 := by
          rw [Complex.norm_def, Real.sqrt_eq_one] at hnorm
          have : w.re * w.re + w.im * w.im = 1 := by simpa [Complex.normSq_apply] using hnorm
          nlinarith
        have hre_or : w.re = 1 ∨ w.re = -1 := by
          have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h1 | h2
          · left; linarith
          · right; linarith
        rcases hre_or with h1 | hm1
        · linarith
        · exfalso
          apply z.2
          have hw_eq : w = -1 := Complex.ext (by simp [hm1]) (by simp [him])
          have h1 : ((a⁻¹ * z.1 : Circle) : ℂ) = 1 := by
            dsimp only [w] at hw_eq; linear_combination -hw_eq
          have h2 : a⁻¹ * z.1 = 1 := Subtype.ext (by rw [h1, Circle.coe_one])
          calc z.1 = a * (a⁻¹ * z.1) := (mul_inv_cancel_left a z.1).symm
            _ = a := by rw [h2, mul_one]
    have harg_lt : w.arg < Real.pi := by
      have hmem := Complex.arg_mem_Ioc w
      rcases lt_or_eq_of_le hmem.2 with hlt | heq
      · exact hlt
      · exfalso
        have hnorm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_neg]; exact Circle.norm_coe (a⁻¹ * z.1)
        have h := Complex.norm_mul_exp_arg_mul_I w
        rw [hnorm, Complex.ofReal_one, one_mul, heq, Complex.exp_pi_mul_I] at h
        rw [← h] at hw_slit
        rw [Complex.mem_slitPlane_iff] at hw_slit
        norm_num at hw_slit
    have hcos : Real.cos (w.arg / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(Complex.arg_mem_Ioc w).1], by linarith⟩).ne'
    have hval1 : Continuous (fun z' : {z : Circle // z ≠ a} ↦ z'.1) := continuous_subtype_val
    have hmap : Continuous (fun z' : {z : Circle // z ≠ a} ↦ -((a⁻¹ * z'.1 : Circle) : ℂ)) :=
      (continuous_subtype_val.comp (continuous_const.mul hval1)).neg
    have harg_cont : ContinuousAt (fun z' : {z : Circle // z ≠ a} ↦
        Complex.arg (-((a⁻¹ * z'.1 : Circle) : ℂ)) / 2) z :=
      (ContinuousAt.comp (f := fun z' : {z : Circle // z ≠ a} ↦ -((a⁻¹ * z'.1 : Circle) : ℂ))
        (g := Complex.arg) (Complex.continuousAt_arg hw_slit)
        (hmap.continuousAt (x := z))).div_const 2
    exact ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.mpr hcos) harg_cont
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul Real.continuous_arctan))

private lemma homeo_mapsTo_forwardLimit (h : Circle ≃ₜ Circle) (x : Circle) :
    h '' forwardLimit h x = forwardLimit h x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨φ, hφ, htend⟩ := (mem_forwardLimit_iff_subseq h x y).mp hy
    rw [mem_forwardLimit_iff_subseq]
    refine ⟨fun k => φ k + 1, fun a b hab => Nat.add_lt_add_right (hφ hab) 1, ?_⟩
    exact (h.continuous.continuousAt.tendsto.comp htend).congr fun k =>
      (iterate_succ_apply' h (φ k) x).symm
  · intro y hy
    obtain ⟨φ, hφ, htend⟩ := (mem_forwardLimit_iff_subseq h x y).mp hy
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    rw [mem_forwardLimit_iff_subseq]
    refine ⟨fun k => φ (k + 1) - 1, fun a b hab => ?_, ?_⟩
    · have ha : a + 1 ≤ φ (a + 1) := hφ.id_le (a + 1)
      have h2 : φ (a + 1) < φ (b + 1) := hφ (Nat.add_lt_add_right hab 1)
      dsimp only
      omega
    · have ht := (h.symm.continuous.continuousAt.tendsto.comp (htend.comp (tendsto_add_atTop_nat 1)))
      refine ht.congr fun k => ?_
      have hk : k + 1 ≤ φ (k + 1) := hφ.id_le (k + 1)
      change h.symm (h^[φ (k + 1)] x) = h^[φ (k + 1) - 1] x
      conv_lhs => rw [show φ (k + 1) = (φ (k + 1) - 1) + 1 by omega, iterate_succ_apply']
      exact h.symm_apply_apply _

private lemma homeo_iterate_mapsTo_forwardLimit (h : Circle ≃ₜ Circle) (m : ℕ) (x : Circle) :
    (h^[m]) '' forwardLimit h x = forwardLimit h x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ', Set.image_comp, ih, homeo_mapsTo_forwardLimit]

private lemma homeo_iterate_homeo (h : Circle ≃ₜ Circle) (p : ℕ) :
    ∃ g : Circle ≃ₜ Circle, ∀ z, g z = h^[p] z ∧ g.symm z = h.symm^[p] z := by
  refine ⟨{
    toFun := h^[p]
    invFun := h.symm^[p]
    left_inv := fun z => by
      induction p generalizing z with
      | zero => rfl
      | succ p ih =>
        rw [iterate_succ_apply h.symm, iterate_succ_apply' h, h.symm_apply_apply, ih]
    right_inv := fun z => by
      induction p generalizing z with
      | zero => rfl
      | succ p ih =>
        rw [iterate_succ_apply h, iterate_succ_apply' h.symm, h.apply_symm_apply, ih]
    continuous_toFun := h.continuous.iterate p
    continuous_invFun := h.symm.continuous.iterate p }, fun _ => ⟨rfl, rfl⟩⟩

private lemma part5_homeo_circle (h : Circle ≃ₜ Circle) (x : Circle) :
    (forwardLimit h x).Finite ∨
      (Perfect (forwardLimit h x) ∧ ¬ (forwardLimit h x).Countable) := by
  let L := forwardLimit h x
  by_cases hper : ∃ (a : Circle) (p : ℕ), 0 < p ∧ h^[p] a = a
  · left
    obtain ⟨a, p, hp, hpa⟩ := hper
    obtain ⟨g, hg⟩ := homeo_iterate_homeo h p
    have hg_fix : g a = a := (hg a).1.trans hpa
    have hginv_fix : g.symm a = a := by
      calc g.symm a = g.symm (g a) := by rw [hg_fix]
        _ = a := g.symm_apply_apply a
    let e := puncturedCircleHomeo a
    let gPunc : {z : Circle // z ≠ a} ≃ₜ {z : Circle // z ≠ a} :=
      { toFun := fun z => ⟨g z.1, fun hz => z.2 (g.injective (hz.trans hg_fix.symm))⟩
        invFun := fun z => ⟨g.symm z.1, fun hz => z.2 (g.symm.injective (hz.trans hginv_fix.symm))⟩
        left_inv := fun z => Subtype.ext (g.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (g.apply_symm_apply z.1)
        continuous_toFun := Continuous.subtype_mk (g.continuous.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (g.symm.continuous.comp continuous_subtype_val) _ }
    let H : ℝ ≃ₜ ℝ := (e.symm.trans gPunc).trans e
    have hfin_r : ∀ r : ℕ, (omegaLimit atTop (fun k : ℕ ↦ (h^[p])^[k]) {h^[r] x}).Finite := by
      intro r
      set xr := h^[r] x
      by_cases hxa : xr = a
      · have hsub : omegaLimit atTop (fun k : ℕ ↦ (h^[p])^[k]) {xr} ⊆ {a} := by
          intro y hy
          obtain ⟨φ, _, htend⟩ := (mem_omegaLimit_iff_subseq (h^[p]) xr y).mp hy
          have hconst : ∀ k, (h^[p])^[φ k] xr = a := fun k => by
            rw [hxa]; exact Function.IsFixedPt.iterate hpa (φ k)
          have ht2 : Tendsto (fun k => (h^[p])^[φ k] xr) atTop (nhds a) := by
            simp only [hconst]; exact tendsto_const_nhds
          exact tendsto_nhds_unique htend ht2
        exact (Set.finite_singleton a).subset hsub
      · have hH_iter : ∀ (k : ℕ) (u : {z : Circle // z ≠ a}),
            H^[k] (e u) = e (gPunc^[k] u) := by
          intro k
          induction k with
          | zero => intro u; simp
          | succ k ih =>
            intro u
            rw [iterate_succ_apply', iterate_succ_apply', ih]
            simp [H]
        have hval_iter : ∀ (k : ℕ) (u : {z : Circle // z ≠ a}),
            (gPunc^[k] u).1 = (h^[p])^[k] u.1 := by
          intro k
          induction k with
          | zero => intro u; simp
          | succ k ih =>
            intro u
            rw [iterate_succ_apply', iterate_succ_apply', ← ih]
            exact (hg _).1
        have hsub : omegaLimit atTop (fun k : ℕ ↦ (h^[p])^[k]) {xr} ⊆
            {a} ∪ (fun y => (e.symm y).1) ''
              omegaLimit atTop (fun k : ℕ ↦ H^[k]) {e ⟨xr, hxa⟩} := by
          intro y hy
          by_cases hya : y = a
          · exact Or.inl hya
          · right
            refine ⟨e ⟨y, hya⟩, ?_, by simp⟩
            obtain ⟨φ, hφ, htend⟩ := (mem_omegaLimit_iff_subseq (h^[p]) xr y).mp hy
            rw [mem_omegaLimit_iff_subseq]
            refine ⟨φ, hφ, ?_⟩
            have ht_sub : Tendsto (fun k => gPunc^[φ k] ⟨xr, hxa⟩) atTop (nhds ⟨y, hya⟩) := by
              rw [tendsto_subtype_rng]
              exact htend.congr fun k => (hval_iter (φ k) ⟨xr, hxa⟩).symm
            exact (e.continuous.continuousAt.tendsto.comp ht_sub).congr fun k =>
              (hH_iter (φ k) ⟨xr, hxa⟩).symm
        exact ((Set.finite_singleton a).union
          ((part5_homeo_real H (e ⟨xr, hxa⟩)).1.image _)).subset hsub
    have hsplit := omegaLimit_iterate_split h p hp x
    exact ((Finset.finite_toSet _).biUnion fun r _ => hfin_r r).subset hsplit
  · right
    have hclosed : IsClosed L := isClosed_omegaLimit _ _ _
    have hne : L.Nonempty :=
      nonempty_omegaLimit atTop (fun n : ℕ ↦ h^[n]) {x} (singleton_nonempty x)
    have hperf : Perfect L := by
      refine ⟨hclosed, ?_⟩
      intro y hy
      by_contra hnotacc
      have hiso : y ∉ closure (L \ {y}) := by
        rw [accPt_iff_nhds] at hnotacc
        rw [mem_closure_iff_nhds]
        intro hcl
        apply hnotacc
        intro U hU
        obtain ⟨z, hzU, hzL, hzy⟩ := hcl U hU
        exact ⟨z, ⟨hzU, hzL⟩, hzy⟩
      have hL_diff_closed : IsClosed (L \ {y}) := by
        rw [← closure_eq_iff_isClosed]
        apply Set.Subset.antisymm _ subset_closure
        intro z hz
        refine ⟨hclosed.closure_subset_iff.mpr Set.sdiff_subset hz, ?_⟩
        rintro rfl
        exact hiso hz
      have hL_diff_ne : (L \ {y}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hLy : L = {y} := Set.Subset.antisymm
          (fun z hz => by_contra fun hzy => Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzy⟩)
          (Set.singleton_subset_iff.mpr hy)
        have hhy : h y ∈ L := by
          change h y ∈ forwardLimit h x
          rw [← homeo_mapsTo_forwardLimit h x]; exact ⟨y, hy, rfl⟩
        rw [hLy, Set.mem_singleton_iff] at hhy
        exact hper ⟨y, 1, by norm_num, by simpa using hhy⟩
      let e := puncturedCircleHomeo y
      have hind : Topology.IsInducing (Subtype.val : {z : Circle // z ≠ y} → Circle) :=
        Topology.IsInducing.subtypeVal
      let subL : Set {z : Circle // z ≠ y} := Subtype.val ⁻¹' (L \ {y})
      have hsubL_comp : IsCompact subL := by
        have hcompC : IsCompact (L \ {y}) := hL_diff_closed.isCompact
        have himg : Subtype.val '' subL = L \ {y} := by
          ext z
          simp only [Set.mem_image, subL, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨z', hz'⟩, h1, rfl⟩; exact h1
          · rintro ⟨hzL, hzy⟩; exact ⟨⟨z, hzy⟩, ⟨hzL, hzy⟩, rfl⟩
        exact hind.isCompact_iff.mpr (by rw [himg]; exact hcompC)
      let L' : Set ℝ := e '' subL
      have hL'_comp : IsCompact L' := hsubL_comp.image e.continuous
      have hL'_ne : L'.Nonempty := by
        obtain ⟨z, hzL, hzy⟩ := hL_diff_ne
        exact ⟨e ⟨z, hzy⟩, ⟨⟨z, hzy⟩, ⟨hzL, hzy⟩, rfl⟩⟩
      let a := sInf L'
      let b := sSup L'
      have ha_mem : a ∈ L' := hL'_comp.isClosed.csInf_mem hL'_ne hL'_comp.bddBelow
      have hb_mem : b ∈ L' := hL'_comp.isClosed.csSup_mem hL'_ne hL'_comp.bddAbove
      have hL'_sub : L' ⊆ Set.Icc a b := fun t ht =>
        ⟨csInf_le hL'_comp.bddBelow ht, le_csSup hL'_comp.bddAbove ht⟩
      let Jpos : Set Circle := {z : Circle | ∃ hz : z ≠ y, b < e ⟨z, hz⟩}
      let Jneg : Set Circle := {z : Circle | ∃ hz : z ≠ y, e ⟨z, hz⟩ < a}
      let U : Set Circle := Jpos ∪ Jneg ∪ {y}
      have hUopen : IsOpen U := by
        have hcompIcc : IsCompact ((fun t : ℝ => (e.symm t).1) '' Set.Icc a b) :=
          isCompact_Icc.image (continuous_subtype_val.comp e.symm.continuous)
        have hUeq : U = ((fun t : ℝ => (e.symm t).1) '' Set.Icc a b)ᶜ := by
          ext z
          simp only [U, Jpos, Jneg, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_compl_iff, Set.mem_image, Set.mem_Icc]
          by_cases hzy : z = y
          · subst hzy
            constructor
            · rintro _ ⟨t, _, ht⟩; exact (e.symm t).2 ht
            · intro _; exact Or.inr rfl
          · constructor
            · rintro ((⟨hz, hgt⟩ | ⟨hz, hlt⟩) | rfl) ⟨t, ⟨hta, htb⟩, hteq⟩
              · have : e ⟨z, hz⟩ = t := by
                  have hsub : (⟨z, hz⟩ : {w : Circle // w ≠ y}) = e.symm t := Subtype.ext hteq.symm
                  rw [hsub, e.apply_symm_apply]
                linarith
              · have : e ⟨z, hz⟩ = t := by
                  have hsub : (⟨z, hz⟩ : {w : Circle // w ≠ y}) = e.symm t := Subtype.ext hteq.symm
                  rw [hsub, e.apply_symm_apply]
                linarith
              · exact hzy rfl
            · intro hnot
              left
              by_cases hgt : b < e ⟨z, hzy⟩
              · exact Or.inl ⟨hzy, hgt⟩
              · by_cases hlt : e ⟨z, hzy⟩ < a
                · exact Or.inr ⟨hzy, hlt⟩
                · exfalso
                  exact hnot ⟨e ⟨z, hzy⟩, ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩, by simp⟩
        rw [hUeq]
        exact hcompIcc.isClosed.isOpen_compl
      have hyU : y ∈ U := Or.inr rfl
      have hfreqU : ∃ᶠ n in atTop, h^[n] x ∈ U :=
        mapClusterPt_iff_frequently.mp
          ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ h^[n]) x y).mp hy)
          U (hUopen.mem_nhds hyU)
      have hhit_y_sub : {n : ℕ | h^[n] x = y}.Subsingleton := by
        intro n₁ hn₁ n₂ hn₂
        have hn₁' : h^[n₁] x = y := hn₁
        have hn₂' : h^[n₂] x = y := hn₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine hper ⟨y, n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
          calc h^[n₂ - n₁] y = h^[n₂ - n₁] (h^[n₁] x) := by rw [hn₁']
            _ = h^[n₂] x := by rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
            _ = y := hn₂'
        · refine hper ⟨y, n₁ - n₂, Nat.sub_pos_of_lt hgt, ?_⟩
          calc h^[n₁ - n₂] y = h^[n₁ - n₂] (h^[n₂] x) := by rw [hn₂']
            _ = h^[n₁] x := by rw [← iterate_add_apply, Nat.sub_add_cancel hgt.le]
            _ = y := hn₁'
      have hinf_JJ : {n : ℕ | h^[n] x ∈ Jpos ∪ Jneg}.Infinite := by
        have hinfU : {n : ℕ | h^[n] x ∈ U}.Infinite := by
          rw [Set.infinite_iff_exists_gt]
          intro N
          obtain ⟨n, hn, hnU⟩ := hfreqU.forall_exists_of_atTop (N + 1)
          exact ⟨n, hnU, by omega⟩
        have hdiff_sub : {n : ℕ | h^[n] x ∈ U} \ {n : ℕ | h^[n] x = y} ⊆
            {n : ℕ | h^[n] x ∈ Jpos ∪ Jneg} := by
          intro n ⟨hnU, hny⟩
          rcases hnU with hJ | hEq
          · exact hJ
          · exact absurd hEq hny
        exact (hinfU.sdiff hhit_y_sub.finite).mono hdiff_sub
      have htwo : (∃ n₁ n₂, n₁ < n₂ ∧ h^[n₁] x ∈ Jpos ∧ h^[n₂] x ∈ Jpos) ∨
          (∃ n₁ n₂, n₁ < n₂ ∧ h^[n₁] x ∈ Jneg ∧ h^[n₂] x ∈ Jneg) := by
        have hunion : {n : ℕ | h^[n] x ∈ Jpos ∪ Jneg} =
            {n : ℕ | h^[n] x ∈ Jpos} ∪ {n : ℕ | h^[n] x ∈ Jneg} := by ext; simp
        rw [hunion, Set.infinite_union] at hinf_JJ
        rcases hinf_JJ with hinf1 | hinf2
        · left
          obtain ⟨n₁, hn₁⟩ := hinf1.nonempty
          obtain ⟨n₂, hn₂, hlt⟩ := hinf1.exists_gt n₁
          exact ⟨n₁, n₂, hlt, hn₁, hn₂⟩
        · right
          obtain ⟨n₁, hn₁⟩ := hinf2.nonempty
          obtain ⟨n₂, hn₂, hlt⟩ := hinf2.exists_gt n₁
          exact ⟨n₁, n₂, hlt, hn₁, hn₂⟩
      have hray_contradiction : ∀ (J : Set Circle) (z₀ : Circle)
          (hJ_sub_Lc : J ⊆ Lᶜ)
          (hJ_conn : IsConnected J)
          (hJ_max : ∀ K : Set Circle, IsConnected K → K ⊆ Lᶜ → (K ∩ J).Nonempty → K ⊆ J)
          (hJ_fr_sub : frontier J ⊆ {y, z₀})
          (hy_fr : y ∈ frontier J)
          (n₁ n₂ : ℕ), n₁ < n₂ → h^[n₁] x ∈ J → h^[n₂] x ∈ J → False := by
        intro J z₀ hJ_sub_Lc hJ_conn hJ_max hJ_fr_sub hy_fr n₁ n₂ hlt hn₁ hn₂
        let m := n₂ - n₁
        have hmpos : 0 < m := Nat.sub_pos_of_lt hlt
        obtain ⟨gm, hgm⟩ := homeo_iterate_homeo h m
        have hgm_L : gm '' L = L := by
          change (fun z => gm z) '' forwardLimit h x = forwardLimit h x
          have : (fun z => gm z) = h^[m] := funext fun z => (hgm z).1
          rw [this]
          exact homeo_iterate_mapsTo_forwardLimit h m x
        have hgm_Lc : gm '' Lᶜ = Lᶜ := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩ hmem
            rw [← hgm_L] at hmem
            obtain ⟨w', hw', heq⟩ := hmem
            exact hw (gm.injective heq ▸ hw')
          · intro hz
            refine ⟨gm.symm z, ?_, gm.apply_symm_apply z⟩
            intro hmem
            have : z ∈ gm '' L := ⟨gm.symm z, hmem, gm.apply_symm_apply z⟩
            rw [hgm_L] at this
            exact hz this
        have hgm_inv_Lc : gm.symm '' Lᶜ = Lᶜ := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩ hmem
            have : w ∈ gm '' L := ⟨gm.symm w, hmem, gm.apply_symm_apply w⟩
            rw [hgm_L] at this
            exact hw this
          · intro hz
            refine ⟨gm z, ?_, gm.symm_apply_apply z⟩
            rw [← hgm_Lc]
            exact ⟨z, hz, rfl⟩
        have hgm_n1 : gm (h^[n₁] x) = h^[n₂] x := by
          rw [(hgm _).1, ← iterate_add_apply, Nat.sub_add_cancel hlt.le]
        have hgm_J_sub : gm '' J ⊆ J :=
          hJ_max (gm '' J) (hJ_conn.image gm gm.continuous.continuousOn)
            (hgm_Lc ▸ Set.image_mono hJ_sub_Lc) ⟨h^[n₂] x, ⟨h^[n₁] x, hn₁, hgm_n1⟩, hn₂⟩
        have hgm_inv_J_sub : gm.symm '' J ⊆ J :=
          hJ_max (gm.symm '' J) (hJ_conn.image gm.symm gm.symm.continuous.continuousOn)
            (hgm_inv_Lc ▸ Set.image_mono hJ_sub_Lc)
            ⟨h^[n₁] x, ⟨h^[n₂] x, hn₂, by rw [← hgm_n1, gm.symm_apply_apply]⟩, hn₁⟩
        have hgm_J_eq : gm '' J = J := by
          refine Set.Subset.antisymm hgm_J_sub fun z hz => ?_
          exact ⟨gm.symm z, hgm_inv_J_sub ⟨z, hz, rfl⟩, gm.apply_symm_apply z⟩
        have hgm_fr : gm '' frontier J = frontier J := by
          have h1 := gm.image_frontier J
          rw [hgm_J_eq] at h1
          exact h1
        have hgmy : gm y ∈ ({y, z₀} : Set Circle) := hJ_fr_sub (hgm_fr ▸ ⟨y, hy_fr, rfl⟩)
        rcases hgmy with hfix | hswap
        · exact hper ⟨y, m, hmpos, (hgm y).1.symm.trans hfix⟩
        · have hy_pre : y ∈ gm '' frontier J := hgm_fr.symm ▸ hy_fr
          obtain ⟨w, hw_fr, hgw⟩ := hy_pre
          rcases hJ_fr_sub hw_fr with hwy | hwz
          · rw [hwy] at hgw
            exact hper ⟨y, m, hmpos, (hgm y).1.symm.trans hgw⟩
          · rw [hwz] at hgw
            refine hper ⟨y, 2 * m, by omega, ?_⟩
            rw [show 2 * m = m + m by omega, iterate_add_apply, ← (hgm y).1, ← (hgm (gm y)).1,
              hswap, hgw]
      have hpos_open : IsOpen Jpos := by
        have h1 : Jpos = Subtype.val '' (e ⁻¹' Set.Ioi b) := by
          ext z
          simp only [Jpos, Set.mem_image, Set.mem_preimage, Set.mem_Ioi]
          constructor
          · rintro ⟨hz, hgt⟩; exact ⟨⟨z, hz⟩, hgt, rfl⟩
          · rintro ⟨⟨z, hz⟩, hgt, rfl⟩; exact ⟨hz, hgt⟩
        rw [h1]
        exact (isOpen_ne (x := y)).isOpenMap_subtype_val _ (isOpen_Ioi.preimage e.continuous)
      have hneg_open : IsOpen Jneg := by
        have h1 : Jneg = Subtype.val '' (e ⁻¹' Set.Iio a) := by
          ext z
          simp only [Jneg, Set.mem_image, Set.mem_preimage, Set.mem_Iio]
          constructor
          · rintro ⟨hz, hlt⟩; exact ⟨⟨z, hz⟩, hlt, rfl⟩
          · rintro ⟨⟨z, hz⟩, hlt, rfl⟩; exact ⟨hz, hlt⟩
        rw [h1]
        exact (isOpen_ne (x := y)).isOpenMap_subtype_val _ (isOpen_Iio.preimage e.continuous)
      rcases htwo with ⟨n₁, n₂, hlt, hn₁, hn₂⟩ | ⟨n₁, n₂, hlt, hn₁, hn₂⟩
      · refine hray_contradiction Jpos (e.symm b).1 ?_ ?_ ?_ ?_ ?_ n₁ n₂ hlt hn₁ hn₂
        · rintro z ⟨hz, hgt⟩ hzL
          have hmem : e ⟨z, hz⟩ ∈ L' := ⟨⟨z, hz⟩, ⟨hzL, hz⟩, rfl⟩
          have := (hL'_sub hmem).2
          linarith
        · have heq : Jpos = (fun t : ℝ => (e.symm t).1) '' Set.Ioi b := by
            ext z
            simp only [Jpos, Set.mem_image, Set.mem_Ioi]
            constructor
            · rintro ⟨hz, hgt⟩; exact ⟨e ⟨z, hz⟩, hgt, by simp⟩
            · rintro ⟨t, hgt, rfl⟩; exact ⟨(e.symm t).2, by simpa using hgt⟩
          rw [heq]
          exact isConnected_Ioi.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
        · intro K hK hKLc hKJ
          have hKy : ∀ z ∈ K, z ≠ y := fun z hzK hzy => hKLc hzK (hzy ▸ hy)
          let Ksub : Set {z : Circle // z ≠ y} := Subtype.val ⁻¹' K
          have hKimg : Subtype.val '' Ksub = K := by
            ext z
            simp only [Set.mem_image, Ksub, Set.mem_preimage]
            exact ⟨by rintro ⟨⟨z, hz⟩, h, rfl⟩; exact h, fun h => ⟨⟨z, hKy z h⟩, h, rfl⟩⟩
          have hKsub_conn : IsConnected Ksub := by
            refine ⟨?_, hind.isPreconnected_image.mp (by rw [hKimg]; exact hK.isPreconnected)⟩
            obtain ⟨z, hz⟩ := hK.nonempty
            exact ⟨⟨z, hKy z hz⟩, hz⟩
          have heK_conn : IsConnected (e '' Ksub) := hKsub_conn.image e e.continuous.continuousOn
          have hb_not : b ∉ e '' Ksub := by
            rintro ⟨⟨z, hz⟩, hzK, hze⟩
            obtain ⟨⟨w, hw⟩, ⟨hwL, _⟩, hwe⟩ := hb_mem
            have hzw : z = w := congrArg Subtype.val (e.injective (hze.trans hwe.symm))
            exact hKLc hzK (hzw ▸ hwL)
          obtain ⟨w, hwK, hwJ⟩ := hKJ
          obtain ⟨hwy, hwb⟩ := hwJ
          have hw_mem : e ⟨w, hwy⟩ ∈ e '' Ksub := ⟨⟨w, hwy⟩, hwK, rfl⟩
          intro z hzK
          refine ⟨hKy z hzK, ?_⟩
          by_contra hle
          push Not at hle
          have hz_mem : e ⟨z, hKy z hzK⟩ ∈ e '' Ksub := ⟨⟨z, hKy z hzK⟩, hzK, rfl⟩
          have hb_in : b ∈ e '' Ksub :=
            (isPreconnected_iff_ordConnected.mp heK_conn.isPreconnected).out hz_mem hw_mem ⟨hle, hwb.le⟩
          exact hb_not hb_in
        · intro z hzfr
          have hcl : z ∈ closure Jpos := hzfr.1
          have hnot : z ∉ Jpos := by
            have h2 := hzfr.2
            rw [hpos_open.interior_eq] at h2
            exact h2
          by_cases hzy : z = y
          · exact Or.inl hzy
          · right
            have hle : e ⟨z, hzy⟩ ≤ b := le_of_not_gt fun hgt => hnot ⟨hzy, hgt⟩
            have hge : b ≤ e ⟨z, hzy⟩ := by
              by_contra hlt_b
              push Not at hlt_b
              let V : Set Circle := Subtype.val '' (e ⁻¹' Set.Iio b)
              have hVopen : IsOpen V :=
                (isOpen_ne (x := y)).isOpenMap_subtype_val _ (isOpen_Iio.preimage e.continuous)
              have hzV : z ∈ V := ⟨⟨z, hzy⟩, hlt_b, rfl⟩
              obtain ⟨w, ⟨⟨w', hw'⟩, hwlt, rfl⟩, ⟨hw'2, hwgt⟩⟩ := mem_closure_iff.mp hcl V hVopen hzV
              have hwlt' : e ⟨w', hw'⟩ < b := hwlt
              have hwgt' : b < e ⟨w', hw'⟩ := hwgt
              linarith
            have heq_b : e ⟨z, hzy⟩ = b := le_antisymm hle hge
            have : (⟨z, hzy⟩ : {w : Circle // w ≠ y}) = e.symm b := by rw [← heq_b, e.symm_apply_apply]
            exact congrArg Subtype.val this
        · refine ⟨?_, fun hyi => (interior_subset hyi).1 rfl⟩
          have htend_seq : Tendsto (fun k : ℕ => (e.symm (b + (k : ℝ) + 1)).1) atTop (nhds y) := by
            have hpi : Tendsto (fun k : ℕ => 2 * Real.arctan (b + (k : ℝ) + 1)) atTop (nhds Real.pi) := by
              have h1 : Tendsto (fun k : ℕ => b + (k : ℝ) + 1) atTop atTop := by
                rw [Filter.tendsto_atTop_atTop]
                intro M
                obtain ⟨K, hK⟩ := exists_nat_gt (M - b - 1)
                refine ⟨K, fun k hk => ?_⟩
                have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).const_mul 2
              simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h2
            have h3 := ((continuous_const.mul Circle.exp.continuous :
              Continuous (fun t : ℝ ↦ (-y) * Circle.exp t)).continuousAt.tendsto).comp hpi
            dsimp only [Pi.mul_apply, Function.comp_def] at h3
            have hval : (-y) * Circle.exp Real.pi = y := by
              apply Subtype.ext
              rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_exp, Complex.exp_pi_mul_I,
                mul_neg, mul_one, neg_neg]
            rw [hval] at h3
            exact h3
          refine mem_closure_of_tendsto htend_seq (Filter.Eventually.of_forall fun k => ?_)
          refine ⟨(e.symm (b + (k : ℝ) + 1)).2, ?_⟩
          rw [e.apply_symm_apply]
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
      · refine hray_contradiction Jneg (e.symm a).1 ?_ ?_ ?_ ?_ ?_ n₁ n₂ hlt hn₁ hn₂
        · rintro z ⟨hz, hlt⟩ hzL
          have hmem : e ⟨z, hz⟩ ∈ L' := ⟨⟨z, hz⟩, ⟨hzL, hz⟩, rfl⟩
          have := (hL'_sub hmem).1
          linarith
        · have heq : Jneg = (fun t : ℝ => (e.symm t).1) '' Set.Iio a := by
            ext z
            simp only [Jneg, Set.mem_image, Set.mem_Iio]
            constructor
            · rintro ⟨hz, hlt⟩; exact ⟨e ⟨z, hz⟩, hlt, by simp⟩
            · rintro ⟨t, hlt, rfl⟩; exact ⟨(e.symm t).2, by simpa using hlt⟩
          rw [heq]
          exact isConnected_Iio.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
        · intro K hK hKLc hKJ
          have hKy : ∀ z ∈ K, z ≠ y := fun z hzK hzy => hKLc hzK (hzy ▸ hy)
          let Ksub : Set {z : Circle // z ≠ y} := Subtype.val ⁻¹' K
          have hKimg : Subtype.val '' Ksub = K := by
            ext z
            simp only [Set.mem_image, Ksub, Set.mem_preimage]
            exact ⟨by rintro ⟨⟨z, hz⟩, h, rfl⟩; exact h, fun h => ⟨⟨z, hKy z h⟩, h, rfl⟩⟩
          have hKsub_conn : IsConnected Ksub := by
            refine ⟨?_, hind.isPreconnected_image.mp (by rw [hKimg]; exact hK.isPreconnected)⟩
            obtain ⟨z, hz⟩ := hK.nonempty
            exact ⟨⟨z, hKy z hz⟩, hz⟩
          have heK_conn : IsConnected (e '' Ksub) := hKsub_conn.image e e.continuous.continuousOn
          have ha_not : a ∉ e '' Ksub := by
            rintro ⟨⟨z, hz⟩, hzK, hze⟩
            obtain ⟨⟨w, hw⟩, ⟨hwL, _⟩, hwe⟩ := ha_mem
            have hzw : z = w := congrArg Subtype.val (e.injective (hze.trans hwe.symm))
            exact hKLc hzK (hzw ▸ hwL)
          obtain ⟨w, hwK, hwJ⟩ := hKJ
          obtain ⟨hwy, hwa⟩ := hwJ
          have hw_mem : e ⟨w, hwy⟩ ∈ e '' Ksub := ⟨⟨w, hwy⟩, hwK, rfl⟩
          intro z hzK
          refine ⟨hKy z hzK, ?_⟩
          by_contra hge
          push Not at hge
          have hz_mem : e ⟨z, hKy z hzK⟩ ∈ e '' Ksub := ⟨⟨z, hKy z hzK⟩, hzK, rfl⟩
          have ha_in : a ∈ e '' Ksub :=
            (isPreconnected_iff_ordConnected.mp heK_conn.isPreconnected).out hw_mem hz_mem ⟨hwa.le, hge⟩
          exact ha_not ha_in
        · intro z hzfr
          have hcl : z ∈ closure Jneg := hzfr.1
          have hnot : z ∉ Jneg := by
            have h2 := hzfr.2
            rw [hneg_open.interior_eq] at h2
            exact h2
          by_cases hzy : z = y
          · exact Or.inl hzy
          · right
            have hge : a ≤ e ⟨z, hzy⟩ := le_of_not_gt fun hlt => hnot ⟨hzy, hlt⟩
            have hle : e ⟨z, hzy⟩ ≤ a := by
              by_contra hgt_a
              push Not at hgt_a
              let V : Set Circle := Subtype.val '' (e ⁻¹' Set.Ioi a)
              have hVopen : IsOpen V :=
                (isOpen_ne (x := y)).isOpenMap_subtype_val _ (isOpen_Ioi.preimage e.continuous)
              have hzV : z ∈ V := ⟨⟨z, hzy⟩, hgt_a, rfl⟩
              obtain ⟨w, ⟨⟨w', hw'⟩, hwgt, rfl⟩, ⟨hw'2, hwlt⟩⟩ := mem_closure_iff.mp hcl V hVopen hzV
              have hwgt' : a < e ⟨w', hw'⟩ := hwgt
              have hwlt' : e ⟨w', hw'⟩ < a := hwlt
              linarith
            have heq_a : e ⟨z, hzy⟩ = a := le_antisymm hle hge
            have : (⟨z, hzy⟩ : {w : Circle // w ≠ y}) = e.symm a := by rw [← heq_a, e.symm_apply_apply]
            exact congrArg Subtype.val this
        · refine ⟨?_, fun hyi => (interior_subset hyi).1 rfl⟩
          have htend_seq : Tendsto (fun k : ℕ => (e.symm (a - (k : ℝ) - 1)).1) atTop (nhds y) := by
            have hpi : Tendsto (fun k : ℕ => 2 * Real.arctan (a - (k : ℝ) - 1)) atTop (nhds (-Real.pi)) := by
              have h1 : Tendsto (fun k : ℕ => a - (k : ℝ) - 1) atTop atBot := by
                rw [Filter.tendsto_atTop_atBot]
                intro M
                obtain ⟨K, hK⟩ := exists_nat_gt (a - 1 - M)
                refine ⟨K, fun k hk => ?_⟩
                have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have h2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).const_mul 2
              have heq : 2 * -(Real.pi / 2) = -Real.pi := by ring
              rwa [heq] at h2
            have h3 := ((continuous_const.mul Circle.exp.continuous :
              Continuous (fun t : ℝ ↦ (-y) * Circle.exp t)).continuousAt.tendsto).comp hpi
            dsimp only [Pi.mul_apply, Function.comp_def] at h3
            have hval : (-y) * Circle.exp (-Real.pi) = y := by
              apply Subtype.ext
              rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_exp, Complex.ofReal_neg,
                show (-↑Real.pi : ℂ) * Complex.I = -(↑Real.pi * Complex.I) by ring,
                Complex.exp_neg, Complex.exp_pi_mul_I]
              ring
            rw [hval] at h3
            exact h3
          refine mem_closure_of_tendsto htend_seq (Filter.Eventually.of_forall fun k => ?_)
          refine ⟨(e.symm (a - (k : ℝ) - 1)).2, ?_⟩
          rw [e.apply_symm_apply]
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
    obtain ⟨f_inj, hrange, _, hinj⟩ := hperf.exists_nat_bool_injection hne
    exact ⟨hperf, uncountable_of_inj_nat_bool f_inj hrange hinj⟩

theorem main_proved : type_of% @OMA.S_mo_251196_c2.main :=
  ⟨part1_finite_orbit, part2_countable_infinite, part3_nonempty_interior_proper,
    part4_hybrid, ⟨part5_homeo_real, part5_homeo_circle⟩⟩

end OMA.S_mo_251196_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_251196_c2.main :=
  OMA.S_mo_251196_c2_Proof.main_proved
