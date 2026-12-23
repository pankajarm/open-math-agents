import OMAStatements.S_mo_225299
import Mathlib

/-!
Credit: @pankajarm

Large deviations for the minimal weight `S n` of a rooted subtree with `n` edges of the `d`-ary
tree, with independent exponential weights of mean `d`.

* Lower tails are supermultiplicative (graft a fresh tree below a deepest vertex of a light tree),
  so the lower rate `J` exists by Fekete's lemma, and `J` is strictly decreasing until it reaches
  zero at `c`.
* For `d ≥ 2` a boosting argument over the vertices of level `m` gives the upper half of the law of
  large numbers; the recursion over the root edges then bounds the exponential moments, and the
  upper rate is `x - c`. The matching lower bound asks all root edges to be heavy.
* For `d = 1` the only tree is a path, both tails are supermultiplicative, and `c = 1`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
open OMA.S_mo_225299

namespace X225299

/-! ### Exponential comparison -/

lemma evk {a b : ℝ} (k : ℝ) (h : b < a) :
    ∀ᶠ n : ℕ in atTop, k * Real.exp (-(n * a)) ≤ Real.exp (-(n * b)) := by
  have h1 : Tendsto (fun n : ℕ => k * Real.exp (-((n : ℝ) * (a - b)))) atTop (𝓝 (k * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn
  have : Real.exp (-((n : ℝ) * a)) = Real.exp (-((n : ℝ) * (a - b))) * Real.exp (-(n * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this, ← mul_assoc]
  have := Real.exp_pos (-((n : ℝ) * b))
  nlinarith

/-! ### Fekete -/

lemma fekete_aux (p : ℕ → ℝ → ℝ) (h1 : ∀ x > 0, 0 < p 1 x) (hle : ∀ n x, p n x ≤ 1)
    (hs : ∀ n m s t, 1 ≤ n → 1 ≤ m → 0 < s → 0 < t → p n s * p m t ≤ p (n + m) (s + t))
    (x : ℝ) (hx : 0 < x) :
    ∃ l : ℝ, 0 ≤ l ∧ (∀ n : ℕ, 1 ≤ n → p n (n * x) ≤ Real.exp (-(n * l))) ∧
      (∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (l + δ))) ≤ p n (n * x)) := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < p n (n * x) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa using h1 x hx
    | succ n hn ih =>
      have := hs n 1 (n * x) x hn le_rfl (by positivity) hx
      have h2 : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
      rw [h2]
      exact lt_of_lt_of_le (mul_pos ih (h1 x hx)) this
  set u : ℕ → ℝ := fun n => if n = 0 then 0 else -Real.log (p n (n * x)) with hu
  have hu0 : u 0 = 0 := by simp [hu]
  have hun : ∀ n : ℕ, 1 ≤ n → u n = -Real.log (p n (n * x)) := by
    intro n hn; simp [hu, show n ≠ 0 by omega]
  have hsub : Subadditive u := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hu0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hu0]
    rw [hun _ hm, hun _ hn, hun _ (by omega)]
    have := hs m n (m * x) (n * x) hm hn (by positivity) (by positivity)
    have h2 : ((m + n : ℕ) : ℝ) * x = m * x + n * x := by push_cast; ring
    rw [h2]
    have h3 := Real.log_le_log (mul_pos (hpos m hm) (hpos n hn)) this
    rw [Real.log_mul (hpos m hm).ne' (hpos n hn).ne'] at h3
    linarith
  have hnn : ∀ n : ℕ, 0 ≤ u n / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [hun n hn]
    have := Real.log_nonpos (hpos n hn).le (hle n _)
    have : (0:ℝ) ≤ n := by positivity
    apply div_nonneg <;> linarith
  have hb : BddBelow (range fun n => u n / n) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  have hlim := hsub.tendsto_lim hb
  refine ⟨hsub.lim, ge_of_tendsto' hlim hnn, ?_, ?_⟩
  · intro n hn
    have h2 := hsub.lim_le_div hb (n := n) (by omega)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn0, hun n hn] at h2
    rw [← Real.log_le_iff_le_exp (hpos n hn)]
    linarith
  · intro δ hδ
    filter_upwards [hlim.eventually (gt_mem_nhds (show hsub.lim < hsub.lim + δ by linarith)),
      eventually_ge_atTop 1] with n h2 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn0, hun n hn] at h2
    rw [← Real.le_log_iff_exp_le (hpos n hn)]
    linarith

lemma fekete (p : ℕ → ℝ → ℝ) (h1 : ∀ x > 0, 0 < p 1 x) (hle : ∀ n x, p n x ≤ 1)
    (hs : ∀ n m s t, 1 ≤ n → 1 ≤ m → 0 < s → 0 < t → p n s * p m t ≤ p (n + m) (s + t)) :
    ∃ L : ℝ → ℝ, (∀ x > 0, 0 ≤ L x) ∧
      (∀ x > 0, ∀ n : ℕ, 1 ≤ n → p n (n * x) ≤ Real.exp (-(n * L x))) ∧
      (∀ x > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (L x + δ))) ≤ p n (n * x)) ∧
      (∀ x z, 0 < x → 0 < z → ∀ k : ℕ, (k + 1) * L ((z + k * x) / (k + 1)) ≤ L z + k * L x) := by
  have H : ∀ x : ℝ, ∃ l : ℝ, 0 < x → 0 ≤ l ∧
      (∀ n : ℕ, 1 ≤ n → p n (n * x) ≤ Real.exp (-(n * l))) ∧
      (∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (l + δ))) ≤ p n (n * x)) := by
    intro x
    by_cases hx : 0 < x
    · obtain ⟨l, hl⟩ := fekete_aux p h1 hle hs x hx
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose L hL using H
  refine ⟨L, fun x hx => (hL x hx).1, fun x hx => (hL x hx).2.1, fun x hx => (hL x hx).2.2, ?_⟩
  intro x z hx hz k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ := ε / (k + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hkn : Tendsto (fun n : ℕ => k * n) atTop atTop := tendsto_id.const_mul_atTop' hk
  obtain ⟨n, ⟨h2, h3⟩, hn⟩ := (((hL z hz).2.2 δ hδ).and
    (hkn.eventually ((hL x hx).2.2 δ hδ)) |>.and (eventually_ge_atTop 1)).exists
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set y := (z + k * x) / (k + 1) with hy
  have hy0 : 0 < y := by positivity
  have h4 := (hL y hy0).2.1 (n + k * n) (by omega)
  have h5 := hs n (k * n) (n * z) ((k * n : ℕ) * x) hn (Nat.mul_pos hk hn) (by positivity)
    (by push_cast; positivity)
  have h6 : ((n + k * n : ℕ) : ℝ) * y = n * z + (k * n : ℕ) * x := by
    rw [hy]; push_cast; field_simp; ring
  rw [h6] at h4
  have h7 := (mul_le_mul h2 h3 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h2)).trans
    (h5.trans h4)
  rw [← Real.exp_add, Real.exp_le_exp] at h7
  push_cast at h7
  have h8 : (n:ℝ) * ((k + 1) * L y) ≤ n * (L z + k * L x + (k + 1) * δ) := by nlinarith
  have h9 := le_of_mul_le_mul_left h8 hn0
  have : (k + 1) * δ = ε := by rw [hδdef]; field_simp
  linarith

lemma strict_anti {J : ℝ → ℝ}
    (hc : ∀ x z, 0 < x → 0 < z → ∀ k : ℕ, (k + 1) * J ((z + k * x) / (k + 1)) ≤ J z + k * J x)
    (ha : ∀ x y, 0 < x → x ≤ y → J y ≤ J x) {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hy : 0 < J y) (hz : J z = 0) : J y < J x := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((z - y) / (y - x))
  rw [div_le_iff₀ (by linarith)] at hk
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hz0 : 0 < z := by linarith
  have h1 := hc x z hx (by linarith) k
  have h2 : (z + k * x) / (k + 1) ≤ y := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 := ha _ _ (by positivity) h2
  have h4 := ha x y hx hxy.le
  rw [hz] at h1
  nlinarith

lemma strict_mono {K : ℝ → ℝ}
    (hc : ∀ x z, 0 < x → 0 < z → ∀ k : ℕ, (k + 1) * K ((z + k * x) / (k + 1)) ≤ K z + k * K x)
    (ha : ∀ x y, 0 < x → x ≤ y → K x ≤ K y) {x y z : ℝ} (hz0 : 0 < z) (hxy : x < y) (hyz : z < x)
    (hy : 0 < K x) (hz : K z = 0) : K x < K y := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((x - z) / (y - x))
  rw [div_le_iff₀ (by linarith)] at hk
  have hk0 : (0:ℝ) ≤ k := by positivity
  have h1 := hc y z (by linarith) hz0 k
  have h2 : x ≤ (z + k * y) / (k + 1) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 := ha _ _ (by linarith) h2
  have h4 := ha x y (by linarith) hxy.le
  rw [hz] at h1
  nlinarith

/-! ### scaledLog -/

lemma scaledLog_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : p ≠ ⊤) {A : ℝ}
    (h : p.toReal ≤ Real.exp (-(n * A))) : scaledLog n p ≤ ((-A : ℝ) : EReal) := by
  unfold scaledLog
  split_ifs with h0
  · exact bot_le
  · rw [EReal.coe_le_coe_iff]
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : Real.log p.toReal ≤ -(n * A) :=
      (Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 hp)).2 h
    rw [inv_mul_le_iff₀ hn0]; linarith

lemma le_scaledLog {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} {A : ℝ}
    (h : Real.exp (-(n * A)) ≤ p.toReal) : ((-A : ℝ) : EReal) ≤ scaledLog n p := by
  have hp : 0 < p.toReal := (Real.exp_pos _).trans_le h
  have h0 : p ≠ 0 := by rintro rfl; simp at hp
  unfold scaledLog
  rw [if_neg h0, EReal.coe_le_coe_iff]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : -(n * A) ≤ Real.log p.toReal := (Real.le_log_iff_exp_le hp).2 h
  rw [le_inv_mul_iff₀ hn0]; linarith

/-! ### The rate function -/

noncomputable def rate (J K : ℝ → ℝ) (c : ℝ) (x : ℝ) : EReal :=
  (Iio (0:ℝ)).indicator (fun _ => (⊤ : EReal)) x ⊔
    ((⨆ y : Ioi (0:ℝ), (Iio y.1).indicator (fun _ => ((J y.1 : ℝ) : EReal)) x) ⊔
     (⨆ y : Ioi c, (Ioi y.1).indicator (fun _ => ((K y.1 : ℝ) : EReal)) x))

section rate
variable {J K : ℝ → ℝ} {c : ℝ}

lemma rate_J {x y : ℝ} (hxy : x < y) (hy : 0 < y) : ((J y : ℝ) : EReal) ≤ rate J K c x := by
  refine le_sup_of_le_right (le_sup_of_le_left ?_)
  refine le_trans ?_ (le_iSup _ (⟨y, hy⟩ : Ioi (0:ℝ)))
  simp [indicator, hxy]

lemma rate_K {x y : ℝ} (hxy : y < x) (hy : c < y) : ((K y : ℝ) : EReal) ≤ rate J K c x := by
  refine le_sup_of_le_right (le_sup_of_le_right ?_)
  refine le_trans ?_ (le_iSup _ (⟨y, hy⟩ : Ioi c))
  simp [indicator, hxy]

lemma rate_neg {x : ℝ} (hx : x < 0) : rate J K c x = ⊤ := by
  simp [rate, indicator, hx]

lemma rate_nonneg (x : ℝ) : 0 ≤ rate J K c x := by
  refine le_sup_of_le_left ?_
  exact indicator_nonneg (fun _ _ => le_top) _

lemma lt_rate {x A : ℝ} (hA : 0 ≤ A) (h : (A : EReal) < rate J K c x) :
    x < 0 ∨ (∃ y, x < y ∧ 0 < y ∧ A < J y) ∨ (∃ y, c < y ∧ y < x ∧ A < K y) := by
  have hA' : ¬ ((A : EReal) < 0) := by exact_mod_cast not_lt.2 hA
  unfold rate at h
  rw [lt_sup_iff, lt_sup_iff, lt_iSup_iff, lt_iSup_iff] at h
  rcases h with h | ⟨y, h⟩ | ⟨y, h⟩
  · left
    by_contra hx
    simp only [indicator, mem_Iio, hx, if_false] at h
    exact hA' h
  · right; left
    by_cases hx : x < y.1
    · simp only [indicator, mem_Iio, hx, if_true] at h
      exact ⟨y.1, hx, y.2, by exact_mod_cast h⟩
    · simp only [indicator, mem_Iio, hx, if_false] at h
      exact absurd h hA'
  · right; right
    by_cases hx : y.1 < x
    · simp only [indicator, mem_Ioi, hx, if_true] at h
      exact ⟨y.1, y.2, hx, by exact_mod_cast h⟩
    · simp only [indicator, mem_Ioi, hx, if_false] at h
      exact absurd h hA'

lemma rate_good (J0 : ∀ y > 0, 0 ≤ J y) (Kpos : ∀ y > c, 0 < K y)
    (Kunb : ∀ A : ℝ, ∃ y > c, A < K y) : GoodRate (rate J K c) := by
  have hl : LowerSemicontinuous (rate J K c) := by
    refine LowerSemicontinuous.sup ?_ (LowerSemicontinuous.sup ?_ ?_)
    · exact isOpen_Iio.lowerSemicontinuous_indicator le_top
    · refine lowerSemicontinuous_iSup fun y => ?_
      exact isOpen_Iio.lowerSemicontinuous_indicator (by exact_mod_cast J0 _ y.2)
    · refine lowerSemicontinuous_iSup fun y => ?_
      exact isOpen_Ioi.lowerSemicontinuous_indicator (by exact_mod_cast (Kpos _ y.2).le)
  refine ⟨rate_nonneg, hl, fun a => ?_⟩
  obtain ⟨y, hy, hay⟩ := Kunb a
  refine (isCompact_Icc (a := 0) (b := y)).of_isClosed_subset (hl.isClosed_preimage _) ?_
  intro x hx
  constructor
  · by_contra h
    have hx' : rate J K c x ≤ a := hx
    rw [rate_neg (not_le.1 h)] at hx'
    simp at hx'
  · by_contra h
    have hx' : rate J K c x ≤ a := hx
    have := (rate_K (J := J) (not_le.1 h) hy).trans hx'
    rw [EReal.coe_le_coe_iff] at this
    linarith

end rate

/-! ### From tail estimates to the large deviation principle -/

lemma low_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ → Set Ω} {B : ℝ}
    (h : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (B + δ))) ≤ μ.real (s n)) :
    ((-B : ℝ) : EReal) ≤ liminf (fun n => scaledLog n (μ (s n))) atTop := by
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro z hz
  rw [EReal.coe_lt_coe_iff] at hz
  have h1 := h (-B - z) (by linarith)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have := le_scaledLog hn1 hn
  have h2 : -(B + (-B - z)) = z := by ring
  rwa [h2] at this

lemma up_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℕ → Set Ω} {A : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, μ.real (s n) ≤ Real.exp (-(n * A))) :
    limsup (fun n => scaledLog n (μ (s n))) atTop ≤ ((-A : ℝ) : EReal) := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  exact scaledLog_le hn1 (measure_ne_top _ _) hn

structure Tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (J K : ℝ → ℝ) (c : ℝ) : Prop where
  meas : ∀ n, Measurable (X n)
  hc : 0 ≤ c
  pos : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω
  Jup : ∀ y > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    μ.real {ω | X n ω ≤ y} ≤ Real.exp (-(n * (J y - δ)))
  Jlo : ∀ y > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    Real.exp (-(n * (J y + δ))) ≤ μ.real {ω | X n ω ≤ y}
  Kup : ∀ y > c, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    μ.real {ω | y ≤ X n ω} ≤ Real.exp (-(n * (K y - δ)))
  Klo : ∀ y > c, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    Real.exp (-(n * (K y + δ))) ≤ μ.real {ω | y ≤ X n ω}
  J0 : ∀ y > 0, 0 ≤ J y
  Jpos : ∀ y, 0 < y → y < c → 0 < J y
  Jzero : ∀ y > c, J y = 0
  Janti : ∀ x y, 0 < x → x < y → y < c → J y < J x
  Kpos : ∀ y > c, 0 < K y
  Kmono : ∀ x y, c < x → x < y → K x < K y
  Kunb : ∀ A : ℝ, ∃ y > c, A < K y

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {J K : ℝ → ℝ} {c : ℝ}

lemma Tails.neg (T : Tails μ X J K c) {y : ℝ} (hy : y < 0) (n : ℕ) :
    μ.real {ω | X n ω ≤ y} = 0 := by
  rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero]
  refine (measure_mono_null ?_ (ae_iff.1 (T.pos n))).le
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  linarith

lemma Tails.left (T : Tails μ X J K c) {y : ℝ} (hy : y < c) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, μ.real {ω | X n ω ≤ y} ≤ Real.exp (-(n * δ)) := by
  rcases lt_or_ge y 0 with h | h
  · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    rw [T.neg h]; exact (Real.exp_pos _).le
  · have hz : 0 < max y (c / 2) := lt_max_of_lt_right (by linarith)
    have hz' : max y (c / 2) < c := max_lt hy (by linarith)
    have hJ := T.Jpos _ hz hz'
    refine ⟨J (max y (c / 2)) / 2, by positivity, ?_⟩
    filter_upwards [T.Jup _ hz _ (half_pos hJ)] with n hn
    refine (measureReal_mono ?_).trans (hn.trans (le_of_eq (by congr 2; ring)))
    intro ω hω
    exact le_trans (show X n ω ≤ y from hω) (le_max_left _ _)

lemma Tails.right (T : Tails μ X J K c) {y : ℝ} (hy : c < y) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, μ.real {ω | y ≤ X n ω} ≤ Real.exp (-(n * δ)) := by
  have hK := T.Kpos _ hy
  refine ⟨K y / 2, by positivity, ?_⟩
  filter_upwards [T.Kup _ hy _ (half_pos hK)] with n hn
  exact hn.trans (le_of_eq (by congr 2; ring))

lemma Tails.rate_c (T : Tails μ X J K c) : rate J K c c ≤ 0 := by
  by_contra h
  rcases lt_rate le_rfl (by simpa using h) with h | ⟨y, h1, _, h2⟩ | ⟨y, h1, h2, _⟩
  · exact absurd T.hc (not_le.2 h)
  · rw [T.Jzero y h1] at h2; exact lt_irrefl _ h2
  · exact lt_asymm h1 h2

lemma Tails.upper (T : Tails μ X J K c) (F : Set ℝ) (hF : IsClosed F) :
    limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤ -sInf (rate J K c '' F) := by
  rw [EReal.le_neg, ← EReal.ge_of_forall_gt_iff_ge]
  intro A hA
  rw [EReal.le_neg, ← EReal.coe_neg]
  rcases lt_or_ge A 0 with hA0 | hA0
  · refine (up_bound (A := 0) (Eventually.of_forall fun n => ?_)).trans ?_
    · simpa using measureReal_le_one
    · rw [EReal.coe_le_coe_iff]; linarith
  have hlt : ∀ x ∈ F, (A : EReal) < rate J K c x := fun x hx =>
    hA.trans_le (sInf_le (mem_image_of_mem _ hx))
  have hcF : c ∉ F := by
    intro h
    have := (hlt c h).trans_le T.rate_c
    have h2 : A < 0 := by exact_mod_cast this
    linarith
  have hl : ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      μ.real {ω | X n ω ∈ F ∧ X n ω < c} ≤ Real.exp (-(n * (A + η))) := by
    rcases (F ∩ Iio c).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
      have : {ω | X n ω ∈ F ∧ X n ω < c} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        have : X n ω ∈ F ∩ Iio c := h
        rw [he] at this; exact this
      rw [this, measureReal_empty]; exact (Real.exp_pos _).le
    · have hbd : BddAbove (F ∩ Iio c) := ⟨c, fun x hx => le_of_lt hx.2⟩
      set x := sSup (F ∩ Iio c) with hx
      have hxF : x ∈ F := by
        have := csSup_mem_closure hne hbd
        exact hF.closure_subset (closure_mono inter_subset_left this)
      have hxc : x < c := lt_of_le_of_ne (csSup_le hne fun x hx => le_of_lt hx.2)
        (fun h => hcF (h ▸ hxF))
      have hle : ∀ n ω, X n ω ∈ F ∧ X n ω < c → X n ω ≤ x := fun n ω h => le_csSup hbd h
      rcases lt_rate hA0 (hlt x hxF) with h | ⟨y, h1, h0, h2⟩ | ⟨y, h1, h2, _⟩
      · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
        exact ((measureReal_mono (hle n)).trans (T.neg h n).le).trans (Real.exp_pos _).le
      · refine ⟨(J y - A) / 2, by linarith, ?_⟩
        filter_upwards [T.Jup y h0 ((J y - A) / 2) (by linarith)] with n hn
        refine (measureReal_mono fun ω hω => (hle n ω hω).trans h1.le).trans
          (hn.trans (le_of_eq (by congr 2; ring)))
      · linarith
  have hr : ∃ η > 0, ∀ᶠ n : ℕ in atTop,
      μ.real {ω | X n ω ∈ F ∧ c < X n ω} ≤ Real.exp (-(n * (A + η))) := by
    rcases (F ∩ Ioi c).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
      have : {ω | X n ω ∈ F ∧ c < X n ω} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        have : X n ω ∈ F ∩ Ioi c := h
        rw [he] at this; exact this
      rw [this, measureReal_empty]; exact (Real.exp_pos _).le
    · have hbd : BddBelow (F ∩ Ioi c) := ⟨c, fun x hx => le_of_lt hx.2⟩
      set x := sInf (F ∩ Ioi c) with hx
      have hxF : x ∈ F := by
        have := csInf_mem_closure hne hbd
        exact hF.closure_subset (closure_mono inter_subset_left this)
      have hxc : c < x := lt_of_le_of_ne (le_csInf hne fun x hx => le_of_lt hx.2)
        (fun h => hcF (h ▸ hxF))
      have hle : ∀ n ω, X n ω ∈ F ∧ c < X n ω → x ≤ X n ω := fun n ω h => csInf_le hbd h
      rcases lt_rate hA0 (hlt x hxF) with h | ⟨y, h1, h0, h2⟩ | ⟨y, h1, h2, h3⟩
      · linarith [T.hc]
      · rw [T.Jzero y (hxc.trans h1)] at h2; linarith
      · refine ⟨(K y - A) / 2, by linarith, ?_⟩
        filter_upwards [T.Kup y h1 ((K y - A) / 2) (by linarith)] with n hn
        refine (measureReal_mono fun ω hω => h2.le.trans (hle n ω hω)).trans
          (hn.trans (le_of_eq (by congr 2; ring)))
  obtain ⟨η₁, hη₁, h1⟩ := hl
  obtain ⟨η₂, hη₂, h2⟩ := hr
  refine up_bound ?_
  filter_upwards [h1, h2, evk 2 (show A < A + η₁ by linarith), evk 2 (show A < A + η₂ by linarith)]
    with n h1 h2 h3 h4
  have h5 : X n ⁻¹' F ⊆ {ω | X n ω ∈ F ∧ X n ω < c} ∪ {ω | X n ω ∈ F ∧ c < X n ω} := by
    intro ω hω
    rcases lt_trichotomy (X n ω) c with h | h | h
    · exact Or.inl ⟨hω, h⟩
    · exact absurd (h ▸ hω : c ∈ F) hcF
    · exact Or.inr ⟨hω, h⟩
  have h6 := (measureReal_mono (μ := μ) h5).trans (measureReal_union_le _ _)
  linarith

lemma Tails.lower (T : Tails μ X J K c) (G : Set ℝ) (hG : IsOpen G) :
    -sInf (rate J K c '' G) ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
  rw [EReal.neg_le]
  refine le_sInf ?_
  rintro _ ⟨x, hxG, rfl⟩
  rw [EReal.neg_le]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [rate_neg hx0]; simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG x hxG
  have hsub : ∀ z, x - r < z → z < x + r → z ∈ G := fun z h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have key : ∀ B : ℝ, (B : EReal) ≤ rate J K c x →
      (∀ δ > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (B + δ))) ≤ μ.real (X n ⁻¹' G)) →
      -rate J K c x ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
    intro B hB h
    refine le_trans ?_ (low_bound h)
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2 hB
  rcases lt_trichotomy x c with hxc | rfl | hxc
  · -- left of `c`
    obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min hxc (show x < x + r by linarith))
    have hbc := hb2.trans_le (min_le_left _ _)
    have hbr := hb2.trans_le (min_le_right _ _)
    have hb0 : 0 < b := by linarith
    refine key (J b) (rate_J hb1 hb0) ?_
    have ha : ∃ a, x - r < a ∧ a < x ∧ ∀ᶠ n : ℕ in atTop,
        μ.real {ω | X n ω ≤ a} ≤ 1 / 2 * μ.real {ω | X n ω ≤ b} := by
      rcases hx0.eq_or_lt with h0 | h0
      · refine ⟨x - r / 2, by linarith, by linarith, Eventually.of_forall fun n => ?_⟩
        rw [T.neg (by linarith)]; positivity
      · obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt h0 (show x - r < x by linarith))
        have ha0 := (le_max_left _ _).trans_lt ha1
        have har := (le_max_right _ _).trans_lt ha1
        refine ⟨a, har, ha2, ?_⟩
        have hJ := T.Janti a b ha0 (by linarith) hbc
        set δ := (J a - J b) / 4 with hδ
        filter_upwards [T.Jup a ha0 δ (by linarith), T.Jlo b hb0 δ (by linarith),
          evk 2 (show J b + δ < J a - δ by linarith)] with n h1 h2 h3
        linarith
    obtain ⟨a, har, hax, ha⟩ := ha
    intro δ hδ
    filter_upwards [ha, T.Jlo b hb0 (δ / 2) (by linarith),
      evk 2 (show J b + δ / 2 < J b + δ by linarith)] with n h1 h2 h3
    have h4 : {ω | X n ω ≤ b} ⊆ {ω | X n ω ≤ a} ∪ X n ⁻¹' G := by
      intro ω hω
      rcases le_or_gt (X n ω) a with h | h
      · exact Or.inl h
      · exact Or.inr (hsub _ (by linarith) (lt_of_le_of_lt hω hbr))
    have h5 := (measureReal_mono (μ := μ) h4).trans (measureReal_union_le _ _)
    linarith
  · -- at `c`
    refine key 0 (by simpa using rate_nonneg _) ?_
    intro δ hδ
    obtain ⟨δ₁, hδ₁, h1⟩ := T.left (show x - r / 2 < x by linarith)
    obtain ⟨δ₂, hδ₂, h2⟩ := T.right (show x < x + r / 2 by linarith)
    filter_upwards [h1, h2, evk 4 hδ₁, evk 4 hδ₂, evk 2 (show (0:ℝ) < 0 + δ by linarith)]
      with n h1 h2 h3 h4 h5
    have h6 : (univ : Set Ω) ⊆
        ({ω | X n ω ≤ x - r / 2} ∪ {ω | x + r / 2 ≤ X n ω}) ∪ X n ⁻¹' G := by
      intro ω _
      rcases le_or_gt (X n ω) (x - r / 2) with h | h
      · exact Or.inl (Or.inl h)
      rcases le_or_gt (x + r / 2) (X n ω) with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hsub _ (by linarith) (by linarith))
    have h7 := (measureReal_mono (μ := μ) h6).trans ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _))
    rw [probReal_univ] at h7
    simp only [mul_zero, neg_zero, Real.exp_zero] at h3 h4 h5
    linarith
  · -- right of `c`
    obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hxc (show x - r < x by linarith))
    have hac := (le_max_left _ _).trans_lt ha1
    have har := (le_max_right _ _).trans_lt ha1
    obtain ⟨b, hb1, hb2⟩ := exists_between (show x < x + r by linarith)
    refine key (K a) (rate_K ha2 hac) ?_
    have hK := T.Kmono a b hac (by linarith)
    intro δ hδ
    set η := min (δ / 2) ((K b - K a) / 4) with hη
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ (K b - K a) / 4 := min_le_right _ _
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    filter_upwards [T.Klo a hac η hη0, T.Kup b (by linarith) η hη0,
      evk 2 (show K a + η < K b - η by linarith),
      evk 2 (show K a + η < K a + δ by linarith)] with n h1 h2 h3 h5
    have h4 : {ω | a ≤ X n ω} ⊆ {ω | b ≤ X n ω} ∪ X n ⁻¹' G := by
      intro ω hω
      rcases le_or_gt b (X n ω) with h | h
      · exact Or.inl h
      · exact Or.inr (hsub _ (lt_of_lt_of_le har hω) (by linarith))
    have h5 := (measureReal_mono (μ := μ) h4).trans (measureReal_union_le _ _)
    linarith

lemma bc_aux {s : ℕ → Set Ω} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, μ.real (s n) ≤ Real.exp (-(n * δ))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ s n := by
  refine ae_eventually_notMem ?_
  have hsum : Summable fun n => μ.real (s n) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (Real.exp (-δ)) ^ n) ?_ ?_
    · exact summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using hδ)
    · filter_upwards [h] with n hn
      rw [Real.norm_of_nonneg measureReal_nonneg, ← Real.exp_nat_mul]
      exact hn.trans (le_of_eq (by congr 1; ring))
  have := hsum.tsum_ofReal_ne_top
  simpa [measureReal_def, ENNReal.ofReal_toReal, measure_ne_top] using this

lemma Tails.conv (T : Tails μ X J K c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 c) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, ¬ (X n ω ≤ c - 1 / ((k:ℝ) + 1)) := by
    rw [ae_all_iff]
    intro k
    obtain ⟨δ, hδ, h⟩ := T.left (show c - 1 / ((k:ℝ) + 1) < c by
      have : 0 < 1 / ((k:ℝ) + 1) := by positivity
      linarith)
    exact bc_aux hδ h
  have h2 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, ¬ (c + 1 / ((k:ℝ) + 1) ≤ X n ω) := by
    rw [ae_all_iff]
    intro k
    obtain ⟨δ, hδ, h⟩ := T.right (show c < c + 1 / ((k:ℝ) + 1) by
      have : 0 < 1 / ((k:ℝ) + 1) := by positivity
      linarith)
    exact bc_aux hδ h
  filter_upwards [h1, h2] with ω h1 h2
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 k).and (h2 k))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [not_le.1 h3, not_le.1 h4]

theorem Tails.final (T : Tails μ X J K c) :
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ X I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (nhds c)) :=
  ⟨rate J K c, c, rate_good T.J0 T.Kpos T.Kunb, ⟨T.lower, T.upper⟩, T.conv⟩

end

/-! ### Rooted trees -/

/-- the edge below `v` indexed by the edge `e` of the tree -/
def ch {d : ℕ} (v : List (Fin d)) : Edge d ↪ Edge d :=
  ⟨fun e => ⟨v ++ e.val, by simp [e.2]⟩, fun a b h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (List.append_cancel_left this)⟩

@[simp] lemma ch_val {d : ℕ} (v : List (Fin d)) (e : Edge d) : (ch v e).val = v ++ e.val := rfl

lemma rooted_graft {d : ℕ} {P T : Finset (Edge d)} {v : List (Fin d)} (hP : Rooted P)
    (hv : ∀ h : v ≠ [], (⟨v, h⟩ : Edge d) ∈ P) (hT : Rooted T) : Rooted (P ∪ T.map (ch v)) := by
  intro e he h
  rcases Finset.mem_union.1 he with he | he
  · exact Finset.mem_union_left _ (hP e he h)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 he
    have h1 : (ch v u).val.dropLast = v ++ u.val.dropLast := by
      rw [ch_val, List.dropLast_append_of_ne_nil u.2]
    by_cases hu' : u.val.dropLast = []
    · have h2 : (ch v u).val.dropLast = v := by rw [h1, hu', List.append_nil]
      have h3 : v ≠ [] := h2 ▸ h
      have : (⟨(ch v u).val.dropLast, h⟩ : Edge d) = ⟨v, h3⟩ := Subtype.ext h2
      rw [this]; exact Finset.mem_union_left _ (hv h3)
    · have : (⟨(ch v u).val.dropLast, h⟩ : Edge d) = ch v ⟨u.val.dropLast, hu'⟩ :=
        Subtype.ext h1
      rw [this]; exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (hT u hu hu'))

lemma disj_graft {d : ℕ} {P : Finset (Edge d)} {v : List (Fin d)}
    (hl : ∀ e ∈ P, e.val.length ≤ v.length) (T : Finset (Edge d)) :
    Disjoint P (T.map (ch v)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 he'
  have h1 := hl _ he
  have h2 : 0 < u.val.length := List.length_pos_iff.2 u.2
  rw [ch_val, List.length_append] at h1
  omega

lemma exists_path {d : ℕ} (v : List (Fin d)) : ∃ P : Finset (Edge d), Rooted P ∧
    P.card = v.length ∧ (∀ e ∈ P, e.val.length ≤ v.length) ∧
    (∀ h : v ≠ [], (⟨v, h⟩ : Edge d) ∈ P) ∧
    ∀ T : Finset (Edge d), Rooted T → (∀ h : v ≠ [], (⟨v, h⟩ : Edge d) ∈ T) → P ⊆ T := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨∅, by simp [Rooted], by simp, by simp, fun h => absurd rfl h, by simp⟩
  | append_singleton v a ih =>
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := ih
    have hne : v ++ [a] ≠ [] := by simp
    have hnot : (⟨v ++ [a], hne⟩ : Edge d) ∉ P := by
      intro h
      have := h3 _ h
      simp at this
    refine ⟨insert ⟨v ++ [a], hne⟩ P, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he h
      rcases Finset.mem_insert.1 he with rfl | he
      · have h6 : (v ++ [a]).dropLast = v := by simp
        have h7 : v ≠ [] := by
          intro hv; apply h; simp [hv]
        have : (⟨(v ++ [a]).dropLast, h⟩ : Edge d) = ⟨v, h7⟩ := Subtype.ext h6
        exact Finset.mem_insert_of_mem (this ▸ h4 h7)
      · exact Finset.mem_insert_of_mem (h1 e he h)
    · rw [Finset.card_insert_of_notMem hnot, h2]; simp
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact le_rfl
      · have := h3 e he
        simp only [List.length_append]; omega
    · intro _; exact Finset.mem_insert_self _ _
    · intro T hT hv
      refine Finset.insert_subset (hv hne) (h5 T hT fun h7 => ?_)
      have h6 : (v ++ [a]).dropLast = v := by simp
      have := hT _ (hv hne) (by simpa using h7)
      have h8 : (⟨(v ++ [a]).dropLast, by simpa using h7⟩ : Edge d) = ⟨v, h7⟩ := Subtype.ext h6
      exact h8 ▸ this

lemma rooted_len {d : ℕ} {T : Finset (Edge d)} (hT : Rooted T) {e : Edge d} (he : e ∈ T) :
    e.val.length ≤ T.card := by
  obtain ⟨P, _, h2, _, _, h5⟩ := exists_path e.val
  rw [← h2]
  exact Finset.card_le_card (h5 T hT fun _ => he)

lemma edges_finite (d n : ℕ) : {e : Edge d | e.val.length ≤ n}.Finite :=
  (List.finite_length_le (Fin d) n).preimage Subtype.val_injective.injOn

lemma trees_finite (d n : ℕ) : {T : Finset (Edge d) | T.card = n ∧ Rooted T}.Finite := by
  refine ((edges_finite d n).toFinset.powerset.finite_toSet).subset ?_
  rintro T ⟨h1, h2⟩
  simp only [Finset.coe_powerset, mem_preimage, mem_powerset_iff]
  intro e he
  have := rooted_len h2 he
  simp only [Finite.coe_toFinset, mem_ofPred_eq]
  omega

noncomputable def trees (d n : ℕ) : Finset (Finset (Edge d)) := (trees_finite d n).toFinset

lemma mem_trees {d n : ℕ} {T : Finset (Edge d)} : T ∈ trees d n ↔ T.card = n ∧ Rooted T := by
  simp [trees]

lemma trees_nonempty (d n : ℕ) [NeZero d] : (trees d n).Nonempty := by
  obtain ⟨P, h1, h2, _⟩ := exists_path (List.replicate n (0 : Fin d))
  exact ⟨P, mem_trees.2 ⟨by simpa using h2, h1⟩⟩

/-- the minimal weight of a rooted tree with `n` edges -/
noncomputable def S {d : ℕ} [NeZero d] (x : Edge d → ℝ) (n : ℕ) : ℝ :=
  (trees d n).inf' (trees_nonempty d n) (fun T => ∑ e ∈ T, x e)

section S
variable {d : ℕ} [NeZero d] {x : Edge d → ℝ} {n : ℕ}

lemma S_le {T : Finset (Edge d)} (h : T.card = n) (hT : Rooted T) : S x n ≤ ∑ e ∈ T, x e :=
  Finset.inf'_le _ (mem_trees.2 ⟨h, hT⟩)

lemma exists_S (x : Edge d → ℝ) (n : ℕ) :
    ∃ T : Finset (Edge d), T.card = n ∧ Rooted T ∧ S x n = ∑ e ∈ T, x e := by
  obtain ⟨T, h1, h2⟩ := Finset.exists_mem_eq_inf' (trees_nonempty d n) (fun T => ∑ e ∈ T, x e)
  exact ⟨T, (mem_trees.1 h1).1, (mem_trees.1 h1).2, h2⟩

lemma S_le_iff {s : ℝ} : S x n ≤ s ↔ ∃ T ∈ trees d n, ∑ e ∈ T, x e ≤ s := by
  simp [S, Finset.inf'_le_iff]

lemma minAverage_eq {Ω : Type*} (w : Edge d → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minAverage w n ω = S (fun e => w e ω) n / n := by
  unfold minAverage
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨T, h1, h2, h3⟩ := exists_S (fun e => w e ω) n
    exact ⟨T, h1, h2, by rw [h3]⟩
  · rintro _ ⟨T, h1, h2, rfl⟩
    have := S_le (x := fun e => w e ω) h1 h2
    gcongr

lemma measurable_S (n : ℕ) : Measurable (fun x : Edge d → ℝ => S x n) := by
  have h : Measurable ((trees d n).inf' (trees_nonempty d n)
      (fun (T : Finset (Edge d)) (x : Edge d → ℝ) => ∑ e ∈ T, x e)) :=
    Finset.inf'_induction (trees_nonempty d n) _ (p := Measurable)
      (fun _ h1 _ h2 => h1.inf h2) (fun T _ => by fun_prop)
  have h2 : (fun x : Edge d → ℝ => S x n) = (trees d n).inf' (trees_nonempty d n)
      (fun (T : Finset (Edge d)) (x : Edge d → ℝ) => ∑ e ∈ T, x e) := by
    ext x; rw [Finset.inf'_apply]; rfl
  rw [h2]; exact h

lemma S_graft {P : Finset (Edge d)} {v : List (Fin d)} (hP : Rooted P)
    (hl : ∀ e ∈ P, e.val.length ≤ v.length) (hv : ∀ h : v ≠ [], (⟨v, h⟩ : Edge d) ∈ P)
    (x : Edge d → ℝ) (n : ℕ) :
    S x (P.card + n) ≤ ∑ e ∈ P, x e + S (fun e => x (ch v e)) n := by
  obtain ⟨T, h1, h2, h3⟩ := exists_S (fun e => x (ch v e)) n
  have h4 := disj_graft hl T
  have h5 : S x (P.card + n) ≤ ∑ e ∈ P ∪ T.map (ch v), x e :=
    S_le (by rw [Finset.card_union_of_disjoint h4, Finset.card_map, h1]) (rooted_graft hP hv h2)
  rw [Finset.sum_union h4, Finset.sum_map] at h5
  rw [h3]; exact h5

/-- the root edge with label `i` -/
def re {d : ℕ} (i : Fin d) : Edge d := ⟨[i], by simp⟩

lemma S_succ_le (x : Edge d → ℝ) (n : ℕ) (i : Fin d) :
    S x (n + 1) ≤ x (re i) + S (fun e => x (ch [i] e)) n := by
  have h : Rooted ({re i} : Finset (Edge d)) := by
    intro e he h
    rw [Finset.mem_singleton] at he; subst he
    exact absurd rfl h
  have := S_graft (P := {re i}) (v := [i]) h (by simp [re]) (by simp [re]) x n
  rwa [Finset.card_singleton, add_comm 1 n, Finset.sum_singleton] at this

lemma S_nonneg (hx : ∀ e, 0 ≤ x e) (n : ℕ) : 0 ≤ S x n := by
  obtain ⟨T, _, _, h3⟩ := exists_S x n
  rw [h3]; exact Finset.sum_nonneg fun e _ => hx e

lemma S_mono (hx : ∀ e, 0 ≤ x e) : Monotone (S x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  obtain ⟨T, h1, h2, h3⟩ := exists_S x (n + 1)
  have hne : T.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T (fun e => e.val.length) hne
  rw [h3, ← Finset.add_sum_erase T x hm]
  have h4 : S x n ≤ ∑ e ∈ T.erase m, x e := by
    refine S_le (by rw [Finset.card_erase_of_mem hm, h1]; rfl) ?_
    intro e he h
    have he' := Finset.mem_of_mem_erase he
    refine Finset.mem_erase.2 ⟨?_, h2 e he' h⟩
    intro h5
    have h6 := hmax e he'
    rw [← h5] at h6
    simp only [List.length_dropLast] at h6
    have := List.length_pos_iff.2 e.2
    omega
  linarith [hx m]

lemma exists_root_edge {d : ℕ} {T : Finset (Edge d)} (hT : Rooted T) (hne : T.Nonempty) :
    ∃ i, re i ∈ T := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image T (fun e => e.val.length) hne
  have h1 : m.val.dropLast = [] := by
    by_contra h
    have h2 := hmin _ (hT m hm h)
    simp only [List.length_dropLast] at h2
    have := List.length_pos_iff.2 m.2
    omega
  have h3 : m.val.length = 1 := by
    have h4 := congrArg List.length h1
    simp only [List.length_dropLast, List.length_nil] at h4
    have := List.length_pos_iff.2 m.2
    omega
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 h3
  exact ⟨i, by have : re i = m := Subtype.ext hi.symm
               rw [this]; exact hm⟩

/-- the weights with the root edges removed -/
def cut {d : ℕ} (x : Edge d → ℝ) (e : Edge d) : ℝ := if e.val.length = 1 then 0 else x e

lemma cut_le {d : ℕ} {x : Edge d → ℝ} (hx : ∀ e, 0 ≤ x e) (e : Edge d) : cut x e ≤ x e := by
  unfold cut; split_ifs <;> simp [hx e]

lemma S_root_lower (hx : ∀ e, 0 ≤ x e) {t : ℝ} (ht : ∀ i, t ≤ x (re i)) (hn : 1 ≤ n) :
    t + S (cut x) n ≤ S x n := by
  obtain ⟨T, h1, h2, h3⟩ := exists_S x n
  obtain ⟨i, hi⟩ := exists_root_edge h2 (by rw [← Finset.card_pos]; omega)
  have h4 := S_le (x := cut x) h1 h2
  have h5 : cut x (re i) = 0 := by simp [cut, re]
  rw [h3, ← Finset.add_sum_erase T x hi]
  rw [← Finset.add_sum_erase T (cut x) hi, h5, zero_add] at h4
  have h6 : ∑ e ∈ T.erase (re i), cut x e ≤ ∑ e ∈ T.erase (re i), x e :=
    Finset.sum_le_sum fun e _ => cut_le hx e
  linarith [ht i]

lemma S_root_upper (hx : ∀ e, 0 ≤ x e) : S x n ≤ S (cut x) n + ∑ i, x (re i) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_S (cut x) n
  refine (S_le (x := x) h1 h2).trans ?_
  rw [h3]
  have hinj : Function.Injective (re : Fin d → Edge d) := by
    intro i j h
    have := congrArg Subtype.val h
    simpa [re] using this
  have h4 : ∀ e, x e = cut x e + (if e.val.length = 1 then x e else 0) := by
    intro e; unfold cut; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun e _ => h4 e), Finset.sum_add_distrib, ← Finset.sum_filter]
  gcongr
  have h5 : ∑ i, x (re i) = ∑ e ∈ Finset.univ.map ⟨re, hinj⟩, x e := by
    rw [Finset.sum_map]; rfl
  rw [h5]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hx e
  intro e he
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 (Finset.mem_filter.1 he).2
  exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext hi.symm⟩

end S

/-! ### The case of a path -/

lemma uniq {T T' : Finset (Edge 1)} (hT : Rooted T) (hT' : Rooted T') (h : T.card = T'.card) :
    T = T' := by
  have hinj : Function.Injective (fun e : Edge 1 => e.val.length) := by
    intro a b hab
    refine Subtype.ext (List.ext_get hab fun n h1 h2 => Subsingleton.elim _ _)
  have key : ∀ T : Finset (Edge 1), Rooted T →
      T.map ⟨fun e : Edge 1 => e.val.length, hinj⟩ = Finset.Icc 1 T.card := by
    intro T hT
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    intro k hk
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hk
    exact Finset.mem_Icc.2 ⟨List.length_pos_iff.2 e.2, rooted_len hT he⟩
  exact Finset.map_injective _ ((key T hT).trans ((h ▸ (key T' hT').symm)))

lemma S_add_one {P : Finset (Edge 1)} {v : List (Fin 1)} (hP : Rooted P)
    (hl : ∀ e ∈ P, e.val.length ≤ v.length) (hv : ∀ h : v ≠ [], (⟨v, h⟩ : Edge 1) ∈ P)
    (x : Edge 1 → ℝ) (n : ℕ) :
    S x P.card + S (fun e => x (ch v e)) n ≤ S x (P.card + n) := by
  obtain ⟨T, h1, h2, h3⟩ := exists_S x (P.card + n)
  obtain ⟨T', h1', h2', h3'⟩ := exists_S (fun e => x (ch v e)) n
  have h4 := disj_graft hl T'
  have : T = P ∪ T'.map (ch v) := uniq h2 (rooted_graft hP hv h2')
    (by rw [Finset.card_union_of_disjoint h4, Finset.card_map, h1, h1'])
  rw [h3, h3', this, Finset.sum_union h4, Finset.sum_map]
  have := S_le (x := x) rfl hP
  linarith

/-! ### The exponential law -/

lemma exp_lint {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(expMeasure r) = ENNReal.ofReal (r / (r - t)) := by
  have h1 : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  have hm : ∀ s, Measurable (exponentialPDF s) := fun s =>
    (measurable_exponentialPDFReal s).ennreal_ofReal
  have hrt : 0 < r - t := by linarith
  rw [h1, lintegral_withDensity_eq_lintegral_mul _ (hm r) (by fun_prop)]
  have h2 : ∀ x, (exponentialPDF r * fun x => ENNReal.ofReal (Real.exp (t * x))) x =
      ENNReal.ofReal (r / (r - t)) * exponentialPDF (r - t) x := by
    intro x
    simp only [Pi.mul_apply, exponentialPDF_eq]
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : Real.exp (-((r - t) * x)) = Real.exp (-(r * x)) * Real.exp (t * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; field_simp
    · simp
  rw [lintegral_congr h2, lintegral_const_mul _ (hm _), lintegral_exponentialPDF_eq_one hrt,
    mul_one]

lemma exp_int {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x => Real.exp (t * x)) (expMeasure r) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    exp_lint hr ht]
  exact ENNReal.ofReal_lt_top

lemma exp_mgf {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    ∫ x, Real.exp (t * x) ∂(expMeasure r) = r / (r - t) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), exp_lint hr ht, ENNReal.toReal_ofReal]
  have : 0 < r - t := by linarith
  positivity

lemma exp_Iic {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    (expMeasure r).real (Iic a) = 1 - Real.exp (-(r * a)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, if_pos ha]

lemma exp_Ici {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Real.exp (-(r * a)) ≤ (expMeasure r).real (Ici a) := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 : (expMeasure r).real (Iic a)ᶜ = 1 - (expMeasure r).real (Iic a) :=
    probReal_compl_eq_one_sub measurableSet_Iic
  rw [exp_Iic hr ha, compl_Iic] at h1
  have h2 : (expMeasure r).real (Ioi a) ≤ (expMeasure r).real (Ici a) :=
    measureReal_mono Ioi_subset_Ici_self
  linarith

lemma exp_nonneg {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 := exp_Iic hr le_rfl
  rw [mul_zero, neg_zero, Real.exp_zero, sub_self, measureReal_eq_zero_iff] at h1
  rw [ae_iff]
  refine measure_mono_null ?_ h1
  intro x hx
  exact (not_le.1 hx).le

/-! ### Independent exponential weights -/

structure Good {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Edge d → Ω → ℝ) :
    Prop where
  ind : iIndepFun w μ
  meas : ∀ e, Measurable (w e)
  law : ∀ e, μ.map (w e) = expMeasure (1 / (d : ℝ))

/-- the information carried by the edges in `U` -/
abbrev F {d : ℕ} {Ω : Type*} (w : Edge d → Ω → ℝ) (U : Set (Edge d)) : MeasurableSpace Ω :=
  ⨆ e ∈ U, MeasurableSpace.comap (w e) inferInstance

section F
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {w : Edge d → Ω → ℝ}

lemma F_meas (w : Edge d → Ω → ℝ) {U : Set (Edge d)} {e : Edge d} (he : e ∈ U) :
    Measurable[F w U] (w e) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le e he le_rfl

lemma F_le (hw : ∀ e, Measurable (w e)) (U : Set (Edge d)) : F w U ≤ mΩ :=
  iSup₂_le fun e _ => measurable_iff_comap_le.1 (hw e)

lemma F_mono (w : Edge d → Ω → ℝ) {U V : Set (Edge d)} (h : U ⊆ V) : F w U ≤ F w V :=
  biSup_mono fun _ he => h he

lemma F_indep (h : Good μ w) {U V : Set (Edge d)} (hUV : Disjoint U V) :
    Indep (F w U) (F w V) μ :=
  indep_iSup_of_disjoint (fun e => measurable_iff_comap_le.1 (h.meas e))
    ((iIndepFun_iff_iIndep _ _ _).1 h.ind) hUV

lemma F_mul (h : Good μ w) {U V : Set (Edge d)} (hUV : Disjoint U V) {A B : Set Ω}
    (hA : MeasurableSet[F w U] A) (hB : MeasurableSet[F w V] B) :
    μ.real (A ∩ B) = μ.real A * μ.real B := by
  have := (Indep_iff _ _ _).1 (F_indep h hUV) A B hA hB
  rw [measureReal_def, this, ENNReal.toReal_mul]; rfl

lemma F_iIndep [IsProbabilityMeasure μ] (h : Good μ w) {ι : Type*} {U : ι → Set (Edge d)}
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) : iIndep (fun i => F w (U i)) μ := by
  classical
  rw [iIndep_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert,
      ← ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    refine (Indep_iff _ _ _).1 (F_indep h (U := U a) (V := ⋃ i ∈ s, U i) ?_) _ _
      (hf a (Finset.mem_insert_self _ _)) ?_
    · rw [disjoint_iUnion₂_right]
      intro i hi
      exact hU a i fun h => ha (h ▸ hi)
    · refine Finset.measurableSet_biInter _ fun i hi => ?_
      exact F_mono w (subset_biUnion_of_mem (u := U) (show i ∈ (s : Set ι) from hi)) _
        (hf i (Finset.mem_insert_of_mem hi))

lemma Good.shift (h : Good μ w) (v : List (Fin d)) : Good μ (fun e => w (ch v e)) :=
  ⟨h.ind.precomp (ch v).injective, fun e => h.meas _, fun e => h.law _⟩

lemma Good.ident [IsProbabilityMeasure μ] (h : Good μ w) (v : List (Fin d)) :
    IdentDistrib (fun ω e => w (ch v e) ω) (fun ω e => w e ω) μ μ where
  aemeasurable_fst := (measurable_pi_lambda _ fun e => h.meas _).aemeasurable
  aemeasurable_snd := (measurable_pi_lambda _ fun e => h.meas _).aemeasurable
  map_eq := by
    rw [h.ind.map_fun_eq_infinitePi_map h.meas,
      (h.shift v).ind.map_fun_eq_infinitePi_map (h.shift v).meas]
    simp only [h.law]

lemma Good.nonneg (h : Good μ w) (hd : 0 < d) : ∀ᵐ ω ∂μ, ∀ e, 0 ≤ w e ω := by
  rw [ae_all_iff]
  intro e
  have h1 := exp_nonneg (r := 1 / (d:ℝ)) (by positivity)
  rw [← h.law e] at h1
  exact ae_of_ae_map (h.meas e).aemeasurable h1

lemma Good.real (h : Good μ w) (e : Edge d) {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real (w e ⁻¹' s) = (expMeasure (1 / (d:ℝ))).real s := by
  rw [← h.law e, map_measureReal_apply (h.meas e) hs]

lemma Good.int (h : Good μ w) (hd : 0 < d) {t : ℝ} (ht : t < 1 / d) (e : Edge d) :
    Integrable (fun ω => Real.exp (t * w e ω)) μ := by
  have h1 := exp_int (r := 1 / (d:ℝ)) (by positivity) ht
  rw [← h.law e] at h1
  exact h1.comp_measurable (h.meas e)

lemma Good.mgf (h : Good μ w) (hd : 0 < d) {t : ℝ} (ht : t < 1 / d) (e : Edge d) :
    mgf (w e) μ t = (1 / d) / (1 / d - t) := by
  rw [← exp_mgf (r := 1 / (d:ℝ)) (by positivity) ht, ← h.law e,
    integral_map (h.meas e).aemeasurable (by fun_prop)]
  rfl

lemma Good.sum_int [IsProbabilityMeasure μ] (h : Good μ w) (hd : 0 < d) {t : ℝ} (ht : t < 1 / d)
    (P : Finset (Edge d)) : Integrable (fun ω => Real.exp (t * ∑ e ∈ P, w e ω)) μ := by
  have := h.ind.integrable_exp_mul_sum h.meas (s := P) fun e _ => h.int hd ht e
  simpa using this

lemma Good.sum_mgf [IsProbabilityMeasure μ] (h : Good μ w) (hd : 0 < d) {t : ℝ} (ht : t < 1 / d)
    (P : Finset (Edge d)) :
    ProbabilityTheory.mgf (fun ω => ∑ e ∈ P, w e ω) μ t = ((1 / d) / (1 / d - t)) ^ P.card := by
  have h1 := h.ind.mgf_sum h.meas P (t := t)
  have h2 : (∑ i ∈ P, w i) = fun ω => ∑ e ∈ P, w e ω := by ext; simp
  rw [← h2, h1, Finset.prod_congr rfl fun e _ => h.mgf hd ht e, Finset.prod_const]

lemma Good.sum_tail [IsProbabilityMeasure μ] (h : Good μ w) (hd : 0 < d) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < 1 / d) (P : Finset (Edge d)) (s : ℝ) :
    μ.real {ω | s ≤ ∑ e ∈ P, w e ω} ≤ Real.exp (-t * s) * ((1 / d) / (1 / d - t)) ^ P.card := by
  rw [← h.sum_mgf hd ht P]
  exact measure_ge_le_exp_mul_mgf s ht0 (h.sum_int hd ht P)

lemma Good.S_meas [NeZero d] (h : Good μ w) (n : ℕ) :
    Measurable (fun ω => S (fun e => w e ω) n) :=
  (measurable_S n).comp (measurable_pi_lambda _ fun e => h.meas _)

lemma S_measF [NeZero d] (w : Edge d → Ω → ℝ) {U : Set (Edge d)} (v : List (Fin d))
    (hU : ∀ e, ch v e ∈ U) (n : ℕ) :
    Measurable[F w U] (fun ω => S (fun e => w (ch v e) ω) n) :=
  (measurable_S n).comp (@measurable_pi_lambda _ _ _ (F w U) _ _ fun e => F_meas w (hU e))

lemma Good.S_ident [NeZero d] [IsProbabilityMeasure μ] (h : Good μ w) (v : List (Fin d)) (n : ℕ) :
    IdentDistrib (fun ω => S (fun e => w (ch v e) ω) n) (fun ω => S (fun e => w e ω) n) μ μ :=
  (h.ident v).comp (measurable_S n)

lemma Good.S_real [NeZero d] [IsProbabilityMeasure μ] (h : Good μ w) (v : List (Fin d)) (n : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real {ω | S (fun e => w (ch v e) ω) n ∈ s} = μ.real {ω | S (fun e => w e ω) n ∈ s} := by
  have := (h.S_ident v n).measure_mem_eq hs
  rw [measureReal_def, measureReal_def]
  exact congrArg _ this

/-! ### Lower tails are supermultiplicative -/

lemma Good.sup_mul [NeZero d] [IsProbabilityMeasure μ] (h : Good μ w) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (s t : ℝ) :
    μ.real {ω | S (fun e => w e ω) n ≤ s} * μ.real {ω | S (fun e => w e ω) m ≤ t} ≤
      μ.real {ω | S (fun e => w e ω) (n + m) ≤ s + t} := by
  classical
  have hV : ∀ T : Finset (Edge d), ∃ v : List (Fin d), T ∈ trees d n →
      (∀ h : v ≠ [], (⟨v, h⟩ : Edge d) ∈ T) ∧ ∀ e ∈ T, e.val.length ≤ v.length := by
    intro T
    by_cases hT : T ∈ trees d n
    · have h1 := (mem_trees.1 hT).1
      have hne : T.Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T (fun e => e.val.length) hne
      exact ⟨m.val, fun _ => ⟨fun _ => hm, hmax⟩⟩
    · exact ⟨[], fun h => absurd h hT⟩
  choose V hV using hV
  set B : Finset (Edge d) → Set Ω := fun T => {ω | ∑ e ∈ T, w e ω ≤ s} with hB
  set C : Finset (Edge d) → Set Ω := fun T => {ω | S (fun e => w (ch (V T) e) ω) m ≤ t} with hC
  set q := μ.real {ω | S (fun e => w e ω) m ≤ t} with hq
  have hBm : ∀ T : Finset (Edge d), ∀ U : Set (Edge d), (∀ e ∈ T, e ∈ U) →
      MeasurableSet[F w U] (B T) := by
    intro T U hU
    have : Measurable[F w U] (fun ω => ∑ e ∈ T, w e ω) :=
      Finset.measurable_fun_sum T fun e he => F_meas w (hU e he)
    exact this measurableSet_Iic
  have hCm : ∀ T : Finset (Edge d), MeasurableSet[F w (range (ch (V T)))] (C T) := by
    intro T
    exact S_measF w (V T) (fun e => mem_range_self e) m measurableSet_Iic
  have hCq : ∀ T, μ.real (C T) = q := fun T => h.S_real (V T) m measurableSet_Iic
  have hBm' : ∀ T, MeasurableSet (B T) := fun T => F_le h.meas univ _ (hBm T univ (by simp))
  have hCm' : ∀ T, MeasurableSet (C T) := fun T => F_le h.meas _ _ (hCm T)
  have key : ∀ 𝒯 : Finset (Finset (Edge d)), 𝒯 ⊆ trees d n →
      μ.real (⋃ T ∈ 𝒯, B T) * q ≤ μ.real (⋃ T ∈ 𝒯, B T ∩ C T) := by
    intro 𝒯
    induction 𝒯 using Finset.induction_on_max_value (fun T => (V T).length) with
    | empty => simp
    | insert a 𝒯 ha hmax ih =>
      intro hsub
      have ih := ih ((Finset.subset_insert _ _).trans hsub)
      have hat := hsub (Finset.mem_insert_self a 𝒯)
      set A := B a \ ⋃ T ∈ 𝒯, B T with hA
      have hAm : MeasurableSet[F w {e | e.val.length ≤ (V a).length}] A := by
        refine MeasurableSet.diff (hBm a _ (hV a hat).2) ?_
        refine Finset.measurableSet_biUnion _ fun T hT => hBm T _ fun e he => ?_
        exact ((hV T (hsub (Finset.mem_insert_of_mem hT))).2 e he).trans (hmax T hT)
      have hAC : μ.real (A ∩ C a) = μ.real A * q := by
        rw [← hCq a]
        refine F_mul h ?_ hAm (hCm a)
        rw [Set.disjoint_left]
        rintro _ he ⟨u, rfl⟩
        have h1 : (ch (V a) u).val.length ≤ (V a).length := he
        have h2 := List.length_pos_iff.2 u.2
        rw [ch_val, List.length_append] at h1
        omega
      have hUm : MeasurableSet (⋃ T ∈ 𝒯, B T) :=
        Finset.measurableSet_biUnion _ fun T _ => hBm' T
      have h1 : ⋃ T ∈ insert a 𝒯, B T = (⋃ T ∈ 𝒯, B T) ∪ A := by
        rw [Finset.set_biUnion_insert, hA, union_sdiff_self, union_comm]
      have h2 : (⋃ T ∈ 𝒯, B T ∩ C T) ∪ (A ∩ C a) ⊆ ⋃ T ∈ insert a 𝒯, B T ∩ C T := by
        rw [Finset.set_biUnion_insert]
        refine union_subset subset_union_right (subset_union_of_subset_left ?_ _)
        exact inter_subset_inter_left _ sdiff_subset
      have h3 : Disjoint (⋃ T ∈ 𝒯, B T ∩ C T) (A ∩ C a) := by
        refine Disjoint.mono ?_ inter_subset_left disjoint_sdiff_right
        exact iUnion₂_mono fun T _ => inter_subset_left
      have hAm' := F_le h.meas _ _ hAm
      rw [h1, measureReal_union disjoint_sdiff_right hAm' (measure_ne_top _ _) (measure_ne_top _ _),
        add_mul]
      refine le_trans ?_ (measureReal_mono h2 (measure_ne_top _ _))
      rw [measureReal_union h3 (hAm'.inter (hCm' a)) (measure_ne_top _ _) (measure_ne_top _ _), hAC]
      linarith
  have h1 : {ω | S (fun e => w e ω) n ≤ s} = ⋃ T ∈ trees d n, B T := by
    ext ω
    simp [S_le_iff, hB]
  rw [h1]
  refine (key _ (Finset.Subset.refl _)).trans (measureReal_mono ?_)
  intro ω hω
  simp only [mem_iUnion, exists_prop] at hω
  obtain ⟨T, hT, h2, h3⟩ := hω
  have h4 := S_graft (mem_trees.1 hT).2 (hV T hT).2 (hV T hT).1 (fun e => w e ω) m
  rw [(mem_trees.1 hT).1] at h4
  exact h4.trans (add_le_add h2 h3)

end F

lemma le_of_ev_exp {a b : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-(n * a)) ≤ Real.exp (-(n * b))) : b ≤ a := by
  obtain ⟨n, h1, h2⟩ := (h.and (eventually_ge_atTop 1)).exists
  have hn0 : (0:ℝ) < n := by exact_mod_cast h2
  rw [Real.exp_le_exp] at h1
  nlinarith

lemma tendsto_exp_neg_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * a))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const ha)

section
variable {d : ℕ} [NeZero d] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : Edge d → Ω → ℝ}

lemma dpos (d : ℕ) [NeZero d] : (0:ℝ) < 1 / d := by
  have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  positivity

lemma half_const (d : ℕ) [NeZero d] : (1 / (d:ℝ)) / (1 / d - 1 / d / 2) = 2 := by
  have := dpos d
  field_simp; norm_num

lemma Good.exists_J (h : Good μ w) : ∃ J : ℝ → ℝ, (∀ x > 0, 0 ≤ J x) ∧
    (∀ x > 0, ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | S (fun e => w e ω) n ≤ n * x} ≤ Real.exp (-(n * J x))) ∧
    (∀ x > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (J x + δ))) ≤ μ.real {ω | S (fun e => w e ω) n ≤ n * x}) ∧
    (∀ x z, 0 < x → 0 < z → ∀ k : ℕ, (k + 1) * J ((z + k * x) / (k + 1)) ≤ J z + k * J x) ∧
    (∀ x y, 0 < x → x ≤ y → J y ≤ J x) ∧ ∃ x > 0, J x = 0 := by
  have hd := dpos d
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨J, h1, h2, h3, h4⟩ := fekete (fun n s => μ.real {ω | S (fun e => w e ω) n ≤ s})
    (by
      intro x hx
      have h5 := h.real (re 0) (measurableSet_Iic (a := x))
      rw [exp_Iic hd hx.le] at h5
      have h6 : Real.exp (-(1 / (d:ℝ) * x)) < 1 := by
        rw [Real.exp_lt_one_iff]; have := mul_pos hd hx; linarith
      refine lt_of_lt_of_le (show 0 < μ.real (w (re 0) ⁻¹' Iic x) by rw [h5]; linarith) ?_
      refine measureReal_mono ?_
      intro ω hω
      have h7 : w (re 0) ω ≤ x := hω
      have h8 := S_succ_le (fun e => w e ω) 0 0
      have h9 : S (fun e => w (ch [0] e) ω) 0 ≤ 0 := by
        simpa using S_le (x := fun e => w (ch [0] e) ω) (T := ∅) (n := 0) rfl (by simp [Rooted])
      show S (fun e => w e ω) 1 ≤ x
      rw [zero_add] at h8
      linarith)
    (fun n x => measureReal_le_one)
    (fun n m s t hn _ _ _ => h.sup_mul hn m s t)
  have hanti : ∀ x y, 0 < x → x ≤ y → J y ≤ J x := by
    intro x y hx hxy
    apply le_of_forall_pos_le_add
    intro δ hδ
    apply le_of_ev_exp
    filter_upwards [h3 x hx δ hδ, eventually_ge_atTop 1] with n h5 hn
    refine (h5.trans (measureReal_mono ?_)).trans (h2 y (by linarith) n hn)
    intro ω hω
    have h6 : S (fun e => w e ω) n ≤ n * x := hω
    exact h6.trans (by gcongr)
  refine ⟨J, h1, h2, h3, h4, hanti, 2 * Real.log 4 * d, ?_, ?_⟩
  · have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  set x := 2 * Real.log 4 * d with hx
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := by positivity
  by_contra hne
  have hJ : 0 < J x := lt_of_le_of_ne (h1 x hx0) (Ne.symm hne)
  have h5 : ∀ n : ℕ, 1 ≤ n → 1 / 2 ≤ μ.real {ω | S (fun e => w e ω) n ≤ n * x} := by
    intro n hn
    obtain ⟨P, hP1, hP2, _⟩ := exists_path (List.replicate n (0 : Fin d))
    rw [List.length_replicate] at hP2
    have h6 := h.sum_tail hd0 (t := 1 / d / 2) (by positivity) (by linarith) P (n * x)
    rw [half_const, hP2] at h6
    have h7 : Real.exp (-(1 / (d:ℝ) / 2) * (n * x)) = (1 / 4) ^ n := by
      have : -(1 / (d:ℝ) / 2) * (n * x) = n * (-Real.log 4) := by
        rw [hx]; field_simp
      rw [this, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h7, ← mul_pow] at h6
    have h8 : ((1:ℝ) / 4 * 2) ^ n ≤ 1 / 2 := by
      calc ((1:ℝ) / 4 * 2) ^ n ≤ ((1:ℝ) / 4 * 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        _ = 1 / 2 := by norm_num
    have h9 : (univ : Set Ω) ⊆ {ω | S (fun e => w e ω) n ≤ n * x} ∪
        {ω | n * x ≤ ∑ e ∈ P, w e ω} := by
      intro ω _
      have := S_le (x := fun e => w e ω) hP2 hP1
      rcases le_total (∑ e ∈ P, w e ω) (n * x) with h | h
      · exact Or.inl (this.trans h)
      · exact Or.inr h
    have h10 := (measureReal_mono (μ := μ) h9).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h10
    linarith
  obtain ⟨n, h6, h7⟩ := ((evk 4 hJ).and (eventually_ge_atTop 1)).exists
  have h8 := (h5 n h7).trans (h2 x hx0 n h7)
  simp only [mul_zero, neg_zero, Real.exp_zero] at h6
  linarith

/-! ### Boosting: the upper half of the law of large numbers for `d ≥ 2` -/

lemma Good.boost (h : Good μ w) (hd2 : 2 ≤ d) : ∃ L > 0, ∀ (n m : ℕ) (s : ℝ),
    μ.real {ω | L * m + s < S (fun e => w e ω) n} ≤
      (1 / 2) ^ m + Real.exp (-(μ.real {ω | S (fun e => w e ω) n ≤ s} * 2 ^ m)) := by
  have hd := dpos d
  have hd0 : 0 < d := by omega
  have hd1 : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have hlog : 0 < Real.log (4 * d) := Real.log_pos (by linarith)
  refine ⟨2 * Real.log (4 * d) * d, by positivity, fun n m s => ?_⟩
  set L := 2 * Real.log (4 * d) * d with hL
  set V : (Fin m → Fin d) → List (Fin d) := fun v => List.ofFn v with hV
  have hVl : ∀ v, (V v).length = m := fun v => by simp [hV]
  choose P hP1 hP2 hP3 hP4 _ using fun v => exists_path (V v)
  set p := μ.real {ω | S (fun e => w e ω) n ≤ s} with hp
  set A : (Fin m → Fin d) → Set Ω := fun v => {ω | L * m ≤ ∑ e ∈ P v, w e ω} with hA
  set D : (Fin m → Fin d) → Set Ω := fun v => {ω | s < S (fun e => w (ch (V v) e) ω) n} with hD
  have hcard : Fintype.card (Fin m → Fin d) = d ^ m := by simp
  have h1 : μ.real (⋃ v, A v) ≤ (1 / 2) ^ m := by
    have hAv : ∀ v, μ.real (A v) ≤ (1 / (2 * d)) ^ m := by
      intro v
      have h6 := h.sum_tail hd0 (t := 1 / d / 2) (by positivity) (by linarith) (P v) (L * m)
      rw [half_const, hP2, hVl] at h6
      have h7 : Real.exp (-(1 / (d:ℝ) / 2) * (L * m)) = (1 / (4 * d)) ^ m := by
        have : -(1 / (d:ℝ) / 2) * (L * m) = m * (-Real.log (4 * d)) := by
          rw [hL]; field_simp
        rw [this, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity)]; norm_num
      rw [h7, ← mul_pow] at h6
      refine h6.trans (le_of_eq ?_)
      congr 1; field_simp; norm_num
    calc μ.real (⋃ v, A v) ≤ ∑ v, μ.real (A v) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : Fin m → Fin d, (1 / (2 * (d:ℝ))) ^ m := Finset.sum_le_sum fun v _ => hAv v
      _ = (1 / 2) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
        congr 1; field_simp
  have h2 : μ.real (⋂ v, D v) ≤ Real.exp (-(p * 2 ^ m)) := by
    have hDv : ∀ v, μ.real (D v) = 1 - p := by
      intro v
      have h3 := h.S_real (V v) n (measurableSet_Ioi (a := s))
      have h4 : μ.real {ω | S (fun e => w e ω) n ≤ s}ᶜ = 1 - p :=
        probReal_compl_eq_one_sub (h.S_meas n measurableSet_Iic)
      rw [← h4]
      refine h3.trans (congrArg _ ?_)
      ext ω; simp
    have hind := F_iIndep h (U := fun v => range (ch (V v))) (by
      intro v v' hne
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
      apply hne
      have h5 : V v' ++ u'.val = V v ++ u.val := congrArg Subtype.val hu'
      have h6 := (List.append_inj h5 ((hVl v').trans (hVl v).symm)).1
      exact (List.ofFn_injective h6).symm)
    have h3 := hind.meas_iInter (s := D) fun v =>
      S_measF w (V v) (fun e => mem_range_self e) n measurableSet_Ioi
    have hp1 : p ≤ 1 := measureReal_le_one
    have hp0 : 0 ≤ p := measureReal_nonneg
    rw [measureReal_def, h3, ENNReal.toReal_prod]
    have h4 : ∀ v, (μ (D v)).toReal = 1 - p := hDv
    simp only [h4, Finset.prod_const, Finset.card_univ, hcard]
    calc (1 - p) ^ d ^ m ≤ (Real.exp (-p)) ^ d ^ m := by
          have h5 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
          exact pow_le_pow_left₀ (by linarith) h5 _
      _ = Real.exp (-(p * d ^ m)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(p * 2 ^ m)) := by
          gcongr
  have h3 : ∀ᵐ ω ∂μ, ω ∈ {ω | L * m + s < S (fun e => w e ω) n} →
      ω ∈ (⋃ v, A v) ∪ ⋂ v, D v := by
    filter_upwards [h.nonneg hd0] with ω hω hlt
    by_contra hcon
    simp only [mem_union, not_or, mem_iUnion, not_exists, mem_iInter, not_forall] at hcon
    obtain ⟨h4, v, h5⟩ := hcon
    have h4 : ∑ e ∈ P v, w e ω < L * m := not_le.1 (h4 v)
    have h5 : S (fun e => w (ch (V v) e) ω) n ≤ s := not_lt.1 h5
    have h6 := S_graft (hP1 v) (hP3 v) (hP4 v) (fun e => w e ω) n
    have h7 := S_mono hω (show n ≤ (P v).card + n by omega)
    have h8 : L * m + s < S (fun e => w e ω) n := hlt
    linarith
  have h4 : μ.real {ω | L * m + s < S (fun e => w e ω) n} ≤ μ.real ((⋃ v, A v) ∪ ⋂ v, D v) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h3)
  exact h4.trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))

lemma Good.lln (h : Good μ w) (hd2 : 2 ≤ d) {x y : ℝ} (hxy : y < x)
    (hy : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * δ)) ≤ μ.real {ω | S (fun e => w e ω) n ≤ n * y}) :
    Tendsto (fun n : ℕ => μ.real {ω | n * x < S (fun e => w e ω) n}) atTop (𝓝 0) := by
  obtain ⟨L, hL, hb⟩ := h.boost hd2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η := (x - y) / (2 * L) with hη
  have hη0 : 0 < η := by have : 0 < x - y := by linarith
                         positivity
  set δ := η * Real.log 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set m : ℕ → ℕ := fun n => ⌈η * n⌉₊ with hm
  have hmt : Tendsto m atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη0)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (m n) + Real.exp (-((n:ℝ) * δ))) atTop
      (𝓝 (0 + 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hmt).add
      (tendsto_exp_neg_nat hδ0)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hlim
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * L / (x - y))
  filter_upwards [hy δ hδ0, eventually_ge_atTop N] with n h1 h2
  have h3 : (2 * L / (x - y)) ≤ n := hN.trans (by exact_mod_cast h2)
  have hxy0 : 0 < x - y := by linarith
  rw [div_le_iff₀ hxy0] at h3
  have h4 : (m n : ℝ) < η * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : η * n ≤ m n := Nat.le_ceil _
  have h6 : L * m n ≤ n * x - n * y := by
    have h7 : L * m n ≤ L * (η * n + 1) := by gcongr
    have h8 : L * (η * n + 1) = (x - y) * n / 2 + L := by rw [hη]; field_simp
    nlinarith
  have h7 : {ω | n * x < S (fun e => w e ω) n} ⊆
      {ω | L * (m n) + n * y < S (fun e => w e ω) n} := by
    intro ω hω
    have : n * x < S (fun e => w e ω) n := hω
    show L * (m n) + n * y < S (fun e => w e ω) n
    linarith
  refine (measureReal_mono h7).trans ((hb n (m n) (n * y)).trans ?_)
  have h8 : Real.exp (2 * (n * δ)) ≤ 2 ^ (m n) := by
    have : (2:ℝ) ^ (m n) = Real.exp (m n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, Real.exp_le_exp, hδ]
    nlinarith
  have h9 : (n:ℝ) * δ ≤ μ.real {ω | S (fun e => w e ω) n ≤ n * y} * 2 ^ (m n) := by
    calc (n:ℝ) * δ ≤ Real.exp (n * δ) := by linarith [Real.add_one_le_exp ((n:ℝ) * δ)]
      _ = Real.exp (-(n * δ)) * Real.exp (2 * (n * δ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul h1 h8 (Real.exp_pos _).le measureReal_nonneg
  have h10 := Real.exp_le_exp.2 (neg_le_neg h9)
  linarith

end

section
variable {d : ℕ} [NeZero d] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : Edge d → Ω → ℝ}

/-! ### Exponential moments -/

lemma Good.S_int (h : Good μ w) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / d) (n : ℕ) :
    Integrable (fun ω => Real.exp (t * S (fun e => w e ω) n)) μ := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨P, hP1, hP2, _⟩ := exists_path (List.replicate n (0 : Fin d))
  rw [List.length_replicate] at hP2
  refine (h.sum_int hd0 ht P).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact ((h.S_meas n).const_mul t).exp.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (S_le hP2 hP1) ht0

/-- the best tree through the root edge `i` -/
noncomputable def Y (w : Edge d → Ω → ℝ) (n : ℕ) (i : Fin d) (ω : Ω) : ℝ :=
  w (re i) ω + S (fun e => w (ch [i] e) ω) n

lemma Y_measF (w : Edge d → Ω → ℝ) (n : ℕ) (i : Fin d) :
    Measurable[F w {e | ∃ l, e.val = i :: l}] (Y w n i) :=
  Measurable.add
    (F_meas w (show re i ∈ {e : Edge d | ∃ l, e.val = i :: l} from ⟨[], rfl⟩))
    (S_measF w (U := {e : Edge d | ∃ l, e.val = i :: l}) [i] (fun e => ⟨e.val, rfl⟩) n)

lemma Good.Y_meas (h : Good μ w) (n : ℕ) (i : Fin d) : Measurable (Y w n i) :=
  (Y_measF w n i).mono (F_le h.meas _) le_rfl

lemma Good.Y_indep (h : Good μ w) (n : ℕ) : iIndepFun (Y w n) μ := by
  rw [iIndepFun_iff]
  intro s f hf
  have hind := F_iIndep h (U := fun i : Fin d => {e : Edge d | ∃ l, e.val = i :: l}) (by
    intro i j hij
    rw [Set.disjoint_left]
    rintro e ⟨l, hl⟩ ⟨l', hl'⟩
    rw [hl] at hl'
    exact hij (List.cons.inj hl').1)
  exact (iIndep_iff _ _).1 hind s fun i hi =>
    measurable_iff_comap_le.1 (Y_measF w n i) _ (hf i hi)

lemma Good.Y_pair (h : Good μ w) (n : ℕ) (i : Fin d) :
    IndepFun (w (re i)) (fun ω => S (fun e => w (ch [i] e) ω) n) μ := by
  rw [IndepFun_iff_Indep]
  have h1 := F_indep h (U := {re i}) (V := range (ch [i])) (by
    rw [Set.disjoint_left]
    rintro _ h1 ⟨u, rfl⟩
    have h2 : [i] ++ u.val = [i] := congrArg Subtype.val h1
    have h3 := u.2
    simp at h2
    exact h3 h2)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h1
    (measurable_iff_comap_le.1 (S_measF w [i] (fun e => mem_range_self e) n)))
    (measurable_iff_comap_le.1 (F_meas w (mem_singleton _)))

lemma Good.Y_int (h : Good μ w) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / d) (n : ℕ) (i : Fin d) :
    Integrable (fun ω => Real.exp (t * Y w n i ω)) μ :=
  (h.Y_pair n i).integrable_exp_mul_add
    (h.int (Nat.pos_of_ne_zero (NeZero.ne d)) ht _) ((h.shift [i]).S_int ht0 ht n)

lemma Good.Y_mgf (h : Good μ w) {t : ℝ} (ht : t < 1 / d) (n : ℕ) (i : Fin d) :
    ProbabilityTheory.mgf (Y w n i) μ t = ((1 / d) / (1 / d - t)) *
      ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) n) μ t := by
  have h1 := (h.Y_pair n i).mgf_add' (t := t) (h.meas _).aestronglyMeasurable
    ((h.shift [i]).S_meas n).aestronglyMeasurable
  have h2 := mgf_congr_of_identDistrib _ _ (h.S_ident [i] n) t
  rw [h.mgf (Nat.pos_of_ne_zero (NeZero.ne d)) ht, h2] at h1
  exact h1

lemma Good.pow_mgf (h : Good μ w) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / d) (n : ℕ)
    (K : Finset (Fin d)) :
    Integrable (fun ω => Real.exp ((K.card * t) * S (fun e => w e ω) (n + 1))) μ ∧
    ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) (n + 1)) μ (K.card * t) ≤
      (((1 / d) / (1 / d - t)) *
        ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) n) μ t) ^ K.card := by
  have h1 := (h.Y_indep n).integrable_exp_mul_sum (h.Y_meas n) (s := K)
    fun i _ => h.Y_int ht0 ht n i
  have h2 := (h.Y_indep n).mgf_sum (h.Y_meas n) K (t := t)
  rw [Finset.prod_congr rfl fun i _ => h.Y_mgf ht n i, Finset.prod_const] at h2
  have h3 : ∀ ω, Real.exp ((K.card * t) * S (fun e => w e ω) (n + 1)) ≤
      Real.exp (t * (∑ i ∈ K, Y w n i) ω) := by
    intro ω
    rw [Real.exp_le_exp, Finset.sum_apply]
    have : (K.card : ℝ) * S (fun e => w e ω) (n + 1) ≤ ∑ i ∈ K, Y w n i ω := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun i _ => S_succ_le (fun e => w e ω) n i
    calc _ = t * (K.card * S (fun e => w e ω) (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this ht0
  have h4 : Integrable (fun ω => Real.exp ((K.card * t) * S (fun e => w e ω) (n + 1))) μ := by
    refine h1.mono' ((h.S_meas (n + 1)).const_mul _).exp.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h3 ω
  exact ⟨h4, (integral_mono h4 h1 h3).trans h2.le⟩

/-- The key estimate: the exponential moments grow at the rate of the law of large numbers. -/
lemma Good.mgf_bound (h : Good μ w) (hd2 : 2 ≤ d) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1 / d)
    {x : ℝ} (hx : 0 ≤ x)
    (hl : Tendsto (fun n : ℕ => μ.real {ω | n * x < S (fun e => w e ω) n}) atTop (𝓝 0)) :
    ∃ K > 0, ∀ n : ℕ, ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) n) μ t ≤
      K * Real.exp (t * (n * x)) := by
  set M : ℕ → ℝ := fun n => ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) n) μ t with hM
  set C : ℝ := (1 / d) / (1 / d - t) with hC
  have hCpos : 0 < C := div_pos (dpos d) (by linarith)
  have hMpos : ∀ n, 0 < M n := fun n => mgf_pos (h.S_int ht0 ht n)
  set ρ : ℕ → ℝ := fun n => μ.real {ω | n * x < S (fun e => w e ω) n} with hρ
  have step : ∀ n, M (n + 1) ≤ Real.exp (t * ((n + 1 : ℕ) * x)) + M n / 4 +
      ρ (n + 1) * (C ^ 2 * M n) := by
    intro n
    set lam := 1 / (4 * C ^ 2 * M n) with hlam
    have hMn := hMpos n
    have hlam0 : 0 < lam := by positivity
    obtain ⟨h1, h2⟩ := h.pow_mgf ht0 ht n {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hc2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin d)).card = 2 := by
      rw [Finset.card_pair]; simp
    rw [hc2] at h1 h2
    set A := {ω | (n + 1 : ℕ) * x < S (fun e => w e ω) (n + 1)} with hA
    have hAm : MeasurableSet A := h.S_meas (n + 1) measurableSet_Ioi
    have hpt : ∀ ω, Real.exp (t * S (fun e => w e ω) (n + 1)) ≤
        Real.exp (t * ((n + 1 : ℕ) * x)) +
          (lam * Real.exp (((2:ℕ) * t) * S (fun e => w e ω) (n + 1)) +
            A.indicator (fun _ => 1 / (4 * lam)) ω) := by
      intro ω
      set a := Real.exp (t * S (fun e => w e ω) (n + 1)) with ha
      have ha2 : Real.exp (((2:ℕ) * t) * S (fun e => w e ω) (n + 1)) = a ^ 2 := by
        rw [ha, ← Real.exp_nat_mul]; congr 1; ring
      rw [ha2]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have h3 : 0 ≤ lam * (a - 1 / (2 * lam)) ^ 2 := by positivity
        have h4 : lam * (a - 1 / (2 * lam)) ^ 2 = lam * a ^ 2 + 1 / (4 * lam) - a := by
          field_simp; ring
        have := Real.exp_pos (t * ((n + 1 : ℕ) * x))
        linarith
      · rw [indicator_of_notMem hω]
        have h3 : S (fun e => w e ω) (n + 1) ≤ (n + 1 : ℕ) * x := not_lt.1 hω
        have h4 : a ≤ Real.exp (t * ((n + 1 : ℕ) * x)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 ht0)
        have : 0 ≤ lam * a ^ 2 := by positivity
        linarith
    have hi1 : Integrable (fun ω => lam * Real.exp (((2:ℕ) * t) * S (fun e => w e ω) (n + 1))) μ :=
      h1.const_mul lam
    have hi2 : Integrable (A.indicator fun _ => 1 / (4 * lam)) μ :=
      (integrable_const _).indicator hAm
    have h3 := integral_mono (h.S_int ht0 ht (n + 1))
      ((integrable_const (Real.exp (t * ((n + 1 : ℕ) * x)))).add (hi1.add hi2)) hpt
    have h4 : ∫ ω, (Real.exp (t * ((n + 1 : ℕ) * x)) +
          (lam * Real.exp (((2:ℕ) * t) * S (fun e => w e ω) (n + 1)) +
            A.indicator (fun _ => 1 / (4 * lam)) ω)) ∂μ =
        Real.exp (t * ((n + 1 : ℕ) * x)) +
          (lam * ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) (n + 1)) μ ((2:ℕ) * t) +
            μ.real A * (1 / (4 * lam))) := by
      have hi3 : Integrable (fun ω => lam * Real.exp (((2:ℕ) * t) * S (fun e => w e ω) (n + 1)) +
          A.indicator (fun _ => 1 / (4 * lam)) ω) μ := hi1.add hi2
      rw [integral_add (integrable_const _) hi3, integral_add hi1 hi2,
        integral_const_mul, integral_indicator_const _ hAm]
      simp [ProbabilityTheory.mgf]
    have h5 : M (n + 1) ≤ Real.exp (t * ((n + 1 : ℕ) * x)) +
          (lam * ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) (n + 1)) μ ((2:ℕ) * t) +
            μ.real A * (1 / (4 * lam))) := by
      rw [← h4]; exact h3
    have h6 : lam * ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) (n + 1)) μ ((2:ℕ) * t) ≤
        lam * (C * M n) ^ 2 := mul_le_mul_of_nonneg_left h2 hlam0.le
    have h7 : lam * (C * M n) ^ 2 = M n / 4 := by rw [hlam]; field_simp
    have h8 : 1 / (4 * lam) = C ^ 2 * M n := by rw [hlam]; field_simp
    rw [h7] at h6
    rw [h8] at h5
    have h9 : ρ (n + 1) = μ.real A := rfl
    rw [h9, add_assoc]
    exact h5.trans (add_le_add le_rfl (add_le_add h6 le_rfl))
  -- choose `N`
  have hev : ∀ᶠ n : ℕ in atTop, ρ n < 1 / (4 * C ^ 2) := hl.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set K := 2 + ∑ i ∈ Finset.range (N + 1), M i with hK
  have hsum : 0 ≤ ∑ i ∈ Finset.range (N + 1), M i := Finset.sum_nonneg fun i _ => (hMpos i).le
  have hexp1 : ∀ n : ℕ, 1 ≤ Real.exp (t * (n * x)) := fun n =>
    Real.one_le_exp (by positivity)
  refine ⟨K, by linarith, fun n => ?_⟩
  change M n ≤ _
  induction n with
  | zero =>
    have h1 : M 0 ≤ ∑ i ∈ Finset.range (N + 1), M i :=
      Finset.single_le_sum (fun i _ => (hMpos i).le) (Finset.mem_range.2 (by omega))
    have := hexp1 0
    nlinarith
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) (N + 1) with hn | hn
    · have h1 : M (n + 1) ≤ ∑ i ∈ Finset.range (N + 1), M i :=
        Finset.single_le_sum (fun i _ => (hMpos i).le) (Finset.mem_range.2 hn)
      have := hexp1 (n + 1)
      nlinarith
    · have h1 := step n
      have h2 := hN (n + 1) (by omega)
      have hMn := hMpos n
      have h3 : ρ (n + 1) * (C ^ 2 * M n) ≤ M n / 4 := by
        have : ρ (n + 1) * (C ^ 2 * M n) ≤ 1 / (4 * C ^ 2) * (C ^ 2 * M n) := by gcongr
        refine this.trans (le_of_eq ?_)
        field_simp
      have h4 : Real.exp (t * (n * x)) ≤ Real.exp (t * ((n + 1 : ℕ) * x)) := by
        rw [Real.exp_le_exp]
        push_cast
        have : 0 ≤ t * x := by positivity
        nlinarith
      have h5 : K * Real.exp (t * (n * x)) ≤ K * Real.exp (t * ((n + 1 : ℕ) * x)) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 := Real.exp_pos (t * ((n + 1 : ℕ) * x))
      have h7 : 2 * Real.exp (t * ((n + 1 : ℕ) * x)) ≤ K * Real.exp (t * ((n + 1 : ℕ) * x)) :=
        mul_le_mul_of_nonneg_right (by linarith) h6.le
      linarith

lemma Good.upper_tail (h : Good μ w) (hd2 : 2 ≤ d) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ x > c, Tendsto (fun n : ℕ => μ.real {ω | n * x < S (fun e => w e ω) n}) atTop (𝓝 0))
    {y δ : ℝ} (hy : c < y) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, μ.real {ω | n * y ≤ S (fun e => w e ω) n} ≤
      Real.exp (-(n * (y - c - δ))) := by
  have hd := dpos d
  have hdR : (0:ℝ) < d := by have : 0 < d := by omega
                             exact_mod_cast this
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hδ (show 0 < y - c by linarith))
  have hεδ := hε.trans_le (min_le_left _ _)
  have hεy := hε.trans_le (min_le_right _ _)
  have hpos : 0 < y - c - ε := by linarith
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num)
    ((div_lt_one hpos).2 (show y - c - δ < y - c - ε by linarith)))
  have hκ0 := (le_max_left _ _).trans_lt hκ1
  have hκ3 := (le_max_right _ _).trans_lt hκ1
  rw [div_lt_iff₀ hpos] at hκ3
  have ht : κ / d < 1 / d := by gcongr
  have ht0 : 0 ≤ κ / d := by positivity
  obtain ⟨K, hK, hb⟩ := h.mgf_bound hd2 ht0 ht (x := c + ε) (by linarith) (hl _ (by linarith))
  set C : ℝ := (1 / d) / (1 / d - κ / d) with hC
  have hCpos : 0 < C := div_pos hd (by linarith)
  have hκd : (d:ℝ) * (κ / d) = κ := by field_simp
  have key : ∀ n : ℕ, μ.real {ω | (n + 1 : ℕ) * y ≤ S (fun e => w e ω) (n + 1)} ≤
      (C * K) ^ d * Real.exp (-((n + 1 : ℕ) * (κ * (y - c - ε)))) := by
    intro n
    obtain ⟨h1, h2⟩ := h.pow_mgf ht0 ht n Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, hκd] at h1 h2
    have h3 := measure_ge_le_exp_mul_mgf ((n + 1 : ℕ) * y) hκ0.le h1
    refine h3.trans ?_
    have h4 : (C * ProbabilityTheory.mgf (fun ω => S (fun e => w e ω) n) μ (κ / d)) ^ d ≤
        (C * (K * Real.exp (κ / d * (n * (c + ε))))) ^ d := by
      gcongr
      · exact mul_nonneg hCpos.le mgf_nonneg
      · exact hb n
    have h5 : (C * (K * Real.exp (κ / d * (n * (c + ε))))) ^ d =
        (C * K) ^ d * Real.exp (κ * (n * (c + ε))) := by
      rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]
      congr 2; field_simp
    have h6 : Real.exp (-κ * ((n + 1 : ℕ) * y)) * Real.exp (κ * (n * (c + ε))) ≤
        Real.exp (-((n + 1 : ℕ) * (κ * (y - c - ε)))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      push_cast
      have : 0 ≤ κ * (c + ε) := by positivity
      nlinarith
    calc _ ≤ Real.exp (-κ * ((n + 1 : ℕ) * y)) * ((C * K) ^ d * Real.exp (κ * (n * (c + ε)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact (h2.trans h4).trans h5.le
      _ = (C * K) ^ d * (Real.exp (-κ * ((n + 1 : ℕ) * y)) * Real.exp (κ * (n * (c + ε)))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  filter_upwards [evk ((C * K) ^ d) hκ3, eventually_ge_atTop 1] with n h1 h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  exact (key m).trans h1

lemma Good.lower_tail (h : Good μ w) {c : ℝ}
    (hl : ∀ x < c, Tendsto (fun n : ℕ => μ.real {ω | S (fun e => w e ω) n ≤ n * x}) atTop (𝓝 0))
    {y δ : ℝ} (hy : c < y) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n * (y - c + δ))) ≤
      μ.real {ω | n * y ≤ S (fun e => w e ω) n} := by
  classical
  have hd := dpos d
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hinj : Function.Injective (re : Fin d → Edge d) := by
    intro i j h
    have := congrArg Subtype.val h
    simpa [re] using this
  set R : Finset (Edge d) := Finset.univ.map ⟨re, hinj⟩ with hR
  have hRs : ∀ ω, ∑ e ∈ R, w e ω = ∑ i, w (re i) ω := by
    intro ω; rw [hR, Finset.sum_map]; rfl
  have hRc : R.card = d := by simp [hR]
  have h1 := hl (c - δ / 4) (by linarith)
  have h2 : Tendsto (fun n : ℕ => μ.real {ω | n * (δ / 4) ≤ ∑ e ∈ R, w e ω}) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => Real.exp (-((n:ℝ) * (1 / d / 2 * (δ / 4)))) * 2 ^ d) atTop
        (𝓝 (0 * 2 ^ d)) := (tendsto_exp_neg_nat (by positivity)).mul_const _
    rw [zero_mul] at h3
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h3
    have h6 := h.sum_tail hd0 (t := 1 / d / 2) (by positivity) (by linarith) R (n * (δ / 4))
    rw [half_const, hRc] at h6
    refine h6.trans (le_of_eq ?_)
    congr 2; ring
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num)),
    h2.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num)),
    evk 2 (show y - c + δ / 2 < y - c + δ by linarith), eventually_ge_atTop 1] with n h3 h4 h5 hn
  set τ := n * (y - c + δ / 2) with hτ
  have hyc : 0 < y - c := by linarith
  have hτ0 : 0 ≤ τ := by positivity
  set A : Set Ω := ⋂ i : Fin d, (w (re i)) ⁻¹' Ici τ with hA
  set B : Set Ω := {ω | n * (c - δ / 2) ≤ S (cut fun e => w e ω) n} with hB
  have hAm : MeasurableSet[F w {e | e.val.length = 1}] A := by
    refine MeasurableSet.iInter fun i => ?_
    exact F_meas w (show re i ∈ {e : Edge d | e.val.length = 1} by simp [re]) measurableSet_Ici
  have hcut : Measurable[F w {e | e.val.length ≠ 1}] (fun ω => cut (fun e => w e ω)) := by
    refine @measurable_pi_lambda _ _ _ (F w _) _ _ fun e => ?_
    unfold cut
    split_ifs with he
    · exact measurable_const
    · exact F_meas w he
  have hBm : MeasurableSet[F w {e | e.val.length ≠ 1}] B :=
    ((measurable_S n).comp hcut) measurableSet_Ici
  have hAB : μ.real (A ∩ B) = μ.real A * μ.real B := by
    refine F_mul h ?_ hAm hBm
    rw [Set.disjoint_left]
    intro e h1 h2
    exact h2 h1
  have hPA : Real.exp (-τ) ≤ μ.real A := by
    have h6 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h.ind.precomp hinj))
      Finset.univ (sets := fun _ => Ici τ) (fun _ _ => measurableSet_Ici)
    have h7 : (⋂ i ∈ (Finset.univ : Finset (Fin d)), (fun i => w (re i)) i ⁻¹' Ici τ) = A := by
      simp [hA]
    rw [h7] at h6
    rw [measureReal_def, h6, ENNReal.toReal_prod]
    have h8 : ∀ i : Fin d, Real.exp (-(1 / (d:ℝ) * τ)) ≤ (μ (w (re i) ⁻¹' Ici τ)).toReal := by
      intro i
      have := h.real (re i) (measurableSet_Ici (a := τ))
      rw [measureReal_def] at this
      rw [this]; exact exp_Ici hd hτ0
    calc Real.exp (-τ) = ∏ _i : Fin d, Real.exp (-(1 / (d:ℝ) * τ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; field_simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => h8 i
  have hPB : 1 / 2 ≤ μ.real B := by
    have h6 : ∀ᵐ ω ∂μ, ω ∈ (univ : Set Ω) → ω ∈ B ∪
        ({ω | S (fun e => w e ω) n ≤ n * (c - δ / 4)} ∪ {ω | n * (δ / 4) ≤ ∑ e ∈ R, w e ω}) := by
      filter_upwards [h.nonneg hd0] with ω hω _
      by_contra hcon
      simp only [mem_union, not_or] at hcon
      obtain ⟨h7, h8, h9⟩ := hcon
      have h7 : S (cut fun e => w e ω) n < n * (c - δ / 2) := not_le.1 h7
      have h8 : n * (c - δ / 4) < S (fun e => w e ω) n := not_le.1 h8
      have h9 : ∑ e ∈ R, w e ω < n * (δ / 4) := not_le.1 h9
      have h10 := S_root_upper (n := n) hω
      rw [hRs] at h9
      nlinarith
    have h7 : μ.real (univ : Set Ω) ≤ μ.real (B ∪
        ({ω | S (fun e => w e ω) n ≤ n * (c - δ / 4)} ∪ {ω | n * (δ / 4) ≤ ∑ e ∈ R, w e ω})) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h6)
    rw [probReal_univ] at h7
    have h8 := h7.trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    linarith
  have h6 : ∀ᵐ ω ∂μ, ω ∈ A ∩ B → ω ∈ {ω | n * y ≤ S (fun e => w e ω) n} := by
    filter_upwards [h.nonneg hd0] with ω hω hAB
    have h7 : ∀ i, τ ≤ w (re i) ω := fun i => mem_iInter.1 hAB.1 i
    have h8 : n * (c - δ / 2) ≤ S (cut fun e => w e ω) n := hAB.2
    have h9 := S_root_lower hω h7 hn
    show n * y ≤ S (fun e => w e ω) n
    rw [hτ] at h9
    linarith
  have h7 : μ.real (A ∩ B) ≤ μ.real {ω | n * y ≤ S (fun e => w e ω) n} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h6)
  rw [hAB] at h7
  refine le_trans ?_ h7
  have h8 := mul_le_mul hPA hPB (by norm_num) ((Real.exp_pos _).le.trans hPA)
  linarith

end

/-! ### Assembly -/

section
variable {d : ℕ} [NeZero d] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : Edge d → Ω → ℝ}

lemma avg_le {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    {ω | minAverage w n ω ≤ y} = {ω | S (fun e => w e ω) n ≤ n * y} := by
  ext ω
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  simp only [mem_ofPred_eq, minAverage_eq]
  rw [div_le_iff₀ hn0, mul_comm]

lemma le_avg {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    {ω | y ≤ minAverage w n ω} = {ω | n * y ≤ S (fun e => w e ω) n} := by
  ext ω
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  simp only [mem_ofPred_eq, minAverage_eq]
  rw [le_div_iff₀ hn0, mul_comm]

lemma Good.tails (h : Good μ w) {J K : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (J0 : ∀ x > 0, 0 ≤ J x)
    (Jup : ∀ x > 0, ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | S (fun e => w e ω) n ≤ n * x} ≤ Real.exp (-(n * J x)))
    (Jlo : ∀ x > 0, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (J x + δ))) ≤ μ.real {ω | S (fun e => w e ω) n ≤ n * x})
    (Jc : ∀ x z, 0 < x → 0 < z → ∀ k : ℕ, (k + 1) * J ((z + k * x) / (k + 1)) ≤ J z + k * J x)
    (Ja : ∀ x y, 0 < x → x ≤ y → J y ≤ J x) (Jz : ∃ x > 0, J x = 0)
    (Jpos : ∀ y, 0 < y → y < c → 0 < J y) (Jzero : ∀ y > c, J y = 0)
    (Kup : ∀ y > c, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      μ.real {ω | n * y ≤ S (fun e => w e ω) n} ≤ Real.exp (-(n * (K y - δ))))
    (Klo : ∀ y > c, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n * (K y + δ))) ≤ μ.real {ω | n * y ≤ S (fun e => w e ω) n})
    (Kpos : ∀ y > c, 0 < K y) (Kmono : ∀ x y, c < x → x < y → K x < K y)
    (Kunb : ∀ A : ℝ, ∃ y > c, A < K y) : Tails μ (minAverage w) J K c where
  meas n := by
    have : minAverage w n = fun ω => S (fun e => w e ω) n / n := by
      ext ω; exact minAverage_eq w n ω
    rw [this]; exact (h.S_meas n).div_const _
  hc := hc
  pos n := by
    filter_upwards [h.nonneg (Nat.pos_of_ne_zero (NeZero.ne d))] with ω hω
    rw [minAverage_eq]
    exact div_nonneg (S_nonneg hω n) (by positivity)
  Jup y hy δ hδ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [avg_le hn]
    refine (Jup y hy n hn).trans ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    gcongr; linarith
  Jlo y hy δ hδ := by
    filter_upwards [eventually_ge_atTop 1, Jlo y hy δ hδ] with n hn h1
    rwa [avg_le hn]
  Kup y hy δ hδ := by
    filter_upwards [eventually_ge_atTop 1, Kup y hy δ hδ] with n hn h1
    rwa [le_avg hn]
  Klo y hy δ hδ := by
    filter_upwards [eventually_ge_atTop 1, Klo y hy δ hδ] with n hn h1
    rwa [le_avg hn]
  J0 := J0
  Jpos := Jpos
  Jzero := Jzero
  Janti x y hx hxy hyc := by
    obtain ⟨z, hz, hz0⟩ := Jz
    refine strict_anti Jc Ja hx hxy (z := z) ?_ (Jpos y (hx.trans hxy) hyc) hz0
    by_contra hzy
    have := Jpos z hz (by linarith)
    linarith
  Kpos := Kpos
  Kmono := Kmono
  Kunb := Kunb

lemma Good.low_lln (h : Good μ w) {J : ℝ → ℝ} {c : ℝ}
    (Jup : ∀ x > 0, ∀ n : ℕ, 1 ≤ n →
      μ.real {ω | S (fun e => w e ω) n ≤ n * x} ≤ Real.exp (-(n * J x)))
    (Jpos : ∀ y, 0 < y → y < c → 0 < J y) {x : ℝ} (hx : x < c) :
    Tendsto (fun n : ℕ => μ.real {ω | S (fun e => w e ω) n ≤ n * x}) atTop (𝓝 0) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null ?_ (ae_iff.1 (h.nonneg (Nat.pos_of_ne_zero (NeZero.ne d))))
    intro ω hω hcon
    have h1 : S (fun e => w e ω) n ≤ n * x := hω
    have h2 := S_nonneg hcon n
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    nlinarith
  · have hz : 0 < max x (c / 2) := lt_max_of_lt_right (by linarith)
    have hz' : max x (c / 2) < c := max_lt hx (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
      (tendsto_exp_neg_nat (Jpos _ hz hz'))
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (measureReal_mono ?_).trans (Jup _ hz n hn)
    intro ω hω
    have h1 : S (fun e => w e ω) n ≤ n * x := hω
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

lemma Good.case_two (h : Good μ w) (hd2 : 2 ≤ d) :
    ∃ (J K : ℝ → ℝ) (c : ℝ), Tails μ (minAverage w) J K c := by
  obtain ⟨J, J0, Jup, Jlo, Jc, Ja, Jz⟩ := h.exists_J
  set Z := {x : ℝ | 0 < x ∧ J x = 0} with hZ
  have hZne : Z.Nonempty := by obtain ⟨x, h1, h2⟩ := Jz; exact ⟨x, h1, h2⟩
  have hZb : BddBelow Z := ⟨0, fun x hx => hx.1.le⟩
  set c := sInf Z with hc
  have hc0 : 0 ≤ c := le_csInf hZne fun x hx => hx.1.le
  have Jpos : ∀ y, 0 < y → y < c → 0 < J y := by
    intro y hy hyc
    refine lt_of_le_of_ne (J0 y hy) fun h1 => ?_
    exact absurd (csInf_le hZb (show y ∈ Z from ⟨hy, h1.symm⟩)) (not_le.2 hyc)
  have Jzero : ∀ y > c, J y = 0 := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hZne hy
    have h1 := Ja z y hz.1 hzy.le
    rw [hz.2] at h1
    exact le_antisymm h1 (J0 y (hz.1.trans hzy))
  have hup : ∀ x > c,
      Tendsto (fun n : ℕ => μ.real {ω | n * x < S (fun e => w e ω) n}) atTop (𝓝 0) := by
    intro x hx
    refine h.lln hd2 (y := (c + x) / 2) (by linarith) fun δ hδ => ?_
    have h1 := Jlo ((c + x) / 2) (by linarith) δ hδ
    rwa [Jzero _ (by linarith), zero_add] at h1
  refine ⟨J, fun y => y - c, c, h.tails hc0 J0 Jup Jlo Jc Ja Jz Jpos Jzero ?_ ?_ ?_ ?_ ?_⟩
  · intro y hy δ hδ
    exact h.upper_tail hd2 hc0 hup hy hδ
  · intro y hy δ hδ
    exact h.lower_tail (fun x hx => h.low_lln Jup Jpos hx) hy hδ
  · intro y hy; linarith
  · intro x y _ hxy; linarith
  · intro A; exact ⟨c + |A| + 1, by linarith [abs_nonneg A], by linarith [le_abs_self A]⟩

end

/-! ### The case `d = 1` -/

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {w : Edge 1 → Ω → ℝ}

lemma S_one {P : Finset (Edge 1)} {n : ℕ} (hP : Rooted P) (hn : P.card = n) (x : Edge 1 → ℝ) :
    S x n = ∑ e ∈ P, x e := by
  obtain ⟨T, h1, h2, h3⟩ := exists_S x n
  rw [h3, uniq h2 hP (h1.trans hn.symm)]

lemma Good.one_up (h : Good μ w) {y : ℝ} (hy : 1 < y) (n : ℕ) :
    μ.real {ω | n * y ≤ S (fun e => w e ω) n} ≤ Real.exp (-(n * (y - 1 - Real.log y))) := by
  obtain ⟨P, hP1, hP2, _⟩ := exists_path (List.replicate n (0 : Fin 1))
  rw [List.length_replicate] at hP2
  have hy0 : 0 < y := by linarith
  have h1 : 1 / y < 1 := (div_lt_one hy0).2 hy
  have h2 : 0 < 1 / y := by positivity
  have h3 := h.sum_tail one_pos (t := 1 - 1 / y) (by linarith) (by simpa using h2) P (n * y)
  have h4 : (1 / ((1:ℕ):ℝ)) / (1 / ((1:ℕ):ℝ) - (1 - 1 / y)) = y := by simp
  have h5 : -(1 - 1 / y) * (n * y) = -(n * (y - 1)) := by field_simp
  have h6 : y ^ n = Real.exp (n * Real.log y) := by rw [Real.exp_nat_mul, Real.exp_log hy0]
  rw [h4, hP2, h5, h6, ← Real.exp_add] at h3
  simp only [S_one hP1 hP2]
  exact h3.trans (le_of_eq (by congr 1; ring))

lemma Good.one_lo (h : Good μ w) {y : ℝ} (hy0 : 0 < y) (hy : y < 1) (n : ℕ) :
    μ.real {ω | S (fun e => w e ω) n ≤ n * y} ≤ Real.exp (-(n * (y - 1 - Real.log y))) := by
  obtain ⟨P, hP1, hP2, _⟩ := exists_path (List.replicate n (0 : Fin 1))
  rw [List.length_replicate] at hP2
  have h1 : 1 < 1 / y := (one_lt_div hy0).2 hy
  have h2 : 0 < 1 / y := by positivity
  have ht : 1 - 1 / y < 1 / ((1:ℕ):ℝ) := by simpa using h2
  have h3 := measure_le_le_exp_mul_mgf (n * y) (show 1 - 1 / y ≤ 0 by linarith)
    (h.sum_int one_pos ht P)
  rw [h.sum_mgf one_pos ht P] at h3
  have h4 : (1 / ((1:ℕ):ℝ)) / (1 / ((1:ℕ):ℝ) - (1 - 1 / y)) = y := by simp
  have h5 : -(1 - 1 / y) * (n * y) = -(n * (y - 1)) := by field_simp
  have h6 : y ^ n = Real.exp (n * Real.log y) := by rw [Real.exp_nat_mul, Real.exp_log hy0]
  rw [h4, hP2, h5, h6, ← Real.exp_add] at h3
  simp only [S_one hP1 hP2]
  exact h3.trans (le_of_eq (by congr 1; ring))

lemma Good.one_sup_mul (h : Good μ w) (n m : ℕ) (s t : ℝ) :
    μ.real {ω | s ≤ S (fun e => w e ω) n} * μ.real {ω | t ≤ S (fun e => w e ω) m} ≤
      μ.real {ω | s + t ≤ S (fun e => w e ω) (n + m)} := by
  obtain ⟨P, hP1, hP2, hP3, hP4, _⟩ := exists_path (List.replicate n (0 : Fin 1))
  set v := List.replicate n (0 : Fin 1) with hv
  have hvl : v.length = n := by simp [hv]
  rw [hvl] at hP2
  have h1 := h.S_real v m (measurableSet_Ici (a := t))
  have h2 : μ.real {ω | t ≤ S (fun e => w (ch v e) ω) m} =
      μ.real {ω | t ≤ S (fun e => w e ω) m} := h1
  rw [← h2, ← F_mul h (U := {e | e.val.length ≤ v.length}) (V := range (ch v))]
  · refine measureReal_mono ?_
    rintro ω ⟨h3, h4⟩
    have h3 : s ≤ S (fun e => w e ω) n := h3
    have h4 : t ≤ S (fun e => w (ch v e) ω) m := h4
    have h5 := S_add_one hP1 hP3 hP4 (fun e => w e ω) m
    rw [hP2] at h5
    show s + t ≤ S (fun e => w e ω) (n + m)
    linarith
  · rw [Set.disjoint_left]
    rintro _ he ⟨u, rfl⟩
    have h1 : (ch v u).val.length ≤ v.length := he
    have h2 := List.length_pos_iff.2 u.2
    rw [ch_val, List.length_append] at h1
    omega
  · have : Measurable[F w {e | e.val.length ≤ v.length}] (fun ω => S (fun e => w e ω) n) := by
      simp only [S_one hP1 hP2]
      exact Finset.measurable_fun_sum P fun e he => F_meas w (hP3 e he)
    exact this measurableSet_Ici
  · exact S_measF w v (fun e => mem_range_self e) m measurableSet_Ici

lemma g_pos {y : ℝ} (hy : 0 < y) (h1 : y ≠ 1) : 0 < y - 1 - Real.log y := by
  linarith [Real.log_lt_sub_one_of_pos hy h1]

lemma zero_of_half {a : ℝ} (ha : 0 ≤ a) {p : ℕ → ℝ}
    (h1 : ∀ n : ℕ, 1 ≤ n → p n ≤ Real.exp (-(n * a))) (h2 : ∀ᶠ n in atTop, 1 / 2 ≤ p n) :
    a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  obtain ⟨n, h3, h4, h5⟩ := ((evk 4 ha').and (h2.and (eventually_ge_atTop 1))).exists
  have := h4.trans (h1 n h5)
  simp only [mul_zero, neg_zero, Real.exp_zero] at h3
  linarith

lemma Good.case_one (h : Good μ w) :
    ∃ (J K : ℝ → ℝ) (c : ℝ), Tails μ (minAverage w) J K c := by
  obtain ⟨J, J0, Jup, Jlo, Jc, Ja, Jz⟩ := h.exists_J
  obtain ⟨K, K0, Kup, Klo, Kc⟩ := fekete (fun n s => μ.real {ω | s ≤ S (fun e => w e ω) n})
    (by
      intro x hx
      have h5 := h.real (re 0) (measurableSet_Ici (a := x))
      have h6 := exp_Ici (r := 1 / ((1:ℕ):ℝ)) (by norm_num) hx.le
      rw [← h5] at h6
      refine ((Real.exp_pos _).trans_le h6).trans_le ?_
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [h.nonneg one_pos] with ω hω h7
      have h8 : ∀ i, x ≤ w (re i) ω := by
        intro i
        rw [Subsingleton.elim i 0]; exact h7
      have h9 := S_root_lower hω h8 le_rfl
      have h10 : 0 ≤ S (cut fun e => w e ω) 1 := S_nonneg (fun e => by
        unfold cut; split_ifs
        · exact le_rfl
        · exact hω e) 1
      show x ≤ S (fun e => w e ω) 1
      linarith)
    (fun n x => measureReal_le_one)
    (fun n m s t _ _ _ _ => h.one_sup_mul n m s t)
  have Jpos : ∀ y, 0 < y → y < 1 → 0 < J y := by
    intro y hy hy1
    have hg := g_pos hy hy1.ne
    refine lt_of_lt_of_le (half_pos hg) ?_
    have : y - 1 - Real.log y ≤ J y + (y - 1 - Real.log y) / 2 := by
      apply le_of_ev_exp
      filter_upwards [Jlo y hy _ (half_pos hg)] with n hn
      exact hn.trans (h.one_lo hy hy1 n)
    linarith
  have Kge : ∀ y, 1 < y → y - 1 - Real.log y ≤ K y := by
    intro y hy
    apply le_of_forall_pos_le_add
    intro δ hδ
    apply le_of_ev_exp
    filter_upwards [Klo y (by linarith) δ hδ] with n hn
    exact hn.trans (h.one_up hy n)
  have Jzero : ∀ y > 1, J y = 0 := by
    intro y hy
    refine zero_of_half (J0 y (by linarith)) (Jup y (by linarith)) ?_
    filter_upwards [evk 2 (g_pos (by linarith) (ne_of_gt hy))] with n hn
    have h1 := h.one_up hy n
    have h2 : (univ : Set Ω) ⊆ {ω | S (fun e => w e ω) n ≤ n * y} ∪
        {ω | n * y ≤ S (fun e => w e ω) n} := fun ω _ =>
      le_total (S (fun e => w e ω) n) (n * y)
    have h3 := (measureReal_mono (μ := μ) h2).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h3
    simp only [mul_zero, neg_zero, Real.exp_zero] at hn
    linarith
  have Kz : K (1 / 2) = 0 := by
    refine zero_of_half (K0 _ (by norm_num)) (Kup _ (by norm_num)) ?_
    filter_upwards [evk 2 (g_pos (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num))] with n hn
    have h1 := h.one_lo (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num) n
    have h2 : (univ : Set Ω) ⊆ {ω | S (fun e => w e ω) n ≤ n * (1 / 2 : ℝ)} ∪
        {ω | n * (1 / 2 : ℝ) ≤ S (fun e => w e ω) n} := fun ω _ =>
      le_total (S (fun e => w e ω) n) (n * (1 / 2 : ℝ))
    have h3 := (measureReal_mono (μ := μ) h2).trans (measureReal_union_le _ _)
    rw [probReal_univ] at h3
    simp only [mul_zero, neg_zero, Real.exp_zero] at hn
    linarith
  have Ka : ∀ x y, 0 < x → x ≤ y → K x ≤ K y := by
    intro x y hx hxy
    apply le_of_forall_pos_le_add
    intro δ hδ
    apply le_of_ev_exp
    filter_upwards [Klo y (by linarith) δ hδ, eventually_ge_atTop 1] with n h5 hn
    refine (h5.trans (measureReal_mono ?_)).trans (Kup x hx n hn)
    intro ω hω
    have h6 : n * y ≤ S (fun e => w e ω) n := hω
    exact le_trans (by gcongr) h6
  have Kpos : ∀ y > 1, 0 < K y := fun y hy =>
    (g_pos (by linarith) (ne_of_gt hy)).trans_le (Kge y hy)
  refine ⟨J, K, 1, h.tails zero_le_one J0 Jup Jlo Jc Ja Jz Jpos Jzero ?_ ?_ Kpos ?_ ?_⟩
  · intro y hy δ hδ
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (Kup y (by linarith) n hn).trans ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    gcongr; linarith
  · intro y hy δ hδ
    exact Klo y (by linarith) δ hδ
  · intro x y hx hxy
    exact strict_mono Kc Ka (z := 1 / 2) (by norm_num) hxy (by linarith) (Kpos x hx) Kz
  · intro A
    have hA := abs_nonneg A
    refine ⟨2 * |A| + 4, by linarith, ?_⟩
    have h1 := Kge (2 * |A| + 4) (by linarith)
    have h2 : Real.log (2 * |A| + 4) ≤ |A| + 2 := by
      have h3 : 2 * |A| + 4 = 2 * (|A| + 2) := by ring
      rw [h3, Real.log_mul (by norm_num) (by positivity)]
      have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ) < |A| + 2 by linarith)
      have h5 := Real.log_two_lt_d9
      linarith
    linarith [le_abs_self A]

end

end X225299

theorem OMA.solution : type_of% @OMA.S_mo_225299.main := by
  intro d hd Ω _ μ _ weight hind hw
  have : NeZero d := ⟨hd.ne'⟩
  have h : X225299.Good μ weight := ⟨hind, fun e => (hw e).1, fun e => (hw e).2⟩
  have hT : ∃ (J K : ℝ → ℝ) (c : ℝ), X225299.Tails μ (minAverage weight) J K c := by
    rcases Nat.lt_or_ge d 2 with h1 | h1
    · obtain rfl : d = 1 := by omega
      exact h.case_one
    · exact h.case_two h1
  obtain ⟨J, K, c, T⟩ := hT
  exact T.final
