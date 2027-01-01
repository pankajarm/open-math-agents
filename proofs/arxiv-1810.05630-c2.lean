import OMAStatements.S_arxiv_1810_05630_c2
import Mathlib

namespace Strich
open OMA.S_arxiv_1810_05630_c2 MeasureTheory Finset

/-- `e(θ) = exp(2πiθ)` -/
noncomputable def e (θ : ℝ) : ℂ := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_conj (a : ℝ) : (starRingEnd ℂ) (e a) = e (-a) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_norm (a : ℝ) : ‖e a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_cont : Continuous e := by unfold e; fun_prop

/-- abstract Parseval identity -/
lemma parseval {X ι : Type} [DecidableEq ι] [MeasurableSpace X] (μ : Measure X) (S : Finset ι) (φ : ι → X → ℂ)
    (hi : ∀ k ∈ S, ∀ l ∈ S, Integrable (fun x => φ k x * (starRingEnd ℂ) (φ l x)) μ)
    (ho : ∀ k ∈ S, ∀ l ∈ S, ∫ x, φ k x * (starRingEnd ℂ) (φ l x) ∂μ = if k = l then 1 else 0)
    (c : ι → ℂ) : ∫ x, ‖∑ k ∈ S, c k * φ k x‖ ^ 2 ∂μ = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have h : ((∫ x, ‖∑ k ∈ S, c k * φ k x‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∑ k ∈ S, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have h1 : ∀ x, ((‖∑ k ∈ S, c k * φ k x‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, (c k * (starRingEnd ℂ) (c l)) * (φ k x * (starRingEnd ℂ) (φ l x)) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun k hk => integrable_finsetSum _ fun l hl => (hi k hk l hl).const_mul _]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun l hl => (hi k hk l hl).const_mul _]
    rw [sum_eq_single k]
    · rw [integral_const_mul, ho k hk k hk, if_pos rfl, mul_one, Complex.mul_conj']
    · intro l hl hne
      rw [integral_const_mul, ho k hk l hl, if_neg hne.symm, mul_zero]
    · intro h; exact absurd hk h
  exact_mod_cast h

lemma int_e (n : ℤ) : ∫ x in Set.Icc (0 : ℝ) 1, e (n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hc : (2 * Real.pi * n * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    have h1 : ∀ x : ℝ, e (n * x) = Complex.exp ((2 * Real.pi * n * Complex.I : ℂ) * x) := by
      intro x; unfold e; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * Real.pi * n * Complex.I : ℂ) * (1 : ℝ)) = 1 := by
      rw [← h1, mul_one, e_int]
    rw [h2]; simp

lemma int_cube {d : ℕ} (n : Fin d → ℤ) :
    ∫ x in Set.Icc (0 : Fin d → ℝ) 1, e (∑ i, (n i : ℝ) * x i) = if n = 0 then 1 else 0 := by
  have h1 : (volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]; rfl
  have h2 : ∀ x : Fin d → ℝ, e (∑ i, (n i : ℝ) * x i) = ∏ i, e (n i * x i) := by
    intro x
    have : ∀ s : Finset (Fin d), e (∑ i ∈ s, (n i : ℝ) * x i) = ∏ i ∈ s, e (n i * x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [e_zero]
      | insert i s hi ih => rw [sum_insert hi, prod_insert hi, e_add, ih]
    exact this univ
  simp_rw [h2]
  rw [h1, integral_fintype_prod_eq_prod (fun i (y : ℝ) => e (n i * y))]
  simp_rw [int_e]
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Parseval on the cube -/
lemma pars_cube {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖∑ k ∈ S, c k * e (∑ i, (k i : ℝ) * x i)‖ ^ 2 =
      ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have h1 : ∀ k l : Fin d → ℤ, ∀ x : Fin d → ℝ, e (∑ i, (k i : ℝ) * x i) *
      (starRingEnd ℂ) (e (∑ i, (l i : ℝ) * x i)) = e (∑ i, ((k - l) i : ℝ) * x i) := by
    intro k l x
    rw [e_conj, ← e_add]; congr 1
    rw [← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp; ring
  refine parseval (volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) S
    (fun (k : Fin d → ℤ) (x : Fin d → ℝ) => e (∑ i, (k i : ℝ) * x i)) ?_ ?_ c
  · intro k _ l _
    simp_rw [h1]
    have hc0 : Continuous fun x : Fin d → ℝ => ∑ i, ((k - l) i : ℝ) * x i :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have hc : Continuous fun x : Fin d → ℝ => e (∑ i, ((k - l) i : ℝ) * x i) := e_cont.comp hc0
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  · intro k _ l _
    simp_rw [h1, int_cube, sub_eq_zero]

/-- Parseval on the interval -/
lemma pars_line (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x in Set.Icc (0 : ℝ) 1, ‖∑ k ∈ S, c k * e (k * x)‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have h1 : ∀ k l : ℤ, ∀ x : ℝ, e (k * x) * (starRingEnd ℂ) (e (l * x)) = e ((k - l : ℤ) * x) := by
    intro k l x
    rw [e_conj, ← e_add]; congr 1; push_cast; ring
  refine parseval _ S (fun k x => e (k * x)) ?_ ?_ c
  · intro k _ l _
    simp_rw [h1]
    exact (e_cont.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc
  · intro k _ l _
    simp_rw [h1, int_e, sub_eq_zero]

/-- long time `L^2` bound for functions of period `1 / a` -/
lemma long_time (a : ℝ) (ha : 1 ≤ a) (T : ℝ) (hT : 1 ≤ T) (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ t in Set.Icc (0 : ℝ) T, ‖∑ k ∈ S, c k * e (k * (a * t))‖ ^ 2 ≤ 2 * T * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have ha0 : 0 < a := by linarith
  let g : ℝ → ℝ := fun v => ‖∑ k ∈ S, c k * e (k * v)‖ ^ 2
  have hg : Continuous g := by
    refine (continuous_norm.comp (continuous_finsetSum _ fun k _ => continuous_const.mul
      (e_cont.comp (by fun_prop)))).pow 2
  have hp : Function.Periodic g 1 := by
    intro v
    simp only [g]; congr 2
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, e_add, mul_one, e_int, mul_one]
  have hone : ∫ v in (0 : ℝ)..1, g v = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact pars_line S c
  have hM : ∀ M : ℕ, ∫ v in (0 : ℝ)..M, g v = M * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (M : ℝ))
        (hg.intervalIntegrable _ _), ih]
      have := hp.intervalIntegral_add_eq (M : ℝ) 0
      rw [zero_add, hone] at this
      push_cast; rw [this]; ring
  have h0 : 0 ≤ ∑ k ∈ S, ‖c k‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have haT : 1 ≤ a * T := by nlinarith
  calc ∫ t in Set.Icc (0 : ℝ) T, ‖∑ k ∈ S, c k * e (k * (a * t))‖ ^ 2
      = ∫ t in (0 : ℝ)..T, g (a * t) := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    _ = a⁻¹ * ∫ v in (0 : ℝ)..(a * T), g v := by
        rw [intervalIntegral.integral_comp_mul_left _ ha0.ne']; simp
    _ ≤ a⁻¹ * ∫ v in (0 : ℝ)..(⌈a * T⌉₊ : ℝ), g v := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (Nat.le_ceil _) ?_
          (hg.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall fun v => by positivity
    _ = a⁻¹ * (⌈a * T⌉₊ * ∑ k ∈ S, ‖c k‖ ^ 2) := by rw [hM]
    _ ≤ a⁻¹ * ((2 * (a * T)) * ∑ k ∈ S, ‖c k‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h0) (by positivity)
        have := Nat.ceil_lt_add_one (show 0 ≤ a * T by linarith)
        linarith
    _ = 2 * T * ∑ k ∈ S, ‖c k‖ ^ 2 := by field_simp

/-- the quadratic form -/
def Q {d : ℕ} (a : Upper d → ℝ) (k : Fin d → ℤ) : ℝ := ∑ i, ∑ j, entry a i j * (k i : ℝ) * (k j : ℝ)

lemma evo {d : ℕ} (a : Upper d → ℝ) (f : (Fin d → ℤ) →₀ ℂ) (t : ℝ) (x : Fin d → ℝ) :
    evolution a f t x = ∑ k ∈ f.support, (f k * e (-(t * Q a k))) * e (∑ i, (k i : ℝ) * x i) := by
  unfold evolution
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc (f k), ← e_add]; unfold e Q; congr 5; ring

/-- conservation of mass -/
lemma mass {d : ℕ} (a : Upper d → ℝ) (f : (Fin d → ℤ) →₀ ℂ) (t : ℝ) :
    ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖evolution a f t x‖ ^ 2 = ∑ k ∈ f.support, ‖f k‖ ^ 2 := by
  simp_rw [evo]
  rw [pars_cube f.support fun k => f k * e (-(t * Q a k))]
  refine sum_congr rfl fun k _ => by rw [norm_mul, e_norm, mul_one]

lemma finish {d : ℕ} (a : Upper d → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (h : ∀ T : ℝ, 1 ≤ T → ∀ f : (Fin d → ℤ) →₀ ℂ,
      ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖evolution a f t x‖ ^ p ≤
        5 * T * Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) ^ p) : Strichartz a p := by
  intro ε hε
  refine ⟨5, by norm_num, fun N T hN hT f _ => ?_⟩
  set s := Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hN0 : 0 < N := by linarith
  have hT0 : 0 < T := by linarith
  have hp0 : 0 < p := by linarith
  have hi0 : 0 ≤ ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖evolution a f t x‖ ^ p :=
    integral_nonneg fun t => integral_nonneg fun x => by positivity
  have h1 : (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin d → ℝ) 1, ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
      5 * T ^ (1 / p) * s := by
    refine (Real.rpow_le_rpow hi0 (h T hT f) (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hT0.le,
      ← Real.rpow_mul hs0, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have : (5 : ℝ) ^ (1 / p) ≤ 5 := by
      conv_rhs => rw [← Real.rpow_one 5]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp0]; exact hp)
    gcongr
  refine h1.trans ?_
  have h2 : 1 ≤ N ^ ε := Real.one_le_rpow hN hε.le
  have h3 : 1 ≤ ∑ n ∈ range (d + 1), N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) := by
    have := single_le_sum (f := fun n : ℕ => N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p))
      (fun n _ => by positivity) (mem_range.2 (Nat.succ_pos d))
    simpa using this
  have h4 : 0 ≤ N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) := by positivity
  have h5 : 0 ≤ T ^ (1 / p) := by positivity
  have h6 : T ^ (1 / p) ≤ N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
      T ^ (1 / p) * ∑ n ∈ range (d + 1), N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p) := by nlinarith
  calc 5 * T ^ (1 / p) * s ≤ 5 * (N ^ ε * (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
      T ^ (1 / p) * ∑ n ∈ range (d + 1), N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p))) * s := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hs0
        nlinarith
    _ = _ := by ring

lemma two {d : ℕ} (a : Upper d → ℝ) : Strichartz a 2 := by
  refine finish a 2 (by norm_num) fun T hT f => ?_
  have h0 : 0 ≤ ∑ k ∈ f.support, ‖f k‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  simp_rw [Real.rpow_two, mass]
  rw [Real.sq_sqrt h0]
  have hT0 : 0 ≤ T := by linarith
  rw [setIntegral_const]
  simp [hT0]
  nlinarith

section One
variable (a : Upper 1 → ℝ) (f : (Fin 1 → ℤ) →₀ ℂ)

/-- pairs of frequencies -/
def pairs : Finset ((Fin 1 → ℤ) × (Fin 1 → ℤ)) := f.support ×ˢ f.support

/-- minus the sum of the squares -/
def sq (q : (Fin 1 → ℤ) × (Fin 1 → ℤ)) : ℤ := -(q.1 0 ^ 2 + q.2 0 ^ 2)

/-- space-time Fourier coefficients of `u ^ 2` -/
noncomputable def co (m : Fin 1 → ℤ) (s : ℤ) : ℂ :=
  ∑ q ∈ ((pairs f).filter (fun q => q.1 + q.2 = m)).filter (fun q => sq q = s), f q.1 * f q.2

lemma Q_one (k : Fin 1 → ℤ) : Q a k = entry a 0 0 * (k 0 : ℝ) ^ 2 := by
  unfold Q; simp; ring

lemma evo_sq (t : ℝ) (x : Fin 1 → ℝ) : evolution a f t x ^ 2 =
    ∑ m ∈ (pairs f).image (fun q => q.1 + q.2),
      (∑ s ∈ (pairs f).image sq, co f m s * e (s * (entry a 0 0 * t))) * e (∑ i, (m i : ℝ) * x i) := by
  have h1 : evolution a f t x ^ 2 = ∑ q ∈ pairs f,
      (f q.1 * f q.2 * e (sq q * (entry a 0 0 * t))) * e (∑ i, ((q.1 + q.2) i : ℝ) * x i) := by
    rw [evo, pow_two, sum_mul_sum, pairs, sum_product]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    have h2 : e (sq (k, l) * (entry a 0 0 * t)) = e (-(t * Q a k)) * e (-(t * Q a l)) := by
      rw [← e_add, Q_one, Q_one]; congr 1; unfold sq; push_cast; ring
    have h3 : e (∑ i, ((k + l) i : ℝ) * x i) = e (∑ i, (k i : ℝ) * x i) * e (∑ i, (l i : ℝ) * x i) := by
      rw [← e_add, ← sum_add_distrib]; congr 1
      refine sum_congr rfl fun i _ => ?_
      simp; ring
    dsimp only
    rw [h2, h3]; ring
  rw [h1, ← sum_fiberwise_of_maps_to (t := (pairs f).image (fun q => q.1 + q.2))
    (g := fun q => q.1 + q.2) (fun q hq => mem_image_of_mem _ hq)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := (pairs f).filter (fun q => q.1 + q.2 = m)) (t := (pairs f).image sq)
    (g := sq) (fun q hq => mem_image_of_mem _ (mem_filter.1 hq).1)]
  refine sum_congr rfl fun s _ => ?_
  unfold co
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have q1 := (mem_filter.1 hq).2
  have q2 := (mem_filter.1 (mem_filter.1 hq).1).2
  rw [q1, q2]

lemma fiber_le (m : Fin 1 → ℤ) (s : ℤ) :
    #(((pairs f).filter (fun q => q.1 + q.2 = m)).filter (fun q => sq q = s)) ≤ 2 := by
  rcases (((pairs f).filter (fun q => q.1 + q.2 = m)).filter (fun q => sq q = s)).eq_empty_or_nonempty with
    h | ⟨⟨k, l⟩, h⟩
  · rw [h]; simp
  refine (card_le_card (t := {(k, l), (l, k)}) ?_).trans card_le_two
  rintro ⟨k', l'⟩ h'
  have a1 := congrFun (mem_filter.1 (mem_filter.1 h).1).2 0
  have a2 := (mem_filter.1 h).2
  have b1 := congrFun (mem_filter.1 (mem_filter.1 h').1).2 0
  have b2 := (mem_filter.1 h').2
  simp only [Pi.add_apply, sq] at a1 a2 b1 b2
  have h0 : (k' 0 - k 0) * (k' 0 - l 0) = 0 := by
    have hl : l' 0 = k 0 + l 0 - k' 0 := by linarith
    rw [hl] at b2
    have : 2 * ((k' 0 - k 0) * (k' 0 - l 0)) = 0 := by linear_combination a2 - b2
    linarith
  have ext1 : ∀ u v : Fin 1 → ℤ, u 0 = v 0 → u = v := fun u v h => by
    funext i; rw [Subsingleton.elim i 0]; exact h
  rcases mul_eq_zero.1 h0 with h | h
  · rw [ext1 k' k (by linarith), ext1 l' l (by linarith)]; simp
  · rw [ext1 k' l (by linarith), ext1 l' k (by linarith)]; simp

lemma co_sum : ∑ m ∈ (pairs f).image (fun q => q.1 + q.2), ∑ s ∈ (pairs f).image sq, ‖co f m s‖ ^ 2 ≤
    2 * (∑ k ∈ f.support, ‖f k‖ ^ 2) ^ 2 := by
  have h1 : ∀ m s, ‖co f m s‖ ^ 2 ≤
      2 * ∑ q ∈ ((pairs f).filter (fun q => q.1 + q.2 = m)).filter (fun q => sq q = s), ‖f q.1‖ ^ 2 * ‖f q.2‖ ^ 2 := by
    intro m s
    unfold co
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    simp_rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le f m s) (sum_nonneg fun _ _ => by positivity)
  refine (sum_le_sum fun m _ => sum_le_sum fun s _ => h1 m s).trans ?_
  simp_rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by norm_num)
  have h2 : ∀ m, ∑ s ∈ (pairs f).image sq,
      ∑ q ∈ ((pairs f).filter (fun q => q.1 + q.2 = m)).filter (fun q => sq q = s), ‖f q.1‖ ^ 2 * ‖f q.2‖ ^ 2 =
      ∑ q ∈ (pairs f).filter (fun q => q.1 + q.2 = m), ‖f q.1‖ ^ 2 * ‖f q.2‖ ^ 2 := fun m =>
    sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem _ (mem_filter.1 hq).1) _
  simp_rw [h2]
  rw [sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem _ hq), pairs, sum_product, pow_two, sum_mul_sum]

/-- the spatial integral of `|u|^4` -/
lemma four_x (t : ℝ) : ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4 =
    ∑ m ∈ (pairs f).image (fun q => q.1 + q.2),
      ‖∑ s ∈ (pairs f).image sq, co f m s * e (s * (entry a 0 0 * t))‖ ^ 2 := by
  have h : ∀ x, ‖evolution a f t x‖ ^ 4 = ‖evolution a f t x ^ 2‖ ^ 2 := fun x => by
    rw [norm_pow, ← pow_mul]
  simp_rw [h, evo_sq]
  exact pars_cube _ _

lemma four_cont : Continuous fun t : ℝ => ∑ m ∈ (pairs f).image (fun q => q.1 + q.2),
      ‖∑ s ∈ (pairs f).image sq, co f m s * e (s * (entry a 0 0 * t))‖ ^ 2 :=
  continuous_finsetSum _ fun m _ => (continuous_norm.comp (continuous_finsetSum _ fun s _ =>
    continuous_const.mul (e_cont.comp (by fun_prop)))).pow 2

lemma four (ha : 1 ≤ entry a 0 0) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4 ≤
      4 * T * (∑ k ∈ f.support, ‖f k‖ ^ 2) ^ 2 := by
  simp_rw [four_x]
  rw [integral_finsetSum]
  · refine (sum_le_sum fun m _ => long_time _ ha T hT _ (co f m)).trans ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (co_sum f) (show 0 ≤ 2 * T by linarith)
    linarith
  · intro m _
    have hc : Continuous fun t : ℝ => ‖∑ s ∈ (pairs f).image sq, co f m s * e (s * (entry a 0 0 * t))‖ ^ 2 :=
      (continuous_norm.comp (continuous_finsetSum _ fun s _ =>
        continuous_const.mul (e_cont.comp (by fun_prop)))).pow 2
    exact hc.continuousOn.integrableOn_compact isCompact_Icc

lemma evo_cont (t : ℝ) : Continuous fun x => evolution a f t x := by
  simp_rw [evo]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    (e_cont.comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))

lemma one (ha : 1 ≤ entry a 0 0) (p : ℝ) (hp : 2 ≤ p) (hp4 : p ≤ 4) : Strichartz a p := by
  refine finish a p (by linarith) fun T hT f => ?_
  set s := Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2) with hs
  have h0 : 0 ≤ ∑ k ∈ f.support, ‖f k‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hp0 : 0 < p := by linarith
  have hT0 : 0 ≤ T := by linarith
  rcases (Real.sqrt_nonneg (∑ k ∈ f.support, ‖f k‖ ^ 2)).eq_or_lt with h | hspos
  · -- zero data
    have h1 : ∑ k ∈ f.support, ‖f k‖ ^ 2 = 0 := (Real.sqrt_eq_zero h0).1 h.symm
    have h2 : f.support = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro k hk
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h1 k hk
      exact Finsupp.mem_support_iff.1 hk (by simpa using this)
    have h3 : ∀ t x, evolution a f t x = 0 := fun t x => by unfold evolution; rw [h2]; simp
    have h4 : s = 0 := by rw [hs, h1]; simp
    simp [h3, h4, Real.zero_rpow hp0.ne']
  have hs0 : 0 < s := hspos
  have hpt : ∀ y : ℝ, 0 ≤ y → y ^ p ≤ s ^ p * ((s ^ 4)⁻¹ * y ^ 4 + 1) := by
    intro y hy
    have h1 : y = s * (y / s) := by field_simp
    have h2 : 0 ≤ y / s := by positivity
    have h3 : (y / s) ^ p ≤ (y / s) ^ 4 + 1 := by
      rcases le_total (y / s) 1 with h | h
      · have := Real.rpow_le_one h2 h hp0.le
        have : 0 ≤ (y / s) ^ 4 := by positivity
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h hp4
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
        linarith
    calc y ^ p = s ^ p * (y / s) ^ p := by conv_lhs => rw [h1, Real.mul_rpow hs0.le h2]
      _ ≤ s ^ p * ((y / s) ^ 4 + 1) := by gcongr
      _ = _ := by rw [div_pow, div_eq_inv_mul]
  have hx : ∀ t, ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ p ≤
      s ^ p * ((s ^ 4)⁻¹ * (∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4) + 1) := by
    intro t
    have hc : Continuous fun x => ‖evolution a f t x‖ ^ 4 := (continuous_norm.comp (evo_cont a f t)).pow 4
    have hi : IntegrableOn (fun x => ‖evolution a f t x‖ ^ 4) (Set.Icc (0 : Fin 1 → ℝ) 1) :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    have hi1 : IntegrableOn (fun _ => (1 : ℝ)) (Set.Icc (0 : Fin 1 → ℝ) 1) :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    have h1 : ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc_pi]
    calc _ ≤ ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, s ^ p * ((s ^ 4)⁻¹ * ‖evolution a f t x‖ ^ 4 + 1) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
            (((hi.const_mul _).add hi1).const_mul _)
            (Filter.Eventually.of_forall fun x => hpt _ (norm_nonneg _))
      _ = _ := by
        rw [integral_const_mul, integral_add (hi.const_mul _) hi1, integral_const_mul, h1]
  have hc4 : Continuous fun t => ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4 := by
    simp_rw [four_x]; exact four_cont a f
  have hi : IntegrableOn (fun t => ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4) (Set.Icc 0 T) :=
    hc4.continuousOn.integrableOn_compact isCompact_Icc
  have hi1 : IntegrableOn (fun _ => (1 : ℝ)) (Set.Icc 0 T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h1 : ∫ t in Set.Icc 0 T, (1 : ℝ) = T := by
    rw [setIntegral_const]; simp [hT0]
  have h4 := four a f ha T hT
  have hs4 : (∑ k ∈ f.support, ‖f k‖ ^ 2) ^ 2 = s ^ 4 := by
    rw [hs, show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt h0]
  rw [hs4] at h4
  calc _ ≤ ∫ t in Set.Icc 0 T, s ^ p * ((s ^ 4)⁻¹ *
        (∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4) + 1) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => integral_nonneg fun x => by positivity)
          (((hi.const_mul _).add hi1).const_mul _) (Filter.Eventually.of_forall hx)
    _ = s ^ p * ((s ^ 4)⁻¹ * (∫ t in Set.Icc 0 T,
          ∫ x in Set.Icc (0 : Fin 1 → ℝ) 1, ‖evolution a f t x‖ ^ 4) + T) := by
        rw [integral_const_mul, integral_add (hi.const_mul _) hi1, integral_const_mul, h1]
    _ ≤ s ^ p * ((s ^ 4)⁻¹ * (4 * T * s ^ 4) + T) := by gcongr
    _ = 5 * T * s ^ p := by field_simp; ring
end One

end Strich

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05630_c2.main := by
  refine ⟨fun a ha p hp hp4 => Strich.one a ?_ p hp hp4, fun d _ a => Strich.two a⟩
  refine (ha.2 _ (fun _ => 1) (fun h => by simpa using congrFun h 0) fun i => ?_).le
  rw [Subsingleton.elim i 0]; simp
