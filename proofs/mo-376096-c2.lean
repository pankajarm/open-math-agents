import OMAStatements.S_mo_376096_c2
import Mathlib

open Finset

namespace DDE376096
open OMA.S_mo_376096_c2

noncomputable def I (t n : ℕ) (a : ℝ) : ℝ := ∑ m ∈ range (n + 1), 1 / ((m : ℝ) + a) ^ t

noncomputable def g (s t n : ℕ) (a : ℝ) : ℝ := 1 / ((n : ℝ) + 1 + a) ^ s * I t n a

lemma I_nonneg (t n : ℕ) (a : ℝ) (ha : 0 < a) : 0 ≤ I t n a :=
  sum_nonneg fun m _ => by positivity

lemma sumC (t : ℕ) (ht : 2 ≤ t) (b : ℝ) (hb : 0 < b) : Summable fun m : ℕ => 1 / ((m : ℝ) + b) ^ t := by
  rw [← summable_nat_add_iff 1]
  have h0 : Summable fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) h0
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact (pow_le_pow_right₀ h1 ht).trans (pow_le_pow_left₀ (by positivity) (by linarith) t)

lemma I_le (t n : ℕ) (ht : 2 ≤ t) (b x : ℝ) (hb : 0 < b) (hx : b ≤ x) :
    I t n x ≤ ∑' m : ℕ, 1 / ((m : ℝ) + b) ^ t := by
  refine le_trans (sum_le_sum fun m _ => ?_) ((sumC t ht b hb).sum_le_tsum (range (n + 1)) fun m _ => by positivity)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) t)

lemma head_le (s n : ℕ) (hs : 2 ≤ s) (x : ℝ) (hx : 0 < x) :
    1 / ((n : ℝ) + 1 + x) ^ s ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (pow_le_pow_right₀ h1 hs).trans (pow_le_pow_left₀ (by positivity) ?_ s)
  push_cast; linarith

lemma g_nonneg (s t n : ℕ) (a : ℝ) (ha : 0 < a) : 0 ≤ g s t n a :=
  mul_nonneg (by positivity) (I_nonneg t n a ha)

lemma g_le (s t n : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (b x : ℝ) (hb : 0 < b) (hx : b ≤ x) :
    g s t n x ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 * ∑' m : ℕ, 1 / ((m : ℝ) + b) ^ t :=
  mul_le_mul (head_le s n hs x (by linarith)) (I_le t n ht b x hb hx) (I_nonneg t n x (by linarith)) (by positivity)

lemma sumU (C : ℝ) : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 * C :=
  ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_right C

lemma sumg (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (a : ℝ) (ha : 0 < a) : Summable fun n => g s t n a :=
  Summable.of_nonneg_of_le (fun n => g_nonneg s t n a ha) (fun n => g_le s t n hs ht a a ha le_rfl) (sumU _)

lemma dpow (s : ℕ) (c a : ℝ) (h : 0 < c + a) :
    HasDerivAt (fun x => 1 / (c + x) ^ s) (-(s : ℝ) * (1 / (c + a) ^ (s + 1))) a := by
  have h1 : HasDerivAt (fun x => c + x) 1 a := (hasDerivAt_id a).const_add c
  have h2 := (h1.fun_pow s).fun_inv (pow_ne_zero s h.ne')
  simp only [one_div]
  refine h2.congr_deriv ?_
  rcases s with _ | s
  · simp
  · simp only [Nat.add_sub_cancel]
    field_simp
    ring

lemma dI (t n : ℕ) (a : ℝ) (ha : 0 < a) : HasDerivAt (I t n) (-(t : ℝ) * I (t + 1) n a) a := by
  have : HasDerivAt (fun x => ∑ m ∈ range (n + 1), 1 / ((m : ℝ) + x) ^ t)
      (∑ m ∈ range (n + 1), -(t : ℝ) * (1 / ((m : ℝ) + a) ^ (t + 1))) a :=
    HasDerivAt.fun_sum fun m _ => dpow t m a (by positivity)
  rw [← mul_sum] at this
  exact this

lemma dg (s t n : ℕ) (a : ℝ) (ha : 0 < a) :
    HasDerivAt (g s t n) (-((s : ℝ) * g (s + 1) t n a + (t : ℝ) * g s (t + 1) n a)) a := by
  refine ((dpow s ((n : ℝ) + 1) a (by positivity)).fun_mul (dI t n a ha)).congr_deriv ?_
  simp only [g]; ring

lemma solves : Solves zeta2 := by
  intro s t hs ht a ha
  set b := a / 2 with hb
  have hb0 : 0 < b := by positivity
  let C : ℕ → ℝ := fun t => ∑' m : ℕ, 1 / ((m : ℝ) + b) ^ t
  have hu : Summable fun n : ℕ => (s : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 * C t) +
      (t : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2 * C (t + 1)) :=
    ((sumU (C t)).mul_left _).add ((sumU (C (t + 1))).mul_left _)
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n x => g s t n x)
    (g' := fun n x => -((s : ℝ) * g (s + 1) t n x + (t : ℝ) * g s (t + 1) n x)) hu (isOpen_Ioi (a := b))
    isPreconnected_Ioi (fun n y hy => dg s t n y (hb0.trans hy)) (fun n y hy => ?_)
    (show a ∈ Set.Ioi b from by rw [Set.mem_Ioi]; linarith) (sumg s t hs ht a ha)
    (show a ∈ Set.Ioi b from by rw [Set.mem_Ioi]; linarith)
  · have e : ∑' n, -((s : ℝ) * g (s + 1) t n a + (t : ℝ) * g s (t + 1) n a) =
        -((s : ℝ) * zeta2 (s + 1) t a + (t : ℝ) * zeta2 s (t + 1) a) := by
      rw [tsum_neg, ((sumg (s + 1) t (by omega) ht a ha).mul_left _).tsum_add
        ((sumg s (t + 1) hs (by omega) a ha).mul_left _), tsum_mul_left, tsum_mul_left]
      rfl
    rw [e] at key
    exact key
  · have hy0 : 0 < y := hb0.trans hy
    have h1 := g_nonneg (s + 1) t n y hy0
    have h2 := g_nonneg s (t + 1) n y hy0
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left (g_le (s + 1) t n (by omega) ht b y hb0 (le_of_lt hy)) (by positivity))
      (mul_le_mul_of_nonneg_left (g_le s (t + 1) n hs (by omega) b y hb0 (le_of_lt hy)) (by positivity))

lemma iter (f : ℕ → ℕ → ℝ → ℝ) (hf : Solves f) (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (k : ℕ) :
    ∀ a : ℝ, 0 < a → iteratedDeriv k (f s t) a = (-1) ^ k * ∑ p ∈ antidiagonal k,
        (k.choose p.1 : ℝ) * ((s.ascFactorial p.1 : ℝ) * (t.ascFactorial p.2 : ℝ) * f (s + p.1) (t + p.2) a) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (f s t) =ᶠ[nhds a] fun x => (-1) ^ k * ∑ p ∈ antidiagonal k,
        (k.choose p.1 : ℝ) * ((s.ascFactorial p.1 : ℝ) * (t.ascFactorial p.2 : ℝ) * f (s + p.1) (t + p.2) x) := by
      filter_upwards [Ioi_mem_nhds ha] with x hx using ih x hx
    rw [hev.deriv_eq]
    have hd := (HasDerivAt.fun_sum (u := antidiagonal k) fun p _ =>
      ((hf (s + p.1) (t + p.2) (by omega) (by omega) a ha).const_mul
        ((s.ascFactorial p.1 : ℝ) * (t.ascFactorial p.2 : ℝ))).const_mul (k.choose p.1 : ℝ)).const_mul ((-1 : ℝ) ^ k)
    rw [hd.deriv, sum_antidiagonal_choose_succ_mul
      (fun i j => (s.ascFactorial i : ℝ) * (t.ascFactorial j : ℝ) * f (s + i) (t + j) a), ← sum_add_distrib,
      pow_succ, mul_assoc, neg_one_mul, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hsym : (k.choose p.2 : ℝ) = k.choose p.1 := by
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [Nat.choose_symm_of_eq_add hp.symm]
    rw [hsym, Nat.ascFactorial_succ, Nat.ascFactorial_succ, ← add_assoc, ← add_assoc]
    push_cast
    ring

/-- One factor of the shift expansion. -/
lemma expand (s : ℕ) (hs : 1 ≤ s) (u y : ℝ) (hu : |y| < u) :
    HasSum (fun i : ℕ => ((s + i - 1).choose i : ℝ) * (-y) ^ i * (1 / u ^ (s + i))) (1 / (u + y) ^ s) := by
  have hu0 : 0 < u := (abs_nonneg y).trans_lt hu
  have hr : ‖-y / u‖ < 1 := by
    rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg hu0.le]; exact (div_lt_one hu0).2 hu
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one (s - 1) hr).mul_right (1 / u ^ s)
  have hyu : 0 < u + y := by linarith [neg_abs_le y]
  have e1 : (fun i : ℕ => ((s + i - 1).choose i : ℝ) * (-y) ^ i * (1 / u ^ (s + i))) =
      fun i => ((i + (s - 1)).choose (s - 1) : ℝ) * (-y / u) ^ i * (1 / u ^ s) := by
    funext i
    have e : s + i - 1 = i + (s - 1) := by omega
    rw [e, Nat.choose_symm_add, div_pow, pow_add]
    field_simp
  have e2 : 1 / (u + y) ^ s = 1 / (1 - -y / u) ^ (s - 1 + 1) * (1 / u ^ s) := by
    rw [Nat.sub_add_cancel hs]
    have e : 1 - -y / u = (u + y) / u := by field_simp; ring
    rw [e, div_pow]
    field_simp
  rw [e1, e2]
  exact h

noncomputable def P (s : ℕ) (a y : ℝ) (n i : ℕ) : ℝ :=
  ((s + i - 1).choose i : ℝ) * (-y) ^ i * (1 / ((n : ℝ) + 1 + a) ^ (s + i))

noncomputable def R (t : ℕ) (a y : ℝ) (n j : ℕ) : ℝ :=
  ∑ m ∈ range (n + 1), ((t + j - 1).choose j : ℝ) * (-y) ^ j * (1 / ((m : ℝ) + a) ^ (t + j))

noncomputable def K (s t : ℕ) (a y : ℝ) (q : ℕ × (ℕ × ℕ)) : ℝ := P s a y q.1 q.2.1 * R t a y q.1 q.2.2

lemma hmul {f h : ℕ → ℝ} {A B : ℝ} (hf : HasSum f A) (hh : HasSum h B) :
    HasSum (fun p : ℕ × ℕ => f p.1 * h p.2) (A * B) :=
  hf.mul hh (summable_mul_of_summable_norm hf.summable.norm hh.summable.norm)

lemma inner (t : ℕ) (ht : 2 ≤ t) (a y : ℝ) (hy : |y| < a) (n : ℕ) :
    HasSum (R t a y n) (I t n (a + y)) := by
  have h2 := hasSum_sum (s := range (n + 1)) fun (m : ℕ) _ =>
    expand t (by omega) ((m : ℝ) + a) y (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have e : I t n (a + y) = ∑ m ∈ range (n + 1), 1 / ((m : ℝ) + a + y) ^ t :=
    sum_congr rfl fun m _ => by rw [add_assoc]
  rw [e]
  exact h2

lemma outer (s : ℕ) (hs : 2 ≤ s) (a y : ℝ) (hy : |y| < a) (n : ℕ) :
    HasSum (P s a y n)
      (1 / ((n : ℝ) + 1 + (a + y)) ^ s) := by
  rw [← add_assoc ((n : ℝ) + 1)]
  exact expand s (by omega) ((n : ℝ) + 1 + a) y (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

lemma fiberN (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (a y : ℝ) (hy : |y| < a) (n : ℕ) :
    HasSum (fun p : ℕ × ℕ => K s t a y (n, p)) (g s t n (a + y)) := by
  have h := hmul (outer s hs a y hy n) (inner t ht a y hy n)
  have e : g s t n (a + y) = 1 / ((n : ℝ) + 1 + (a + y)) ^ s * I t n (a + y) := by rw [g]
  rw [e]
  refine h.congr_fun fun p => ?_
  rw [K]

lemma abs_K (s t : ℕ) (a y : ℝ) (ha : 0 < a) (q) : ‖K s t a y q‖ = K s t a (-|y|) q := by
  simp only [K, P, R, neg_neg, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, Nat.abs_cast]
  congr 1
  · rw [abs_of_pos (show (0 : ℝ) < 1 / ((q.1 : ℝ) + 1 + a) ^ (s + q.2.1) by positivity)]
  · have h : ∀ z : ℝ, ∑ m ∈ range (q.1 + 1), ((t + q.2.2 - 1).choose q.2.2 : ℝ) * z ^ q.2.2 *
        (1 / ((m : ℝ) + a) ^ (t + q.2.2)) = z ^ q.2.2 * ∑ m ∈ range (q.1 + 1),
          ((t + q.2.2 - 1).choose q.2.2 : ℝ) * (1 / ((m : ℝ) + a) ^ (t + q.2.2)) := by
      intro z; rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [h, h, abs_mul, abs_pow, abs_neg]
    congr 1
    exact abs_of_nonneg (sum_nonneg fun m _ => by positivity)

lemma summK (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (a y : ℝ) (hy : |y| < a) : Summable (K s t a y) := by
  have ha : 0 < a := (abs_nonneg y).trans_lt hy
  have hy' : |(-|y|)| < a := by rwa [abs_neg, abs_abs]
  refine Summable.of_norm ?_
  rw [funext (abs_K s t a y ha)]
  rw [summable_prod_of_nonneg (fun q => by rw [← abs_K s t a y ha q]; exact norm_nonneg _)]
  refine ⟨fun n => (fiberN s t hs ht a _ hy' n).summable, ?_⟩
  simp only [fun n => (fiberN s t hs ht a _ hy' n).tsum_eq]
  exact sumg s t hs ht _ (by linarith)

lemma taylor (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (a y : ℝ) (hy : |y| < a) :
    HasSum (fun k : ℕ => (-y) ^ k * ∑ p ∈ antidiagonal k,
      ((s + p.1 - 1).choose p.1 : ℝ) * ((t + p.2 - 1).choose p.2 : ℝ) * zeta2 (s + p.1) (t + p.2) a)
      (zeta2 s t (a + y)) := by
  have ha : 0 < a := (abs_nonneg y).trans_lt hy
  have hS := (summK s t hs ht a y hy).hasSum
  have h1 : ∑' q, K s t a y q = zeta2 s t (a + y) :=
    ((hS.prod_fiberwise fun n => fiberN s t hs ht a y hy n).tsum_eq).symm
  rw [h1] at hS
  have h2 := (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.2 hS
  have h3 : HasSum (fun p : ℕ × ℕ => (((s + p.1 - 1).choose p.1 : ℝ) * ((t + p.2 - 1).choose p.2 : ℝ) *
      (-y) ^ (p.1 + p.2)) * zeta2 (s + p.1) (t + p.2) a) (zeta2 s t (a + y)) := by
    refine h2.prod_fiberwise fun p => ?_
    have := ((sumg (s + p.1) (t + p.2) (by omega) (by omega) a ha).hasSum).mul_left
      (((s + p.1 - 1).choose p.1 : ℝ) * ((t + p.2 - 1).choose p.2 : ℝ) * (-y) ^ (p.1 + p.2))
    refine this.congr_fun fun n => ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, K, P, R, g, I, mul_sum]
    exact sum_congr rfl fun m _ => by rw [pow_add (-y)]; ring
  have h4 := (HasAntidiagonal.sigmaAntidiagonalEquivProd : _ ≃ ℕ × ℕ).hasSum_iff.2 h3
  have h5 := h4.sigma fun k => hasSum_fintype _
  refine h5.congr_fun fun k => ?_
  rw [mul_sum, ← sum_coe_sort (antidiagonal k)]
  refine sum_congr rfl fun p _ => ?_
  have hp := HasAntidiagonal.mem_antidiagonal.1 p.2
  simp only [Function.comp, HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [hp]; ring

end DDE376096

open DDE376096 in
theorem OMA.solution : type_of% @OMA.S_mo_376096_c2.main := by
  refine ⟨⟨sumg, solves⟩, fun s hs a ha => ?_, fun f hf s t hs ht k => iter f hf s t hs ht k, taylor⟩
  have := solves s s hs hs a ha
  exact this.congr_deriv (by ring)
