import OMAStatements.S_mo_251256_c2
import Mathlib

namespace P251256
open OMA.S_mo_251256_c2

variable {j : ℕ}

lemma flip_flip (i : Idx j) : swapEnd (swapEnd i) = i := by
  obtain ⟨n, w, c, b⟩ := i; simp [swapEnd]

def flipE (j : ℕ) : Idx j ≃ Idx j := ⟨swapEnd, swapEnd, flip_flip, flip_flip⟩

lemma lam_flip (i : Idx j) : lam (swapEnd i) = lam i := rfl

lemma lam_pos (i : Idx j) : 0 < lam i := by unfold lam; positivity

noncomputable def base (n : ℕ) (w : Fin n → Bool) : ℝ := ∑ m : Fin n, if w m then 2 / 3 ^ (m.1 + 1) else 0

lemma pt_mk (n : ℕ) (w : Fin n → Bool) (c : Fin ((n + j).choose j)) (b : Bool) :
    pt (⟨n, w, c, b⟩ : Idx j) = base n w + 1 / 3 ^ (n + 1) + if b then 1 / 3 ^ (n + 1) else 0 := rfl

lemma swap_mk (n : ℕ) (w : Fin n → Bool) (c : Fin ((n + j).choose j)) (b : Bool) :
    swapEnd (⟨n, w, c, b⟩ : Idx j) = ⟨n, w, c, !b⟩ := rfl

lemma pt_diff (i : Idx j) : lam i * |pt (swapEnd i) - pt i| = 1 := by
  obtain ⟨n, w, c, b⟩ := i
  have h3 : (0 : ℝ) < 3 ^ (n + 1) := by positivity
  cases b
  · have : pt (swapEnd (⟨n, w, c, false⟩ : Idx j)) - pt (⟨n, w, c, false⟩ : Idx j) = 1 / 3 ^ (n + 1) := by
      rw [swap_mk, pt_mk, pt_mk]
      simp
    rw [this, abs_of_pos (by positivity)]
    simp only [lam]
    field_simp
  · have : pt (swapEnd (⟨n, w, c, true⟩ : Idx j)) - pt (⟨n, w, c, true⟩ : Idx j) = -(1 / 3 ^ (n + 1)) := by
      rw [swap_mk, pt_mk, pt_mk]
      simp
    rw [this, abs_neg, abs_of_pos (by positivity)]
    simp only [lam]
    field_simp

lemma comm_bound {f : ℝ → ℂ} {K : NNReal} (hf : LipschitzWith K f) (v : Idx j → ℂ) (i : Idx j) :
    ‖dirac (act f v) i - act f (dirac v) i‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖v (swapEnd i)‖ ^ 2 := by
  have e : dirac (act f v) i - act f (dirac v) i =
      (lam i : ℂ) * (f (pt (swapEnd i)) - f (pt i)) * v (swapEnd i) := by
    simp only [dirac, act]; ring
  have h1 := hf.dist_le_mul (pt (swapEnd i)) (pt i)
  rw [dist_eq_norm, Real.dist_eq] at h1
  rw [e, ← mul_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lam_pos i).le]
  refine pow_le_pow_left₀ (by have := lam_pos i; positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) 2
  calc lam i * ‖f (pt (swapEnd i)) - f (pt i)‖ ≤ lam i * (K * |pt (swapEnd i) - pt i|) :=
        mul_le_mul_of_nonneg_left h1 (lam_pos i).le
    _ = K * (lam i * |pt (swapEnd i) - pt i|) := by ring
    _ = K := by rw [pt_diff, mul_one]

lemma fin_le (R : ℝ) : {i : Idx j | lam i ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 3)
  refine Set.Finite.subset (s := ⋃ n ∈ Finset.range N, Set.range fun y => (⟨n, y⟩ : Idx j))
    (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => Set.finite_range _) ?_
  rintro ⟨n, y⟩ h
  simp only [Set.mem_iUnion]
  refine ⟨n, ?_, y, rfl⟩
  rw [Finset.mem_range]
  by_contra hn
  have h2 : (3 : ℝ) ^ N ≤ 3 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (3 : ℝ) ^ (n + 1) ≤ R := h
  linarith

lemma two_x (s : ℂ) : 2 * (3 : ℂ) ^ (-s) = Complex.exp (Real.log 2 - s * Real.log 3) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.cpow_def_of_ne_zero (by norm_num)]
  congr 1
  · rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  · congr 1
    have : Complex.log 3 = (Real.log 3 : ℂ) := by
      rw [Complex.ofReal_log (by norm_num)]; norm_num
    rw [this]; ring

lemma lam_cpow (s : ℂ) (i : Idx j) : (lam i : ℂ) ^ (-s) = ((3 : ℂ) ^ (-s)) ^ (i.1 + 1) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (lam_pos i).ne'),
    Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.exp_nat_mul, ← Complex.ofReal_log (lam_pos i).le]
  have : Complex.log 3 = (Real.log 3 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; norm_num
  rw [this]
  unfold lam
  rw [Real.log_pow]
  congr 1
  push_cast
  ring

lemma log3 : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma norm_lt {s : ℂ} (hs : Real.log 2 / Real.log 3 < s.re) : ‖2 * (3 : ℂ) ^ (-s)‖ < 1 := by
  rw [two_x, Complex.norm_exp, Real.exp_lt_one_iff]
  rw [div_lt_iff₀ log3] at hs
  rw [Complex.sub_re, Complex.re_mul_ofReal, Complex.ofReal_re]
  linarith

lemma card_fib (n : ℕ) : Fintype.card ((Fin n → Bool) × Fin ((n + j).choose j) × Bool) =
    2 ^ n * ((n + j).choose j * 2) := by
  simp

lemma trace {s : ℂ} (hs : Real.log 2 / Real.log 3 < s.re) :
    HasSum (fun i : Idx j => (lam i : ℂ) ^ (-s)) (zeta j s) := by
  set x := (3 : ℂ) ^ (-s) with hx
  have hr := norm_lt hs
  rw [← hx] at hr
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one j hr).mul_left (2 * x)
  have hval : 2 * x * (1 / (1 - 2 * x) ^ (j + 1)) = zeta j s := by
    unfold zeta; rw [← hx]; ring
  rw [hval] at h1
  refine HasSum.sigma_of_hasSum h1 (fun n => ?_) ?_
  · have h2 := hasSum_fintype (fun c : (Fin n → Bool) × Fin ((n + j).choose j) × Bool =>
      (lam (⟨n, c⟩ : Idx j) : ℂ) ^ (-s))
    convert h2 using 1
    simp only [lam_cpow, ← hx]
    rw [Finset.sum_const, Finset.card_univ, card_fib, nsmul_eq_mul]
    push_cast
    ring
  · apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    have hr' : ‖‖2 * x‖‖ < 1 := by rwa [norm_norm]
    have h3 := ((hasSum_choose_mul_geometric_of_norm_lt_one j hr').mul_left ‖2 * x‖).summable
    refine h3.congr fun n => ?_
    rw [tsum_fintype]
    simp only [lam_cpow, ← hx, norm_pow]
    rw [Finset.sum_const, Finset.card_univ, card_fib, nsmul_eq_mul, norm_mul]
    push_cast
    simp
    ring

lemma an (s : ℂ) : AnalyticAt ℂ (fun s : ℂ => 2 * (3 : ℂ) ^ (-s)) s := by
  simp_rw [two_x]; fun_prop

lemma eq_one_iff (s : ℂ) : 1 - 2 * (3 : ℂ) ^ (-s) = 0 ↔ ∃ k : ℤ, s = pole k := by
  have h3 : (Real.log 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 log3.ne'
  rw [sub_eq_zero, eq_comm, two_x, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    unfold pole
    rw [eq_div_iff h3]
    push_cast
    linear_combination -hk
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    unfold pole
    rw [div_mul_cancel₀ _ h3]
    push_cast
    ring

lemma ord {s : ℂ} (h : 1 - 2 * (3 : ℂ) ^ (-s) = 0) :
    meromorphicOrderAt (zeta j) s = ((-(j + 1 : ℤ) : ℤ) : WithTop ℤ) := by
  have h3 : (Real.log 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 log3.ne'
  have hd : AnalyticAt ℂ (fun s : ℂ => 1 - 2 * (3 : ℂ) ^ (-s)) s := analyticAt_const.sub (an s)
  have hder : deriv (fun s : ℂ => 1 - 2 * (3 : ℂ) ^ (-s)) s ≠ 0 := by
    have h1 : HasDerivAt (fun s : ℂ => 1 - 2 * (3 : ℂ) ^ (-s))
        (-(Complex.exp (Real.log 2 - s * Real.log 3) * (-(1 * (Real.log 3 : ℂ))))) s := by
      simp_rw [two_x]
      exact (((hasDerivAt_id s).mul_const _).const_sub _).cexp.const_sub _
    rw [h1.deriv, ← two_x, ← sub_eq_zero.1 h]
    simpa using h3
  have ho := hd.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h hder
  have hm : meromorphicOrderAt (fun s : ℂ => 1 - 2 * (3 : ℂ) ^ (-s)) s = ((1 : ℤ) : WithTop ℤ) := by
    rw [hd.meromorphicOrderAt_eq, ho]; rfl
  obtain ⟨g, hg, hg0, hge⟩ := (meromorphicOrderAt_eq_int_iff hd.meromorphicAt).1 hm
  have hmer : MeromorphicAt (zeta j) s :=
    (an s).meromorphicAt.div (hd.meromorphicAt.pow _)
  rw [meromorphicOrderAt_eq_int_iff hmer]
  refine ⟨fun z => 2 * (3 : ℂ) ^ (-z) / g z ^ (j + 1), (an s).div (hg.pow _) (pow_ne_zero _ hg0), ?_, ?_⟩
  · change 2 * (3 : ℂ) ^ (-s) / g s ^ (j + 1) ≠ 0
    rw [← sub_eq_zero.1 h]
    exact div_ne_zero one_ne_zero (pow_ne_zero _ hg0)
  · filter_upwards [hge, self_mem_nhdsWithin] with z hz hne
    have hzs : z - s ≠ 0 := sub_ne_zero.2 hne
    unfold zeta
    rw [hz, zpow_one, smul_eq_mul, smul_eq_mul, mul_pow, zpow_neg]
    have : (z - s) ^ ((j : ℤ) + 1) = (z - s) ^ (j + 1) := by norm_cast
    rw [this, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((z - s) ^ (j + 1)), mul_comm]

end P251256

theorem OMA.solution : type_of% @OMA.S_mo_251256_c2.main := by
  intro j
  refine ⟨⟨?_, ?_, P251256.fin_le⟩, ?_, fun s hs => P251256.trace hs, ?_, ?_⟩
  · intro u v
    rw [← (P251256.flipE j).tsum_eq]
    refine tsum_congr fun i => ?_
    change star ((OMA.S_mo_251256_c2.lam i : ℂ) * u (OMA.S_mo_251256_c2.swapEnd (OMA.S_mo_251256_c2.swapEnd i))) *
      v (OMA.S_mo_251256_c2.swapEnd i) = star (u i) * ((OMA.S_mo_251256_c2.lam i : ℂ) * v (OMA.S_mo_251256_c2.swapEnd i))
    rw [P251256.flip_flip, star_mul]
    have : star (OMA.S_mo_251256_c2.lam i : ℂ) = OMA.S_mo_251256_c2.lam i := Complex.conj_ofReal _
    rw [this]; ring
  · intro v i
    simp only [OMA.S_mo_251256_c2.dirac, P251256.flip_flip, P251256.lam_flip]
    ring
  · intro f K hf v hv
    have h1 : Summable fun i => (K : ℝ) ^ 2 * ‖v (OMA.S_mo_251256_c2.swapEnd i)‖ ^ 2 :=
      (((P251256.flipE j).summable_iff (f := fun i => ‖v i‖ ^ 2)).2 hv).mul_left _
    have h2 := Summable.of_nonneg_of_le (fun i => by positivity) (P251256.comm_bound hf v) h1
    refine ⟨h2, (h2.tsum_le_tsum (P251256.comm_bound hf v) h1).trans ?_⟩
    rw [tsum_mul_left]
    exact (congrArg _ ((P251256.flipE j).tsum_eq fun i => ‖v i‖ ^ 2)).le
  · intro s
    have hd : AnalyticAt ℂ (fun s : ℂ => 1 - 2 * (3 : ℂ) ^ (-s)) s := analyticAt_const.sub (P251256.an s)
    refine ⟨(P251256.an s).meromorphicAt.div (hd.meromorphicAt.pow _), ?_, ?_⟩
    · intro h
      exact P251256.ord ((P251256.eq_one_iff s).2 h)
    · intro h
      exact (P251256.an s).div (hd.pow _) (pow_ne_zero _ fun h0 => h ((P251256.eq_one_iff s).1 h0))
  · intro k hk
    have : OMA.S_mo_251256_c2.pole k = ((Real.log 2 / Real.log 3 : ℝ) : ℂ) +
        ((2 * Real.pi * k / Real.log 3 : ℝ) : ℂ) * Complex.I := by
      unfold OMA.S_mo_251256_c2.pole
      push_cast
      ring
    rw [this]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
    have h3 := P251256.log3
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    have := Real.pi_pos
    simp only [zero_add, mul_one, mul_zero, add_zero]
    positivity
