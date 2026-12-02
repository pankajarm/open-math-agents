import OMAStatements.S_mo_439503
import Mathlib

namespace OMA.S_mo_439503

open MeasureTheory

private def gaussToZMod5 : GaussianInt →+* ZMod 5 where
  toFun z := (z.re : ZMod 5) - 2 * (z.im : ZMod 5)
  map_one' := by simp
  map_mul' x y := by
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by
      change x.re * y.re + (-1) * x.im * y.im = _
      ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := rfl
    rw [hre, him]
    push_cast
    have h4 : (4 : ZMod 5) = -1 := by decide
    calc ((x.re : ZMod 5) * y.re - x.im * y.im) - 2 * (x.re * y.im + x.im * y.re)
        = (x.re - 2 * x.im) * (y.re - 2 * y.im) - (4 + 1) * (x.im * y.im) := by ring
      _ = (x.re - 2 * x.im) * (y.re - 2 * y.im) := by rw [h4]; ring
  map_zero' := by simp
  map_add' x y := by
    have hre : (x + y).re = x.re + y.re := rfl
    have him : (x + y).im = x.im + y.im := rfl
    rw [hre, him]
    push_cast
    ring

private def toFirstQuad (z : GaussianInt) : ZPoint :=
  if 0 ≤ z.re ∧ 0 ≤ z.im then (z.re, z.im)
  else if z.re < 0 ∧ 0 ≤ z.im then (z.im, -z.re)
  else if z.re < 0 ∧ z.im < 0 then (-z.re, -z.im)
  else (-z.im, z.re)

private lemma toFirstQuad_nonneg (z : GaussianInt) :
    0 ≤ (toFirstQuad z).1 ∧ 0 ≤ (toFirstQuad z).2 := by
  unfold toFirstQuad
  split_ifs <;> omega

private lemma toFirstQuad_sq_sum (z : GaussianInt) :
    (toFirstQuad z).1 ^ 2 + (toFirstQuad z).2 ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  unfold toFirstQuad
  split_ifs <;> ring

private lemma toFirstQuad_assoc (z : GaussianInt) :
    ∃ u : GaussianInt, (u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩) ∧
      (⟨(toFirstQuad z).1, (toFirstQuad z).2⟩ : GaussianInt) = u * z := by
  unfold toFirstQuad
  split_ifs
  · exact ⟨1, Or.inl rfl, by ext <;> simp⟩
  · refine ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    ext
    · change z.im = 0 * z.re + (-1) * (-1) * z.im; ring
    · change -z.re = 0 * z.im + (-1) * z.re; ring
  · refine ⟨-1, Or.inr (Or.inl rfl), ?_⟩
    ext <;> simp
  · refine ⟨⟨0, 1⟩, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    ext
    · change -z.im = 0 * z.re + (-1) * 1 * z.im; ring
    · change z.re = 0 * z.im + 1 * z.re; ring

private lemma norm_pow_five (k j : ℕ) (hj : j ≤ k) :
    let w : GaussianInt := (⟨2, 1⟩ : GaussianInt) ^ j * (⟨2, -1⟩ : GaussianInt) ^ (k - j)
    w.re ^ 2 + w.im ^ 2 = (5 : ℤ) ^ k := by
  intro w
  have hmul : ∀ a b : GaussianInt,
      (a * b).re ^ 2 + (a * b).im ^ 2 = (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by
    intro a b
    have hre : (a * b).re = a.re * b.re - a.im * b.im := by
      change a.re * b.re + (-1) * a.im * b.im = _; ring
    have him : (a * b).im = a.re * b.im + a.im * b.re := rfl
    rw [hre, him]; ring
  have hpow : ∀ (a : GaussianInt) (n : ℕ),
      (a ^ n).re ^ 2 + (a ^ n).im ^ 2 = (a.re ^ 2 + a.im ^ 2) ^ n := by
    intro a n
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ a m, hmul, ih]; ring
  dsimp only [w]
  rw [hmul, hpow, hpow]
  have h1 : ((⟨2, 1⟩ : GaussianInt).re ^ 2 + (⟨2, 1⟩ : GaussianInt).im ^ 2) = 5 := by norm_num
  have h2 : ((⟨2, -1⟩ : GaussianInt).re ^ 2 + (⟨2, -1⟩ : GaussianInt).im ^ 2) = 5 := by norm_num
  rw [h1, h2, ← pow_add, Nat.add_sub_of_le hj]

private lemma zmod5_four_pow (d : ℕ) : (4 : ZMod 5) ^ d = 1 ∨ (4 : ZMod 5) ^ d = 4 := by
  induction d with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h
    · right; rw [h]; decide
    · left; rw [h]; decide

private lemma card_shell_five_pow (k : ℕ) :
    k + 1 ≤ (shell (1, 0) (0, 1) (5 ^ k)).card := by
  let gen : Fin (k + 1) → ZPoint := fun j =>
    toFirstQuad ((⟨2, 1⟩ : GaussianInt) ^ j.val * (⟨2, -1⟩ : GaussianInt) ^ (k - j.val))
  have hmem : ∀ j : Fin (k + 1), gen j ∈ shell (1, 0) (0, 1) (5 ^ k) := by
    intro j
    have hnn : 0 ≤ (gen j).1 ∧ 0 ≤ (gen j).2 := toFirstQuad_nonneg _
    have hsq := (toFirstQuad_sq_sum _).trans (norm_pow_five k j.val (Nat.lt_succ_iff.1 j.isLt))
    have hsq' : (gen j).1 ^ 2 + (gen j).2 ^ 2 = ((5 ^ k : ℕ) : ℤ) := by
      simpa [gen] using hsq
    have hle1 : (gen j).1 ≤ ((5 ^ k : ℕ) : ℤ) + 1 := by nlinarith
    have hle2 : (gen j).2 ≤ ((5 ^ k : ℕ) : ℤ) + 1 := by nlinarith
    simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, hle1⟩, ⟨by omega, hle2⟩⟩, hsq', ?_⟩
    refine ⟨((gen j).1 : ℝ), ((gen j).2 : ℝ), Int.cast_nonneg hnn.1, Int.cast_nonneg hnn.2, ?_, ?_⟩
    · simp [loc]
    · simp [loc]
  have hinj : Function.Injective gen := by
    intro j1 j2 hEq
    by_contra hne
    have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hcontra : ∀ a b : Fin (k + 1), gen a = gen b → a.val < b.val → False := by
      intro a b hEq' hlt
      let w1 : GaussianInt := (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, -1⟩ : GaussianInt) ^ (k - a.val)
      let w2 : GaussianInt := (⟨2, 1⟩ : GaussianInt) ^ b.val * (⟨2, -1⟩ : GaussianInt) ^ (k - b.val)
      obtain ⟨u1, hu1, hw1⟩ := toFirstQuad_assoc w1
      obtain ⟨u2, hu2, hw2⟩ := toFirstQuad_assoc w2
      have hprod_eq : u1 * w1 = u2 * w2 := by
        have : (⟨(gen a).1, (gen a).2⟩ : GaussianInt) = ⟨(gen b).1, (gen b).2⟩ := by rw [hEq']
        rw [← hw1, ← hw2]
        exact this
      have h21_ne : (⟨2, 1⟩ : GaussianInt) ≠ 0 := by
        intro h; have := congrArg Zsqrtd.re h; simp at this
      have h2m1_ne : (⟨2, -1⟩ : GaussianInt) ≠ 0 := by
        intro h; have := congrArg Zsqrtd.re h; simp at this
      set d : ℕ := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hb_eq : b.val = a.val + d := by omega
      have hk1_eq : k - a.val = (k - b.val) + d := by omega
      have hcancel : u1 * (⟨2, -1⟩ : GaussianInt) ^ d = u2 * (⟨2, 1⟩ : GaussianInt) ^ d := by
        have hfac : (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, -1⟩ : GaussianInt) ^ (k - b.val) *
            (u1 * (⟨2, -1⟩ : GaussianInt) ^ d) =
            (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, -1⟩ : GaussianInt) ^ (k - b.val) *
            (u2 * (⟨2, 1⟩ : GaussianInt) ^ d) := by
          have hL : u1 * w1 = (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, -1⟩ : GaussianInt) ^ (k - b.val) *
              (u1 * (⟨2, -1⟩ : GaussianInt) ^ d) := by
            dsimp only [w1]; rw [hk1_eq, pow_add]; ring
          have hR : u2 * w2 = (⟨2, 1⟩ : GaussianInt) ^ a.val * (⟨2, -1⟩ : GaussianInt) ^ (k - b.val) *
              (u2 * (⟨2, 1⟩ : GaussianInt) ^ d) := by
            dsimp only [w2]; rw [hb_eq, pow_add]; ring
          rw [← hL, ← hR, hprod_eq]
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h21_ne) (pow_ne_zero _ h2m1_ne)) hfac
      have hmod := congrArg gaussToZMod5 hcancel
      rw [map_mul, map_mul, map_pow, map_pow] at hmod
      have hphi21 : gaussToZMod5 ⟨2, 1⟩ = 0 := by decide
      have hphi2m1 : gaussToZMod5 ⟨2, -1⟩ = 4 := by decide
      rw [hphi21, hphi2m1, zero_pow hd_pos.ne', mul_zero] at hmod
      rcases zmod5_four_pow d with h4d | h4d <;> rw [h4d] at hmod <;>
        rcases hu1 with rfl | rfl | rfl | rfl <;> revert hmod <;> decide
    rcases hlt_or with hlt | hlt
    · exact hcontra j1 j2 hEq hlt
    · exact hcontra j2 j1 hEq.symm hlt
  have hsub : Finset.univ.image gen ⊆ shell (1, 0) (0, 1) (5 ^ k) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨j, _, rfl⟩
    exact hmem j
  calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    _ = (Finset.univ.image gen).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (shell (1, 0) (0, 1) (5 ^ k)).card := Finset.card_le_card hsub

private lemma shellSum_five_pow (k : ℕ) :
    shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) (5 ^ k) =
      -((shell (1, 0) (0, 1) (5 ^ k)).card : ℂ) := by
  unfold shellSum
  have hterm : ∀ z ∈ shell (1, 0) (0, 1) (5 ^ k), phase (1 / 2) (1 / 2) (loc z) = -1 := by
    intro z hz
    have hsq : z.1 ^ 2 + z.2 ^ 2 = ((5 ^ k : ℕ) : ℤ) := by
      simp only [shell, Finset.mem_filter] at hz
      exact hz.2.1
    have hodd_pow : Odd (5 ^ k) := Odd.pow (by decide)
    have hodd_sum : Odd (z.1 + z.2) := by
      rcases hodd_pow with ⟨m, hm⟩
      have hsq' : z.1 ^ 2 + z.2 ^ 2 = 2 * (m : ℤ) + 1 := by
        exact_mod_cast hsq.trans (by exact_mod_cast hm)
      rcases Int.even_or_odd (z.1 + z.2) with ⟨t, ht⟩ | hodd
      · exfalso
        have hpar : 2 * (2 * t ^ 2 - z.1 * z.2) = 2 * (m : ℤ) + 1 := by
          have : z.1 ^ 2 + z.2 ^ 2 = (z.1 + z.2) ^ 2 - 2 * z.1 * z.2 := by ring
          rw [ht] at this
          linarith
        omega
      · exact hodd
    rcases hodd_sum with ⟨m, hm⟩
    unfold phase loc
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ) * (z.1 : ℂ) +
        ((1 / 2 : ℝ) : ℂ) * (z.2 : ℂ)) =
        (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hmC : (z.1 : ℂ) + (z.2 : ℂ) = 2 * (m : ℂ) + 1 := by exact_mod_cast hm
      push_cast
      calc 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 * (z.1 : ℂ) + 1 / 2 * (z.2 : ℂ))
          = (Real.pi : ℂ) * Complex.I * ((z.1 : ℂ) + (z.2 : ℂ)) := by ring
        _ = (Real.pi : ℂ) * Complex.I * (2 * (m : ℂ) + 1) := by rw [hmC]
        _ = (Real.pi : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((1 / 2 : ℝ) : ℂ) * (z.1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * (z.2 : ℂ))) = -1
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma regionIntegral_diff_bound (s1 s2 : ℝ) (h1 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    ‖regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2 -
      regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1‖ ≤ Real.pi * (s2 - s1) := by
  let C : Set E := cone (1, 0) (0, 1)
  let B1 : Set E := Metric.closedBall 0 (Real.sqrt s1)
  let B2 : Set E := Metric.closedBall 0 (Real.sqrt s2)
  have hB12 : B1 ⊆ B2 := Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt h12)
  have hC_meas : MeasurableSet C := by
    have hCeq : C = {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
      ext x
      simp only [C, cone, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, ha, hb, h0, h1⟩
        simp at h0 h1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩
        exact ⟨x 0, x 1, h0, h1, by simp, by simp⟩
    rw [hCeq]
    exact (measurableSet_le measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable).inter
      (measurableSet_le measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable)
  have hphase_norm : ∀ x : E, ‖phase (1 / 2) (1 / 2) x‖ = 1 := fun x => by
    unfold phase
    have harg : (2 : ℂ) * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ) * (x 0 : ℝ) + ((1 / 2 : ℝ) : ℂ) * (x 1 : ℝ)) =
        ((2 * Real.pi * ((1 / 2) * x 0 + (1 / 2) * x 1) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hphase_cont : Continuous (phase (1 / 2) (1 / 2)) := by
    unfold phase
    fun_prop
  have hint_ball : ∀ r : ℝ, IntegrableOn (phase (1 / 2) (1 / 2)) (C ∩ Metric.closedBall 0 r) volume := by
    intro r
    exact IntegrableOn.mono_set
      (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : E) r) hphase_cont.continuousOn)
      Set.inter_subset_right
  have hdiff_set : C ∩ B2 = (C ∩ B1) ∪ (C ∩ (B2 \ B1)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxC, hx2⟩
      by_cases hx1 : x ∈ B1
      · exact Or.inl ⟨hxC, hx1⟩
      · exact Or.inr ⟨hxC, hx2, hx1⟩
    · rintro (⟨hxC, hx1⟩ | ⟨hxC, hx2, _⟩)
      · exact ⟨hxC, hB12 hx1⟩
      · exact ⟨hxC, hx2⟩
  have hdisj : Disjoint (C ∩ B1) (C ∩ (B2 \ B1)) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx1⟩ ⟨_, _, hnx1⟩
    exact hnx1 hx1
  have hsplit : regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2 =
      regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1 +
      ∫ x in C ∩ (B2 \ B1), phase (1 / 2) (1 / 2) x := by
    unfold regionIntegral
    change ∫ x in C ∩ B2, phase (1 / 2) (1 / 2) x = _
    rw [hdiff_set, setIntegral_union hdisj (hC_meas.inter (measurableSet_closedBall.diff measurableSet_closedBall))
      (hint_ball (Real.sqrt s1))
      ((hint_ball (Real.sqrt s2)).mono_set (fun x hx => ⟨hx.1, hx.2.1⟩))]
  rw [hsplit, add_sub_cancel_left]
  calc ‖∫ x in C ∩ (B2 \ B1), phase (1 / 2) (1 / 2) x‖
      ≤ ∫ x in C ∩ (B2 \ B1), ‖phase (1 / 2) (1 / 2) x‖ := norm_integral_le_integral_norm _
    _ = (volume (C ∩ (B2 \ B1))).toReal := by
        simp_rw [hphase_norm]
        simp [Measure.real_def]
    _ ≤ (volume (B2 \ B1)).toReal := by
        apply ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top).ne
        exact measure_mono Set.inter_subset_right
    _ = Real.pi * (s2 - s1) := by
        rw [measure_sdiff hB12 measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
        rw [ENNReal.toReal_sub_of_le (measure_mono hB12) measure_closedBall_lt_top.ne]
        have hvol : ∀ s : ℝ, 0 ≤ s → (volume (Metric.closedBall (0 : E) (Real.sqrt s))).toReal = Real.pi * s := by
          intro s hs
          rw [EuclideanSpace.volume_closedBall]
          have h11 : (1 : ℝ) + 1 = 2 := by norm_num
          simp [Real.sq_sqrt hs, Real.sq_sqrt Real.pi_pos.le, h11,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
        rw [hvol s2 (le_trans h1 h12), hvol s1 h1]
        ring

private theorem main_disproof : ¬ (∀ (u v : ZPoint), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ a b : ℝ, (∀ k : ℤ, a ≠ k) → (∀ k : ℤ, b ≠ k) →
    ∃ K : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖(∑ m ∈ Finset.range (⌊s⌋₊ + 1), shellSum u v a b m) - regionIntegral u v a b s‖ ≤ K) := by
  intro hall
  have hdet : (1 : ℤ) * 1 - 0 * 0 ≠ 0 := by norm_num
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := by
    intro k hk
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2Z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  obtain ⟨K, hK⟩ := hall (1, 0) (0, 1) hdet (1 / 2) (1 / 2) hhalf hhalf
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * K + Real.pi + 2)
  let N : ℕ := 5 ^ (k + 1)
  have hN_ge : 5 ≤ N := by
    have : 5 ^ 1 ≤ 5 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [N] using this
  let s2 : ℝ := (N : ℝ)
  let s1 : ℝ := (N : ℝ) - 1 / 2
  have hs1_nn : 0 ≤ s1 := by
    have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    dsimp only [s1]; linarith
  have hs2_nn : 0 ≤ s2 := by positivity
  have hfl2 : ⌊s2⌋₊ = N := Nat.floor_natCast N
  have hfl1 : ⌊s1⌋₊ = N - 1 := by
    apply (Nat.floor_eq_iff hs1_nn).2
    have h1N : 1 ≤ N := by omega
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using (Nat.cast_sub h1N : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - ((1 : ℕ) : ℝ))
    rw [hcast]
    dsimp only [s1]
    constructor <;> linarith
  have hsum_diff : (∑ m ∈ Finset.range (⌊s2⌋₊ + 1), shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m) -
      (∑ m ∈ Finset.range (⌊s1⌋₊ + 1), shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m) =
      shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) N := by
    rw [hfl2, hfl1, show N - 1 + 1 = N by omega, Finset.sum_range_succ, add_sub_cancel_left]
  have hnorm_shell : (k + 2 : ℝ) ≤ ‖shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) N‖ := by
    dsimp only [N]
    rw [shellSum_five_pow (k + 1), norm_neg, Complex.norm_natCast]
    have hcard := card_shell_five_pow (k + 1)
    exact_mod_cast hcard
  have hbound1 := hK s1 hs1_nn
  have hbound2 := hK s2 hs2_nn
  have hint_diff := regionIntegral_diff_bound s1 s2 hs1_nn (by dsimp only [s1, s2]; linarith)
  have htri : ‖shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) N‖ ≤ 2 * K + Real.pi * (s2 - s1) := by
    set S2 := ∑ m ∈ Finset.range (⌊s2⌋₊ + 1), shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m
    set S1 := ∑ m ∈ Finset.range (⌊s1⌋₊ + 1), shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) m
    set I2 := regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s2
    set I1 := regionIntegral (1, 0) (0, 1) (1 / 2) (1 / 2) s1
    have hident : shellSum (1, 0) (0, 1) (1 / 2) (1 / 2) N = (S2 - I2) - (S1 - I1) + (I2 - I1) := by
      rw [← hsum_diff]; ring
    rw [hident]
    have h1 := norm_add_le ((S2 - I2) - (S1 - I1)) (I2 - I1)
    have h2 := norm_sub_le (S2 - I2) (S1 - I1)
    linarith
  have hs21 : s2 - s1 = 1 / 2 := by dsimp only [s1, s2]; ring
  rw [hs21] at htri
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  linarith

end OMA.S_mo_439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := OMA.S_mo_439503.main_disproof
