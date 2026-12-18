import OMAStatements.S_mo_407342

open OMA.S_mo_407342
open scoped BigOperators

namespace OMA_mo_407342

/-! ### Part 1: Exact reduction of two balls to a complete Hartogs domain -/

private lemma exp_neg_two_ballPotential (a : ℂ) (r : ℝ) (z₁ : ℂ)
    (h : Complex.normSq (z₁ - a) < r ^ 2) :
    Real.exp (-2 * ballPotential a r z₁) = r ^ 2 - Complex.normSq (z₁ - a) := by
  unfold ballPotential
  have hpos : 0 < r ^ 2 - Complex.normSq (z₁ - a) := sub_pos.mpr h
  have hmul : -2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2 - Complex.normSq (z₁ - a))) =
      Real.log (r ^ 2 - Complex.normSq (z₁ - a)) := by ring
  rw [hmul, Real.exp_log hpos]

private lemma distSqCn_zero_second {m : ℕ} (z : ℂ × (Fin m → ℂ)) (a : ℂ) :
    distSqCn z (a, fun _ => 0) = Complex.normSq (z.1 - a) + normSqVec z.2 := by
  simp [distSqCn, normSqVec]

private lemma normSqVec_nonneg {m : ℕ} (z' : Fin m → ℂ) : 0 ≤ normSqVec z' :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma part1 (m : ℕ) (a₁ a₂ : ℂ) (r₁ r₂ : ℝ) :
    twoBallsUnion m a₁ r₁ a₂ r₂ =
      hartogsDomain m (openDisc a₁ r₁ ∪ openDisc a₂ r₂) (twoBallsPotential a₁ r₁ a₂ r₂) := by
  ext z
  simp only [twoBallsUnion, hartogsDomain, openBallCn, openDisc, Set.mem_union, Set.mem_setOf_eq,
    distSqCn_zero_second, twoBallsPotential]
  have hnn := normSqVec_nonneg z.2
  by_cases h1 : Complex.normSq (z.1 - a₁) < r₁ ^ 2
  · by_cases h2 : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · rw [if_pos h1, if_pos h2]
      have he1 := exp_neg_two_ballPotential a₁ r₁ z.1 h1
      have he2 := exp_neg_two_ballPotential a₂ r₂ z.1 h2
      have hmax : Real.exp (-2 * min (ballPotential a₁ r₁ z.1) (ballPotential a₂ r₂ z.1)) =
          max (r₁ ^ 2 - Complex.normSq (z.1 - a₁)) (r₂ ^ 2 - Complex.normSq (z.1 - a₂)) := by
        rcases le_total (ballPotential a₁ r₁ z.1) (ballPotential a₂ r₂ z.1) with hle | hle
        · rw [min_eq_left hle, he1, max_eq_left]
          rw [← he1, ← he2]
          exact Real.exp_le_exp.mpr (by linarith)
        · rw [min_eq_right hle, he2, max_eq_right]
          rw [← he1, ← he2]
          exact Real.exp_le_exp.mpr (by linarith)
      rw [hmax]
      constructor
      · intro h
        refine ⟨Or.inl h1, ?_⟩
        rcases h with h | h
        · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
        · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · rintro ⟨_, h⟩
        rcases lt_max_iff.mp h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    · rw [if_pos h1, if_neg h2, exp_neg_two_ballPotential a₁ r₁ z.1 h1]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h1, by linarith⟩
        · linarith
      · rintro ⟨_, h⟩
        exact Or.inl (by linarith)
  · by_cases h2 : Complex.normSq (z.1 - a₂) < r₂ ^ 2
    · rw [if_neg h1, exp_neg_two_ballPotential a₂ r₂ z.1 h2]
      constructor
      · rintro (h | h)
        · linarith
        · exact ⟨Or.inr h2, by linarith⟩
      · rintro ⟨_, h⟩
        exact Or.inr (by linarith)
    · constructor
      · rintro (h | h) <;> linarith
      · rintro ⟨h | h, _⟩
        · exact absurd h h1
        · exact absurd h h2

/-! ### Part 2 & Part 5 Helper: Mean-value / Cauchy-Schwarz on `(d + 1)`-th roots of unity -/

private noncomputable def rootOfUnity (N : ℕ) (j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

private lemma normSq_rootOfUnity (N : ℕ) (j : ℕ) :
    Complex.normSq (rootOfUnity N j) = 1 := by
  unfold rootOfUnity
  have h : (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

private lemma rootOfUnity_pow (N j k : ℕ) :
    rootOfUnity N j ^ k = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (j : ℂ)) / (N : ℂ)) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1; ring

private lemma sum_rootOfUnity_pow (d k : ℕ) (hk0 : 0 < k) (hkd : k ≤ d) :
    ∑ j : Fin (d + 1), rootOfUnity (d + 1) (j : ℕ) ^ k = 0 := by
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d + 1 : ℕ) : ℂ))
  have hterm : ∀ j : Fin (d + 1), rootOfUnity (d + 1) (j : ℕ) ^ k = r ^ (j : ℕ) := by
    intro j
    rw [rootOfUnity_pow, ← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j)]
  have hr_ne : r ≠ 1 := by
    intro h
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / ((d + 1 : ℕ) : ℝ)
    have hre : r.re = Real.cos θ := by
      dsimp only [r, θ]
      have h1 : (2 * Real.pi * Complex.I * (k : ℂ) / ((d + 1 : ℕ) : ℂ)) =
          ((2 * Real.pi * (k : ℝ) / ((d + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_ofReal_mul_I_re]
    have hcos1 : Real.cos θ = 1 := by
      have := congrArg Complex.re h
      rw [hre, Complex.one_re] at this
      exact this
    have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hθ_pos : 0 < θ / 2 := by
      dsimp only [θ]; positivity
    have hθ_lt : θ / 2 < Real.pi := by
      dsimp only [θ]
      have hkd' : (k : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hkd
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hd1]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
      rw [h1, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    nlinarith [sq_pos_of_pos hsin_pos]
  have hr_pow : r ^ (d + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have h1 : ((d + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / ((d + 1 : ℕ) : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      field_simp [hd1]
    rw [h1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom := geom_sum_mul r (d + 1)
  rw [hr_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

private lemma evalPoly_zero {d : ℕ} (c : Fin (d + 1) → ℂ) :
    evalPoly c 0 = c 0 := by
  unfold evalPoly
  rw [Fin.sum_univ_succ]
  simp

private lemma sum_evalPoly_roots {d : ℕ} (c : Fin (d + 1) → ℂ) :
    ∑ j : Fin (d + 1), evalPoly c (rootOfUnity (d + 1) (j : ℕ)) = ((d + 1 : ℕ) : ℂ) * c 0 := by
  unfold evalPoly
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_succ]
  have h0 : ∑ j : Fin (d + 1), c 0 * rootOfUnity (d + 1) (j : ℕ) ^ 0 = ((d + 1 : ℕ) : ℂ) * c 0 := by
    simp
  have hrest : ∑ k : Fin d, ∑ j : Fin (d + 1), c k.succ * rootOfUnity (d + 1) (j : ℕ) ^ (k.succ : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, sum_rootOfUnity_pow d (k.succ : ℕ) (Nat.succ_pos _) (Nat.le_of_lt_succ k.succ.isLt), mul_zero]
  simp only [Fin.val_zero]
  rw [h0, hrest, add_zero]

private lemma sq_sum_le_mul_sum_sq {N : ℕ} (g : Fin N → ℝ) :
    (∑ j : Fin N, g j) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, g j ^ 2 := by
  have hnn : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, (g j - g k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ j : Fin N, ∑ k : Fin N, (g j - g k) ^ 2 =
      2 * (N : ℝ) * (∑ j : Fin N, g j ^ 2) - 2 * (∑ j : Fin N, g j) ^ 2 := by
    have h1 : ∀ j : Fin N, ∑ k : Fin N, (g j - g k) ^ 2 =
        (N : ℝ) * g j ^ 2 - 2 * g j * (∑ k : Fin N, g k) + ∑ k : Fin N, g k ^ 2 := by
      intro j
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma normSq_sum_le {N : ℕ} (f : Fin N → ℂ) :
    Complex.normSq (∑ j : Fin N, f j) ≤ (N : ℝ) * ∑ j : Fin N, Complex.normSq (f j) := by
  have hre : (∑ j : Fin N, (f j).re) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, (f j).re ^ 2 :=
    sq_sum_le_mul_sum_sq (fun j => (f j).re)
  have him : (∑ j : Fin N, (f j).im) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, (f j).im ^ 2 :=
    sq_sum_le_mul_sum_sq (fun j => (f j).im)
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have hsum : ∑ j : Fin N, Complex.normSq (f j) =
      (∑ j : Fin N, (f j).re ^ 2) + (∑ j : Fin N, (f j).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_apply]; ring
  rw [hsum]; nlinarith

private lemma normSq_avg_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (a : ℂ)
    (hsum : ∑ j : Fin N, f j = (N : ℂ) * a) :
    (N : ℝ) * Complex.normSq a ≤ ∑ j : Fin N, Complex.normSq (f j) := by
  have h := normSq_sum_le f
  rw [hsum, Complex.normSq_mul, Complex.normSq_natCast] at h
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  nlinarith

private lemma part2 (m : ℕ) (c : ℂ × (Fin m → ℂ)) (R : ℝ) :
    PolyDiscClosed (openBallCn c R) := by
  intro d c₁ c' hbdry
  have hN : 0 < d + 1 := Nat.succ_pos d
  have hNpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly c₁ 0 - c.1) ≤
      ∑ j : Fin (d + 1), Complex.normSq (evalPoly c₁ (rootOfUnity (d + 1) (j : ℕ)) - c.1) := by
    apply normSq_avg_le hN
    rw [Finset.sum_sub_distrib, sum_evalPoly_roots, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, evalPoly_zero, mul_sub]
  have h2 : ∀ i : Fin m, ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly (c' i) 0 - c.2 i) ≤
      ∑ j : Fin (d + 1), Complex.normSq (evalPoly (c' i) (rootOfUnity (d + 1) (j : ℕ)) - c.2 i) := by
    intro i
    apply normSq_avg_le hN
    rw [Finset.sum_sub_distrib, sum_evalPoly_roots, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, evalPoly_zero, mul_sub]
  have hsum_le : ((d + 1 : ℕ) : ℝ) * distSqCn (evalPolyDisc c₁ c' 0) c ≤
      ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) c := by
    unfold distSqCn normSqVec evalPolyDisc
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
  have hlt : ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) c <
      ((d + 1 : ℕ) : ℝ) * R ^ 2 := by
    have hlt_each : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
        distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) c < R ^ 2 :=
      fun j _ => hbdry (rootOfUnity (d + 1) (j : ℕ)) (normSq_rootOfUnity (d + 1) (j : ℕ))
    have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    calc ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) c
        < ∑ _j : Fin (d + 1), R ^ 2 := Finset.sum_lt_sum_of_nonempty hne hlt_each
      _ = ((d + 1 : ℕ) : ℝ) * R ^ 2 := by simp
  change distSqCn (evalPolyDisc c₁ c' 0) c < R ^ 2
  nlinarith

/-! ### Part 3: Strict enlargement of two overlapping balls via Kontinuitätssatz -/

set_option maxHeartbeats 400000 in
private lemma part3 (m : ℕ) (hm : 0 < m) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : ℝ → Fin m → Fin (d + 1) → ℂ),
      (∀ ζ : ℂ, Complex.normSq ζ ≤ 1 →
        evalPolyDisc c₁ (c' 0) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, Complex.normSq ζ = 1 →
        evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
      evalPolyDisc c₁ (c' 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R := by
  let r : ℝ := min (a / 4) ((R - a) / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hr_le_a : r ≤ a / 4 := min_le_left _ _
  have hr_le_Ra : r ≤ (R - a) / 2 := min_le_right _ _
  have hM_pos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  let eps : ℝ := a * r / (2 * (R ^ 2 - a ^ 2))
  have heps_pos : 0 < eps := div_pos (mul_pos ha hr_pos) (by linarith)
  have heps_lt : eps < 1 / 4 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (R ^ 2 - a ^ 2))]
    nlinarith
  let y : ℝ := Real.sqrt (R ^ 2 - a ^ 2)
  have hy_sq : y ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (le_of_lt hM_pos)
  let i₀ : Fin m := ⟨0, hm⟩
  let c₁ : Fin 3 → ℂ := ![0, (r : ℂ), 0]
  let c' : ℝ → Fin m → Fin 3 → ℂ := fun t i =>
    if i = i₀ then ![(t * y : ℂ), 0, (t * y * eps : ℂ)] else 0
  have heval1 : ∀ ζ : ℂ, evalPoly c₁ ζ = (r : ℂ) * ζ := by
    intro ζ; simp [evalPoly, c₁, Fin.sum_univ_three]
  have heval' : ∀ t ζ, normSqVec (fun i => evalPoly (c' t i) ζ) =
      t ^ 2 * y ^ 2 * Complex.normSq (1 + (eps : ℂ) * ζ ^ 2) := by
    intro t ζ
    unfold normSqVec
    rw [Finset.sum_eq_single i₀]
    · simp only [c', ite_true, evalPoly]
      have hsum : (∑ k : Fin (2 + 1), ![((t * y : ℝ) : ℂ), 0, ((t * y * eps : ℝ) : ℂ)] k * ζ ^ (k : ℕ)) =
          ((t * y : ℝ) : ℂ) * (1 + (eps : ℂ) * ζ ^ 2) := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
          Fin.val_one, Fin.val_two, pow_zero, mul_one, zero_mul, add_zero]
        push_cast; ring
      have hsum' : (∑ k : Fin (2 + 1), ![(t : ℂ) * (y : ℂ), 0, (t : ℂ) * (y : ℂ) * (eps : ℂ)] k * ζ ^ (k : ℕ)) =
          ((t * y : ℝ) : ℂ) * (1 + (eps : ℂ) * ζ ^ 2) := by
        simpa [Complex.ofReal_mul] using hsum
      rw [hsum', Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    · intro i _ hi
      simp [c', hi, evalPoly, Fin.sum_univ_three]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨2, c₁, c', ?_, ?_, ?_⟩
  · -- t = 0, |ζ|^2 ≤ 1
    intro ζ hζ
    right
    simp only [openBallCn, Set.mem_setOf_eq, distSqCn_zero_second, evalPolyDisc, heval1, heval']
    have h0 : (0 : ℝ) ^ 2 * y ^ 2 * Complex.normSq (1 + (eps : ℂ) * ζ ^ 2) = 0 := by ring
    rw [h0, add_zero]
    have hre_sq : ζ.re ^ 2 ≤ 1 := by
      have := Complex.normSq_apply ζ
      nlinarith [sq_nonneg ζ.im]
    have hre_le : |ζ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have hns : Complex.normSq ((r : ℂ) * ζ - (a : ℂ)) = r ^ 2 * Complex.normSq ζ - 2 * a * r * ζ.re + a ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns]
    have hre_ge : -1 ≤ ζ.re := (abs_le.mp hre_le).1
    have h1 : r ^ 2 * Complex.normSq ζ ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) hζ
    have h2 : -2 * a * r * ζ.re ≤ 2 * a * r := by
      have : 0 < 2 * a * r := by positivity
      nlinarith [hre_ge]
    nlinarith [hr_le_Ra, ha, hr_pos]
  · -- 0 ≤ t ≤ 1, |ζ|^2 = 1
    intro t ht0 ht1 ζ hζ
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith
    have hre_im : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.normSq_apply ζ; linarith
    have hre_le : |ζ.re| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ζ.im]
    have hns_eps : Complex.normSq (1 + (eps : ℂ) * ζ ^ 2) = (1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2 := by
      have h1 : (1 + (eps : ℂ) * ζ ^ 2).re = 1 + eps * (ζ.re ^ 2 - ζ.im ^ 2) := by
        simp [sq]
      have h2 : (1 + (eps : ℂ) * ζ ^ 2).im = eps * (2 * ζ.re * ζ.im) := by
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, sq]; ring
      rw [Complex.normSq_apply, h1, h2]
      have him2 : ζ.im ^ 2 = 1 - ζ.re ^ 2 := by linarith [hre_im]
      have hexp : (1 + eps * (ζ.re ^ 2 - ζ.im ^ 2)) * (1 + eps * (ζ.re ^ 2 - ζ.im ^ 2)) +
          eps * (2 * ζ.re * ζ.im) * (eps * (2 * ζ.re * ζ.im)) =
          1 + 2 * eps * (ζ.re ^ 2 - ζ.im ^ 2) + eps ^ 2 * (ζ.re ^ 2 + ζ.im ^ 2) ^ 2 := by ring
      rw [hexp, hre_im, him2]; ring
    have hns_plus : Complex.normSq ((r : ℂ) * ζ + (a : ℂ)) = r ^ 2 + a ^ 2 + 2 * a * r * ζ.re := by
      simp [Complex.normSq_apply]; nlinarith [hre_im]
    have hns_minus : Complex.normSq ((r : ℂ) * ζ - (a : ℂ)) = r ^ 2 + a ^ 2 - 2 * a * r * ζ.re := by
      simp [Complex.normSq_apply]; nlinarith [hre_im]
    have hbound : r ^ 2 + a ^ 2 - 2 * a * r * |ζ.re| + (R ^ 2 - a ^ 2) * ((1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2) < R ^ 2 := by
      have heps_eq : 4 * eps * (R ^ 2 - a ^ 2) = 2 * a * r := by
        dsimp only [eps]; field_simp [ne_of_gt hM_pos]; ring
      have hsq_le : ζ.re ^ 2 ≤ |ζ.re| := by
        have := abs_le.mp hre_le
        rcases le_total 0 ζ.re with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
      have h1 : (R ^ 2 - a ^ 2) * (4 * eps * ζ.re ^ 2) ≤ 2 * a * r * |ζ.re| := by
        have : (R ^ 2 - a ^ 2) * (4 * eps * ζ.re ^ 2) = 4 * eps * (R ^ 2 - a ^ 2) * ζ.re ^ 2 := by ring
        rw [this, heps_eq]
        exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
      have h2 : (R ^ 2 - a ^ 2) * (2 * eps - eps ^ 2) = a * r * (1 - eps / 2) := by
        have : (R ^ 2 - a ^ 2) * (2 * eps - eps ^ 2) = (4 * eps * (R ^ 2 - a ^ 2)) * (1 / 2 - eps / 4) := by ring
        rw [this, heps_eq]; ring
      have hexp : r ^ 2 + a ^ 2 - 2 * a * r * |ζ.re| + (R ^ 2 - a ^ 2) * ((1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2) =
          R ^ 2 + r ^ 2 - (R ^ 2 - a ^ 2) * (2 * eps - eps ^ 2) + ((R ^ 2 - a ^ 2) * (4 * eps * ζ.re ^ 2) - 2 * a * r * |ζ.re|) := by ring
      rw [hexp, h2]
      have h3 : r ^ 2 < a * r * (1 - eps / 2) := by
        have hlt : r < a * (1 - eps / 2) := by nlinarith [hr_le_a, heps_lt, ha]
        have hmul := mul_lt_mul_of_pos_right hlt hr_pos
        nlinarith
      linarith
    have hnn_eps : 0 ≤ (1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2 := by positivity
    have hty_le : t ^ 2 * y ^ 2 * ((1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2) ≤
        (R ^ 2 - a ^ 2) * ((1 - eps) ^ 2 + 4 * eps * ζ.re ^ 2) := by
      rw [hy_sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (le_of_lt hM_pos) ht_sq) hnn_eps
    rcases le_total 0 ζ.re with hre_nn | hre_np
    · right
      simp only [openBallCn, Set.mem_setOf_eq, distSqCn_zero_second, evalPolyDisc, heval1, heval',
        hns_minus, hns_eps]
      rw [abs_of_nonneg hre_nn] at hbound
      linarith
    · left
      simp only [openBallCn, Set.mem_setOf_eq, distSqCn_zero_second, evalPolyDisc, heval1, heval',
        sub_neg_eq_add, hns_plus, hns_eps]
      rw [abs_of_nonpos hre_np] at hbound
      linarith
  · -- t = 1, ζ = 0 is outside twoBallsUnion
    simp only [twoBallsUnion, openBallCn, Set.mem_union, Set.mem_setOf_eq, distSqCn_zero_second,
      evalPolyDisc, heval1, heval', mul_zero, zero_sub, Complex.normSq_neg, Complex.normSq_ofReal,
      sq, zero_pow (by norm_num : 2 ≠ 0), add_zero, Complex.normSq_one, mul_one, one_mul]
    rw [show y * y = R ^ 2 - a ^ 2 by rw [← sq, hy_sq]]
    push_neg
    constructor <;> nlinarith

/-! ### Part 4: Failure of subharmonicity of `twoBallsPotential` at the seam origin -/

private lemma part4_alg (a M r v : ℝ) (ha : 0 < a) (hM : 0 < M) (hr : 0 < r)
    (hra : r ≤ a / 8) (harM : a * r ≤ M / 8) (hv0 : 0 ≤ v) (hvr : v ≤ r) :
    4 * M ^ 2 < (4 * M + a * r - 4 * a * v) * (M - r ^ 2 + 2 * a * v) := by
  have h1 : r ^ 2 ≤ a * r / 8 := by nlinarith
  have h2 : 4 * M * r ^ 2 ≤ M * (a * r) / 2 := by nlinarith
  have h3 : a * r ^ 3 ≤ M * (a * r) / 64 := by
    have : r ^ 2 ≤ M / 64 := by nlinarith
    nlinarith
  have h4 : 8 * a ^ 2 * v ^ 2 ≤ M * (a * v) := by
    have h8 : 8 * a * v ≤ M := by nlinarith
    have hav : 0 ≤ a * v := mul_nonneg (le_of_lt ha) hv0
    nlinarith
  have h5 : 0 ≤ 4 * a * v * r ^ 2 := by positivity
  have h6 : 0 ≤ 2 * a ^ 2 * r * v := by positivity
  have hM_ar : 0 < M * (a * r) := mul_pos hM (mul_pos ha hr)
  have hM_av : 0 ≤ M * (a * v) := by positivity
  have hexp : (4 * M + a * r - 4 * a * v) * (M - r ^ 2 + 2 * a * v) =
      4 * M ^ 2 + M * (a * r) + 4 * M * (a * v) - 4 * M * r ^ 2 - a * r ^ 3 +
      2 * a ^ 2 * r * v + 4 * a * v * r ^ 2 - 8 * a ^ 2 * v ^ 2 := by ring
  linarith

set_option maxHeartbeats 400000 in
private lemma part4 (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    ∃ (r C lam : ℝ), 0 < r ∧ 0 < lam ∧
      (∀ z₁ : ℂ, Complex.normSq z₁ = r ^ 2 →
        z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ < C - lam * (z₁ ^ 2).re) ∧
      C < twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0 := by
  have hM_pos : 0 < R ^ 2 - a ^ 2 := by nlinarith
  let M : ℝ := R ^ 2 - a ^ 2
  let r : ℝ := min (a / 8) (min ((R - a) / 2) (M / (8 * a)))
  have hr_pos : 0 < r := lt_min (by linarith) (lt_min (by linarith) (div_pos hM_pos (by linarith)))
  have hr_a : r ≤ a / 8 := min_le_left _ _
  have hr_Ra : r ≤ (R - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_M : r ≤ M / (8 * a) := le_trans (min_le_right _ _) (min_le_right _ _)
  let lam : ℝ := a / (4 * r * M)
  have hlam_pos : 0 < lam := div_pos ha (by positivity)
  let δ : ℝ := a * r / (8 * M)
  have hδ_pos : 0 < δ := div_pos (mul_pos ha hr_pos) (by linarith)
  let C : ℝ := -(1 / 2 : ℝ) * Real.log M - δ
  refine ⟨r, C, lam, hr_pos, hlam_pos, ?_, ?_⟩
  · intro z₁ hz₁
    have hre_im : z₁.re ^ 2 + z₁.im ^ 2 = r ^ 2 := by
      have := Complex.normSq_apply z₁; linarith
    have habs_le : |z₁.re| ≤ r := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg z₁.im]
    have hns_p : Complex.normSq (z₁ - (-(a : ℂ))) = r ^ 2 + a ^ 2 + 2 * a * z₁.re := by
      simp [Complex.normSq_apply]; nlinarith [hre_im]
    have hns_m : Complex.normSq (z₁ - (a : ℂ)) = r ^ 2 + a ^ 2 - 2 * a * z₁.re := by
      simp [Complex.normSq_apply]; nlinarith [hre_im]
    have hlt_p : Complex.normSq (z₁ - (-(a : ℂ))) < R ^ 2 := by
      rw [hns_p]; have := (abs_le.mp habs_le).2; nlinarith
    have hlt_m : Complex.normSq (z₁ - (a : ℂ)) < R ^ 2 := by
      rw [hns_m]; have := (abs_le.mp habs_le).1; nlinarith
    refine ⟨Or.inl hlt_p, ?_⟩
    -- Compute `twoBallsPotential` at `z₁`
    have hpot : twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ =
        -(1 / 2 : ℝ) * Real.log (M - r ^ 2 + 2 * a * |z₁.re|) := by
      unfold twoBallsPotential ballPotential
      rw [if_pos hlt_p, if_pos hlt_m, hns_p, hns_m]
      rcases le_total 0 z₁.re with hre_nn | hre_np
      · rw [abs_of_nonneg hre_nn]
        have hle : -(1 / 2 : ℝ) * Real.log (R ^ 2 - (r ^ 2 + a ^ 2 - 2 * a * z₁.re)) ≤
            -(1 / 2 : ℝ) * Real.log (R ^ 2 - (r ^ 2 + a ^ 2 + 2 * a * z₁.re)) := by
          have : Real.log (R ^ 2 - (r ^ 2 + a ^ 2 + 2 * a * z₁.re)) ≤
              Real.log (R ^ 2 - (r ^ 2 + a ^ 2 - 2 * a * z₁.re)) :=
            Real.log_le_log (by linarith) (by nlinarith)
          linarith
        rw [min_eq_right hle]; congr 2; dsimp only [M]; ring
      · rw [abs_of_nonpos hre_np]
        have hle : -(1 / 2 : ℝ) * Real.log (R ^ 2 - (r ^ 2 + a ^ 2 + 2 * a * z₁.re)) ≤
            -(1 / 2 : ℝ) * Real.log (R ^ 2 - (r ^ 2 + a ^ 2 - 2 * a * z₁.re)) := by
          have : Real.log (R ^ 2 - (r ^ 2 + a ^ 2 - 2 * a * z₁.re)) ≤
              Real.log (R ^ 2 - (r ^ 2 + a ^ 2 + 2 * a * z₁.re)) :=
            Real.log_le_log (by linarith) (by nlinarith)
          linarith
        rw [min_eq_left hle]; congr 2; dsimp only [M]; ring
    rw [hpot]
    have hre2 : (z₁ ^ 2).re = 2 * z₁.re ^ 2 - r ^ 2 := by
      simp [sq]; linarith [hre_im]
    rw [hre2]
    -- Show `Real.exp (2 * δ + 2 * lam * (2 * z₁.re ^ 2 - r ^ 2)) < (M - r ^ 2 + 2 * a * |z₁.re|) / M`
    let t : ℝ := 2 * δ + 2 * lam * (2 * z₁.re ^ 2 - r ^ 2)
    have ht_le : t ≤ -a * r / (4 * M) + a * |z₁.re| / M := by
      have hsq_le : z₁.re ^ 2 ≤ r * |z₁.re| := by
        have := abs_le.mp habs_le
        rcases le_total 0 z₁.re with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
      have hlam_r : 2 * lam * r ^ 2 = a * r / (2 * M) := by
        dsimp only [lam]; field_simp [ne_of_gt hr_pos, ne_of_gt hM_pos]; ring
      have hlam_2r : 4 * lam * r = a / M := by
        dsimp only [lam]; field_simp [ne_of_gt hr_pos, ne_of_gt hM_pos]
      have hstep : 2 * lam * (2 * z₁.re ^ 2 - r ^ 2) ≤ a * |z₁.re| / M - a * r / (2 * M) := by
        have h1 : 2 * lam * (2 * z₁.re ^ 2) ≤ 2 * lam * (2 * (r * |z₁.re|)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : 2 * lam * (2 * (r * |z₁.re|)) = (4 * lam * r) * |z₁.re| := by ring
        rw [h2, hlam_2r, div_mul_eq_mul_div] at h1
        have h3 : 2 * lam * (2 * z₁.re ^ 2 - r ^ 2) = 2 * lam * (2 * z₁.re ^ 2) - 2 * lam * r ^ 2 := by ring
        rw [h3, hlam_r]
        linarith
      dsimp only [t, δ]
      have hring : 2 * (a * r / (8 * M)) - a * r / (2 * M) = -a * r / (4 * M) := by ring
      linarith
    have harM : a * r ≤ M / 8 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * a)).mp hr_M
      linarith
    have ht_lt1 : t < 1 := by
      have h1 : a * |z₁.re| ≤ a * r := mul_le_mul_of_nonneg_left habs_le (le_of_lt ha)
      have h2 : a * |z₁.re| / M ≤ 1 / 8 := by
        rw [div_le_iff₀ hM_pos]; linarith
      have h3 : -a * r / (4 * M) < 0 := div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hexp_le : Real.exp t ≤ 1 / (1 - t) := by
      have h := Real.add_one_le_exp (-t)
      rw [Real.exp_neg] at h
      have h1 : 1 - t ≤ (Real.exp t)⁻¹ := by linarith
      have h2 := inv_anti₀ h1mt_pos h1
      rwa [inv_inv, ← one_div] at h2
    have hnum_pos : 0 < M - r ^ 2 + 2 * a * |z₁.re| := by
      have := abs_nonneg z₁.re
      have : r ^ 2 < M := by
        have h1 : r ^ 2 ≤ a * r / 8 := by nlinarith
        linarith
      nlinarith
    have hprod_gt : 1 < (1 - t) * ((M - r ^ 2 + 2 * a * |z₁.re|) / M) := by
      have h1mt_ge : 1 + a * r / (4 * M) - a * |z₁.re| / M ≤ 1 - t := by
        have hneg : -a * r / (4 * M) = -(a * r / (4 * M)) := by ring
        linarith
      have hquot_pos : 0 < (M - r ^ 2 + 2 * a * |z₁.re|) / M := div_pos hnum_pos hM_pos
      suffices h : 1 < (1 + a * r / (4 * M) - a * |z₁.re| / M) * ((M - r ^ 2 + 2 * a * |z₁.re|) / M) by
        exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right h1mt_ge (le_of_lt hquot_pos))
      have hident : (1 + a * r / (4 * M) - a * |z₁.re| / M) * ((M - r ^ 2 + 2 * a * |z₁.re|) / M) =
          ((4 * M + a * r - 4 * a * |z₁.re|) * (M - r ^ 2 + 2 * a * |z₁.re|)) / (4 * M ^ 2) := by
        have h1 : 1 + a * r / (4 * M) - a * |z₁.re| / M = (4 * M + a * r - 4 * a * |z₁.re|) / (4 * M) := by
          have hM0 : M ≠ 0 := ne_of_gt hM_pos
          have h4M0 : (4 * M : ℝ) ≠ 0 := by positivity
          rw [eq_div_iff h4M0]
          have : (1 + a * r / (4 * M) - a * |z₁.re| / M) * (4 * M) =
              4 * M + (a * r / (4 * M)) * (4 * M) - (a * |z₁.re| / M) * M * 4 := by ring
          rw [this, div_mul_cancel₀ _ h4M0, div_mul_cancel₀ _ hM0]; ring
        rw [h1, div_mul_div_comm]; ring
      rw [hident, one_lt_div (by positivity)]
      exact part4_alg a M r |z₁.re| ha hM_pos hr_pos hr_a harM (abs_nonneg _) habs_le
    have hexp_lt : Real.exp t < (M - r ^ 2 + 2 * a * |z₁.re|) / M := by
      have h1 : 1 / (1 - t) < (M - r ^ 2 + 2 * a * |z₁.re|) / M := by
        rwa [div_lt_iff₀ h1mt_pos, mul_comm]
      exact lt_of_le_of_lt hexp_le h1
    have hlog_gt : t < Real.log ((M - r ^ 2 + 2 * a * |z₁.re|) / M) := by
      rw [← Real.exp_lt_exp, Real.exp_log (div_pos hnum_pos hM_pos)]
      exact hexp_lt
    rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hM_pos)] at hlog_gt
    dsimp only [C, t] at hlog_gt ⊢
    linarith
  · -- C < twoBallsPotential (-a) R a R 0
    have hlt0 : Complex.normSq ((0 : ℂ) - (-(a : ℂ))) < R ^ 2 := by
      simp [Complex.normSq_ofReal]; nlinarith
    have hlt1 : Complex.normSq ((0 : ℂ) - (a : ℂ)) < R ^ 2 := by
      simp [Complex.normSq_ofReal]; nlinarith
    unfold twoBallsPotential ballPotential
    rw [if_pos hlt0, if_pos hlt1]
    have h0 : Complex.normSq ((0 : ℂ) - (-(a : ℂ))) = a ^ 2 := by
      simp [Complex.normSq_ofReal, sq]
    have h1 : Complex.normSq ((0 : ℂ) - (a : ℂ)) = a ^ 2 := by
      simp [Complex.normSq_ofReal, sq]
    rw [h0, h1, min_self]
    dsimp only [C, M]
    linarith

/-! ### Part 5: Capsule containment, analytic-disc closure, and holomorphic barrier -/

private lemma part5 (m : ℕ) (a R : ℝ) (ha : 0 < a) (haR : a < R) :
    twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ⊆ symmetricCapsule m a R ∧
    PolyDiscClosed (symmetricCapsule m a R) ∧
    ∃ q : ℂ,
      (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
      q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
      (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R, z.1 - q ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- twoBallsUnion ⊆ symmetricCapsule
    rintro z (h | h)
    · exact ⟨-a, le_refl _, by linarith, by simpa [openBallCn] using h⟩
    · exact ⟨a, by linarith, le_refl _, h⟩
  · -- PolyDiscClosed (symmetricCapsule m a R)
    intro d c₁ c' hbdry
    have hN : 0 < d + 1 := Nat.succ_pos d
    have hNpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN
    have hex : ∀ j : Fin (d + 1), ∃ t : ℝ, -a ≤ t ∧ t ≤ a ∧
        distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) ((t : ℂ), fun _ => 0) < R ^ 2 :=
      fun j => hbdry (rootOfUnity (d + 1) (j : ℕ)) (normSq_rootOfUnity (d + 1) (j : ℕ))
    choose t ht_lo ht_hi ht_dist using hex
    let tbar : ℝ := (∑ j : Fin (d + 1), t j) / ((d + 1 : ℕ) : ℝ)
    have htbar_lo : -a ≤ tbar := by
      rw [le_div_iff₀ hNpos]
      calc -a * ((d + 1 : ℕ) : ℝ) = ∑ _j : Fin (d + 1), (-a) := by simp [mul_comm]
        _ ≤ ∑ j : Fin (d + 1), t j := Finset.sum_le_sum fun j _ => ht_lo j
    have htbar_hi : tbar ≤ a := by
      rw [div_le_iff₀ hNpos]
      calc ∑ j : Fin (d + 1), t j ≤ ∑ _j : Fin (d + 1), a := Finset.sum_le_sum fun j _ => ht_hi j
        _ = a * ((d + 1 : ℕ) : ℝ) := by simp [mul_comm]
    refine ⟨tbar, htbar_lo, htbar_hi, ?_⟩
    have h1 : ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly c₁ 0 - (tbar : ℂ)) ≤
        ∑ j : Fin (d + 1), Complex.normSq (evalPoly c₁ (rootOfUnity (d + 1) (j : ℕ)) - (t j : ℂ)) := by
      apply normSq_avg_le hN
      rw [Finset.sum_sub_distrib, sum_evalPoly_roots, evalPoly_zero, mul_sub]
      congr 1
      have hcast : ((d + 1 : ℕ) : ℂ) * (tbar : ℂ) = ∑ j : Fin (d + 1), (t j : ℂ) := by
        dsimp only [tbar]
        push_cast
        have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        field_simp [hd1]
      exact hcast.symm
    have h2 : ∀ i : Fin m, ((d + 1 : ℕ) : ℝ) * Complex.normSq (evalPoly (c' i) 0 - 0) ≤
        ∑ j : Fin (d + 1), Complex.normSq (evalPoly (c' i) (rootOfUnity (d + 1) (j : ℕ)) - 0) := by
      intro i
      apply normSq_avg_le hN
      simp [sum_evalPoly_roots, evalPoly_zero]
    have hsum_le : ((d + 1 : ℕ) : ℝ) * distSqCn (evalPolyDisc c₁ c' 0) ((tbar : ℂ), fun _ => 0) ≤
        ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) ((t j : ℂ), fun _ => 0) := by
      unfold distSqCn normSqVec evalPolyDisc
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
    have hlt : ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) ((t j : ℂ), fun _ => 0) <
        ((d + 1 : ℕ) : ℝ) * R ^ 2 := by
      have hne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
      calc ∑ j : Fin (d + 1), distSqCn (evalPolyDisc c₁ c' (rootOfUnity (d + 1) (j : ℕ))) ((t j : ℂ), fun _ => 0)
          < ∑ _j : Fin (d + 1), R ^ 2 := Finset.sum_lt_sum_of_nonempty hne fun j _ => ht_dist j
        _ = ((d + 1 : ℕ) : ℝ) * R ^ 2 := by simp
    nlinarith
  · -- Barrier point `q = I * sqrt (R^2 - a^2 / 2)`
    let q : ℂ := Complex.I * (Real.sqrt (R ^ 2 - a ^ 2 / 2) : ℂ)
    have hq_sq : Complex.normSq q = R ^ 2 - a ^ 2 / 2 := by
      dsimp only [q]
      rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, ← sq,
        Real.sq_sqrt (by nlinarith)]
    have hq_re : q.re = 0 := by simp [q]
    have hq_not_disc : q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R := by
      simp only [openDisc, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt]
      have h1 : Complex.normSq (q - (-(a : ℂ))) = Complex.normSq q + a ^ 2 := by
        simp [Complex.normSq_apply, hq_re]; ring
      have h2 : Complex.normSq (q - (a : ℂ)) = Complex.normSq q + a ^ 2 := by
        simp [Complex.normSq_apply, hq_re]; ring
      rw [h1, h2, hq_sq]
      constructor <;> nlinarith
    refine ⟨q, ?_, hq_not_disc, ?_⟩
    · refine ⟨0, by linarith, by linarith, ?_⟩
      simp only [distSqCn_zero_second, Complex.ofReal_zero, sub_zero, hq_sq]
      have h0 : normSqVec (fun _ : Fin m => (0 : ℂ)) = 0 := by simp [normSqVec]
      rw [h0]; nlinarith
    · intro z hz hsub
      have hz_eq : z.1 = q := sub_eq_zero.mp hsub
      rw [part1] at hz
      exact hq_not_disc (hz_eq ▸ hz.1)

/-! ### Part 6: Bros-Glaser contrast for two overlapping bidiscs -/

private lemma part6 (r₁ s₁ r₂ s₂ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₂ : 0 < s₂) (hs : s₂ < s₁) :
    (∀ z : ℂ × ℂ, z.1 ≠ 0 → z.2 ≠ 0 →
      (brosGlaserClosedLogHull r₁ s₁ r₂ s₂ z ↔ bidiscMonomialHull r₁ s₁ r₂ s₂ z)) ∧
    openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
    ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
      z ∉ openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr
  have hs₁ : 0 < s₁ := lt_trans hs₂ hs
  have hA : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  have hB : 0 < Real.log (s₁ / s₂) := Real.log_pos ((one_lt_div hs₂).mpr hs)
  refine ⟨?_, ?_, ?_⟩
  · -- Equivalence `brosGlaserClosedLogHull ↔ bidiscMonomialHull` on `(ℂˣ)^2`
    intro z hz1 hz2
    let x : ℝ := Real.sqrt (Complex.normSq z.1)
    let y : ℝ := Real.sqrt (Complex.normSq z.2)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz1)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz2)
    have hx_sq : x ^ 2 = Complex.normSq z.1 := Real.sq_sqrt (Complex.normSq_nonneg z.1)
    have hy_sq : y ^ 2 = Complex.normSq z.2 := Real.sq_sqrt (Complex.normSq_nonneg z.2)
    constructor
    · rintro ⟨hx2, hy2, hlog⟩ p q
      have hx_le : x ≤ r₂ := by nlinarith
      have hy_le : y ≤ s₁ := by nlinarith
      have hlog_x : Real.log (x / r₂) = Real.log (x / r₁) - Real.log (r₂ / r₁) := by
        rw [← Real.log_div (ne_of_gt (div_pos hx_pos hr₁)) (ne_of_gt (div_pos hr₂ hr₁))]
        congr 1; field_simp [ne_of_gt hr₁, ne_of_gt hr₂]
      have hlog_y : Real.log (y / s₁) = Real.log (y / s₂) - Real.log (s₁ / s₂) := by
        rw [← Real.log_div (ne_of_gt (div_pos hy_pos hs₂)) (ne_of_gt (div_pos hs₁ hs₂))]
        congr 1; field_simp [ne_of_gt hs₁, ne_of_gt hs₂]
      rcases le_total (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) with hmax | hmax
      · refine le_trans ?_ (le_max_right _ _)
        have hpos_lhs : 0 < x ^ p * y ^ q := mul_pos (pow_pos hx_pos p) (pow_pos hy_pos q)
        have hpos_rhs : 0 < r₂ ^ p * s₂ ^ q := mul_pos (pow_pos hr₂ p) (pow_pos hs₂ q)
        rw [← Real.log_le_log_iff hpos_lhs hpos_rhs]
        have hcmp : (q : ℝ) * Real.log (s₁ / s₂) ≤ (p : ℝ) * Real.log (r₂ / r₁) := by
          have h1 := Real.log_le_log (mul_pos (pow_pos hr₁ p) (pow_pos hs₁ q)) hmax
          rw [Real.log_mul (ne_of_gt (pow_pos hr₁ p)) (ne_of_gt (pow_pos hs₁ q)),
              Real.log_mul (ne_of_gt (pow_pos hr₂ p)) (ne_of_gt (pow_pos hs₂ q)),
              Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h1
          rw [Real.log_div (ne_of_gt hs₁) (ne_of_gt hs₂), Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁)]
          linarith
        have hxr2 : Real.log (x / r₂) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos hx_pos hr₂)) ((div_le_one hr₂).mpr hx_le)
        have hstep : (p : ℝ) * Real.log (x / r₂) + (q : ℝ) * Real.log (y / s₂) ≤ 0 := by
          have hlog' : Real.log (y / s₂) / Real.log (s₁ / s₂) ≤ -Real.log (x / r₂) / Real.log (r₂ / r₁) := by
            rw [hlog_x]; field_simp [ne_of_gt hA, ne_of_gt hB] at hlog ⊢; linarith
          have hmul := mul_le_mul_of_nonneg_left hlog' (mul_nonneg (Nat.cast_nonneg q) (le_of_lt hB))
          have hq1 : (q : ℝ) * Real.log (s₁ / s₂) * (Real.log (y / s₂) / Real.log (s₁ / s₂)) = (q : ℝ) * Real.log (y / s₂) := by
            field_simp [ne_of_gt hB]
          have hq2 : (q : ℝ) * Real.log (s₁ / s₂) * (-Real.log (x / r₂) / Real.log (r₂ / r₁)) ≤ -(p : ℝ) * Real.log (x / r₂) := by
            rw [show (q : ℝ) * Real.log (s₁ / s₂) * (-Real.log (x / r₂) / Real.log (r₂ / r₁)) =
                ((q : ℝ) * Real.log (s₁ / s₂)) * (-Real.log (x / r₂)) / Real.log (r₂ / r₁) by ring]
            rw [div_le_iff₀ hA]
            nlinarith
          linarith
        rw [Real.log_mul (ne_of_gt (pow_pos hx_pos p)) (ne_of_gt (pow_pos hy_pos q)),
            Real.log_mul (ne_of_gt (pow_pos hr₂ p)) (ne_of_gt (pow_pos hs₂ q)),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hr₂), Real.log_div (ne_of_gt hy_pos) (ne_of_gt hs₂)] at hstep
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        have hpos_lhs : 0 < x ^ p * y ^ q := mul_pos (pow_pos hx_pos p) (pow_pos hy_pos q)
        have hpos_rhs : 0 < r₁ ^ p * s₁ ^ q := mul_pos (pow_pos hr₁ p) (pow_pos hs₁ q)
        rw [← Real.log_le_log_iff hpos_lhs hpos_rhs]
        have hcmp : (p : ℝ) * Real.log (r₂ / r₁) ≤ (q : ℝ) * Real.log (s₁ / s₂) := by
          have h1 := Real.log_le_log (mul_pos (pow_pos hr₂ p) (pow_pos hs₂ q)) hmax
          rw [Real.log_mul (ne_of_gt (pow_pos hr₁ p)) (ne_of_gt (pow_pos hs₁ q)),
              Real.log_mul (ne_of_gt (pow_pos hr₂ p)) (ne_of_gt (pow_pos hs₂ q)),
              Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h1
          rw [Real.log_div (ne_of_gt hs₁) (ne_of_gt hs₂), Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁)]
          linarith
        have hys1 : Real.log (y / s₁) ≤ 0 := Real.log_nonpos (le_of_lt (div_pos hy_pos hs₁)) ((div_le_one hs₁).mpr hy_le)
        have hstep : (p : ℝ) * Real.log (x / r₁) + (q : ℝ) * Real.log (y / s₁) ≤ 0 := by
          have hlog' : Real.log (x / r₁) / Real.log (r₂ / r₁) ≤ -Real.log (y / s₁) / Real.log (s₁ / s₂) := by
            rw [hlog_y]; field_simp [ne_of_gt hA, ne_of_gt hB] at hlog ⊢; linarith
          have hmul := mul_le_mul_of_nonneg_left hlog' (mul_nonneg (Nat.cast_nonneg p) (le_of_lt hA))
          have hp1 : (p : ℝ) * Real.log (r₂ / r₁) * (Real.log (x / r₁) / Real.log (r₂ / r₁)) = (p : ℝ) * Real.log (x / r₁) := by
            field_simp [ne_of_gt hA]
          have hp2 : (p : ℝ) * Real.log (r₂ / r₁) * (-Real.log (y / s₁) / Real.log (s₁ / s₂)) ≤ -(q : ℝ) * Real.log (y / s₁) := by
            rw [show (p : ℝ) * Real.log (r₂ / r₁) * (-Real.log (y / s₁) / Real.log (s₁ / s₂)) =
                ((p : ℝ) * Real.log (r₂ / r₁)) * (-Real.log (y / s₁)) / Real.log (s₁ / s₂) by ring]
            rw [div_le_iff₀ hB]
            nlinarith
          linarith
        rw [Real.log_mul (ne_of_gt (pow_pos hx_pos p)) (ne_of_gt (pow_pos hy_pos q)),
            Real.log_mul (ne_of_gt (pow_pos hr₁ p)) (ne_of_gt (pow_pos hs₁ q)),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hr₁), Real.log_div (ne_of_gt hy_pos) (ne_of_gt hs₁)] at hstep
        linarith
    · intro hmon
      have hx_le : x ≤ r₂ := by
        have h := hmon 1 0
        simp only [pow_one, pow_zero, mul_one] at h
        rwa [max_eq_right (le_of_lt hr)] at h
      have hy_le : y ≤ s₁ := by
        have h := hmon 0 1
        simp only [pow_zero, pow_one, one_mul] at h
        rwa [max_eq_left (le_of_lt hs)] at h
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      by_contra hgt
      push_neg at hgt
      let ε : ℝ := Real.log (x / r₁) / Real.log (r₂ / r₁) + Real.log (y / s₂) / Real.log (s₁ / s₂) - 1
      have hε : 0 < ε := by linarith
      -- Pick `q : ℕ` large enough that `|log(x/r₁)| / (q * log(s₁/s₂)) < ε`
      rcases exists_nat_gt (|Real.log (x / r₁)| / (ε * Real.log (s₁ / s₂)) + 1) with ⟨q, hq⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by
        have : 0 ≤ |Real.log (x / r₁)| / (ε * Real.log (s₁ / s₂)) := div_nonneg (abs_nonneg _) (by positivity)
        linarith
      let p : ℕ := Nat.floor ((q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁))
      have hp_le : (p : ℝ) ≤ (q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁) :=
        Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt hq_pos) (le_of_lt hB)) (le_of_lt hA))
      have hp_gt : (q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁) - 1 < (p : ℝ) := by
        have := Nat.lt_floor_add_one ((q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁))
        linarith
      have hmax : r₂ ^ p * s₂ ^ q ≤ r₁ ^ p * s₁ ^ q := by
        rw [← Real.log_le_log_iff (mul_pos (pow_pos hr₂ p) (pow_pos hs₂ q)) (mul_pos (pow_pos hr₁ p) (pow_pos hs₁ q))]
        rw [Real.log_mul (ne_of_gt (pow_pos hr₂ p)) (ne_of_gt (pow_pos hs₂ q)),
            Real.log_mul (ne_of_gt (pow_pos hr₁ p)) (ne_of_gt (pow_pos hs₁ q)),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
        have h1 : (p : ℝ) * Real.log (r₂ / r₁) ≤ (q : ℝ) * Real.log (s₁ / s₂) :=
          (le_div_iff₀ hA).mp hp_le
        rw [Real.log_div (ne_of_gt hr₂) (ne_of_gt hr₁), Real.log_div (ne_of_gt hs₁) (ne_of_gt hs₂)] at h1
        linarith
      have hmon_pq := hmon p q
      rw [max_eq_left hmax] at hmon_pq
      have hlog_pq := Real.log_le_log (mul_pos (pow_pos hx_pos p) (pow_pos hy_pos q)) hmon_pq
      rw [Real.log_mul (ne_of_gt (pow_pos hx_pos p)) (ne_of_gt (pow_pos hy_pos q)),
          Real.log_mul (ne_of_gt (pow_pos hr₁ p)) (ne_of_gt (pow_pos hs₁ q)),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_pq
      have hstep : (p : ℝ) * Real.log (x / r₁) + (q : ℝ) * Real.log (y / s₂) ≤ (q : ℝ) * Real.log (s₁ / s₂) := by
        rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hr₁),
            Real.log_div (ne_of_gt hy_pos) (ne_of_gt hs₂),
            Real.log_div (ne_of_gt hs₁) (ne_of_gt hs₂)]
        linarith
      -- Divide by `q * log (s₁ / s₂)`
      have hdiv : ((p : ℝ) / ((q : ℝ) * Real.log (s₁ / s₂))) * Real.log (x / r₁) +
          Real.log (y / s₂) / Real.log (s₁ / s₂) ≤ 1 := by
        have hqB : 0 < (q : ℝ) * Real.log (s₁ / s₂) := mul_pos hq_pos hB
        have := (div_le_one hqB).mpr hstep
        have heq : ((p : ℝ) * Real.log (x / r₁) + (q : ℝ) * Real.log (y / s₂)) / ((q : ℝ) * Real.log (s₁ / s₂)) =
            ((p : ℝ) / ((q : ℝ) * Real.log (s₁ / s₂))) * Real.log (x / r₁) + Real.log (y / s₂) / Real.log (s₁ / s₂) := by
          field_simp [ne_of_gt hq_pos, ne_of_gt hB]
        linarith
      have hdiff : |(p : ℝ) / ((q : ℝ) * Real.log (s₁ / s₂)) - 1 / Real.log (r₂ / r₁)| ≤ 1 / ((q : ℝ) * Real.log (s₁ / s₂)) := by
        rw [abs_le]
        have hqB : 0 < (q : ℝ) * Real.log (s₁ / s₂) := mul_pos hq_pos hB
        constructor
        · have h1 : (q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁) - 1 ≤ (p : ℝ) := le_of_lt hp_gt
          have := div_le_div_of_nonneg_right h1 (le_of_lt hqB)
          have h2 : ((q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁) - 1) / ((q : ℝ) * Real.log (s₁ / s₂)) =
              1 / Real.log (r₂ / r₁) - 1 / ((q : ℝ) * Real.log (s₁ / s₂)) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hB, ne_of_gt hA]
          linarith
        · have := div_le_div_of_nonneg_right hp_le (le_of_lt hqB)
          have h2 : ((q : ℝ) * Real.log (s₁ / s₂) / Real.log (r₂ / r₁)) / ((q : ℝ) * Real.log (s₁ / s₂)) =
              1 / Real.log (r₂ / r₁) := by
            field_simp [ne_of_gt hq_pos, ne_of_gt hB, ne_of_gt hA]
          have h3 : 0 ≤ 1 / ((q : ℝ) * Real.log (s₁ / s₂)) := by positivity
          linarith
      have herr : |((p : ℝ) / ((q : ℝ) * Real.log (s₁ / s₂)) - 1 / Real.log (r₂ / r₁)) * Real.log (x / r₁)| < ε := by
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_right hdiff (abs_nonneg (Real.log (x / r₁)))
        have h2 : 1 / ((q : ℝ) * Real.log (s₁ / s₂)) * |Real.log (x / r₁)| < ε := by
          rw [show 1 / ((q : ℝ) * Real.log (s₁ / s₂)) * |Real.log (x / r₁)| =
              |Real.log (x / r₁)| / ((q : ℝ) * Real.log (s₁ / s₂)) by ring]
          rw [div_lt_iff₀ (mul_pos hq_pos hB)]
          have hq' : |Real.log (x / r₁)| / (ε * Real.log (s₁ / s₂)) < (q : ℝ) := by linarith
          have := (div_lt_iff₀ (mul_pos hε hB)).mp hq'
          linarith
        exact lt_of_le_of_lt h1 h2
      have h3 := (abs_lt.mp herr).1
      have h4 : (1 / Real.log (r₂ / r₁)) * Real.log (x / r₁) = Real.log (x / r₁) / Real.log (r₂ / r₁) := by ring
      linarith
  · -- openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂
    rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨lt_trans h1 (by nlinarith), h2, ?_⟩
      by_cases hz1 : z.1 = 0
      · exact Or.inl hz1
      · by_cases hz2 : z.2 = 0
        · exact Or.inr (Or.inl hz2)
        · right; right
          have hx_pos : 0 < Real.sqrt (Complex.normSq z.1) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz1)
          have hy_pos : 0 < Real.sqrt (Complex.normSq z.2) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz2)
          have hx_lt : Real.sqrt (Complex.normSq z.1) < r₁ := by
            rw [Real.sqrt_lt' hr₁]; exact h1
          have hy_lt : Real.sqrt (Complex.normSq z.2) < s₁ := by
            rw [Real.sqrt_lt' hs₁]; exact h2
          have hl1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) < 0 :=
            Real.log_neg (div_pos hx_pos hr₁) ((div_lt_one hr₁).mpr hx_lt)
          have hl2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) < Real.log (s₁ / s₂) :=
            Real.log_lt_log (div_pos hy_pos hs₂) (div_lt_div_of_pos_right hy_lt hs₂)
          have hd1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) < 0 :=
            div_neg_of_neg_of_pos hl1 hA
          have hd2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) < 1 :=
            (div_lt_one hB).mpr hl2
          linarith
    · refine ⟨h1, lt_trans h2 (by nlinarith), ?_⟩
      by_cases hz1 : z.1 = 0
      · exact Or.inl hz1
      · by_cases hz2 : z.2 = 0
        · exact Or.inr (Or.inl hz2)
        · right; right
          have hx_pos : 0 < Real.sqrt (Complex.normSq z.1) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz1)
          have hy_pos : 0 < Real.sqrt (Complex.normSq z.2) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz2)
          have hx_lt : Real.sqrt (Complex.normSq z.1) < r₂ := by
            rw [Real.sqrt_lt' hr₂]; exact h1
          have hy_lt : Real.sqrt (Complex.normSq z.2) < s₂ := by
            rw [Real.sqrt_lt' hs₂]; exact h2
          have hl1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) < Real.log (r₂ / r₁) :=
            Real.log_lt_log (div_pos hx_pos hr₁) (div_lt_div_of_pos_right hx_lt hr₁)
          have hl2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) < 0 :=
            Real.log_neg (div_pos hy_pos hs₂) ((div_lt_one hs₂).mpr hy_lt)
          have hd1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) < 1 :=
            (div_lt_one hA).mpr hl1
          have hd2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) < 0 :=
            div_neg_of_neg_of_pos hl2 hB
          linarith
  · -- Strict enlargement witness `x = sqrt (r₁ * sqrt (r₁ * r₂))`, `y = sqrt (s₂ * sqrt (s₁ * s₂))`
    let x : ℝ := Real.sqrt (r₁ * Real.sqrt (r₁ * r₂))
    let y : ℝ := Real.sqrt (s₂ * Real.sqrt (s₁ * s₂))
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (mul_pos hr₁ (Real.sqrt_pos.mpr (mul_pos hr₁ hr₂)))
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (mul_pos hs₂ (Real.sqrt_pos.mpr (mul_pos hs₁ hs₂)))
    have hgm_r_gt : r₁ < Real.sqrt (r₁ * r₂) := by
      rw [Real.lt_sqrt (le_of_lt hr₁)]; nlinarith
    have hgm_r_lt : Real.sqrt (r₁ * r₂) < r₂ := by
      rw [Real.sqrt_lt' hr₂]; nlinarith
    have hgm_s_gt : s₂ < Real.sqrt (s₁ * s₂) := by
      rw [Real.lt_sqrt (le_of_lt hs₂)]; nlinarith
    have hgm_s_lt : Real.sqrt (s₁ * s₂) < s₁ := by
      rw [Real.sqrt_lt' hs₁]; nlinarith
    have hx_gt : r₁ < x := by
      rw [Real.lt_sqrt (le_of_lt hr₁)]; nlinarith
    have hx_lt : x < r₂ := by
      rw [Real.sqrt_lt' hr₂]; nlinarith
    have hy_gt : s₂ < y := by
      rw [Real.lt_sqrt (le_of_lt hs₂)]; nlinarith
    have hy_lt : y < s₁ := by
      rw [Real.sqrt_lt' hs₁]; nlinarith
    refine ⟨((x : ℂ), (y : ℂ)), ?_, ?_⟩
    · simp only [brosGlaserOpenLogHull, Set.mem_setOf_eq, Complex.normSq_ofReal, ← sq,
        Real.sqrt_sq (le_of_lt hx_pos), Real.sqrt_sq (le_of_lt hy_pos)]
      refine ⟨by nlinarith, by nlinarith, Or.inr (Or.inr ?_)⟩
      have hlx : Real.log (x / r₁) = (1 / 4 : ℝ) * Real.log (r₂ / r₁) := by
        have h1 : x ^ 4 = r₁ ^ 3 * r₂ := by
          have h2 : x ^ 2 = r₁ * Real.sqrt (r₁ * r₂) := Real.sq_sqrt (by positivity)
          calc x ^ 4 = (x ^ 2) ^ 2 := by ring
            _ = r₁ ^ 2 * (Real.sqrt (r₁ * r₂)) ^ 2 := by rw [h2]; ring
            _ = r₁ ^ 2 * (r₁ * r₂) := by rw [Real.sq_sqrt (by positivity)]
            _ = r₁ ^ 3 * r₂ := by ring
        have h3 : (x / r₁) ^ 4 = r₂ / r₁ := by
          rw [div_pow, h1]; field_simp [ne_of_gt hr₁]
        have h4 := congrArg Real.log h3
        rw [Real.log_pow] at h4
        linarith
      have hly : Real.log (y / s₂) = (1 / 4 : ℝ) * Real.log (s₁ / s₂) := by
        have h1 : y ^ 4 = s₂ ^ 3 * s₁ := by
          have h2 : y ^ 2 = s₂ * Real.sqrt (s₁ * s₂) := Real.sq_sqrt (by positivity)
          calc y ^ 4 = (y ^ 2) ^ 2 := by ring
            _ = s₂ ^ 2 * (Real.sqrt (s₁ * s₂)) ^ 2 := by rw [h2]; ring
            _ = s₂ ^ 2 * (s₁ * s₂) := by rw [Real.sq_sqrt (by positivity)]
            _ = s₂ ^ 3 * s₁ := by ring
        have h3 : (y / s₂) ^ 4 = s₁ / s₂ := by
          rw [div_pow, h1]; field_simp [ne_of_gt hs₂]
        have h4 := congrArg Real.log h3
        rw [Real.log_pow] at h4
        linarith
      rw [hlx, hly]
      field_simp [ne_of_gt hA, ne_of_gt hB]
      norm_num
    · simp only [openBidisc, Set.mem_union, Set.mem_setOf_eq, Complex.normSq_ofReal, ← sq, not_or, not_and_or, not_lt]
      exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩

end OMA_mo_407342

theorem OMA.solution : type_of% @OMA.S_mo_407342.main :=
  ⟨OMA_mo_407342.part1, OMA_mo_407342.part2, OMA_mo_407342.part3,
   OMA_mo_407342.part4, OMA_mo_407342.part5, OMA_mo_407342.part6⟩
