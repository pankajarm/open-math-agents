import OMAStatements.S_mo_426112
import Mathlib

-- Credit: @pankajarm

namespace X213w1C

lemma le_top' (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

lemma leibniz_bound (f φ : ℝ → ℂ) (m : ℕ) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ)
    (hfb : ∀ k ≤ m, ‖iteratedDeriv k f x‖ ≤ B) (hφb : ∀ k ≤ m, ‖iteratedDeriv k φ x‖ ≤ M) :
    ∀ k ≤ m, ‖iteratedDeriv k (fun y => f y * φ y) x‖ ≤ 2 ^ m * B * M := by
  intro k hk
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le hf hφ x (le_top' k)).trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) φ x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * M := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have h1 := hfb i (hi'.trans hk)
        have h2 := hφb (k - i) ((Nat.sub_le k i).trans hk)
        have h0 : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (norm_nonneg _)
          (mul_nonneg h0 hB)
    _ = 2 ^ k * B * M := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ m * B * M := by
        gcongr
        · norm_num

lemma exp_deriv (ξ : ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ))))
      ((-Complex.I * ξ) * Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have h2 := ((h1.mul_const (ξ : ℂ)).const_mul (-Complex.I)).cexp
  convert h2 using 1
  ring

lemma iter_exp (ξ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))) =
      fun x : ℝ => (-Complex.I * ξ) ^ k * Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((exp_deriv ξ x).const_mul ((-Complex.I * ξ) ^ k)).deriv]
    ring

lemma exp_smooth (ξ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))) := by
  apply ContDiff.cexp
  apply ContDiff.mul contDiff_const
  exact Complex.ofRealCLM.contDiff.mul contDiff_const

end X213w1C

theorem OMA.solution : type_of% @OMA.S_mo_426112.main := by
  intro K m C B T f hC hB hf hfK hfb hT
  have part2 : ∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
      ‖T (fun x => f x * φ x)‖ ≤ (C * 2 ^ m * B) * M := by
    intro φ M hM hφ hφb
    have := hT (fun x => f x * φ x) (2 ^ m * B * M) (by positivity) (hf.mul hφ)
      (fun x hx => by simp [hfK x hx])
      (fun k hk x hx => X213w1C.leibniz_bound f φ m B M hB hM hf hφ x
        (fun j hj => hfb j hj x hx) (fun j hj => hφb j hj x hx) k hk)
    calc _ ≤ C * (2 ^ m * B * M) := this
      _ = _ := by ring
  refine ⟨fun φ hφ => ?_, part2, fun ξ => ?_⟩
  · have : (fun x => f x * φ x) = 0 := by
      funext x
      by_cases hx : x ∈ K
      · simp [hφ x hx]
      · simp [hfK x hx]
    rw [this, map_zero]
  · refine part2 _ _ (by positivity) (X213w1C.exp_smooth ξ) fun k hk x _ => ?_
    rw [X213w1C.iter_exp]
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have he : ‖Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [he, mul_one]
    calc |ξ| ^ k ≤ (1 + |ξ|) ^ k := by gcongr; linarith
      _ ≤ (1 + |ξ|) ^ m := pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hk
