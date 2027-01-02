import OMAStatements.S_mo_362984_c2
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_362984_c2 MeasureTheory

private lemma energy (c : ℕ → ℝ) (n : ℕ) : level c n = |c n| := by
  unfold level
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity), Real.sqrt_sq_eq_abs]

private lemma mag (c : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) : |wave c x| = |c ⌊x⌋₊| := by
  simp only [wave, if_neg hx.not_gt]
  split <;> simp

private lemma bound {t : ℝ} (ht : 0 < t) :
    volume {x | t < |wave harmonic x|} ≤ ENNReal.ofReal (1/t) := by
  have s : {x | t < |wave harmonic x|} ⊆ Set.Ico (0:ℝ) (1/t) := by
    intro x h
    change t < |wave harmonic x| at h
    have hx : 0 ≤ x := by
      by_contra! hn
      simp [wave,hn,ht.not_gt] at h
    rw [mag _ _ hx,harmonic,abs_of_pos (by positivity)] at h
    have u := (lt_div_iff₀ (by positivity)).mp h
    refine ⟨hx, (Nat.lt_floor_add_one x).trans ?_⟩
    rw [lt_div_iff₀ ht,mul_comm]
    exact u
  simpa [Real.volume_Ico] using measure_mono (μ := volume) s

private lemma geometric (k : ℕ) :
    Real.sqrt (volume {x | (1:ℝ)/2^k < |wave harmonic x|}).toReal / 2^k ≤
      (Real.sqrt 2 / 2)^k := by
  have h := bound (show 0 < (1:ℝ)/2^k by positivity)
  rw [one_div,one_div,inv_inv] at h
  have g := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at g
  rw [one_div,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm k, pow_mul,Real.sq_sqrt (by norm_num)]
  exact g

theorem OMA.solution : type_of% @OMA.S_mo_362984_c2.main := by
  refine ⟨energy,⟨by simp [energy],?_⟩,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rintro ⟨C,h⟩
    have s : Set.Ici (0:ℝ) ⊆ {x | (1:ℝ)/2 < |wave (fun _ => 1) x|} := by
      intro x hx
      change (1:ℝ)/2 < _
      rw [mag _ _ hx]
      norm_num
    have u := (measure_mono s).trans (h _ (by norm_num))
    rw [Real.volume_Ici] at u
    exact ENNReal.ofReal_ne_top (top_unique u)
  · intro x
    by_cases hx : x < 0
    · simp [wave,hx]
    rw [mag _ _ (not_lt.mp hx),harmonic,abs_of_pos (by positivity)]
    exact div_le_self (by norm_num) (le_add_of_nonneg_left (by positivity))
  · intro t ht
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound ht)
  · have h : Real.sqrt 2 / 2 < 1 := by
      rw [div_lt_iff₀ (by norm_num),one_mul]
      exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact Summable.of_nonneg_of_le (fun n => by positivity) geometric
      (summable_geometric_of_lt_one (by positivity) h)
  · intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    exact h.congr (fun n => by rw [energy,harmonic,abs_of_pos (by positivity)]; simp)
