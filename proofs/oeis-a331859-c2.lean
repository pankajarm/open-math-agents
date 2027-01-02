import OMAStatements.S_oeis_a331859_c2
import Mathlib

/-!
Proof of (i): the proof now on upstream main (PR #249267 by @keeperxy, a shortening of the
earlier proofs), copied with the statement namespace renamed.
Proof of (ii) and (iii): Galperin's phase space argument. With t = arctan(sqrt(1/n)), so that
sqrt(n) sin t = cos t, the state after k collisions is (-cos(k t), sqrt(n) sin(k t)) for even k
and (-cos((k+1) t), -sqrt(n) sin((k+1) t)) for odd k, as long as k t < pi. A collision is ahead
exactly when (k+1) t < pi, so the run stops after ceiling(pi/t) - 1 collisions.
(iv) follows from (i) and (ii).
-/

namespace A331859C2

open Real OMA.S_oeis_a331859_c2

theorem part_i :
    ∀ n : ℕ, 1 ≤ n → a n ≠ ⌊π * √(n : ℝ)⌋ → ∀ k : ℕ, 1 ≤ k → k < n → a k < a n := by
  intro n hn hne k hk hkn
  have tpos : ∀ m : ℕ, 1 ≤ m → 0 < arctan (√(1 / (m : ℝ))) := by aesop
  have mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → a i ≤ a j := by
    intro i j hi hij
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have ht : arctan (√(1 / (j : ℝ))) ≤ arctan (√(1 / (i : ℝ))) := by
      apply arctan_strictMono.monotone
      apply Real.sqrt_le_sqrt
      exact one_div_le_one_div_of_le (by linarith) hij'
    have : π / arctan (√(1 / (i : ℝ))) ≤ π / arctan (√(1 / (j : ℝ))) :=
      div_le_div_of_nonneg_left pi_pos.le (tpos j (le_trans hi hij)) ht
    unfold a
    have := Int.ceil_mono this
    omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sq : √(1 / (n : ℝ)) = 1 / √(n : ℝ) := by simp
  have tlt : arctan (√(1 / (n : ℝ))) < √(1 / (n : ℝ)) := by
    have h1 := tpos n hn
    have h2 := arctan_lt_pi_div_two (√(1 / (n : ℝ)))
    have := Real.lt_tan h1 h2
    rwa [tan_arctan] at this
  have fgt : π * √(n : ℝ) < π / arctan (√(1 / (n : ℝ))) := by
    rw [lt_div_iff₀ (tpos n hn)]
    rw [sq] at tlt ⊢
    calc π * √(n : ℝ) * arctan (1 / √(n : ℝ)) < π * √(n : ℝ) * (1 / √(n : ℝ)) := by
          apply mul_lt_mul_of_pos_left tlt; positivity
      _ = π := by field_simp
  have low : ⌊π * √(n : ℝ)⌋ ≤ a n := by
    unfold a
    have : ⌊π * √(n : ℝ)⌋ < ⌈π / arctan (√(1 / (n : ℝ)))⌉ := by
      rw [Int.lt_ceil]
      exact lt_of_le_of_lt (Int.floor_le _) fgt
    omega
  have agt : π * √(n : ℝ) < (a n : ℝ) := by
    have h1 : ⌊π * √(n : ℝ)⌋ + 1 ≤ a n := by omega
    have h2 := Int.lt_floor_add_one (π * √(n : ℝ))
    have h3 : ((⌊π * √(n : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ (a n : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsin : sin (arctan (√(1 / (m : ℝ)))) = 1 / √((m + 1 : ℕ) : ℝ) := by
    rw [sin_arctan, Real.sq_sqrt (by positivity)]
    have e : (1 : ℝ) + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / m := by
      push_cast; field_simp
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_one]
    have : 0 < √(m : ℝ) := by positivity
    have : 0 < √((m + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have tgt : 1 / √((m + 1 : ℕ) : ℝ) < arctan (√(1 / (m : ℝ))) := by
    rw [← hsin]; exact sin_lt (tpos m hm)
  have fm : π / arctan (√(1 / (m : ℝ))) < π * √((m + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (tpos m hm)]
    have hs : 0 < √((m + 1 : ℕ) : ℝ) := by positivity
    calc π = π * √((m + 1 : ℕ) : ℝ) * (1 / √((m + 1 : ℕ) : ℝ)) := by field_simp
      _ < π * √((m + 1 : ℕ) : ℝ) * arctan (√(1 / (m : ℝ))) := by
          apply mul_lt_mul_of_pos_left tgt; positivity
  have am : (a m : ℝ) < π / arctan (√(1 / (m : ℝ))) := by
    unfold a
    push_cast
    have := Int.ceil_lt_add_one (π / arctan (√(1 / (m : ℝ))))
    linarith
  have amn : a m < a (m + 1) := by
    have : (a m : ℝ) < (a (m + 1) : ℝ) := by linarith
    exact_mod_cast this
  grind

/-- The closed form of the state after `k` collisions, with angle `t` and `r = sqrt n`. -/
noncomputable def S (r t : ℝ) (k : ℕ) : ℝ × ℝ :=
  if Even k then (-cos (k * t), r * sin (k * t))
  else (-cos ((k + 1) * t), -(r * sin ((k + 1) * t)))

theorem sin_nonpos_of_pi_le {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : sin x ≤ 0 := by
  have : sin x = - sin (x - π) := by rw [sin_sub_pi]; ring
  rw [this]
  have := sin_nonneg_of_nonneg_of_le_pi (x := x - π) (by linarith) (by linarith)
  linarith

section
variable {n : ℕ} {r t : ℝ} (hr : 0 < r) (hn : (n : ℝ) = r ^ 2) (ht0 : 0 < t)
  (htr : r * sin t = cos t) (ht : t < π / 2)
include hr hn ht0 htr ht

omit hr hn htr in
theorem s_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])

omit hr hn ht0 ht in
theorem s_sq : sin t ^ 2 * (r ^ 2 + 1) = 1 := by
  have := sin_sq_add_cos_sq t
  rw [← htr] at this
  linear_combination this

/-- At an even step with `(k+1) t < pi`, A meets B and the state moves on to the next one. -/
theorem step_even (k : ℕ) (hk : Even k) (hlt : ((k : ℝ) + 1) * t < π) :
    (S r t k).1 < (S r t k).2 ∧ hit n (S r t k) = S r t (k + 1) := by
  have hs := s_pos ht0 ht
  have hss := s_sq htr
  have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
  have hlt' : (S r t k).1 < (S r t k).2 := by
    simp only [S, hk, if_true]
    have h1 : 0 < sin ((k : ℝ) * t + t) := by
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      · linarith
    rw [sin_add, ← htr] at h1
    have : 0 < sin t * (r * sin ((k : ℝ) * t) + cos ((k : ℝ) * t)) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hs
    linarith
  refine ⟨hlt', ?_⟩
  rw [hit, if_pos hlt']
  simp only [S, hk, hk1, if_true, if_false]
  have e : ((↑(k + 1) : ℝ) + 1) * t = (k : ℝ) * t + 2 * t := by push_cast; ring
  rw [e, cos_add, sin_add, cos_two_mul, sin_two_mul, ← htr, hn]
  have hd : (r : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  ext
  · simp only
    rw [div_eq_iff hd]
    linear_combination (2 * r ^ 2 * cos ((k : ℝ) * t) - 2 * r * sin ((k : ℝ) * t)) * hss
  · simp only
    rw [div_eq_iff hd]
    linear_combination (2 * r ^ 3 * sin ((k : ℝ) * t) + 2 * r ^ 2 * cos ((k : ℝ) * t)) * hss

/-- At an odd step, A does not meet B; with `(k+1) t < pi`, B meets the wall. -/
theorem odd_noAB (k : ℕ) (hk : ¬ Even k) (hlt : (k : ℝ) * t < π) :
    ¬ (S r t k).1 < (S r t k).2 := by
  have hs := s_pos ht0 ht
  simp only [S, hk, if_false]
  have h1 : 0 ≤ sin ((k : ℝ) * t) := by
    apply sin_nonneg_of_nonneg_of_le_pi
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · linarith
  have e : (k : ℝ) * t = ((k : ℝ) + 1) * t - t := by ring
  rw [e, sin_sub, ← htr] at h1
  have : 0 ≤ sin t * (r * sin (((k : ℝ) + 1) * t) - cos (((k : ℝ) + 1) * t)) := by linarith
  have h2 : 0 ≤ r * sin (((k : ℝ) + 1) * t) - cos (((k : ℝ) + 1) * t) := by
    by_contra hc
    push Not at hc
    nlinarith
  intro h
  linarith

theorem step_odd (k : ℕ) (hk : ¬ Even k) (hlt : ((k : ℝ) + 1) * t < π) :
    (S r t k).2 < 0 ∧ hit n (S r t k) = S r t (k + 1) := by
  have hno := odd_noAB hr hn ht0 htr ht k hk (by nlinarith)
  have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
  have hw : (S r t k).2 < 0 := by
    simp only [S, hk, if_false]
    have : 0 < sin (((k : ℝ) + 1) * t) := by
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      · exact hlt
    nlinarith
  refine ⟨hw, ?_⟩
  rw [hit, if_neg hno, if_pos hw]
  simp only [S, hk, hk1, if_true, if_false]
  push_cast
  simp

theorem iter_eq (k : ℕ) (hk : (k : ℝ) * t < π) : (hit n)^[k] (-1, 0) = S r t k := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    push_cast at hk
    have hk' : (k : ℝ) * t < π := by nlinarith
    rw [Function.iterate_succ_apply', ih hk']
    by_cases he : Even k
    · exact (step_even hr hn ht0 htr ht k he hk).2
    · exact (step_odd hr hn ht0 htr ht k he hk).2

theorem ahead (k : ℕ) (hk : ((k : ℝ) + 1) * t < π) : collisionAhead (S r t k) := by
  by_cases he : Even k
  · exact Or.inl (step_even hr hn ht0 htr ht k he hk).1
  · exact Or.inr (step_odd hr hn ht0 htr ht k he hk).1

theorem noamb (k : ℕ) (hk : (k : ℝ) * t < π) :
    ¬ ((S r t k).1 < (S r t k).2 ∧ (S r t k).2 < 0) := by
  by_cases he : Even k
  · rintro ⟨-, h⟩
    simp only [S, he, if_true] at h
    have : 0 ≤ sin ((k : ℝ) * t) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      · linarith
    nlinarith
  · rintro ⟨h, -⟩
    exact odd_noAB hr hn ht0 htr ht k he hk h

theorem stop (k : ℕ) (hk : (k : ℝ) * t < π) (hk2 : π ≤ ((k : ℝ) + 1) * t) :
    ¬ collisionAhead (S r t k) := by
  have hs := s_pos ht0 ht
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hup : ((k : ℝ) + 1) * t ≤ 2 * π := by nlinarith
  rintro (h | h)
  · by_cases he : Even k
    · simp only [S, he, if_true] at h
      have h1 := sin_nonpos_of_pi_le (x := (k : ℝ) * t + t) (by linarith) (by linarith)
      rw [sin_add, ← htr] at h1
      have : sin t * (r * sin ((k : ℝ) * t) + cos ((k : ℝ) * t)) ≤ 0 := by linarith
      have h3 : 0 < r * sin ((k : ℝ) * t) + cos ((k : ℝ) * t) := by linarith
      nlinarith
    · exact odd_noAB hr hn ht0 htr ht k he hk h
  · by_cases he : Even k
    · exact noamb hr hn ht0 htr ht k hk ⟨by
        simp only [S, he, if_true] at h ⊢
        have : 0 ≤ sin ((k : ℝ) * t) := by
          apply sin_nonneg_of_nonneg_of_le_pi
          · nlinarith
          · linarith
        nlinarith, h⟩
    · simp only [S, he, if_false] at h
      have h1 := sin_nonpos_of_pi_le hk2 hup
      nlinarith

end

theorem count (n : ℕ) (hn : 1 ≤ n) :
    (collisions n : ℤ) = a n ∧
    ∀ k : ℕ, k < collisions n →
      ¬ (((hit n)^[k] (-1, 0)).1 < ((hit n)^[k] (-1, 0)).2 ∧ ((hit n)^[k] (-1, 0)).2 < 0) := by
  set t := arctan (√(1 / (n : ℝ))) with ht_def
  set r := √(n : ℝ) with hr_def
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by positivity
  have hnr : (n : ℝ) = r ^ 2 := by rw [hr_def, Real.sq_sqrt (by positivity)]
  have ht0 : 0 < t := by
    rw [ht_def]; apply arctan_pos.mpr; positivity
  have ht : t < π / 2 := arctan_lt_pi_div_two _
  have htan : tan t = √(1 / (n : ℝ)) := by rw [ht_def, tan_arctan]
  have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, ht⟩
  have htr : r * sin t = cos t := by
    rw [tan_eq_sin_div_cos, div_eq_iff hcos.ne'] at htan
    rw [htan, hr_def, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    field_simp
    simp
  set m := ⌈π / t⌉ with hm_def
  have hq : 0 < π / t := div_pos pi_pos ht0
  have hm1 : 1 ≤ m := by rw [hm_def]; exact Int.one_le_ceil_iff.mpr hq
  set K := (m - 1).toNat with hK_def
  have hKm : (K : ℤ) = m - 1 := by rw [hK_def]; omega
  have hKr : (K : ℝ) + 1 = (m : ℝ) := by
    have : ((K : ℤ) : ℝ) = ((m - 1 : ℤ) : ℝ) := by rw [hKm]
    push_cast at this; linarith
  have hlow : π ≤ ((K : ℝ) + 1) * t := by
    rw [hKr]
    have := Int.le_ceil (π / t)
    rw [← hm_def, div_le_iff₀ ht0] at this
    linarith
  have hup : (K : ℝ) * t < π := by
    have := Int.ceil_lt_add_one (π / t)
    rw [← hm_def] at this
    have h2 : (K : ℝ) < π / t := by linarith
    rwa [lt_div_iff₀ ht0] at h2
  have hstop : ¬ collisionAhead ((hit n)^[K] (-1, 0)) := by
    rw [iter_eq hr hnr ht0 htr ht K hup]
    exact stop hr hnr ht0 htr ht K hup hlow
  have hcoll : collisions n = K := by
    apply le_antisymm (Nat.sInf_le hstop)
    apply le_csInf ⟨K, hstop⟩
    intro k hk
    by_contra hlt
    push Not at hlt
    have hk1 : ((k : ℝ) + 1) * t < π := by
      have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hlt
      nlinarith
    apply hk
    rw [iter_eq hr hnr ht0 htr ht k (by nlinarith)]
    exact ahead hr hnr ht0 htr ht k hk1
  refine ⟨?_, ?_⟩
  · rw [hcoll, hKm, hm_def]
    rfl
  · intro k hk
    rw [hcoll] at hk
    have hk' : (k : ℝ) * t < π := by
      have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
      nlinarith
    rw [iter_eq hr hnr ht0 htr ht k hk']
    exact noamb hr hnr ht0 htr ht k hk'

end A331859C2

open Real OMA.S_oeis_a331859_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331859_c2.main := by
  refine ⟨A331859C2.part_i, fun n hn => (A331859C2.count n hn).1,
    fun n hn => (A331859C2.count n hn).2, ?_⟩
  intro n hn hne k hk hkn
  have e1 := (A331859C2.count n hn).1
  have e2 := (A331859C2.count k hk).1
  rw [e1] at hne
  have := A331859C2.part_i n hn hne k hk hkn
  rw [← e1, ← e2] at this
  exact_mod_cast this
