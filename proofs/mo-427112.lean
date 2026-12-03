import OMAStatements.S_mo_427112
import Mathlib

namespace OMA.W202

open Finset in
theorem cs_ident (s : Finset ℕ) (t u : ℕ → ℝ) (ht : ∀ m ∈ s, 0 < t m) :
    ∑ a ∈ s, ∑ b ∈ s, (u a * t b - u b * t a) ^ 2 / (t a * t b)
      = 2 * ((∑ m ∈ s, t m) * (∑ m ∈ s, u m ^ 2 / t m) - (∑ m ∈ s, u m) ^ 2) := by
  have h : ∀ a ∈ s, ∀ b ∈ s, (u a * t b - u b * t a) ^ 2 / (t a * t b)
      = u a ^ 2 / t a * t b + u b ^ 2 / t b * t a - 2 * (u a * u b) := by
    intro a ha b hb
    have := ht a ha; have := ht b hb
    field_simp; ring
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => h a ha b hb))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [Finset.sum_mul_sum]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]; ring


theorem cs_le (s : Finset ℕ) (t u : ℕ → ℝ) (ht : ∀ m ∈ s, 0 < t m) :
    (∑ m ∈ s, u m) ^ 2 ≤ (∑ m ∈ s, t m) * (∑ m ∈ s, u m ^ 2 / t m) := by
  have h := cs_ident s t u ht
  have h2 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (u a * t b - u b * t a) ^ 2 / (t a * t b) :=
    Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
      div_nonneg (sq_nonneg _) (mul_pos (ht a ha) (ht b hb)).le))
  linarith

theorem cs_lt (s : Finset ℕ) (t u : ℕ → ℝ) (ht : ∀ m ∈ s, 0 < t m) (a b : ℕ) (ha : a ∈ s)
    (hb : b ∈ s) (hab : u a * t b ≠ u b * t a) :
    (∑ m ∈ s, u m) ^ 2 < (∑ m ∈ s, t m) * (∑ m ∈ s, u m ^ 2 / t m) := by
  have h := cs_ident s t u ht
  have h2 : 0 < ∑ a ∈ s, ∑ b ∈ s, (u a * t b - u b * t a) ^ 2 / (t a * t b) := by
    apply Finset.sum_pos' (fun a ha => Finset.sum_nonneg (fun b hb =>
      div_nonneg (sq_nonneg _) (mul_pos (ht a ha) (ht b hb)).le))
    refine ⟨a, ha, ?_⟩
    apply Finset.sum_pos' (fun b hb =>
      div_nonneg (sq_nonneg _) (mul_pos (ht a ha) (ht b hb)).le)
    refine ⟨b, hb, ?_⟩
    apply div_pos _ (mul_pos (ht a ha) (ht b hb))
    have : u a * t b - u b * t a ≠ 0 := sub_ne_zero.mpr hab
    positivity
  linarith

open MeasureTheory Set in
theorem gam (p : ℕ) : ∫ x in Ioi (0:ℝ), Real.exp (-x) * x ^ p = (Nat.factorial p : ℝ) := by
  have := Real.Gamma_eq_integral (s := (p:ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at this
  rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [add_sub_cancel_right, Real.rpow_natCast]

open MeasureTheory Set in
theorem gamInt (p : ℕ) : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ p) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := (p:ℝ) + 1) (by positivity)
  refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]

theorem vdm (n j : ℕ) : (((n + j).choose n : ℕ) : ℝ)
    = ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show n.succ - 1 - m = n - m by omega, show n - (n - m) = m by omega, Nat.choose_symm hm]

theorem term (n j m : ℕ) (hm : m ≤ n) (r : ℝ) (hr : 0 < r) :
    r ^ j * ((((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ)) ^ 2 /
      ((Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (n - m) : ℝ)) * r ^ m))
    = ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) * (Nat.factorial j : ℝ)
        / (Nat.factorial (j - m) : ℝ) * r ^ (j - m) := by
  rcases le_or_gt m j with hmj | hmj
  · have h1 : ((n.choose m : ℕ) : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ)
        = (Nat.factorial n : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have h2 : ((j.choose m : ℕ) : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (j - m) : ℝ)
        = (Nat.factorial j : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmj
    have hrj : r ^ j = r ^ (j - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hmj]
    rw [← h1, ← h2, hrj]
    have : (0:ℝ) < (Nat.factorial m : ℝ) := by positivity
    have : (0:ℝ) < (Nat.factorial (n - m) : ℝ) := by positivity
    have : (0:ℝ) < (Nat.factorial (j - m) : ℝ) := by positivity
    have : (0:ℝ) < ((n.choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
    have : (0:ℝ) < r ^ m := by positivity
    field_simp
  · rw [Nat.choose_eq_zero_of_lt hmj]
    simp

end OMA.W202

namespace OMA.W202

noncomputable def gg (n j : ℕ) (r : ℝ) : ℝ :=
  Real.exp (-r) * (∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ)
    * (Nat.factorial j : ℝ) / (Nat.factorial (j - m) : ℝ) * r ^ (j - m))
    / (((n + j).choose n : ℕ) : ℝ) ^ 2

theorem pw (n j : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r) :
    Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r ≤ gg n j r ∧
    (r ≠ j → Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r < gg n j r) := by
  set t : ℕ → ℝ := fun m => (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) ^ 2 *
    (Nat.factorial (n - m) : ℝ)) * r ^ m with ht_def
  set u : ℕ → ℝ := fun m => ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) with hu_def
  have hL : OMA.S_mo_427112.lagNeg n r = ∑ m ∈ Finset.range (n + 1), t m := rfl
  have ht : ∀ m ∈ Finset.range (n + 1), 0 < t m := by
    intro m hm; simp only [ht_def]; positivity
  have hW : ∑ m ∈ Finset.range (n + 1), u m = (((n + j).choose n : ℕ) : ℝ) := (vdm n j).symm
  have hWpos : (0:ℝ) < (((n + j).choose n : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hQ : r ^ j * ∑ m ∈ Finset.range (n + 1), u m ^ 2 / t m =
      ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ)
        * (Nat.factorial j : ℝ) / (Nat.factorial (j - m) : ℝ) * r ^ (j - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    exact term n j m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r hr
  have hLpos : 0 < OMA.S_mo_427112.lagNeg n r := by
    rw [hL]; exact Finset.sum_pos ht ⟨0, by simp⟩
  have hg : gg n j r = Real.exp (-r) * (r ^ j * ∑ m ∈ Finset.range (n + 1), u m ^ 2 / t m)
      / (((n + j).choose n : ℕ) : ℝ) ^ 2 := by
    rw [hQ]; rfl
  have key : ∀ (Q L W : ℝ), 0 < L → 0 < W → W ^ 2 ≤ L * Q →
      Real.exp (-r) * r ^ j / L ≤ Real.exp (-r) * (r ^ j * Q) / W ^ 2 := by
    intro Q L W hL hW h
    rw [div_le_div_iff₀ hL (by positivity)]
    have : 0 ≤ Real.exp (-r) * r ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h this]
  have keys : ∀ (Q L W : ℝ), 0 < L → 0 < W → W ^ 2 < L * Q →
      Real.exp (-r) * r ^ j / L < Real.exp (-r) * (r ^ j * Q) / W ^ 2 := by
    intro Q L W hL hW h
    rw [div_lt_div_iff₀ hL (by positivity)]
    have : 0 < Real.exp (-r) * r ^ j := by positivity
    nlinarith [mul_lt_mul_of_pos_left h this]
  refine ⟨?_, ?_⟩
  · rw [hg]
    apply key _ _ _ hLpos hWpos
    rw [← hW, hL]
    exact cs_le _ t u ht
  · intro hrj
    rw [hg]
    apply keys _ _ _ hLpos hWpos
    rw [← hW, hL]
    refine cs_lt _ t u ht 0 1 (by simp) (by simp; omega) ?_
    have e0 : t 0 = 1 := by
      simp only [ht_def]
      have : (0:ℝ) < (Nat.factorial n : ℝ) := by positivity
      simp [this.ne']
    have e1 : t 1 = n * r := by
      simp only [ht_def]
      have h := Nat.mul_factorial_pred (show n ≠ 0 by omega)
      have : (0:ℝ) < (Nat.factorial (n - 1) : ℝ) := by positivity
      rw [← h]; push_cast; field_simp; simp
    rw [e0, e1]
    simp only [hu_def, Nat.choose_zero_right, Nat.choose_one_right]
    push_cast
    intro h
    apply hrj
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    nlinarith [h]

end OMA.W202

namespace OMA.W202

open MeasureTheory Set in
theorem mainaux (n j : ℕ) (hn : 1 ≤ n) :
    ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r
      < (Nat.factorial j : ℝ) / (((n + j).choose n : ℕ) : ℝ) := by
  set W : ℝ := (((n + j).choose n : ℕ) : ℝ) with hW_def
  have hWpos : (0:ℝ) < W := by rw [hW_def]; exact_mod_cast Nat.choose_pos (by omega)
  have hgsum : ∀ r, gg n j r = ∑ m ∈ Finset.range (n + 1),
      (((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) * (Nat.factorial j : ℝ)
        / (Nat.factorial (j - m) : ℝ) / W ^ 2) * (Real.exp (-r) * r ^ (j - m)) := by
    intro r
    unfold gg
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    ring
  have hgInt : IntegrableOn (gg n j) (Ioi 0) := by
    rw [show gg n j = fun r => ∑ m ∈ Finset.range (n + 1),
      (((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) * (Nat.factorial j : ℝ)
        / (Nat.factorial (j - m) : ℝ) / W ^ 2) * (Real.exp (-r) * r ^ (j - m)) from funext hgsum]
    exact integrable_finsetSum _ (fun m hm => (gamInt (j - m)).const_mul _)
  have hgval : ∫ r in Ioi (0:ℝ), gg n j r = (Nat.factorial j : ℝ) / W := by
    simp_rw [hgsum]
    rw [integral_finsetSum _ (fun m hm => (gamInt (j - m)).const_mul _)]
    simp_rw [integral_const_mul, gam]
    have : ∀ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ) *
        (Nat.factorial j : ℝ) / (Nat.factorial (j - m) : ℝ) / W ^ 2 * (Nat.factorial (j - m) : ℝ)
        = (((n.choose m : ℕ) : ℝ) * ((j.choose m : ℕ) : ℝ)) * ((Nat.factorial j : ℝ) / W ^ 2) := by
      intro m hm
      have : (0:ℝ) < (Nat.factorial (j - m) : ℝ) := by positivity
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← vdm]
    rw [← hW_def]
    field_simp
  have hcont : ContinuousOn (fun r : ℝ => Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r)
      (Ioi 0) := by
    apply ContinuousOn.div
    · fun_prop
    · unfold OMA.S_mo_427112.lagNeg; fun_prop
    · intro r hr
      have := (pw n j hn r hr).1
      intro h0
      unfold OMA.S_mo_427112.lagNeg at h0
      have : 0 < ∑ m ∈ Finset.range (n + 1), (Nat.factorial n : ℝ) /
          ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (n - m) : ℝ)) * r ^ m := by
        apply Finset.sum_pos _ ⟨0, by simp⟩
        intro m hm
        have : (0:ℝ) < r := hr
        positivity
      linarith
  have hfInt : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r)
      (Ioi 0) := by
    refine Integrable.mono' hgInt (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun r hr => ?_))
    have hr' : (0:ℝ) < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (pw n j hn r hr').1
    · have : 0 < OMA.S_mo_427112.lagNeg n r := by
        unfold OMA.S_mo_427112.lagNeg
        apply Finset.sum_pos _ ⟨0, by simp⟩
        intro m hm
        positivity
      positivity
  rw [← hgval, ← sub_pos, ← integral_sub hgInt hfInt]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun r => gg n j r -
        Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r) ?_ (hgInt.sub hfInt)).mpr ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun r hr => ?_))
    have := (pw n j hn r hr).1
    simp only [Pi.zero_apply]
    linarith
  · have hsub : Ioi ((j:ℝ) + 1) ⊆ Function.support (fun r => gg n j r -
        Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r) ∩ Ioi 0 := by
      intro r hr
      have hr0 : (0:ℝ) < r := by
        have : (0:ℝ) ≤ j := by positivity
        simp only [mem_Ioi] at hr; linarith
      refine ⟨?_, hr0⟩
      have := (pw n j hn r hr0).2 (by simp only [mem_Ioi] at hr; intro h; linarith)
      simp only [Function.mem_support]
      linarith
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp

end OMA.W202

theorem OMA.solution : type_of% @OMA.S_mo_427112.main := by
  intro k n h1 hnk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  unfold OMA.S_mo_427112.A
  rw [show n + j - n = j by omega]
  have h := OMA.W202.mainaux n j h1
  have hK : (0:ℝ) < (Nat.factorial (n + j) : ℝ) /
      ((Nat.factorial n : ℝ) * (Nat.factorial j : ℝ) ^ 2) := by positivity
  have hW : (0:ℝ) < (((n + j).choose n : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hid : ((((n + j).choose n : ℕ) : ℝ)) * (Nat.factorial n : ℝ) * (Nat.factorial j : ℝ)
      = (Nat.factorial (n + j) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + j by omega)
    rw [show n + j - n = j by omega] at this
    exact_mod_cast this
  calc _ < (Nat.factorial (n + j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial j : ℝ) ^ 2) *
        ((Nat.factorial j : ℝ) / (((n + j).choose n : ℕ) : ℝ)) := mul_lt_mul_of_pos_left h hK
    _ = 1 := by
      rw [← hid]
      have : (0:ℝ) < (Nat.factorial n : ℝ) := by positivity
      have : (0:ℝ) < (Nat.factorial j : ℝ) := by positivity
      field_simp
