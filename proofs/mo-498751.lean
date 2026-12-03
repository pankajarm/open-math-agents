import OMAStatements.S_mo_498751
import Mathlib

namespace OMA.P498751
open OMA.S_mo_498751

def gapF (b : ℕ) : ℕ := max (min (827*b%991) (991 - 827*b%991)) (991 - 164*b)

def fr (r : ℕ) : ℕ := min (827*r%991) (991 - 827*r%991)

theorem gap_eq (b : ℕ) (hb : 2 ≤ b) : gap b = gapF b := by
  unfold gap
  rw [dif_pos (by omega)]
  apply le_antisymm
  · by_cases h6 : b ≤ 6
    · refine le_trans (Finset.inf'_le _ (b := b-1) (by simp; omega)) ?_
      unfold gapF; omega
    · by_cases hR : 827*b%991 ≤ 991 - 827*b%991
      · refine le_trans (Finset.inf'_le _ (b := 827*b/991) (by simp; omega)) ?_
        unfold gapF; omega
      · refine le_trans (Finset.inf'_le _ (b := 827*b/991+1) (by simp; omega)) ?_
        unfold gapF; omega
  · apply Finset.le_inf'
    intro a ha
    simp at ha
    have hq := Nat.div_add_mod (827*b) 991
    have hr := Nat.mod_lt (827*b) (show 0 < 991 by norm_num)
    unfold gapF
    rcases le_or_gt a (827*b/991) with h | h
    · have : 991 * a ≤ 991 * (827*b/991) := Nat.mul_le_mul_left _ h
      omega
    · have : 991 * (827*b/991 + 1) ≤ 991 * a := Nat.mul_le_mul_left _ h
      omega

theorem err_eq (b : ℕ) (hb : 2 ≤ b) : err b = (gapF b : ℝ) / (991 * (b:ℝ)) := by
  unfold err; rw [gap_eq b hb]

theorem errlt (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    err x < err y ↔ gapF x * y < gapF y * x := by
  rw [err_eq x hx, err_eq y hy]
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hy' : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e1 : (gapF x : ℝ) * (991 * y) = 991 * ((gapF x * y : ℕ) : ℝ) := by push_cast; ring
  have e2 : (gapF y : ℝ) * (991 * x) = 991 * ((gapF y * x : ℕ) : ℝ) := by push_cast; ring
  rw [e1, e2, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 991)]
  exact Nat.cast_lt

def Psm (b : ℕ) : Prop :=
  (8 ≤ b → ((gapF b * (b-6) < gapF (b-6) * b ∧ gapF b * (b+6) < gapF (b+6) * b) ↔
      b % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ)))

instance (b : ℕ) : Decidable (Psm b) := by unfold Psm; infer_instance

theorem sm0 : ∀ k < 500, Psm (0 + k) := by
  set_option maxRecDepth 100000 in decide

theorem sm1 : ∀ k < 500, Psm (500 + k) := by
  set_option maxRecDepth 100000 in decide

theorem sm2 : ∀ k < 500, Psm (1000 + k) := by
  set_option maxRecDepth 100000 in decide

theorem sm3 : ∀ k < 500, Psm (1500 + k) := by
  set_option maxRecDepth 100000 in decide

theorem sm4 : ∀ k < 500, Psm (2000 + k) := by
  set_option maxRecDepth 100000 in decide

theorem sm5 : ∀ k < 500, Psm (2500 + k) := by
  set_option maxRecDepth 100000 in decide

theorem small (b : ℕ) (h : b < 2971) : Psm b := by
  by_cases h0 : b < 500
  · have := sm0 (b - 0) (by omega)
    rwa [show 0 + (b - 0) = b by omega] at this
  by_cases h1 : b < 1000
  · have := sm1 (b - 500) (by omega)
    rwa [show 500 + (b - 500) = b by omega] at this
  by_cases h2 : b < 1500
  · have := sm2 (b - 1000) (by omega)
    rwa [show 1000 + (b - 1000) = b by omega] at this
  by_cases h3 : b < 2000
  · have := sm3 (b - 1500) (by omega)
    rwa [show 1500 + (b - 1500) = b by omega] at this
  by_cases h4 : b < 2500
  · have := sm4 (b - 2000) (by omega)
    rwa [show 2000 + (b - 2000) = b by omega] at this
  by_cases h5 : b < 3000
  · have := sm5 (b - 2500) (by omega)
    rwa [show 2500 + (b - 2500) = b by omega] at this
  omega

theorem resid : ∀ r < 991,
    (((fr r < fr ((r+985)%991) ∨ (fr r = fr ((r+985)%991) ∧ 0 < fr r)) ∧
      fr r < fr ((r+6)%991)) ↔ r ∈ ([0,139,284,423,568,707,852] : List ℕ)) := by
  set_option maxRecDepth 100000 in decide

theorem L1 (A B b : ℕ) (hA : A ≤ 495) (hb : 2971 ≤ b) :
    A*(b-6) < B*b ↔ (A < B ∨ (A = B ∧ 0 < A)) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 6 := ⟨b - 6, by omega⟩
  rw [show c + 6 - 6 = c by omega]
  rcases lt_trichotomy A B with h | h | h
  · simp only [h, true_or, iff_true]; nlinarith
  · subst h; simp only [lt_irrefl, false_or, true_and]; constructor <;> intro h' <;> nlinarith
  · have h1 : ¬ A < B := by omega
    have h2 : ¬ A = B := by omega
    simp only [h1, h2, false_or, false_and, iff_false, not_lt]
    nlinarith

theorem L2 (A C b : ℕ) (hA : A ≤ 495) (hb : 2971 ≤ b) : A*(b+6) < C*b ↔ A < C := by
  constructor
  · intro h; by_contra h'; rw [not_lt] at h'; nlinarith
  · intro h; nlinarith

theorem gapF_big (b : ℕ) (hb : 7 ≤ b) : gapF b = fr (b%991) := by
  unfold gapF fr
  rw [Nat.mul_mod 827 b 991, show 827 % 991 = 827 by norm_num]
  have := Nat.mod_lt (827 * (b % 991)) (show 0 < 991 by norm_num)
  omega

theorem fr_le (r : ℕ) : fr r ≤ 495 := by unfold fr; omega

theorem part3 (b : ℕ) (hb : 8 ≤ b) :
    localMinimum b ↔ b%991 ∈ ([0,139,284,423,568,707,852] : List ℕ) := by
  unfold localMinimum
  rw [errlt b (b-6) (by omega) (by omega), errlt b (b+6) (by omega) (by omega)]
  by_cases hs : b < 2971
  · exact small b hs hb
  · rw [not_lt] at hs
    rw [gapF_big b (by omega), gapF_big (b-6) (by omega), gapF_big (b+6) (by omega),
      L1 _ _ _ (fr_le _) hs, L2 _ _ _ (fr_le _) hs,
      show (b-6)%991 = (b%991+985)%991 by omega, show (b+6)%991 = (b%991+6)%991 by omega]
    exact resid (b%991) (Nat.mod_lt _ (by norm_num))

theorem normv (b : ℕ) (r : Fin 6) (hr : r.val = b % 6) :
    ‖((5*(r.val:ℝ)/6 + 7*(b:ℝ)/(6*991) : ℝ) : UnitAddCircle)‖ =
      ((min (827*b%991) (991 - 827*b%991) : ℕ):ℝ)/991 := by
  have hx : (5*(r.val:ℝ)/6 + 7*(b:ℝ)/(6*991)) =
      ((827*b:ℕ):ℝ)/((991:ℕ):ℝ) - ((5*(b/6):ℕ):ℝ) := by
    have h := Nat.div_add_mod b 6
    have : (b:ℝ) = 6*((b/6:ℕ):ℝ) + ((b%6:ℕ):ℝ) := by exact_mod_cast h.symm
    rw [hr]
    push_cast
    rw [this]; ring
  rw [UnitAddCircle.norm_eq, hx, round_sub_natCast, Int.cast_sub, Int.cast_natCast, sub_sub_sub_cancel_right,
    abs_sub_round_div_natCast_eq]
  norm_num

theorem part2 (b : ℕ) (hb : 2 ≤ b) :
    err b = branch ⟨b%6, Nat.mod_lt _ (by decide)⟩ b := by
  rw [err_eq b hb]
  unfold branch
  rw [normv b _ rfl]
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  by_cases h6 : b ≤ 6
  · have e1 : gapF b = 991 - 164*b := by
      unfold gapF; interval_cases b <;> decide
    have e2 : min (827*b%991) (991 - 827*b%991) ≤ 991 - 164*b := by
      interval_cases b <;> decide
    have e3 : ((991 - 164*b : ℕ):ℝ) = 991 - 164*(b:ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e4 : ((min (827*b%991) (991 - 827*b%991) : ℕ):ℝ) ≤ 991 - 164*(b:ℝ) := by
      rw [← e3]; exact_mod_cast e2
    have e5 : ((min (827*b%991) (991 - 827*b%991) : ℕ):ℝ) / 991 ≤ 1 - 164*(b:ℝ)/991 := by
      rw [show (1:ℝ) - 164*b/991 = (991 - 164*b)/991 by ring]
      exact div_le_div_of_nonneg_right e4 (by norm_num)
    rw [e1, e3, max_eq_right e5]
    field_simp
  · have e1 : gapF b = min (827*b%991) (991 - 827*b%991) := by unfold gapF; omega
    have hneg : (1:ℝ) - 164*b/991 ≤ 0 := by
      have : (7:ℝ) ≤ b := by exact_mod_cast (show 7 ≤ b by omega)
      linarith
    rw [e1, max_eq_left (le_trans hneg (by positivity))]
    field_simp

theorem part1 (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    exact (continuous_norm.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop))).max
      (by fun_prop)
  · exact continuousOn_id
  · intro x hx; exact ne_of_gt hx

end OMA.P498751

theorem OMA.solution : type_of% @OMA.S_mo_498751.main :=
  ⟨OMA.P498751.part1, OMA.P498751.part2, OMA.P498751.part3⟩

