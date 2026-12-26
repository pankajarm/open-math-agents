import OMAStatements.S_mo_116122
import Mathlib

namespace OMA_H_S
open OMA.S_mo_116122

lemma frac (n d F G : ℝ) (hd : d ≠ 0) (hG : G ≠ 0) :
    n/d ≤ F/G ↔ 0 ≤ (F*d - n*G) * (d*G) := by
  have h : F/G - n/d = (F*d - n*G) * (d*G) / (d*G)^2 := by
    field_simp
  rw [← sub_nonneg, h]
  have : 0 < (d*G)^2 := by
    have := mul_ne_zero hd hG
    positivity
  constructor
  · intro h1
    have h2 := mul_nonneg h1 this.le
    rwa [div_mul_cancel₀ _ (ne_of_gt this)] at h2
  · intro h1
    exact div_nonneg h1 this.le

lemma Req (j a q : ℝ) (ha : a ≠ 0) (hD : D j a q ≠ 0) :
    R j a q = (a*(j-a)+q) / (a * D j a q) := by
  unfold R
  field_simp

lemma Riff (j a q t : ℝ) (ha : a ≠ 0) (hD : D j a q ≠ 0) :
    R j a q = t ↔ a*(j-a)+q = t * (a * D j a q) := by
  rw [Req j a q ha hD, div_eq_iff (mul_ne_zero ha hD)]

lemma disc (a q t : ℝ) (ha : a ≠ 0) :
    a^2 * delta a q t = (t*a^2+a)^2 - 4*(t*a)*(t*a*q + a^2 - q) := by
  unfold delta
  field_simp
  ring

lemma mem (a q : ℝ) (ha : a ≠ 0) (t : ℝ) : t ∈ rangeAt a q ↔
      0 ≤ delta a q t ∧ (q ≠ 0 ∨ (t ≠ 0 ∧ t ≠ 1/a)) := by
  constructor
  · rintro ⟨j, hD, h⟩
    rw [Riff j a q t ha hD] at h
    unfold D at h hD
    refine ⟨?_, ?_⟩
    · have h2 : a^2 * delta a q t = (2*(t*a)*j - (t*a^2+a))^2 := by
        rw [disc a q t ha]
        linear_combination (4*(t*a)) * h
      have : 0 < a^2 := by positivity
      exact nonneg_of_mul_nonneg_right (h2 ▸ sq_nonneg _) this
    · by_cases hq : q = 0
      · right
        subst hq
        rw [add_zero] at hD
        obtain ⟨hj, hja⟩ := mul_ne_zero_iff.mp hD
        have h3 : (a*(j-a)) * (1 - t*j) = 0 := by linear_combination h
        have h4 : t*j = 1 := by
          rcases mul_eq_zero.mp h3 with h5 | h5
          · exact absurd h5 (mul_ne_zero ha hja)
          · linarith
        refine ⟨?_, ?_⟩
        · intro h0; rw [h0] at h4; simp at h4
        · intro h0
          apply hja
          rw [h0] at h4
          field_simp at h4
          linarith
      · exact Or.inl hq
  · rintro ⟨hd, hc⟩
    by_cases hq : q = 0
    · rcases hc with hc | ⟨h0, h1⟩
      · exact absurd hq hc
      subst hq
      have hD : D (1/t) a 0 ≠ 0 := by
        unfold D
        rw [add_zero]
        refine mul_ne_zero (one_div_ne_zero h0) (sub_ne_zero.mpr ?_)
        intro h
        apply h1
        rw [← h, one_div_one_div]
      refine ⟨1/t, hD, ?_⟩
      rw [Riff _ _ _ _ ha hD]
      unfold D
      field_simp
      ring
    · have key : ∀ j, a*(j-a)+q = t * (a * (j*(j-a)+q)) → t ∈ rangeAt a q := by
        intro j h
        have hD : D j a q ≠ 0 := by
          intro h0
          unfold D at h0
          rw [h0, mul_zero, mul_zero] at h
          have h2 : q^2 = 0 := by
            linear_combination a^2 * h0 - (a*j - q) * h
          exact hq (pow_eq_zero_iff (two_ne_zero) |>.mp h2)
        exact ⟨j, hD, (Riff j a q t ha hD).mpr h⟩
      by_cases h0 : t = 0
      · apply key (a - q/a)
        subst h0
        field_simp
        ring
      · set s := Real.sqrt (delta a q t) with hs
        have hs2 : s^2 = delta a q t := Real.sq_sqrt hd
        apply key ((t*a^2+a + a*s) / (2*(t*a)))
        have h2 := disc a q t ha
        rw [← hs2] at h2
        field_simp
        field_simp at h2
        linear_combination (-1 : ℝ) * h2

end OMA_H_S

open OMA.S_mo_116122 in
theorem OMA.solution : type_of% @OMA.S_mo_116122.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S J A Q F G
    unfold valid test
    refine forall_congr' (fun x => forall_congr' (fun _ => forall_congr' (fun ha => forall_congr' (fun hD => ?_))))
    dsimp only
    refine and_congr_right (fun hG => ?_)
    rw [OMA_H_S.Req _ _ _ ha hD]
    exact OMA_H_S.frac _ _ _ _ (mul_ne_zero ha hD) hG
  · intro j a q ha hD
    have h : 1/a - R j a q = (j-a)^2 / (a * D j a q) := by
      rw [OMA_H_S.Req _ _ _ ha hD, div_sub_div _ _ ha (mul_ne_zero ha hD), div_eq_div_iff (mul_ne_zero ha (mul_ne_zero ha hD)) (mul_ne_zero ha hD)]
      unfold D
      ring
    rw [← sub_nonneg, h]
    have hne := mul_ne_zero ha hD
    constructor
    · intro h1
      by_cases hj : j = a
      · exact Or.inr hj
      left
      rcases lt_or_gt_of_ne hne with h2 | h2
      · have : 0 < (j-a)^2 := by
          have := sub_ne_zero.mpr hj
          positivity
        exact absurd h1 (not_le.mpr (div_neg_of_pos_of_neg this h2))
      · exact h2
    · rintro (h1 | h1)
      · exact div_nonneg (sq_nonneg _) h1.le
      · simp [h1]
  · intro a q ha
    refine ⟨OMA_H_S.mem a q ha, ?_⟩
    unfold envelope
    split_ifs with h1 h2
    · obtain ⟨hpos, hq⟩ := h1
      have hq0 : q ≠ 0 := by
        intro h; rw [h] at hq; nlinarith
      have hi : 0 < 1/a := one_div_pos.mpr hpos
      refine ⟨(OMA_H_S.mem a q ha _).mpr ⟨by simp [delta], Or.inl hq0⟩, fun t ht => ?_⟩
      have hd := ((OMA_H_S.mem a q ha t).mp ht).1
      unfold delta at hd
      by_contra hc
      push Not at hc
      have h3 : (a^2-4*q)*t - a < 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg (by linarith : a^2-4*q ≤ 0) (hi.trans hc).le
        linarith
      exact absurd hd (not_le.mpr (mul_neg_of_pos_of_neg (by linarith) h3))
    · obtain ⟨hneg, hq⟩ := h2
      have hq0 : q ≠ 0 := by
        intro h; rw [h] at hq; nlinarith
      have hk : 0 < 4*q - a^2 := by linarith
      have hM : (a^2-4*q) * (-a / (4*q - a^2)) - a = 0 := by
        have : -a / (4*q - a^2) * (4*q-a^2) = -a := div_mul_cancel₀ _ hk.ne'
        linear_combination (-1 : ℝ) * this
      have hM0 : 0 < -a / (4*q - a^2) := div_pos (by linarith) hk
      have hi : 1/a < 0 := one_div_neg.mpr hneg
      refine ⟨(OMA_H_S.mem a q ha _).mpr ⟨by unfold delta; rw [hM, mul_zero], Or.inl hq0⟩, fun t ht => ?_⟩
      have hd := ((OMA_H_S.mem a q ha t).mp ht).1
      unfold delta at hd
      by_contra hc
      push Not at hc
      have h3 : (a^2-4*q)*t - a < 0 := by
        have := mul_lt_mul_of_neg_left hc (by linarith : a^2-4*q < 0)
        linarith
      exact absurd hd (not_le.mpr (mul_neg_of_pos_of_neg (by linarith) h3))
    · intro B
      set t := |B| + |1/a| + |a/(a^2-4*q)| + 1 with ht
      have b1 := le_abs_self B
      have b2 := le_abs_self (1/a)
      have b3 := le_abs_self (a/(a^2-4*q))
      have n1 := abs_nonneg B
      have n2 := abs_nonneg (1/a)
      have n3 := abs_nonneg (a/(a^2-4*q))
      have t0 : 0 < t := by linarith
      have t1 : 1/a < t := by linarith
      refine ⟨t, (OMA_H_S.mem a q ha t).mpr ⟨?_, Or.inr ⟨t0.ne', t1.ne'⟩⟩, by linarith⟩
      unfold delta
      refine mul_nonneg (by linarith) ?_
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · have : 4*q ≤ a^2 := not_lt.mp (fun h => h2 ⟨hneg, h⟩)
        have := mul_nonneg (by linarith : 0 ≤ a^2-4*q) t0.le
        linarith
      · have : 4*q < a^2 := not_le.mp (fun h => h1 ⟨hpos, h⟩)
        have hk : 0 < a^2-4*q := by linarith
        have h4 : a/(a^2-4*q) < t := by linarith
        have := (div_lt_iff₀ hk).mp h4
        linarith
