import OMAStatements.S_mo_275674
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_275674.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d
    constructor
    · intro h
      have h1 := h 1 0
      have h2 := h 0 1
      have h3 := h 1 1
      simp only [OMA.S_mo_275674.form] at h1 h2 h3
      have ha : a = 0 := by linarith
      have hd : d = 0 := by linarith
      have hc : c = -b := by linarith
      subst ha hd hc
      refine ⟨b, ?_, ?_⟩
      · intro x y u v
        simp only [OMA.S_mo_275674.form]
        ring
      · intro n x y u v
        simp only [OMA.S_mo_275674.form]
        ring
    · rintro ⟨k, hk, -⟩ x y
      rw [hk]
      ring
  · intro n m a b c d hn hm hab hcd h1 h2
    have key : (a*a + m*m*(b*b)) * (c*c + n*n*(d*d)) = 1 := by
      have e : (a*a + m*m*(b*b)) * (c*c + n*n*(d*d))
          = (a*c - m*b*n*d)^2 + (a*n*d + m*b*c)^2 := by ring
      rw [e, h1, h2]
      norm_num
    have hA : 0 ≤ a*a + m*m*(b*b) := by nlinarith [mul_self_nonneg a, mul_self_nonneg (m*b)]
    have hC : 0 ≤ c*c + n*n*(d*d) := by nlinarith [mul_self_nonneg c, mul_self_nonneg (n*d)]
    have hA1 := Int.eq_one_of_mul_eq_one_right hA key
    have hC1 := Int.eq_one_of_mul_eq_one_left hC key
    have hb : b = 0 := by
      by_contra hb
      have h0 : 0 < b*b := mul_self_pos.mpr hb
      have hmm : 4 ≤ m*m := by nlinarith
      have : 4 ≤ m*m*(b*b) := by nlinarith
      nlinarith [mul_self_nonneg a]
    have hd : d = 0 := by
      by_contra hd
      have h0 : 0 < d*d := mul_self_pos.mpr hd
      have hnn : 4 ≤ n*n := by nlinarith
      have : 4 ≤ n*n*(d*d) := by nlinarith
      nlinarith [mul_self_nonneg c]
    subst hb hd
    have haa : a*a = 1 := by linarith
    have hcc : c*c = 1 := by linarith
    obtain ⟨u1, v1, -, e1⟩ := hab 0 1
    obtain ⟨u2, v2, -, e2⟩ := hcd 0 1
    have hmn : m ∣ n := ⟨a*v1, by linear_combination (-n) * haa + a * e1⟩
    have hnm : n ∣ m := ⟨c*v2, by linear_combination (-m) * hcc + c * e2⟩
    exact Int.dvd_antisymm (by omega) (by omega) hnm hmn
