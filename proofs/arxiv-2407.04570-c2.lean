import OMAStatements.S_arxiv_2407_04570_c2
import Mathlib

namespace Z2P2407
open OMA.S_arxiv_2407_04570_c2

lemma ds_small (p x : ℕ) (hx : x < p) : digitSum p x = x := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · simp [digitSum]
  · simp [digitSum, Nat.digits_of_lt p x h.ne' hx]

lemma star_small (p e d : ℕ) (he : 0 < e) (hd : 0 < d) (h : e * d ≤ p - 1) :
    OMA.S_arxiv_2407_04570_c2.star p e d = e * d := by
  have hed : 0 < e * d := Nat.mul_pos he hd
  unfold OMA.S_arxiv_2407_04570_c2.star
  rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end Z2P2407

open OMA.S_arxiv_2407_04570_c2 Z2P2407 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04570_c2.main := by
  intro p d hp hd0 hdle h1 h2 hex
  simp only [pow_one, one_mul] at *
  have hp2 := hp.two_le
  have hpn2 : p ≠ 2 := by
    rintro rfl
    exact h1 (by rw [show (2:ℕ) - 1 = 1 from rfl, Nat.mod_one, Nat.mod_one])
  have hp9 : p ≠ 9 := by rintro rfl; norm_num at hp
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  -- p is odd
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := (Nat.prime_def.1 hp).2 2 ⟨k, by omega⟩
      omega
    · omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    interval_cases d <;> simp_all
  have hp5 : 5 ≤ p := by omega
  have hm1 : 1 % (p - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hd1 : d ≠ 1 := by rintro rfl; exact h1 rfl
  have hd2 : d ≠ 2 := by
    rintro rfl
    exact hex (Or.inl (ds_small p 2 (by omega)))
  have hdh : d ≠ (p + 1) / 2 := by rintro rfl; exact h2 rfl
  by_cases hbig : (p + 1) / 2 < d
  · refine ⟨1, by omega, by omega, ?_⟩
    rw [star_small p 1 d (by omega) hd0 (by omega), ds_small p 1 (by omega), one_mul,
      ds_small p d (by omega)]
    omega
  · set e := (p - 1) / d with he
    have hed : e * d ≤ p - 1 := Nat.div_mul_le_self _ _
    have hr : e * d + (p - 1) % d = p - 1 := by rw [he]; exact Nat.div_add_mod' (p - 1) d
    have hrl := Nat.mod_lt (p - 1) hd0
    have he2 : 2 ≤ e := by
      rw [he, Nat.le_div_iff_mul_le hd0]
      omega
    have hee : e ≤ e * d := Nat.le_mul_of_pos_right _ hd0
    refine ⟨e, by omega, by omega, ?_⟩
    rw [star_small p e d (by omega) hd0 hed, ds_small p e (by omega), ds_small p (e * d) (by omega)]
    set r := (p - 1) % d
    rcases Nat.lt_or_ge e 3 with h3 | h3
    · have : e = 2 := by omega
      rw [this] at hr ⊢
      rcases Nat.lt_or_ge d 4 with h4 | h4
      · have : d = 3 := by omega
        subst this
        omega
      · omega
    · have : 3 * (d - 2) ≤ e * (d - 2) := Nat.mul_le_mul_right _ h3
      have h' : e * d = e * (d - 2) + 2 * e := by
        rw [mul_comm 2 e, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
      omega
