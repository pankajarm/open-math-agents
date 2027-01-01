import OMAStatements.S_oeis_a139399_c2
import Mathlib

namespace WI139399

open OMA.S_oeis_a139399_c2

theorem f_eq_one {x : ℕ} (h : f x = 1) : x = 2 := by
  unfold f at h
  split_ifs at h <;> omega

theorem f_eq_two {x : ℕ} (h : f x = 2) : x = 4 := by
  unfold f at h
  split_ifs at h <;> omega

theorem f_one : f 1 = 4 := by simp [f]
theorem f_two : f 2 = 1 := by simp [f]
theorem f_four : f 4 = 2 := by simp [f]

theorem orbit_one (e : ℕ) : f^[e] 1 = 1 ∨ f^[e] 1 = 2 ∨ f^[e] 1 = 4 := by
  induction e with
  | zero => left; rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · rw [h, f_one]; right; right; rfl
    · rw [h, f_two]; left; rfl
    · rw [h, f_four]; right; left; rfl

theorem periodic_mul {x p : ℕ} (hp : f^[p] x = x) (q : ℕ) : f^[p * q] x = x := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]

/-- A point on a cycle from which 1 is reached lies in the orbit of 1. -/
theorem onCycle_reach {x d : ℕ} (hc : OnCycle x) (hd : f^[d] x = 1) :
    x = 1 ∨ x = 2 ∨ x = 4 := by
  obtain ⟨p, hp0, hp⟩ := hc
  have h1 : f^[p * d] x = x := periodic_mul hp d
  have h2 : p * d = (p * d - d) + d := by
    have : d ≤ p * d := Nat.le_mul_of_pos_left d hp0
    omega
  rw [h2, Function.iterate_add_apply, hd] at h1
  rw [← h1]
  exact orbit_one _

theorem key (n : ℕ) (hn : 2 < n) (h : ∃ k : ℕ, f^[k] n = 1) :
    (a n : ℤ) = A006577 n - 2 := by
  classical
  have hA : A006577 n = (Nat.find h : ℤ) := by
    unfold A006577
    rw [dif_pos h]
  have hs : f^[Nat.find h] n = 1 := Nat.find_spec h
  have hmin : ∀ k, f^[k] n = 1 → Nat.find h ≤ k := fun k hk => Nat.find_min' h hk
  generalize Nat.find h = s at hA hs hmin
  -- s ≥ 2
  have hs2 : 2 ≤ s := by
    rcases s with _ | _ | s
    · simp at hs; omega
    · have : f n = 1 := by simpa using hs
      have := f_eq_one this
      omega
    · omega
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have ht4 : f^[t] n = 4 := by
    have h1 : f (f (f^[t] n)) = 1 := by
      rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f]
      exact hs
    exact f_eq_two (f_eq_one h1)
  have hleast : IsLeast {k : ℕ | OnCycle (f^[k] n)} t := by
    constructor
    · show OnCycle (f^[t] n)
      rw [ht4]
      refine ⟨3, by norm_num, ?_⟩
      simp [Function.iterate_succ_apply', f_four, f_two, f_one]
    · intro j hj
      by_contra hlt
      have hjt : j < t := Nat.lt_of_not_le hlt
      have hd : f^[t + 2 - j] (f^[j] n) = 1 := by
        rw [← Function.iterate_add_apply]
        have : t + 2 - j + j = t + 2 := by omega
        rw [this]
        exact hs
      rcases onCycle_reach hj hd with h1 | h1 | h1
      · have := hmin j h1
        omega
      · have h3 : f^[j + 1] n = 1 := by
          rw [Function.iterate_succ_apply', h1, f_two]
        have := hmin (j + 1) h3
        omega
      · have h3 : f^[j + 2] n = 1 := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, f_four, f_two]
        have := hmin (j + 2) h3
        omega
  have ha : a n = t := hleast.csInf_eq
  rw [ha, hA]
  push_cast
  ring

end WI139399

theorem OMA.solution : type_of% @OMA.S_oeis_a139399_c2.main := by
  intro H n hn
  exact WI139399.key n hn (H n (by omega))
