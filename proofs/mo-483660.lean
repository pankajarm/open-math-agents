import OMAStatements.S_mo_483660
import Mathlib
-- Credit: @pankajarm

theorem quat_comm_x2 (q v : Quaternion ℝ) (hq : q.normSq = 1)
    (h : q * v * star q = v) : q * v = v * q := by
  have e : q * v * star q * q = v * q := by rw [h]
  rw [mul_assoc, Quaternion.star_mul_self, hq] at e
  simpa using e

theorem OMA.solution : type_of% @OMA.S_mo_483660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q v hq hv
    constructor
    · rw [Quaternion.normSq_def'] at hq
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hv]
      ring
    · rw [map_mul, map_mul, Quaternion.normSq_star, hq]; ring
  · intro q₁ q₂ v
    rw [star_mul]; simp only [mul_assoc]
  · intro q v₁ v₂ c
    constructor
    · rw [mul_add, add_mul]
    · rw [mul_smul_comm, smul_mul_assoc]
  · intro q hq
    constructor
    · intro h
      obtain ⟨u, u0, u1, u2, u3⟩ : ∃ u : Quaternion ℝ, u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
        ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
      obtain ⟨w, w0, w1, w2, w3⟩ : ∃ w : Quaternion ℝ, w.re = 0 ∧ w.imI = 0 ∧ w.imJ = 1 ∧ w.imK = 0 :=
        ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
      have hi := quat_comm_x2 q u hq (h _ u0)
      have hj := quat_comm_x2 q w hq (h _ w0)
      have i1 := congrArg (fun x : Quaternion ℝ => x.re) hi
      have i3 := congrArg (fun x : Quaternion ℝ => x.imJ) hi
      have i4 := congrArg (fun x : Quaternion ℝ => x.imK) hi
      have j1 := congrArg (fun x : Quaternion ℝ => x.re) hj
      have j4 := congrArg (fun x : Quaternion ℝ => x.imK) hj
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, u0, u1, u2, u3, w0, w1, w2, w3] at i1 i3 i4 j1 j4
      have hb : q.imI = 0 := by linarith
      have hc : q.imJ = 0 := by linarith
      have hd : q.imK = 0 := by linarith
      rw [Quaternion.normSq_def', hb, hc, hd] at hq
      have : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left
        apply Quaternion.ext
        · rw [Quaternion.re_one]; linarith
        · rw [Quaternion.imI_one, hb]
        · rw [Quaternion.imJ_one, hc]
        · rw [Quaternion.imK_one, hd]
      · right
        apply Quaternion.ext
        · rw [Quaternion.re_neg, Quaternion.re_one]; linarith
        · rw [Quaternion.imI_neg, Quaternion.imI_one, hb, neg_zero]
        · rw [Quaternion.imJ_neg, Quaternion.imJ_one, hc, neg_zero]
        · rw [Quaternion.imK_neg, Quaternion.imK_one, hd, neg_zero]
    · rintro (rfl | rfl) v _
      · rw [star_one, one_mul, mul_one]
      · rw [star_neg, star_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
