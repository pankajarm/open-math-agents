import OMAStatements.S_mo_186634_c2
import Mathlib

namespace P3c
open OMA.S_mo_186634_c2

theorem mk {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem inj {a b c d a' b' c' d' : ℤ} (h : !![a, b; c, d] = !![a', b'; c', d']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' :=
  ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 0,
    congrFun (congrFun h 1) 1⟩

theorem Tpow (n : ℕ) : T ^ n = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih => rw [pow_succ, ih, T]; simp [Matrix.mul_fin_two, add_comm]

theorem tr (a b : ℤ × ℤ) : (twist a * twist b).trace = 2 - idet a b ^ 2 := by
  simp only [twist, idet, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; ring

theorem zero (a b : ℤ × ℤ) (ha : IsCoprime a.1 a.2) (hb : IsCoprime b.1 b.2) (h : idet a b = 0) :
    Conj (twist a * twist b) (T ^ 2) := by
  obtain ⟨p, q⟩ := a
  obtain ⟨r, s⟩ := b
  simp only [idet] at *
  obtain ⟨m, n, hmn⟩ := ha
  have e1 : r = (r * m + s * n) * p := by linear_combination (-r) * hmn - n * h
  have e2 : s = (r * m + s * n) * q := by linear_combination (-s) * hmn + m * h
  generalize hc : r * m + s * n = c at e1 e2
  have hu : IsUnit c := hb.isUnit_of_dvd' ⟨p, e1⟩ ⟨q, e2⟩
  have hc2 : c * c = 1 := by rcases Int.isUnit_iff.1 hu with rfl | rfl <;> rfl
  have f : twist (r, s) = twist (p, q) := by
    have g1 : r * s = p * q := by rw [e1, e2]; linear_combination p * q * hc2
    have g2 : r * r = p * p := by rw [e1]; linear_combination p * p * hc2
    have g3 : s * s = q * q := by rw [e2]; linear_combination q * q * hc2
    simp only [twist, g1, g2, g3]
  rw [f, Tpow]
  refine ⟨!![p, -n; q, m], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hmn
  · simp only [twist, Matrix.mul_fin_two]
    apply mk
    · push_cast; ring
    · push_cast; linear_combination (2 * p) * hmn
    · push_cast; ring
    · push_cast; linear_combination (2 * q) * hmn

theorem one (a b : ℤ × ℤ) (h : idet a b = 1) : Conj (twist a * twist b) (T * U) := by
  obtain ⟨p, q⟩ := a
  obtain ⟨r, s⟩ := b
  simp only [idet] at *
  refine ⟨!![p, r; q, s], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination h
  · simp only [twist, T, U, Matrix.mul_fin_two]
    apply mk
    · linear_combination (-(p * s - q * r + 1) * p - r) * h
    · linear_combination p * h
    · linear_combination (-(p * s - q * r + 1) * q - s) * h
    · linear_combination q * h

theorem absone (a b : ℤ × ℤ) (h : |idet a b| = 1) : Conj (twist a * twist b) (T * U) := by
  rcases (abs_eq zero_le_one).1 h with h | h
  · exact one a b h
  · have : twist b = twist (-b.1, -b.2) := by simp [twist]
    rw [this]
    apply one
    simp only [idet] at *; linarith

theorem conjtr {M K : Matrix (Fin 2) (Fin 2) ℤ} (h : Conj M K) : M.trace = K.trace := by
  obtain ⟨P, hP, h⟩ := h
  have hu : IsUnit P.det := by rw [hP]; exact isUnit_one
  have : M = P * K * P⁻¹ := by rw [← h, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]

theorem notStar (a b : ℤ × ℤ) (n : ℕ) (hk : idet a b ≠ 0) (h : Conj (twist a * twist b) (-T ^ n)) :
    False := by
  obtain ⟨P, hP, h⟩ := h
  rw [Tpow] at h
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  generalize (n : ℤ) = m at *
  rw [Matrix.eta_fin_two P] at h hP
  generalize P 0 0 = x at *
  generalize P 0 1 = y at *
  generalize P 1 0 = z at *
  generalize P 1 1 = w at *
  obtain ⟨p, q⟩ := a
  obtain ⟨r, s⟩ := b
  rw [Matrix.det_fin_two_of] at hP
  have hN : -!![1, m; 0, 1] = !![-1, -m; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hN] at h
  simp only [twist, idet, Matrix.mul_fin_two] at h hk
  obtain ⟨h00, h01, h10, h11⟩ := inj h
  have hr : r = x * (w * r - y * s) + y * (x * s - z * r) := by linear_combination (-r) * hP
  have hs : s = z * (w * r - y * s) + w * (x * s - z * r) := by linear_combination (-s) * hP
  generalize w * r - y * s = u at hr hs
  generalize x * s - z * r = v at hr hs
  have key : -(p * s - q * r) ^ 2 = m * v ^ 2 := by
    subst hr hs
    linear_combination (x * u + y * v) * (u * h10 + v * h11) - (z * u + w * v) * (u * h00 + v * h01)
      + m * v ^ 2 * hP
  have : 0 < (p * s - q * r) ^ 2 := by positivity
  nlinarith [mul_nonneg hn (sq_nonneg v)]

end P3c

open OMA.S_mo_186634_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_186634_c2.main := by
  refine ⟨?_, fun a b ha hb => ⟨P3c.tr a b, ⟨?_, ?_⟩, P3c.zero a b ha hb, P3c.absone a b⟩⟩
  · intro v x
    ext i
    fin_cases i <;> simp [OMA.S_mo_186634_c2.twist, OMA.S_mo_186634_c2.idet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rintro ⟨K, hK, hc⟩
    have ht := P3c.conjtr hc
    rw [P3c.tr] at ht
    by_contra hlt
    have h4 : 4 ≤ idet a b ^ 2 := by
      rw [← sq_abs]; nlinarith
    rcases hK with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [P3c.Tpow, Matrix.trace_fin_two_of] at ht; omega
    · exact P3c.notStar a b n (by intro h; rw [h] at h4; norm_num at h4) hc
    all_goals
      first
      | (have : (T * U).trace = 1 := by decide
         omega)
      | (have : (T * U * T).trace = 0 := by decide
         omega)
      | (have : ((T * U) ^ 2).trace = -1 := by decide
         omega)
      | (have : ((T * U) ^ 4).trace = -1 := by decide
         omega)
      | (have : ((T * U * T) ^ 3).trace = 0 := by decide
         omega)
      | (have : ((T * U) ^ 5).trace = 1 := by decide
         omega)
  · intro h
    have h0 := abs_nonneg (idet a b)
    rcases (by omega : |idet a b| = 0 ∨ |idet a b| = 1) with h | h
    · exact ⟨_, Or.inl ⟨2, rfl⟩, P3c.zero a b ha hb (abs_eq_zero.1 h)⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), P3c.absone a b h⟩
