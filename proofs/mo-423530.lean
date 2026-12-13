import OMAStatements.S_mo_423530
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w5c

open OMA.S_mo_423530

theorem part3 : ((∀ (F : Int × Int × Int) (u v w : Int × Int),
      (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2 else 0
       let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2 else 0
       nakagawaMul 2 (quadToForm F) uf vf 0 = (quadMul F u v).1 ∧
       nakagawaMul 2 (quadToForm F) uf vf 1 = (quadMul F u v).2) ∧
      quadMul F (1, 0) u = u ∧
      quadMul F u v = quadMul F v u ∧
      quadMul F (quadMul F u v) w = quadMul F u (quadMul F v w) ∧
      quadRingDisc F = quadDisc F) ∧
     (∀ (F : Int × Int × Int × Int) (u v w : Int × Int × Int),
      (let uf : Nat → Int := fun k => if k = 0 then u.1 else if k = 1 then u.2.1 else if k = 2 then u.2.2 else 0
       let vf : Nat → Int := fun k => if k = 0 then v.1 else if k = 1 then v.2.1 else if k = 2 then v.2.2 else 0
       nakagawaMul 3 (cubicToForm F) uf vf 0 = (cubicMul F u v).1 ∧
       nakagawaMul 3 (cubicToForm F) uf vf 1 = (cubicMul F u v).2.1 ∧
       nakagawaMul 3 (cubicToForm F) uf vf 2 = (cubicMul F u v).2.2) ∧
      cubicMul F (1, 0, 0) u = u ∧
      cubicMul F u v = cubicMul F v u ∧
      cubicMul F (cubicMul F u v) w = cubicMul F u (cubicMul F v w) ∧
      cubicRingDisc F = cubicDisc F)) := by
  constructor
  · rintro ⟨a, b, c⟩ ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨w1, w2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, quadToForm, quadMul]
      ring
    · simp [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, quadToForm, quadMul]
      ring
    · simp only [quadMul, Prod.mk.injEq]; constructor <;> ring
    · simp only [quadMul, Prod.mk.injEq]; constructor <;> ring
    · simp only [quadMul, Prod.mk.injEq]; constructor <;> ring
    · simp only [quadRingDisc, quadTrace, quadMul, quadDisc]; ring
  · rintro ⟨a, b, c, d⟩ ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ ⟨w0, w1, w2⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, cubicToForm, cubicMul]
      ring
    · simp [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, cubicToForm, cubicMul]
      ring
    · simp [nakagawaMul, sumNat, nakagawaBasisMul, basisVec, cubicToForm, cubicMul]
      ring
    · simp only [cubicMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    · simp only [cubicMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    · simp only [cubicMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
    · simp only [cubicRingDisc, cubicTrace, cubicMul, cubicDisc, det3]; ring

set_option maxHeartbeats 4000000 in
theorem discAct' (a b c d p q r s : ℤ) :
    cubicDisc (actCubic (a, b, c, d) (p, q, r, s)) = (p * s - q * r) ^ 6 * cubicDisc (a, b, c, d) := by
  simp only [cubicDisc, actCubic]
  ring

theorem discScale (m a b c d : ℤ) :
    cubicDisc (m * a, m * b, m * c, m * d) = m ^ 4 * cubicDisc (a, b, c, d) := by
  simp only [cubicDisc]; ring

theorem quad4 (a b c a' b' c' t m : ℤ) (hm : m ≠ 0)
    (hφ : ∀ u v : Int × Int, (fun u : Int × Int => (u.1 + u.2 * t, u.2 * m)) (quadMul (a, b, c) u v) =
      quadMul (a', b', c') ((fun u : Int × Int => (u.1 + u.2 * t, u.2 * m)) u)
        ((fun u : Int × Int => (u.1 + u.2 * t, u.2 * m)) v)) :
    quadDisc (a, b, c) = m * m * quadDisc (a', b', c') := by
  have h := hφ (0, 1) (0, 1)
  simp only [quadMul, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e2 : b = b' * m - 2 * t := by
    apply mul_left_cancel₀ hm
    linear_combination (-1 : ℤ) * h2
  subst e2
  simp only [quadDisc]
  linear_combination (4 : ℤ) * h1

theorem quad_mod4 (a b c : ℤ) : quadDisc (a, b, c) % 4 = 0 ∨ quadDisc (a, b, c) % 4 = 1 := by
  simp only [quadDisc]
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) * (k + k) - 4 * a * c = 4 * (k * k - a * c) := by ring
    rw [this]; simp
  · right
    have : (2 * k + 1) * (2 * k + 1) - 4 * a * c = 4 * (k * k + k - a * c) + 1 := by ring
    rw [this]
    generalize k * k + k - a * c = X
    omega

/-- matrix of multiplication -/
def mulMat (F : Int × Int × Int × Int) (u : Int × Int × Int) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(cubicMul F u (1, 0, 0)).1, (cubicMul F u (0, 1, 0)).1, (cubicMul F u (0, 0, 1)).1;
     (cubicMul F u (1, 0, 0)).2.1, (cubicMul F u (0, 1, 0)).2.1, (cubicMul F u (0, 0, 1)).2.1;
     (cubicMul F u (1, 0, 0)).2.2, (cubicMul F u (0, 1, 0)).2.2, (cubicMul F u (0, 0, 1)).2.2]

theorem trace_mulMat (F : Int × Int × Int × Int) (u : Int × Int × Int) :
    (mulMat F u).trace = cubicTrace F u := by
  simp [Matrix.trace, Fin.sum_univ_three, mulMat, cubicTrace]

set_option maxHeartbeats 2000000 in
theorem cubic4 (a b c d a' b' c' d' t1 b11 b12 t2 b21 b22 : ℤ)
    (hm : b11 * b22 - b12 * b21 ≠ 0)
    (hφ : ∀ u v : Int × Int × Int,
      (fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21, u.2.1 * b12 + u.2.2 * b22)) (cubicMul (a, b, c, d) u v) =
      cubicMul (a', b', c', d')
        ((fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21, u.2.1 * b12 + u.2.2 * b22)) u)
        ((fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21, u.2.1 * b12 + u.2.2 * b22)) v)) :
    cubicRingDisc (a, b, c, d) = (b11 * b22 - b12 * b21) * (b11 * b22 - b12 * b21) *
      cubicRingDisc (a', b', c', d') := by
  set φ := (fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21, u.2.1 * b12 + u.2.2 * b22)) with hφdef
  set m := b11 * b22 - b12 * b21 with hmdef
  let Bm : Matrix (Fin 3) (Fin 3) ℤ := !![1, t1, t2; 0, b11, b21; 0, b12, b22]
  have hdet : Bm.det = m := by
    simp [Bm, Matrix.det_fin_three, hmdef]; ring
  have hcomm : ∀ u, Bm * mulMat (a, b, c, d) u = mulMat (a', b', c', d') (φ u) * Bm := by
    rintro ⟨u0, u1, u2⟩
    have e0 := hφ (u0, u1, u2) (1, 0, 0)
    have e1 := hφ (u0, u1, u2) (0, 1, 0)
    have e2 := hφ (u0, u1, u2) (0, 0, 1)
    simp only [hφdef, cubicMul, Prod.mk.injEq] at e0 e1 e2
    obtain ⟨e00, e01, e02⟩ := e0
    obtain ⟨e10, e11, e12⟩ := e1
    obtain ⟨e20, e21, e22⟩ := e2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Bm, mulMat, Matrix.mul_apply, Fin.sum_univ_three, cubicMul, hφdef] <;>
      first
      | linear_combination e00 | linear_combination e01 | linear_combination e02
      | linear_combination e10 | linear_combination e11 | linear_combination e12
      | linear_combination e20 | linear_combination e21 | linear_combination e22
  have htr : ∀ u, cubicTrace (a, b, c, d) u = cubicTrace (a', b', c', d') (φ u) := by
    intro u
    rw [← trace_mulMat, ← trace_mulMat]
    apply mul_left_cancel₀ hm
    calc m * (mulMat (a, b, c, d) u).trace
        = ((Bm.adjugate * Bm) * mulMat (a, b, c, d) u).trace := by
          rw [Matrix.adjugate_mul, hdet, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
            smul_eq_mul]
      _ = (Bm.adjugate * (mulMat (a', b', c', d') (φ u) * Bm)).trace := by
          rw [Matrix.mul_assoc, hcomm]
      _ = (Bm * (Bm.adjugate * mulMat (a', b', c', d') (φ u))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = m * (mulMat (a', b', c', d') (φ u)).trace := by
          rw [← Matrix.mul_assoc, Matrix.mul_adjugate, hdet, Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_smul, smul_eq_mul]
  simp only [cubicRingDisc]
  simp only [htr, hφ]
  simp only [hφdef, cubicTrace, cubicMul, det3, hmdef]
  ring

theorem part4 : ((∀ (F G : Int × Int × Int) (t m : Int), m ≠ 0 →
      (let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
       (∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) →
       quadDisc F = m * m * quadDisc G ∧
       (isSquarefreeInt (quadDisc F) → m = 1 ∨ m = -1))) ∧
     (∀ (F G : Int × Int × Int × Int) (t1 b11 b12 t2 b21 b22 : Int),
      (let φ : Int × Int × Int → Int × Int × Int := fun u =>
         (u.1 + u.2.1 * t1 + u.2.2 * t2,
          u.2.1 * b11 + u.2.2 * b21,
          u.2.1 * b12 + u.2.2 * b22)
       let m := b11 * b22 - b12 * b21
       m ≠ 0 →
       (∀ u v, φ (cubicMul F u v) = cubicMul G (φ u) (φ v)) →
       cubicDisc F = m * m * cubicDisc G ∧
       (isSquarefreeInt (cubicDisc F) → m = 1 ∨ m = -1)))) := by
  have p3 := part3.2
  constructor
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ t m hm φ hφ
    have hd := quad4 a b c a' b' c' t m hm hφ
    exact ⟨hd, fun hs => hs.2 m ⟨_, hd⟩⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ t1 b11 b12 t2 b21 b22 φ m hm hφ
    have hd := cubic4 a b c d a' b' c' d' t1 b11 b12 t2 b21 b22 hm hφ
    rw [(p3 (a, b, c, d) 0 0 0).2.2.2.2, (p3 (a', b', c', d') 0 0 0).2.2.2.2] at hd
    exact ⟨hd, fun hs => hs.2 m ⟨_, hd⟩⟩

theorem part6 : (∀ (F : Int × Int × Int × Int) (x0 x1 x2 : Int),
      cubicPowerBasisDet F (x0, x1, x2) = evalCubicForm F x1 x2 ∧
      ((∃ k : Int, cubicPowerBasisDet F (x0, x1, x2) * k = 1) ↔
        (evalCubicForm F x1 x2 = 1 ∨ evalCubicForm F x1 x2 = -1))) := by
  rintro ⟨a, b, c, d⟩ x0 x1 x2
  have h : cubicPowerBasisDet (a, b, c, d) (x0, x1, x2) = evalCubicForm (a, b, c, d) x1 x2 := by
    simp only [cubicPowerBasisDet, cubicMul, det3, evalCubicForm]; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · rintro ⟨k, hk⟩
    exact Int.eq_one_or_neg_one_of_mul_eq_one hk
  · rintro (h1 | h1)
    · exact ⟨1, by rw [h1]; rfl⟩
    · exact ⟨-1, by rw [h1]; rfl⟩

theorem div_aux (m T1 T2 x1 y1 x2 y2 : ℤ) (hm : m ≠ 0)
    (h1 : m * m ∣ T1 * T1 + m * (x1 * T1 + y1 * T2))
    (h2 : m * m ∣ T2 * T2 + m * (x2 * T1 + y2 * T2)) : m ∣ T1 ∧ m ∣ T2 := by
  set g : ℤ := (Int.gcd T1 T2 : ℤ) with hg
  set d : ℤ := (Int.gcd m g : ℤ) with hd
  have hdm : d ∣ m := Int.gcd_dvd_left m g
  have hdg : d ∣ g := Int.gcd_dvd_right m g
  have hg1 : g ∣ T1 := Int.gcd_dvd_left T1 T2
  have hg2 : g ∣ T2 := Int.gcd_dvd_right T1 T2
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdm
    exact hm hdm
  have bez1 : d = m * Int.gcdA m g + g * Int.gcdB m g := Int.gcd_eq_gcd_ab m g
  have bez2 : g = T1 * Int.gcdA T1 T2 + T2 * Int.gcdB T1 T2 := Int.gcd_eq_gcd_ab T1 T2
  generalize Int.gcdA m g = A1 at bez1
  generalize Int.gcdB m g = B1 at bez1
  generalize Int.gcdA T1 T2 = A2 at bez2
  generalize Int.gcdB T1 T2 = B2 at bez2
  rw [bez2] at bez1
  obtain ⟨m', hm'⟩ := hdm
  obtain ⟨u1, hu1⟩ := hdg.trans hg1
  obtain ⟨u2, hu2⟩ := hdg.trans hg2
  set X := A1
  set Y := A2 * B1
  set Z := B2 * B1
  have hone : m' * X + u1 * Y + u2 * Z = 1 := by
    apply mul_left_cancel₀ hd0
    rw [mul_one]
    rw [hm', hu1, hu2] at bez1
    linear_combination -bez1
  have hdd : d * d ≠ 0 := mul_ne_zero hd0 hd0
  have k1 : m' ∣ u1 * u1 := by
    obtain ⟨e, he⟩ := h1
    have : m' * m' * e = u1 * u1 + m' * (x1 * u1 + y1 * u2) := by
      apply mul_left_cancel₀ hdd
      have : d * d * (m' * m' * e) = m * m * e := by rw [hm']; ring
      rw [this, ← he, hm', hu1, hu2]; ring
    have h' : u1 * u1 = m' * (m' * e - (x1 * u1 + y1 * u2)) := by linear_combination -this
    exact ⟨_, h'⟩
  have k2 : m' ∣ u2 * u2 := by
    obtain ⟨e, he⟩ := h2
    have : m' * m' * e = u2 * u2 + m' * (x2 * u1 + y2 * u2) := by
      apply mul_left_cancel₀ hdd
      have : d * d * (m' * m' * e) = m * m * e := by rw [hm']; ring
      rw [this, ← he, hm', hu1, hu2]; ring
    have h' : u2 * u2 = m' * (m' * e - (x2 * u1 + y2 * u2)) := by linear_combination -this
    exact ⟨_, h'⟩
  have k3 : m' ∣ 1 := by
    rw [← one_pow 3, ← hone]
    have : (m' * X + u1 * Y + u2 * Z) ^ 3 = m' * (X * (m' * X + u1 * Y + u2 * Z) ^ 2 +
        X * (u1 * Y + u2 * Z) * (m' * X + u1 * Y + u2 * Z) + X * (u1 * Y + u2 * Z) ^ 2) +
        (u1 * u1) * (Y * Y * (u1 * Y + 3 * u2 * Z)) + (u2 * u2) * (Z * Z * (3 * u1 * Y + u2 * Z)) := by
      ring
    rw [this]
    exact dvd_add (dvd_add (dvd_mul_right _ _) (k1.mul_right _)) (k2.mul_right _)
  have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one k3)
  rcases hu with h | h
  · subst h
    refine ⟨⟨u1, ?_⟩, ⟨u2, ?_⟩⟩
    · rw [hu1, hm', mul_one]
    · rw [hu2, hm', mul_one]
  · subst h
    refine ⟨⟨-u1, ?_⟩, ⟨-u2, ?_⟩⟩
    · rw [hu1, hm']; ring
    · rw [hu2, hm']; ring

set_option maxHeartbeats 4000000 in
theorem twist_hom (a b c d p q r s a' b' c' d' t1 t2 : ℤ) (hm : p * s - q * r ≠ 0)
    (hA : a * p * p * p + b * p * p * r + c * p * r * r + d * r * r * r = (p * s - q * r) * a')
    (hB : 3 * a * p * p * q + b * (2 * p * q * r + p * p * s) + c * (q * r * r + 2 * p * r * s) +
      3 * d * r * r * s = (p * s - q * r) * b')
    (hC : 3 * a * p * q * q + b * (q * q * r + 2 * p * q * s) + c * (2 * q * r * s + p * s * s) +
      3 * d * r * s * s = (p * s - q * r) * c')
    (hD : a * q * q * q + b * q * q * s + c * q * s * s + d * s * s * s = (p * s - q * r) * d')
    (h1 : -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s) = (p * s - q * r) * t1)
    (h2 : -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s)
      = (p * s - q * r) * t2)
    (u v : Int × Int × Int) :
    (fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * p + u.2.2 * q, u.2.1 * r + u.2.2 * s)) (cubicMul (a', b', c', d') u v) =
    cubicMul (a, b, c, d)
      ((fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * p + u.2.2 * q, u.2.1 * r + u.2.2 * s)) u)
      ((fun u : Int × Int × Int => (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * p + u.2.2 * q, u.2.1 * r + u.2.2 * s)) v) := by
  obtain ⟨u0, u1, u2⟩ := u
  obtain ⟨v0, v1, v2⟩ := v
  have hmQ : ((p : ℚ) * s - q * r) ≠ 0 := by exact_mod_cast hm
  have ea : (a' : ℚ) = (a * p * p * p + b * p * p * r + c * p * r * r + d * r * r * r) /
      (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast hA.symm
  have eb : (b' : ℚ) = (3 * a * p * p * q + b * (2 * p * q * r + p * p * s) +
      c * (q * r * r + 2 * p * r * s) + 3 * d * r * r * s) / (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast hB.symm
  have ec : (c' : ℚ) = (3 * a * p * q * q + b * (q * q * r + 2 * p * q * s) +
      c * (2 * q * r * s + p * s * s) + 3 * d * r * s * s) / (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast hC.symm
  have ed : (d' : ℚ) = (a * q * q * q + b * q * q * s + c * q * s * s + d * s * s * s) /
      (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast hD.symm
  have et1 : (t1 : ℚ) = -(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s) /
      (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast h1.symm
  have et2 : (t2 : ℚ) = -(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
      2 * d * r * s * s) / (p * s - q * r) := by
    rw [eq_div_iff hmQ]; rw [mul_comm]; exact_mod_cast h2.symm
  simp only [cubicMul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · qify
    rw [ea, eb, ec, ed, et1, et2]
    generalize hM : (p : ℚ) * s - q * r = M at hmQ ⊢
    field_simp
    subst hM
    ring

theorem part5 : ((∀ (F : Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      quadDisc (actQuad F γ) = Δ * Δ * quadDisc F ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ (φ ψ : Int × Int → Int × Int),
          φ (1, 0) = (1, 0) ∧
          (∀ u v, φ (quadMul (actQuad F γ) u v) = quadMul F (φ u) (φ v)) ∧
          (∀ u, ψ (φ u) = u) ∧ (∀ u, φ (ψ u) = u))) ∧
     (∀ (F : Int × Int × Int) (m : Int), 0 < m →
      ((∃ (G : Int × Int × Int) (t : Int),
        let φ : Int × Int → Int × Int := fun u => (u.1 + u.2 * t, u.2 * m)
        ∀ u v, φ (quadMul F u v) = quadMul G (φ u) (φ v)) ↔
       (m * m ∣ quadDisc F ∧
        ((quadDisc F / (m * m)) % 4 = 0 ∨ (quadDisc F / (m * m)) % 4 = 1)))) ∧
     (∀ (F : Int × Int × Int × Int) (γ : Int × Int × Int × Int),
      let Δ := γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1
      cubicDisc (actCubic F γ) = Δ * Δ * Δ * Δ * Δ * Δ * cubicDisc F ∧
      cubicActHom F γ (1, 0, 0) = (1, 0, 0) ∧
      (∀ u v, cubicActHom F γ (cubicMul (actCubic F γ) u v) =
        cubicMul F (cubicActHom F γ u) (cubicActHom F γ v)) ∧
      det3 (cubicActHom F γ (1, 0, 0)) (cubicActHom F γ (0, 1, 0)) (cubicActHom F γ (0, 0, 1)) =
        Δ * Δ * Δ ∧
      ((Δ = 1 ∨ Δ = -1) →
        ∃ ψ : Int × Int × Int → Int × Int × Int,
          (∀ u, ψ (cubicActHom F γ u) = u) ∧ (∀ u, cubicActHom F γ (ψ u) = u))) ∧
     (∀ (F G : Int × Int × Int × Int) (γ : Int × Int × Int × Int) (m : Int),
      0 < m → γ.1 * γ.2.2.2 - γ.2.1 * γ.2.2.1 = m →
      actCubic F γ = (m * G.1, m * G.2.1, m * G.2.2.1, m * G.2.2.2) →
      cubicDisc G = m * m * cubicDisc F ∧
      ∃ (t1 t2 : Int),
        let ψ : Int × Int × Int → Int × Int × Int := fun u =>
          (u.1 + u.2.1 * t1 + u.2.2 * t2,
           u.2.1 * γ.1 + u.2.2 * γ.2.1,
           u.2.1 * γ.2.2.1 + u.2.2 * γ.2.2.2)
        ψ (1, 0, 0) = (1, 0, 0) ∧
        (∀ u v, ψ (cubicMul G u v) = cubicMul F (ψ u) (ψ v)) ∧
        det3 (ψ (1, 0, 0)) (ψ (0, 1, 0)) (ψ (0, 0, 1)) = m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- quadratic GL2
    rintro ⟨a, b, c⟩ ⟨p, q, r, s⟩ Δ
    have hdisc : quadDisc (actQuad (a, b, c) (p, q, r, s)) =
        Δ * Δ * quadDisc (a, b, c) := by
      simp only [quadDisc, actQuad, Δ]; ring
    refine ⟨hdisc, fun hΔ => ?_⟩
    have hΔ2 : (p * s - q * r) * (p * s - q * r) = 1 := by
      rcases hΔ with h | h <;> simp only [Δ] at h <;> rw [h] <;> norm_num
    obtain ⟨t, ht⟩ : ∃ t, b - (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) = 2 * t := by
      rcases hΔ with h | h <;> simp only [Δ] at h
      · exact ⟨-(a * p * q + b * q * r + c * r * s), by linear_combination (-b) * h⟩
      · exact ⟨b - (a * p * q + b * q * r + c * r * s), by linear_combination (-b) * h⟩
    refine ⟨fun u => (u.1 + u.2 * t, u.2), fun u => (u.1 - u.2 * t, u.2), by simp, ?_, ?_, ?_⟩
    · rintro ⟨u1, u2⟩ ⟨v1, v2⟩
      have hX : (a * p * p + b * p * r + c * r * r) * (a * q * q + b * q * s + c * s * s) -
          a * c - t * t + b * t = 0 := by
        have h4 : 4 * ((a * p * p + b * p * r + c * r * r) * (a * q * q + b * q * s + c * s * s) -
          a * c - t * t + b * t) = 0 := by
          linear_combination (-((2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) + b - 2 * t))
            * ht - (b * b - 4 * a * c) * hΔ2
        linarith
      simp only [quadMul, actQuad, Prod.mk.injEq]
      constructor
      · linear_combination (-(u2 * v2)) * hX + u2 * v2 * t * ht
      · linear_combination (u2 * v2) * ht
    · rintro ⟨u1, u2⟩; simp
    · rintro ⟨u1, u2⟩; simp
  · -- quadratic overorder criterion
    rintro ⟨a, b, c⟩ m hm
    constructor
    · intro hex
      obtain ⟨G, t, hφ⟩ := hex
      obtain ⟨a', b', c'⟩ := G
      have hd := quad4 a b c a' b' c' t m hm.ne' hφ
      have hmm : m * m ≠ 0 := mul_ne_zero hm.ne' hm.ne'
      refine ⟨⟨_, hd⟩, ?_⟩
      rw [hd, Int.mul_ediv_cancel_left _ hmm]
      exact quad_mod4 a' b' c'
    · rintro ⟨⟨D', hD'⟩, hmod⟩
      have hmm : m * m ≠ 0 := mul_ne_zero hm.ne' hm.ne'
      rw [hD', Int.mul_ediv_cancel_left _ hmm] at hmod
      simp only [quadDisc] at hD'
      have hb2 : (b * b - 4 * a * c) % 2 = b % 2 := by
        obtain ⟨k, hk⟩ := Int.even_mul_pred_self b
        have e : b * b - 4 * a * c = b + 2 * (k - 2 * a * c) := by linear_combination hk
        rw [e]; generalize k - 2 * a * c = X; omega
      have hpar : ∃ k t a' : ℤ, 2 * t + b = m * k ∧ 4 * a' = k * k - D' := by
        rcases hmod with h0 | h1
        · have hDe : D' = 2 * (D' / 2) := by omega
          have hbe : b % 2 = 0 := by
            rw [← hb2, hD', hDe]
            have : m * m * (2 * (D' / 2)) = 2 * (m * m * (D' / 2)) := by ring
            rw [this]; simp
          refine ⟨0, (-b) / 2, -(D' / 4), ?_, ?_⟩
          · omega
          · omega
        · have hDo : D' = 2 * (D' / 2) + 1 := by omega
          have hbm : b % 2 = m % 2 := by
            rw [← hb2, hD', hDo]
            obtain ⟨k, hk⟩ := Int.even_mul_pred_self m
            have : m * m * (2 * (D' / 2) + 1) = m + 2 * (m * m * (D' / 2) + k) := by
              linear_combination hk
            rw [this]; generalize m * m * (D' / 2) + k = X; omega
          refine ⟨1, (m - b) / 2, (1 - D') / 4, ?_, ?_⟩
          · omega
          · omega
      obtain ⟨k, t, a', hk, ha'⟩ := hpar
      have hX : a' * m * m - t * t - b * t - a * c = 0 := by
        have : 4 * (a' * m * m - t * t - b * t - a * c) = 0 := by
          linear_combination (m * m) * ha' - (2 * t + b + m * k) * hk + hD'
        linarith
      refine ⟨(a', k, 1), t, ?_⟩
      intro φ u v
      obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      simp only [φ, quadMul, Prod.mk.injEq]
      constructor
      · linear_combination (u2 * v2) * hX
      · linear_combination (-(u2 * v2 * m)) * hk
  · -- cubic M2 action
    rintro ⟨a, b, c, d⟩ ⟨p, q, r, s⟩ Δ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [cubicDisc, actCubic, Δ]; ring
    · simp [cubicActHom]
    · rintro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩
      simp only [cubicActHom, cubicMul, actCubic, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · simp only [det3, cubicActHom, Δ]; ring
    · intro hΔ
      have hΔ2 : (p * s - q * r) * (p * s - q * r) = 1 := by
        rcases hΔ with h | h <;> simp only [Δ] at h <;> rw [h] <;> norm_num
      refine ⟨fun w => (w.1 - (s * w.2.1 - q * w.2.2) *
          (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) -
          (p * w.2.2 - r * w.2.1) * (-(2 * a * p * q * q + b * p * q * s + b * q * q * r +
            2 * c * q * r * s + 2 * d * r * s * s)),
          s * w.2.1 - q * w.2.2, p * w.2.2 - r * w.2.1), ?_, ?_⟩
      · rintro ⟨u0, u1, u2⟩
        simp only [cubicActHom, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · linear_combination (u1 * (a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s) +
            u2 * (2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
              2 * d * r * s * s)) * hΔ2
        · linear_combination u1 * hΔ2
        · linear_combination u2 * hΔ2
      · rintro ⟨w0, w1, w2⟩
        simp only [cubicActHom, Prod.mk.injEq]
        refine ⟨by ring, ?_, ?_⟩
        · linear_combination w1 * hΔ2
        · linear_combination w2 * hΔ2
  · -- twisted overorder
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨p, q, r, s⟩ m hm hΔ hFG
    simp only at hΔ
    have hdA := (discAct' a b c d p q r s)
    rw [hFG] at hdA
    simp only [actCubic, Prod.mk.injEq] at hFG
    obtain ⟨hA, hB, hC, hD⟩ := hFG
    subst hΔ
    rw [discScale] at hdA
    have hm0 : p * s - q * r ≠ 0 := hm.ne'
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 4 hm0)
      linear_combination hdA
    · have R1 : (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) *
          (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) +
          (p * s - q * r) * (b' * (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) +
          (-a') * (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
            2 * d * r * s * s))) = (p * s - q * r) * (p * s - q * r) *
          (2 * a * d * p * r + b * d * r * r) := by
        linear_combination
          (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s))
            * hA - (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) * hB
      have R2 : (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
            2 * d * r * s * s)) * (-(2 * a * p * q * q + b * p * q * s + b * q * q * r +
            2 * c * q * r * s + 2 * d * r * s * s)) +
          (p * s - q * r) * (d' * (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) +
          c' * (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
            2 * d * r * s * s))) = (p * s - q * r) * (p * s - q * r) *
          (2 * a * d * q * s + b * d * s * s - b' * d') := by
        linear_combination
          (-(-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s)) - (p * s - q * r) * b')
            * hD - (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s +
              2 * d * r * s * s)) * hC - (a * q * q * q + b * q * q * s + c * q * s * s +
              d * s * s * s) * hB
      obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := div_aux (p * s - q * r)
        (-(a * p * p * q + b * p * q * r + c * q * r * r + d * r * r * s))
        (-(2 * a * p * q * q + b * p * q * s + b * q * q * r + 2 * c * q * r * s + 2 * d * r * s * s))
        b' (-a') d' c' hm0 ⟨_, R1⟩ ⟨_, R2⟩
      refine ⟨t1, t2, by simp, ?_, ?_⟩
      · exact twist_hom a b c d p q r s a' b' c' d' t1 t2 hm0 hA hB hC hD ht1 ht2
      · simp only [det3]; ring

theorem sumNat_eq (n : ℕ) (g : ℕ → ℤ) : sumNat 0 (· + ·) n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem bm_symm (n : ℕ) (F : ℕ → ℤ) (i j : ℕ) :
    nakagawaBasisMul n F i j = nakagawaBasisMul n F j i := by
  unfold nakagawaBasisMul
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; rfl
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp only [hi, hj, if_false]
    rcases Nat.lt_or_ge i j with h | h
    · have h1 : i ≤ j := h.le
      have h2 : ¬ j ≤ i := by omega
      simp only [h1, h2, if_true, if_false]
    · by_cases h' : i ≤ j
      · have : i = j := le_antisymm h' h
        subst this; rfl
      · simp only [h, h', if_true, if_false]

theorem mulK (n : ℕ) (F u v : ℕ → ℤ) (k : ℕ) : nakagawaMul n F u v k =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * v j * nakagawaBasisMul n F i j k := by
  unfold nakagawaMul
  rw [sumNat_eq]
  congr 1; funext i; rw [sumNat_eq]

theorem part1a : (∀ (n : Nat) (F : Nat → Int) (u v : Nat → Int), 2 ≤ n →
      (∀ k, k < n → nakagawaMul n F nakagawaOne u k = u k) ∧
      (∀ k, k < n → nakagawaMul n F u nakagawaOne k = u k) ∧
      (∀ k, k < n → nakagawaMul n F u v k = nakagawaMul n F v u k)) := by
  intro n F u v hn
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k _ => ?_⟩
  · rw [mulK, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single k]
      · simp [nakagawaOne, basisVec, nakagawaBasisMul]
      · intro j _ hj; simp [nakagawaOne, basisVec, nakagawaBasisMul]; intro h; exact absurd h.symm hj
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · intro i _ hi; simp [nakagawaOne, basisVec, hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [mulK, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single 0]
      · by_cases hk0 : k = 0
        · subst hk0; simp [nakagawaOne, basisVec, nakagawaBasisMul]
        · simp [nakagawaOne, basisVec, nakagawaBasisMul, hk0]
      · intro j _ hj; simp [nakagawaOne, basisVec, hj]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = 0
      · subst hj
        by_cases hi0 : i = 0
        · subst hi0; simp [nakagawaOne, basisVec, nakagawaBasisMul]; omega
        · simp [nakagawaOne, basisVec, nakagawaBasisMul, hi0]; omega
      · simp [nakagawaOne, basisVec, hj]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [mulK, mulK, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [bm_symm n F i j]; ring

theorem prodNat_succ (c : ℤ) (n : ℕ) :
    prodNat (n + 1) (fun k => if k = 0 then 1 else c) = c ^ n := by
  induction n with
  | zero => simp [prodNat]
  | succ n ih =>
    show prodNat (n + 1) (fun k => if k = 0 then 1 else c) * (if n + 1 = 0 then 1 else c) = _
    rw [ih]; simp [pow_succ]

theorem scale_term (n : ℕ) (F : ℕ → ℤ) (c : ℤ) (i j k : ℕ) :
    (if k = 0 then 1 else c) * nakagawaBasisMul n (scaleForm c F) i j k =
    (if i = 0 then 1 else c) * (if j = 0 then 1 else c) * nakagawaBasisMul n F i j k := by
  unfold nakagawaBasisMul scaleForm basisVec
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; by_cases hk : k = 0 <;> simp [hk]
  · subst hi; by_cases hk : k = j <;> simp [hj, hk]
  · subst hj; by_cases hk : k = i <;> simp [hi, hk]
  · simp only [hi, hj, if_false]
    split_ifs <;> ring

theorem part2 : (∀ (n : Nat) (F : Nat → Int) (c : Int), 2 ≤ n →
      (∀ k, k < n → scaleEmbed c nakagawaOne k = nakagawaOne k) ∧
      (∀ u v k, k < n → scaleEmbed c (vecAdd u v) k = vecAdd (scaleEmbed c u) (scaleEmbed c v) k) ∧
      (∀ u v k, k < n → scaleEmbed c (nakagawaMul n (scaleForm c F) u v) k =
        nakagawaMul n F (scaleEmbed c u) (scaleEmbed c v) k) ∧
      prodNat n (fun k => if k = 0 then 1 else c) = c ^ (n - 1)) := by
  intro n F c hn
  refine ⟨fun k _ => ?_, fun u v k _ => ?_, fun u v k _ => ?_, ?_⟩
  · by_cases hk : k = 0 <;> simp [scaleEmbed, nakagawaOne, basisVec, hk]
  · by_cases hk : k = 0 <;> simp [scaleEmbed, vecAdd, hk]; ring
  · have e : scaleEmbed c (nakagawaMul n (scaleForm c F) u v) k =
        (if k = 0 then 1 else c) * nakagawaMul n (scaleForm c F) u v k := by
      by_cases hk : k = 0 <;> simp [scaleEmbed, hk]
    rw [e, mulK, mulK, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    have hs : ∀ (w : ℕ → ℤ) (i : ℕ), scaleEmbed c w i = (if i = 0 then 1 else c) * w i := by
      intro w i; by_cases hi : i = 0 <;> simp [scaleEmbed, hi]
    rw [hs u i, hs v j]
    have := scale_term n F c i j k
    calc (if k = 0 then 1 else c) * (u i * v j * nakagawaBasisMul n (scaleForm c F) i j k)
        = u i * v j * ((if k = 0 then 1 else c) * nakagawaBasisMul n (scaleForm c F) i j k) := by
          ring
      _ = _ := by rw [this]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [prodNat_succ]; simp

end OMA.X209w5c


namespace OMA.X209w5d

open OMA.S_mo_423530 Finset

section Gen

variable {R : Type} [CommRing R]

/-- the partial polynomials -/
def Pk (g : ℕ → R) (θ : R) (k : ℕ) : R := ∑ r ∈ range k, g r * θ ^ (k - r)

theorem Pk_zero (g : ℕ → R) (θ : R) : Pk g θ 0 = 0 := by simp [Pk]

theorem Pk_succ (g : ℕ → R) (θ : R) (k : ℕ) : Pk g θ (k + 1) = θ * Pk g θ k + g k * θ := by
  unfold Pk
  rw [sum_range_succ, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro r hr
    rw [mem_range] at hr
    rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ]; ring
  · simp

theorem conv_aux (g : ℕ → R) (m h : ℕ) :
    (∑ p ∈ antidiagonal m, g p.1 * g (h + 1 + p.2)) - ∑ p ∈ antidiagonal m, g (h + p.1) * g (1 + p.2)
      = g (h + m + 1) * g 0 - g (m + 1) * g h := by
  have T1 := Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => g p.1 * g (h + p.2)) (n := m)
  have T2 := Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => g p.1 * g (h + p.2)) (n := m)
  have S2 : ∑ p ∈ antidiagonal m, g (h + p.1) * g (1 + p.2) =
      ∑ p ∈ antidiagonal m, g (p.1 + 1) * g (h + p.2) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    apply sum_congr rfl; intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]; rw [mul_comm, add_comm 1 p.1]
  have S1 : ∑ p ∈ antidiagonal m, g p.1 * g (h + 1 + p.2) =
      ∑ p ∈ antidiagonal m, g p.1 * g (h + (p.2 + 1)) := by
    apply sum_congr rfl; intro p _; rw [show h + 1 + p.2 = h + (p.2 + 1) by omega]
  simp only at T1 T2
  rw [S1, S2]
  rw [show h + (m + 1) = h + m + 1 by omega] at T1
  rw [add_zero] at T2
  linear_combination T1 - T2

theorem core (g : ℕ → R) (θ : R) (m h : ℕ) :
    Pk g θ (m + 1) * Pk g θ h = ∑ p ∈ antidiagonal m,
      (g p.1 * Pk g θ (h + 1 + p.2) - g (h + p.1) * Pk g θ (1 + p.2)) := by
  induction m with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, sum_singleton, add_zero]
    rw [Pk_succ, Pk_succ, Pk_zero]; ring
  | succ m ih =>
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [add_zero]
    have e : ∀ p : ℕ × ℕ, g p.1 * Pk g θ (h + 1 + (p.2 + 1)) - g (h + p.1) * Pk g θ (1 + (p.2 + 1))
        = θ * (g p.1 * Pk g θ (h + 1 + p.2) - g (h + p.1) * Pk g θ (1 + p.2)) +
          θ * (g p.1 * g (h + 1 + p.2) - g (h + p.1) * g (1 + p.2)) := by
      intro p
      rw [show h + 1 + (p.2 + 1) = (h + 1 + p.2) + 1 by omega,
        show 1 + (p.2 + 1) = (1 + p.2) + 1 by omega, Pk_succ, Pk_succ]; ring
    simp only [e, sum_add_distrib, ← mul_sum, ← ih, sum_sub_distrib]
    rw [conv_aux]
    rw [Pk_succ g θ (m + 1), Pk_succ g θ h, show 1 = 0 + 1 by rfl, Pk_succ g θ 0, Pk_zero]
    rw [show h + (m + 1) = h + m + 1 by omega]
    ring

end Gen

section Key

variable {R : Type} [CommRing R]

theorem conv1 (G f : ℕ → R) (m h M : ℕ) (hM : m + 1 + h < M) :
    ∑ p ∈ antidiagonal m, G p.1 * f (h + 1 + p.2) =
      ∑ K ∈ range M, (if h < K ∧ K ≤ m + 1 + h then G (m + 1 + h - K) else 0) * f K := by
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  apply sum_nbij' (fun p => h + 1 + p.2) (fun K => (m + 1 + h - K, K - (h + 1)))
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp; simp only [mem_filter, mem_range]; omega
  · intro K hK; simp only [mem_filter, mem_range] at hK; simp only [HasAntidiagonal.mem_antidiagonal]; omega
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp; ext <;> simp <;> omega
  · intro K hK; simp only [mem_filter, mem_range] at hK; simp only; omega
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp
    rw [show m + 1 + h - (h + 1 + p.2) = p.1 by omega]

theorem conv2 (G f : ℕ → R) (m h M : ℕ) (hM : m + 1 + h < M) :
    ∑ p ∈ antidiagonal m, G (h + p.1) * f (1 + p.2) =
      ∑ K ∈ range M, (if 1 ≤ K ∧ K ≤ m + 1 then G (m + 1 + h - K) else 0) * f K := by
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter]
  apply sum_nbij' (fun p => 1 + p.2) (fun K => (m + 1 - K, K - 1))
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp; simp only [mem_filter, mem_range]; omega
  · intro K hK; simp only [mem_filter, mem_range] at hK; simp only [HasAntidiagonal.mem_antidiagonal]; omega
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp; ext <;> simp <;> omega
  · intro K hK; simp only [mem_filter, mem_range] at hK; simp only; omega
  · intro p hp; simp only [HasAntidiagonal.mem_antidiagonal] at hp
    rw [show m + 1 + h - (1 + p.2) = h + p.1 by omega]

/-- truncated coefficients -/
def gT (n : ℕ) (Fz : ℕ → ℤ) (r : ℕ) : R := if r ≤ n then (Fz r : R) else 0

/-- omega elements -/
def om (Fz : ℕ → ℤ) (θ : R) (k : ℕ) : R :=
  if k = 0 then 1 else ∑ r ∈ range k, (Fz r : R) * θ ^ (k - r)

theorem om_eq (n : ℕ) (Fz : ℕ → ℤ) (θ : R) (k : ℕ) (hk : k ≠ 0) (hkn : k ≤ n) :
    om Fz θ k = Pk (gT n Fz) θ k := by
  simp only [om, hk, if_false, Pk, gT]
  apply sum_congr rfl; intro r hr; rw [mem_range] at hr
  rw [if_pos (by omega)]

theorem Pk_n (n : ℕ) (Fz : ℕ → ℤ) (θ : R)
    (hF : ∑ r ∈ range (n + 1), (Fz r : R) * θ ^ (n - r) = 0) :
    Pk (gT n Fz) θ n = -(Fz n : R) := by
  rw [sum_range_succ] at hF
  simp only [Nat.sub_self, pow_zero, mul_one] at hF
  have : Pk (gT n Fz) θ n = ∑ r ∈ range n, (Fz r : R) * θ ^ (n - r) := by
    simp only [Pk, gT]; apply sum_congr rfl; intro r hr; rw [mem_range] at hr
    rw [if_pos (by omega)]
  rw [this]; linear_combination hF

theorem Pk_big (n : ℕ) (Fz : ℕ → ℤ) (θ : R)
    (hF : ∑ r ∈ range (n + 1), (Fz r : R) * θ ^ (n - r) = 0) (K : ℕ) (hK : n < K) :
    Pk (gT n Fz) θ K = 0 := by
  unfold Pk
  rw [← sum_range_add_sum_Ico _ (show n + 1 ≤ K by omega)]
  have e2 : ∑ r ∈ Ico (n + 1) K, gT n Fz r * θ ^ (K - r) = 0 := by
    apply sum_eq_zero; intro r hr; rw [mem_Ico] at hr
    simp only [gT, if_neg (show ¬ r ≤ n by omega), zero_mul]
  have e1 : ∑ r ∈ range (n + 1), gT n Fz r * θ ^ (K - r) =
      θ ^ (K - n) * ∑ r ∈ range (n + 1), (Fz r : R) * θ ^ (n - r) := by
    rw [mul_sum]; apply sum_congr rfl; intro r hr; rw [mem_range] at hr
    simp only [gT, if_pos (show r ≤ n by omega)]
    rw [show K - r = (K - n) + (n - r) by omega, pow_add]; ring
  rw [e1, e2, hF]; simp

theorem Bval (n : ℕ) (Fz : ℕ → ℤ) (l h k : ℕ) (hl : l ≠ 0) (hh : h ≠ 0) (hlh : l ≤ h) :
    nakagawaBasisMul n Fz l h k =
      if k = 0 then (if l + h ≥ n then -(Fz (l + h - n) * Fz n) else 0)
      else if k ≤ l ∧ k + n ≥ l + h then -(Fz (l + h - k))
      else if h < k ∧ k < n ∧ k ≤ l + h then Fz (l + h - k)
      else 0 := by
  simp [nakagawaBasisMul, hl, hh, hlh]

theorem key_lh (n : ℕ) (Fz : ℕ → ℤ) (θ : R)
    (hF : ∑ r ∈ range (n + 1), (Fz r : R) * θ ^ (n - r) = 0) (l h : ℕ) (hl : l ≠ 0)
    (hlh : l ≤ h) (hn : h < n) :
    ∑ k ∈ range n, (nakagawaBasisMul n Fz l h k : R) * om Fz θ k = om Fz θ l * om Fz θ h := by
  have hh : h ≠ 0 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  set s := m + 1 + h with hs
  set M := 2 * n + 1 with hM
  rw [om_eq n Fz θ _ hl (by omega), om_eq n Fz θ _ hh hn.le, core, sum_sub_distrib,
    conv1 _ _ m h M (by omega), conv2 _ _ m h M (by omega), ← sum_sub_distrib]
  simp_rw [← sub_mul]
  set c : ℕ → R := fun K => (if h < K ∧ K ≤ m + 1 + h then gT n Fz (m + 1 + h - K) else 0) -
    (if 1 ≤ K ∧ K ≤ m + 1 then gT n Fz (m + 1 + h - K) else 0) with hc
  show _ = ∑ K ∈ range M, c K * Pk (gT n Fz) θ K
  rw [← sum_range_add_sum_Ico _ (show n + 1 ≤ M by omega), sum_range_succ]
  have hz : ∑ K ∈ Ico (n + 1) M, c K * Pk (gT n Fz) θ K = 0 := by
    apply sum_eq_zero; intro K hK; rw [mem_Ico] at hK
    rw [Pk_big n Fz θ hF K (by omega), mul_zero]
  rw [hz, add_zero, Pk_n n Fz θ hF]
  have hterm : ∀ k ∈ range n, (nakagawaBasisMul n Fz (m + 1) h k : R) * om Fz θ k =
      c k * Pk (gT n Fz) θ k + if k = 0 then (nakagawaBasisMul n Fz (m + 1) h 0 : R) else 0 := by
    intro k hk; rw [mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0; simp [om, Pk_zero]
    · rw [om_eq n Fz θ k hk0 hk.le, if_neg hk0, add_zero]
      congr 1
      rw [Bval n Fz (m + 1) h k hl hh hlh, if_neg hk0]
      simp only [hc, gT]
      by_cases hA : k ≤ m + 1
      · rw [if_neg (show ¬ (h < k ∧ k ≤ m + 1 + h) by omega), if_pos (show 1 ≤ k ∧ k ≤ m + 1 by omega)]
        by_cases h4 : m + 1 + h - k ≤ n
        · rw [if_pos (show k ≤ m + 1 ∧ k + n ≥ m + 1 + h by omega), if_pos h4]; push_cast; ring
        · rw [if_neg (show ¬ (k ≤ m + 1 ∧ k + n ≥ m + 1 + h) by omega),
            if_neg (show ¬ (h < k ∧ k < n ∧ k ≤ m + 1 + h) by omega), if_neg h4]; simp
      · rw [if_neg (show ¬ (1 ≤ k ∧ k ≤ m + 1) by omega),
          if_neg (show ¬ (k ≤ m + 1 ∧ k + n ≥ m + 1 + h) by omega)]
        by_cases hB : h < k ∧ k ≤ m + 1 + h
        · rw [if_pos (show h < k ∧ k ≤ m + 1 + h by omega),
            if_pos (show h < k ∧ k < n ∧ k ≤ m + 1 + h by omega),
            if_pos (show m + 1 + h - k ≤ n by omega)]; simp
        · rw [if_neg (show ¬ (h < k ∧ k ≤ m + 1 + h) by omega),
            if_neg (show ¬ (h < k ∧ k < n ∧ k ≤ m + 1 + h) by omega)]; simp
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq' (range n) 0, if_pos (by simp; omega)]
  have h0 : (nakagawaBasisMul n Fz (m + 1) h 0 : R) = c n * -(Fz n : R) := by
    rw [Bval n Fz (m + 1) h 0 hl hh hlh, if_pos rfl]
    simp only [hc, gT]
    rw [if_neg (show ¬ (1 ≤ n ∧ n ≤ m + 1) by omega)]
    by_cases hs : m + 1 + h ≥ n
    · rw [if_pos hs, if_pos (show h < n ∧ n ≤ m + 1 + h by omega),
        if_pos (show m + 1 + h - n ≤ n by omega)]
      push_cast; ring
    · rw [if_neg hs, if_neg (show ¬ (h < n ∧ n ≤ m + 1 + h) by omega)]; simp
  rw [h0]

end Key

theorem bm_symm' (n : ℕ) (F : ℕ → ℤ) (i j : ℕ) :
    nakagawaBasisMul n F i j = nakagawaBasisMul n F j i := by
  unfold nakagawaBasisMul
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; rfl
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp only [hi, hj, if_false]
    rcases Nat.lt_or_ge i j with h | h
    · have h1 : i ≤ j := h.le
      have h2 : ¬ j ≤ i := by omega
      simp only [h1, h2, if_true, if_false]
    · by_cases h' : i ≤ j
      · have : i = j := le_antisymm h' h
        subst this; rfl
      · simp only [h, h', if_true, if_false]

section Key2
variable {R : Type} [CommRing R]

theorem key_all (n : ℕ) (Fz : ℕ → ℤ) (θ : R)
    (hF : ∑ r ∈ range (n + 1), (Fz r : R) * θ ^ (n - r) = 0) (i j : ℕ) (hi : i < n) (hj : j < n) :
    ∑ k ∈ range n, (nakagawaBasisMul n Fz i j k : R) * om Fz θ k = om Fz θ i * om Fz θ j := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [sum_eq_single j]
    · simp [nakagawaBasisMul, basisVec, om]
    · intro k _ hk; simp [nakagawaBasisMul, basisVec, hk]
    · intro h; exact absurd (mem_range.mpr hj) h
  by_cases hj0 : j = 0
  · subst hj0
    rw [sum_eq_single i]
    · simp [nakagawaBasisMul, basisVec, om, hi0]
    · intro k _ hk; simp [nakagawaBasisMul, basisVec, hk, hi0]
    · intro h; exact absurd (mem_range.mpr hi) h
  rcases le_total i j with h | h
  · exact key_lh n Fz θ hF i j hi0 h hj
  · rw [bm_symm', mul_comm]
    exact key_lh n Fz θ hF j i hj0 h hi

theorem om_poly (Fz : ℕ → ℤ) (θ : R) (k : ℕ) (n : ℕ) (hk : k < n) :
    ∑ j ∈ range n, ((if k = 0 then (if j = 0 then 1 else 0)
      else (if 1 ≤ j ∧ j ≤ k then Fz (k - j) else 0) : ℤ) : R) * θ ^ j = om Fz θ k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [sum_eq_single 0]
    · simp [om]
    · intro j _ hj; simp [hj]
    · intro h; simp at h; omega
  · simp only [hk0, if_false, om]
    push_cast
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    apply sum_nbij' (fun j => k - j) (fun r => k - r)
    · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
    · intro r hr; simp only [mem_filter, mem_range] at hr ⊢; omega
    · intro j hj; simp only [mem_filter, mem_range] at hj; omega
    · intro r hr; simp only [mem_range] at hr; omega
    · intro j hj; simp only [mem_filter, mem_range] at hj
      rw [show k - (k - j) = j by omega]

end Key2

theorem sumNat_eq (n : ℕ) (g : ℕ → ℤ) : sumNat 0 (· + ·) n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem mulK (n : ℕ) (F u v : ℕ → ℤ) (k : ℕ) : nakagawaMul n F u v k =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i * v j * nakagawaBasisMul n F i j k := by
  unfold nakagawaMul
  rw [sumNat_eq]
  congr 1; funext i; rw [sumNat_eq]

theorem part1b : (∀ (R : Type) (rzero rone : R) (radd : R → R → R) (rneg : R → R) (rmul : R → R → R),
      (∀ x y z, radd (radd x y) z = radd x (radd y z)) →
      (∀ x y, radd x y = radd y x) →
      (∀ x, radd rzero x = x) →
      (∀ x, radd x (rneg x) = rzero) →
      (∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)) →
      (∀ x y, rmul x y = rmul y x) →
      (∀ x, rmul rone x = x) →
      (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z)) →
      ∀ (n : Nat) (F : Nat → Int) (θ : R), 2 ≤ n →
        sumNat rzero radd (n + 1) (fun r => zsmulGrp rzero radd rneg (F r) (powMon rone rmul θ (n - r))) = rzero →
        (nakagawaEval rzero rone radd rneg rmul n F θ nakagawaOne = rone) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (vecAdd u v) =
          radd (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (∀ u v, nakagawaEval rzero rone radd rneg rmul n F θ (nakagawaMul n F u v) =
          rmul (nakagawaEval rzero rone radd rneg rmul n F θ u)
               (nakagawaEval rzero rone radd rneg rmul n F θ v)) ∧
        (F 0 = 1 →
          (∀ u, ∃ c, polyEval rzero rone radd rneg rmul n θ c =
            nakagawaEval rzero rone radd rneg rmul n F θ u) ∧
          (∀ c, ∃ u, nakagawaEval rzero rone radd rneg rmul n F θ u =
            polyEval rzero rone radd rneg rmul n θ c))) := by
  intro R rzero rone radd rneg rmul h1 h2 h3 h4 h5 h6 h7 h8 n F θ hn hF
  let _ : Add R := ⟨radd⟩
  let _ : Zero R := ⟨rzero⟩
  let _ : One R := ⟨rone⟩
  let _ : Neg R := ⟨rneg⟩
  let _ : Mul R := ⟨rmul⟩
  let inst : CommRing R := CommRing.ofMinimalAxioms h1 h3
    (fun a => by show radd (rneg a) a = rzero; rw [h2]; exact h4 a) h5 h6 h7 h8
  have hsum : ∀ (k : ℕ) (g : ℕ → R), sumNat rzero radd k g = ∑ i ∈ range k, g i := by
    intro k g
    induction k with
    | zero => rfl
    | succ k ih => rw [sum_range_succ, ← ih]; rfl
  have hpow : ∀ (x : R) (k : ℕ), powMon rone rmul x k = x ^ k := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ← ih]; rfl
  have hns : ∀ (x : R) (k : ℕ), zsmulGrp.nsmul rzero radd x k = (k : R) * x := by
    intro x k
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      show radd (zsmulGrp.nsmul rzero radd x k) x = _
      rw [ih]; push_cast; rw [add_mul, one_mul]; rfl
  have hzs : ∀ (z : ℤ) (x : R), zsmulGrp rzero radd rneg z x = (z : R) * x := by
    intro z x
    cases z with
    | ofNat k => show zsmulGrp.nsmul rzero radd x k = _; rw [hns]; simp
    | negSucc k =>
      show rneg (zsmulGrp.nsmul rzero radd x (k + 1)) = _
      rw [hns, Int.cast_negSucc]; push_cast; rw [neg_mul]; rfl
  have homega : ∀ k, nakagawaOmega rzero rone radd rneg rmul F θ k = om F θ k := by
    intro k
    unfold nakagawaOmega om
    by_cases hk : k = 0
    · simp only [hk, if_true]; rfl
    · simp only [hk, if_false, hsum, hzs, hpow]
  have heval : ∀ u, nakagawaEval rzero rone radd rneg rmul n F θ u =
      ∑ k ∈ range n, (u k : R) * om F θ k := by
    intro u; unfold nakagawaEval; simp only [hsum, hzs, homega]
  have hpoly : ∀ c, polyEval rzero rone radd rneg rmul n θ c = ∑ k ∈ range n, (c k : R) * θ ^ k := by
    intro c; unfold polyEval; simp only [hsum, hzs, hpow]
  have hF' : ∑ r ∈ range (n + 1), (F r : R) * θ ^ (n - r) = 0 := by
    rw [hsum] at hF; simp only [hzs, hpow] at hF; exact hF
  -- span closure facts
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval, sum_eq_single 0]
    · simp [nakagawaOne, basisVec, om]; rfl
    · intro k _ hk; simp [nakagawaOne, basisVec, hk]
    · intro h; simp at h; omega
  · intro u v
    show _ = nakagawaEval rzero rone radd rneg rmul n F θ u + nakagawaEval rzero rone radd rneg rmul n F θ v
    rw [heval, heval, heval, ← sum_add_distrib]
    apply sum_congr rfl; intro k _
    simp [vecAdd, add_mul]
  · intro u v
    show _ = nakagawaEval rzero rone radd rneg rmul n F θ u * nakagawaEval rzero rone radd rneg rmul n F θ v
    rw [heval, heval, heval, sum_mul_sum]
    simp_rw [mulK]
    push_cast
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi
    rw [sum_comm]
    apply sum_congr rfl; intro j hj
    have := key_all n F θ hF' i j (mem_range.mp hi) (mem_range.mp hj)
    calc ∑ k ∈ range n, (u i : R) * (v j : R) * (nakagawaBasisMul n F i j k : R) * om F θ k
        = (u i : R) * (v j : R) * ∑ k ∈ range n, (nakagawaBasisMul n F i j k : R) * om F θ k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
      _ = _ := by rw [this]; ring
  · intro hF0
    constructor
    · intro u
      refine ⟨fun j => ∑ k ∈ range n, u k * (if k = 0 then (if j = 0 then 1 else 0)
        else (if 1 ≤ j ∧ j ≤ k then F (k - j) else 0)), ?_⟩
      rw [hpoly, heval]
      push_cast
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl; intro k hk
      rw [← om_poly F θ k n (mem_range.mp hk), mul_sum]
      apply sum_congr rfl; intro j _
      push_cast; ring
    · -- span argument
      let S : R → Prop := fun x => ∃ u : ℕ → ℤ, ∑ k ∈ range n, (u k : R) * om F θ k = x
      have S0 : S 0 := ⟨fun _ => 0, by simp⟩
      have Sadd : ∀ x y, S x → S y → S (x + y) := by
        rintro x y ⟨u, hu⟩ ⟨v, hv⟩
        refine ⟨fun k => u k + v k, ?_⟩
        rw [← hu, ← hv, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _; push_cast; ring
      have Smul : ∀ (z : ℤ) x, S x → S ((z : R) * x) := by
        rintro z x ⟨u, hu⟩
        refine ⟨fun k => z * u k, ?_⟩
        rw [← hu, mul_sum]
        apply sum_congr rfl
        intro k _; push_cast; ring
      have Som : ∀ k, k < n → S (om F θ k) := by
        intro k hk
        refine ⟨fun i => if i = k then 1 else 0, ?_⟩
        rw [sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (mem_range.mpr hk) h
      have Spow : ∀ j, j < n → S (θ ^ j) := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hj
          by_cases hj0 : j = 0
          · subst hj0
            have := Som 0 (by omega)
            simpa [om] using this
          · have e : θ ^ j = om F θ j +
                (-1 : ℤ) * ∑ r ∈ Ico 1 j, (F r : R) * θ ^ (j - r) := by
              simp only [om, hj0, if_false]
              rw [← sum_range_add_sum_Ico _ (show 1 ≤ j by omega)]
              simp [hF0]
            rw [e]
            apply Sadd _ _ (Som j hj)
            apply Smul
            apply Finset.sum_induction _ S Sadd S0
            intro r hr; rw [mem_Ico] at hr
            exact Smul _ _ (ih (j - r) (by omega) (by omega))
      intro c
      have : S (polyEval rzero rone radd rneg rmul n θ c) := by
        rw [hpoly]
        apply Finset.sum_induction _ S Sadd S0
        intro k hk
        exact Smul _ _ (Spow k (mem_range.mp hk))
      obtain ⟨u, hu⟩ := this
      exact ⟨u, by rw [heval]; exact hu⟩

end OMA.X209w5d

theorem OMA.solution : type_of% @OMA.S_mo_423530.main :=
  ⟨OMA.X209w5c.part1a, OMA.X209w5d.part1b, OMA.X209w5c.part2, OMA.X209w5c.part3,
    OMA.X209w5c.part4, OMA.X209w5c.part5, OMA.X209w5c.part6⟩
