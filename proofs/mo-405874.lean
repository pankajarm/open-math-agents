import OMAStatements.S_mo_405874

namespace OMA.P_mo_405874

open OMA.S_mo_405874

private lemma sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← this]
    exact Int.mul_nonneg h' h'

private lemma sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_pos (by omega) (by omega)
  · have : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← this]
    exact Int.mul_pos (by omega) (by omega)

private lemma mul_eq_zero_iff (a b : Int) : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · exfalso
        have h1 : 0 < (a * a) * (b * b) := Int.mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
        have h2 : (a * b) * (a * b) = (a * a) * (b * b) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b a b, Int.mul_comm b a, Int.mul_assoc a b b, ← Int.mul_assoc]
        rw [h] at h2
        omega
  · rintro (rfl | rfl) <;> simp

private def mat2Det (A : Int × Int × Int × Int) : Int :=
  let (a, b, c, d) := A
  a * d - b * c

private lemma mat2Det_mul (A B : Int × Int × Int × Int) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  unfold mat2Det mat2Mul
  dsimp only
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have p1 : (a * e) * (c * f) = (a * f) * (c * e) := by
    calc (a * e) * (c * f) = a * (e * (c * f)) := Int.mul_assoc _ _ _
      _ = a * (f * (c * e)) := by rw [← Int.mul_assoc e c f, Int.mul_comm e c, Int.mul_comm (c * e) f]
      _ = (a * f) * (c * e) := (Int.mul_assoc _ _ _).symm
  have p2 : (b * g) * (d * h) = (b * h) * (d * g) := by
    calc (b * g) * (d * h) = b * (g * (d * h)) := Int.mul_assoc _ _ _
      _ = b * (h * (d * g)) := by rw [← Int.mul_assoc g d h, Int.mul_comm g d, Int.mul_comm (d * g) h]
      _ = (b * h) * (d * g) := (Int.mul_assoc _ _ _).symm
  have p3 : (a * e) * (d * h) = (a * d) * (e * h) := by
    calc (a * e) * (d * h) = a * (e * (d * h)) := Int.mul_assoc _ _ _
      _ = a * (d * (e * h)) := by rw [← Int.mul_assoc e d h, Int.mul_comm e d, Int.mul_assoc]
      _ = (a * d) * (e * h) := (Int.mul_assoc _ _ _).symm
  have p4 : (b * g) * (c * f) = (b * c) * (f * g) := by
    calc (b * g) * (c * f) = b * (g * (c * f)) := Int.mul_assoc _ _ _
      _ = b * (c * (f * g)) := by rw [← Int.mul_assoc g c f, Int.mul_comm g c, Int.mul_assoc c g f, Int.mul_comm g f]
      _ = (b * c) * (f * g) := (Int.mul_assoc _ _ _).symm
  have p5 : (a * f) * (d * g) = (a * d) * (f * g) := by
    calc (a * f) * (d * g) = a * (f * (d * g)) := Int.mul_assoc _ _ _
      _ = a * (d * (f * g)) := by rw [← Int.mul_assoc f d g, Int.mul_comm f d, Int.mul_assoc]
      _ = (a * d) * (f * g) := (Int.mul_assoc _ _ _).symm
  have p6 : (b * h) * (c * e) = (b * c) * (e * h) := by
    calc (b * h) * (c * e) = b * (h * (c * e)) := Int.mul_assoc _ _ _
      _ = b * (c * (e * h)) := by rw [← Int.mul_assoc h c e, Int.mul_comm h c, Int.mul_assoc c h e, Int.mul_comm h e]
      _ = (b * c) * (e * h) := (Int.mul_assoc _ _ _).symm
  rw [p1, p2, p3, p4, p5, p6]
  omega

private lemma mat2Det_scale (k : Int) (A : Int × Int × Int × Int) :
    mat2Det (mat2Scale k A) = (k * k) * mat2Det A := by
  rcases A with ⟨a, b, c, d⟩
  unfold mat2Det mat2Scale
  dsimp only
  rw [Int.mul_sub]
  have p1 : (k * a) * (k * d) = (k * k) * (a * d) := by
    rw [Int.mul_assoc, ← Int.mul_assoc a k d, Int.mul_comm a k, Int.mul_assoc k a d, ← Int.mul_assoc]
  have p2 : (k * b) * (k * c) = (k * k) * (b * c) := by
    rw [Int.mul_assoc, ← Int.mul_assoc b k c, Int.mul_comm b k, Int.mul_assoc k b c, ← Int.mul_assoc]
  rw [p1, p2]

-- ============================================================================
-- Part 1: Definite Quaternion Algebra Obstruction
-- ============================================================================

private lemma part1 (p D : Int) (I J : Int × Int × Int × Int)
    (hp : p > 0) (hD : D > 0)
    (hI2 : mat2Mul I I = mat2Id (-(D * D)))
    (hJ2 : mat2Mul J J = mat2Id (-(p * (D * D))))
    (hIJ : mat2Mul I J = mat2Scale (-1) (mat2Mul J I)) : False := by
  rcases I with ⟨a, b, c, d⟩
  rcases J with ⟨e, f, g, h⟩
  unfold mat2Mul mat2Id at hI2 hJ2
  unfold mat2Mul mat2Scale at hIJ
  dsimp only at hI2 hJ2 hIJ
  have hI11 : a * a + b * c = -(D * D) := congrArg Prod.fst hI2
  have hI12 : a * b + b * d = 0 := congrArg (fun x => x.2.1) hI2
  have hJ11 : e * e + f * g = -(p * (D * D)) := congrArg Prod.fst hJ2
  have hIJ11 : a * e + b * g = (-1) * (e * a + f * c) := congrArg Prod.fst hIJ
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, Int.zero_mul, Int.add_zero] at hI11
    have := sq_nonneg a
    omega
  have hbc : b * c = -(a * a) - D * D := by omega
  have hbg : b * g = -(2 * (a * e)) - c * f := by
    have : e * a = a * e := Int.mul_comm e a
    have : f * c = c * f := Int.mul_comm f c
    omega
  -- Key identity: b^2 * (e^2 + f*g) = (b*e - a*f)^2 + D^2 * f^2
  have hkey : (b * b) * (e * e + f * g) = (b * e - a * f) * (b * e - a * f) + (D * D) * (f * f) := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (b * b) * (e * e) = (b * e) * (b * e) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b e e, Int.mul_comm b e, Int.mul_assoc e b e,
          ← Int.mul_assoc b e, Int.mul_comm e b]
    have t2 : (b * b) * (f * g) = (b * f) * (b * g) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b f g, Int.mul_comm b f, Int.mul_assoc f b g, ← Int.mul_assoc, Int.mul_comm f b]
    rw [t1, t2, hbg, Int.mul_sub, Int.mul_neg]
    have t3 : (b * f) * (2 * (a * e)) = (b * e) * (a * f) + (a * f) * (b * e) := by
      have h2 : (b * f) * (2 * (a * e)) = 2 * ((b * e) * (a * f)) := by
        calc (b * f) * (2 * (a * e))
            = 2 * ((b * f) * (a * e)) := by rw [Int.mul_comm (b * f), Int.mul_assoc, Int.mul_comm (a * e)]
          _ = 2 * ((b * e) * (a * f)) := by
              congr 1
              calc (b * f) * (a * e) = b * (f * (a * e)) := Int.mul_assoc _ _ _
                _ = b * (e * (a * f)) := by rw [← Int.mul_assoc f a e, Int.mul_comm f a, Int.mul_assoc a f e, Int.mul_comm f e, ← Int.mul_assoc a e f, Int.mul_comm a e, Int.mul_assoc]
                _ = (b * e) * (a * f) := (Int.mul_assoc _ _ _).symm
      rw [h2, Int.mul_comm (a * f) (b * e)]
      omega
    have t4 : (b * f) * (c * f) = (b * c) * (f * f) := by
      rw [Int.mul_assoc, ← Int.mul_assoc f c f, Int.mul_comm f c, Int.mul_assoc c f f, ← Int.mul_assoc]
    have t5 : (a * f) * (a * f) = (a * a) * (f * f) := by
      rw [Int.mul_assoc, ← Int.mul_assoc f a f, Int.mul_comm f a, Int.mul_assoc a f f, ← Int.mul_assoc]
    rw [t3, t4, hbc, Int.sub_mul, Int.neg_mul, t5]
    omega
  rw [hJ11] at hkey
  have hpos_lhs : 0 < (b * b) * (p * (D * D)) :=
    Int.mul_pos (sq_pos_of_ne_zero hb_ne) (Int.mul_pos hp hD2)
  have hneg_lhs : (b * b) * (-(p * (D * D))) < 0 := by
    rw [Int.mul_neg]; omega
  have hnonneg_rhs : 0 ≤ (b * e - a * f) * (b * e - a * f) + (D * D) * (f * f) :=
    Int.add_nonneg (sq_nonneg _) (Int.mul_nonneg (by omega) (sq_nonneg f))
  omega

-- ============================================================================
-- Part 2: No Faithful 2D Q-Representation of Q_8
-- ============================================================================

private lemma part2 (D : Int) (I J Z : Int × Int × Int × Int)
    (hD : D > 0)
    (hZ2 : mat2Mul Z Z = mat2Id (D * D))
    (hZne : Z ≠ mat2Id D)
    (hI2 : mat2Mul I I = mat2Scale D Z)
    (hJ2 : mat2Mul J J = mat2Scale D Z)
    (hIJ : mat2Scale D (mat2Mul I J) = mat2Mul Z (mat2Mul J I)) : False := by
  rcases Z with ⟨z1, z2, z3, z4⟩
  have hZ11 : z1 * z1 + z2 * z3 = D * D := congrArg Prod.fst hZ2
  have hZ12 : z1 * z2 + z2 * z4 = 0 := congrArg (fun x => x.2.1) hZ2
  have hZ21 : z3 * z1 + z4 * z3 = 0 := congrArg (fun x => x.2.2.1) hZ2
  have hZ22 : z3 * z2 + z4 * z4 = D * D := congrArg (fun x => x.2.2.2) hZ2
  by_cases htr : z1 + z4 = 0
  · -- Trace 0 -> det(Z) = -D^2 -> det(I)^2 = -D^4 < 0
    have hdetZ : mat2Det (z1, z2, z3, z4) = -(D * D) := by
      unfold mat2Det; dsimp only
      have hz4 : z4 = -z1 := by omega
      rw [hz4, Int.mul_neg]
      omega
    have hdetI2 : mat2Det I * mat2Det I = (D * D) * (-(D * D)) := by
      rw [← mat2Det_mul, hI2, mat2Det_scale, hdetZ]
    have hD2 : 0 < D * D := Int.mul_pos hD hD
    have hD4 : 0 < (D * D) * (D * D) := Int.mul_pos hD2 hD2
    have hsq := sq_nonneg (mat2Det I)
    rw [Int.mul_neg] at hdetI2
    omega
  · -- Trace ≠ 0 -> z2 = z3 = 0 -> Z = -D * E_2 -> apply part1 with p = 1
    have hz2 : z2 = 0 := by
      have : z2 * (z1 + z4) = 0 := by
        rw [Int.mul_add, Int.mul_comm z2 z1]; exact hZ12
      rcases (mul_eq_zero_iff z2 (z1 + z4)).mp this with h | h
      · exact h
      · exact absurd h htr
    have hz3 : z3 = 0 := by
      have : z3 * (z1 + z4) = 0 := by
        rw [Int.mul_add, Int.mul_comm z3 z4]; exact hZ21
      rcases (mul_eq_zero_iff z3 (z1 + z4)).mp this with h | h
      · exact h
      · exact absurd h htr
    rw [hz2, Int.zero_mul, Int.add_zero] at hZ11
    rw [hz3, Int.zero_mul, Int.zero_add] at hZ22
    have hz1_pm : z1 = D ∨ z1 = -D := by
      have : (z1 - D) * (z1 + D) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D z1]; omega
      rcases (mul_eq_zero_iff (z1 - D) (z1 + D)).mp this with h | h <;> omega
    have hz4_pm : z4 = D ∨ z4 = -D := by
      have : (z4 - D) * (z4 + D) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D z4]; omega
      rcases (mul_eq_zero_iff (z4 - D) (z4 + D)).mp this with h | h <;> omega
    have hz_neg : z1 = -D ∧ z4 = -D := by
      rcases hz1_pm with rfl | rfl <;> rcases hz4_pm with rfl | rfl
      · exfalso; apply hZne; subst hz2; subst hz3; rfl
      · exfalso; exact htr (by omega)
      · exfalso; exact htr (by omega)
      · exact ⟨rfl, rfl⟩
    rcases hz_neg with ⟨rfl, rfl⟩
    subst hz2; subst hz3
    have hI2' : mat2Mul I I = mat2Id (-(D * D)) := by
      rw [hI2]; unfold mat2Scale mat2Id; dsimp only; simp [Int.mul_neg]
    have hJ2' : mat2Mul J J = mat2Id (-(1 * (D * D))) := by
      rw [hJ2]; unfold mat2Scale mat2Id; dsimp only; simp [Int.mul_neg]
    have hIJ' : mat2Mul I J = mat2Scale (-1) (mat2Mul J I) := by
      have hcancel : ∀ a b : Int, D * a = (-D) * b → a = (-1) * b := by
        intro a b hab
        have : D * (a + b) = 0 := by rw [Int.mul_add, hab, Int.neg_mul]; omega
        rcases (mul_eq_zero_iff D (a + b)).mp this with h | h
        · omega
        · omega
      rcases h1 : mat2Mul I J with ⟨u1, u2, u3, u4⟩
      rcases h2 : mat2Mul J I with ⟨v1, v2, v3, v4⟩
      rw [h1, h2] at hIJ
      unfold mat2Scale at hIJ ⊢
      unfold mat2Mul at hIJ
      dsimp only at hIJ ⊢
      have c1 : D * u1 = -D * v1 := by
        have := congrArg Prod.fst hIJ; dsimp only at this; omega
      have c2 : D * u2 = -D * v2 := by
        have := congrArg (fun x => x.2.1) hIJ; dsimp only at this; omega
      have c3 : D * u3 = -D * v3 := by
        have := congrArg (fun x => x.2.2.1) hIJ; dsimp only at this; omega
      have c4 : D * u4 = -D * v4 := by
        have := congrArg (fun x => x.2.2.2) hIJ; dsimp only at this; omega
      rw [hcancel u1 v1 c1, hcancel u2 v2 c2, hcancel u3 v3 c3, hcancel u4 v4 c4]
    exact part1 1 D I J (by omega) hD hI2' hJ2' hIJ'

end OMA.P_mo_405874

open OMA.S_mo_405874 OMA.P_mo_405874 in
theorem OMA.solution : type_of% @OMA.S_mo_405874.main := by
  refine ⟨part1, part2, ?_, ?_⟩
  · refine ⟨((0, 1), (0, 0), (0, 0), (0, -1)), ((0, 0), (1, 0), (-1, 0), (0, 0)),
      by decide, by decide, by decide, by decide⟩
  · intro p
    refine ⟨fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1),
            fun v => (-p * v.2.2.1, p * v.2.2.2, v.1, -v.2.1), ?_, ?_, ?_⟩
    · rintro ⟨x0, x1, x2, x3⟩
      unfold vec4Scale; dsimp only
      simp [Int.neg_mul]
    · rintro ⟨x0, x1, x2, x3⟩
      unfold vec4Scale; dsimp only
      simp [Int.neg_mul, Int.mul_neg]
    · rintro ⟨x0, x1, x2, x3⟩
      unfold vec4Scale; dsimp only
      simp [Int.neg_mul, Int.mul_neg]
