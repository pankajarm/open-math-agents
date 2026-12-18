import OMAStatements.S_mo_379064

open OMA.S_mo_379064

theorem OMA.solution : type_of% @OMA.S_mo_379064.main := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = 2 := by
    dsimp only [s]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs2
    norm_num at hs2
  let b : ℂ := (1 + Complex.I) / s
  let a : ℂ := (1 - Complex.I) / s
  have hab : a * b = 1 := by
    dsimp only [a, b]
    field_simp [hs0]
    linear_combination -hs2 + (by ring_nf; simp [Complex.I_sq] : (1 - Complex.I) * (1 + Complex.I) - 2 = 0)
  have hb2 : b ^ 2 = Complex.I := by
    dsimp only [b]
    field_simp [hs0]
    linear_combination -Complex.I * hs2 + (by ring_nf; simp [Complex.I_sq] : (1 + Complex.I) ^ 2 - Complex.I * 2 = 0)
  have ha2 : a ^ 2 = -Complex.I := by
    dsimp only [a]
    field_simp [hs0]
    linear_combination Complex.I * hs2 + (by ring_nf; simp [Complex.I_sq] : (1 - Complex.I) ^ 2 + Complex.I * 2 = 0)
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact zero_ne_one hab
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact zero_ne_one hab
  have hbinv : b⁻¹ = a := inv_eq_of_mul_eq_one_left hab
  have hainv : a⁻¹ = b := inv_eq_of_mul_eq_one_right hab
  let U : Bend := fun p =>
    match p with
    | (false, true) => 1
    | (true, false) => Complex.I
    | _ => 0
  let A : Bend := fun p =>
    match p with
    | (false, true) => -Complex.I
    | (true, false) => 1
    | _ => 0
  let R : Crossing := a • (1 : Crossing) + b • cupCap U A
  let S : Crossing := b • (1 : Crossing) + a • cupCap U A
  have hloop : loop U A = 0 := by
    simp [loop, U, A, Fintype.sum_prod_type]
  have hE2 : cupCap U A * cupCap U A = 0 := by
    ext x y
    simp only [Matrix.mul_apply, cupCap, Matrix.zero_apply]
    calc ∑ z : Pair, U x * A z * (U z * A y)
        = U x * (∑ z : Pair, A z * U z) * A y := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = U x * loop U A * A y := rfl
      _ = 0 := by rw [hloop]; ring
  have hsnakeL : snakeLeft U A = 1 := by
    ext x y; cases x <;> cases y <;> simp [snakeLeft, U, A]
  have hsnakeR : snakeRight U A = 1 := by
    ext x y; cases x <;> cases y <;> simp [snakeRight, U, A]
  refine ⟨a + b, b, 0, U, A, R, S, ?_, hb0, ?_, hsnakeL, hsnakeR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hloop, ?_⟩
  · -- z = a + b ≠ 0
    have hz : a + b = s := by
      dsimp only [a, b]
      field_simp [hs0]
      linear_combination -hs2
    rw [hz]
    exact hs0
  · -- δ = 1 - (t + t⁻¹) / z
    rw [hbinv, add_comm b a]
    have hz : a + b ≠ 0 := by
      have : a + b = s := by dsimp only [a, b]; field_simp [hs0]; linear_combination -hs2
      rw [this]; exact hs0
    rw [div_self hz, sub_self]
  · -- capLeft A R = capRight A S
    ext d ⟨x, y, z⟩
    cases d <;> cases x <;> cases y <;> cases z <;>
      simp [capLeft, capRight, R, S, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · -- capLeft A S = capRight A R
    ext d ⟨x, y, z⟩
    cases d <;> cases x <;> cases y <;> cases z <;>
      simp [capLeft, capRight, R, S, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · -- curlLeft U A R = t • 1
    ext x y
    cases x <;> cases y <;> simp [curlLeft, R, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq]
  · -- curlRight U A R = t • 1
    ext x y
    cases x <;> cases y <;> simp [curlRight, R, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq]
  · -- curlLeft U A S = t⁻¹ • 1
    rw [hbinv]
    ext x y
    cases x <;> cases y <;> simp [curlLeft, S, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq]
  · -- curlRight U A S = t⁻¹ • 1
    rw [hbinv]
    ext x y
    cases x <;> cases y <;> simp [curlRight, S, cupCap, U, A] <;> ring_nf <;> simp [Complex.I_sq]
  · -- R * S = 1
    have hba : b * a = 1 := by rw [mul_comm, hab]
    have hba2 : b ^ 2 + a ^ 2 = 0 := by rw [ha2, hb2]; ring
    dsimp only [R, S]
    simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul, hE2, smul_zero, add_zero, smul_smul, hba, one_smul]
    rw [add_assoc, ← add_smul, ← sq, ← sq, hba2, zero_smul, add_zero]
  · -- S * R = 1
    have hab2 : a ^ 2 + b ^ 2 = 0 := by rw [ha2, hb2]; ring
    dsimp only [R, S]
    simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul, hE2, smul_zero, add_zero, smul_smul, hab, one_smul]
    rw [add_assoc, ← add_smul, ← sq, ← sq, hab2, zero_smul, add_zero]
  · -- braid relation: onLeft R * onRight R * onLeft R = onRight R * onLeft R * onRight R
    let e1 : Matrix Triple Triple ℂ := onLeft (cupCap U A)
    let e2 : Matrix Triple Triple ℂ := onRight (cupCap U A)
    have hL : onLeft R = a • (1 : Matrix Triple Triple ℂ) + b • e1 := by
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [onLeft, R, e1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h3 : x3 = y3
      · subst h3
        by_cases h12 : (x1, x2) = (y1, y2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12; simp
        · simp only [h12, ↓reduceIte, mul_zero, zero_add]
          split_ifs with h
          · exact (h12 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)).elim
          · ring
      · simp [h3]
    have hR : onRight R = a • (1 : Matrix Triple Triple ℂ) + b • e2 := by
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [onRight, R, e2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h1 : x1 = y1
      · subst h1
        by_cases h23 : (x2, x3) = (y2, y3)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23; simp
        · simp [h23]
      · simp [h1]
    have honLeft_mul : ∀ P Q : Crossing, onLeft P * onLeft Q = onLeft (P * Q) := by
      intro P Q
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [Matrix.mul_apply, onLeft, Fintype.sum_prod_type]
      by_cases h3 : x3 = y3
      · subst h3
        simp only [↓reduceIte]
        trans ∑ z1 : Bool, ∑ z2 : Bool, P (x1, x2) (z1, z2) * Q (z1, z2) (y1, y2)
        · refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => ?_
          rw [Finset.sum_eq_single x3]
          · simp
          · intro z3 _ hz3; simp [hz3.symm]
          · intro h; exact (h (Finset.mem_univ x3)).elim
        · rfl
      · simp only [h3, ↓reduceIte]
        refine Finset.sum_eq_zero fun z1 _ => Finset.sum_eq_zero fun z2 _ =>
          Finset.sum_eq_zero fun z3 _ => ?_
        by_cases hz : x3 = z3
        · subst hz; simp [h3]
        · simp [hz]
    have honRight_mul : ∀ P Q : Crossing, onRight P * onRight Q = onRight (P * Q) := by
      intro P Q
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [Matrix.mul_apply, onRight, Fintype.sum_prod_type]
      by_cases h1 : x1 = y1
      · subst h1
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single x1]
        · simp
        · intro z1 _ hz1; simp [hz1.symm]
        · intro h; exact (h (Finset.mem_univ x1)).elim
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun z1 _ => Finset.sum_eq_zero fun z2 _ =>
          Finset.sum_eq_zero fun z3 _ => ?_
        by_cases hz : x1 = z1
        · subst hz; simp [h1]
        · simp [hz]
    have he1 : e1 * e1 = 0 := by
      rw [show e1 * e1 = onLeft (cupCap U A * cupCap U A) from honLeft_mul _ _, hE2]
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩; simp [onLeft]
    have he2 : e2 * e2 = 0 := by
      rw [show e2 * e2 = onRight (cupCap U A * cupCap U A) from honRight_mul _ _, hE2]
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩; simp [onRight]
    have h121 : e1 * e2 * e1 = e1 := by
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [Matrix.mul_apply, e1, e2, onLeft, onRight, cupCap, Fintype.sum_prod_type]
      have hsr : ∀ u v : Bool, ∑ j : Bool, A (u, j) * U (j, v) = if u = v then 1 else 0 := by
        intro u v
        have := congrFun (congrFun hsnakeR u) v
        simpa [snakeRight, Matrix.one_apply] using this
      have hsl : ∀ u v : Bool, ∑ j : Bool, U (u, j) * A (j, v) = if u = v then 1 else 0 := by
        intro u v
        have := congrFun (congrFun hsnakeL u) v
        simpa [snakeLeft, Matrix.one_apply] using this
      -- Collapse the inner sums by the Kronecker deltas
      calc ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool,
            (∑ w1 : Bool, ∑ w2 : Bool, ∑ w3 : Bool,
              (if x3 = w3 then U (x1, x2) * A (w1, w2) else 0) *
              (if w1 = z1 then U (w2, w3) * A (z2, z3) else 0)) *
            (if z3 = y3 then U (z1, z2) * A (y1, y2) else 0)
          = ∑ z1 : Bool, ∑ z2 : Bool,
              (U (x1, x2) * (∑ w2 : Bool, A (z1, w2) * U (w2, x3)) * A (z2, y3)) *
              (U (z1, z2) * A (y1, y2)) := by
            refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ => ?_
            rw [Finset.sum_eq_single y3]
            · simp only [↓reduceIte]
              congr 1
              rw [Finset.sum_eq_single z1]
              · rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun w2 _ => ?_
                rw [Finset.sum_eq_single x3]
                · simp; ring
                · intro w3 _ hw3; simp [hw3.symm]
                · intro h; exact (h (Finset.mem_univ x3)).elim
              · intro w1 _ hw1
                refine Finset.sum_eq_zero fun w2 _ => Finset.sum_eq_zero fun w3 _ => by simp [hw1]
              · intro h; exact (h (Finset.mem_univ z1)).elim
            · intro z3 _ hz3; simp [hz3]
            · intro h; exact (h (Finset.mem_univ y3)).elim
        _ = if x3 = y3 then U (x1, x2) * A (y1, y2) else 0 := by
            simp only [hsr]
            rw [Finset.sum_eq_single x3]
            · simp only [↓reduceIte, mul_one]
              calc ∑ z2 : Bool, U (x1, x2) * A (z2, y3) * (U (x3, z2) * A (y1, y2))
                  = U (x1, x2) * (∑ z2 : Bool, U (x3, z2) * A (z2, y3)) * A (y1, y2) := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun z2 _ => by ring
                _ = if x3 = y3 then U (x1, x2) * A (y1, y2) else 0 := by
                    rw [hsl x3 y3]; split_ifs <;> ring
            · intro z1 _ hz1
              refine Finset.sum_eq_zero fun z2 _ => by simp [hz1]
            · intro h; exact (h (Finset.mem_univ x3)).elim
    have h212 : e2 * e1 * e2 = e2 := by
      ext ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      simp only [Matrix.mul_apply, e1, e2, onLeft, onRight, cupCap, Fintype.sum_prod_type]
      have hsr : ∀ u v : Bool, ∑ j : Bool, A (u, j) * U (j, v) = if u = v then 1 else 0 := by
        intro u v
        have := congrFun (congrFun hsnakeR u) v
        simpa [snakeRight, Matrix.one_apply] using this
      have hsl : ∀ u v : Bool, ∑ j : Bool, U (u, j) * A (j, v) = if u = v then 1 else 0 := by
        intro u v
        have := congrFun (congrFun hsnakeL u) v
        simpa [snakeLeft, Matrix.one_apply] using this
      calc ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool,
            (∑ w1 : Bool, ∑ w2 : Bool, ∑ w3 : Bool,
              (if x1 = w1 then U (x2, x3) * A (w2, w3) else 0) *
              (if w3 = z3 then U (w1, w2) * A (z1, z2) else 0)) *
            (if z1 = y1 then U (z2, z3) * A (y2, y3) else 0)
          = ∑ z2 : Bool, ∑ z3 : Bool,
              (U (x2, x3) * (∑ w2 : Bool, U (x1, w2) * A (w2, z3)) * A (y1, z2)) *
              (U (z2, z3) * A (y2, y3)) := by
            rw [Finset.sum_eq_single y1]
            · refine Finset.sum_congr rfl fun z2 _ => Finset.sum_congr rfl fun z3 _ => ?_
              simp only [↓reduceIte]
              congr 1
              rw [Finset.sum_eq_single x1]
              · rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun w2 _ => ?_
                rw [Finset.sum_eq_single z3]
                · simp; ring
                · intro w3 _ hw3; simp [hw3]
                · intro h; exact (h (Finset.mem_univ z3)).elim
              · intro w1 _ hw1
                refine Finset.sum_eq_zero fun w2 _ => Finset.sum_eq_zero fun w3 _ => by simp [hw1.symm]
              · intro h; exact (h (Finset.mem_univ x1)).elim
            · intro z1 _ hz1
              refine Finset.sum_eq_zero fun z2 _ => Finset.sum_eq_zero fun z3 _ => by simp [hz1]
            · intro h; exact (h (Finset.mem_univ y1)).elim
        _ = if x1 = y1 then U (x2, x3) * A (y2, y3) else 0 := by
            simp only [hsl]
            trans ∑ z2 : Bool, U (x2, x3) * A (y1, z2) * (U (z2, x1) * A (y2, y3))
            · refine Finset.sum_congr rfl fun z2 _ => ?_
              rw [Finset.sum_eq_single x1]
              · simp
              · intro z3 _ hz3; simp [hz3.symm]
              · intro h; exact (h (Finset.mem_univ x1)).elim
            · calc ∑ z2 : Bool, U (x2, x3) * A (y1, z2) * (U (z2, x1) * A (y2, y3))
                  = U (x2, x3) * (∑ z2 : Bool, A (y1, z2) * U (z2, x1)) * A (y2, y3) := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun z2 _ => by ring
                _ = if x1 = y1 then U (x2, x3) * A (y2, y3) else 0 := by
                    rw [hsr y1 x1]; by_cases h : x1 = y1 <;> simp [h, eq_comm]
    have hab2 : a ^ 2 + b ^ 2 = 0 := by rw [ha2, hb2]; ring
    rw [hL, hR]
    simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul, he1, he2, h121, h212, smul_zero, add_zero, smul_smul]
    have hm1 : a * (a * b) = a := by rw [hab, mul_one]
    have hm2 : a * (b * a) = a := by linear_combination a * hab
    have hm3 : b * (a * a) = a := by linear_combination a * hab
    have hm4 : a * (b * b) = b := by linear_combination b * hab
    have hm5 : b * (b * a) = b := by linear_combination b * hab
    have hm6 : b * (b * b) = -a := by
      calc b * (b * b) = b * b ^ 2 := by ring
        _ = b * (-a ^ 2) := by rw [hb2, ha2]; ring
        _ = -(a * b) * a := by ring
        _ = -a := by rw [hab]; ring
    simp only [hm1, hm2, hm3, hm4, hm5, hm6, neg_smul]
    abel
  · -- R + S = z • (1 + cupCap U A)
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
      simp [R, S, cupCap, U, A] <;> ring
  · -- ∀ c, R ≠ c • 1
    intro c hc
    have h0 := congrFun (congrFun hc (false, true)) (true, false)
    simp [R, cupCap, U, A] at h0
    exact hb0 h0
