import OMAStatements.S_mo_394882

namespace OMA.P_mo_394882

open OMA.S_mo_394882

private lemma hilbBiPoly_of_rk_zero (u : ChQ) (hu : u.rk = 0) (x y : Int) :
    hilbBiPoly u x y = u.c1.2 * x + u.c1.1 * y + hrrChi u := by
  rcases u with ⟨rk, ⟨d1, d2⟩, c2⟩
  dsimp only at hu
  subst hu
  unfold hilbBiPoly hrrChi chMul chLine toddQ picAdd picScale interQ
  dsimp only
  simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
  omega

private lemma linear_coeff_unique {d1 d2 c m n t : Int}
    (h : ∀ x y : Int, d2 * x + d1 * y + c = m * x + n * y + t) :
    (d1, d2) = (n, m) ∧ c = t := by
  have h00 := h 0 0
  have h10 := h 1 0
  have h01 := h 0 1
  simp only [Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h00 h10 h01
  exact ⟨Prod.ext (by omega) (by omega), by omega⟩

private lemma part1 (a b x y : Int) :
    hilbBiPoly (chLine (a, b)) x y = (a + x + 1) * (b + y + 1) ∧
    hilbBiPoly (chIdealCurve (a, b)) x y = b * x + a * y + (a + b - a * b) ∧
    1 - hrrChi (chIdealCurve (a, b)) = (a - 1) * (b - 1) ∧
    interQ (a, b) (1, 0) = b ∧
    interQ (a, b) (0, 1) = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold hilbBiPoly hrrChi chMul chLine toddQ picAdd picScale interQ
    dsimp only
    simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm b x]
    omega
  · unfold hilbBiPoly hrrChi chIdealCurve chSub chMul chLine toddQ picAdd picSub picScale interQ
    dsimp only
    simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add, Int.sub_self,
      Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · unfold hrrChi chIdealCurve chSub chMul chLine toddQ picSub picScale interQ
    dsimp only
    simp only [Int.sub_mul, Int.mul_sub, Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add, Int.sub_self,
      Int.zero_sub, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · unfold interQ; dsimp only; omega
  · unfold interQ; dsimp only; omega

private lemma chCycle_rk (cy : List (Nat × PicQ)) : (chCycle cy).rk = 0 := by
  induction cy with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, ⟨a, b⟩⟩
    unfold chCycle chAdd chScale chIdealCurve chSub chLine
    dsimp only at ih ⊢
    omega

private lemma chCycle_c1 (cy : List (Nat × PicQ)) : (chCycle cy).c1 = cycleClass cy := by
  induction cy with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, ⟨a, b⟩⟩
    unfold chCycle cycleClass chAdd chScale chIdealCurve chSub chLine picAdd picSub picScale
    dsimp only
    rw [ih]
    have ha : (0 : Int) - (0 - a) = a := by omega
    have hb : (0 : Int) - (0 - b) = b := by omega
    ext
    · dsimp only; rw [ha]
    · dsimp only; rw [hb]

private lemma cycleClass_nonneg (cy : List (Nat × PicQ))
    (h : ∀ p ∈ cy, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    0 ≤ (cycleClass cy).1 ∧ 0 ≤ (cycleClass cy).2 := by
  induction cy with
  | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons hd tl ih =>
    rcases hd with ⟨r, ⟨a, b⟩⟩
    have hhd := h (r, (a, b)) (List.mem_cons_self ..)
    have htl := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    unfold cycleClass picAdd picScale
    dsimp only at hhd ⊢
    exact ⟨Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) hhd.1) htl.1,
           Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg r) hhd.2) htl.2⟩

private lemma chMul_comm (u v : ChQ) : chMul u v = chMul v u := by
  rcases u with ⟨r1, ⟨a1, b1⟩, c1⟩
  rcases v with ⟨r2, ⟨a2, b2⟩, c2⟩
  unfold chMul picAdd picScale interQ
  dsimp only
  congr 1
  · exact Int.mul_comm r1 r2
  · ext <;> dsimp only <;> omega
  · have : a1 * b2 + b1 * a2 = a2 * b1 + b2 * a1 := by
      rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.add_comm]
    omega

private lemma chMul_assoc (u v w : ChQ) : chMul (chMul u v) w = chMul u (chMul v w) := by
  rcases u with ⟨r1, ⟨a1, b1⟩, c1⟩
  rcases v with ⟨r2, ⟨a2, b2⟩, c2⟩
  rcases w with ⟨r3, ⟨a3, b3⟩, c3⟩
  unfold chMul picAdd picScale interQ
  dsimp only
  congr 1
  · exact Int.mul_assoc r1 r2 r3
  · ext
    · dsimp only
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      have ha1 : r3 * (r1 * a2) = r1 * (r3 * a2) := by rw [← Int.mul_assoc, Int.mul_comm r3 r1, Int.mul_assoc]
      have ha2 : r3 * (r2 * a1) = r2 * (r3 * a1) := by rw [← Int.mul_assoc, Int.mul_comm r3 r2, Int.mul_assoc]
      rw [ha1, ha2]; omega
    · dsimp only
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      have hb1 : r3 * (r1 * b2) = r1 * (r3 * b2) := by rw [← Int.mul_assoc, Int.mul_comm r3 r1, Int.mul_assoc]
      have hb2 : r3 * (r2 * b1) = r2 * (r3 * b1) := by rw [← Int.mul_assoc, Int.mul_comm r3 r2, Int.mul_assoc]
      rw [hb1, hb2]; omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add a1, Int.mul_add b1]
    have h1 : r1 * r2 * c3 = r1 * (r2 * c3) := Int.mul_assoc r1 r2 c3
    have h2 : r1 * a2 * b3 = r1 * (a2 * b3) := Int.mul_assoc r1 a2 b3
    have h3 : r2 * a1 * b3 = a1 * (r2 * b3) := by
      rw [Int.mul_comm r2 a1, Int.mul_assoc]
    have h4 : r1 * b2 * a3 = r1 * (b2 * a3) := Int.mul_assoc r1 b2 a3
    have h5 : r2 * b1 * a3 = b1 * (r2 * a3) := by
      rw [Int.mul_comm r2 b1, Int.mul_assoc]
    have h6 : r3 * (r1 * c2) = r1 * (r3 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm r3 r1, Int.mul_assoc]
    have h7 : r3 * (a1 * b2) = a1 * (r3 * b2) := by
      rw [← Int.mul_assoc, Int.mul_comm r3 a1, Int.mul_assoc]
    have h8 : r3 * (b1 * a2) = b1 * (r3 * a2) := by
      rw [← Int.mul_assoc, Int.mul_comm r3 b1, Int.mul_assoc]
    have h9 : r3 * (r2 * c1) = r2 * r3 * c1 := by
      rw [← Int.mul_assoc, Int.mul_comm r3 r2]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    omega

private lemma chMul_line_zero (u : ChQ) : chMul u (chLine (0, 0)) = u := by
  rcases u with ⟨r, ⟨a, b⟩, c⟩
  unfold chMul chLine picAdd picScale interQ
  dsimp only
  congr 1 <;> simp

private lemma chMul_line (D E : PicQ) : chMul (chLine D) (chLine E) = chLine (picAdd D E) := by
  rcases D with ⟨a1, b1⟩
  rcases E with ⟨a2, b2⟩
  unfold chMul chLine picAdd picScale interQ
  dsimp only
  have h1 : (1 : Int) * 1 = 1 := rfl
  have h2 : (1 * a2 + 1 * a1, 1 * b2 + 1 * b1) = (a1 + a2, b1 + b2) :=
    Prod.ext (by omega) (by omega)
  have h3 : 1 * (a2 * b2) + (a1 * b2 + b1 * a2) + 1 * (a1 * b1) = (a1 + a2) * (b1 + b2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    simp only [Int.one_mul]
    rw [Int.mul_comm b1 a2]
    omega
  rw [h1, h2, h3]

end OMA.P_mo_394882

open OMA.S_mo_394882 OMA.P_mo_394882 in
theorem OMA.solution : type_of% @OMA.S_mo_394882.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro r c20 c21 c10 c11
    let uF := chSub (chBundle r c10 c20) (chBundle r c11 c21)
    let CF := picSub c10 c11
    have hrk : uF.rk = 0 := by unfold uF chSub chBundle; dsimp only; omega
    have hc1 : uF.c1 = CF := rfl
    have hhilb : ∀ x y : Int, hilbBiPoly uF x y = CF.2 * x + CF.1 * y + hrrChi uF := by
      intro x y
      rw [hilbBiPoly_of_rk_zero uF hrk x y, hc1]
    refine ⟨hhilb, ?_, ?_, ?_⟩
    · intro m n t h
      have h' : ∀ x y : Int, CF.2 * x + CF.1 * y + hrrChi uF = m * x + n * y + t := by
        intro x y; rw [← hhilb x y, h x y]
      exact linear_coeff_unique h'
    · rw [hhilb 1 0, hhilb 0 0]; dsimp only [CF]; omega
    · rw [hhilb 0 1, hhilb 0 0]; dsimp only [CF]; omega
  · intro cy len
    let u := chAdd (chCycle cy) (chZeroDim len)
    let D := cycleClass cy
    have hrk : u.rk = 0 := by
      unfold u chAdd chZeroDim; dsimp only; rw [chCycle_rk cy]; rfl
    have hc1 : u.c1 = D := by
      unfold u chAdd chZeroDim picAdd; dsimp only; rw [chCycle_c1 cy]; dsimp only [D]; ext <;> dsimp only <;> omega
    have hhilb : ∀ x y : Int, hilbBiPoly u x y = D.2 * x + D.1 * y + hrrChi u := by
      intro x y
      rw [hilbBiPoly_of_rk_zero u hrk x y, hc1]
    refine ⟨hrk, hc1, hhilb, ?_⟩
    intro m n t h
    have h' : ∀ x y : Int, D.2 * x + D.1 * y + hrrChi u = m * x + n * y + t := by
      intro x y; rw [← hhilb x y, h x y]
    have hD := (linear_coeff_unique h').1
    refine ⟨hD, ?_⟩
    intro heff
    have hnn := cycleClass_nonneg cy heff
    change 0 ≤ D.1 ∧ 0 ≤ D.2 at hnn
    have h1 : D.1 = n := congrArg Prod.fst hD
    have h2 : D.2 = m := congrArg Prod.snd hD
    rw [← h1, ← h2]
    exact hnn
  · refine ⟨chMul_comm, chMul_assoc, chMul_line_zero, chMul_line, ?_, ?_, ?_, ?_, ?_⟩
    · intro u x1 y1 x2 y2
      unfold hilbBiPoly
      rw [chMul_assoc, chMul_line]
      rfl
    · intro ⟨a1, b1⟩ ⟨a2, b2⟩
      unfold interQ; dsimp only
      rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.add_comm]
    · intro ⟨a, b⟩
      unfold interQ; dsimp only
      rw [Int.mul_comm b a]; omega
    · intro ⟨a, b⟩ h
      have h1 := h (1, 0)
      have h2 := h (0, 1)
      unfold interQ at h1 h2; dsimp only at h1 h2
      ext <;> dsimp only <;> omega
    · intro ⟨a, b⟩
      have h00 := (part1 a b 0 0).1
      rw [h00]
      unfold interQ picSub canonicalQ; dsimp only
      simp only [Int.add_zero, Int.sub_eq_add_neg, Int.neg_neg, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      rw [Int.mul_comm b a]
      omega
