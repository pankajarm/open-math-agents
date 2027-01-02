import OMAStatements.S_oeis_a400216_c2
import Mathlib

/-- (i), with the proof on upstream main (proofs/oeis-a400216.lean), namespaces renamed. -/
theorem HelixC2.former : PowerSeries.mk OMA.S_oeis_a400216_c2.a *
      ((3 * PowerSeries.X - 1) ^ 2 * (9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1)) =
    54 * PowerSeries.X ^ 6 - 84 * PowerSeries.X ^ 5 - 66 * PowerSeries.X ^ 4 +
      23 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 2 + PowerSeries.X - 1 := by
  open OMA.S_oeis_a400216_c2 PowerSeries in
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [mul_sub, mul_add, ← mul_assoc, pow_succ, coeff_X, a, V,
      ← map_ofNat (C : ℚ →+* _)] <;>
    (try split_ifs) <;> first | omega | ring

namespace HelixC2

lemma alg (α0 α1 α2 β0 β1 β2 D0 D1 D2 E0 E1 E2 : ℝ)
    (hα : α0^2+α1^2+α2^2 = 8) (hβ : β0^2+β1^2+β2^2 = 8) (hαβ : α0*β0+α1*β1+α2*β2 = 4)
    (hDa : D0*α0+D1*α1+D2*α2 = 0) (hDb : D0*β0+D1*β1+D2*β2 = 0)
    (hEa : E0*α0+E1*α1+E2*α2 = 0) (hEb : E0*β0+E1*β1+E2*β2 = 0)
    (hDE : D0^2+D1^2+D2^2 = E0^2+E1^2+E2^2) :
    (D0 = E0 ∧ D1 = E1 ∧ D2 = E2) ∨ (D0 = -E0 ∧ D1 = -E1 ∧ D2 = -E2) := by
  obtain ⟨N0, hN0⟩ : ∃ x : ℝ, x = α1*β2-α2*β1 := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ x : ℝ, x = α2*β0-α0*β2 := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ x : ℝ, x = α0*β1-α1*β0 := ⟨_, rfl⟩
  have hN : N0^2+N1^2+N2^2 = 48 := by
    rw [hN0, hN1, hN2]
    linear_combination (β0^2+β1^2+β2^2) * hα + 8 * hβ - (α0*β0+α1*β1+α2*β2 + 4) * hαβ
  have par : ∀ d0 d1 d2 : ℝ, d0*α0+d1*α1+d2*α2 = 0 → d0*β0+d1*β1+d2*β2 = 0 →
      48 * d0 = (d0*N0+d1*N1+d2*N2) * N0 ∧ 48 * d1 = (d0*N0+d1*N1+d2*N2) * N1 ∧
      48 * d2 = (d0*N0+d1*N1+d2*N2) * N2 := by
    intro d0 d1 d2 ha hb
    rw [← hN]
    subst hN0 hN1 hN2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(((α2*β0-α0*β2))*β2 - (α0*β1-α1*β0)*β1)) * ha +
        (((α2*β0-α0*β2))*α2 - (α0*β1-α1*β0)*α1) * hb
    · linear_combination (-(((α0*β1-α1*β0))*β0 - (α1*β2-α2*β1)*β2)) * ha +
        (((α0*β1-α1*β0))*α0 - (α1*β2-α2*β1)*α2) * hb
    · linear_combination (-(((α1*β2-α2*β1))*β1 - (α2*β0-α0*β2)*β0)) * ha +
        (((α1*β2-α2*β1))*α1 - (α2*β0-α0*β2)*α0) * hb
  obtain ⟨d0, d1, d2⟩ := par D0 D1 D2 hDa hDb
  obtain ⟨e0, e1, e2⟩ := par E0 E1 E2 hEa hEb
  have sD : (D0*N0+D1*N1+D2*N2)^2 = 48 * (D0^2+D1^2+D2^2) := by
    linear_combination (-D0) * d0 - D1 * d1 - D2 * d2
  have sE : (E0*N0+E1*N1+E2*N2)^2 = 48 * (E0^2+E1^2+E2^2) := by
    linear_combination (-E0) * e0 - E1 * e1 - E2 * e2
  have : ((D0*N0+D1*N1+D2*N2) - (E0*N0+E1*N1+E2*N2)) *
      ((D0*N0+D1*N1+D2*N2) + (E0*N0+E1*N1+E2*N2)) = 0 := by
    linear_combination sD - sE + 48 * hDE
  rcases mul_eq_zero.mp this with h | h
  · left
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/48 : ℝ) * (d0 - e0 + N0 * h)
    · linear_combination (1/48 : ℝ) * (d1 - e1 + N1 * h)
    · linear_combination (1/48 : ℝ) * (d2 - e2 + N2 * h)
  · right
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1/48 : ℝ) * (d0 + e0 + N0 * h)
    · linear_combination (1/48 : ℝ) * (d1 + e1 + N1 * h)
    · linear_combination (1/48 : ℝ) * (d2 + e2 + N2 * h)


/-- Squared Euclidean distance in coordinates. -/
def sq (x y : Fin 3 → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

lemma sq_eq (x y : Fin 3 → ℝ) :
    sq x y = (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 := by
  simp [sq, Fin.sum_univ_three]

/-- In 3-space, the points at squared distance 8 from the three vertices of an equilateral
triangle of squared side 8 are one point `P` and its mirror image. -/
lemma two_pts (A B C P Q : Fin 3 → ℝ) (hAB : sq A B = 8) (hAC : sq A C = 8) (hBC : sq B C = 8)
    (hPA : sq P A = 8) (hPB : sq P B = 8) (hPC : sq P C = 8)
    (hQA : sq Q A = 8) (hQB : sq Q B = 8) (hQC : sq Q C = 8) :
    Q = P ∨ Q = fun i => 2 / 3 * (A i + B i + C i) - P i := by
  rw [sq_eq] at hAB hAC hBC hPA hPB hPC hQA hQB hQC
  have hα : (B 0 - A 0)^2 + (B 1 - A 1)^2 + (B 2 - A 2)^2 = 8 := by linear_combination hAB
  have hβ : (C 0 - A 0)^2 + (C 1 - A 1)^2 + (C 2 - A 2)^2 = 8 := by linear_combination hAC
  have hαβ : (B 0 - A 0)*(C 0 - A 0) + (B 1 - A 1)*(C 1 - A 1) + (B 2 - A 2)*(C 2 - A 2) = 4 := by
    linear_combination (1/2 : ℝ) * (hAB + hAC - hBC)
  have hDa : (Q 0 - (A 0 + B 0 + C 0)/3)*(B 0 - A 0) + (Q 1 - (A 1 + B 1 + C 1)/3)*(B 1 - A 1) +
      (Q 2 - (A 2 + B 2 + C 2)/3)*(B 2 - A 2) = 0 := by
    linear_combination (1/2 : ℝ) * (hQA - hQB) - (1/6 : ℝ) * (hAC - hBC)
  have hDb : (Q 0 - (A 0 + B 0 + C 0)/3)*(C 0 - A 0) + (Q 1 - (A 1 + B 1 + C 1)/3)*(C 1 - A 1) +
      (Q 2 - (A 2 + B 2 + C 2)/3)*(C 2 - A 2) = 0 := by
    linear_combination (1/2 : ℝ) * (hQA - hQC) - (1/6 : ℝ) * (hAB - hBC)
  have hEa : (P 0 - (A 0 + B 0 + C 0)/3)*(B 0 - A 0) + (P 1 - (A 1 + B 1 + C 1)/3)*(B 1 - A 1) +
      (P 2 - (A 2 + B 2 + C 2)/3)*(B 2 - A 2) = 0 := by
    linear_combination (1/2 : ℝ) * (hPA - hPB) - (1/6 : ℝ) * (hAC - hBC)
  have hEb : (P 0 - (A 0 + B 0 + C 0)/3)*(C 0 - A 0) + (P 1 - (A 1 + B 1 + C 1)/3)*(C 1 - A 1) +
      (P 2 - (A 2 + B 2 + C 2)/3)*(C 2 - A 2) = 0 := by
    linear_combination (1/2 : ℝ) * (hPA - hPC) - (1/6 : ℝ) * (hAB - hBC)
  have hDE : (Q 0 - (A 0 + B 0 + C 0)/3)^2 + (Q 1 - (A 1 + B 1 + C 1)/3)^2 +
      (Q 2 - (A 2 + B 2 + C 2)/3)^2 = (P 0 - (A 0 + B 0 + C 0)/3)^2 +
      (P 1 - (A 1 + B 1 + C 1)/3)^2 + (P 2 - (A 2 + B 2 + C 2)/3)^2 := by
    linear_combination hQA - hPA - (2/3 : ℝ) * (hDa + hDb - hEa - hEb)
  rcases alg _ _ _ _ _ _ _ _ _ _ _ _ hα hβ hαβ hDa hDb hEa hEb hDE with h | h
  · left
    funext i
    fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2]
  · right
    funext i
    fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2]

end HelixC2

namespace HelixC2

open OMA.S_oeis_a400216_c2

/-- Squared distance over the rationals. -/
def sqQ (x y : Fin 3 → ℚ) : ℚ := (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2

/-- Four consecutive vertices of `V` are pairwise at squared distance 8. -/
def Tet (n : ℕ) : Prop :=
  sqQ (V n) (V (n+1)) = 8 ∧ sqQ (V n) (V (n+2)) = 8 ∧ sqQ (V n) (V (n+3)) = 8 ∧
  sqQ (V (n+1)) (V (n+2)) = 8 ∧ sqQ (V (n+1)) (V (n+3)) = 8 ∧ sqQ (V (n+2)) (V (n+3)) = 8

lemma V4 (n : ℕ) (i : Fin 3) :
    V (n + 4) i = 2 / 3 * (V (n + 1) i + V (n + 2) i + V (n + 3) i) - V n i := rfl

lemma tet (n : ℕ) : Tet n := by
  induction n with
  | zero =>
    unfold Tet sqQ
    simp [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  | succ n ih =>
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := ih
    show sqQ (V (n+1)) (V (n+2)) = 8 ∧ sqQ (V (n+1)) (V (n+3)) = 8 ∧ sqQ (V (n+1)) (V (n+4)) = 8 ∧
      sqQ (V (n+2)) (V (n+3)) = 8 ∧ sqQ (V (n+2)) (V (n+4)) = 8 ∧ sqQ (V (n+3)) (V (n+4)) = 8
    unfold sqQ at *
    simp only [V4]
    refine ⟨h12, h13, ?_, h23, ?_, ?_⟩
    · linear_combination (2/9 : ℚ) * h12 + (2/9 : ℚ) * h13 - (4/9 : ℚ) * h23 - (1/3 : ℚ) * h01 +
        (2/3 : ℚ) * h02 + (2/3 : ℚ) * h03
    · linear_combination (2/9 : ℚ) * h12 + (2/9 : ℚ) * h23 - (4/9 : ℚ) * h13 - (1/3 : ℚ) * h02 +
        (2/3 : ℚ) * h01 + (2/3 : ℚ) * h03
    · linear_combination (2/9 : ℚ) * h13 + (2/9 : ℚ) * h23 - (4/9 : ℚ) * h12 - (1/3 : ℚ) * h03 +
        (2/3 : ℚ) * h01 + (2/3 : ℚ) * h02

lemma no_back (n : ℕ) : V (n + 4) ≠ V n := by
  intro h
  obtain ⟨h01, -, -, h12, h13, h23⟩ := tet n
  have e : ∀ i, V n i = (V (n+1) i + V (n+2) i + V (n+3) i) / 3 := by
    intro i
    have := congrFun h i
    rw [V4] at this
    linarith
  unfold sqQ at *
  rw [e 0, e 1, e 2] at h01
  have : (8 : ℚ) = 8 / 3 := by
    linear_combination -h01 + (2/9 : ℚ) * h12 + (2/9 : ℚ) * h13 - (1/9 : ℚ) * h23
  norm_num at this

/-- `V` as real coordinates. -/
noncomputable def P (n : ℕ) : Fin 3 → ℝ := fun i => (V n i : ℝ)

lemma sq_P (n m : ℕ) : sq (P n) (P m) = ((sqQ (V n) (V m) : ℚ) : ℝ) := by
  rw [sq_eq]; simp only [P, sqQ]; push_cast; ring

lemma sq_symm (x y : Fin 3 → ℝ) : sq x y = sq y x := by
  rw [sq_eq, sq_eq]; ring

lemma tetR (n : ℕ) : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → sq (P (n + i)) (P (n + j)) = 8 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := tet n
  have r : ∀ k m : ℕ, sqQ (V k) (V m) = 8 → sq (P k) (P m) = 8 := by
    intro k m h; rw [sq_P, h]; norm_num
  intro i j hi hj hij
  interval_cases i <;> interval_cases j <;> (try simp only [add_zero]) <;>
    first
    | exact absurd rfl hij
    | exact r _ _ ‹_›
    | (rw [sq_symm]; exact r _ _ ‹_›)

lemma dist_sq' (x y : EuclideanSpace ℝ (Fin 3)) : dist x y ^ 2 = sq ⇑x ⇑y := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp [sq, Real.dist_eq, sq_abs]

lemma P0 : P 0 = ![-1, -1, -1] := by
  first | (funext i; done) | (funext i; fin_cases i <;> simp [P, V])
lemma P1 : P 1 = ![-1, 1, 1] := by
  first | (funext i; done) | (funext i; fin_cases i <;> simp [P, V])
lemma P2 : P 2 = ![1, -1, 1] := by
  first | (funext i; done) | (funext i; fin_cases i <;> simp [P, V])
lemma P3 : P 3 = ![1, 1, -1] := by
  first | (funext i; done) | (funext i; fin_cases i <;> simp [P, V])

lemma P4 (n : ℕ) : P (n + 4) = fun i => 2 / 3 * (P (n+1) i + P (n+2) i + P (n+3) i) - P n i := by
  funext i; simp only [P, V4]; push_cast; ring

/-- Every helix is `V`. -/
lemma helix_eq (w : ℕ → EuclideanSpace ℝ (Fin 3)) (hw : IsHelix w) : ∀ n, ⇑(w n) = P n := by
  obtain ⟨h0, h1, h2, h3, hd, hb⟩ := hw
  have hs : ∀ n i j : ℕ, i < 4 → j < 4 → i ≠ j → sq ⇑(w (n + i)) ⇑(w (n + j)) = 8 := by
    intro n i j hi hj hij
    rw [← dist_sq', hd n i j hi hj hij, dist_sq', h0, h1]
    simp [sq_eq]; norm_num
  have key : ∀ n, ⇑(w n) = P n ∧ ⇑(w (n+1)) = P (n+1) ∧ ⇑(w (n+2)) = P (n+2) ∧
      ⇑(w (n+3)) = P (n+3) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0, P0]
      · rw [h1, P1]
      · rw [h2, P2]
      · rw [h3, P3]
    | succ n ih =>
      obtain ⟨e0, e1, e2, e3⟩ := ih
      refine ⟨e1, e2, e3, ?_⟩
      have t := tetR n
      have hQA := hs (n + 1) 3 0 (by omega) (by omega) (by omega)
      have hQB := hs (n + 1) 3 1 (by omega) (by omega) (by omega)
      have hQC := hs (n + 1) 3 2 (by omega) (by omega) (by omega)
      simp only [show n + 1 + 3 = n + 4 by omega, show n + 1 + 0 = n + 1 by omega,
        show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at hQA hQB hQC ⊢
      rw [e1] at hQA; rw [e2] at hQB; rw [e3] at hQC
      have tt : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → sq (P (n + i)) (P (n + j)) = 8 := t
      have hAB := tt 1 2 (by omega) (by omega) (by omega)
      have hAC := tt 1 3 (by omega) (by omega) (by omega)
      have hBC := tt 2 3 (by omega) (by omega) (by omega)
      have hPA := tt 0 1 (by omega) (by omega) (by omega)
      have hPB := tt 0 2 (by omega) (by omega) (by omega)
      have hPC := tt 0 3 (by omega) (by omega) (by omega)
      simp only [add_zero] at hPA hPB hPC
      rcases two_pts _ _ _ _ _ hAB hAC hBC hPA hPB hPC hQA hQB hQC with h | h
      · exfalso
        apply hb n
        apply PiLp.ext
        intro i
        rw [show (w (n + 4)) i = (⇑(w (n + 4))) i from rfl, h, ← e0]
      · rw [h, P4]
  exact fun n => (key n).1

lemma gf_real (f : ℕ → ℝ) (hf : ∀ n, f n = (V n 0 : ℝ)) :
    PowerSeries.mk (fun n => (if n ≤ 3 then 1 else (3 : ℝ) ^ (n - 3)) * f n) *
        ((3 * PowerSeries.X - 1) ^ 2 * (9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X + 1)) =
      54 * PowerSeries.X ^ 6 - 84 * PowerSeries.X ^ 5 - 66 * PowerSeries.X ^ 4 +
        23 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 2 + PowerSeries.X - 1 := by
  have hm : PowerSeries.mk (fun n => (if n ≤ 3 then 1 else (3 : ℝ) ^ (n - 3)) * f n) =
      PowerSeries.map (Rat.castHom ℝ) (PowerSeries.mk a) := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, a, hf]
    split_ifs <;> simp
  have := congrArg (PowerSeries.map (Rat.castHom ℝ)) former
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, PowerSeries.map_X, map_one] at this
  rw [hm, this]

end HelixC2

theorem OMA.solution : type_of% @OMA.S_oeis_a400216_c2.main := by
  refine ⟨HelixC2.former, ⟨fun n => WithLp.toLp 2 (HelixC2.P n), ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show WithLp.toLp 2 (HelixC2.P 0) = _
      rw [HelixC2.P0]
    · show WithLp.toLp 2 (HelixC2.P 1) = _
      rw [HelixC2.P1]
    · show WithLp.toLp 2 (HelixC2.P 2) = _
      rw [HelixC2.P2]
    · show WithLp.toLp 2 (HelixC2.P 3) = _
      rw [HelixC2.P3]
    · intro n i j hi hj hij
      have e : ∀ x y : EuclideanSpace ℝ (Fin 3), dist x y = Real.sqrt (HelixC2.sq ⇑x ⇑y) := by
        intro x y
        rw [← HelixC2.dist_sq', Real.sqrt_sq dist_nonneg]
      rw [e, e]
      rw [HelixC2.tetR n i j hi hj hij,
        HelixC2.tetR 0 0 1 (by omega) (by omega) (by omega)]
    · intro n h
      apply HelixC2.no_back n
      funext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h
      simp only [HelixC2.P] at this
      exact_mod_cast this
  · intro w hw
    exact HelixC2.gf_real _ (fun n => by rw [HelixC2.helix_eq w hw n]; rfl)
