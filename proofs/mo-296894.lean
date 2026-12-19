import OMAStatements.S_mo_296894
import Mathlib
-- Credit: @pankajarm
namespace OMA.X296894

open OMA.S_mo_296894

lemma eval_nonneg' (Q : BinQuadForm) (hQ : Q.IsPosDef) (x y : ℤ) : 0 ≤ Q.eval x y := by
  obtain ⟨hA, hd⟩ := hQ
  unfold BinQuadForm.disc at hd
  unfold BinQuadForm.eval
  have h1 : 0 ≤ (4 * Q.A * Q.C - Q.B * Q.B) * (y * y) :=
    mul_nonneg (by linarith) (mul_self_nonneg y)
  have h2 : 0 ≤ 4 * Q.A * (Q.A * x * x + Q.B * x * y + Q.C * y * y) := by
    nlinarith [mul_self_nonneg (2 * Q.A * x + Q.B * y)]
  by_contra hc
  push Not at hc
  nlinarith

lemma eval_pos' (Q : BinQuadForm) (hQ : Q.IsPosDef) (p q r s : ℤ) (h : p * s - q * r = 1) :
    0 < Q.eval p r := by
  obtain ⟨hA, hd⟩ := hQ
  unfold BinQuadForm.disc at hd
  unfold BinQuadForm.eval
  rcases eq_or_ne r 0 with hr | hr
  · subst hr
    have hp : p ≠ 0 := by rintro rfl; simp at h
    have : 0 < p * p := mul_self_pos.mpr hp
    nlinarith
  · have hrr : 0 < r * r := mul_self_pos.mpr hr
    have h1 : 0 < (4 * Q.A * Q.C - Q.B * Q.B) * (r * r) :=
      mul_pos (by linarith) hrr
    have h2 : 0 < 4 * Q.A * (Q.A * p * p + Q.B * p * r + Q.C * r * r) := by
      nlinarith [mul_self_nonneg (2 * Q.A * p + Q.B * r)]
    by_contra hc
    push Not at hc
    nlinarith

lemma transf (Q : BinQuadForm) (p q r s : ℤ) (h : p * s - q * r = 1) (x y : ℤ) :
    Q.eval x y = Q.eval p r * (s * x - q * y) * (s * x - q * y)
      + (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
        * (s * x - q * y) * (p * y - r * x)
      + Q.eval q s * (p * y - r * x) * (p * y - r * x) := by
  have hx : p * (s * x - q * y) + q * (p * y - r * x) = x := by linear_combination x * h
  have hy : r * (s * x - q * y) + s * (p * y - r * x) = y := by linear_combination y * h
  calc Q.eval x y = Q.eval (p * (s * x - q * y) + q * (p * y - r * x))
        (r * (s * x - q * y) + s * (p * y - r * x)) := by rw [hx, hy]
    _ = _ := by unfold BinQuadForm.eval; ring

lemma final' (A B C l : ℤ) (hl : l % 4 = 3) (h3 : 3 ≤ A) (hb1 : -A ≤ B) (hb2 : B ≤ A)
    (hac : A ≤ C) (hd : B * B - 4 * A * C = -4 * l) : 3 * C ≤ l + 1 := by
  rcases eq_or_lt_of_le h3 with he | hlt
  · subst he
    have : B = -3 ∨ B = -2 ∨ B = -1 ∨ B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by omega
    rcases this with h | h | h | h | h | h | h <;> subst h <;> omega
  · have hBB : B * B ≤ A * A := by nlinarith
    have hm : (A - 3) * A ≤ (A - 3) * C := mul_le_mul_of_nonneg_left hac (by linarith)
    nlinarith

lemma reduce (Q : BinQuadForm) (hQ : Q.IsPosDef) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      -Q.eval p r ≤ 2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s ∧
      2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s ≤ Q.eval p r ∧
      Q.eval p r ≤ Q.eval q s := by
  classical
  have hex : ∃ m : ℕ, ∃ p q r s : ℤ, p * s - q * r = 1 ∧ Q.eval p r = (m : ℤ) :=
    ⟨Q.A.toNat, 1, 0, 0, 1, by ring, by
      have := hQ.1
      simp [BinQuadForm.eval]; omega⟩
  obtain ⟨p, q, r, s, hdet, hm⟩ := Nat.find_spec hex
  have hmin : ∀ p' q' r' s' : ℤ, p' * s' - q' * r' = 1 →
      ((Nat.find hex : ℕ) : ℤ) ≤ Q.eval p' r' := by
    intro p' q' r' s' h'
    have h0 := eval_nonneg' Q hQ p' r'
    have hP : ∃ p q r s : ℤ, p * s - q * r = 1 ∧ Q.eval p r = ((Q.eval p' r').toNat : ℤ) :=
      ⟨p', q', r', s', h', by omega⟩
    have := Nat.find_min' hex hP
    omega
  set m : ℤ := ((Nat.find hex : ℕ) : ℤ) with hmdef
  have hpos := eval_pos' Q hQ p q r s hdet
  set B0 := 2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s with hB0
  set t := (m - B0) / (2 * m) with ht
  have he := Int.emod_add_mul_ediv (m - B0) (2 * m)
  have hn := Int.emod_nonneg (m - B0) (show 2 * m ≠ 0 by omega)
  have hl := Int.emod_lt_of_pos (m - B0) (show 0 < 2 * m by omega)
  have hB1 : 2 * Q.A * p * (q + t * p) + Q.B * (p * (s + t * r) + (q + t * p) * r)
      + 2 * Q.C * r * (s + t * r) = B0 + 2 * m * t := by
    rw [hB0, ← hm]; unfold BinQuadForm.eval; ring
  have hdet1 : p * (s + t * r) - (q + t * p) * r = 1 := by linear_combination hdet
  refine ⟨p, q + t * p, r, s + t * r, hdet1, ?_, ?_, ?_⟩
  · rw [hB1, hm]; linarith
  · rw [hB1, hm]; linarith
  · rw [hm]
    exact hmin (q + t * p) (-p) (s + t * r) (-r) (by linear_combination hdet1)

theorem solve (l : Int) (hl : l % 4 = 3) (_hl0 : 0 < l) (Q : BinQuadForm)
    (hQ : Q.IsPosDef) (hP : Q.IsPrimitive) (h1 : ¬ Q.Represents 1) (hd : Q.disc = -4 * l) :
    ∃ p q r s : Int, p * s - q * r = 1 ∧
      3 ≤ Q.eval p r ∧ Q.eval p r ≤ Q.eval q s ∧ 3 * Q.eval q s ≤ l + 1 := by
  obtain ⟨p, q, r, s, hdet, hb1, hb2, hac⟩ := reduce Q hQ
  have hpos := eval_pos' Q hQ p q r s hdet
  have hdisc : (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      * (2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s)
      - 4 * Q.eval p r * Q.eval q s = -4 * l := by
    unfold BinQuadForm.disc at hd
    unfold BinQuadForm.eval
    have : (p * s - q * r) * (p * s - q * r) * (Q.B * Q.B - 4 * Q.A * Q.C) = -4 * l := by
      rw [hdet, hd]; ring
    linear_combination this
  have hne1 : Q.eval p r ≠ 1 := fun h => h1 ⟨p, r, h⟩
  have hne2 : Q.eval p r ≠ 2 := by
    intro h2
    generalize hBg : 2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s = B' at hb1 hb2 hdisc
    have htr := transf Q p q r s hdet
    rw [hBg, h2] at htr
    rw [h2] at hb1 hb2 hdisc
    generalize hCg : Q.eval q s = C' at hdisc htr
    have hcases : B' = -2 ∨ B' = -1 ∨ B' = 0 ∨ B' = 1 ∨ B' = 2 := by omega
    have hev : ∀ x y : ℤ, 2 ∣ Q.eval x y := by
      intro x y
      rw [htr x y]
      have hc : ∃ c, C' = 2 * c := by
        refine ⟨C' / 2, ?_⟩
        rcases hcases with h | h | h | h | h <;> subst h <;> omega
      obtain ⟨c, hc⟩ := hc
      subst hc
      rcases hcases with h | h | h | h | h <;> subst h
      · exact ⟨(s * x - q * y) * (s * x - q * y) - (s * x - q * y) * (p * y - r * x)
          + c * (p * y - r * x) * (p * y - r * x), by ring⟩
      · omega
      · omega
      · omega
      · exact ⟨(s * x - q * y) * (s * x - q * y) + (s * x - q * y) * (p * y - r * x)
          + c * (p * y - r * x) * (p * y - r * x), by ring⟩
    have hA : 2 ∣ Q.A := by have := hev 1 0; simpa [BinQuadForm.eval] using this
    have hC : 2 ∣ Q.C := by have := hev 0 1; simpa [BinQuadForm.eval] using this
    have hABC : 2 ∣ Q.A + Q.B + Q.C := by
      have := hev 1 1; simpa [BinQuadForm.eval] using this
    have hB : 2 ∣ Q.B := by
      have := dvd_sub (dvd_sub hABC hA) hC
      have e : Q.A + Q.B + Q.C - Q.A - Q.C = Q.B := by ring
      rwa [e] at this
    rcases hP 2 hA hB hC with h | h <;> omega
  have h3 : 3 ≤ Q.eval p r := by omega
  exact ⟨p, q, r, s, hdet, h3, hac, final' _ _ _ l hl h3 hb1 hb2 hac hdisc⟩

end OMA.X296894

theorem OMA.solution : type_of% @OMA.S_mo_296894.main := by
  intro l hl hl0 Q hQ hP h1 hd
  exact OMA.X296894.solve l hl hl0 Q hQ hP h1 hd
