import OMAStatements.S_mo_331914
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_331914

theorem OMA.x244w3_fin_check (s : ℤ) (hs : s = 1 ∨ s = -1) (m k : Fin 11) (hm : m ≠ 0) :
    (k.val + 9 ^ ((s % 5).toNat) * m.val) % 11 ≠
      ((((m.val + 9 ^ 0 * m.val) % 11) + 9 ^ 0 * m.val) % 11 + 9 ^ 0 * k.val) % 11 := by
  rcases hs with rfl | rfl
  · revert m k; decide
  · revert m k; decide

def OMA.x244w3_cf (k : ℕ) : Fin 11 := ⟨k % 11, Nat.mod_lt _ (by norm_num)⟩

theorem OMA.solution : type_of% @OMA.S_mo_331914.main := by
  rintro ⟨F, hinj, hsurj, hF⟩
  have h00 : F (0, 0) = (0, 0) := by
    have h := hF (0, 0) (0, 0)
    have e : op 3 ((0 : ℤ), (0 : Fin 11)) (0, 0) = (0, 0) := rfl
    rw [e] at h
    have h1 := congrArg Prod.fst h
    simp only [op] at h1
    have h1' : (F (0, 0)).1 = 0 := by omega
    have h2 := congrArg (fun p : Γ => p.2.val) h
    simp only [op, h1'] at h2
    have hlt := (F (0, 0)).2.isLt
    ext
    · exact h1'
    · simp only [Fin.val_zero]; norm_num at h2; omega
  have hstep : ∀ k : ℕ, op 3 ((0 : ℤ), (OMA.x244w3_cf k)) (0, 1) = (0, (OMA.x244w3_cf (k + 1))) := by
    intro k
    ext
    · simp [op]
    · simp only [op, OMA.x244w3_cf]
      norm_num
  set a := (F (0, 1)).1 with ha
  have hfirst : ∀ k : ℕ, (F (0, (OMA.x244w3_cf k))).1 = k * a := by
    intro k
    induction k with
    | zero => exact (congrArg Prod.fst h00).trans (by simp)
    | succ k ih =>
      have h := hF (0, (OMA.x244w3_cf k)) (0, 1)
      rw [hstep k] at h
      rw [h]
      simp only [op]
      push_cast
      rw [ih]; ring
  have ha0 : a = 0 := by
    have h := hfirst 11
    have e : OMA.x244w3_cf 11 = 0 := rfl
    rw [e, h00] at h
    simp at h
    omega
  have hN : ∀ c : Fin 11, (F (0, c)).1 = 0 := by
    intro c
    have := hfirst c.val
    have ec : OMA.x244w3_cf c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    rw [ec, ha0, mul_zero] at this
    exact this
  set s := (F (1, 0)).1 with hs
  have hZ : ∀ n : ℤ, (F (n, 0)).1 = n * s := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [h00]
    | succ n ih =>
      have e : op 3 ((n : ℤ), (0 : Fin 11)) (1, 0) = ((n : ℤ) + 1, 0) := by
        ext
        · simp [op]
        · simp [op]
      have h := hF ((n : ℤ), 0) (1, 0)
      rw [e] at h
      rw [h]; simp only [op]; rw [ih]; ring
    | pred n ih =>
      have e : op 3 (-(n : ℤ) - 1, (0 : Fin 11)) (1, 0) = (-(n : ℤ), 0) := by
        ext
        · simp [op]
        · simp [op]
      have h := hF (-(n : ℤ) - 1, 0) (1, 0)
      rw [e] at h
      have h1 := congrArg Prod.fst h
      simp only [op] at h1
      rw [ih] at h1
      linarith
  have hphi : ∀ x : Γ, (F x).1 = x.1 * s := by
    rintro ⟨x1, c⟩
    have e : op 3 ((0 : ℤ), c) (x1, 0) = (x1, c) := by
      ext
      · simp [op]
      · simp [op]
    have h := hF (0, c) (x1, 0)
    rw [e] at h
    rw [h]; simp only [op]; rw [hN c, hZ x1]; ring
  have hs1 : s = 1 ∨ s = -1 := by
    obtain ⟨x, hx⟩ := hsurj (1, 0)
    have := hphi x
    rw [hx] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact this.symm)
  set m := (F (0, 1)).2 with hm
  have hF01 : F (0, 1) = (0, m) := by
    ext
    · exact hN 1
    · rfl
  have hm0 : m ≠ 0 := by
    intro h0
    have : F (0, 1) = F (0, 0) := by rw [hF01, h00, h0]
    have := hinj _ _ this
    simp at this
  have hF02 : F (0, 2) = op 9 (0, m) (0, m) := by
    rw [← hF01, ← hF]; rfl
  have hF03 : F (0, 3) = op 9 (op 9 (0, m) (0, m)) (0, m) := by
    rw [← hF02, ← hF01, ← hF]; rfl
  have hF10 : F (1, 0) = (s, (F (1, 0)).2) := rfl
  have e : op 3 ((1 : ℤ), (0 : Fin 11)) (0, 1) = op 3 (0, 3) (1, 0) := rfl
  have h := congrArg F e
  rw [hF, hF, hF01, hF03, hF10] at h
  have h2 := congrArg (fun p : Γ => p.2.val) h
  simp only [op] at h2
  norm_num at h2
  exact OMA.x244w3_fin_check s hs1 m _ hm0 (by simpa using h2)
