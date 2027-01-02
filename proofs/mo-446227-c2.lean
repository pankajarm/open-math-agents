import OMAStatements.S_mo_446227_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Parity

open OMA.S_mo_446227_c2 Polynomial

private theorem build (n : ℕ) (d : ℤ) : ∃ χ, Euler n d χ := by
  induction n with
  | zero =>
    refine ⟨d * (1 : ℤ[X]).coeff 0, 1, 2-d, ?_, rfl⟩
    simp only [map_sub, map_ofNat]
    ring
  | succ n ih =>
    obtain ⟨_, P, a, he, _⟩ := ih
    let Q := (X+1)*P + C a
    refine ⟨d*Q.coeff 0, Q, (1-d)*a+1, ?_, rfl⟩
    rw [show n.succ + 2 = n+2+1 by omega, pow_succ, he]
    simp only [Q, map_add, map_sub, map_mul, map_one]
    ring

private theorem formula {n : ℕ} {d χ : ℤ} (e : Euler n d χ) :
    d*χ = (1-d)^(n+2) - 1 + d*(n+2) := by
  obtain ⟨P,a,he,rfl⟩ := e
  have ha := congrArg (fun p : ℤ[X] => coeff p 1) he
  simp [coeff_X_add_one_pow, coeff_X_mul, coeff_one, add_mul] at ha
  have hv := congrArg (fun p : ℤ[X] => eval (-d) p) he
  simp [neg_add_eq_sub] at hv
  linear_combination -hv - d * ha

private theorem growth (n : ℕ) (d : ℤ) (hn : 2 ≤ n) (hd : (n:ℤ)+2 ≤ d) :
    d*((n:ℤ)+2) < (d-1)^(n+2) := by
  calc
    d*((n:ℤ)+2) ≤ d*d := mul_le_mul_of_nonneg_left hd (by omega)
    _ < 3*(d-1)^2 := by nlinarith [sq_nonneg (d-3)]
    _ ≤ (d-1)^3 := by nlinarith [mul_nonneg (sq_nonneg (d-1)) (show 0 ≤ d-1-3 by omega)]
    _ ≤ (d-1)^(n+2) := pow_le_pow_right₀ (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_446227_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d hd
    obtain ⟨χ, hχ⟩ := build n d
    refine ⟨χ, hχ, ?_⟩
    intro y hy
    exact mul_left_cancel₀ hd.ne' ((formula hy).trans (formula hχ).symm)
  · intro n d χ hχ
    have eq := formula hχ
    refine ⟨eq, ?_, ?_⟩
    · intro hd
      subst d
      simp at eq
      omega
    intro hn hd
    have hg := growth n d hn hd
    have hp : 0 < d := by omega
    rw [show 1-d = -(d-1) by ring] at eq
    constructor
    · intro he
      have hev : Even (n+2) := he.add (by decide : Even 2)
      rw [hev.neg_pow] at eq
      apply pos_of_mul_pos_right _ hp.le
      nlinarith
    · intro ho
      have hod : Odd (n+2) := ho.add_even (by decide : Even 2)
      rw [hod.neg_pow] at eq
      by_contra! h
      nlinarith [mul_nonneg hp.le h]
  · obtain ⟨χ,h⟩ := build 3 1
    have e := formula h
    norm_num at e
    rwa [e] at h
  · obtain ⟨χ,h⟩ := build 3 5
    have e := formula h
    norm_num at e
    have hχ : χ = -200 := by omega
    rwa [hχ] at h
