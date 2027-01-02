import OMAStatements.S_mo_242206_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_242206_c2

theorem OMA.solution : type_of% @OMA.S_mo_242206_c2.main := by
  intro w h
  have wn (n : ℕ) : w (n+1) ≠ 0 := by
    intro h0
    have a := h n
    rw [h0,zero_pow (by decide : (2:ℕ) ≠ 0)] at a
    have e : ((n+1:ℕ) : ℂ) = 0 := by simpa using a.symm
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) e
  have nz (n : ℕ) : normF w n ≠ 0 := by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => exact mul_ne_zero (wn n) ih
  have u (f : Coeff) (n : ℕ) : rise w f n / normF w n = up (B w f) n := by
    cases n with
    | zero => simp [rise,up]
    | succ n =>
      simp only [rise,normF,up,B]
      exact mul_div_mul_left _ _ (wn n)
  have d (f : Coeff) (n : ℕ) : fall w f n / normF w n = down (B w f) n := by
    simp only [fall,down,B,normF]
    have a := wn n
    have b := nz n
    rw [← h n]
    field_simp

  refine ⟨?_,?_,?_⟩
  · intro f
    constructor <;> funext n
    · exact mul_div_cancel_right₀ _ (nz n)
    · exact div_mul_cancel₀ _ (nz n)
  · intro f
    have hx : B w (Xh w f) = Xs (B w f) := by
      funext n
      change (fall w f n + rise w f n) / normF w n = _
      rw [add_div,d,u]
      rfl
    have hy : B w (Yh w f) = Ys (B w f) := by
      funext n
      change (Complex.I * (rise w f n - fall w f n)) / normF w n = _
      rw [mul_div_assoc,sub_div,u,d]
      rfl
    refine ⟨hx,hy,?_⟩
    funext n
    simp only [Zh,Zs, Pi.neg_apply, Pi.add_apply, ← hx, ← hy, B, neg_div, add_div]
  · intro f n
    refine ⟨?_,?_,?_⟩ <;> cases n <;> simp [Xs,Ys,Zs,down,up] <;> ring
