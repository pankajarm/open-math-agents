import OMAStatements.S_mo_489658_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_489658_c2

private theorem inc (z r c : ℝ) (hr : 0 < r) :
    2*c*z ≤ z^2/r + c^2*r := by
  have h : 2*c*z - c^2*r ≤ z^2/r := by
    apply (le_div_iff₀ hr).mpr
    linarith [sq_nonneg (z-c*r)]
  linarith

private theorem estimate {a : ℝ} (ha : 0 < a) (u : ℝ → ℝ)
    {x : ℝ} (L : List ℝ) (hx : 0 < x) (hL : mesh x L) (A : ℝ)
    (acc : ∀ c : ℝ, 2*c*u x ≤ A + c^2*(1/a - 1/x)) :
    0 ≤ energy u x L ∧ 3*a*mass u x L ≤ (1-x^3)*(A+energy u x L) := by
  induction L generalizing A x with
  | nil =>
    have hx' : x = 1 := hL
    simp [energy,mass,hx']
  | cons y L ih =>
    obtain ⟨hxy,hl⟩ : x < y ∧ mesh y L := hL
    have hy := hx.trans hxy
    have hr : 0 < 1/x - 1/y := sub_pos.mpr (one_div_lt_one_div_of_lt hx hxy)
    let e := (u y-u x)^2 / (1/x - 1/y)
    have he : 0 ≤ e := div_nonneg (sq_nonneg _) hr.le
    have nextBound : ∀ c : ℝ, 2*c*u y ≤ (A+e) + c^2*(1/a - 1/y) := by
      intro c
      unfold e
      linarith [acc c, inc (u y-u x) _ c hr]
    obtain ⟨hE,hM⟩ := ih hy hl (A+e) nextBound
    have htrial : a*(u y)^2 ≤ A+e := by
      have h := nextBound (a * u y)
      rw [mul_sub, show (a*u y)^2*(1/a) = a*(u y)^2 by field_simp] at h
      linarith [mul_nonneg (sq_nonneg (a * u y)) (one_div_pos.mpr hy).le]
    have hvol : 0 ≤ y^3-x^3 := sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy.le 3)
    rw [mass,energy]
    change 0 ≤ e + energy u y L ∧ _ ≤ (1-x^3)*(A + (e + energy u y L))
    refine ⟨add_nonneg he hE, ?_⟩
    have hadd := mul_le_mul_of_nonneg_left
      (htrial.trans (le_add_of_nonneg_right hE)) hvol
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_489658_c2.main := by
  intro a u ha _ hu
  have all : ∀ L, mesh a L →
      0 ≤ energy u a L ∧ 3*a*mass u a L ≤ (1-a^3)*energy u a L := by
    intro L hL
    simpa only [zero_add] using estimate ha u L ha hL 0 (fun c => by simp [hu])
  refine ⟨fun L hL => (all L hL).2, ?_⟩
  intro E M happ
  by_contra! h
  let δ := (3*a*M-E)/(2*(1+3*a))
  have hd : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ : δ * (2*(1+3*a)) = 3*a*M-E := div_mul_cancel₀ _ (by linarith)
  obtain ⟨L,hl,he,hm⟩ := happ δ hd
  obtain ⟨hE,hM⟩ := all L hl
  linarith [mul_nonneg (pow_nonneg ha.le 3) hE,
    mul_le_mul_of_nonneg_left hm ha.le]
