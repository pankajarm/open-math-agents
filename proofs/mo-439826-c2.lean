import OMAStatements.S_mo_439826_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open OMA.S_mo_439826_c2

private theorem regular (x : E) (hx : ∀ y, e8 x y = 0) : x = 0 := by
  let basis (i : ℕ) : E := fun j => if j.val = i then 1 else 0
  have h0 := hx (basis 0)
  have h1 := hx (basis 1)
  have h2 := hx (basis 2)
  have h3 := hx (basis 3)
  have h4 := hx (basis 4)
  have h5 := hx (basis 5)
  have h6 := hx (basis 6)
  have h7 := hx (basis 7)
  norm_num [e8, basis] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  change x i = 0
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_439826_c2.main := by
  refine ⟨?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro v w
    simp [embed, mul_add]
  · rintro ⟨x,a,b,c⟩ h
    have hx : x = 0 := by
      apply regular
      intro y
      have hy := h (y,0,0,0)
      simp [pairing, form, embed, crossTerm] at hy
      omega
    have ha := h (0,1,0,0)
    have hb := h (0,0,1,0)
    have hc := h (0,0,0,1)
    norm_num [pairing, form, embed, crossTerm, e8] at ha hb hc
    have aa : a = 0 := by omega
    have bb : b = 0 := by omega
    have cc : c = 0 := by omega
    rw [hx, aa, bb, cc]
    rfl
  · exact ⟨(0,1,0,0), by norm_num [pairing, form, embed, crossTerm, e8]⟩
  · exact ⟨(0,0,1,0), by norm_num [pairing, form, embed, crossTerm, e8]⟩
  · rintro ⟨x,a,b,c⟩
    have hd : 4 ∣ pairing (x,a,b,c) (x,a,b,c) := by
      refine ⟨a^2-b^2-c^2 - (x 0^2+x 1^2+x 2^2+x 3^2+x 4^2+x 5^2+x 6^2+x 7^2) +
        x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 5 + x 5*x 6 + x 2*x 7, ?_⟩
      simp only [pairing, form, embed, crossTerm, e8]
      ring
    exact ⟨hd, by omega⟩
