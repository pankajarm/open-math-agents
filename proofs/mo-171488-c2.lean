import OMAStatements.S_mo_171488_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_171488_c2
variable {I J : Type} [Fintype I] [Fintype J] {r : ℝ → ℝ}

private theorem sc (a : ℝ) (x : I → ℝ) : Q (a • x) = a^2 * Q x := by
  simp [Q,mul_pow,Finset.mul_sum]

private theorem cancel {a : ℝ} {x y : I → ℝ} (ha : a ≠ 0) (h : a • x = a • y) :
    x = y := by
  simpa [smul_smul,ha] using congrArg (fun z => a⁻¹ • z) h

private theorem mix (hr : ∀ a, 0 ≤ a → 0 ≤ r a ∧ (r a)^2 = a)
    (u : LeftW I J) (v : RightW I J) :
    leftChart r u.val = rightChart r v.val ↔ u.val = v.val := by
  obtain ⟨hu,hu'⟩ := u.property
  obtain ⟨hv,hv'⟩ := v.property
  have one : r 1 = 1 := by
    obtain ⟨a,b⟩ := hr 1 zero_le_one
    nlinarith
  constructor
  · intro h
    have x : r (2-Q u.val.2) • u.val.1 = v.val.1 := congrArg Prod.fst h
    have y : u.val.2 = r (2-Q v.val.1) • v.val.2 := congrArg Prod.snd h
    have eq := congrArg Q x
    rw [sc,hu,(hr _ (by linarith : 0 ≤ 2-Q u.val.2)).2] at eq
    rw [show 2-Q u.val.2 = 1 by linarith,one,one_smul] at x
    rw [show 2-Q v.val.1 = 1 by linarith,one,one_smul] at y
    exact Prod.ext x y
  · intro e
    rw [e] at hu ⊢
    simp [leftChart,rightChart,hu,hv',show (2:ℝ)-1 = 1 by norm_num,one]

private theorem sameSide (hr : ∀ a, 0 ≤ a → 0 ≤ r a ∧ (r a)^2 = a)
    (u v : LeftW I J) (h : leftChart r u.val = leftChart r v.val) : u = v := by
  have y : u.val.2 = v.val.2 := by have m := congrArg Prod.snd h; exact m
  have x : r (2-Q u.val.2) • u.val.1 = r (2-Q v.val.2) • v.val.1 := congrArg Prod.fst h
  rw [← y] at x
  have hp : 0 < 2-Q u.val.2 := by linarith [u.property.2]
  have hn : r (2-Q u.val.2) ≠ 0 := by
    intro e
    have a := (hr _ hp.le).2
    rw [e] at a
    nlinarith
  exact Subtype.ext (Prod.ext (cancel hn x) y)

private theorem rightSide (hr : ∀ a, 0 ≤ a → 0 ≤ r a ∧ (r a)^2 = a)
    (u v : RightW I J) (h : rightChart r u.val = rightChart r v.val) : u = v := by
  have e := sameSide hr (⟨u.val.swap,u.property.2,u.property.1⟩ : LeftW J I)
    ⟨v.val.swap,v.property.2,v.property.1⟩ (congrArg Prod.swap h)
  exact Subtype.ext (congrArg (fun z => z.val.swap) e)

private theorem ontoSide (hr : ∀ a, 0 ≤ a → 0 ≤ r a ∧ (r a)^2 = a)
    (x : I → ℝ) (y : J → ℝ) (h : Q x + Q y = 2) (hy : Q y ≤ 1) :
    ∃ u : LeftW I J, leftChart r u.val = (x,y) := by
  have hp : 0 < 2-Q y := by linarith
  have he : (r (2-Q y))^2 = Q x := (hr _ hp.le).2.trans (by linarith)
  have hn : r (2-Q y) ≠ 0 := by
    intro e
    rw [e] at he
    nlinarith
  have hx : Q ((r (2-Q y))⁻¹ • x) = 1 := by
    rw [sc,inv_pow,← he,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  refine ⟨⟨((r (2-Q y))⁻¹ • x,y),hx,hy⟩,?_⟩
  simp [leftChart,smul_smul,hn]

theorem OMA.solution : type_of% @OMA.S_mo_171488_c2.main := by
  intro I J _ _ _ _ r hr
  constructor
  · let F : Quot (Seam (I:=I) (J:=J)) → Block I J := Quot.lift (chart r)
      (by rintro _ _ ⟨u,v,h⟩; exact (mix hr u v).mpr h)
    refine ⟨F,fun _ => rfl,?_,?_⟩
    · intro z w
      induction z using Quot.inductionOn with
      | _ z =>
        induction w using Quot.inductionOn with
        | _ w =>
          intro h
          rcases z with u | u <;> rcases w with v | v
          · rw [sameSide hr u v h]
          · exact Quot.sound (Seam.glue u v ((mix hr u v).mp h))
          · exact (Quot.sound (Seam.glue v u ((mix hr v u).mp h.symm))).symm
          · rw [rightSide hr u v h]
    intro x y
    constructor
    · rintro ⟨z,h⟩
      have eq : Q (F z).1 + Q (F z).2 = 2 := by
        induction z using Quot.inductionOn with
        | _ z =>
          rcases z with u | v
          · change Q (r (2-Q u.val.2) • u.val.1) + Q u.val.2 = 2
            rw [sc,u.property.1,(hr _ (by linarith [u.property.2] : 0 ≤ 2-Q u.val.2)).2]
            ring
          · change Q v.val.1 + Q (r (2-Q v.val.1) • v.val.2) = 2
            rw [sc,v.property.2,(hr _ (by linarith [v.property.1] : 0 ≤ 2-Q v.val.1)).2]
            ring
      rw [h] at eq
      exact eq
    · intro h
      by_cases a : Q y ≤ 1
      · obtain ⟨u,hu⟩ := ontoSide hr x y h a
        exact ⟨Quot.mk _ (.inl u),hu⟩
      obtain ⟨v,hv⟩ := ontoSide hr y x (by linarith) (by linarith)
      exact ⟨Quot.mk _ (.inr ⟨v.val.swap,v.property.2,v.property.1⟩),congrArg Prod.swap hv⟩
  · intro x y hx hy t ht ht'
    have h1 : Q (r (1+t) • x) = 1+t := by
      rw [sc,hx,(hr _ (by linarith : 0 ≤ 1+t)).2,mul_one]
    have h2 : Q (r (1-t) • y) = 1-t := by
      rw [sc,hy,(hr _ (by linarith : 0 ≤ 1-t)).2,mul_one]
    refine ⟨h1,h2,fun h => ⟨by linarith,?_⟩,fun h => ⟨by linarith,?_⟩⟩
    · simp only [leftChart,collar,h2,show 2-(1-t) = 1+t by ring]
    · simp only [rightChart,collar,h1,show 2-(1+t) = 1-t by ring]
