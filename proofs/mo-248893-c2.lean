import OMAStatements.S_mo_248893_c2
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_248893_c2.main := by
  intro G B X _ _ _ q hq x F E H
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let i : stabilizer q.ker x →* H :=
    { toFun := fun k => ⟨k.val.val, k.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let δ : B → orbitRel.Quotient q.ker X := fun b => F (r b • x)
  let p : orbitRel.Quotient q.ker X → orbitRel.Quotient G X :=
    Quotient.lift E (by
      rintro y z ⟨k,h⟩
      exact Quotient.sound ⟨k.val,h⟩)
  have lift (g : G) : δ (q g) = F (g • x) := by
    have hk : q (r (q g) * g⁻¹) = 1 := by rw [map_mul, hr, map_inv, mul_inv_cancel]
    refine Quotient.sound ⟨⟨r (q g) * g⁻¹, hk⟩, ?_⟩
    change (r (q g) * g⁻¹) • g • x = r (q g) • x
    rw [mul_smul, inv_smul_smul]
  refine ⟨i, δ, p, fun _ => rfl, ?_, ?_, lift, ?_, fun _ => rfl, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun h : H => h.val) hab))
  · intro h
    constructor
    · rintro ⟨k, rfl⟩
      exact k.val.property
    · intro hh
      exact ⟨⟨⟨h.val,hh⟩,h.property⟩,rfl⟩
  · intro b
    constructor
    · intro h
      obtain ⟨k,hk⟩ := Quotient.exact h
      change (k : G) • x = r b • x at hk
      have hfix : (k.val⁻¹ * r b) • x = x := by
        rw [mul_smul, ← hk, inv_smul_smul]
      refine ⟨⟨_,hfix⟩, ?_⟩
      change q (k.val⁻¹ * r b) = b
      rw [map_mul, map_inv, show q k.val = 1 from k.property, hr, inv_one, one_mul]
    · rintro ⟨h,rfl⟩
      rw [lift, show h.val • x = x from h.property]
  · intro u
    constructor
    · rintro ⟨b,rfl⟩
      exact Quotient.sound ⟨r b, rfl⟩
    · refine Quotient.inductionOn u ?_
      intro y hy
      change E y = E x at hy
      obtain ⟨g,hg⟩ := Quotient.exact hy
      exact ⟨q g, (lift g).trans (congrArg F hg)⟩
  · intro z
    exact Quotient.inductionOn z (fun y => ⟨F y,rfl⟩)
