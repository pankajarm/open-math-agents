import OMAStatements.S_mo_164983_c2
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.Defs

open OMA.S_mo_164983_c2

variable {G : Type} [Group G]

private theorem same (p : G ≃ G) (a : autos G) :
    table (a.val.trans p) = table p := by
  funext x y
  change p (a.val (a.val.symm (p.symm x) * a.val.symm (p.symm y))) =
    p (p.symm x * p.symm y)
  rw [a.property,a.val.apply_symm_apply,a.val.apply_symm_apply]

private theorem splitIso (p q : G ≃ G) (h : table p = table q) :
    ∀ x y : G, (q.trans p.symm) (x*y) = (q.trans p.symm) x * (q.trans p.symm) y := by
  intro x y
  have he := congrFun (congrFun h (q x)) (q y)
  unfold table at he
  rw [q.symm_apply_apply,q.symm_apply_apply] at he
  apply p.injective
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact he.symm

theorem OMA.solution : type_of% @OMA.S_mo_164983_c2.main := by
  intro G grp
  let rep : copies G → (G ≃ G) := fun f => Classical.choose f.property
  have spec (f : copies G) : table (rep f) = f.val := Classical.choose_spec f.property
  let encode : copies G × autos G → (G ≃ G) := fun z => z.2.val.trans (rep z.1)
  have he (f : copies G) (a : autos G) : table (encode (f,a)) = f.val :=
    (same (rep f) a).trans (spec f)
  have hinj : Function.Injective encode := by
    rintro ⟨f,a⟩ ⟨g,b⟩ h
    have hfg : f = g := Subtype.ext ((he f a).symm.trans ((congrArg table h).trans (he g b)))
    subst g
    have hab : a = b := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply (rep f).injective
      exact congrArg (fun e : G ≃ G => e x) h
    rw [hab]
  have hsur : Function.Surjective encode := by
    intro p
    let f : copies G := ⟨table p,p,rfl⟩
    let a : autos G := ⟨p.trans (rep f).symm,splitIso (rep f) p (spec f)⟩
    refine ⟨(f,a),?_⟩
    apply Equiv.ext
    intro x
    exact (rep f).apply_symm_apply (p x)
  exact ⟨Equiv.ofBijective encode ⟨hinj,hsur⟩,he⟩
