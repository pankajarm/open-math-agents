import OMAStatements.S_mo_338595
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_338595.Sol7
open OMA.S_mo_338595 CategoryTheory
universe u v w t

variable {X : Type u} [Groupoid.{v} X] {G : Type w} [Group G]

noncomputable def gof (P : Transport.{u,v,w,t} X G) {x : X} (p : P.F x) : P.F x ≃ G :=
  (Equiv.ofBijective (P.act p) (P.principal p)).symm

theorem act_gof (P : Transport.{u,v,w,t} X G) {x : X} (p b : P.F x) :
    P.act p (gof P p b) = b := Equiv.ofBijective_apply_symm_apply _ _ _

theorem gof_act (P : Transport.{u,v,w,t} X G) {x : X} (p : P.F x) (g : G) :
    gof P p (P.act p g) = g := Equiv.ofBijective_symm_apply_apply _ _ _

noncomputable def fo (P Q : Transport.{u,v,w,t} X G) {o : X} (p : P.F o) (q : Q.F o) :
    P.F o ≃ Q.F o :=
  (gof P p).trans (Equiv.ofBijective (Q.act q) (Q.principal q))

theorem fo_act (P Q : Transport.{u,v,w,t} X G) {o : X} (p : P.F o) (q : Q.F o) (g : G) :
    fo P Q p q (P.act p g) = Q.act q g := by
  simp [fo, gof_act]

theorem fo_act' (P Q : Transport.{u,v,w,t} X G) {o : X} (p : P.F o) (q : Q.F o)
    (b : P.F o) (g : G) : fo P Q p q (P.act b g) = Q.act (fo P Q p q b) g := by
  rw [← act_gof P p b, P.assoc, fo_act, fo_act, Q.assoc]

theorem fo_loop (P Q : Transport.{u,v,w,t} X G) {o : X} (p : P.F o) (q : Q.F o)
    (hol : ∀ (l : o ⟶ o) g, P.move l p = P.act p g ↔ Q.move l q = Q.act q g)
    (l : o ⟶ o) (b : P.F o) : fo P Q p q (P.move l b) = Q.move l (fo P Q p q b) := by
  rw [← act_gof P p b, P.equivariant, fo_act, Q.equivariant]
  have hP : P.move l p = P.act p (gof P p (P.move l p)) := (act_gof P p _).symm
  have hQ := (hol l _).1 hP
  rw [hP, hQ, P.assoc, fo_act, Q.assoc]

noncomputable def path (o : X) (connected : ∀ y, Nonempty (o ⟶ y)) (y : X) : o ⟶ y :=
  Classical.choice (connected y)

noncomputable def E (P Q : Transport.{u,v,w,t} X G) {o : X} (connected : ∀ y, Nonempty (o ⟶ y))
    (p : P.F o) (q : Q.F o) (y : X) : P.F y ≃ Q.F y :=
  (P.move (path o connected y)).symm.trans ((fo P Q p q).trans (Q.move (path o connected y)))

theorem E_move (P Q : Transport.{u,v,w,t} X G) {o : X} (connected : ∀ y, Nonempty (o ⟶ y))
    (p : P.F o) (q : Q.F o)
    (hol : ∀ (l : o ⟶ o) g, P.move l p = P.act p g ↔ Q.move l q = Q.act q g)
    {y : X} (a : o ⟶ y) (b : P.F o) :
    E P Q connected p q y (P.move a b) = Q.move a (fo P Q p q b) := by
  set γ := path o connected y
  have h1 : (P.move γ).symm (P.move a b) = P.move (a ≫ Groupoid.inv γ) b := by
    rw [Equiv.symm_apply_eq, ← P.comp, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  simp only [E, Equiv.trans_apply]
  rw [h1, fo_loop P Q p q hol, ← Q.comp, Category.assoc, Groupoid.inv_comp, Category.comp_id]

theorem uniq_aux (P Q : Transport.{u,v,w,t} X G) {o : X} (connected : ∀ y, Nonempty (o ⟶ y))
    (p : P.F o) (q : Q.F o) (e : ∀ y, P.F y ≃ Q.F y) (h0 : e o p = q)
    (h1 : ∀ y (a : P.F y) g, e y (P.act a g) = Q.act (e y a) g)
    (h2 : ∀ x y (a : x ⟶ y) b, e y (P.move a b) = Q.move a (e x b)) (y : X) (a : P.F y) :
    e y a = Q.move (path o connected y)
      (Q.act q (gof P p ((P.move (path o connected y)).symm a))) := by
  conv_lhs => rw [← (P.move (path o connected y)).apply_symm_apply a,
    ← act_gof P p ((P.move (path o connected y)).symm a)]
  rw [h2, h1, h0]

theorem sol : type_of% @OMA.S_mo_338595.main.{u,v,w,t} := by
  intro X _ G _ P Q o connected p q hol
  have hE0 : E P Q connected p q o p = q := by
    have := E_move P Q connected p q hol (𝟙 o) p
    rw [P.ident, Q.ident] at this
    rw [this]
    have h := fo_act P Q p q 1
    rw [P.unit, Q.unit] at h
    exact h
  have hE1 : ∀ y (a : P.F y) g, E P Q connected p q y (P.act a g) =
      Q.act (E P Q connected p q y a) g := by
    intro y a g
    simp only [E, Equiv.trans_apply]
    have : (P.move (path o connected y)).symm (P.act a g) =
        P.act ((P.move (path o connected y)).symm a) g := by
      rw [Equiv.symm_apply_eq, P.equivariant, Equiv.apply_symm_apply]
    rw [this, fo_act', Q.equivariant]
  have hE2 : ∀ x y (a : x ⟶ y) b, E P Q connected p q y (P.move a b) =
      Q.move a (E P Q connected p q x b) := by
    intro x y a b
    conv_lhs => rw [← (P.move (path o connected x)).apply_symm_apply b, ← P.comp]
    rw [E_move P Q connected p q hol]
    simp only [E, Equiv.trans_apply]
    rw [Q.comp]
  refine ⟨E P Q connected p q, ⟨hE0, hE1, hE2⟩, ?_⟩
  rintro e ⟨h0, h1, h2⟩
  funext y
  ext a
  rw [uniq_aux P Q connected p q e h0 h1 h2, uniq_aux P Q connected p q _ hE0 hE1 hE2]

end OMA.S_mo_338595.Sol7

theorem OMA.solution : type_of% @OMA.S_mo_338595.main := OMA.S_mo_338595.Sol7.sol
