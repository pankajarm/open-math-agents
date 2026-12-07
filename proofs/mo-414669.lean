import OMAStatements.S_mo_414669
import Mathlib

namespace OMA.P414669

open CategoryTheory Simplicial OMA.S_mo_414669

universe u

def P : SSet.{u} := (Functor.const _).obj PUnit.{u+1}

instance (n : SimplexCategoryᵒᵖ) : Fintype (P.{u}.obj n) := (inferInstance : Fintype PUnit.{u+1})
instance (n : SimplexCategoryᵒᵖ) : DecidableEq (P.{u}.obj n) :=
  (inferInstance : DecidableEq PUnit.{u+1})

def homs21 : Fin 4 → (⦋2⦌ ⟶ ⦋1⦌) := fun i => match i with
  | 0 => ⦋2⦌.const ⦋1⦌ 0
  | 1 => ⦋2⦌.const ⦋1⦌ 1
  | 2 => SimplexCategory.σ 0
  | 3 => SimplexCategory.σ 1

theorem homs21_surj : Function.Surjective homs21 := by
  intro t
  have m1 := t.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
  have m2 := t.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  generalize ha : t.toOrderHom 0 = a at m1
  generalize hb : t.toOrderHom 1 = b at m1 m2
  generalize hc : t.toOrderHom 2 = c at m2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at m1 m2
  · refine ⟨0, ?_⟩
    ext j; fin_cases j <;> simp_all <;> rfl
  · refine ⟨2, ?_⟩
    ext j; fin_cases j <;> simp_all <;> rfl
  · refine ⟨3, ?_⟩
    ext j; fin_cases j <;> simp_all <;> rfl
  · refine ⟨1, ?_⟩
    ext j; fin_cases j <;> simp_all <;> rfl

instance : Fintype (⦋2⦌ ⟶ ⦋1⦌) := Fintype.ofSurjective homs21 homs21_surj


instance : Fintype (Interior ⦋2⦌) := Subtype.fintype _

instance fj2 : Fintype ((joinObj P.{u} P.{u}).obj (Opposite.op ⦋2⦌)) :=
  (inferInstance : Fintype (Cell P.{u} P.{u} (Opposite.op ⦋2⦌)))

instance (n : SimplexCategoryᵒᵖ) : DecidableEq ((joinObj P.{u} P.{u}).obj n) :=
  (inferInstance : DecidableEq (Cell P.{u} P.{u} n))

def dd (i : Fin 3) : (Opposite.op ⦋2⦌ ⟶ Opposite.op ⦋1⦌) := (SimplexCategory.δ i).op
def ee : (Opposite.op ⦋1⦌ ⟶ Opposite.op ⦋0⦌) := (SimplexCategory.δ 0).op
def ss : (Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋1⦌) := (SimplexCategory.σ 0).op

def cc {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ} {α β γ : Type} (fa : A.obj n → α)
    (fb : B.obj n → β) (fi : (n.unop ⟶ ⦋1⦌) → γ) : Cell A B n → α ⊕ β ⊕ (α × γ × β) := fun x => match x with
  | .inl a => .inl (fa a)
  | .inr (.inl b) => .inr (.inl (fb b))
  | .inr (.inr (a, t, b)) => .inr (.inr (fa a, fi t.val, fb b))

theorem cc_inj {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ} {α β γ : Type} (fa : A.obj n → α)
    (fb : B.obj n → β) (fi : (n.unop ⟶ ⦋1⦌) → γ) (ha : Function.Injective fa)
    (hb : Function.Injective fb) (hi : Function.Injective fi) :
    Function.Injective (cc fa fb fi) := by
  rintro (a | b | ⟨a, t, b⟩) (a' | b' | ⟨a', t', b'⟩) h <;> simp [cc] at h ⊢
  · exact ha h
  · exact hb h
  · exact ⟨ha h.1, Subtype.ext (hi h.2.1), hb h.2.2⟩

def fi1 (t : ⦋1⦌ ⟶ ⦋1⦌) : Fin 2 × Fin 2 := (t.toOrderHom 0, t.toOrderHom 1)

theorem fi1_inj : Function.Injective fi1 := by
  intro s t h
  simp only [fi1, Prod.mk.injEq] at h
  ext i; fin_cases i
  · exact congrArg Fin.val h.1
  · exact congrArg Fin.val h.2

def cP (n : SimplexCategoryᵒᵖ) : P.{u}.obj n → Unit := fun _ => ()

theorem cP_inj (n : SimplexCategoryᵒᵖ) : Function.Injective (cP.{u} n) := by
  intro a b _
  exact Subsingleton.elim (α := PUnit.{u+1}) a b

def codeJ1 : (joinObj P.{u} P.{u}).obj (Opposite.op ⦋1⦌) → Unit ⊕ Unit ⊕ (Unit × (Fin 2 × Fin 2) × Unit) :=
  fun x => cc (A := P.{u}) (B := P.{u}) (n := Opposite.op ⦋1⦌) (cP _) (cP _) fi1 x

theorem codeJ1_inj : Function.Injective codeJ1.{u} :=
  cc_inj (A := P.{u}) (B := P.{u}) (n := Opposite.op ⦋1⦌) _ _ _ (cP_inj _) (cP_inj _) fi1_inj

def codeY1 (y : Cell P.{u} (joinObj P.{u} P.{u}) (Opposite.op ⦋1⦌)) :=
  cc (A := P.{u}) (B := joinObj P.{u} P.{u}) (n := Opposite.op ⦋1⦌) (cP _) codeJ1 fi1 y

theorem codeY1_inj : Function.Injective codeY1.{u} :=
  cc_inj _ _ _ (cP_inj _) codeJ1_inj fi1_inj

def codeX1 (y : Cell (joinObj P.{u} P.{u}) P.{u} (Opposite.op ⦋1⦌)) :=
  cc (A := joinObj P.{u} P.{u}) (B := P.{u}) (n := Opposite.op ⦋1⦌) codeJ1 (cP _) fi1 y

def Yb (y : Cell P.{u} (joinObj P.{u} P.{u}) (Opposite.op ⦋2⦌)) : Bool :=
  decide (codeY1 (restrict (dd 0) y) = codeY1 (restrict ss (restrict ee (restrict (dd 0) y))) →
    codeY1 (restrict (dd 1) y) = codeY1 (restrict (dd 2) y))

theorem Ybt : ∀ y : Cell P.{u} (joinObj P.{u} P.{u}) (Opposite.op ⦋2⦌), Yb y = true := by
  decide +kernel

theorem Yprop (y : Cell P.{u} (joinObj P.{u} P.{u}) (Opposite.op ⦋2⦌)) :
    restrict (dd 0) y = restrict ss (restrict ee (restrict (dd 0) y)) →
    restrict (dd 1) y = restrict (dd 2) y := fun h =>
  codeY1_inj ((of_decide_eq_true (Ybt y) : _ → _) (congrArg codeY1 h))

def x0 : Cell (joinObj P.{u} P.{u}) P.{u} (Opposite.op ⦋2⦌) :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (PUnit.unit, ⟨SimplexCategory.σ 0, by decide⟩, PUnit.unit)),
    ⟨SimplexCategory.σ 1, by decide⟩, PUnit.unit))

theorem Xb : restrict (dd 1) x0.{u} ≠ restrict (dd 2) x0.{u} := by
  intro h
  have := congrArg codeX1 h
  revert this
  decide +kernel

theorem Xa : restrict (dd 0) x0.{u} = restrict ss (restrict ee (restrict (dd 0) x0.{u})) := by
  decide +kernel

end OMA.P414669

open CategoryTheory Simplicial OMA.S_mo_414669 OMA.P414669 in
theorem OMA.solution : type_of% @OMA.S_mo_414669.main := by
  refine ⟨fun e => ?_⟩
  let i : joinObj (joinObj P P) P ≅ joinObj P (joinObj P P) := e.app (P, (P, P))
  let f : ∀ n : SimplexCategoryᵒᵖ, Cell (joinObj P P) P n → Cell P (joinObj P P) n :=
    fun n x => i.hom.app n x
  let g : ∀ n : SimplexCategoryᵒᵖ, Cell P (joinObj P P) n → Cell (joinObj P P) P n :=
    fun n x => i.inv.app n x
  have nat : ∀ {n m : SimplexCategoryᵒᵖ} (h : n ⟶ m) (x : Cell (joinObj P P) P n),
      restrict h (f n x) = f m (restrict h x) := by
    intro n m h x
    exact (ConcreteCategory.congr_hom (i.hom.naturality h) x).symm
  have inv : ∀ (n : SimplexCategoryᵒᵖ) (x : Cell (joinObj P P) P n), g n (f n x) = x := by
    intro n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id n) x
  apply Xb
  have a1 := nat (dd 0) x0
  have ant : restrict (dd 0) (f _ x0) = restrict ss (restrict ee (restrict (dd 0) (f _ x0))) :=
    calc restrict (dd 0) (f _ x0) = f _ (restrict (dd 0) x0) := a1
      _ = f _ (restrict ss (restrict ee (restrict (dd 0) x0))) := congrArg (f _) Xa
      _ = restrict ss (f _ (restrict ee (restrict (dd 0) x0))) := (nat ss _).symm
      _ = restrict ss (restrict ee (f _ (restrict (dd 0) x0))) :=
          congrArg (restrict ss) (nat ee _).symm
      _ = restrict ss (restrict ee (restrict (dd 0) (f _ x0))) := by rw [a1]
  have h := Yprop (f _ x0) ant
  rw [nat, nat] at h
  have := congrArg (g _) h
  rwa [inv, inv] at this

