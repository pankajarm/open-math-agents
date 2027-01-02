import OMAStatements.S_mo_258528_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Choose
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_258528_c2

private theorem fam {I J : Type} {A : I → Type} {B : J → Type}
    [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)] (f : I → J)
    (F : (Σ i, A i) → Σ j, B j) :
    overAdd f F ↔ ∃! u : ∀ i, A i →+ B (f i), totalMap f u = F := by
  have uniq (u v : ∀ i, A i →+ B (f i)) (e : totalMap f u = totalMap f v) : u = v := by
    funext i
    ext x
    exact eq_of_heq (Sigma.mk.inj (congrFun e ⟨i,x⟩)).2
  constructor
  · rintro ⟨o,h⟩
    have ex : ∀ (i : I) (x : A i), ∃ y : B (f i), F ⟨i,x⟩ = ⟨f i,y⟩ := by
      intro i x
      have e := o i x
      generalize F ⟨i,x⟩ = z at *
      rcases z with ⟨j,y⟩
      change j = f i at e
      subst j
      exact ⟨y,rfl⟩
    choose b hb using ex
    have add (i : I) (x y : A i) : b i (x+y) = b i x + b i y := by
      exact eq_of_heq (Sigma.mk.inj ((hb i (x+y)).symm.trans
        (h i x y _ _ (hb i x) (hb i y)))).2
    let u : ∀ i, A i →+ B (f i) := fun i =>
      { toFun := b i
        map_zero' := by
          have hz := add i 0 0
          rw [zero_add] at hz
          exact add_left_cancel (hz.symm.trans (add_zero (b i 0)).symm)
        map_add' := add i }
    have he : totalMap f u = F := by
      funext x
      exact (hb x.1 x.2).symm
    exact ⟨u,he,fun v hv => uniq v u (hv.trans he.symm)⟩
  · rintro ⟨u,rfl,_⟩
    refine ⟨fun i x => rfl,?_⟩
    intro i x y a b e d
    have ha : u i x = a := eq_of_heq (Sigma.mk.inj e).2
    have hb : u i y = b := eq_of_heq (Sigma.mk.inj d).2
    change (⟨f i,u i (x+y)⟩ : Σ j, B j) = _
    rw [map_add,ha,hb]

theorem OMA.solution : type_of% @OMA.S_mo_258528_c2.main := by
  constructor
  · intro X I p
    refine ⟨{ toFun := fun x => ⟨p x,x,rfl⟩
              invFun := fun z => z.2.1
              left_inv := fun _ => rfl
              right_inv := ?_ },fun _ => rfl⟩
    rintro ⟨i,x,rfl⟩
    rfl
  intro I J L A B C _ _ _ f g
  refine ⟨fam f,fun _ _ => rfl,?_⟩
  intro F h
  obtain ⟨u,rfl,hu⟩ := (fam (g ∘ f) F).mp h
  let H := totalMap (B := fun j => C (g j)) f u
  have hh : overAdd (B := fun j => C (g j)) f H := by
    apply (fam (B := fun j => C (g j)) f H).mpr
    refine ⟨u,rfl,?_⟩
    intro v hv
    funext i
    ext x
    exact eq_of_heq (Sigma.mk.inj (congrFun hv ⟨i,x⟩)).2
  refine ⟨H,⟨hh,rfl⟩,?_⟩
  rintro W ⟨hw,eq⟩
  obtain ⟨v,rfl,_⟩ := (fam (B := fun j => C (g j)) f W).mp hw
  have vu : v = u := hu v eq
  subst v
  rfl
