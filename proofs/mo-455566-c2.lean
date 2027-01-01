import OMAStatements.S_mo_455566_c2
import Mathlib

open unitInterval Topology
open OMA.S_mo_455566_c2

namespace P455566

variable {n : ℕ} {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction (Equiv.Perm (Fin n)) E]
    [ContinuousConstSMul (Equiv.Perm (Fin n)) E] (p : E → B) (hp : ∀ (g : Equiv.Perm (Fin n)) e, p (g • e) = p e)

/-- The orbit map. -/
def mk (e : E) : Orb n E := Quotient.mk _ e

lemma mk_open : IsOpenQuotientMap (mk (n := n) (E := E)) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma ind_mk (e : E) : induced p hp (mk e) = p e := rfl

lemma ind_cont (hc : Continuous p) : Continuous (induced p hp) := Continuous.quotient_lift hc _

/-- Starting data upstairs to starting data downstairs. -/
def down (x : Start p) : Start (induced p hp) := ⟨(mk x.1.1, x.1.2), x.2⟩

lemma down_open : IsOpenQuotientMap (down p hp) := by
  have h1 : IsOpenQuotientMap (Prod.map (mk (n := n) (E := E)) (id : C(I, B) → C(I, B))) :=
    mk_open.prodMap IsOpenQuotientMap.id
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, γ⟩, hx⟩
    obtain ⟨e, rfl⟩ := mk_open.surjective x
    exact ⟨⟨(e, γ), hx⟩, rfl⟩
  · exact Continuous.subtype_mk (h1.continuous.comp continuous_subtype_val) _
  · exact h1.isOpenMap.restrictPreimage {x : Orb n E × C(I, B) | x.2 0 = induced p hp x.1}

/-- An equivariant lifting function descends to the orbit space. -/
lemma hlp_of_lifting (L : Start p → I → E) (hL : IsEquivariantLifting (n := n) p L) (Y : Type)
    [TopologicalSpace Y] : HLP (induced p hp) Y := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  intro h H hH
  have hq : IsOpenQuotientMap (Prod.map (down p hp) (id : I → I)) := (down_open p hp).prodMap IsOpenQuotientMap.id
  let P : C(Start p × I, Orb n E) := ⟨fun z => mk (L z.1 z.2), mk_open.continuous.comp h1⟩
  let Q : C(Start p × I, Start (induced p hp) × I) := ⟨_, hq.continuous⟩
  have hfac : Function.FactorsThrough P Q := by
    rintro ⟨⟨⟨x, γ⟩, hx⟩, t⟩ ⟨⟨⟨y, δ⟩, hy⟩, s⟩ hxy
    have hts : t = s := congrArg Prod.snd hxy
    have h5 : (mk x, γ) = (mk (n := n) y, δ) := congrArg (fun z => z.1.1) hxy
    have hγ : γ = δ := congrArg Prod.snd h5
    have hxy' : mk (n := n) x = mk y := congrArg Prod.fst h5
    subst hts hγ
    obtain ⟨g, hg⟩ := Quotient.exact hxy'
    have hg' : g • y = x := hg
    change mk _ = mk _
    rw [h4 g ⟨(y, γ), hy⟩ ⟨(x, γ), hx⟩ (by simp [hg']) t]
    exact Quotient.sound ⟨g, rfl⟩
  let R : C(Start (induced p hp) × I, Orb n E) := hq.isQuotientMap.lift (f := Q) P hfac
  have hR : ∀ z, R (Q z) = P z := fun z => ContinuousMap.congr_fun (hq.isQuotientMap.lift_comp (f := Q) P hfac) z
  let T : C(Y × I, Start (induced p hp) × I) :=
    ⟨fun z => (⟨(h z.1, H.curry z.1), hH z.1⟩, z.2), by fun_prop⟩
  have hT : ∀ y t, ∃ x : Start p, T (y, t) = Q (x, t) ∧ mk x.1.1 = h y ∧ x.1.2 = H.curry y := by
    intro y t
    obtain ⟨e, he⟩ := mk_open.surjective (h y)
    refine ⟨⟨(e, H.curry y), ?_⟩, ?_, he, rfl⟩
    · rw [← ind_mk (n := n) p hp, he]; exact hH y
    · refine Prod.ext (Subtype.ext (Prod.ext he.symm rfl)) rfl
  refine ⟨R.comp T, fun y => ?_, ?_⟩
  · obtain ⟨x, hx, hx1, -⟩ := hT y 0
    rw [ContinuousMap.comp_apply, hx, hR]
    change mk (L x 0) = h y
    rw [h2, hx1]
  · rintro ⟨y, t⟩
    obtain ⟨x, hx, -, hx2⟩ := hT y t
    rw [ContinuousMap.comp_apply, hx, hR]
    change p (L x t) = _
    rw [h3, hx2]; rfl

end P455566

open P455566 in
theorem OMA.solution : type_of% @OMA.S_mo_455566_c2.main := by
  intro n E B _ _ _ _ p hp hc
  have hA : (∃ L, IsEquivariantLifting (n := n) p L) →
      IsSerreFibration (induced p hp) ∧ ∀ (Y : Type) [TopologicalSpace Y], HLP (induced p hp) Y := by
    rintro ⟨L, hL⟩
    exact ⟨⟨ind_cont p hp hc, fun k => hlp_of_lifting p hp L hL _⟩, fun Y _ => hlp_of_lifting p hp L hL Y⟩
  refine ⟨hA, ?_, ?_⟩
  · intro Y _ hY h H hH
    obtain ⟨K, h1, h2⟩ := hY h H hH
    exact ⟨⟨fun z => mk (K z), mk_open.continuous.comp K.continuous⟩, fun y => congrArg mk (h1 y), h2⟩
  · intro F _ _ φ h1 h2
    have hL : ∃ L, IsEquivariantLifting (n := n) p L := by
      refine ⟨fun x t => φ.symm (x.1.2 t, (φ x.1.1).2), ?_, ?_, ?_, ?_⟩
      · fun_prop
      · rintro ⟨⟨e, γ⟩, he⟩
        apply φ.injective
        rw [φ.apply_symm_apply]
        refine Prod.ext ?_ rfl
        rw [h1]; exact he
      · intro x t
        rw [← h1, φ.apply_symm_apply]
      · rintro g x y hy t
        apply φ.injective
        refine Prod.ext ?_ ?_
        · rw [h1 (g • _), hp, ← h1, φ.apply_symm_apply, φ.apply_symm_apply, hy]
        · rw [h2, φ.apply_symm_apply, φ.apply_symm_apply, hy, h2]
    exact ⟨hL, (hA hL).1⟩
