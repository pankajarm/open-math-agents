import OMAStatements.S_mo_283633_c2

namespace OMA.S_mo_283633_c2.Sol5

open CategoryTheory CategoryTheory.Limits

universe u

theorem part4 (B : Bimonad (Type u)) [IsIso B.η] (X : Type u) :
      B.ε.app X = inv (B.η.app X) ∧
      B.μ.app X = inv (B.η.app (B.obj X)) ∧
      B.δ.app X = B.η.app (B.obj X) ∧
      B.distributive.app X = inv (B.η.app (B.obj X)) ≫ B.map (B.η.app X) := by
  have hε : ∀ Y, B.ε.app Y = inv (B.η.app Y) := fun Y => by
    rw [← cancel_epi (B.η.app Y), IsIso.hom_inv_id]
    exact B.unit_counit Y
  refine ⟨hε X, ?_, ?_, ?_⟩
  · rw [← cancel_epi (B.η.app (B.obj X)), IsIso.hom_inv_id]
    exact B.toMonad.left_unit X
  · have h := B.toComonad.left_counit X
    rw [hε] at h
    rw [← cancel_mono (inv (B.η.app (B.obj X))), IsIso.hom_inv_id]
    exact h
  · rw [← cancel_epi (B.η.app (B.obj X)), IsIso.hom_inv_id_assoc]
    exact B.distributive_unit X

def prodB (M : Type) [Monoid M] : Bimonad (Type u) where
  toFunctor :=
    { obj := fun X => M × X
      map := fun f => TypeCat.ofHom (fun p => (p.1, f p.2)) }
  η := { app := fun X => TypeCat.ofHom (fun x => (1, x)) }
  μ := { app := fun X => TypeCat.ofHom (fun p => (p.1 * p.2.1, p.2.2)) }
  ε := { app := fun X => TypeCat.ofHom (fun p => p.2) }
  δ := { app := fun X => TypeCat.ofHom (fun p => (p.1, p)) }
  assoc := by intro X; ext ⟨a, b, c, x⟩ <;> first | rfl | exact mul_assoc _ _ _ | exact (mul_assoc _ _ _).symm | simp [mul_assoc]
  left_unit := by intro X; ext ⟨a, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  right_unit := by intro X; ext ⟨a, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  distributive := { app := fun X => TypeCat.ofHom (fun p => (p.1 * p.2.1, (p.1, p.2.2))) }
  distributive_unit := by intro X; ext ⟨a, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  distributive_counit := by intro X; ext ⟨a, b, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  distributive_mul := by intro X; ext ⟨a, b, c, x⟩ <;> first | rfl | exact mul_assoc _ _ _ | exact (mul_assoc _ _ _).symm | simp [mul_assoc]
  distributive_comul := by intro X; ext ⟨a, b, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  unit_counit := by intro X; ext x <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  mul_counit := by intro X; ext ⟨a, b, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  unit_comul := by intro X; ext x <;> first | rfl | exact one_mul _ | exact mul_one _ | simp
  mul_comul := by intro X; ext ⟨a, b, x⟩ <;> first | rfl | exact one_mul _ | exact mul_one _ | simp

theorem surj_of_exact (B : Bimonad (Type u)) [PreservesFiniteLimits B.toFunctor]
    [PreservesFiniteColimits B.toFunctor] (X : Type u) (t : B.obj X) :
    ∃ x : X, B.η.app X x = t := by
  classical
  let x : X := B.ε.app X t
  refine ⟨x, ?_⟩
  let C : Type u := {y : X // y ≠ x}
  let a : (PUnit : Type u) ⟶ X := TypeCat.ofHom (fun _ => x)
  let i : C ⟶ X := TypeCat.ofHom (fun y => y.1)
  let c : BinaryCofan (PUnit : Type u) C := BinaryCofan.mk a i
  have hc : Nonempty (IsColimit c) := by
    rw [Types.binaryCofan_isColimit_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p q _
      rfl
    · intro p q h
      exact Subtype.ext h
    · constructor
      · rw [Set.disjoint_iff]
        rintro y ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
        have h1 : y = x := hp.symm
        have h2 : q.1 = y := hq
        exact q.2 (h2.trans h1)
      · refine codisjoint_iff.2 (Set.eq_univ_of_forall fun y => ?_)
        by_cases hy : y = x
        · exact Or.inl ⟨PUnit.unit, hy.symm⟩
        · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨hc⟩ := hc
  have hc' : IsColimit (B.toFunctor.mapCocone c) := isColimitOfPreserves B.toFunctor hc
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc' t
  have hterm : IsTerminal (B.obj (PUnit : Type u)) :=
    IsTerminal.isTerminalObj B.toFunctor _ Types.isTerminalPUnit
  rcases j with ⟨_ | _⟩
  · have hy' : B.map a y = t := hy
    have e : y = B.η.app PUnit PUnit.unit := by
      have h := hterm.hom_ext (TypeCat.ofHom (fun _ : PUnit.{u+1} => y))
        (TypeCat.ofHom (fun _ : PUnit.{u+1} => B.η.app PUnit PUnit.unit))
      exact ConcreteCategory.congr_hom h PUnit.unit
    rw [← hy', e]
    have hn := ConcreteCategory.congr_hom (B.η.naturality a) PUnit.unit
    exact hn
  · exfalso
    have hy' : B.map i y = t := hy
    have hn := ConcreteCategory.congr_hom (B.ε.naturality i) y
    have h1 : B.ε.app X (B.map i y) = (B.ε.app C y).1 := hn
    rw [hy'] at h1
    exact (B.ε.app C y).2 h1.symm

theorem part3 (B : Bimonad (Type u)) :
    (PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor) ↔ IsIso B.η := by
  constructor
  · rintro ⟨h1, h2⟩
    have hall : ∀ X, IsIso (B.η.app X) := fun X => by
      rw [isIso_iff_bijective]
      refine ⟨?_, fun t => surj_of_exact B X t⟩
      intro p q hpq
      have h := congrArg (B.ε.app X) hpq
      have e : ∀ z : X, B.ε.app X (B.η.app X z) = z :=
        fun z => ConcreteCategory.congr_hom (B.unit_counit X) z
      rw [e, e] at h
      exact h
    exact NatIso.isIso_of_isIso_app _
  · intro h
    exact ⟨preservesFiniteLimits_of_natIso (asIso B.η),
      preservesFiniteColimits_of_natIso (asIso B.η)⟩

theorem prod_pres (M : Type) [Monoid M] :
    PreservesLimitsOfShape WalkingParallelPair (prodB.{u} M).toFunctor := by
  constructor
  intro K
  constructor
  intro c hc
  rw [Types.isLimit_iff]
  have h := (Types.isLimit_iff c).1 ⟨hc⟩
  intro s hs
  have hs' : ∀ {j j' : WalkingParallelPair} (f : j ⟶ j'),
      ((s j).1, K.map f (s j).2) = s j' := fun f => hs f
  let t : ∀ j, K.obj j := fun j => (s j).2
  have ht : t ∈ K.sections := fun {j j'} f => congrArg Prod.snd (hs' f)
  obtain ⟨x, hx, hux⟩ := h t ht
  have hm : ∀ j, (s j).1 = (s WalkingParallelPair.zero).1 := by
    intro j
    cases j
    · rfl
    · exact (congrArg Prod.fst (hs' WalkingParallelPairHom.left)).symm
  refine ⟨((s WalkingParallelPair.zero).1, x), ?_, ?_⟩
  · intro j
    show ((s WalkingParallelPair.zero).1, c.π.app j x) = s j
    exact Prod.ext (hm j).symm (hx j)
  · rintro ⟨m, y⟩ hy
    have hy' : ∀ j, (m, c.π.app j y) = s j := hy
    have e1 : m = (s WalkingParallelPair.zero).1 :=
      congrArg Prod.fst (hy' WalkingParallelPair.zero)
    have e2 : y = x := hux y (fun j => congrArg Prod.snd (hy' j))
    rw [e1, e2]

theorem part1 : ∃ B : Bimonad (Type u),
      PreservesLimitsOfShape WalkingParallelPair B.toFunctor ∧
      PreservesLimitsOfShape WalkingParallelPair
        ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
      PreservesLimitsOfShape WalkingParallelPair
        ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
      ¬ Nonempty (B.toFunctor ≅ 𝟭 (Type u)) := by
  haveI := prod_pres.{u} (ZMod 2)
  refine ⟨prodB.{u} (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
  rintro ⟨e⟩
  have hinj := (e.app (PUnit : Type u)).toEquiv.injective
  have h : ((0 : ZMod 2), (PUnit.unit : PUnit.{u+1})) = ((1 : ZMod 2), PUnit.unit) :=
    hinj (Subsingleton.elim (α := PUnit.{u+1}) _ _)
  have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst h
  exact absurd h01 (by decide)

theorem part2 : ∃ B : Bimonad (Type u),
      PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor := by
  refine ⟨prodB.{u} PUnit.{1}, (part3 _).2 ?_⟩
  have hall : ∀ X : Type u, IsIso ((prodB.{u} PUnit.{1}).η.app X) := fun X => by
    rw [isIso_iff_bijective]
    constructor
    · intro p q hpq
      exact congrArg Prod.snd hpq
    · rintro ⟨m, x⟩
      exact ⟨x, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end OMA.S_mo_283633_c2.Sol5

open OMA.S_mo_283633_c2.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_283633_c2.main :=
  ⟨part1, part2, part3, fun B _ X => part4 B X⟩
