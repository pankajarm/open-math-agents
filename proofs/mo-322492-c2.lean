import OMAStatements.S_mo_322492_c2
import Mathlib

namespace P_mo_322492_c2
open OMA.S_mo_322492_c2 CategoryTheory

section
variable (G : PCSpace ⥤ GrpCat.{0}) {X Y Z : Type} [TopologicalSpace X] [PathConnectedSpace X]
  [TopologicalSpace Y] [PathConnectedSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z]

theorem ind_id (a : G.obj (sp X)) : ind G (ContinuousMap.id X) a = a := by
  have h : mp (ContinuousMap.id X) = 𝟙 (sp X) := rfl
  simp only [ind, h, G.map_id]
  rfl

theorem ind_comp (f : C(X, Y)) (g : C(Y, Z)) (a : G.obj (sp X)) :
    ind G (g.comp f) a = ind G g (ind G f a) := by
  have h : mp (g.comp f) = mp f ≫ mp g := rfl
  simp only [ind, h, G.map_comp]
  rfl

end

variable {G : PCSpace ⥤ GrpCat.{0}} {X Y : Type} [TopologicalSpace X] [PathConnectedSpace X]
  [TopologicalSpace Y] [PathConnectedSpace Y]

/-- A self-map homotopic to the identity induces a bijection. -/
theorem bijSelf (hP : PreservesHomotopy G) (f : C(X, X)) (h : f.Homotopic (ContinuousMap.id X)) :
    Function.Bijective (ind G f) := by
  obtain ⟨c, hc⟩ := hP X X f (ContinuousMap.id X) h
  simp only [ind_id] at hc
  have e : ∀ a, ind G f a = c⁻¹ * a * c := fun a =>
    calc ind G f a = c⁻¹ * (c * ind G f a * c⁻¹) * c := by group
      _ = c⁻¹ * a * c := by rw [← hc a]
  constructor
  · intro a b hab
    rw [hc a, hc b, hab]
  · intro b
    exact ⟨c * b * c⁻¹, by rw [e]; group⟩

theorem equivBij (hP : PreservesHomotopy G) (f : C(X, Y)) (g : C(Y, X))
    (h1 : (g.comp f).Homotopic (ContinuousMap.id X))
    (h2 : (f.comp g).Homotopic (ContinuousMap.id Y)) : Function.Bijective (ind G f) := by
  have b1 := bijSelf hP _ h1
  have b2 := bijSelf hP _ h2
  have e1 : ⇑(ind G (g.comp f)) = ind G g ∘ ind G f := funext fun a => ind_comp G f g a
  have e2 : ⇑(ind G (f.comp g)) = ind G f ∘ ind G g := funext fun a => ind_comp G g f a
  rw [e1] at b1
  rw [e2] at b2
  exact ⟨b1.1.of_comp, b2.2.of_comp⟩

theorem toPoint (hP : PreservesHomotopy G) (hI : PreservesInclusions G) [ContractibleSpace Y]
    (i : C(X, Y)) (hi : Topology.IsClosedEmbedding i) :
    Function.Bijective (ind G (ContinuousMap.const X () : C(X, Unit))) := by
  obtain ⟨y, hy⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  have hh : ((ContinuousMap.const Unit y).comp (ContinuousMap.const X () : C(X, Unit))).Homotopic
      i := by
    have := (ContinuousMap.Homotopic.comp hy (ContinuousMap.Homotopic.refl i)).symm
    exact this
  obtain ⟨c, hc⟩ := hP X Y _ _ hh
  constructor
  · intro a b hab
    apply hI X Y i hi
    rw [hc a, hc b, ind_comp, ind_comp, hab]
  · intro b
    obtain ⟨x⟩ : Nonempty X := inferInstance
    refine ⟨ind G (ContinuousMap.const Unit x) b, ?_⟩
    rw [← ind_comp]
    exact ind_id G b

theorem circleAb (x : AddCircle (1 : ℝ)) :
    ¬ Subsingleton (Abelianization (FundamentalGroup (AddCircle (1 : ℝ)) x)) := by
  intro hs
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x
  have hq := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  let φ := hq.fundamentalGroupToMulOpposite (⟨r, hr⟩ : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {x})
  have hφ : Function.Surjective φ :=
    hq.toMultiplicative.fundamentalGroupToMulOpposite_surjective _
  let g : AddSubgroup.zmultiples (1 : ℝ) := ⟨1, AddSubgroup.mem_zmultiples 1⟩
  obtain ⟨a, ha⟩ := hφ (MulOpposite.op (Multiplicative.ofAdd g))
  have h1 : Abelianization.lift φ (Abelianization.of a) = φ a := Abelianization.lift_apply_of φ a
  rw [Subsingleton.elim (Abelianization.of a) 1, map_one, ha] at h1
  have h2 : g = 0 := (congrArg (fun z => Multiplicative.toAdd (MulOpposite.unop z)) h1).symm
  exact one_ne_zero (congrArg Subtype.val h2)

theorem circleEmb : ∃ i : C(AddCircle (1 : ℝ), ℂ), Topology.IsClosedEmbedding i := by
  have hc : Continuous fun t : AddCircle (1 : ℝ) => ((AddCircle.toCircle t : Circle) : ℂ) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact ⟨⟨_, hc⟩, hc.isClosedEmbedding
    (Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero))⟩

theorem none : ¬ ∃ G : PCSpace ⥤ GrpCat.{0},
    PreservesHomotopy G ∧ PreservesInclusions G ∧ SameFirstHomology G := by
  rintro ⟨G, hP, hI, hH⟩
  obtain ⟨i, hi⟩ := circleEmb
  have hb := toPoint hP hI i hi
  let e : G.obj (sp (AddCircle (1 : ℝ))) ≃* G.obj (sp Unit) := MulEquiv.ofBijective _ hb
  obtain ⟨e1⟩ := hH Unit ()
  obtain ⟨e2⟩ := hH (AddCircle (1 : ℝ)) 0
  have h0 : Subsingleton (Abelianization (FundamentalGroup Unit ())) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup Unit ()))).subsingleton
  exact circleAb 0 ((e2.symm.trans (e.abelianizationCongr.trans e1)).toEquiv.subsingleton)

end P_mo_322492_c2

theorem OMA.solution : type_of% @OMA.S_mo_322492_c2.main := by
  refine ⟨fun G hP X Y _ _ _ _ f g h1 h2 => P_mo_322492_c2.equivBij hP f g h1 h2,
    fun G hP hI X Y _ _ _ _ _ i hi => P_mo_322492_c2.toPoint hP hI i hi, P_mo_322492_c2.none⟩
