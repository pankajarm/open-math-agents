import OMAStatements.S_mo_164980_c2
import Mathlib

namespace P164980
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite
open OMA.S_mo_164980_c2

section abstract_ext
variable {C : Type 2} [Category.{1} C] [Abelian C] [HasExt.{1} C]

lemma comp3 {A B D E : C} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) :
    (Ext.mk₀ a).comp ((Ext.mk₀ b).comp (Ext.mk₀ c) (zero_add 0)) (zero_add 0) =
      Ext.mk₀ (a ≫ b ≫ c) := by
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

lemma comp4 {A B D E G : C} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ G) :
    (Ext.mk₀ a).comp ((Ext.mk₀ b).comp ((Ext.mk₀ c).comp (Ext.mk₀ d) (zero_add 0)) (zero_add 0))
      (zero_add 0) = Ext.mk₀ (a ≫ b ≫ c ≫ d) := by
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

lemma square {A B B' D F : C} (a : A ⟶ B) (b : B ⟶ D) (a' : A ⟶ B') (b' : B' ⟶ D)
    (h : a ≫ b = a' ≫ b') (i : ℕ) (x : Ext D F i) :
    (Ext.mk₀ a).comp ((Ext.mk₀ b).comp x (zero_add i)) (zero_add i) =
      (Ext.mk₀ a').comp ((Ext.mk₀ b').comp x (zero_add i)) (zero_add i) := by
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, h]

lemma conn {S' S : ShortComplex C} (h' : S'.ShortExact) (h : S.ShortExact) (φ : S' ⟶ S) {F : C}
    (i : ℕ) (x : Ext S.X₁ F i) :
    h'.extClass.comp ((Ext.mk₀ φ.τ₁).comp x (zero_add i)) (add_comm 1 i) =
      (Ext.mk₀ φ.τ₃).comp (h.extClass.comp x (add_comm 1 i)) (zero_add (i+1)) := by
  rw [← Ext.comp_assoc (a₁₂ := 1) _ _ _ (by lia) (by lia) (by lia),
    ← Ext.comp_assoc (a₁₂ := 1) _ _ _ (by lia) (by lia) (by lia),
    ShortComplex.ShortExact.extClass_naturality h' h φ]

end abstract_ext

/-- the integers with the indiscrete topology -/
def IZ : Type 1 := ULift.{1} ℤ
instance : AddCommGroup IZ := inferInstanceAs (AddCommGroup (ULift ℤ))
instance : TopologicalSpace IZ := ⊤
instance : IsTopologicalAddGroup IZ where
  continuous_add := continuous_top
  continuous_neg := continuous_top

noncomputable def testSheaf : Sh :=
  ⟨continuousMapPresheafAb.{1,0} IZ,
    .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
      (isSheaf_fpqcTopology_continuousMapPresheafAb _)⟩

/-- homs out of the free sheaf are sections -/
noncomputable def sec (F : Sh) (X : Scheme.{0}) : (free.obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((sheafificationAdjunction Scheme.etaleTopology.{0} AddCommGrpCat.{1}).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight _).homEquiv _ _).trans uliftYonedaEquiv)

lemma sec_naturality (F : Sh) {Y X : Scheme.{0}} (f : Y ⟶ X) (s : free.obj X ⟶ F) :
    sec F Y (free.map f ≫ s) = F.obj.map f.op (sec F X s) := by
  have h1 := (sheafificationAdjunction Scheme.etaleTopology.{0} AddCommGrpCat.{1}).homEquiv_naturality_left
    (((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free).map (uliftYoneda.{1}.map f)) s
  have h2 := (AddCommGrpCat.adj.whiskerRight (Scheme.{0}ᵒᵖ)).homEquiv_naturality_left
    (uliftYoneda.{1}.map f)
    ((sheafificationAdjunction Scheme.etaleTopology.{0} AddCommGrpCat.{1}).homEquiv _ _ s)
  refine (congrArg (fun z => uliftYonedaEquiv
    (((AddCommGrpCat.adj.whiskerRight _).homEquiv _ _) z)) h1).trans ?_
  refine (congrArg uliftYonedaEquiv h2).trans ?_
  exact (uliftYonedaEquiv_naturality _ f.op).symm

lemma sec_naturality_right {F G : Sh} (X : Scheme.{0}) (s : free.obj X ⟶ F) (φ : F ⟶ G) :
    sec G X (s ≫ φ) = φ.hom.app (op X) (sec F X s) := by
  have h1 := (sheafificationAdjunction Scheme.etaleTopology.{0} AddCommGrpCat.{1}).homEquiv_naturality_right
    s φ
  have h2 := (AddCommGrpCat.adj.whiskerRight (Scheme.{0}ᵒᵖ)).homEquiv_naturality_right
    ((sheafificationAdjunction Scheme.etaleTopology.{0} AddCommGrpCat.{1}).homEquiv _ _ s)
    ((sheafToPresheaf _ _).map φ)
  refine (congrArg (fun z => uliftYonedaEquiv
    (((AddCommGrpCat.adj.whiskerRight _).homEquiv _ _) z)) h1).trans ?_
  exact (congrArg uliftYonedaEquiv h2).trans rfl

lemma sec_zero (F : Sh) (X : Scheme.{0}) : sec F X 0 = 0 := by
  have := sec_naturality_right X (0 : free.obj X ⟶ F) (0 : F ⟶ F)
  rw [comp_zero] at this
  rw [this]; rfl

lemma nec {X' X : Scheme.{0}} (f : X' ⟶ X) (Z' : Closeds X') (Z : Closeds X)
    (H : ∀ F : Sh, ∃ γ : HZ Z F 0 → HZ Z' F 0,
      ∀ x, forgetSupp Z' F 0 (γ x) = pull f F 0 (forgetSupp Z F 0 x)) :
    f ⁻¹' (Z : Set X) ⊆ (Z' : Set X') := by
  classical
  intro p hp
  by_contra hpZ
  obtain ⟨γ, hγ⟩ := H testSheaf
  let c : C(X, IZ) := ⟨fun x => if x ∈ Z then ⟨1⟩ else ⟨0⟩, continuous_top⟩
  let s : free.obj X ⟶ testSheaf := (sec testSheaf X).symm c
  have hs : sec testSheaf X s = c := (sec testSheaf X).apply_symm_apply c
  have h0 : free.map (incl Z) ≫ s = 0 := by
    apply (sec testSheaf _).injective
    have h00 : sec testSheaf (co Z).toScheme 0 =
        (0 : C((co Z).toScheme, IZ)) := by
      exact sec_zero _ _
    rw [sec_naturality, hs, h00]
    refine ContinuousMap.ext fun u => ?_
    exact if_neg u.2
  let t : (pairSeq Z).X₃ ⟶ testSheaf := cokernel.desc _ s h0
  have ht : (pairSeq Z).g ≫ t = s := cokernel.π_desc _ _ _
  have h1 := hγ (Ext.mk₀ t)
  have h2 := congrArg (pull (incl Z') testSheaf 0) h1
  obtain ⟨r, hr⟩ := (Ext.mk₀_bijective _ _).2 (γ (Ext.mk₀ t))
  rw [← hr] at h2
  replace h2 := (comp3 (free.map (incl Z')) (pairSeq Z').g r).symm.trans
    (h2.trans (comp4 (free.map (incl Z')) (free.map f) (pairSeq Z).g t))
  have h3 := ((Ext.mk₀_bijective _ _).1 h2).trans
    (congrArg (fun m : free.obj X ⟶ testSheaf => free.map (incl Z') ≫ free.map f ≫ m) ht)
  have h4 : free.map (incl Z') ≫ (pairSeq Z').g = 0 := (pairSeq Z').zero
  have h8 : free.map (incl Z') ≫ (pairSeq Z').g ≫ r = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ r) h4).trans zero_comp)
  rw [h8, ← Functor.map_comp_assoc] at h3
  have h5 := congrArg (sec testSheaf _) h3
  rw [sec_naturality, hs] at h5
  have h00 : sec testSheaf (co Z').toScheme 0 =
      (0 : C((co Z').toScheme, IZ)) := by
    exact sec_zero _ _
  rw [h00] at h5
  have h6 := DFunLike.congr_fun (F := C((co Z').toScheme, IZ)) h5 ⟨p, hpZ⟩
  have h7 : (0 : IZ) = (if f p ∈ Z then ⟨1⟩ else ⟨0⟩ : ULift ℤ) := h6
  exact zero_ne_one (congrArg ULift.down (h7.trans (if_pos (show f p ∈ Z from hp))))

end P164980

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace OMA.S_mo_164980_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_164980_c2.main := by
  intro X' X f Z' Z
  refine ⟨fun F i => ⟨?_, ?_, ?_⟩, ⟨fun h => ?_, ?_⟩, P164980.nec f Z' Z⟩
  · have := Ext.contravariant_sequence_exact₂' (pairSeq_shortExact Z) F i
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  · have := Ext.contravariant_sequence_exact₁' (pairSeq_shortExact Z) F i (i+1) (add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  · have := Ext.contravariant_sequence_exact₃' (pairSeq_shortExact Z) F i (i+1) (add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  · have e : (co Z') ≤ f ⁻¹ᵁ (co Z) := fun p hp hz => hp (h hz)
    have hg : f.resLE _ _ e ≫ incl Z = incl Z' ≫ f := Scheme.Hom.resLE_comp_ι f e
    refine ⟨f.resLE _ _ e, hg, fun F => ?_⟩
    have hg' : free.map (incl Z') ≫ free.map f = free.map (f.resLE _ _ e) ≫ free.map (incl Z) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hg]
    let φ : pairSeq Z' ⟶ pairSeq Z :=
      { τ₁ := free.map (f.resLE _ _ e)
        τ₂ := free.map f
        τ₃ := cokernel.map _ _ _ _ hg'
        comm₁₂ := hg'.symm
        comm₂₃ := (cokernel.π_desc _ _ _).symm }
    refine ⟨fun i => (Ext.mk₀ φ.τ₃).precomp F (zero_add i), fun i => ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
    · exact P164980.square _ _ _ _ φ.comm₂₃.symm i x
    · exact P164980.square _ _ _ _ hg' i x
    · exact P164980.conn (pairSeq_shortExact Z') (pairSeq_shortExact Z) φ i x
  · rintro ⟨g, hg, -⟩ p hp
    by_contra hpZ
    have := congrArg (fun m => m.base ⟨p, hpZ⟩) hg
    have h2 : f p ∈ (co Z) := by
      have h3 : (incl Z) (g ⟨p, hpZ⟩) = f p := this
      rw [← h3]; exact (g ⟨p, hpZ⟩).2
    exact h2 hp
