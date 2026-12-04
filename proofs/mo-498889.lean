import OMAStatements.S_mo_498889
import Mathlib

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.S288c.part1 (E B : Type*) [Category E] [Category B] (p : E ⥤ B)
    (a b c : E) (f : a ⟶ b) (g : b ⟶ c)
    (hg : IsStronglyCartesian p (p.map g) g) :
    (IsStronglyCartesian p (p.map f) f ↔
       IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g)) := by
  constructor
  · intro hf
    rw [p.map_comp]
    exact IsStronglyCartesian.comp p
  · intro hfg
    have : IsStronglyCartesian p (p.map f ≫ p.map g) (f ≫ g) := by
      rw [← p.map_comp]; exact hfg
    exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.S288c.part2a (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b)
    (hP : IsPullback f.left a.hom b.hom f.right) :
    IsStronglyCartesian Arrow.rightFunc f.right f := by
  have : IsHomLift Arrow.rightFunc f.right f :=
    (inferInstance : IsHomLift Arrow.rightFunc (Arrow.rightFunc.map f) f)
  refine ⟨?_⟩
  intro a' g φ' hφ'
  have e1 : g ≫ f.right = φ'.right := by
    exact @IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc _ _ (g ≫ f.right) φ' hφ'
  have hc : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
    rw [Arrow.w φ', ← e1]; exact (Category.assoc _ _ _).symm
  let χ : a' ⟶ a := Arrow.homMk (hP.lift φ'.left (a'.hom ≫ g) hc) g (by simp)
  have hχ : IsHomLift Arrow.rightFunc g χ :=
    (inferInstance : IsHomLift Arrow.rightFunc (Arrow.rightFunc.map χ) χ)
  refine ⟨χ, ⟨hχ, ?_⟩, ?_⟩
  · ext
    · exact hP.lift_fst _ _ _
    · exact e1
  · rintro ψ ⟨hψ, hψf⟩
    have e2 : g = ψ.right := by
      exact @IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc _ _ g ψ hψ
    subst hψf
    ext
    · apply hP.hom_ext
      · exact (hP.lift_fst _ _ _).symm
      · exact (Arrow.w ψ).trans (by rw [← e2]; exact (hP.lift_snd _ _ _).symm)
    · exact e2.symm

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.S288c.part2b (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b)
    (hS : IsStronglyCartesian Arrow.rightFunc f.right f) :
    IsPullback f.left a.hom b.hom f.right := by
  have key : ∀ s : PullbackCone b.hom f.right, ∃! χ : Arrow.mk s.snd ⟶ a,
      IsHomLift Arrow.rightFunc (𝟙 a.right) χ ∧
        χ ≫ f = (Arrow.homMk s.fst f.right s.condition : Arrow.mk s.snd ⟶ b) := by
    intro s
    have : IsHomLift Arrow.rightFunc f.right
        (Arrow.homMk s.fst f.right s.condition : Arrow.mk s.snd ⟶ b) :=
      (inferInstance : IsHomLift Arrow.rightFunc (Arrow.rightFunc.map
        (Arrow.homMk s.fst f.right s.condition : Arrow.mk s.snd ⟶ b)) _)
    exact IsStronglyCartesian.universal_property Arrow.rightFunc f.right f (𝟙 a.right) f.right
      (by simp) _
  have hr : ∀ s : PullbackCone b.hom f.right, (Classical.choose (key s)).right = 𝟙 a.right := by
    intro s
    have h := (Classical.choose_spec (key s)).1.1
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc (Arrow.mk s.snd) a (𝟙 a.right) (Classical.choose (key s)) h).symm
  refine IsPullback.of_isLimit (c := PullbackCone.mk f.left a.hom (Arrow.w f))
    (PullbackCone.IsLimit.mk (Arrow.w f) (fun s => (Classical.choose (key s)).left) ?_ ?_ ?_)
  · intro s
    have h := congrArg CommaMorphism.left (Classical.choose_spec (key s)).1.2
    simpa using h
  · intro s
    have h := Arrow.w (Classical.choose (key s))
    rw [hr s] at h
    simpa using h
  · intro s m h1 h2
    let χ' : Arrow.mk s.snd ⟶ a := Arrow.homMk m (𝟙 a.right) (by simpa using h2)
    have hχ' : IsHomLift Arrow.rightFunc (𝟙 a.right) χ' :=
      (inferInstance : IsHomLift Arrow.rightFunc (Arrow.rightFunc.map χ') χ')
    have := (Classical.choose_spec (key s)).2 χ' ⟨hχ', by ext <;> simp [χ', h1]⟩
    exact congrArg CommaMorphism.left this

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  refine ⟨fun E B _ _ p a b c f g hg => OMA.S288c.part1 E B p a b c f g hg, ?_⟩
  intro C _ a b f
  exact ⟨OMA.S288c.part2b C a b f, OMA.S288c.part2a C a b f⟩
