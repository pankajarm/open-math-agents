import OMAStatements.S_mo_378108

namespace OMA.S_mo_378108_Proof

open OMA.S_mo_378108 CategoryTheory

universe u v

section ZFSetHelpers

/-- Every type `α : Type u` admits an injection into `ZFSet.{u}` via von Neumann ordinals. -/
private lemma exists_inj_zfset (α : Type u) :
    ∃ f : α → ZFSet.{u}, Function.Injective f := by
  let r : α → α → Prop := WellOrderingRel
  haveI : IsWellOrder α r := inferInstance
  let f : α → ZFSet.{u} := WellFounded.fix (IsWellFounded.wf (r := r)) fun a ih =>
    ZFSet.range (fun b : {x : α // r x a} => ih b.1 b.2)
  have hf_eq : ∀ a : α, f a = ZFSet.range (fun b : {x : α // r x a} => f b.1) := fun a =>
    WellFounded.fix_eq _ _ a
  have hf_mem : ∀ a b : α, r a b → f a ∈ f b := by
    intro a b hab
    rw [hf_eq b, ZFSet.mem_range]
    exact ⟨⟨a, hab⟩, rfl⟩
  refine ⟨f, fun a b hab => ?_⟩
  rcases trichotomous_of r a b with h | rfl | h
  · exfalso
    have hm : f a ∈ f b := hf_mem a b h
    rw [hab] at hm
    exact ZFSet.mem_irrefl (f b) hm
  · rfl
  · exfalso
    have hm : f b ∈ f a := hf_mem b a h
    rw [← hab] at hm
    exact ZFSet.mem_irrefl (f a) hm

/-- Every `S : ZFSet.{u}` has a `u`-small carrier type `S`. -/
private lemma small_zfset_coe (S : ZFSet.{u}) : Small.{u} S := by
  refine Quotient.inductionOn S fun p => ?_
  let s : ZFSet.{u} := ⟦p⟧
  let g : p.Type → s := fun i =>
    ⟨⟦p.Func i⟧, ⟨i, PSet.Equiv.refl _⟩⟩
  refine small_of_surjective (f := g) ?_
  rintro ⟨x, hx⟩
  refine Quotient.inductionOn x (fun q hq => ?_) hx
  rcases hq with ⟨i, hi⟩
  refine ⟨i, Subtype.ext ?_⟩
  exact Quotient.sound hi.symm

/-- Given an injective `f : α → ZFSet.{u}` and a tag `z : ZFSet.{u}`, build the tagged set
`{⟨z, f a⟩ | a : α} : ZFSet.{u}`. -/
private noncomputable def tagRange {α : Type u} (f : α → ZFSet.{u}) (z : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun a : α => ZFSet.pair z (f a))

private noncomputable def tagRangeEquiv {α : Type u} {f : α → ZFSet.{u}}
    (hf : Function.Injective f) (z : ZFSet.{u}) : α ≃ tagRange f z where
  toFun a := ⟨ZFSet.pair z (f a), ZFSet.mem_range.mpr ⟨a, rfl⟩⟩
  invFun x := (ZFSet.mem_range.mp x.2).choose
  left_inv a := by
    have hspec := (ZFSet.mem_range.mp (ZFSet.mem_range.mpr ⟨a, rfl⟩ :
      ZFSet.pair z (f a) ∈ tagRange f z)).choose_spec
    exact hf (ZFSet.pair_inj.mp hspec).2
  right_inv x := Subtype.ext (ZFSet.mem_range.mp x.2).choose_spec

private lemma tagRange_inj {α : Type u} [Nonempty α] (f : α → ZFSet.{u}) :
    Function.Injective (tagRange f) := by
  intro z₁ z₂ h
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hmem : ZFSet.pair z₁ (f a₀) ∈ tagRange f z₁ := ZFSet.mem_range.mpr ⟨a₀, rfl⟩
  rw [h, tagRange, ZFSet.mem_range] at hmem
  rcases hmem with ⟨a₁, heq⟩
  exact (ZFSet.pair_inj.mp heq).1.symm

private lemma not_small_zfset : ¬ Small.{u} ZFSet.{u} := by
  intro h
  rcases h with ⟨α, ⟨e⟩⟩
  let s : ZFSet.{u} := ZFSet.range e.symm
  have hs : s ∈ s := ZFSet.mem_range.mpr ⟨e s, e.symm_apply_apply s⟩
  exact ZFSet.mem_irrefl s hs

private lemma not_isSet_of_inj {C : Class.{u}} (f : ZFSet.{u} → ZFSet.{u})
    (hf_inj : Function.Injective f) (hf_mem : ∀ z, C (f z)) :
    ¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, C s ↔ s ∈ S := by
  rintro ⟨S, hS⟩
  apply not_small_zfset.{u}
  haveI : Small.{u} S := small_zfset_coe S
  have hfS : ∀ z : ZFSet.{u}, f z ∈ S := fun z => (hS (f z)).mp (hf_mem z)
  exact small_of_injective (f := fun z : ZFSet.{u} => (⟨f z, hfS z⟩ : S))
    (fun z₁ z₂ h => hf_inj (congrArg Subtype.val h))

end ZFSetHelpers

section Transport

/-- Transfer a `Field` instance along an equivalence `e : α ≃ β` across universes. -/
private noncomputable def transferField {α : Type u} {β : Type v} [Field α] (e : α ≃ β) :
    Field β :=
  letI : Zero β := ⟨e 0⟩
  letI : One β := ⟨e 1⟩
  letI : Add β := ⟨fun x y => e (e.symm x + e.symm y)⟩
  letI : Mul β := ⟨fun x y => e (e.symm x * e.symm y)⟩
  letI : Neg β := ⟨fun x => e (-e.symm x)⟩
  letI : Sub β := ⟨fun x y => e (e.symm x - e.symm y)⟩
  letI : Inv β := ⟨fun x => e ((e.symm x)⁻¹)⟩
  letI : Div β := ⟨fun x y => e (e.symm x / e.symm y)⟩
  letI : SMul ℕ β := ⟨fun n x => e (n • e.symm x)⟩
  letI : SMul ℤ β := ⟨fun z x => e (z • e.symm x)⟩
  letI : SMul ℚ≥0 β := ⟨fun q x => e (q • e.symm x)⟩
  letI : SMul ℚ β := ⟨fun q x => e (q • e.symm x)⟩
  letI : Pow β ℕ := ⟨fun x n => e (e.symm x ^ n)⟩
  letI : Pow β ℤ := ⟨fun x z => e (e.symm x ^ z)⟩
  letI : NatCast β := ⟨fun n => e (n : α)⟩
  letI : IntCast β := ⟨fun z => e (z : α)⟩
  letI : NNRatCast β := ⟨fun q => e (q : α)⟩
  letI : RatCast β := ⟨fun q => e (q : α)⟩
  e.symm.injective.field e.symm
    (e.symm_apply_apply 0) (e.symm_apply_apply 1)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.symm_apply_apply _)
    (fun _ => e.symm_apply_apply _) (fun _ => e.symm_apply_apply _)
    (fun _ => e.symm_apply_apply _) (fun _ => e.symm_apply_apply _)

private noncomputable def transferRingEquiv {α : Type u} {β : Type v} [Field α] (e : α ≃ β) :
    letI : Field β := transferField e
    α ≃+* β :=
  letI : Field β := transferField e
  { e with
    map_mul' := fun x y => by change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp
    map_add' := fun x y => by change e (x + y) = e (e.symm (e x) + e.symm (e y)); simp }

/-- Transport a `Field`, `Algebra K`, and `IsSepClosure K` along `e : α ≃ β`. -/
private noncomputable def transportSepClosure (K : Type u) [Field K] {α : Type u} {β : Type v}
    [Field α] [Algebra K α] (hα : IsSepClosure K α) (e : α ≃ β) :
    Σ' (_ : Field β) (_ : Algebra K β), IsSepClosure K β := by
  letI : Field β := transferField e
  let re : α ≃+* β := transferRingEquiv e
  letI : Algebra K β :=
    { smul := fun k b => e (k • e.symm b)
      algebraMap := re.toRingHom.comp (algebraMap K α)
      commutes' := fun k b => mul_comm _ _
      smul_def' := fun k b => by
        change e (k • e.symm b) = e (algebraMap K α k) * b
        rw [Algebra.smul_def]
        exact (re.map_mul (algebraMap K α k) (e.symm b)).trans (by simp [re, transferRingEquiv]) }
  haveI : IsSepClosed α := hα.sep_closed
  have hβ : IsSepClosure K β :=
    { sep_closed := ⟨fun p hp => by
        let q : Polynomial α := p.map re.symm.toRingHom
        have hqs : q.Splits := hα.sep_closed.1 q hp.map
        have hpq : q.map re.toRingHom = p := by
          rw [Polynomial.map_map]
          have hcomp : re.toRingHom.comp re.symm.toRingHom = RingHom.id β := by
            ext x; exact re.apply_symm_apply x
          rw [hcomp, Polynomial.map_id]
        rw [← hpq]
        exact hqs.map re.toRingHom⟩
      separable := Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K) re
        (by ext k; rfl) }
  exact ⟨inferInstance, inferInstance, hβ⟩

/-- Transport a `Field`, `Algebra K`, and `IsAlgClosure K` along `e : α ≃ β`. -/
private noncomputable def transportAlgClosure (K : Type u) [Field K] {α : Type u} {β : Type v}
    [Field α] [Algebra K α] (hα : IsAlgClosure K α) (e : α ≃ β) :
    Σ' (_ : Field β) (_ : Algebra K β), IsAlgClosure K β := by
  letI : Field β := transferField e
  let re : α ≃+* β := transferRingEquiv e
  letI : Algebra K β :=
    { smul := fun k b => e (k • e.symm b)
      algebraMap := re.toRingHom.comp (algebraMap K α)
      commutes' := fun k b => mul_comm _ _
      smul_def' := fun k b => by
        change e (k • e.symm b) = e (algebraMap K α k) * b
        rw [Algebra.smul_def]
        exact (re.map_mul (algebraMap K α k) (e.symm b)).trans (by simp [re, transferRingEquiv]) }
  let algE : α ≃ₐ[K] β := { re with commutes' := fun _ => rfl }
  haveI : IsAlgClosed α := hα.isAlgClosed
  have hβ : IsAlgClosure K β :=
    { isAlgClosed := IsAlgClosed.of_exists_root β fun p _ hpi => by
        let q : Polynomial α := p.map re.symm.toRingHom
        have hqdeg : q.degree ≠ 0 := by
          rw [Polynomial.degree_map_eq_of_injective re.symm.injective]
          exact hpi.degree_pos.ne'
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hqdeg
        refine ⟨re r, ?_⟩
        have hpq : q.map re.toRingHom = p := by
          rw [Polynomial.map_map]
          have hcomp : re.toRingHom.comp re.symm.toRingHom = RingHom.id β := by
            ext x; exact re.apply_symm_apply x
          rw [hcomp, Polynomial.map_id]
        rw [← hpq]
        change Polynomial.eval (re.toRingHom r) (Polynomial.map re.toRingHom q) = 0
        rw [Polynomial.eval_map_apply, hr, map_zero]
      isAlgebraic := ⟨fun b => by
        have h := (hα.isAlgebraic.isAlgebraic (e.symm b)).algHom algE.toAlgHom
        simpa [algE, re, transferRingEquiv] using h⟩ }
  exact ⟨inferInstance, inferInstance, hβ⟩

end Transport

section GroupoidEquiv

/-- Any connected groupoid `G` with a basepoint `L` is equivalent to `SingleObj AutL` when
`AutL` is `End L` with opposite multiplication (`eAut (f ≫ g) = eAut g * eAut f`). -/
private noncomputable def groupoidEquivSingleObj {G : Type (u + 1)} [Groupoid.{u + 1, u + 1} G]
    (hconn : ∀ A B : G, Nonempty (A ⟶ B)) (L : G)
    (AutL : Type v) [Group AutL]
    (eAut : (L ⟶ L) ≃ AutL)
    (he_id : eAut (𝟙 L) = 1)
    (he_comp : ∀ f g : L ⟶ L, eAut (f ≫ g) = eAut g * eAut f) :
    G ≌ SingleObj AutL := by
  classical
  let φ : ∀ A : G, L ⟶ A := fun A =>
    if h : A = L then eqToHom h.symm else Classical.choice (hconn L A)
  have hφL : φ L = 𝟙 L := by simp [φ]
  let F : G ⥤ SingleObj AutL :=
    { obj := fun _ => SingleObj.star AutL
      map := fun {A B} f => eAut (φ A ≫ f ≫ Groupoid.inv (φ B))
      map_id := fun A => by
        change eAut (φ A ≫ 𝟙 A ≫ Groupoid.inv (φ A)) = (1 : AutL)
        simp [he_id]
      map_comp := fun {A B C} f g => by
        change eAut (φ A ≫ (f ≫ g) ≫ Groupoid.inv (φ C)) =
          eAut (φ B ≫ g ≫ Groupoid.inv (φ C)) * eAut (φ A ≫ f ≫ Groupoid.inv (φ B))
        rw [← he_comp]
        congr 1
        simp [Category.assoc] }
  let I : SingleObj AutL ⥤ G :=
    { obj := fun _ => L
      map := fun σ => eAut.symm σ
      map_id := fun _ => by
        change eAut.symm 1 = 𝟙 L
        rw [← he_id, eAut.symm_apply_apply]
      map_comp := fun σ τ => by
        change eAut.symm (τ * σ) = eAut.symm σ ≫ eAut.symm τ
        apply eAut.injective
        rw [eAut.apply_symm_apply, he_comp, eAut.apply_symm_apply, eAut.apply_symm_apply] }
  refine CategoryTheory.Equivalence.mk F I ?_ ?_
  · refine NatIso.ofComponents (fun A => (Groupoid.isoEquivHom A L).symm (Groupoid.inv (φ A))) ?_
    intro A B f
    change f ≫ Groupoid.inv (φ B) =
      Groupoid.inv (φ A) ≫ eAut.symm (eAut (φ A ≫ f ≫ Groupoid.inv (φ B)))
    rw [eAut.symm_apply_apply]
    simp [Category.assoc]
  · refine NatIso.ofComponents (fun _ => Iso.refl (SingleObj.star AutL)) ?_
    intro _ _ σ
    change (1 : AutL) * eAut (φ L ≫ eAut.symm σ ≫ Groupoid.inv (φ L)) = σ * (1 : AutL)
    rw [hφL]
    simp [eAut.apply_symm_apply]

end GroupoidEquiv

section MainProof

private lemma sepClosure_part (K : Type u) [Field K] :
    (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, sepClosureCarriers K s ↔ s ∈ S) ∧
    (¬ Small.{u} (SepClosureObj K)) ∧
    Nonempty (SepClosureObj K) ∧
    (∀ A B : SepClosureObj K, Nonempty (A ⟶ B)) ∧
    CategoryTheory.EssentiallySmall.{u} (SepClosureObj K) ∧
    (∀ L : SepClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) ∧
    (∀ (A B : SepClosureObj K) (φ ψ : A ⟶ B),
      letI : Field A.1.1 := A.1.2.1
      letI : Field B.1.1 := B.1.2.1
      letI : Algebra K A.1.1 := A.1.2.2
      letI : Algebra K B.1.1 := B.1.2.2
      ∃ g : B.1.1 ≃ₐ[K] B.1.1, ∀ σ : A.1.1 ≃ₐ[K] A.1.1,
        conjAut ψ σ = g * conjAut φ σ * g⁻¹) := by
  obtain ⟨f₀, hf₀⟩ := exists_inj_zfset (SeparableClosure K)
  let tagObj : ZFSet.{u} → SepClosureObj K := fun z =>
    let ez : SeparableClosure K ≃ tagRange f₀ z := tagRangeEquiv hf₀ z
    let htr := transportSepClosure K (inferInstance : IsSepClosure K (SeparableClosure K)) ez
    ⟨⟨tagRange f₀ z, htr.1, htr.2.1⟩, htr.2.2⟩
  let L₀ : SepClosureObj K := tagObj ∅
  have htag_inj : Function.Injective (tagRange f₀) := tagRange_inj f₀
  have htagObj_inj : Function.Injective tagObj := fun z₁ z₂ h =>
    htag_inj (congrArg (fun X : SepClosureObj K => X.1.1) h)
  have hconn : ∀ A B : SepClosureObj K, Nonempty (A ⟶ B) := by
    intro A B
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    haveI : IsSepClosure K A.1.1 := A.2
    haveI : IsSepClosure K B.1.1 := B.2
    exact ⟨IsSepClosure.equiv K A.1.1 B.1.1⟩
  have hequiv : ∀ L : SepClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (SepClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1))) := by
    intro L
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    exact ⟨groupoidEquivSingleObj hconn L (L.1.1 ≃ₐ[K] L.1.1) (Equiv.refl _) rfl
      (fun _ _ => AlgEquiv.ext fun _ => rfl)⟩
  refine ⟨?_, ?_, ⟨L₀⟩, hconn, ?_, hequiv, ?_⟩
  · exact not_isSet_of_inj (tagRange f₀) htag_inj fun z =>
      ⟨(tagObj z).1.2.1, (tagObj z).1.2.2, (tagObj z).2⟩
  · intro hsmall
    exact not_small_zfset.{u} (small_of_injective htagObj_inj)
  · rw [CategoryTheory.essentiallySmall_iff]
    refine ⟨?_, ?_⟩
    · refine small_of_surjective (f := fun _ : PUnit.{u + 1} => Quotient.mk _ L₀) ?_
      intro q
      refine Quotient.inductionOn q fun A => ⟨PUnit.unit, Quotient.sound ⟨(Groupoid.isoEquivHom L₀ A).symm (Classical.choice (hconn L₀ A))⟩⟩
    · refine ⟨fun X Y => ?_⟩
      let : Field X.1.1 := X.1.2.1
      let : Field Y.1.1 := Y.1.2.1
      let : Algebra K X.1.1 := X.1.2.2
      let : Algebra K Y.1.1 := Y.1.2.2
      have : Small.{u} X.1.1 := small_zfset_coe X.1.1
      have : Small.{u} Y.1.1 := small_zfset_coe Y.1.1
      exact @small_of_injective (X.1.1 ≃ₐ[K] Y.1.1) (X.1.1 → Y.1.1) _
        (fun f => (f : X.1.1 → Y.1.1)) DFunLike.coe_injective
  · intro A B φ ψ
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    let eφ : A.1.1 ≃ₐ[K] B.1.1 := φ
    let eψ : A.1.1 ≃ₐ[K] B.1.1 := ψ
    refine ⟨eφ.symm.trans eψ, fun σ => AlgEquiv.ext fun y => ?_⟩
    change eψ (σ (eψ.symm y)) = eψ (eφ.symm (eφ (σ (eφ.symm (eφ (eψ.symm y))))))
    simp

private lemma algClosure_part (K : Type u) [Field K] :
    (¬ ∃ S : ZFSet.{u}, ∀ s : ZFSet.{u}, algClosureCarriers K s ↔ s ∈ S) ∧
    (¬ Small.{u} (AlgClosureObj K)) ∧
    Nonempty (AlgClosureObj K) ∧
    (∀ A B : AlgClosureObj K, Nonempty (A ⟶ B)) ∧
    CategoryTheory.EssentiallySmall.{u} (AlgClosureObj K) ∧
    (∀ L : AlgClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1)))) := by
  obtain ⟨f₀, hf₀⟩ := exists_inj_zfset (AlgebraicClosure K)
  let tagObj : ZFSet.{u} → AlgClosureObj K := fun z =>
    let ez : AlgebraicClosure K ≃ tagRange f₀ z := tagRangeEquiv hf₀ z
    let htr := transportAlgClosure K (inferInstance : IsAlgClosure K (AlgebraicClosure K)) ez
    ⟨⟨tagRange f₀ z, htr.1, htr.2.1⟩, htr.2.2⟩
  let L₀ : AlgClosureObj K := tagObj ∅
  have htag_inj : Function.Injective (tagRange f₀) := tagRange_inj f₀
  have htagObj_inj : Function.Injective tagObj := fun z₁ z₂ h =>
    htag_inj (congrArg (fun X : AlgClosureObj K => X.1.1) h)
  have hconn : ∀ A B : AlgClosureObj K, Nonempty (A ⟶ B) := by
    intro A B
    let : Field A.1.1 := A.1.2.1
    let : Field B.1.1 := B.1.2.1
    let : Algebra K A.1.1 := A.1.2.2
    let : Algebra K B.1.1 := B.1.2.2
    haveI : IsAlgClosure K A.1.1 := A.2
    haveI : IsAlgClosure K B.1.1 := B.2
    exact ⟨IsAlgClosure.equiv K A.1.1 B.1.1⟩
  have hequiv : ∀ L : AlgClosureObj K,
      letI : Field L.1.1 := L.1.2.1
      letI : Algebra K L.1.1 := L.1.2.2
      Nonempty (CategoryTheory.Equivalence (AlgClosureObj K)
        (CategoryTheory.SingleObj (L.1.1 ≃ₐ[K] L.1.1))) := by
    intro L
    let : Field L.1.1 := L.1.2.1
    let : Algebra K L.1.1 := L.1.2.2
    exact ⟨groupoidEquivSingleObj hconn L (L.1.1 ≃ₐ[K] L.1.1) (Equiv.refl _) rfl
      (fun _ _ => AlgEquiv.ext fun _ => rfl)⟩
  refine ⟨?_, ?_, ⟨L₀⟩, hconn, ?_, hequiv⟩
  · exact not_isSet_of_inj (tagRange f₀) htag_inj fun z =>
      ⟨(tagObj z).1.2.1, (tagObj z).1.2.2, (tagObj z).2⟩
  · intro hsmall
    exact not_small_zfset.{u} (small_of_injective htagObj_inj)
  · rw [CategoryTheory.essentiallySmall_iff]
    refine ⟨?_, ?_⟩
    · refine small_of_surjective (f := fun _ : PUnit.{u + 1} => Quotient.mk _ L₀) ?_
      intro q
      refine Quotient.inductionOn q fun A => ⟨PUnit.unit, Quotient.sound ⟨(Groupoid.isoEquivHom L₀ A).symm (Classical.choice (hconn L₀ A))⟩⟩
    · refine ⟨fun X Y => ?_⟩
      let : Field X.1.1 := X.1.2.1
      let : Field Y.1.1 := Y.1.2.1
      let : Algebra K X.1.1 := X.1.2.2
      let : Algebra K Y.1.1 := Y.1.2.2
      have : Small.{u} X.1.1 := small_zfset_coe X.1.1
      have : Small.{u} Y.1.1 := small_zfset_coe Y.1.1
      exact @small_of_injective (X.1.1 ≃ₐ[K] Y.1.1) (X.1.1 → Y.1.1) _
        (fun f => (f : X.1.1 → Y.1.1)) DFunLike.coe_injective

end MainProof

theorem main_proof : type_of% @OMA.S_mo_378108.main :=
  ⟨fun K _ => sepClosure_part K, fun K _ => algClosure_part K⟩

end OMA.S_mo_378108_Proof

theorem OMA.solution : type_of% @OMA.S_mo_378108.main :=
  OMA.S_mo_378108_Proof.main_proof
