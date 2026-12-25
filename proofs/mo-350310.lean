import OMAStatements.S_mo_350310
import Mathlib

open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_350310

namespace OMA_H_S

lemma auto (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (z : Ω) (hz : Transcendental k z) :
    ∃ ρ : Ω ≃+* Ω, (∀ c : Ω, IsSeparable k c → ρ c = c) ∧ ρ z ≠ z := by
  classical
  let E := separableClosure k Ω
  have hzE : Transcendental E z := by
    intro h
    exact hz (IsAlgebraic.restrictScalars k h)
  have hind : AlgebraicIndepOn E id ({z} : Set Ω) := by
    exact (algebraicIndependent_singleton_iff (R := E) (x := fun w : ({z} : Set Ω) => (w : Ω)) ⟨z, rfl⟩).mpr hzE
  obtain ⟨s, hzs, hs⟩ := exists_isTranscendenceBasis_superset hind
  have hzm : z ∈ s := hzs rfl
  let R := Algebra.adjoin E (Set.range ((↑) : s → Ω))
  have : Algebra.IsAlgebraic R Ω := hs.isAlgebraic
  have : IsAlgClosure R Ω := ⟨inferInstance, inferInstance⟩
  let i : s := ⟨z, hzm⟩
  let f : MvPolynomial s E →ₐ[E] MvPolynomial s E :=
    MvPolynomial.aeval (fun j => if j = i then MvPolynomial.X j + 1 else MvPolynomial.X j)
  let g : MvPolynomial s E →ₐ[E] MvPolynomial s E :=
    MvPolynomial.aeval (fun j => if j = i then MvPolynomial.X j - 1 else MvPolynomial.X j)
  have fg : f.comp g = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [f, g, h]
  have gf : g.comp f = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [f, g, h]
  let e0 : MvPolynomial s E ≃ₐ[E] MvPolynomial s E := AlgEquiv.ofAlgHom f g fg gf
  let a := hs.1.aevalEquiv
  let e : R ≃ₐ[E] R := (a.symm.trans e0).trans a
  let ρ := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have key : ∀ r : R, ρ (algebraMap R Ω r) = algebraMap R Ω (e r) := fun r =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv r
  refine ⟨ρ, fun c hc => ?_, ?_⟩
  · let c' : E := ⟨c, mem_separableClosure_iff.mpr hc⟩
    have := key (algebraMap E R c')
    rw [e.commutes] at this
    exact this
  · have h1 : algebraMap R Ω (a (MvPolynomial.X i)) = z := by
      simp [a, i]
    have h2 : e (a (MvPolynomial.X i)) = a (MvPolynomial.X i) + 1 := by
      simp [e, e0, f]
    have := key (a (MvPolynomial.X i))
    rw [h2, map_add, map_one, h1] at this
    rw [this]
    simp

lemma sep {A B : Scheme.{0}} (g : A ⟶ B) [Etale g] (u : A) (c : A.residueField u) :
    letI := (g.residueFieldMap u).hom.toAlgebra
    IsSeparable (B.residueField (g u)) c := by
  letI := (g.residueFieldMap u).hom.toAlgebra
  exact Algebra.IsSeparable.isSeparable _ c

lemma rsurj {A B : Scheme.{0}} (g : A ⟶ B) [IsPreimmersion g] (z : A) : Function.Surjective (g.residueFieldMap z) := by
  intro c
  obtain ⟨s, rfl⟩ := A.residue_surjective z c
  obtain ⟨t, rfl⟩ := g.stalkMap_surjective z s
  refine ⟨B.residue _ t, ?_⟩
  exact congrArg (fun m => m t) (Scheme.residue_residueFieldMap g z)

lemma cmp {X : Scheme.{0}} {Ω : Type} [Field Ω] {x1 x2 : X} (a : X.residueField x1 ⟶ .of Ω) (b : X.residueField x2 ⟶ .of Ω)
    (h : Spec.map a ≫ X.fromSpecResidueField x1 = Spec.map b ≫ X.fromSpecResidueField x2) :
    ∀ c, ∃ d, b d = a c := by
  have hx : x1 = x2 := by
    have := congrArg (fun m : Spec (.of Ω) ⟶ X => m (IsLocalRing.closedPoint Ω)) h
    change X.fromSpecResidueField x1 _ = X.fromSpecResidueField x2 _ at this
    rw [Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply] at this
    exact this
  subst hx
  rw [cancel_mono] at h
  have := Spec.map_injective h
  subst this
  exact fun c => ⟨c, rfl⟩

lemma part1 (X Y : Scheme.{0}) (f : Y ⟶ X) (hf : ReflectsPoints f) (y : Y) :
    (f.residueFieldMap y).hom.IsIntegral := by
  classical
  by_contra hni
  let k := X.residueField (f y)
  let K := Y.residueField y
  letI : Algebra k K := (f.residueFieldMap y).hom.toAlgebra
  have : ¬ Algebra.IsAlgebraic k K := by
    intro h
    exact hni (fun c => (Algebra.IsAlgebraic.isAlgebraic (R := k) c).isIntegral)
  obtain ⟨t, ht⟩ : ∃ t : K, Transcendental k t := by
    by_contra h
    apply this
    exact ⟨fun c => not_not.mp (fun hc => h ⟨c, hc⟩)⟩
  let Ω := AlgebraicClosure K
  let ι : K ⟶ .of Ω := CommRingCat.ofHom (algebraMap K Ω)
  have hz : Transcendental k (algebraMap K Ω t) :=
    (transcendental_algebraMap_iff (algebraMap K Ω).injective).mpr ht
  obtain ⟨ρ, hρ, hρz⟩ := auto k Ω _ hz
  let r : CommRingCat.of Ω ⟶ .of Ω := CommRingCat.ofHom ρ.toRingHom
  let r' : CommRingCat.of Ω ⟶ .of Ω := CommRingCat.ofHom ρ.symm.toRingHom
  have rr : Spec.map r ≫ Spec.map r' = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1
    ext c; exact ρ.apply_symm_apply c
  have rr' : Spec.map r' ≫ Spec.map r = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1
    ext c; exact ρ.symm_apply_apply c
  let a : Spec (.of Ω) ⟶ Y := Spec.map ι ≫ Y.fromSpecResidueField y
  have haf : a ≫ f = Spec.map (f.residueFieldMap y ≫ ι) ≫ X.fromSpecResidueField (f y) := by
    simp only [a, Category.assoc, Spec.map_comp, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have fix : ∀ (U : X.Etale) (s : Spec (.of Ω) ⟶ U.left), s ≫ U.hom = a ≫ f → Spec.map r ≫ s = s := by
    intro U s hs
    obtain ⟨⟨u, τ⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω U.left).symm.surjective s
    change (Spec.map τ ≫ U.left.fromSpecResidueField u) ≫ U.hom = _ at hs
    change Spec.map r ≫ Spec.map τ ≫ U.left.fromSpecResidueField u = Spec.map τ ≫ U.left.fromSpecResidueField u
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    have h' : Spec.map (U.hom.residueFieldMap u ≫ τ) ≫ X.fromSpecResidueField (U.hom u) =
        Spec.map (f.residueFieldMap y ≫ ι) ≫ X.fromSpecResidueField (f y) := by
      rw [← haf, ← hs, Spec.map_comp, Category.assoc, Category.assoc,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      rfl
    have hu : U.hom u = f y := by
      have := congrArg (fun m : Spec (.of Ω) ⟶ X => m (IsLocalRing.closedPoint Ω)) h'
      change X.fromSpecResidueField (U.hom u) _ = X.fromSpecResidueField (f y) _ at this
      rw [Scheme.fromSpecResidueField_apply, Scheme.fromSpecResidueField_apply] at this
      exact this
    have hc := cmp _ _ h'
    ext c
    change ρ (τ c) = τ c
    apply hρ
    letI : Algebra (X.residueField (U.hom u)) (U.left.residueField u) := (U.hom.residueFieldMap u).hom.toAlgebra
    haveI h9 : AlgebraicGeometry.Etale (U.hom : U.left ⟶ X) := U.prop
    haveI : LocallyOfFiniteType (U.hom : U.left ⟶ X) := inferInstance
    haveI : FormallyUnramified (U.hom : U.left ⟶ X) := inferInstance
    have hsep : IsSeparable (X.residueField (U.hom u)) c :=
      sep (U.hom : U.left ⟶ X) u c
    have key : ∀ (x' : X) (hx' : x' = f y) (m : X.residueField x' ⟶ U.left.residueField u)
        (c : U.left.residueField u),
        (letI : Algebra (X.residueField x') (U.left.residueField u) := m.hom.toAlgebra
         IsSeparable (X.residueField x') c) →
        (∀ d, ∃ e : k, (algebraMap k Ω) e = τ (m d)) → IsSeparable k (τ c) := by
      intro x' hx' m c hsep hm
      subst hx'
      letI : Algebra k (U.left.residueField u) := m.hom.toAlgebra
      choose n hn using hm
      let n' : k →+* k :=
        { toFun := n
          map_one' := (algebraMap k Ω).injective (by rw [hn, map_one, map_one, map_one])
          map_mul' := fun p q => (algebraMap k Ω).injective (by simp only [map_mul, hn])
          map_zero' := (algebraMap k Ω).injective (by rw [hn, map_zero, map_zero, map_zero])
          map_add' := fun p q => (algebraMap k Ω).injective (by simp only [map_add, hn]) }
      have comm : (algebraMap k Ω).comp n' = τ.hom.comp (algebraMap k (U.left.residueField u)) :=
        RingHom.ext hn
      have hsep' : (minpoly k c).Separable := hsep
      have h0 : Polynomial.aeval (τ c) ((minpoly k c).map n') = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, comm]
        change Polynomial.eval₂ (τ.hom.comp (algebraMap k (U.left.residueField u))) (τ.hom c) (minpoly k c) = 0
        rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
      exact (hsep'.map (f := n')).of_dvd (minpoly.dvd k _ h0)
    refine key _ hu _ c hsep (fun d => ?_)
    obtain ⟨e, he⟩ := hc d
    exact ⟨e, he⟩
  let w : Spec (.of Ω) ⟶ pullback f f := pullback.lift a a rfl
  have haa : a ≫ f = (Spec.map r ≫ a) ≫ f := by
    let U : X.Etale := Scheme.Etale.mk (𝟙 X)
    have := fix U (a ≫ f) (Category.comp_id _)
    rw [Category.assoc]
    exact this.symm
  let w' : Spec (.of Ω) ⟶ pullback f f := pullback.lift a (Spec.map r ≫ a) haa
  have h1 : w ≫ pullback.fst f f = w' ≫ pullback.fst f f := (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  have h2 : w ≫ pullback.snd f f = a := pullback.lift_snd _ _ _
  have h2' : w' ≫ pullback.snd f f = Spec.map r ≫ a := pullback.lift_snd _ _ _
  have β0 : Fib a ≅ Fib (Spec.map r ≫ a) := by
    refine NatIso.ofComponents (fun V => Equiv.toIso
      { toFun := fun s => Over.homMk (Spec.map r ≫ s.left) (by
          have := Over.w s
          dsimp at this ⊢
          exact (Category.assoc _ _ _).trans (congrArg (fun m => Spec.map r ≫ m) this))
        invFun := fun s => Over.homMk (Spec.map r' ≫ s.left) (by
          have := Over.w s
          dsimp at this ⊢
          exact (Category.assoc _ _ _).trans ((congrArg (fun m => Spec.map r' ≫ m) this).trans
            (((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ a) rr')).trans (Category.id_comp a))))
        left_inv := fun s => by
          apply Over.OverMorphism.ext
          dsimp
          exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ s.left) rr').trans (Category.id_comp _))
        right_inv := fun s => by
          apply Over.OverMorphism.ext
          dsimp
          exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ s.left) rr).trans (Category.id_comp _)) }) (fun {V W} m => ?_)
    ext s
    apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).symm
  have main : ∀ (b : Spec (.of Ω) ⟶ Y) (β : Fib a ≅ Fib b) (hb : b = Spec.map r ≫ a)
      (hβ : ∀ (V : Y.Etale) (s : (Fib a).obj V), (β.hom.app V s).left = Spec.map r ≫ s.left)
      (U : X.Etale) (s : Spec (.of Ω) ⟶ U.left) (hs : s ≫ U.hom = a ≫ f),
      pushIso f β U s hs = s := by
    intro b β hb hβ U s hs
    unfold pushIso
    exact (congrArg (fun m => m ≫ pullback.fst U.hom f) (hβ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (fun m => Spec.map r ≫ m) (pullback.lift_fst _ _ _)).trans (fix U s hs)))
  have refl_push : ∀ (U : X.Etale) (s : Spec (.of Ω) ⟶ U.left) (hs : s ≫ U.hom = a ≫ f),
      pushIso f (Iso.refl (Fib a)) U s hs = s := by
    intro U s hs
    exact pullback.lift_fst _ _ _
  have hβ0 : ∀ (V : Y.Etale) (s : (Fib a).obj V), ∃ β : Fib a ≅ Fib (Spec.map r ≫ a), True := fun _ _ => ⟨β0, trivial⟩
  have ex : ∃ β : Fib a ≅ Fib (Spec.map r ≫ a),
      ∀ (V : Y.Etale) (s : (Fib a).obj V), (β.hom.app V s).left = Spec.map r ≫ s.left := by
    refine ⟨NatIso.ofComponents (fun V => Equiv.toIso
      { toFun := fun s => Over.homMk (Spec.map r ≫ s.left) (by
          have := Over.w s
          dsimp at this ⊢
          exact (Category.assoc _ _ _).trans (congrArg (fun m => Spec.map r ≫ m) this))
        invFun := fun s => Over.homMk (Spec.map r' ≫ s.left) (by
          have := Over.w s
          dsimp at this ⊢
          exact (Category.assoc _ _ _).trans ((congrArg (fun m => Spec.map r' ≫ m) this).trans
            (((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ a) rr')).trans (Category.id_comp a))))
        left_inv := fun s => by
          apply Over.OverMorphism.ext
          dsimp
          exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ s.left) rr').trans (Category.id_comp _))
        right_inv := fun s => by
          apply Over.OverMorphism.ext
          dsimp
          exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ s.left) rr).trans (Category.id_comp _)) }) (fun {V W} m => ?_), fun V s => rfl⟩
    ext s
    apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).symm
  obtain ⟨β, hβ⟩ := ex
  have concl : Nonempty (Fib w ≅ Fib w') := by
    have A : ∀ (b1 b2 : Spec (.of Ω) ⟶ Y) (e1 : a = b1) (e2 : a = b2),
        Nonempty (Fib b1 ≅ Fib b2) := fun _ _ e1 e2 => by subst e1 e2; exact ⟨Iso.refl _⟩
    have gen : ∀ (p1 q1 p2 q2 : Spec (.of Ω) ⟶ Y), p1 = a → q1 = a → p2 = a → q2 = Spec.map r ≫ a →
        w ≫ pullback.fst f f = p1 → w' ≫ pullback.fst f f = q1 →
        w ≫ pullback.snd f f = p2 → w' ≫ pullback.snd f f = q2 → Nonempty (Fib w ≅ Fib w') := by
      intro p1 q1 p2 q2 e1 e2 e3 e4 f1 f2 f3 f4
      subst p1 q1 p2 q2
      have H := hf Y f Ω w w'
      revert H
      generalize w ≫ pullback.fst f f = P1 at f1 ⊢
      generalize w' ≫ pullback.fst f f = Q1 at f2 ⊢
      generalize w ≫ pullback.snd f f = P2 at f3 ⊢
      generalize w' ≫ pullback.snd f f = Q2 at f4 ⊢
      subst f1 f2 f3 f4
      intro H
      refine H (Iso.refl _) β (fun U s k1 k2 => ?_)
      rw [refl_push U s k1]
      exact (main _ β rfl hβ U s k1).symm
    exact gen _ _ _ _ rfl rfl rfl rfl (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) h2 h2'
  obtain ⟨γ⟩ := concl
  let p := w (IsLocalRing.closedPoint Ω)
  let p' := w' (IsLocalRing.closedPoint Ω)
  have pne : p ≠ p' := by
    intro hp
    obtain ⟨⟨q, σ⟩, hq⟩ := (Scheme.SpecToEquivOfField Ω (pullback f f)).symm.surjective w
    obtain ⟨⟨q', σ'⟩, hq'⟩ := (Scheme.SpecToEquivOfField Ω (pullback f f)).symm.surjective w'
    change Spec.map σ ≫ (pullback f f).fromSpecResidueField q = w at hq
    change Spec.map σ' ≫ (pullback f f).fromSpecResidueField q' = w' at hq'
    have e1 : q = p := by
      change q = w (IsLocalRing.closedPoint Ω)
      rw [← hq]; exact (Scheme.fromSpecResidueField_apply _ _).symm
    have e2 : q' = p' := by
      change q' = w' (IsLocalRing.closedPoint Ω)
      rw [← hq']; exact (Scheme.fromSpecResidueField_apply _ _).symm
    have e3 : q' = q := by rw [e1, e2, hp]
    clear e2
    revert σ' hq'
    rw [e3]
    intro σ' hq'
    have comp : ∀ (π : pullback f f ⟶ Y) (τ : K ⟶ .of Ω) (σ0 : (pullback f f).residueField q ⟶ .of Ω)
        (h : Spec.map σ0 ≫ (pullback f f).fromSpecResidueField q ≫ π = Spec.map τ ≫ Y.fromSpecResidueField y)
        (hπ : π q = y), ∀ c : Y.residueField (π q), ∀ c' : K, HEq c c' →
        σ0 (π.residueFieldMap q c) = τ c' := by
      intro π τ σ0 h hπ c c' hcc
      subst hπ
      cases hcc
      rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← Spec.map_comp,
        cancel_mono] at h
      have := Spec.map_injective h
      exact congrArg (fun m : Y.residueField (π q) ⟶ .of Ω => m c) this
    have pt : ∀ (π : pullback f f ⟶ Y) (b : Spec (.of Ω) ⟶ Y), w ≫ π = b → b (IsLocalRing.closedPoint Ω) = y → π q = y := by
      intro π b hb hby
      rw [e1, ← hby, ← hb]; rfl
    have ay : a (IsLocalRing.closedPoint Ω) = y := by
      change Y.fromSpecResidueField y _ = y
      exact Scheme.fromSpecResidueField_apply _ _
    have hfst : pullback.fst f f q = y := pt _ a (pullback.lift_fst _ _ _) ay
    have hsnd : pullback.snd f f q = y := pt _ a h2 ay
    have A1 : Spec.map σ ≫ (pullback f f).fromSpecResidueField q ≫ pullback.fst f f = Spec.map ι ≫ Y.fromSpecResidueField y := by
      rw [← Category.assoc, hq]; exact pullback.lift_fst _ _ _
    have A2 : Spec.map σ ≫ (pullback f f).fromSpecResidueField q ≫ pullback.snd f f = Spec.map ι ≫ Y.fromSpecResidueField y := by
      rw [← Category.assoc, hq, h2]
    have B1 : Spec.map σ' ≫ (pullback f f).fromSpecResidueField q ≫ pullback.fst f f = Spec.map ι ≫ Y.fromSpecResidueField y := by
      rw [← Category.assoc, hq']; exact pullback.lift_fst _ _ _
    have B2 : Spec.map σ' ≫ (pullback f f).fromSpecResidueField q ≫ pullback.snd f f = Spec.map (ι ≫ r) ≫ Y.fromSpecResidueField y := by
      rw [← Category.assoc, hq', h2', Spec.map_comp, Category.assoc]
    have gen : ∀ (y1 y2 : Y) (m1 : Y.residueField y1 ⟶ (pullback f f).residueField q)
        (m2 : Y.residueField y2 ⟶ (pullback f f).residueField q) (h1 : y1 = y) (h2 : y2 = y),
        (∀ c c', HEq c c' → σ (m1 c) = ι c') → (∀ c c', HEq c c' → σ (m2 c) = ι c') →
        (∀ c c', HEq c c' → σ' (m1 c) = ι c') → (∀ c c', HEq c c' → σ' (m2 c) = (ι ≫ r) c') → False := by
      intro y1 y2 m1 m2 k1 k2 g1 g2 g3 g4
      subst y1 y2
      have : m1 t = m2 t := by
        apply σ.hom.injective
        exact (g1 t t HEq.rfl).trans (g2 t t HEq.rfl).symm
      have h5 := g4 t t HEq.rfl
      rw [← this, g3 t t HEq.rfl] at h5
      exact hρz h5.symm
    exact gen _ _ _ _ hfst hsnd (comp _ _ _ A1 hfst) (comp _ _ _ A2 hsnd) (comp _ _ _ B1 hfst) (comp _ _ _ B2 hsnd)
  have lift : ∀ (W : (pullback f f).Opens) (v v' : Spec (.of Ω) ⟶ pullback f f) (γ : Fib v ≅ Fib v'),
      v (IsLocalRing.closedPoint Ω) ∈ W → v' (IsLocalRing.closedPoint Ω) ∈ W := by
    intro W v v' γ hv
    have hr : Set.range v ⊆ Set.range W.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
      exact hv
    let V : (pullback f f).Etale := Scheme.Etale.mk W.ι
    let l : Spec (.of Ω) ⟶ (W : Scheme.{0}) := IsOpenImmersion.lift W.ι v hr
    have hl : l ≫ W.ι = v := IsOpenImmersion.lift_fac _ _ _
    let s : (Fib v).obj V := Over.homMk l hl
    let s' := γ.hom.app V s
    have h3 : s'.left ≫ W.ι = v' := Over.w s'
    rw [← h3]
    exact (s'.left (IsLocalRing.closedPoint Ω)).2
  apply pne
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro W hW
  exact ⟨fun h => lift ⟨W, hW⟩ w w' γ h, fun h => lift ⟨W, hW⟩ w' w γ.symm h⟩

lemma part2 {X Y : Scheme.{0}} (f : Y ⟶ X) (h : ∀ y : Y, (f.residueFieldMap y).hom.IsIntegral)
    [LocallyOfFiniteType f] : LocallyQuasiFinite f := by
  refine LocallyQuasiFinite.of_fiberToSpecResidueField f (fun x => ?_)
  let g := f.fiberToSpecResidueField x
  have gft : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (f.fiberToSpecResidueField x)
    exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  have gint : ∀ z, (g.residueFieldMap z).hom.IsIntegral := by
    intro z
    have e : f.fiberι x ≫ f = g ≫ X.fromSpecResidueField x := pullback.condition
    have h1 : ((f.fiberι x ≫ f).residueFieldMap z).hom.IsIntegral := by
      rw [Scheme.residueFieldMap_comp]
      exact RingHom.IsIntegral.trans _ _ (h _)
        (RingHom.IsIntegral.of_finite (RingHom.Finite.of_surjective _ (rsurj (f.fiberι x) z)))
    rw [e, Scheme.residueFieldMap_comp] at h1
    exact RingHom.IsIntegral.tower_top _ _ h1
  haveI : IsZariskiLocalAtSource @LocallyQuasiFinite.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite.{0}) (f.fiber x).affineOpenCover.openCover).mpr (fun i => ?_)
  let j := (f.fiber x).affineOpenCover.f i
  haveI hjo : IsOpenImmersion j := (f.fiber x).affineOpenCover.openCover.map_prop i
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (j ≫ g)
  change LocallyQuasiFinite (j ≫ g)
  have hft : LocallyOfFiniteType (Spec.map ψ) := by
    have hj : LocallyOfFiniteType j := by
      infer_instance
    have hc : LocallyOfFiniteType (j ≫ g) := MorphismProperty.comp_mem _ j g hj gft
    exact hψ.symm ▸ hc
  suffices hq : LocallyQuasiFinite (Spec.map ψ) from hψ ▸ hq
  rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)]
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
  algebraize [ψ.hom]
  have hmax : ∀ (q : Ideal ((f.fiber x).affineOpenCover.X i)) [q.IsPrime], q.IsMaximal := by
    intro q hq
    let z : Spec ((f.fiber x).affineOpenCover.X i) := ⟨q, hq⟩
    let Z := Spec ((f.fiber x).affineOpenCover.X i)
    let ρ := Spec.preimage (Z.fromSpecResidueField z)
    have hρ : Spec.map ρ = Z.fromSpecResidueField z := Spec.map_preimage _
    have hker : RingHom.ker ρ.hom = q := by
      have h0 : Spec.map ρ (IsLocalRing.closedPoint (Z.residueField z)) = z := by
        rw [hρ]; exact Scheme.fromSpecResidueField_apply _ _
      have := congrArg PrimeSpectrum.asIdeal h0
      change Ideal.comap ρ.hom (IsLocalRing.maximalIdeal _) = q at this
      rwa [IsLocalRing.maximalIdeal_eq_bot] at this
    have : IsClosedImmersion ((Spec (X.residueField x)).fromSpecResidueField (Spec.map ψ z)) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have int : (ψ ≫ ρ).hom.IsIntegral := by
      have e : Spec.map (ψ ≫ ρ) = Spec.map ((Spec.map ψ).residueFieldMap z) ≫
          (Spec (X.residueField x)).fromSpecResidueField (Spec.map ψ z) := by
        rw [Spec.map_comp, hρ, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      have hint : IsIntegralHom (Spec.map (ψ ≫ ρ)) := by
        have h1 : ((Spec.map ψ).residueFieldMap z).hom.IsIntegral := by
          have h2 : ((j ≫ g).residueFieldMap z).hom.IsIntegral := by
            rw [Scheme.residueFieldMap_comp]
            exact RingHom.IsIntegral.trans _ _ (gint _)
              (RingHom.IsIntegral.of_finite (RingHom.Finite.of_surjective _ (rsurj j z)))
          revert h2
          rw [← hψ]
          exact id
        have : IsIntegralHom (Spec.map ((Spec.map ψ).residueFieldMap z)) := IsIntegralHom.SpecMap_iff.mpr h1
        rw [e]; infer_instance
      exact IsIntegralHom.SpecMap_iff.mp hint
    letI : Algebra (X.residueField x) (Z.residueField z) := (ψ ≫ ρ).hom.toAlgebra
    let ρa : _ →ₐ[X.residueField x] Z.residueField z := { ρ.hom with commutes' := fun _ => rfl }
    have : Algebra.IsIntegral (X.residueField x) ρa.range :=
      ⟨fun c => (isIntegral_algHom_iff ρa.range.val Subtype.val_injective).mp (int c.1)⟩
    have : IsDomain ρa.range := inferInstance
    have hfield : IsField ρa.range :=
      isField_of_isIntegral_of_isField' (R := X.residueField x) (Field.toIsField _)
    have : (RingHom.ker ρa.rangeRestrict.toRingHom).IsMaximal := by
      letI := hfield.toField
      exact RingHom.ker_isMaximal_of_surjective _ ρa.rangeRestrict_surjective
    have e2 : RingHom.ker ρa.rangeRestrict.toRingHom = q := by
      rw [← hker]
      ext c
      simp only [RingHom.mem_ker]
      exact Subtype.ext_iff
    rwa [e2] at this
  have : IsNoetherianRing ((f.fiber x).affineOpenCover.X i) := Algebra.FiniteType.isNoetherianRing (X.residueField x) _
  have : Ring.KrullDimLE 0 ((f.fiber x).affineOpenCover.X i) := Ring.KrullDimLE.mk₀ (fun q hq => hmax q)
  have : IsArtinianRing ((f.fiber x).affineOpenCover.X i) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  have : Module.Finite (X.residueField x) ((f.fiber x).affineOpenCover.X i) :=
    (Module.finite_iff_isArtinianRing _ _).mpr this
  change RingHom.QuasiFinite (algebraMap (X.residueField x) ((f.fiber x).affineOpenCover.X i))
  rw [RingHom.quasiFinite_algebraMap]
  infer_instance

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_350310.main := by
  intro X Y f hf
  have h := OMA_H_S.part1 X Y f hf
  exact ⟨h, fun _ => OMA_H_S.part2 f h⟩
