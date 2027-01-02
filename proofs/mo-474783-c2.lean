import OMAStatements.S_mo_474783_c2
import Mathlib

namespace P474783
open OMA.S_mo_474783_c2 CategoryTheory

variable (k : Type) [Field k]

lemma endext {C : Type*} [Category C] {F : C ⥤ ModuleCat.{0} k} {η θ : End F}
    (h : ∀ (X : C) (v : F.obj X), (η.app X).hom v = (θ.app X).hom v) : η = θ :=
  NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext (h X)))

section one
variable (B : Type) [Ring B] [Algebra k B]

noncomputable def actEnd (b : B) : End (U k B) where
  app M := ModuleCat.ofHom (Y := (U k B).obj M) (X := (U k B).obj M)
    { toFun := fun v => (b • (show M from v) : M)
      map_add' := fun v w => smul_add b (show M from v) (show M from w)
      map_smul' := fun c v => by
        show b • (algebraMap k B c • (show M from v)) = algebraMap k B c • (b • (show M from v))
        rw [smul_smul, smul_smul, Algebra.commutes] }
  naturality M N f := by
    ext v
    exact ((f.hom.hom).map_smul b v).symm

lemma actEnd_apply (b : B) (M : FGModuleCat.{0} B) (v : M) : ((actEnd k B b).app M).hom v = b • v := rfl

noncomputable def rho : B →ₐ[k] End (U k B) where
  toFun := actEnd k B
  map_one' := by refine endext k fun M v => ?_; exact one_smul B (show M from v)
  map_mul' a b := by refine endext k fun M v => ?_; exact mul_smul a b (show M from v)
  map_zero' := by refine endext k fun M v => ?_; exact zero_smul B (show M from v)
  map_add' a b := by refine endext k fun M v => ?_; exact add_smul a b (show M from v)
  commutes' c := by refine endext k fun M v => ?_; rfl

lemma rho_bij : Function.Bijective (rho k B) := by
  constructor
  · intro a b h
    have h1 := congrArg (fun η : End (U k B) => (η.app (FGModuleCat.of B B)).hom (1 : B)) h
    have h2 : a • (1 : B) = b • (1 : B) := h1
    simpa using h2
  · intro η
    refine ⟨(η.app (FGModuleCat.of B B)).hom (1 : B), ?_⟩
    refine endext k fun M v => ?_
    have h1 := η.naturality (FGModuleCat.ofHom (LinearMap.toSpanSingleton B M v) : FGModuleCat.of B B ⟶ M)
    have h2 := congrArg (fun f => f.hom (1 : B)) h1
    have h3 : (η.app M).hom ((1 : B) • (show M from v)) =
      (show B from (η.app (FGModuleCat.of B B)).hom (1 : B)) • (show M from v) := h2
    rw [one_smul] at h3
    exact h3.symm
end one

lemma end_bij : Function.Bijective (algebraMap k (End (ω k))) := by
  constructor
  · intro a b h
    have h1 := congrArg (fun η : End (ω k) => (η.app (1 : ℕ)).hom (fun _ => (1 : k)) (0 : Fin 1)) h
    have h2 : a • (1 : k) = b • (1 : k) := h1
    simpa using h2
  · intro η
    refine ⟨(η.app (1 : ℕ)).hom (fun _ => (1 : k)) (0 : Fin 1), ?_⟩
    refine endext k fun (n : ℕ) v => ?_
    let g : (Fin 1 → k) →ₗ[k] (Fin n → k) := (LinearMap.toSpanSingleton k _ v).comp (LinearMap.proj 0)
    let g' : (show Coord k from (1 : ℕ)) ⟶ (show Coord k from n) := InducedCategory.homMk (FGModuleCat.ofHom g)
    have h2 := congrArg (fun f => f.hom (fun _ => (1 : k))) (η.naturality g')
    have h3 : (η.app n).hom ((1 : k) • v) = ((η.app (1 : ℕ)).hom (fun _ => (1 : k)) (0 : Fin 1)) • v := h2
    rw [one_smul] at h3
    exact h3.symm

noncomputable def sg : k ≃+* End (ω k) := RingEquiv.ofBijective _ (end_bij k)

/-- The space `k^n` over `End ω`. -/
def X (n : ℕ) : Type := Fin n → k
instance (n : ℕ) : AddCommGroup (X k n) := inferInstanceAs (AddCommGroup (Fin n → k))
instance (n : ℕ) : Module k (X k n) := inferInstanceAs (Module k (Fin n → k))
instance (n : ℕ) : Module.Finite k (X k n) := inferInstanceAs (Module.Finite k (Fin n → k))
noncomputable instance (n : ℕ) : Module (End (ω k)) (X k n) := Module.compHom _ (sg k).symm.toRingHom

lemma alg_smul (n : ℕ) (c : k) (v : X k n) : algebraMap k (End (ω k)) c • v = c • v := by
  show (sg k).symm (sg k c) • v = _
  rw [RingEquiv.symm_apply_apply]

lemma end_smul (n : ℕ) (c : End (ω k)) (v : X k n) : c • v = (sg k).symm c • v := rfl

instance (n : ℕ) : Module.Finite (End (ω k)) (X k n) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule k (X k n)).FG)
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  have hv : v ∈ Submodule.span k (s : Set (X k n)) := by rw [hs]; trivial
  induction hv using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul c x _ hx => rw [← alg_smul]; exact Submodule.smul_mem _ _ (hx trivial)

noncomputable def K : Coord k ⥤ FGModuleCat.{0} (End (ω k)) where
  obj n := FGModuleCat.of (End (ω k)) (X k n)
  map f := FGModuleCat.ofHom
    { toFun := fun v => f.hom.hom.hom v
      map_add' := fun v w => f.hom.hom.hom.map_add v w
      map_smul' := fun c v => f.hom.hom.hom.map_smul ((sg k).symm c) v }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (K k).Faithful where
  map_injective {m n} f g h := by
    refine InducedCategory.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    exact congrArg (fun t : (K k).obj m ⟶ (K k).obj n => t.hom.hom v) h

instance : (K k).Full where
  map_surjective {m n} g := by
    refine ⟨InducedCategory.homMk (FGModuleCat.ofHom (V := Fin m → k) (W := Fin n → k)
      { toFun := fun v => g.hom.hom v
        map_add' := fun v w => g.hom.hom.map_add v w
        map_smul' := fun c v => ?_ }), rfl⟩
    have h := g.hom.hom.map_smul (algebraMap k (End (ω k)) c) v
    have h1 : algebraMap k (End (ω k)) c • (show X k m from v) = c • v := alg_smul k m c v
    have h2 := alg_smul k n c (g.hom.hom v)
    exact ((congrArg g.hom.hom h1).symm.trans h).trans h2

instance : (K k).EssSurj where
  mem_essImage M := by
    letI : Module k M := Module.compHom M (algebraMap k (End (ω k)))
    have hs : ∀ (c : End (ω k)) (v : M), c • v = (sg k).symm c • v := fun c v => by
      show _ = (sg k ((sg k).symm c)) • v
      rw [RingEquiv.apply_symm_apply]
    haveI : Module.Finite k M := by
      obtain ⟨s, hs'⟩ := (Module.Finite.fg_top : (⊤ : Submodule (End (ω k)) M).FG)
      refine ⟨⟨s, ?_⟩⟩
      rw [eq_top_iff]
      intro v _
      have hv : v ∈ Submodule.span (End (ω k)) (s : Set M) := by rw [hs']; trivial
      induction hv using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | smul c x _ hx => rw [hs]; exact Submodule.smul_mem _ _ (hx trivial)
    let b := (Module.finBasis k M).equivFun.symm
    let e : X k (Module.finrank k M) ≃ₗ[End (ω k)] M :=
      { b.toAddEquiv with map_smul' := fun c v => (b.map_smul ((sg k).symm c) v).trans (hs c _).symm }
    exact ⟨(Module.finrank k M : ℕ), ⟨e.toFGModuleCatIso⟩⟩

noncomputable def KU : K k ⋙ U k (End (ω k)) ≅ ω k where
  hom := { app := fun n => ModuleCat.ofHom (X := (K k ⋙ U k (End (ω k))).obj n) (Y := (ω k).obj n)
            { toFun := fun v => v, map_add' := fun _ _ => rfl, map_smul' := fun c v => alg_smul k n c v } }
  inv := { app := fun n => ModuleCat.ofHom (Y := (K k ⋙ U k (End (ω k))).obj n) (X := (ω k).obj n)
            { toFun := fun v => v, map_add' := fun _ _ => rfl, map_smul' := fun c v => (alg_smul k n c v).symm } }

/-- A copy of `R`, as a module over itself with the origin moved. -/
def Y (R : Type) : Type := R
def tY (R : Type) [Ring R] : Y R ≃ R := (Equiv.addRight (1 : R) : R ≃ R)
instance (R : Type) [Ring R] : AddCommGroup (Y R) := (tY R).addCommGroup
instance (R : Type) [Ring R] : Module R (Y R) := (tY R).module R
def eY (R : Type) [Ring R] : Y R ≃ₗ[R] R := (tY R).linearEquiv R
instance (R : Type) [Ring R] : Module.Finite R (Y R) := Module.Finite.equiv (eY R).symm

/-- Two different isomorphic modules over a nontrivial ring. -/
lemma two (R : Type) [Ring R] [Nontrivial R] :
    ∃ M N : FGModuleCat.{0} R, M ≠ N ∧ Nonempty (M ≅ N) := by
  refine ⟨FGModuleCat.of R (Y R), FGModuleCat.of R R, ?_, ⟨(eY R).toFGModuleCatIso⟩⟩
  intro h
  have h1 : (⟨Y R, (0 : Y R)⟩ : Σ T : Type, T) = ⟨R, (0 : R)⟩ :=
    congrArg (fun M : FGModuleCat.{0} R => (⟨M, (0 : M)⟩ : Σ T : Type, T)) h
  have h2 : (tY R).symm 0 = (0 : R) := eq_of_heq (Sigma.mk.inj h1).2
  have h3 : (0 : R) = 0 + 1 := (Equiv.symm_apply_eq (tY R)).1 h2
  simp at h3

lemma skel (m n : Coord k) (i : m ≅ n) : m = n := by
  have e := FGModuleCat.isoToLinearEquiv ((inducedFunctor _).mapIso i)
  have := e.finrank_eq
  have h2 : Module.finrank k (Fin m → k) = Module.finrank k (Fin n → k) := this
  simpa using h2

end P474783

theorem OMA.solution : type_of% @OMA.S_mo_474783_c2.main := by
  intro k _
  refine ⟨fun B _ _ _ => ⟨AlgEquiv.ofBijective (P474783.rho k B) (P474783.rho_bij k B), fun b M v => rfl⟩,
    P474783.end_bij k, ⟨P474783.K k, {}, ⟨P474783.KU k⟩⟩, ?_⟩
  rintro ⟨G, H, h1, h2⟩
  haveI : Nontrivial (CategoryTheory.End (OMA.S_mo_474783_c2.ω k)) := (P474783.sg k).symm.toEquiv.nontrivial
  obtain ⟨M, N, hne, ⟨i⟩⟩ := P474783.two (CategoryTheory.End (OMA.S_mo_474783_c2.ω k))
  apply hne
  have := congrArg G.obj (P474783.skel k _ _ (H.mapIso i))
  have hM := CategoryTheory.Functor.congr_obj h2 M
  have hN := CategoryTheory.Functor.congr_obj h2 N
  exact hM.symm.trans (this.trans hN)
