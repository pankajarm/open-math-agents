import OMAStatements.S_mo_363595_c2
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

open CategoryTheory Limits AlgebraicTopology DirectSum OMA.S_mo_363595_c2

variable (R : Type) [CommRing R]

private noncomputable def hLine (X : TopCat.{0}) [PathConnectedSpace X] :
    H R X 0 ≃ₗ[R] R :=
  (asIso (X.singularHomology₀ε (ModuleCat.of R R))).toLinearEquiv

private lemma based {A X : TopCat.{0}} [Nonempty A] (f : A ⟶ X) :
    ∃ (v : H R A 0) (q : H R X 0 →ₗ[R] R),
    q ((((singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).map f).hom v) = 1 := by
  let P : TopCat.{0} := TopCat.of PUnit
  let : PathConnectedSpace P := ⟨⟨PUnit.unit⟩, fun x y => by
    obtain rfl : x = y := Subsingleton.elim _ _
    exact Joined.refl _⟩
  let G := (singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)
  let u : P ⟶ A := TopCat.const (Classical.arbitrary A)
  let w : X ⟶ P := TopCat.const PUnit.unit
  let e := hLine R P
  have hi : u ≫ f ≫ w = 𝟙 P := by ext
  have hg : (G.map w).hom.comp ((G.map f).hom.comp (G.map u).hom) = LinearMap.id := by
    have h := congrArg (fun t => (G.map t).hom) hi
    simp only [Functor.map_comp, ModuleCat.hom_comp, CategoryTheory.Functor.map_id, ModuleCat.hom_id] at h
    exact h
  refine ⟨(G.map u).hom (e.symm 1), e.toLinearMap.comp (G.map w).hom, ?_⟩
  exact (congrArg e (LinearMap.congr_fun hg (e.symm 1))).trans (e.apply_symm_apply 1)

private lemma vanishes {A X : TopCat.{0}} [Nonempty A] [PathConnectedSpace X]
    (f : A ⟶ X) : Subsingleton (RelZero R f) := by
  obtain ⟨v,q,hq⟩ := based R f
  let F := (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).map f).hom
  let e := hLine R X
  have he : e (F v) * q (e.symm 1) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    exact hq
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨(e y * q (e.symm 1)) • v, e.injective ?_⟩
  change e (F _) = e y
  rw [map_smul, map_smul, smul_eq_mul, mul_assoc, mul_comm (q _), he, mul_one]

private lemma emptyTotal (X : TopCat.{0}) [IsEmpty X] : Subsingleton (TotalH R X) := by
  have hs (n) : Subsingleton (H R X n) := by
    apply ModuleCat.isZero_iff_subsingleton.mp
    by_cases h : n = 0
    · subst n
      apply IsZero.of_iso _ (singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat.{0} R) (ModuleCat.of R R) X)
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Limits.Sigma.hom_ext
      intro x
      exact isEmptyElim x
    · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n _ _ h
  constructor
  intro x y
  exact DirectSum.ext fun n => @Subsingleton.elim _ (hs n) _ _

variable [Nontrivial R]

private lemma nonzeroH (X : TopCat.{0}) [Nonempty X] : Nontrivial (H R X 0) := by
  obtain ⟨v,q,hq⟩ := based R (𝟙 X)
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at hq
  exact ⟨⟨v,0,fun h => one_ne_zero (hq.symm.trans ((congrArg q h).trans (map_zero q)))⟩⟩

private lemma nonzeroTotal (X : TopCat.{0}) [Nonempty X] : Nontrivial (TotalH R X) := by
  let := nonzeroH R X
  apply Function.Surjective.nontrivial (f := component R ℕ (fun n => ↥(H R X n)) 0)
  exact fun v => ⟨lof R ℕ _ 0 v, DirectSum.component.lof_self _ _ _⟩

private lemma twoComponents (A : TopCat.{0}) (h : Nontrivial (ZerothHomotopy A)) :
    ∃ m : H R A 0 →ₗ[R] R × R, Function.Surjective m := by
  classical
  obtain ⟨a,b,hab⟩ := h.exists_pair_ne
  let V := fun _ : ZerothHomotopy A => ModuleCat.of R R
  let e := (A.singularHomology₀Iso (ModuleCat.of R R)).toLinearEquiv
  let p : ∀ t, V t ⟶ ModuleCat.of R (R × R) := fun t =>
    ModuleCat.ofHom (if t = a then LinearMap.inl R R R else LinearMap.inr R R R)
  let P := Limits.Sigma.desc p
  have hp (t) (x : R) : P.hom ((Limits.Sigma.ι V t).hom x) = (p t).hom x := by
    have h := congrArg ModuleCat.Hom.hom (Limits.Sigma.ι_desc p t)
    rw [ModuleCat.hom_comp] at h
    exact LinearMap.congr_fun h x
  refine ⟨P.hom.comp e.toLinearMap, ?_⟩
  rintro ⟨x,y⟩
  refine ⟨e.symm ((Limits.Sigma.ι V a).hom x + (Limits.Sigma.ι V b).hom y), ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, map_add, hp, hp]
  simp [p, Ne.symm hab]
  exact Prod.ext (add_zero x) (zero_add y)

private lemma cyclic (g : R →ₗ[R] R × R) : ¬ Function.Surjective g := by
  intro h
  obtain ⟨x,hx⟩ := h (1,0)
  obtain ⟨y,hy⟩ := h (0,1)
  have eq : x • g y = y • g x := by
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hx,hy] at eq
  have h0 : x = 0 := by simpa using congrArg Prod.snd eq
  rw [h0,map_zero] at hx
  exact zero_ne_one (congrArg Prod.fst hx : (0 : R) = 1)

theorem OMA.solution : type_of% @OMA.S_mo_363595_c2.main := by
  intro R _ _ A X _ _ i
  have hz := vanishes R i
  refine ⟨hz, ?_, ?_⟩
  · intro L₀ L₂ e₀ e₂
    have hA := nonzeroH R A
    have ht : Nontrivial (TotalH R L₀) := e₀.surjective.nontrivial
    have hu : Nonempty L₀ := by
      by_contra h
      have hh := not_nonempty_iff.mp h
      exact not_nontrivial_iff_subsingleton.mpr (emptyTotal R L₀) ht
    constructor
    intro φ
    have : Nonempty L₂ := hu.map φ
    obtain ⟨u,v,huv⟩ := (nonzeroTotal R L₂).exists_pair_ne
    exact huv (e₂.injective (Subsingleton.elim _ _))
  · intro h B L₀ L₁ j k e₀ e₁ d hd
    obtain ⟨m,hm⟩ := twoComponents R A h
    let t := ((hLine R X).symm.trans e₁.symm)
    let g := m.comp (e₀.toLinearMap.comp (d.comp t.toLinearMap))
    exact cyclic R g (hm.comp (e₀.surjective.comp (hd.comp t.surjective)))
