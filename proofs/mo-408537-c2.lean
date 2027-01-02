import OMAStatements.S_mo_408537_c2
import Mathlib

namespace P408537
open OMA.S_mo_408537_c2 CategoryTheory
variable {G F : Type} [Group G] [MulAction G F]

lemma mk_smul {n : ℕ} (h : G) (g : Fin (n + 1) → G) (x : F) :
    borelMk (h • g) (h • x) = borelMk g x := Quotient.sound' ⟨h, rfl⟩

lemma mk_eq {n : ℕ} {g g' : Fin (n + 1) → G} {x x' : F} (h : borelMk g x = borelMk g' x') :
    ∃ a : G, a • g' = g ∧ a • x' = x := by
  obtain ⟨a, ha⟩ := Quotient.exact' h
  exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

def toB {n : ℕ} (z : (Fin n → G) × F) : Borel G F n := borelMk (Fin.partialProd z.1) z.2

lemma toB_bij (n : ℕ) : Function.Bijective (toB (G := G) (F := F) (n := n)) := by
  constructor
  · rintro ⟨g, x⟩ ⟨g', x'⟩ h
    obtain ⟨a, h1, h2⟩ := mk_eq h
    have h3 : a = 1 := by simpa using congrFun h1 0
    subst h3
    rw [one_smul] at h1 h2
    refine Prod.ext (funext fun i => ?_) h2.symm
    have e1 := Fin.partialProd_right_inv g i
    have e2 := Fin.partialProd_right_inv g' i
    simp only at h1
    rw [← h1] at e1
    exact e1.symm.trans e2
  · intro z
    induction z using Quotient.inductionOn' with
    | h z =>
      obtain ⟨g, x⟩ := z
      refine ⟨(fun i => (g i.castSucc)⁻¹ * g i.succ, (g 0)⁻¹ • x), ?_⟩
      have := mk_smul (g 0) (Fin.partialProd fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ) ((g 0)⁻¹ • x)
      rw [smul_inv_smul] at this
      refine this.symm.trans ?_
      have h2 : (g 0 • Fin.partialProd fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ) = g := by
        funext j
        induction j using Fin.induction with
        | zero => simp
        | succ i ih =>
          simp only [Pi.smul_apply, smul_eq_mul] at ih ⊢
          rw [Fin.partialProd_succ, ← mul_assoc, ih, mul_inv_cancel_left]
      rw [h2]; rfl

lemma face0 {n : ℕ} (g : Fin (n + 1) → G) (x : F) :
    borelMap (Fin.succAbove 0) (toB (g, x)) = toB (fun i => g i.succ, (g 0)⁻¹ • x) := by
  change borelMk _ _ = borelMk _ _
  rw [← mk_smul (g 0) (Fin.partialProd _), smul_inv_smul]
  congr 1
  funext i
  exact Fin.partialProd_succ' g i

lemma faceS {n : ℕ} (g : Fin (n + 1) → G) (x : F) (j : Fin (n + 1)) :
    borelMap (Fin.succAbove j.succ) (toB (g, x)) = toB (Fin.contractNth j (· * ·) g, x) := by
  change borelMk _ _ = borelMk _ _
  congr 1
  exact (Fin.partialProd_contractNth g j).symm

variable (k : Type) [CommRing k]

noncomputable def phi (n : ℕ) :
    ((Fin n → G) →₀ MonoidAlgebra k F) ≃ₗ[k] (Borel G F n →₀ k) :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv k)).trans
    ((Finsupp.curryLinearEquiv k).symm.trans
      (Finsupp.domLCongr (Equiv.ofBijective _ (toB_bij (G := G) (F := F) n))))

lemma phi_single (n : ℕ) (g : Fin n → G) (x : F) (r : k) :
    phi k n (Finsupp.single g (MonoidAlgebra.single x r)) = Finsupp.single (toB (g, x)) r := by
  simp [phi]


lemma objD_apply (Y : SimplicialObject (ModuleCat k)) (n : ℕ)
    (v : Y.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD Y n).hom v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (Y.δ i).hom v := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

lemma objD_single {n : ℕ} (z : Borel G F (n + 1)) (r : k) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj (borel G F)) n).hom
      (Finsupp.single z r : Borel G F (n + 1) →₀ k) =
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (borelMap (Fin.succAbove i) z) r :
      Borel G F n →₀ k) := by
  refine (objD_apply k _ n _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun q : Borel G F n →₀ k => (-1 : ℤ) ^ (i : ℕ) • q) Finsupp.mapDomain_single

lemma comm (n : ℕ) (g : Fin (n + 1) → G) (x : F) :
    (AlgebraicTopology.AlternatingFaceMapComplex.objD
      (((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj (borel G F)) n).hom
      (phi k (n + 1) (Finsupp.single g (MonoidAlgebra.single x 1))) =
    phi k n ((groupHomology.inhomogeneousChains.d (Rep.ofMulAction k G F) n).hom
      (Finsupp.single g (MonoidAlgebra.single x 1))) := by
  have e := groupHomology.inhomogeneousChains.d_single (A := Rep.ofMulAction k G F) n g
    (MonoidAlgebra.single x 1)
  refine Eq.trans ?_ (congrArg (phi k n) e).symm
  refine ((congrArg _ (phi_single k (n + 1) g x 1)).trans (objD_single k _ 1)).trans ?_
  rw [Fin.sum_univ_succ, map_add, map_sum]
  congr 1
  · rw [face0]
    have : (Rep.ofMulAction k G F).ρ (g 0)⁻¹ (MonoidAlgebra.single x 1) =
      MonoidAlgebra.single ((g 0)⁻¹ • x) 1 := Representation.ofMulAction_single _ _ _
    rw [this, phi_single]; simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [faceS, map_smul, phi_single, Fin.val_succ]
    rcases neg_one_pow_eq_or ℤ ((j : ℕ) + 1) with h | h
    · have h' : (-1 : k) ^ ((j : ℕ) + 1) = 1 := by
        have := congrArg (Int.cast : ℤ → k) h; simpa using this
      rw [h, h']; simp
    · have h' : (-1 : k) ^ ((j : ℕ) + 1) = -1 := by
        have := congrArg (Int.cast : ℤ → k) h; simpa using this
      rw [h, h']; simp

noncomputable def iso : groupHomology.inhomogeneousChains (Rep.ofMulAction k G F) ≅
    chains k (borel G F) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (phi (G := G) (F := F) k n).toModuleIso) (by
    rintro _ n rfl
    rw [groupHomology.inhomogeneousChains.d_def]
    have h : (chains k (borel G F)).d (n + 1) n = AlgebraicTopology.AlternatingFaceMapComplex.objD
      (((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj (borel G F)) n :=
      AlgebraicTopology.alternatingFaceMapComplex_obj_d _ _
    rw [h]
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun g => MonoidAlgebra.lhom_ext' fun x =>
      LinearMap.ext_ring ?_)
    exact comm k n g x)

theorem fin : ∀ (k G F : Type) [CommRing k] [Group G] [MulAction G F],
    (∀ (n : ℕ) (g : Fin (n + 1) → G) (e : Borel G F n), proj e = borelMk g PUnit.unit →
      ∃! x : F, e = borelMk g x) ∧
    Nonempty (chains k (borel G F) ≅ groupHomology.inhomogeneousChains (Rep.ofMulAction k G F)) ∧
    ∀ n : ℕ, Nonempty ((chains k (borel G F)).homology n ≅
      ((Rep.Tor k G n).obj (Rep.ofMulAction k G F)).obj (Rep.trivial k G k)) := by
  intro k G F _ _ _
  classical
  refine ⟨fun n g e he => ?_, ⟨(iso k).symm⟩, fun n =>
    ⟨(HomologicalComplex.homologyMapIso (iso k).symm n).trans (groupHomologyIsoTor _ n)⟩⟩
  induction e using Quotient.inductionOn' with
  | h z =>
    obtain ⟨g', x⟩ := z
    obtain ⟨a, h1, -⟩ := mk_eq (F := PUnit) (x := PUnit.unit) (x' := PUnit.unit) he
    refine ⟨a⁻¹ • x, ?_, fun y hy => ?_⟩
    · have := mk_smul a⁻¹ g' x
      have h1' : a • g = g' := h1
      rw [← h1', inv_smul_smul] at this
      subst h1'
      exact this.symm
    · obtain ⟨b, h2, h3⟩ := mk_eq hy
      have : a = b := by
        have h4 := (congrFun h1 0).trans (congrFun h2 0).symm
        simpa using h4
      rw [← h3, this, inv_smul_smul]
end P408537

theorem OMA.solution : type_of% @OMA.S_mo_408537_c2.main := P408537.fin
