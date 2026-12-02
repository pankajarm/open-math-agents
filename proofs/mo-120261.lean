import OMAStatements.S_mo_120261
import Mathlib

universe w

namespace OMA.P120261
open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_120261

lemma charpoly_conj {R : Type*} [CommRing R] {r : ℕ} (g : (Matrix (Fin r) (Fin r) R)ˣ)
    (N : Matrix (Fin r) (Fin r) R) : (g.val * N * (g⁻¹).val).charpoly = N.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

lemma coeff_charpoly_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) R) (m : ℕ) (hm : r < m) : N.charpoly.coeff m = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Matrix.charpoly_natDegree_eq_dim]
    simpa using hm

lemma res_comp {X : Scheme.{w}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (s : Γ(X, U)) :
    res h2 (res h1 s) = res (h2.trans h1) s := by
  simp only [res]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma part1 (X : Scheme.{w}) (r : ℕ) (E : LocalEndo X r) :
    ∃! P : Polynomial Γ(X, ⊤), ∀ i, P.map (res (le_top : E.U i ≤ ⊤)) = (E.A i).charpoly := by
  have hcomp : ∀ m, TopCat.Presheaf.IsCompatible X.sheaf.obj E.U
      (fun i => (E.A i).charpoly.coeff m) := by
    intro m i j
    have h := congrArg (fun M => M.charpoly.coeff m) (E.compat i j)
    simp only [charpoly_conj, Matrix.charpoly_map, Polynomial.coeff_map] at h
    exact h.symm
  have hglue : ∀ m, ∃ s : Γ(X, ⊤), ∀ i, res (le_top : E.U i ≤ ⊤) s = (E.A i).charpoly.coeff m :=
    fun m => (TopCat.Sheaf.existsUnique_gluing' X.sheaf E.U ⊤ (fun i => homOfLE le_top)
      E.covers.ge _ (hcomp m)).exists
  have hsep : ∀ s t : Γ(X, ⊤), (∀ i, res (le_top : E.U i ≤ ⊤) s = res (le_top : E.U i ≤ ⊤) t) →
      s = t :=
    fun s t h => TopCat.Sheaf.eq_of_locally_eq' X.sheaf E.U ⊤ (fun i => homOfLE le_top)
      E.covers.ge s t h
  choose s hs using hglue
  refine ⟨∑ m ∈ Finset.range (r + 1), Polynomial.monomial m (s m), ?_, ?_⟩
  · intro i
    ext m
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m < r + 1
    · rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb)
        (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl, hs]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by
        rintro rfl; exact hm (Finset.mem_range.mp hb))), map_zero,
        coeff_charpoly_eq_zero _ _ (by omega)]
  · intro Q hQ
    ext m
    apply hsep
    intro i
    have h1 := congrArg (fun P => P.coeff m) (hQ i)
    simp only [Polynomial.coeff_map] at h1
    rw [h1]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hm : m < r + 1
    · rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb)
        (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl, hs]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by
        rintro rfl; exact hm (Finset.mem_range.mp hb))), map_zero,
        coeff_charpoly_eq_zero _ _ (by omega)]

end OMA.P120261

open OMA.P120261 AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_120261 in
theorem OMA.solution : type_of% @OMA.S_mo_120261.main := by
  refine ⟨part1, ?_⟩
  intro k _ _ X _ π _ r E
  obtain ⟨P, hP, -⟩ := part1 X r E
  let F := (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ π.appTop
  have hint : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (AlgebraicGeometry.Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact AlgebraicGeometry.isIntegral_appTop_of_universallyClosed π
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral F.hom hint
  obtain ⟨p, hp⟩ := Polynomial.map_surjective F.hom hbij.2 P
  refine ⟨p, fun i => ?_⟩
  rw [← hP i, ← hp, Polynomial.map_map]
  rfl

