import OMAStatements.S_arxiv_2309_02511_c2
import Mathlib

namespace WG01C

/-- A copy of R, to carry the Frobenius algebra structure. -/
def Fr (R : Type) : Type := R

instance (R : Type) [CommRing R] : CommRing (Fr R) := inferInstanceAs (CommRing R)

/-- R-algebra structure on the copy via Frobenius. -/
noncomputable def frAlg (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Algebra R (Fr R) :=
  (frobenius R p).toAlgebra

end WG01C

open WG01C

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_02511_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K _ S _ _ _ hinj
    have hk : LinearMap.ker (Algebra.linearMap K S) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact hinj
    obtain ⟨g, hg⟩ := (Algebra.linearMap K S).exists_leftInverse_of_injective hk
    refine ⟨g, fun r => ?_⟩
    have := LinearMap.congr_fun hg r
    simpa using this
  · intro R _ p _ _ hred hfin hspl
    letI alg : Algebra R (Fr R) := frAlg R p
    have hinj : Function.Injective (algebraMap R (Fr R)) := frobenius_inj R p
    have hfin' : Module.Finite R (Fr R) := hfin
    obtain ⟨φ, hφ⟩ := hspl (Fr R) hfin' hinj
    let ψ : R →+ R :=
      { toFun := fun x => φ (show Fr R from x)
        map_zero' := φ.map_zero
        map_add' := fun x y => φ.map_add (show Fr R from x) (show Fr R from y) }
    refine ⟨ψ, ?_, ?_⟩
    · intro r s
      have h1 : (show Fr R from r ^ p * s) = r • (show Fr R from s) := by
        rw [Algebra.smul_def]
        rfl
      change φ (show Fr R from r ^ p * s) = r * φ (show Fr R from s)
      rw [h1, φ.map_smul]
      rfl
    · change φ (show Fr R from 1) = 1
      have h2 : (show Fr R from 1) = algebraMap R (Fr R) 1 := (map_one _).symm
      rw [h2]
      exact hφ 1
