import OMAStatements.S_mo_458697
import Mathlib

theorem OMA.W294.ctbl (n : ℕ) : Countable (MvPolynomial (Fin n) ℤ) :=
  Function.Injective.countable (f := fun p : MvPolynomial (Fin n) ℤ => AddMonoidAlgebra.coeff p)
    (fun _ _ h => congrArg AddMonoidAlgebra.ofCoeff h)

theorem OMA.W294.sub (P : Type) [CommRing P] [Algebra.FiniteType ℤ P] (φ : ℝ →+* P) :
    Subsingleton P := by
  by_contra hP
  rw [not_subsingleton_iff_nontrivial] at hP
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℤ P)
  have := OMA.W294.ctbl n
  have : Countable P := hf.countable
  have : Countable ℝ := (RingHom.injective φ).countable
  exact Cardinal.not_countable_real Set.countable_univ

open CategoryTheory Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458697.main) := by
  rintro ⟨-, hfaith⟩
  let f : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℝ :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom ℝ) 0)
  let g : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℝ :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom ℝ) 1)
  have h : OMA.S_mo_458697.F.map f.op = OMA.S_mo_458697.F.map g.op := by
    ext P φ
    have hs : Subsingleton (OMA.S_mo_458697.ι.obj P) := by
      have hp : Algebra.FinitePresentation ℤ (OMA.S_mo_458697.ι.obj P) := P.property
      have : Algebra.FiniteType ℤ (OMA.S_mo_458697.ι.obj P) := inferInstance
      exact OMA.W294.sub _ φ.hom
    dsimp [OMA.S_mo_458697.F]
    ext x
    all_goals exact Subsingleton.elim _ _
  have h2 := hfaith.map_injective h
  have h2' : f = g := Quiver.Hom.op_inj h2
  have h3 := congrArg (fun k : CommRingCat.of (Polynomial ℤ) ⟶ CommRingCat.of ℝ => k.hom Polynomial.X) h2'
  simp [f, g] at h3
