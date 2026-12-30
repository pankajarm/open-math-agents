-- corrects: mo-485976
import Mathlib

/-!
# The reduced trace of semisimple group algebras

Source: https://mathoverflow.net/questions/485976
Credit: @pankajarm

Let G be a finite group and K a field such that the group algebra KG is semisimple, that is,
|G| is not zero in K. The source recalls the reduced trace trd : KG → K (Curtis and Reiner,
Methods of Representation Theory, vol. I, section 7), asks for a good description of it, and
then asks one definite question: what is the central unit ζ of KG with
trd(ab) = ⟨a, bζ⟩ for all a, b, where ⟨g, h⟩ = 1 if gh = 1 and 0 otherwise?

The answer stated here: ζ = ∑_g trd(g⁻¹) g, and in every splitting of the group algebra
ζ acts on a matrix block of size n as the scalar |G| / n. In the language of characters:
trd(g) = ∑_χ χ(g), the sum over the absolutely irreducible characters, and
ζ = ∑_χ (|G| / χ(1)) e_χ, where e_χ is the central primitive idempotent of χ. In particular
every χ(1) is not zero in K.

How the reduced trace is stated. For a field L over K the algebra L ⊗ KG is the group algebra LG.
A splitting is an isomorphism of L-algebras φ from LG to a finite product of matrix algebras
over L, and the reduced trace of a in KG is the sum of the traces of the blocks of φ(a). That
this value lies in K and does not depend on L and φ is a theorem of the book. `IsReducedTrace t`
says that the K-linear map t has this property for every L and φ, and the first part of the
theorem proves, for group algebras, that there is exactly one such t; so the second part is
about the reduced trace of the source and is not empty.

The form ⟨a, b⟩ is the coefficient of 1 in ab.

The second part says, for the reduced trace t:
* ζ has the coefficient t(g⁻¹) at g;
* ζ is central and a unit;
* t(ab) = ⟨a, bζ⟩ for all a, b, and ζ is the only element with this property;
* for every field L over K and every splitting φ of LG, a block of size n ≠ 0 has n ≠ 0 in L
  and the block of φ(ζ) is the scalar matrix |G| / n.

Earlier work: the page has no answer and no comment. The result is the standard computation of
the Schur elements of a group algebra: with respect to the form ⟨ , ⟩ the Schur element of χ is
|G| / χ(1) (for example Geck and Pfeiffer, Characters of Finite Coxeter Groups and
Iwahori-Hecke Algebras, chapter 7), together with the fact that the reduced trace of a split
semisimple algebra is the sum of the irreducible characters. No answer in terms of the group
elements alone is given: the coefficients ∑_χ χ(g⁻¹) of ζ are the row sums of the character
table.

Earlier edition by @AndrewG179: upstream batch PR 172997 (opened 2026-12-01, merged 2026-12-02;
its mo-485976 files did not land on main) has a Lean statement with proof that, for a splitting
and a K-linear map whose values are the sums of the block traces, writes that map through the
block traces of the group elements and gives a central unit ζ with t(ab) = ⟨a, bζ⟩ whose
coefficient at g is t(g⁻¹). That existence and those coefficients are theirs. What this edition
adds is the uniqueness of the reduced trace and of ζ, and the scalars |G| / n by which ζ acts on
the blocks (the Schur elements).

The former edition stated only Maschke's theorem (KG is semisimple), which is in Mathlib; it
was proved by @cdev9, @faddat and @xor2k.
-/

namespace OMA.S_mo_485976_c2

/-- `t` is the reduced trace of the group algebra `KG` over `K`: for every field `L` over `K`
and every isomorphism `φ` of `L`-algebras from `LG` to a product of matrix algebras over `L`,
the value `t a` is the sum of the traces of the blocks of `φ a`. -/
def IsReducedTrace (K G : Type) [Field K] [Group G]
    (t : MonoidAlgebra K G →ₗ[K] K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] (r : ℕ) (n : Fin r → ℕ)
    (φ : MonoidAlgebra L G ≃ₐ[L] ((i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L))
    (a : MonoidAlgebra K G),
    algebraMap K L (t a) =
      ∑ i, Matrix.trace (φ (MonoidAlgebra.mapRingHom G (algebraMap K L) a) i)

theorem main : ∀ (K G : Type) [Field K] [Group G] [Fintype G], (Fintype.card G : K) ≠ 0 →
    (∃! t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t) ∧
    ∀ t : MonoidAlgebra K G →ₗ[K] K, IsReducedTrace K G t →
      ∃ ζ : MonoidAlgebra K G,
        (∀ g : G, ζ.coeff g = t (MonoidAlgebra.single g⁻¹ 1)) ∧
        (∀ a : MonoidAlgebra K G, ζ * a = a * ζ) ∧
        IsUnit ζ ∧
        (∀ a b : MonoidAlgebra K G, t (a * b) = (a * (b * ζ)).coeff 1) ∧
        (∀ ζ' : MonoidAlgebra K G,
          (∀ a b : MonoidAlgebra K G, t (a * b) = (a * (b * ζ')).coeff 1) → ζ' = ζ) ∧
        ∀ (L : Type) [Field L] [Algebra K L] (r : ℕ) (n : Fin r → ℕ)
          (φ : MonoidAlgebra L G ≃ₐ[L] ((i : Fin r) → Matrix (Fin (n i)) (Fin (n i)) L))
          (i : Fin r), n i ≠ 0 →
          (n i : L) ≠ 0 ∧
          φ (MonoidAlgebra.mapRingHom G (algebraMap K L) ζ) i =
            ((Fintype.card G : L) / (n i : L)) • (1 : Matrix (Fin (n i)) (Fin (n i)) L) := by
  sorry

end OMA.S_mo_485976_c2
