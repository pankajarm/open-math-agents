import OMAStatements.S_mo_75941_c2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.Units.Equiv

open OMA.S_mo_75941_c2

namespace RowTest75941

private theorem finiteRoots (n : ℕ) (hn : 0 < n) (a : ℂˣ) :
    {z : ℂˣ | z ^ n = a}.Finite := by
  classical
  have h : Function.Injective (fun u : ℂˣ => (u : ℂ)) := fun _ _ e => Units.ext e
  apply ((Polynomial.nthRootsFinset n (a : ℂ)).finite_toSet.preimage h.injOn).subset
  intro z hz
  change (z : ℂ) ∈ Polynomial.nthRootsFinset n (a : ℂ)
  rw [Polynomial.mem_nthRootsFinset hn, ← Units.val_pow_eq_pow_val]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) hz

private theorem row {Q : Type} [Group Q] [Fintype Q] (r : Q → Q → ℂˣ)
    (b : Q → ℂˣ) (hb : witnesses r b) : b ∈ candidates r := by
  intro x
  have hperm : (∏ y, b (x * y)) = ∏ y, b y :=
    Equiv.prod_comp (Equiv.mulLeft x) b
  simp_rw [hb x]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hperm,
    mul_div_cancel_right, Finset.prod_const, Finset.card_univ]

end RowTest75941

open RowTest75941

theorem OMA.solution : type_of% @OMA.S_mo_75941_c2.main := by
  intro Q _ _ α γ r
  refine ⟨?_, row r, ?_⟩
  · exact Set.Finite.pi' (t := fun x : Q => {z : ℂˣ | z ^ Fintype.card Q = ∏ y, r x y})
      (fun _ => finiteRoots _ Fintype.card_pos _)
  · constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, row r b hb, fun x y => eq_div_iff_mul_eq'.mp (hb x y)⟩
    · rintro ⟨b, _, hb⟩
      exact ⟨b, fun x y => eq_div_iff_mul_eq'.mpr (hb x y)⟩

