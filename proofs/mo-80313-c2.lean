import OMAStatements.S_mo_80313_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Ring

open OMA.S_mo_80313_c2

private def decode (m : Index) : ℕ × ℕ × ℕ :=
  ((m.1 + 2*m.2.2 - m.2.1).toNat, m.2.1.toNat, m.2.2.toNat)

private theorem recover {m : Index} (h : regular m) : encode (decode m) = m := by
  rcases m with ⟨k,a,b⟩
  simp only [regular] at h
  simp only [decode, encode, Prod.mk.injEq]
  omega

private theorem expand (u : ℕ × ℕ × ℕ) (c : ℂ) :
    product u c = mono (encode u) c := by
  rcases u with ⟨a,b,d⟩
  simp only [product, mono, encode, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one, zero_add]
  congr 1
  ext <;> simp [nsmul_eq_mul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_80313_c2.main := by
  refine ⟨?_, expand, ?_⟩
  · intro m
    constructor
    · intro hm
      refine ⟨decode m, recover hm, ?_⟩
      rintro ⟨a,b,d⟩ rfl
      simp only [decode, encode, Prod.mk.injEq]
      omega
    · rintro ⟨⟨a,b,d⟩, rfl, _⟩
      simp only [regular, encode]
      omega
  · intro f hf
    refine ⟨decode, ?_⟩
    have h : ∀ m ∈ f.coeff.support, product (decode m) (f.coeff m) =
        mono m (f.coeff m) := by
      intro m hm
      rw [expand, recover (hf m hm)]
    rw [Finset.sum_congr rfl h]
    ext m
    simp [mono, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
      Finsupp.single_apply, Finsupp.mem_support_iff]
