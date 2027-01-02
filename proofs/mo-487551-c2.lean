import OMAStatements.S_mo_487551_c2
import Mathlib

namespace TraceApprox487551

open Finset

lemma key (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hd : (Module.finrank K L : K) ≠ 0) (x : L) :
    (Module.finrank K L : L) *
        (x - algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x)) =
      ∑ σ : L ≃ₐ[K] L, (x - σ x) := by
  have hdL : (Module.finrank K L : L) ≠ 0 := by
    have := (map_ne_zero (algebraMap K L)).2 hd
    simpa using this
  have hcard : (Fintype.card (L ≃ₐ[K] L) : L) = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  rw [map_mul, trace_eq_sum_automorphisms, map_inv₀, map_natCast, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, hcard]
  field_simp

end TraceApprox487551

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_487551_c2.main := by
  intro K L _ _ _ _ _ v hv hd x
  have hk := TraceApprox487551.key K L hd x
  refine ⟨hk, fun ε hε => ?_⟩
  rw [mul_comm, ← map_mul, hk]
  have hne : (univ : Finset (L ≃ₐ[K] L)).Nonempty := univ_nonempty
  refine (IsNonarchimedean.apply_sum_le_sup hv hne).trans ?_
  exact Finset.sup'_le _ _ (fun σ _ => hε σ)
