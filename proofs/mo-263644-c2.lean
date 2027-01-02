import OMAStatements.S_mo_263644_c2
import Mathlib

namespace P4G
open Polynomial

theorem le_of_X_pow_dvd {k : Type} [Field k] {e n : ℕ} (h : (X : k[X]) ^ e ∣ X ^ n) : e ≤ n := by
  by_contra hc
  push Not at hc
  have := (X_pow_dvd_iff.1 h) n hc
  simp at this

theorem decomp (k : Type) [Field k] (n : ℕ) (M : Type) [AddCommGroup M] [Module k[X] M]
    (hf : Module.Finite k[X] M) (hM : ∀ m : M, (X ^ n : k[X]) • m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, e i ≤ n) ∧
      Nonempty (M ≃ₗ[k[X]] DirectSum ι (fun i => k[X] ⧸ Ideal.span {(X : k[X]) ^ e i})) := by
  classical
  have htors : Module.IsTorsion k[X] M := by
    intro m
    exact ⟨⟨X ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero)⟩, hM m⟩
  obtain ⟨ι, fι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hdvd : ∀ i, p i ^ e i ∣ X ^ n := by
    intro i
    have h0 := hM (φ.symm (DirectSum.lof k[X] ι (fun i => k[X] ⧸ k[X] ∙ p i ^ e i) i (Submodule.Quotient.mk 1)))
    rw [← map_smul, LinearEquiv.map_eq_zero_iff, ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      mul_one] at h0
    have h1 : Submodule.Quotient.mk (p := k[X] ∙ p i ^ e i) (X ^ n : k[X]) = 0 := by
      have := congrArg (fun x => x i) h0
      simpa [DirectSum.lof_eq_of] using this
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [← hc, smul_eq_mul, mul_comm]⟩
  have hspan : ∀ i, (k[X] ∙ p i ^ e i) = Ideal.span {(X : k[X]) ^ e i} := by
    intro i
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · simp [h]
    · have hpX : p i ∣ X := by
        have : p i ∣ X ^ n := (dvd_pow_self _ h.ne').trans (hdvd i)
        exact (hp i).prime.dvd_of_dvd_pow this
      have ha : Associated (p i) X := (hp i).associated_of_dvd irreducible_X hpX
      exact Ideal.span_singleton_eq_span_singleton.2 (ha.pow_pow)
  refine ⟨ι, fι, e, fun i => ?_, ⟨φ.trans (DFinsupp.mapRange.linearEquiv fun i =>
    Submodule.quotEquivOfEq _ _ (hspan i))⟩⟩
  have : (X : k[X]) ^ e i ∣ X ^ n := by
    rw [← Ideal.span_singleton_le_span_singleton, ← hspan i]
    exact (Ideal.span_singleton_le_span_singleton.2 (hdvd i))
  exact le_of_X_pow_dvd this

end P4G

theorem OMA.solution : type_of% @OMA.S_mo_263644_c2.main := P4G.decomp
