import OMAStatements.S_mo_391170_c2
import Mathlib

namespace P391170
open OMA.S_mo_391170_c2

theorem flt {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (a b : ℚ) (h : (a : ℂ) ^ n + (b : ℂ) ^ n = 1) : a = 0 ∨ b = 0 := by
  have h1 : a ^ n + b ^ n = 1 ^ n := by
    rw [one_pow]; exact_mod_cast h
  by_contra hc
  rw [not_or] at hc
  have hF : FermatLastTheoremFor n := FermatLastTheoremWith.mono h4 fermatLastTheoremFour
  exact fermatLastTheoremFor_iff_rat.1 hF a b 1 hc.1 hc.2 one_ne_zero h1

theorem finite_roots {n : ℕ} (hn : 0 < n) : {x : ℂ | x ^ n = 1}.Finite := by
  refine (Polynomial.nthRoots n (1:ℂ)).toFinset.finite_toSet.subset fun x hx => ?_
  simpa [Polynomial.mem_nthRoots hn] using hx

theorem fin {n k : ℕ} (hn : 0 < n) : (fermatProduct n k ∩ exceptional k).Finite := by
  have h1 : ({0} ∪ {x : ℂ | x ^ n = 1}).Finite := (Set.finite_singleton 0).union (finite_roots hn)
  refine (Set.Finite.pi' (fun _ : Fin k => h1.prod h1)).subset ?_
  rintro p ⟨hp, he⟩ i
  have h2 := hp i
  rcases mul_eq_zero.1 (he i) with h | h
  · rw [h, zero_pow hn.ne', zero_add] at h2
    exact ⟨Or.inl h, Or.inr h2⟩
  · rw [h, zero_pow hn.ne', add_zero] at h2
    exact ⟨Or.inr h2, Or.inl h⟩

theorem proper {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : ¬ fermatProduct n k ⊆ exceptional k := by
  intro h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (1/2 : ℂ) hn
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hx; norm_num at hx
  have h1 := h (show (fun _ : Fin k => (x, x)) ∈ fermatProduct n k from fun i => by
    simp only [hx]; norm_num) ⟨0, hk⟩
  exact mul_ne_zero h0 h0 h1

end P391170

theorem OMA.solution : type_of% @OMA.S_mo_391170_c2.main := by
  refine ⟨fun n k h4 hn hk => ⟨fun p hp hr i => ?_, P391170.fin hn, P391170.proper hn hk⟩, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hr i
    have h := hp i
    rw [hab] at h ⊢
    rcases P391170.flt h4 hn a b h with h | h <;> simp [h]
  · intro n σ S P Q h4 hn hV q hq
    have h := hV _ hq
    have e : ∀ R : MvPolynomial σ ℚ, MvPolynomial.aeval (fun i => (q i : ℂ)) R = ((MvPolynomial.eval q R : ℚ) : ℂ) := by
      intro R
      exact (MvPolynomial.aeval_algebraMap_apply ℂ q R).trans (by simp [MvPolynomial.aeval_eq_eval])
    rw [e, e] at h
    rw [e, map_mul]
    rcases P391170.flt h4 hn _ _ h with h | h <;> simp [h]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : ℂ) two_pos
    refine ⟨s, hs, fun _ => ?_, fun h => ?_⟩
    · show ((1 + s) / 2) ^ 4 + ((1 - s) / 2) ^ 4 = 1
      linear_combination (1/8 * s^2 - 1/8) * hs
    · have h1 : (1 + s) / 2 * ((1 - s) / 2) = 0 := h 0
      have h2 : (1 + s) / 2 * ((1 - s) / 2) = 2 := by linear_combination (-1/4) * hs
      rw [h2] at h1; norm_num at h1
