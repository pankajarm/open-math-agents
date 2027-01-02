import OMAStatements.S_mo_271562_c2
import Mathlib.Algebra.Polynomial.RingDivision

open OMA.S_mo_271562_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_271562_c2.main := by
  intro K E _ _ m τ hm h1 hadd hinj
  have nz {u : K} (h : u^m = 1) : u ≠ 0 := by
    intro e
    rw [e, zero_pow hm.ne'] at h
    exact zero_ne_one h
  have eqv : Equivalence (orbit m τ) := by
    constructor
    · exact fun p => ⟨1, one_pow _, by simp, by simp [h1]⟩
    · rintro p q ⟨u, hu, hz, ha⟩
      have hi : (u⁻¹)^m = 1 := by rw [inv_pow, hu, inv_one]
      refine ⟨u⁻¹, hi, by rw [hz, inv_mul_cancel_left₀ (nz hu)], ?_⟩
      rw [ha, add_assoc, ← hadd _ _ hu hi, mul_inv_cancel₀ (nz hu), h1, add_zero]
    · rintro p q s ⟨u, hu, hz, ha⟩ ⟨v, hv, hw, hb⟩
      exact ⟨u*v, by rw [mul_pow, hu, hv, one_mul],
        by rw [hw, hz, mul_comm u v, mul_assoc],
        by rw [hb, ha, add_assoc, hadd _ _ hu hv]⟩
  let s : Setoid (K × E) := ⟨_, eqv⟩
  let π : Quotient s → K := Quotient.lift (fun p => p.1^m) (by
    rintro p q ⟨u, hu, hz, _⟩
    rw [hz, mul_pow, hu, one_mul])
  refine ⟨?_, ?_, s, π, rfl, fun z a => rfl, ?_, ?_, ?_⟩
  · intro u z a hu e
    exact hinj _ hu (add_left_cancel ((congrArg Prod.snd e).trans (add_zero a).symm))
  · simpa using rootMultiplicity_X_sub_C_pow (0 : K) m
  · intro z hz q
    refine Quotient.inductionOn q ?_
    rintro ⟨w,b⟩ (hw : w^m = z^m)
    let u := w/z
    have hu : u^m = 1 := by
      dsimp [u]
      rw [div_pow, hw, div_self (pow_ne_zero _ hz)]
    refine ⟨b - τ u, Quotient.sound (show orbit m τ _ _ from
      ⟨u, hu, (div_mul_cancel₀ w hz).symm, (sub_add_cancel b _).symm⟩), ?_⟩
    intro a ha
    obtain ⟨v, _, hv, hb⟩ : orbit m τ (z,a) (w,b) := Quotient.exact ha
    have h : u = v := (div_eq_iff hz).mpr hv
    change b = a + τ v at hb
    rw [h, hb, add_sub_cancel_right]
  · intro q
    constructor
    · refine Quotient.inductionOn q ?_
      rintro ⟨z,a⟩ (hz : z^m = 0)
      exact ⟨a, by rw [eq_zero_of_pow_eq_zero hz]⟩
    · rintro ⟨a,rfl⟩
      exact zero_pow hm.ne'
  · intro a b
    rw [Quotient.eq]
    change orbit m τ (0,a) (0,b) ↔ _
    simp [orbit]
