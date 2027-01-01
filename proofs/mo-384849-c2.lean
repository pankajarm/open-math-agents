import OMAStatements.S_mo_384849_c2
import Mathlib

open OMA.S_mo_384849_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_384849_c2.main := by
  intro S hS N
  let a : S → ℕ := fun p => p.1
  have hpr : ∀ p : S, (a p).Prime := fun p => (hS p.1 p.2).1
  have hcop : Pairwise (Function.onFun Nat.Coprime a) := fun p p' h =>
    (Nat.coprime_primes (hpr p) (hpr p')).2 fun e => h (Subtype.ext e)
  have hne : ∀ p : S, ∃ c : ZMod (a p), ¬ IsSquare c := fun p => by
    haveI : Fact (a p).Prime := ⟨hpr p⟩
    refine FiniteField.exists_nonsquare ?_
    rw [ZMod.ringChar_zmod_n]; exact (hS p.1 p.2).2
  choose c hc using hne
  let e := ZMod.prodEquivPi a hcop
  let x : ZMod (∏ p, a p) := e.symm fun p => -c p
  haveI : NeZero (∏ p, a p) := ⟨Finset.prod_ne_zero_iff.2 fun p _ => (hpr p).ne_zero⟩
  have hx : IsUnit x := by
    refine (isUnit_map_iff e x).1 ?_
    rw [RingEquiv.apply_symm_apply, Pi.isUnit_iff]
    intro p
    haveI : Fact (a p).Prime := ⟨hpr p⟩
    refine isUnit_iff_ne_zero.2 fun h0 => hc p ?_
    rw [neg_eq_zero] at h0
    rw [h0]; exact ⟨0, by simp⟩
  obtain ⟨q, hqN, hq, hqx⟩ := Nat.forall_exists_prime_gt_and_eq_mod hx N
  refine ⟨q, hqN, hq, fun p hp => ?_⟩
  haveI : Fact p.Prime := ⟨(hS p hp).1⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
  have h1 := ZMod.prodEquivPi_apply a hcop x ⟨p, hp⟩
  have h2 : e x ⟨p, hp⟩ = -c ⟨p, hp⟩ := by
    show e (e.symm _) _ = _
    rw [RingEquiv.apply_symm_apply]
  change e x ⟨p, hp⟩ = _ at h1
  rw [h2, ← hqx, map_natCast] at h1
  push_cast
  have h3 : ((q : ℕ) : ZMod p) = -c ⟨p, hp⟩ := h1.symm
  rw [h3, neg_neg]
  exact hc ⟨p, hp⟩
