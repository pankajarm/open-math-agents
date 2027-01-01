import OMAStatements.S_mo_17211_c2
import Mathlib

namespace WittSpecC2

open OMA.S_mo_17211_c2

lemma teich_mem_iff (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (P : Ideal R) (x : R) :
    WittVector.teichmuller p x ∈ kappa p P ↔ x ∈ P := by
  unfold kappa
  rw [RingHom.mem_ker, WittVector.map_teichmuller]
  constructor
  · intro h
    have h0 := congrArg (fun w => WittVector.coeff w 0) h
    simp only [WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, WittVector.teichmuller_zero]

lemma kappa_mono (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (P Q : Ideal R) (h : P ≤ Q) :
    kappa p P ≤ kappa p Q := by
  intro w hw
  unfold kappa at hw ⊢
  rw [RingHom.mem_ker] at hw ⊢
  have hfac : Ideal.Quotient.mk Q = (Ideal.Quotient.factor h).comp (Ideal.Quotient.mk P) := by
    ext r; simp
  have hcomp : WittVector.map (p := p) ((Ideal.Quotient.factor h).comp (Ideal.Quotient.mk P)) w =
      WittVector.map (p := p) (Ideal.Quotient.factor h) (WittVector.map (p := p) (Ideal.Quotient.mk P) w) := by
    ext n; simp [WittVector.map_coeff]
  rw [hfac, hcomp, hw, map_zero]

lemma kappa_prime (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (P : Ideal R) (hP : P.IsPrime) : (kappa p P).IsPrime := by
  have : CharP (R ⧸ P) p := by
    refine CharP.quotient' p P ?_
    intro n hn
    by_contra hne
    have hdvd : ¬ p ∣ n := fun hd => hne ((CharP.cast_eq_zero_iff R p n).mpr hd)
    have hcop : Nat.Coprime p n :=
      (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hdvd
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (a * p + b * n : ℤ) = 1 := by
      refine ⟨Nat.gcdA p n, Nat.gcdB p n, ?_⟩
      have := Nat.gcd_eq_gcd_ab p n
      rw [hcop] at this; push_cast at this; linarith
    have h1 : ((a * p + b * n : ℤ) : R) ∈ P := by
      push_cast
      rw [CharP.cast_eq_zero R p, mul_zero, zero_add]
      exact P.mul_mem_left _ (by exact_mod_cast hn)
    rw [hab, Int.cast_one] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  unfold kappa
  exact RingHom.ker_isPrime _

end WittSpecC2

theorem OMA.solution : type_of% @OMA.S_mo_17211_c2.main := by
  intro p _ R _ _
  refine ⟨fun P hP => ⟨WittSpecC2.kappa_prime p P hP, WittSpecC2.teich_mem_iff p P⟩, ?_, ?_⟩
  · intro P Q _ _
    constructor
    · intro h x hx
      have := h ((WittSpecC2.teich_mem_iff p P x).mpr hx)
      exact (WittSpecC2.teich_mem_iff p Q x).mp this
    · exact WittSpecC2.kappa_mono p P Q
  · intro P Q _ _ h
    apply le_antisymm
    · intro x hx
      exact (WittSpecC2.teich_mem_iff p Q x).mp (h ▸ (WittSpecC2.teich_mem_iff p P x).mpr hx)
    · intro x hx
      exact (WittSpecC2.teich_mem_iff p P x).mp (h.symm ▸ (WittSpecC2.teich_mem_iff p Q x).mpr hx)
