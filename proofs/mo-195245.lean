import OMAStatements.S_mo_195245

open OMA.S_mo_195245

namespace OMA.P_mo_195245

private def witnessMonoid : OrientedManifoldMonoid (Fin 4) where
  csum x y := if x = 0 then y else if y = 0 then x else 3
  sphere := 0
  rev x := match x with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 3
  csum_assoc := by decide
  csum_comm := by decide
  sphere_csum := by decide
  rev_rev := by decide
  rev_sphere := by decide
  rev_csum := by decide

private lemma lens_iff (p : ℕ) (q : ℤ) (hp : 3 ≤ p) (hgcd : Nat.gcd p q.natAbs = 1) :
    LensOrientedEquiv p q (-q) ↔ (q * q + 1) % (p : ℤ) = 0 := by
  simp only [LensOrientedEquiv, Int.sub_neg]
  have hneg : (q * -q - 1) % (p : ℤ) = 0 ↔ (q * q + 1) % (p : ℤ) = 0 := by
    have h1 : q * -q - 1 = -(q * q + 1) := by
      rw [Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [h1, ← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero, Int.dvd_neg]
  rw [hneg]
  constructor
  · rintro (h2q | h)
    · exfalso
      have hdvd : (p : ℤ) ∣ 2 * q := by
        have : (2 * q) % (p : ℤ) = 0 := by
          have h2 : 2 * q = q + q := by omega
          rw [h2]; exact h2q
        exact Int.dvd_of_emod_eq_zero this
      have hdvd_nat : p ∣ 2 * q.natAbs := by
        have hnat : ((p : ℤ)).natAbs ∣ (2 * q).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa [Int.natAbs_mul] using hnat
      have hp2 : p ∣ 2 := by
        exact (Nat.Coprime.dvd_of_dvd_mul_right hgcd hdvd_nat)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
    · exact h
  · exact Or.inr

end OMA.P_mo_195245

theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S O M N
    exact ⟨Or.inr (O.rev_csum M N).symm,
           Or.inr (by rw [O.rev_csum, O.rev_rev])⟩
  · intro S O sig hadd hrev
    refine ⟨fun M hM hch => ?_, fun M N hM hN heq => ?_⟩
    · have h1 := congrArg sig hch
      rw [hrev] at h1
      omega
    · rcases heq with h1 | h1
      · have h2 := congrArg sig h1
        rw [hadd, hadd, hrev] at h2
        omega
      · have h2 := congrArg sig h1
        rw [hadd, hrev, hadd, hrev] at h2
        omega
  · intro S O hcancel M N hM hN heq
    rcases heq with h1 | h1
    · exact hN (hcancel M N (O.rev N) h1).symm
    · rw [O.rev_csum, O.rev_rev, O.csum_comm M N, O.csum_comm (O.rev M) N] at h1
      exact hM (hcancel N M (O.rev M) h1).symm
  · refine ⟨Fin 4, OMA.P_mo_195245.witnessMonoid, 1, 1,
      show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, Or.inl (by decide)⟩
  · refine ⟨OMA.P_mo_195245.lens_iff, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [LensOrientedEquiv]
