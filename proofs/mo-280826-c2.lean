import OMAStatements.S_mo_280826_c2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_280826_c2

open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_280826_c2.main := by
  classical
  intro G X _ _ _ _ transit faith large
  have key (p : ℕ) (hp : p.Prime) (hG : p ∣ Fintype.card G) :
      p ∣ Fintype.card X := by
    obtain ⟨P, hn, ⟨g, hg, hne⟩, k, hk⟩ := large p hp hG
    have nontriv (x : X) : Fintype.card (orbit P x) ≠ 1 := by
      intro hc
      obtain ⟨z, hz⟩ := Fintype.card_eq_one_iff.mp hc
      have fx (u : G) (hu : u ∈ P) : u • x = x := by
        have h₁ := hz ⟨u • x, ⟨⟨u,hu⟩,rfl⟩⟩
        have h₂ := hz ⟨x, mem_orbit_self x⟩
        exact congrArg Subtype.val (h₁.trans h₂.symm)
      apply hne
      apply faith
      intro y
      obtain ⟨a,rfl⟩ := transit x y
      have h := fx _ (hn.conj_mem g hg a⁻¹)
      simpa [mul_smul] using congrArg (fun t : X => a • t) h
    have div (x : X) : p ∣ Fintype.card (orbit P x) := by
      obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (nontriv x)
      have hpow : Fintype.card (orbit P x) ∣ p^k := by
        rw [← hk, Nat.card_eq_fintype_card]
        exact ⟨_, (card_orbit_mul_card_stabilizer_eq_card_group P x).symm⟩
      have hqp := hq.dvd_of_dvd_pow (dvd_trans hdiv hpow)
      have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      exact he ▸ hdiv
    let _ : Fintype (Quotient (orbitRel P X)) := Fintype.ofFinite _
    rw [Fintype.card_congr (selfEquivSigmaOrbits P X), Fintype.card_sigma]
    exact Finset.dvd_sum fun w _ => div w.out
  exact ⟨key, fun Good criterion p hp hX =>
    criterion p hp (fun hG => hX (key p hp hG))⟩
