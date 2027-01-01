import OMAStatements.S_mo_211000_c2
import Mathlib

namespace PerfectTwoMod

open Equiv

private noncomputable def sgn (G : Type) [Group G] [Fintype G] [DecidableEq G] : G →* ℤˣ :=
  Perm.sign.comp (MulAction.toPermHom G G)

private lemma sgn_sq (G : Type) [Group G] [Fintype G] [DecidableEq G] (g : G) :
    sgn G g = 1 ∨ sgn G g = -1 := Int.units_eq_one_or _

private lemma sgn_invol (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (h4 : Fintype.card G % 4 = 2) (t : G) (ht : orderOf t = 2) : sgn G t = -1 := by
  have hsq : (MulAction.toPerm t : Perm G) ^ 2 = 1 := by
    change (MulAction.toPermHom G G t) ^ 2 = 1
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hfix : Fintype.card (Function.fixedPoints (MulAction.toPerm t : Perm G)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨g, hg⟩ => ?_⟩
    have h1 : t * g = g := hg
    have : t = 1 := by simpa using h1
    rw [this, orderOf_one] at ht
    exact absurd ht (by norm_num)
  change Perm.sign (MulAction.toPerm t) = -1
  rw [Perm.sign_of_pow_two_eq_one hsq, hfix, Nat.sub_zero]
  have hodd : Odd (Fintype.card G / 2) := by
    rw [Nat.odd_iff]; omega
  exact hodd.neg_one_pow

end PerfectTwoMod

open PerfectTwoMod in
theorem OMA.solution : type_of% @OMA.S_mo_211000_c2.main := by
  intro G _ _ h4
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have h4' : Fintype.card G % 4 = 2 := by rwa [← Nat.card_eq_fintype_card]
  have h2 : 2 ∣ Fintype.card G := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hs := sgn_invol G h4' t ht
  let χ : G →* ℂˣ := (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp (sgn G)
  have hval : ∀ g, (χ g : ℂ) = ((sgn G g : ℤ) : ℂ) := fun g => rfl
  refine ⟨⟨χ, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg (fun f : G →* ℂˣ => ((f t : ℂˣ) : ℂ)) h
    simp only [MonoidHom.one_apply, Units.val_one] at this
    rw [hval, hs] at this
    norm_num at this
  · intro g
    rcases sgn_sq G g with h | h <;> simp [hval, h]
  · intro htop
    have hk := Abelianization.commutator_subset_ker (sgn G)
    rw [htop] at hk
    have : t ∈ (sgn G).ker := hk (Subgroup.mem_top t)
    rw [MonoidHom.mem_ker, hs] at this
    exact absurd this (by decide)
