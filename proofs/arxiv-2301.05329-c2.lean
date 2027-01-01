import OMAStatements.S_arxiv_2301_05329_c2
import Mathlib

namespace WF05Chars

/-- Counting elements of a given order in the finite cyclic group of `n`-th roots of unity. -/
theorem card_roots_order (n d : ℕ) [NeZero n] :
    Nat.card {ζ : rootsOfUnity n ℂ // orderOf ζ = d} = if d ∣ n then Nat.totient d else 0 := by
  classical
  letI : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite _
  have hcard : Fintype.card (rootsOfUnity n ℂ) = n := by
    rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
  split_ifs with hd
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (by rw [hcard]; exact hd)
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ζ => hd ?_⟩
    have h1 : orderOf ζ.1 ∣ Fintype.card (rootsOfUnity n ℂ) := orderOf_dvd_card
    rw [hcard, ζ.2] at h1
    exact h1

theorem primitive_of_ne_one (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p) (h : χ ≠ 1) :
    χ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hp).1 (DirichletCharacter.conductor_dvd_level χ) with h1 | h1
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).2 h1) h
  · exact h1

end WF05Chars

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_05329_c2.main := by
  intro p hp d
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · have hn : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have : NeZero (Fintype.card (ZMod p)ˣ) := ⟨Fintype.card_ne_zero⟩
    let e := MulChar.equiv_rootsOfUnity (ZMod p) ℂ
    have hequiv : {χ : DirichletCharacter ℂ p // orderOf χ = d} ≃
        {ζ : rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ // orderOf ζ = d} :=
      Equiv.subtypeEquiv e.toEquiv (fun χ => by
        change orderOf χ = d ↔ orderOf (e χ) = d
        rw [MulEquiv.orderOf_eq])
    rw [Nat.card_congr hequiv, WF05Chars.card_roots_order, hn]
  · intro hd χ hχ
    apply WF05Chars.primitive_of_ne_one p hp χ
    intro h1
    rw [h1, orderOf_one] at hχ
    omega
