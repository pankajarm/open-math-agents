import OMAStatements.S_mo_456891_c2
import Mathlib

namespace OMAProof456891

/-- Reduction of the exponent pair modulo the two orders is injective below `N * M`. -/
private lemma crt_injOn {N M : ℕ} (hco : Nat.Coprime N M) (_hN : 0 < N) (_hM : 0 < M) :
    ∀ i ∈ Finset.range (N * M), ∀ j ∈ Finset.range (N * M),
      (fun n : ℕ => (n % N, n % M)) i = (fun n : ℕ => (n % N, n % M)) j → i = j := by
  intro i hi j hj hij
  simp only [Prod.mk.injEq] at hij
  have h1 : i ≡ j [MOD N] := hij.1
  have h2 : i ≡ j [MOD M] := hij.2
  have h : i ≡ j [MOD N * M] := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h1, h2⟩
  have hi' : i % (N * M) = i := Nat.mod_eq_of_lt (Finset.mem_range.1 hi)
  have hj' : j % (N * M) = j := Nat.mod_eq_of_lt (Finset.mem_range.1 hj)
  have := h
  unfold Nat.ModEq at this
  rw [hi', hj'] at this
  exact this

end OMAProof456891

theorem OMA.solution : type_of% @OMA.S_mo_456891_c2.main := by
  intro G _ _ a b f hcop
  have hN : 0 < orderOf a := orderOf_pos a
  have hM : 0 < orderOf b := orderOf_pos b
  refine ⟨(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime hcop, ?_⟩
  -- the summand of the cyclic sum, rewritten on the exponent grid
  have key : ∀ j : ℕ, (a * b) ^ j = a ^ (j % orderOf a) * b ^ (j % orderOf b) := by
    intro j
    rw [mul_pow, pow_mod_orderOf, pow_mod_orderOf]
  -- the grid is exactly the image of `range (N * M)` under reduction mod the two orders
  have hsub : (Finset.range (orderOf a * orderOf b)).image
      (fun n : ℕ => (n % orderOf a, n % orderOf b))
      ⊆ Finset.range (orderOf a) ×ˢ Finset.range (orderOf b) := by
    intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨n, -, rfl⟩ := hp
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hN, Nat.mod_lt _ hM⟩
  have hcard : ((Finset.range (orderOf a)) ×ˢ (Finset.range (orderOf b))).card
      ≤ ((Finset.range (orderOf a * orderOf b)).image
          (fun n : ℕ => (n % orderOf a, n % orderOf b))).card := by
    rw [Finset.card_image_of_injOn (fun i hi j hj h =>
      OMAProof456891.crt_injOn hcop hN hM i hi j hj h)]
    simp [Finset.card_product]
  have himg : (Finset.range (orderOf a * orderOf b)).image
      (fun n : ℕ => (n % orderOf a, n % orderOf b))
      = Finset.range (orderOf a) ×ˢ Finset.range (orderOf b) :=
    Finset.eq_of_subset_of_card_le hsub hcard
  calc (∑ k ∈ Finset.range (orderOf a), ∑ l ∈ Finset.range (orderOf b), f (a ^ k * b ^ l))
      = ∑ p ∈ Finset.range (orderOf a) ×ˢ Finset.range (orderOf b), f (a ^ p.1 * b ^ p.2) := by
        rw [Finset.sum_product]
    _ = ∑ p ∈ (Finset.range (orderOf a * orderOf b)).image
          (fun n : ℕ => (n % orderOf a, n % orderOf b)), f (a ^ p.1 * b ^ p.2) := by rw [himg]
    _ = ∑ j ∈ Finset.range (orderOf a * orderOf b),
          f (a ^ (j % orderOf a) * b ^ (j % orderOf b)) := by
        refine Finset.sum_image ?_
        intro i hi j hj h
        exact OMAProof456891.crt_injOn hcop hN hM i hi j hj h
    _ = ∑ j ∈ Finset.range (orderOf a * orderOf b), f ((a * b) ^ j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [key j]
