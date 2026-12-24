import OMAStatements.S_mo_323959

namespace OMA.S_mo_323959.Sol3

def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
    (fun p => (p.1+1)*(p.2.1+1)*(p.2.2+1) ≤ n)

def L (n : ℕ) : Finset (Finset (ℕ × ℕ × ℕ)) :=
  ((T n).powersetCard n).filter (fun U => ∀ p ∈ U, ∀ q ∈ T n,
    (q.1 ≤ p.1 ∧ q.2.1 ≤ p.2.1 ∧ q.2.2 ≤ p.2.2) → q ∈ U)

theorem box_le (n : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (hS : IsLowerSet (S : Set (ℕ × ℕ × ℕ)))
    (hc : S.card = n) (p : ℕ × ℕ × ℕ) (hp : p ∈ S) : p ∈ T n := by
  obtain ⟨a, b, c⟩ := p
  have hsub : Finset.range (a+1) ×ˢ Finset.range (b+1) ×ˢ Finset.range (c+1) ⊆ S := by
    intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    have hle : q ≤ (a, b, c) := ⟨by simp; omega, by simp; omega, by simp; omega⟩
    exact hS hle hp
  have := Finset.card_le_card hsub
  simp only [Finset.card_product, Finset.card_range] at this
  rw [hc] at this
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [mul_assoc]; exact this⟩
  · have h1 : a + 1 ≤ (a+1)*((b+1)*(c+1)) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · have h1 : b + 1 ≤ (a+1)*((b+1)*(c+1)) := by
      calc b + 1 ≤ (b+1)*(c+1) := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · have h1 : c + 1 ≤ (a+1)*((b+1)*(c+1)) := by
      calc c + 1 ≤ (b+1)*(c+1) := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    omega

theorem T_lower (n : ℕ) (p q : ℕ × ℕ × ℕ) (hp : p ∈ T n) (hq : q ≤ p) : q ∈ T n := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨x, y, z⟩ := q
  obtain ⟨h1, h2, h3⟩ := hq
  simp only at h1 h2 h3
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  refine ⟨⟨by omega, by omega, by omega⟩, le_trans ?_ hp.2⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem card_eq (n : ℕ) :
    Nat.card {S : Finset (ℕ × ℕ × ℕ) // IsLowerSet (S : Set (ℕ × ℕ × ℕ)) ∧ S.card = n} =
      (L n).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact
    { toFun := fun S => ⟨S.1, by
        obtain ⟨S, hS, hc⟩ := S
        simp only [L, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun p hp => box_le n S hS hc p hp, hc⟩, fun p hp q _ hq => ?_⟩
        exact hS (show q ≤ p from ⟨hq.1, hq.2.1, hq.2.2⟩) hp⟩
      invFun := fun U => ⟨U.1, by
        obtain ⟨U, hU⟩ := U
        simp only [L, Finset.mem_filter, Finset.mem_powersetCard] at hU
        refine ⟨fun p q hqp hp => ?_, hU.1.2⟩
        have hpT := hU.1.1 hp
        exact hU.2 p hp q (T_lower n p q hpT hqp) ⟨hqp.1, hqp.2.1, hqp.2.2⟩⟩
      left_inv := fun S => rfl
      right_inv := fun U => rfl }

end OMA.S_mo_323959.Sol3

open OMA.S_mo_323959.Sol3 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_323959.main := by
  intro n hn
  rw [card_eq]
  interval_cases n
  · exact (by decide +kernel : (L 0).card = 1)
  · exact (by decide +kernel : (L 1).card = 1)
  · exact (by decide +kernel : (L 2).card = 3)
  · exact (by decide +kernel : (L 3).card = 6)
  · exact (by decide +kernel : (L 4).card = 13)
  · exact (by decide +kernel : (L 5).card = 24)
