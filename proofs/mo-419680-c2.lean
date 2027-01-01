import OMAStatements.S_mo_419680_c2
import Mathlib

open OMA.S_mo_419680_c2

namespace CircW3b

theorem ne0 (n : ℕ) (hn : 5 ≤ n) (c : ℕ) (hc1 : 1 ≤ c) (hc : c ≤ 4) :
    (c : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem cyc_adj (n : ℕ) (s : ZMod n) (hs : s ≠ 0) (x y : ZMod n) :
    (cyc n s).Adj x y ↔ y = x + s ∨ y = x - s := by
  simp only [cyc, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · right; rw [h]; ring
  · rintro (h | h)
    · subst h
      exact ⟨fun e => hs (by linear_combination -e), Or.inl rfl⟩
    · subst h
      exact ⟨fun e => hs (by linear_combination e), Or.inr (by ring)⟩

theorem deg_cyc (n : ℕ) [NeZero n] (s : ZMod n) (hs : s ≠ 0) (h2 : s + s ≠ 0) (x : ZMod n) :
    (cyc n s).degree x = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (cyc n s).neighborFinset x = {x + s, x - s} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, cyc_adj n s hs]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [this, Finset.card_pair]
  intro e; apply h2; linear_combination e

theorem conn (n : ℕ) [NeZero n] (s t : ZMod n) (hs : s ≠ 0) (ht : t * s = 1) :
    (cyc n s).Connected := by
  have step : ∀ x : ZMod n, (cyc n s).Reachable x (x + s) := fun x =>
    SimpleGraph.Adj.reachable ((cyc_adj n s hs x (x + s)).mpr (Or.inl rfl))
  have many : ∀ (k : ℕ) (x : ZMod n), (cyc n s).Reachable x (x + k * s) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have := (ih x).trans (step (x + k * s))
      convert this using 1
      push_cast; ring
  have : Nonempty (ZMod n) := ⟨0⟩
  refine ⟨fun x y => ?_⟩
  have := many ((y - x) * t).val x
  rw [ZMod.natCast_zmod_val] at this
  convert this using 1
  rw [mul_assoc, ht]; ring

end CircW3b

theorem OMA.solution : type_of% @OMA.S_mo_419680_c2.main := by
  intro n _ hodd hn
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast CircW3b.ne0 n hn 1 le_rfl (by norm_num)
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast CircW3b.ne0 n hn 2 (by norm_num) (by norm_num)
  have h3 : (3 : ZMod n) ≠ 0 := by exact_mod_cast CircW3b.ne0 n hn 3 (by norm_num) (by norm_num)
  have h4 : (4 : ZMod n) ≠ 0 := by exact_mod_cast CircW3b.ne0 n hn 4 (by norm_num) (by norm_num)
  obtain ⟨j, hj⟩ := hodd
  have hinv : ((j + 1 : ℕ) : ZMod n) * 2 = 1 := by
    have h0 : ((2 * j + 1 : ℕ) : ZMod n) = 0 := by rw [← hj]; exact ZMod.natCast_self n
    push_cast at h0 ⊢
    linear_combination h0
  have h11 : (1 : ZMod n) + 1 ≠ 0 := by intro e; apply h2; linear_combination e
  have h22 : (2 : ZMod n) + 2 ≠ 0 := by intro e; apply h4; linear_combination e
  refine ⟨?_, ?_, ?_, CircW3b.deg_cyc n 1 h1 h11, CircW3b.conn n 1 1 h1 (by ring),
    CircW3b.deg_cyc n 2 h2 h22, CircW3b.conn n 2 _ h2 hinv⟩
  · intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (circ n).neighborFinset x = {x + 1, x - 1, x + 2, x - 2} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      simp only [circ, SimpleGraph.fromRel_adj, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, (h | h) | (h | h)⟩
        · exact Or.inl h
        · right; right; left; exact h
        · right; left; rw [h]; ring
        · right; right; right; rw [h]; ring
      · rintro (h | h | h | h) <;> subst h
        · exact ⟨fun e => h1 (by linear_combination -e), Or.inl (Or.inl rfl)⟩
        · exact ⟨fun e => h1 (by linear_combination e), Or.inr (Or.inl (by ring))⟩
        · exact ⟨fun e => h2 (by linear_combination -e), Or.inl (Or.inr rfl)⟩
        · exact ⟨fun e => h2 (by linear_combination e), Or.inr (Or.inr (by ring))⟩
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals try simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals try and_intros
    all_goals
      intro e
      first | exact h1 (by linear_combination e) | exact h1 (by linear_combination -e) | exact h2 (by linear_combination e) | exact h2 (by linear_combination -e) | exact h3 (by linear_combination e) | exact h3 (by linear_combination -e) | exact h4 (by linear_combination e)
  · ext x y
    simp only [circ, cyc, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
    tauto
  · rw [disjoint_iff]
    ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, CircW3b.cyc_adj n 1 h1,
      CircW3b.cyc_adj n 2 h2]
    rintro ⟨a | a, b | b⟩ <;> rw [a] at b
    · exact h1 (by linear_combination -b)
    · exact h3 (by linear_combination b)
    · exact h3 (by linear_combination -b)
    · exact h1 (by linear_combination b)
