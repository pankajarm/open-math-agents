import OMAStatements.S_mo_62890_c2
import Mathlib

namespace P62890

open OMA.S_mo_62890_c2

lemma two_self (y : ZMod 2) : y + y = 0 := by
  revert y; decide

lemma natCast_even (c : ℕ) (h : Even c) (y : ZMod 2) : c • y = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [add_smul, two_self]

lemma cycle (k : ℕ) (hk : 0 < k) (b : Fin k → ZMod 2) :
    (∃ x : Fin k → ZMod 2, ∀ i : Fin k, x i + x ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ = b i) ↔
      ∑ i, b i = 0 := by
  let σ : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
  have hσ : Function.Bijective σ := by
    rw [← Finite.injective_iff_bijective]
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [σ] at h
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    rcases Nat.lt_or_ge (i.val + 1) k with h1 | h1 <;>
      rcases Nat.lt_or_ge (j.val + 1) k with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · have e2 : j.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt h1, e2, Nat.mod_self] at h; omega
    · have e1 : i.val + 1 = k := by omega
      rw [Nat.mod_eq_of_lt h2, e1, Nat.mod_self] at h; omega
    · omega
  constructor
  · rintro ⟨x, hx⟩
    have hs : ∑ i, x (σ i) = ∑ i, x i := Function.Bijective.sum_comp hσ x
    calc ∑ i, b i = ∑ i, (x i + x (σ i)) := by
          refine Finset.sum_congr rfl fun i _ => (hx i).symm
      _ = 0 := by rw [Finset.sum_add_distrib, hs, two_self]
  · intro hb
    let b' : ℕ → ZMod 2 := fun j => if h : j < k then b ⟨j, h⟩ else 0
    have hb' : ∑ j ∈ Finset.range k, b' j = 0 := by
      rw [Finset.sum_range]
      simpa [b'] using hb
    refine ⟨fun i => ∑ j ∈ Finset.range i.val, b' j, fun i => ?_⟩
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) k with h1 | h1
    · show _ + ∑ j ∈ Finset.range ((i.val + 1) % k), b' j = b i
      rw [Nat.mod_eq_of_lt h1, Finset.sum_range_succ, ← add_assoc, two_self, zero_add]
      simp [b', hi]
    · have e1 : i.val + 1 = k := by omega
      show _ + ∑ j ∈ Finset.range ((i.val + 1) % k), b' j = b i
      rw [e1, Nat.mod_self, Finset.sum_range_zero, add_zero]
      rw [← e1, Finset.sum_range_succ] at hb'
      have : b' i.val = b i := by simp [b', hi]
      rw [this] at hb'
      have := congrArg (· + b i) hb'
      simpa [add_assoc, two_self] using this

lemma sum_fib {n m : ℕ} (u : Fin m → Fin n) (S : Finset (Fin m)) (x : Fin n → ZMod 2) :
    ∑ e ∈ S, x (u e) = ∑ w : Fin n, (S.filter fun e => u e = w).card • x w := by
  rw [← Finset.sum_fiberwise S u (fun e => x (u e))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => x w), Finset.sum_const]
  intro e he
  rw [(Finset.mem_filter.1 he).2]

lemma meets {n m : ℕ} (u v : Fin m → Fin n) (b : Fin m → ZMod 2) (S : Finset (Fin m))
    (hS : Inconsistent u v b S) (x : Fin n → ZMod 2) : (S ∩ violated u v b x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hall : ∀ e ∈ S, x (u e) + x (v e) = b e := by
    intro e he
    by_contra hne
    have : e ∈ S ∩ violated u v b x := by
      simp [violated, he, hne]
    rw [h] at this; simp at this
  have h1 : ∑ e ∈ S, b e = ∑ e ∈ S, (x (u e) + x (v e)) :=
    Finset.sum_congr rfl fun e he => (hall e he).symm
  rw [Finset.sum_add_distrib, sum_fib u, sum_fib v, ← Finset.sum_add_distrib] at h1
  have h2 : ∑ w : Fin n, ((S.filter fun e => u e = w).card • x w +
      (S.filter fun e => v e = w).card • x w) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [← add_smul]
    exact natCast_even _ (hS.1 w) _
  rw [h2, hS.2] at h1
  exact one_ne_zero h1

lemma bound {n m c : ℕ} (u v : Fin m → Fin n) (b : Fin m → ZMod 2) (S : Fin c → Finset (Fin m))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hS : ∀ i, Inconsistent u v b (S i))
    (x : Fin n → ZMod 2) : c ≤ (violated u v b x).card := by
  set V := violated u v b x
  have hdisj : (Set.univ : Set (Fin c)).PairwiseDisjoint (fun i => S i ∩ V) := by
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (hd i j hij))
  calc c = ∑ _i : Fin c, 1 := by simp
    _ ≤ ∑ i : Fin c, (S i ∩ V).card :=
        Finset.sum_le_sum fun i _ => Finset.card_pos.2 (meets u v b _ (hS i) x)
    _ = (Finset.univ.biUnion fun i => S i ∩ V).card := by
        rw [Finset.card_biUnion]
        intro i _ j _ hij
        exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
    _ ≤ V.card := Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.inter_subset_right)

end P62890

theorem OMA.solution : type_of% @OMA.S_mo_62890_c2.main := by
  refine ⟨P62890.cycle, fun n m c u v b S hd hS => ⟨P62890.bound u v b S hd hS, ?_⟩⟩
  rintro ε ⟨x, hx⟩
  have hc := P62890.bound u v b S hd hS x
  have hV : (OMA.S_mo_62890_c2.violated u v b x).card ≤ m := by
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by simp
  rw [Nat.cast_sub hV] at hx
  have : (c : ℚ) ≤ (OMA.S_mo_62890_c2.violated u v b x).card := by exact_mod_cast hc
  linarith
