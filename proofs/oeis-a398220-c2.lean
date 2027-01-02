import OMAStatements.S_oeis_a398220_c2
import Mathlib

open OMA.S_oeis_a398220_c2

namespace OMA_P_a398220

theorem zero_mem : ∀ l : List ℕ, 0 ∈ subsetSums l
  | [] => by simp [subsetSums]
  | x :: l => by
    simp only [subsetSums, List.mem_append]
    exact Or.inl (zero_mem l)

theorem self_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ∈ subsetSums l
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    simp only [subsetSums, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inr ⟨0, zero_mem l, by simp [h]⟩
    · exact Or.inl (self_mem l x h)

theorem length_ss : ∀ l : List ℕ, (subsetSums l).length = 2 ^ l.length
  | [] => by simp [subsetSums]
  | x :: l => by
    simp only [subsetSums, List.length_append, List.length_map, length_ss l, List.length_cons]
    ring

theorem pigeon (L : List ℕ) (p : ℕ) (hL : L.length < p) : ∃ r < p, ∀ h ∈ L, h % p ≠ r := by
  by_contra hc
  push Not at hc
  have hsub : Finset.range p ⊆ (L.map (fun h => h % p)).toFinset := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨h, hh, he⟩ := hc r hr
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨h, hh, he⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (L.map (fun h => h % p))
  rw [Finset.card_range] at h1
  rw [List.length_map] at h2
  omega

theorem even_of_adm (s : List ℕ) (hp : ∃ r < 2, ∀ h ∈ subsetSums s, h % 2 ≠ r) :
    ∀ x ∈ s, Even x := by
  intro x hx
  obtain ⟨r, hr, hh⟩ := hp
  interval_cases r
  · exact absurd (hh 0 (zero_mem s)) (by simp)
  · have := hh x (self_mem s x hx)
    exact Nat.even_iff.mpr (by omega)

theorem sum_bound : ∀ (l : List ℕ) (k : ℕ), l.Pairwise (fun x y => x < y) →
    (∀ x ∈ l, Even x ∧ 2 * k < x) → l.length * (l.length + 2 * k + 1) ≤ l.sum
  | [], k, _, _ => by simp
  | x :: l, k, hp, hx => by
    rw [List.pairwise_cons] at hp
    obtain ⟨⟨j, hj⟩, hxk⟩ := hx x (List.mem_cons_self)
    have hjk : k + 1 ≤ j := by omega
    have ih := sum_bound l j hp.2 (fun y hy => ⟨(hx y (List.mem_cons_of_mem x hy)).1, by
      have := hp.1 y hy; omega⟩)
    simp only [List.length_cons, List.sum_cons]
    have : l.length * (l.length + 2 * (k + 1) + 1) ≤ l.length * (l.length + 2 * j + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

theorem part1 (n : ℕ) (s : List ℕ) (h : IsAxes n s) : (∀ x ∈ s, Even x) ∧ n * (n + 1) ≤ s.sum := by
  obtain ⟨hl, hp, hpos, _, hadm⟩ := h
  have hev := even_of_adm s (hadm 2 Nat.prime_two)
  refine ⟨hev, ?_⟩
  have := sum_bound s 0 hp (fun x hx => ⟨hev x hx, by simpa using hpos x hx⟩)
  rw [hl] at this
  simpa using this

/-- A residue class mod `p` missed by the subset sums. -/
def Miss (L : List ℕ) (p : ℕ) : Prop := ∃ r < p, ∀ h ∈ L, h % p ≠ r

instance (L : List ℕ) (p : ℕ) : Decidable (Miss L p) := by unfold Miss; infer_instance

/-- Admissibility at all primes from the primes up to 7. -/
theorem adm_of (s : List ℕ) (hlen : (subsetSums s).length ≤ 8)
    (h2 : Miss (subsetSums s) 2) (h3 : Miss (subsetSums s) 3)
    (h5 : Miss (subsetSums s) 5) (h7 : Miss (subsetSums s) 7) :
    ∀ p : ℕ, p.Prime → ∃ r < p, ∀ h ∈ subsetSums s, h % p ≠ r := by
  intro p hp
  by_cases hp8 : p ≤ 8
  · interval_cases p <;> first
      | exact h2
      | exact h3
      | exact h5
      | exact h7
      | exact absurd hp (by decide)
  · exact pigeon _ p (by omega)

theorem isAxes_1 : IsAxes 1 [2] := by
  refine ⟨rfl, by decide, by decide, by decide, adm_of _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩

theorem isAxes_2 : IsAxes 2 [2, 6] := by
  refine ⟨rfl, by decide, by decide, by decide, adm_of _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩

theorem isAxes_3 : IsAxes 3 [2, 12, 18] := by
  refine ⟨rfl, by decide, by decide, by decide, adm_of _ (by decide) (by decide) (by decide)
    (by decide) (by decide)⟩

/-- The case test for dimension 2 below diameter 8. -/
def C2 (a b : ℕ) : Prop := a % 2 = 0 → b % 2 = 0 → a < b → 0 < a → a + b < 8 →
    ¬ ((subsetSums [a, b]).Nodup ∧ Miss (subsetSums [a, b]) 3)

instance (a b : ℕ) : Decidable (C2 a b) := by unfold C2; infer_instance

theorem search2 : ∀ a < 8, ∀ b < 8, C2 a b := by
  decide +kernel

/-- The case test for dimension 3 below diameter 32. -/
def C3 (a b c : ℕ) : Prop := a % 2 = 0 → b % 2 = 0 → c % 2 = 0 → a < b → b < c → 0 < a →
    a + b + c < 32 →
    ¬ ((subsetSums [a, b, c]).Nodup ∧ Miss (subsetSums [a, b, c]) 3 ∧
      Miss (subsetSums [a, b, c]) 5 ∧ Miss (subsetSums [a, b, c]) 7)

instance (a b c : ℕ) : Decidable (C3 a b c) := by unfold C3; infer_instance

theorem search3 : ∀ a < 32, ∀ b < 32, ∀ c < 32, C3 a b c := by
  decide +kernel

end OMA_P_a398220

open OMA_P_a398220 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398220_c2.main := by
  refine ⟨part1, ⟨⟨[2], isAxes_1, rfl⟩, ?_⟩, ⟨⟨[2, 6], isAxes_2, rfl⟩, ?_⟩,
    ⟨⟨[2, 12, 18], isAxes_3, rfl⟩, ?_⟩⟩
  · rintro D ⟨s, hs, rfl⟩
    simpa using (part1 1 s hs).2
  · rintro D ⟨s, hs, rfl⟩
    by_contra hlt
    push Not at hlt
    have hev := (part1 2 s hs).1
    obtain ⟨hl, hp, hpos, hnd, hadm⟩ := hs
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true] at hp
    simp only [List.sum_cons, List.sum_nil] at hlt
    have ha := Nat.even_iff.mp (hev a (by simp))
    have hb := Nat.even_iff.mp (hev b (by simp))
    exact search2 a (by omega) b (by omega) ha hb hp.1 (hpos a (by simp)) (by omega)
      ⟨hnd, hadm 3 Nat.prime_three⟩
  · rintro D ⟨s, hs, rfl⟩
    by_contra hlt
    push Not at hlt
    have hev := (part1 3 s hs).1
    obtain ⟨hl, hp, hpos, hnd, hadm⟩ := hs
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, forall_eq_or_imp] at hp
    simp only [List.sum_cons, List.sum_nil] at hlt
    have ha := Nat.even_iff.mp (hev a (by simp))
    have hb := Nat.even_iff.mp (hev b (by simp))
    have hc := Nat.even_iff.mp (hev c (by simp))
    exact search3 a (by omega) b (by omega) c (by omega) ha hb hc hp.1.1 hp.2.1 (hpos a (by simp))
      (by omega) ⟨hnd, hadm 3 Nat.prime_three, hadm 5 (by norm_num), hadm 7 (by norm_num)⟩
