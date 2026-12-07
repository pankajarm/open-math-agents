import OMAStatements.S_mo_263770
import Mathlib

namespace OMA.P263770

open OMA.S_mo_263770

theorem exists_word {G : Type*} [Group G] (B : Finset G)
    (hB : Subgroup.closure (B : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
  have hx : x ∈ Subgroup.closure (B : Set G) := by rw [hB]; trivial
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact ⟨[y], by simp, by simp; exact Or.inl hy⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨u, hu, hu'⟩ := ihy
    obtain ⟨v, hv, hv'⟩ := ihz
    refine ⟨u ++ v, by simp [hu, hv], ?_⟩
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hu' t h
    · exact hv' t h
  | inv y _ ihy =>
    obtain ⟨u, hu, hu'⟩ := ihy
    refine ⟨(u.map (fun t => t⁻¹)).reverse, ?_, ?_⟩
    · rw [← hu, List.prod_inv_reverse]
    · intro t ht
      simp only [List.mem_reverse, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      rcases hu' s hs with h | h
      · right; simpa using h
      · left; exact h

theorem wordLength_spec {G : Type*} [Group G] (B : Finset G)
    (hB : Subgroup.closure (B : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.length = wordLength B x ∧ w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B := by
  have hne : {n : ℕ | ∃ w : List G, w.length = n ∧ w.prod = x ∧
      ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}.Nonempty := by
    obtain ⟨w, hw, hw'⟩ := exists_word B hB x
    exact ⟨w.length, w, rfl, hw, hw'⟩
  exact Nat.sInf_mem hne

def ball {G : Type*} [Group G] (B : Finset G) (N : ℕ) : Set G :=
  {x | ∃ w : List G, w.length ≤ N ∧ w.prod = x ∧ ∀ y ∈ w, y ∈ B ∨ y⁻¹ ∈ B}

theorem ball_finite {G : Type*} [Group G] (B : Finset G) (N : ℕ) : (ball B N).Finite := by
  have hS : ({y : G | y ∈ B ∨ y⁻¹ ∈ B}).Finite := by
    have : {y : G | y ∈ B ∨ y⁻¹ ∈ B} = (B : Set G) ∪ (B : Set G)⁻¹ := by
      ext y; simp
    rw [this]
    exact (B.finite_toSet).union (B.finite_toSet.inv)
  have : Finite {y : G | y ∈ B ∨ y⁻¹ ∈ B} := hS.to_subtype
  refine ((List.finite_length_le {y : G | y ∈ B ∨ y⁻¹ ∈ B} N).image
    (fun l => (l.map Subtype.val).prod)).subset ?_
  rintro x ⟨w, hlen, hprod, hw⟩
  lift w to List {y : G | y ∈ B ∨ y⁻¹ ∈ B} using hw
  refine ⟨w, ?_, hprod⟩
  simpa using hlen

end OMA.P263770

open OMA.P263770 in
theorem OMA.solution : type_of% @OMA.S_mo_263770.main := by
  intro G _ B hB
  classical
  refine ⟨fun N => ((ball_finite B N).toFinset.powerset).sup
    (fun B' => B.sup (OMA.S_mo_263770.wordLength B')), ?_⟩
  intro B' _ b hb
  have hsub : B' ∈ (ball_finite B (∑ x ∈ B', OMA.S_mo_263770.wordLength B x)).toFinset.powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Set.Finite.mem_toFinset]
    obtain ⟨w, hw1, hw2, hw3⟩ := wordLength_spec B hB x
    refine ⟨w, ?_, hw2, hw3⟩
    rw [hw1]
    exact Finset.single_le_sum (f := fun x => OMA.S_mo_263770.wordLength B x)
      (fun _ _ => Nat.zero_le _) hx
  exact le_trans (Finset.le_sup (f := OMA.S_mo_263770.wordLength B') hb)
    (Finset.le_sup (f := fun B' => B.sup (OMA.S_mo_263770.wordLength B')) hsub)
