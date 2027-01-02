import OMAStatements.S_mo_352170_c2
import Mathlib.Data.Set.Lattice
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_352170_c2

private lemma chainPlays {T : Type} [PartialOrder T] (a : ℕ)
    (f : ℕ → T) (hf : StrictMono f) :
    ∃ U, Consistent a U ∧ (⋂ n, U n) = {x | ∀ n, f n ≤ x} := by
  let U : ℕ → Set T
    | 0 => Set.univ
    | n + 1 => {x | f (n+1) ≤ x}
  have mem (n : ℕ) : f n ∈ U n := by
    cases n with
    | zero => exact Set.mem_univ _
    | succ n => exact le_rfl
  have anti : Antitone U := by
    apply antitone_nat_of_succ_le
    intro n x hx
    cases n with
    | zero => exact Set.mem_univ _
    | succ n => exact (hf (Nat.lt_succ_self (n+1))).le.trans hx
  refine ⟨U, ⟨rfl, ?_, anti, ?_⟩, ?_⟩
  · intro n
    refine ⟨⟨f n, mem n⟩, ?_⟩
    cases n with
    | zero => exact fun _ _ _ _ => Set.mem_univ _
    | succ n => exact fun _ hx _ hy => le_trans hx hy
  · intro k
    let n := a + 2*k
    exact ⟨f (n+1), anti (Nat.le_succ n) (mem (n+1)),
      ⟨f n, mem n, hf (Nat.lt_succ_self n)⟩, rfl⟩
  · apply Set.ext
    intro x
    rw [Set.mem_iInter]
    constructor
    · intro h n
      exact (hf (Nat.lt_succ_self n)).le.trans (h (n+1))
    · intro h n
      cases n with
      | zero => exact Set.mem_univ _
      | succ n => exact h (n+1)

theorem OMA.solution : type_of% @OMA.S_mo_352170_c2.main := by
  intro T _ hT hp
  constructor
  · intro U hU
    constructor
    · obtain ⟨t, ht⟩ := hU.1
      obtain ⟨s, hts⟩ := hp t
      exact ⟨{x | s ≤ x}, s, hU.2 t ht s hts.le, ⟨t, ht, hts⟩, rfl⟩
    · rintro _ ⟨s, hs, _, rfl⟩
      exact ⟨⟨⟨s, le_rfl⟩, fun _ hx _ hy => le_trans hx hy⟩, fun x hx => hU.2 s hs x hx⟩
  intro a _
  constructor
  · let f : ℕ → T := Nat.rec (Classical.choice hT) (fun _ t => Classical.choose (hp t))
    have hf : StrictMono f := strictMono_nat_of_lt_succ fun n =>
      Classical.choose_spec (hp (f n))
    obtain ⟨U, hU, _⟩ := chainPlays a f hf
    exact ⟨U, hU⟩
  intro P
  constructor
  · intro h f hf
    obtain ⟨U, hU, he⟩ := chainPlays a f hf
    rw [← he]
    exact h U hU
  · rintro h U ⟨_, _, anti, hr⟩
    let f (k : ℕ) := Classical.choose (hr k)
    have spec (k : ℕ) : (∃ t ∈ U (a + 2*k), t < f k) ∧
        U (a + 2*k + 1) = {x | f k ≤ x} := (Classical.choose_spec (hr k)).2
    have hf : StrictMono f := by
      apply strictMono_nat_of_lt_succ
      intro k
      obtain ⟨t, ht, hlt⟩ := (spec (k+1)).1
      have hmem : t ∈ U (a + 2*k + 1) :=
        anti (show a + 2*k + 1 ≤ a + 2*(k+1) by omega) ht
      rw [(spec k).2] at hmem
      exact lt_of_le_of_lt hmem hlt
    have he : (⋂ n, U n) = {x | ∀ n, f n ≤ x} := by
      apply Set.ext
      intro x
      rw [Set.mem_iInter]
      constructor
      · intro hx k
        have hk := hx (a + 2*k + 1)
        rw [(spec k).2] at hk
        exact hk
      · intro hx n
        apply anti (show n ≤ a + 2*n + 1 by omega)
        rw [(spec n).2]
        exact hx n
    rw [he]
    exact h f hf
