import OMAStatements.S_oeis_a305875_c2
import Mathlib

open OMA.S_oeis_a305875_c2

namespace P_oeis_a305875_c2

/-- the admissible p for 2n -/
def G (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (2 * n - p).Prime)

abbrev R (n : ℕ) (p p' : ℕ) : Prop := ConsecPrimes p p' ∧ ConsecPrimes (2 * n - p') (2 * n - p)

theorem mem_G {n : ℕ} {ps : List ℕ} (h : IsRun n ps) : ∀ p ∈ ps, p ∈ G n := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h.2.1 p hp
  simp only [G, Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, h1, h3⟩

theorem len_le {n : ℕ} {ps : List ℕ} (h : IsRun n ps) : ps.length ≤ n + 1 := by
  have hc : ps.IsChain (· < ·) := h.2.2.imp (fun _ _ hr => hr.1.2.2.1)
  have hnd : ps.Nodup := hc.pairwise.nodup
  have hsub : ps.toFinset ⊆ Finset.range (n + 1) := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have := (h.2.1 p hp).2.1
    simp only [Finset.mem_range]; omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  exact this

theorem len_le_G {n : ℕ} {ps : List ℕ} (h : IsRun n ps) : ps.length ≤ (G n).card := by
  have hc : ps.IsChain (· < ·) := h.2.2.imp (fun _ _ hr => hr.1.2.2.1)
  have hnd : ps.Nodup := hc.pairwise.nodup
  have hsub : ps.toFinset ⊆ G n := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact mem_G h p hp
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  exact this

theorem bdd (n : ℕ) : BddAbove {m : ℕ | ∃ ps : List ℕ, IsRun n ps ∧ ps.length = m} :=
  ⟨n + 1, by rintro m ⟨ps, hps, rfl⟩; exact len_le hps⟩

theorem a_eq (n k : ℕ) (ps : List ℕ) (hps : IsRun n ps) (hk : ps.length = k)
    (hub : ∀ qs : List ℕ, IsRun n qs → qs.length ≤ k) : a n = k := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨ps, hps, hk⟩, by rintro m ⟨qs, hqs, rfl⟩; exact hub qs hqs⟩

theorem le_a (n k : ℕ) (ps : List ℕ) (hps : IsRun n ps) (hk : ps.length = k) : k ≤ a n :=
  le_csSup (bdd n) ⟨ps, hps, hk⟩

theorem ub1 (n : ℕ) (hG : ∀ x ∈ G n, ∀ y ∈ G n, ¬ R n x y) :
    ∀ qs : List ℕ, IsRun n qs → qs.length ≤ 1 := by
  intro qs hq
  have hm := mem_G hq
  match qs, hq, hm with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, hq, hm =>
    exfalso
    have hc := hq.2.2
    rw [List.isChain_cons_cons] at hc
    exact hG x (hm x (by simp)) y (hm y (by simp)) hc.1

theorem ub2 (n : ℕ) (hG : ∀ x ∈ G n, ∀ y ∈ G n, ∀ z ∈ G n, ¬ (R n x y ∧ R n y z)) :
    ∀ qs : List ℕ, IsRun n qs → qs.length ≤ 2 := by
  intro qs hq
  have hm := mem_G hq
  match qs, hq, hm with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: _, hq, hm =>
    exfalso
    have hc := hq.2.2
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
    exact hG x (hm x (by simp)) y (hm y (by simp)) z (hm z (by simp)) ⟨hc.1, hc.2.1⟩

end P_oeis_a305875_c2

open P_oeis_a305875_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a305875_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact a_eq 4 1 [3] (by unfold IsRun ConsecPrimes; decide) rfl (ub1 4 (by unfold R ConsecPrimes G; decide))
  · exact a_eq 6 1 [5] (by unfold IsRun ConsecPrimes; decide) rfl (ub1 6 (by unfold R ConsecPrimes G; decide))
  · exact a_eq 12 3 [5, 7, 11] (by unfold IsRun ConsecPrimes; decide) rfl
      (fun qs hq => (len_le_G hq).trans (by unfold G; decide))
  · exact a_eq 33 2 [5, 7] (by unfold IsRun ConsecPrimes; decide) rfl
      (ub2 33 (by unfold R ConsecPrimes G; decide))
  · exact le_a 72 4 [37, 41, 43, 47] (by unfold IsRun ConsecPrimes; decide) rfl
