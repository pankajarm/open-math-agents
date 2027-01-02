import OMAStatements.S_oeis_a308016_c2
import Mathlib

namespace OMA.P308016c2

open OMA.S_oeis_a308016_c2

/-- The first eight terms of A081145, as a function. -/
private def w : ℕ → ℕ := fun n => [0, 1, 2, 4, 7, 3, 8, 14, 5].getD n 0

private lemma wstep1 : IsLeast {m : ℕ | Avoids w 1 m} (w 2) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      exact absurd hk2 (by omega)
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 2 = 2 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep2 : IsLeast {m : ℕ | Avoids w 2 m} (w 3) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 3 = 4 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep3 : IsLeast {m : ℕ | Avoids w 3 m} (w 4) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 4 = 7 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep4 : IsLeast {m : ℕ | Avoids w 4 m} (w 5) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 5 = 3 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep5 : IsLeast {m : ℕ | Avoids w 5 m} (w 6) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 6 = 8 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep6 : IsLeast {m : ℕ | Avoids w 6 m} (w 7) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 7 = 14 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma wstep7 : IsLeast {m : ℕ | Avoids w 7 m} (w 8) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> decide
    · intro k hk1 hk2
      interval_cases k <;> decide
  · rintro m ⟨hm0, hval, hgap⟩
    by_contra hlt
    push_neg at hlt
    rw [show w 8 = 5 from by decide] at hlt
    interval_cases m <;>
      first
        | exact absurd (hval 1 (by omega) (by omega)) (by decide)
        | exact absurd (hval 2 (by omega) (by omega)) (by decide)
        | exact absurd (hval 3 (by omega) (by omega)) (by decide)
        | exact absurd (hval 4 (by omega) (by omega)) (by decide)
        | exact absurd (hval 5 (by omega) (by omega)) (by decide)
        | exact absurd (hval 6 (by omega) (by omega)) (by decide)
        | exact absurd (hval 7 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 1 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 2 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 3 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 4 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 5 (by omega) (by omega)) (by decide)
        | exact absurd (hgap 6 (by omega) (by omega)) (by decide)

private lemma w_greedy : GreedyUpto w 8 := by
  refine ⟨by decide, ?_⟩
  intro n hn1 hn8
  interval_cases n
  exacts [wstep1, wstep2, wstep3, wstep4, wstep5, wstep6, wstep7]

private lemma v2 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 2 = 2 := by
  have e1 : f 1 = 1 := hf.1
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 1 (f 2) := (hf.2 1 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 2 := hval 1 (by omega) (by omega)
  have hup : f 2 ≤ 2 := by
    refine (hf.2 1 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      exact absurd hk2 (by omega)
  omega
private lemma v3 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 3 = 4 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 2 (f 3) := (hf.2 2 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 3 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 3 := hval 2 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 3) (f 2) := hgap 1 (by omega) (by omega)
  have hup : f 3 ≤ 4 := by
    refine (hf.2 2 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1
  omega
private lemma v4 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 4 = 7 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 3 (f 4) := (hf.2 3 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 4 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 4 := hval 2 (by omega) (by omega)
  have a3 : f 3 ≠ f 4 := hval 3 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 4) (f 3) := hgap 1 (by omega) (by omega)
  have b2 : gap (f 3) (f 2) ≠ gap (f 4) (f 3) := hgap 2 (by omega) (by omega)
  have hup : f 4 ≤ 7 := by
    refine (hf.2 3 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1 b2
  omega
private lemma v5 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 5 = 3 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  have e4 : f 4 = 7 := v4 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 4 (f 5) := (hf.2 4 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 5 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 5 := hval 2 (by omega) (by omega)
  have a3 : f 3 ≠ f 5 := hval 3 (by omega) (by omega)
  have a4 : f 4 ≠ f 5 := hval 4 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 5) (f 4) := hgap 1 (by omega) (by omega)
  have b2 : gap (f 3) (f 2) ≠ gap (f 5) (f 4) := hgap 2 (by omega) (by omega)
  have b3 : gap (f 4) (f 3) ≠ gap (f 5) (f 4) := hgap 3 (by omega) (by omega)
  have hup : f 5 ≤ 3 := by
    refine (hf.2 4 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1 b2 b3
  omega
private lemma v6 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 6 = 8 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  have e4 : f 4 = 7 := v4 hf
  have e5 : f 5 = 3 := v5 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 5 (f 6) := (hf.2 5 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 6 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 6 := hval 2 (by omega) (by omega)
  have a3 : f 3 ≠ f 6 := hval 3 (by omega) (by omega)
  have a4 : f 4 ≠ f 6 := hval 4 (by omega) (by omega)
  have a5 : f 5 ≠ f 6 := hval 5 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 6) (f 5) := hgap 1 (by omega) (by omega)
  have b2 : gap (f 3) (f 2) ≠ gap (f 6) (f 5) := hgap 2 (by omega) (by omega)
  have b3 : gap (f 4) (f 3) ≠ gap (f 6) (f 5) := hgap 3 (by omega) (by omega)
  have b4 : gap (f 5) (f 4) ≠ gap (f 6) (f 5) := hgap 4 (by omega) (by omega)
  have hup : f 6 ≤ 8 := by
    refine (hf.2 5 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1 b2 b3 b4
  omega
private lemma v7 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 7 = 14 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  have e4 : f 4 = 7 := v4 hf
  have e5 : f 5 = 3 := v5 hf
  have e6 : f 6 = 8 := v6 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 6 (f 7) := (hf.2 6 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 7 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 7 := hval 2 (by omega) (by omega)
  have a3 : f 3 ≠ f 7 := hval 3 (by omega) (by omega)
  have a4 : f 4 ≠ f 7 := hval 4 (by omega) (by omega)
  have a5 : f 5 ≠ f 7 := hval 5 (by omega) (by omega)
  have a6 : f 6 ≠ f 7 := hval 6 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 7) (f 6) := hgap 1 (by omega) (by omega)
  have b2 : gap (f 3) (f 2) ≠ gap (f 7) (f 6) := hgap 2 (by omega) (by omega)
  have b3 : gap (f 4) (f 3) ≠ gap (f 7) (f 6) := hgap 3 (by omega) (by omega)
  have b4 : gap (f 5) (f 4) ≠ gap (f 7) (f 6) := hgap 4 (by omega) (by omega)
  have b5 : gap (f 6) (f 5) ≠ gap (f 7) (f 6) := hgap 5 (by omega) (by omega)
  have hup : f 7 ≤ 14 := by
    refine (hf.2 6 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1 b2 b3 b4 b5
  omega
private lemma v8 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : f 8 = 5 := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  have e4 : f 4 = 7 := v4 hf
  have e5 : f 5 = 3 := v5 hf
  have e6 : f 6 = 8 := v6 hf
  have e7 : f 7 = 14 := v7 hf
  obtain ⟨hpos, hval, hgap⟩ : Avoids f 7 (f 8) := (hf.2 7 (by omega) (by omega)).1
  have a1 : f 1 ≠ f 8 := hval 1 (by omega) (by omega)
  have a2 : f 2 ≠ f 8 := hval 2 (by omega) (by omega)
  have a3 : f 3 ≠ f 8 := hval 3 (by omega) (by omega)
  have a4 : f 4 ≠ f 8 := hval 4 (by omega) (by omega)
  have a5 : f 5 ≠ f 8 := hval 5 (by omega) (by omega)
  have a6 : f 6 ≠ f 8 := hval 6 (by omega) (by omega)
  have a7 : f 7 ≠ f 8 := hval 7 (by omega) (by omega)
  have b1 : gap (f 2) (f 1) ≠ gap (f 8) (f 7) := hgap 1 (by omega) (by omega)
  have b2 : gap (f 3) (f 2) ≠ gap (f 8) (f 7) := hgap 2 (by omega) (by omega)
  have b3 : gap (f 4) (f 3) ≠ gap (f 8) (f 7) := hgap 3 (by omega) (by omega)
  have b4 : gap (f 5) (f 4) ≠ gap (f 8) (f 7) := hgap 4 (by omega) (by omega)
  have b5 : gap (f 6) (f 5) ≠ gap (f 8) (f 7) := hgap 5 (by omega) (by omega)
  have b6 : gap (f 7) (f 6) ≠ gap (f 8) (f 7) := hgap 6 (by omega) (by omega)
  have hup : f 8 ≤ 5 := by
    refine (hf.2 7 (by omega) (by omega)).2 ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      interval_cases k <;> omega
    · intro k hk1 hk2
      interval_cases k <;> (norm_num [gap] ; try omega)
  simp only [gap] at b1 b2 b3 b4 b5 b6
  omega

private lemma deltas {f : ℕ → ℕ} (hf : GreedyUpto f 8) (n : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    delta f n = n := by
  have e1 : f 1 = 1 := hf.1
  have e2 : f 2 = 2 := v2 hf
  have e3 : f 3 = 4 := v3 hf
  have e4 : f 4 = 7 := v4 hf
  have e5 : f 5 = 3 := v5 hf
  have e6 : f 6 = 8 := v6 hf
  have e7 : f 7 = 14 := v7 hf
  interval_cases n <;> (norm_num [delta, gap] ; try omega)

private lemma delta7 {f : ℕ → ℕ} (hf : GreedyUpto f 8) : delta f 7 = 9 := by
  have e7 : f 7 = 14 := v7 hf
  have e8 : f 8 = 5 := v8 hf
  norm_num [delta, gap]
  omega

private lemma uppers {f : ℕ → ℕ} (hf : GreedyUpto f 8) (n : ℕ) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    upper f n = 1 := by
  rcases Nat.lt_or_ge n 7 with h | h
  · unfold upper
    rw [deltas hf n h1 (by omega)]
    simp
  · have hn : n = 7 := by omega
    subst hn
    unfold upper
    rw [delta7 hf]
    norm_num

end OMA.P308016c2

theorem OMA.solution : type_of% @OMA.S_oeis_a308016_c2.main :=
  ⟨⟨OMA.P308016c2.w, OMA.P308016c2.w_greedy⟩, fun f hf =>
    ⟨⟨OMA.P308016c2.v2 hf, OMA.P308016c2.v3 hf, OMA.P308016c2.v4 hf, OMA.P308016c2.v5 hf,
        OMA.P308016c2.v6 hf, OMA.P308016c2.v7 hf, OMA.P308016c2.v8 hf⟩,
      OMA.P308016c2.deltas hf, OMA.P308016c2.delta7 hf, OMA.P308016c2.uppers hf⟩⟩
