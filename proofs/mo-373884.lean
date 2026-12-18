import OMAStatements.S_mo_373884
import Mathlib.Tactic.ByContra

namespace OMA.S_mo_373884_Proof

open OMA.S_mo_373884

private lemma fsp_mono {c : Nat} (f g : Fin c → Nat) (hfg : ∀ i, f i ≤ g i) :
    ∀ (k : Nat) (hk : k ≤ c), finSumPrefix f k hk ≤ finSumPrefix g k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk =>
    Nat.add_le_add (fsp_mono f g hfg k (Nat.le_of_succ_le hk)) (hfg ⟨k, hk⟩)

private lemma fsp_eq_zero {c : Nat} (f : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c), finSumPrefix f k hk = 0 → ∀ i : Fin c, i.1 < k → f i = 0
  | 0, _, _, i, hi => by omega
  | k + 1, hk, h0, i, hi => by
    simp only [finSumPrefix] at h0
    by_cases hik : i.1 < k
    · exact fsp_eq_zero f k (Nat.le_of_succ_le hk) (by omega) i hik
    · have hieq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hieq]
      omega

private lemma fsp_eq_one {c : Nat} (f : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c), finSumPrefix f k hk = 1 →
      ∃ i : Fin c, i.1 < k ∧ f i = 1 ∧ ∀ j : Fin c, j.1 < k → j ≠ i → f j = 0
  | 0, _, h1 => by simp [finSumPrefix] at h1
  | k + 1, hk, h1 => by
    simp only [finSumPrefix] at h1
    by_cases hlast : f ⟨k, hk⟩ = 1
    · refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlast, ?_⟩
      intro j hj hne
      have hjk : j.1 < k := by
        have : j.1 ≠ k := fun h => hne (Fin.ext h)
        omega
      exact fsp_eq_zero f k (Nat.le_of_succ_le hk) (by omega) j hjk
    · have hlast0 : f ⟨k, hk⟩ = 0 := by omega
      have hprev : finSumPrefix f k (Nat.le_of_succ_le hk) = 1 := by omega
      rcases fsp_eq_one f k (Nat.le_of_succ_le hk) hprev with ⟨i, hik, hi1, hrest⟩
      refine ⟨i, by omega, hi1, ?_⟩
      intro j hj hne
      by_cases hjk : j.1 < k
      · exact hrest j hjk hne
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        exact hlast0

private lemma part1 (c N : Nat) (e : LocalBasis c) :
    inFiltration N e ↔ excessDeg e < N := by
  constructor
  · intro hfilt
    by_contra hge
    have hle : N ≤ excessDeg e := by omega
    let g : Fin c → Nat := fun i => e.exp i - 1
    let β : Fin c → Nat := fun i => min (g i) (N - finSumPrefix g i.1 (Nat.le_of_lt i.2))
    have hsum : ∀ (k : Nat) (hk : k ≤ c),
        finSumPrefix β k hk = min N (finSumPrefix g k hk) := by
      intro k
      induction k with
      | zero => intro _; simp [finSumPrefix]
      | succ k ih =>
        intro hk
        simp only [finSumPrefix]
        rw [ih (Nat.le_of_succ_le hk)]
        dsimp only [β]
        omega
    have hβsum : finSum β = N := by
      rw [finSum, hsum c (Nat.le_refl c)]
      change min N (excessDeg e) = N
      omega
    have hβlt : ∀ i : Fin c, β i < e.exp i := by
      intro i
      have hpos := e.pos i
      have hmin : β i ≤ g i := Nat.min_le_left _ _
      dsimp only [g] at hmin
      omega
    have hact := hfilt β hβsum
    rw [monomialAct, dif_pos hβlt] at hact
    cases hact
  · intro hlt β hβ
    simp only [monomialAct]
    by_cases hall : ∀ i : Fin c, β i < e.exp i
    · exfalso
      have hle : finSum β ≤ excessDeg e :=
        fsp_mono β (fun i => e.exp i - 1) (fun i => by have := hall i; omega) c (Nat.le_refl c)
      omega
    · simp [hall]

end OMA.S_mo_373884_Proof

theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  open OMA.S_mo_373884 OMA.S_mo_373884_Proof in
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c n ⟨⟨exp, pos⟩, htot⟩
    apply Subtype.ext
    simp only [ofSym, toSym]
    congr 1
    funext i
    have := pos i
    omega
  · intro c n ⟨deg, htot⟩
    simp only [toSym, ofSym, Nat.add_sub_cancel]
  · intro c ⟨a, ha⟩ ⟨b, hb⟩
    congr 1
    funext i
    rw [fsp_eq_zero a c (Nat.le_refl c) ha i i.2, fsp_eq_zero b c (Nat.le_refl c) hb i i.2]
  · intro c ⟨a, ha⟩
    rcases fsp_eq_one a c (Nat.le_refl c) ha with ⟨i, _, hi1, hrest⟩
    refine ⟨i, ?_⟩
    funext j
    simp only [normalGen]
    by_cases hji : j = i
    · subst hji; simp [hi1]
    · simp [hji, hrest j j.2 hji]
  · intro c i j h
    have hi := congrFun h i
    simp only [normalGen, ↓reduceIte] at hi
    by_contra hne
    rw [if_neg hne] at hi
    omega
  · intro c hc
    refine ⟨fun m => ⟨fun _ => m + 1, fun _ => by omega⟩, ?_⟩
    intro m n h
    have h0 := congrFun (congrArg LocalBasis.exp h) ⟨0, hc⟩
    dsimp only at h0
    omega
