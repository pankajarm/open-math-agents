import OMAStatements.S_mo_183113
import Mathlib.Tactic

open OMA.S_mo_183113

namespace OMA_mo_183113

private def xCoord {n : Nat} (S : Fin (n - 1) → Bool) : (k : Nat) → k < n → Int
  | 0, _ => 0
  | k + 1, hk =>
    xCoord S k (by omega) + if S ⟨k, by omega⟩ then 0 else 1

private lemma xCoord_mono {n : Nat} (S : Fin (n - 1) → Bool) :
    ∀ (j : Nat) (hj : j < n) (i : Nat) (hi : i ≤ j),
      xCoord S i (by omega) ≤ xCoord S j hj := by
  intro j
  induction j with
  | zero =>
    intro hj i hi
    have hi0 : i = 0 := by omega
    subst hi0; exact le_rfl
  | succ k ih =>
    intro hk i hi
    by_cases hik : i = k + 1
    · subst hik; exact le_rfl
    · have h1 := ih (by omega) i (by omega)
      simp only [xCoord]
      split_ifs <;> omega

private lemma part1 (n : Nat) (S : Fin (n - 1) → Bool) :
    ∃ z : LexConfig n, fnStratum z = S := by
  let z : LexConfig n :=
    { pts := fun k => (xCoord S k.1 k.2, (k.1 : Int))
      strictlyOrdered := fun i j hij => by
        unfold lexLt
        have hle := xCoord_mono S j.1 j.2 i.1 (by omega)
        by_cases heq : xCoord S i.1 i.2 = xCoord S j.1 j.2
        · right; exact ⟨heq, by omega⟩
        · left; omega }
  refine ⟨z, ?_⟩
  funext i
  unfold fnStratum
  dsimp only [z, xCoord]
  have hiff : (xCoord S i.1 (by omega) = xCoord S i.1 (by omega) + if S i = true then 0 else 1) ↔
      S i = true := by
    cases S i <;> simp
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using hiff)

private lemma countPrefix_eq_zero {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 0 ↔ ∀ j : Fin m, j.1 < k → S j = false := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [countPrefix]
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    constructor
    · intro h j hj
      have h1 : countPrefix S k (Nat.le_of_succ_le hk) = 0 := by
        split_ifs at h <;> omega
      have h2 : S ⟨k, hk⟩ = false := by
        cases hSk : S ⟨k, hk⟩
        · rfl
        · rw [hSk] at h; simp at h
      by_cases hjk : j.1 < k
      · exact (ih (Nat.le_of_succ_le hk)).mp h1 j hjk
      · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact h2
    · intro h
      have h1 : countPrefix S k (Nat.le_of_succ_le hk) = 0 :=
        (ih (Nat.le_of_succ_le hk)).mpr (fun j hj => h j (by omega))
      have h2 : S ⟨k, hk⟩ = false := h ⟨k, hk⟩ (Nat.lt_succ_self k)
      simp [h1, h2]

private lemma countPrefix_eq_one {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 1 ↔
        ∃ i : Fin m, i.1 < k ∧ ∀ j : Fin m, j.1 < k → S j = decide (j = i) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [countPrefix]
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    constructor
    · intro h
      cases hSk : S ⟨k, hk⟩
      · rw [hSk] at h
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
        rcases (ih (Nat.le_of_succ_le hk)).mp h with ⟨i, hik, hi⟩
        refine ⟨i, by omega, fun j hj => ?_⟩
        by_cases hjk : j.1 < k
        · exact hi j hjk
        · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hSk]
          have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun h0 => by
            have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
      · rw [hSk] at h
        simp only [↓reduceIte] at h
        have h0 : countPrefix S k (Nat.le_of_succ_le hk) = 0 := by omega
        have hall := (countPrefix_eq_zero S k (Nat.le_of_succ_le hk)).mp h0
        refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, fun j hj => ?_⟩
        by_cases hjk : j.1 < k
        · rw [hall j hjk]
          have hne : j ≠ ⟨k, hk⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
        · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hSk]; simp
    · rintro ⟨i, hik, hi⟩
      by_cases hik' : i.1 < k
      · have hSk : S ⟨k, hk⟩ = false := by
          rw [hi ⟨k, hk⟩ (Nat.lt_succ_self k)]
          have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
        have h1 : countPrefix S k (Nat.le_of_succ_le hk) = 1 :=
          (ih (Nat.le_of_succ_le hk)).mpr ⟨i, hik', fun j hj => hi j (by omega)⟩
        simp [h1, hSk]
      · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst heq
        have hSk : S ⟨k, hk⟩ = true := by simpa using hi ⟨k, hk⟩ (Nat.lt_succ_self k)
        have h0 : countPrefix S k (Nat.le_of_succ_le hk) = 0 := by
          rw [countPrefix_eq_zero]
          intro j hj
          rw [hi j (by omega)]
          have hne : j ≠ ⟨k, hk⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
        simp [h0, hSk]

private lemma countPrefix_eq_two {m : Nat} (S : Fin m → Bool) :
    ∀ (k : Nat) (hk : k ≤ m),
      countPrefix S k hk = 2 ↔
        ∃ i j : Fin m, i.1 < j.1 ∧ j.1 < k ∧
          ∀ r : Fin m, r.1 < k → S r = decide (r = i ∨ r = j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [countPrefix]
  | succ k ih =>
    intro hk
    simp only [countPrefix]
    constructor
    · intro h
      cases hSk : S ⟨k, hk⟩
      · rw [hSk] at h
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
        rcases (ih (Nat.le_of_succ_le hk)).mp h with ⟨i, j, hij, hjk, hS⟩
        refine ⟨i, j, hij, by omega, fun r hr => ?_⟩
        by_cases hrk : r.1 < k
        · exact hS r hrk
        · have heq : r = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hSk]
          have hne1 : (⟨k, hk⟩ : Fin m) ≠ i := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          have hne2 : (⟨k, hk⟩ : Fin m) ≠ j := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne1, hne2]
      · rw [hSk] at h
        simp only [↓reduceIte] at h
        have h1 : countPrefix S k (Nat.le_of_succ_le hk) = 1 := by omega
        rcases (countPrefix_eq_one S k (Nat.le_of_succ_le hk)).mp h1 with ⟨i, hik, hi⟩
        refine ⟨i, ⟨k, hk⟩, hik, Nat.lt_succ_self k, fun r hr => ?_⟩
        by_cases hrk : r.1 < k
        · rw [hi r hrk]
          have hne : r ≠ ⟨k, hk⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
        · have heq : r = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hSk]; simp
    · rintro ⟨i, j, hij, hjk, hS⟩
      by_cases hjk' : j.1 < k
      · have hSk : S ⟨k, hk⟩ = false := by
          rw [hS ⟨k, hk⟩ (Nat.lt_succ_self k)]
          have hne1 : (⟨k, hk⟩ : Fin m) ≠ i := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          have hne2 : (⟨k, hk⟩ : Fin m) ≠ j := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne1, hne2]
        have h2 : countPrefix S k (Nat.le_of_succ_le hk) = 2 :=
          (ih (Nat.le_of_succ_le hk)).mpr ⟨i, j, hij, hjk', fun r hr => hS r (by omega)⟩
        simp [h2, hSk]
      · have heq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst heq
        have hSk : S ⟨k, hk⟩ = true := by simpa using hS ⟨k, hk⟩ (Nat.lt_succ_self k)
        have h1 : countPrefix S k (Nat.le_of_succ_le hk) = 1 := by
          rw [countPrefix_eq_one]
          refine ⟨i, hij, fun r hr => ?_⟩
          rw [hS r (by omega)]
          have hne : r ≠ ⟨k, hk⟩ := fun h0 => by have := congrArg Fin.val h0; dsimp at this; omega
          simp [hne]
        simp [h1, hSk]

end OMA_mo_183113

theorem OMA.solution : type_of% @OMA.S_mo_183113.main := by
  refine ⟨OMA_mo_183113.part1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n S
    unfold cellDim
    rw [OMA_mo_183113.countPrefix_eq_zero]
    constructor
    · intro h; funext i; exact h i i.2
    · intro h i _; rw [h]
  · intro n S
    unfold cellDim
    rw [OMA_mo_183113.countPrefix_eq_one]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, funext fun j => hi j j.2⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, fun _ _ => rfl⟩
  · intro n i j h
    have hi := congrFun h i
    simp [oneCell] at hi
    exact hi
  · intro n S
    unfold cellDim
    rw [OMA_mo_183113.countPrefix_eq_two]
    constructor
    · rintro ⟨i, j, hij, _, hS⟩
      exact ⟨i, j, hij, funext fun r => hS r r.2⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨i, j, hij, j.2, fun _ _ => rfl⟩
  · intro n i₁ j₁ i₂ j₂ h1 h2 heq
    have hi₁ : i₁ = i₂ ∨ i₁ = j₂ := by
      have := congrFun heq i₁; simp [twoCell] at this; exact this
    have hj₁ : j₁ = i₂ ∨ j₁ = j₂ := by
      have := congrFun heq j₁; simp [twoCell] at this; exact this
    have hi₂ : i₂ = i₁ ∨ i₂ = j₁ := by
      have := congrFun heq i₂; simp [twoCell] at this; exact this
    rcases hi₁ with rfl | rfl
    · rcases hj₁ with h | rfl
      · exfalso; have := congrArg Fin.val h; omega
      · exact ⟨rfl, rfl⟩
    · rcases hi₂ with h | h
      · exfalso; have := congrArg Fin.val h; omega
      · exfalso; have := congrArg Fin.val h; omega
  · intro n i j hij
    by_cases h : j.1 = i.1 + 1
    · refine ⟨Or.inl ⟨h, by simp [classifyTwoCell, h], by simp [boundaryWord, h]⟩, ?_⟩
      simp [boundaryWord, h, expSum]
    · refine ⟨Or.inr ⟨by omega, by simp [classifyTwoCell, h], by simp [boundaryWord, h]⟩, ?_⟩
      simp [boundaryWord, h, expSum]
  · intro n hn
    unfold choose2
    set m := n - 2
    have hm1 : n - 1 = m + 1 := by omega
    rw [hm1]
    have hmul : (m + 1) * (m + 1 - 1) = 2 * m + m * (m - 1) := by
      cases m with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_add_div (by decide : 0 < 2)]
