import OMAStatements.S_mo_215343
import Mathlib

namespace OMA.P215343

open OMA.S_mo_215343

theorem bound {α : Type} [DecidableEq α] (P : α → α → Prop) (f : α → ℕ) (m : ℕ)
    (hf : ∀ s, f s < m) (hP : ∀ s t, f s = f t → P s t) (S : Finset α)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ P s t) : S.card ≤ m := by
  calc S.card ≤ (Finset.range m).card :=
        Finset.card_le_card_of_injOn f (fun s _ => by simp [hf])
          (fun s hs t ht h => by
            by_contra hne
            exact hS s hs t ht hne (hP s t h))
    _ = m := by simp

def cls2 (s : Fin (2 * 2 - 1) → Bool) : ℕ :=
  (if countArray 2 s 0 = 0 then 2 else 0) + (if countArray 2 s 1 = 0 then 1 else 0)

def cls3n (a b c : ℕ) : ℕ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then 0 else if a = 0 ∧ b = 0 then 1 else if a = 0 then 2
  else if b = 0 ∧ c = 0 then 3 else if b = 0 then 4 else if c = 0 then 5
  else if a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 then 6 else if a = 3 ∧ b = 3 ∧ c = 3 then 9
  else if a = 3 then 8 else 7

def cls3 (s : Fin (2 * 3 - 1) → Bool) : ℕ :=
  cls3n (countArray 3 s 0) (countArray 3 s 1) (countArray 3 s 2)

theorem t1 : ∀ s t : Fin (2 * 3 - 1) → Bool, cls3 s = cls3 t → ∀ i : Fin 3,
    countArray 3 s i ≤ 2 * countArray 3 t i ∧ countArray 3 t i ≤ 2 * countArray 3 s i := by
  decide

theorem t2 : ∀ s t : Fin (2 * 2 - 1) → Bool, cls2 s = cls2 t → ∀ i : Fin 2,
    countArray 2 s i ≤ 2 * countArray 2 t i ∧ countArray 2 t i ≤ 2 * countArray 2 s i := by
  decide

theorem f3 : ∀ s : Fin (2 * 3 - 1) → Bool, cls3 s < 10 := by decide

theorem f2 : ∀ s : Fin (2 * 2 - 1) → Bool, cls2 s < 4 := by decide

def S1 : Finset (Fin (2 * 1 - 1) → Bool) := Finset.univ

def S2 : Finset (Fin (2 * 2 - 1) → Bool) :=
  {![false, false, false], ![false, false, true], ![true, false, false], ![false, true, false]}

def S3 : Finset (Fin (2 * 3 - 1) → Bool) :=
  {![false, false, false, false, false], ![false, false, false, false, true],
   ![false, false, false, true, false], ![true, false, false, false, false],
   ![true, false, false, false, true], ![false, true, false, false, false],
   ![false, false, true, false, false], ![false, false, true, true, true],
   ![true, true, true, false, false], ![true, true, true, true, true]}

theorem i1 : ∀ s ∈ S1, ∀ t ∈ S1, s ≠ t → ¬ ∀ i : Fin 1,
    countArray 1 s i ≤ 2 * countArray 1 t i ∧ countArray 1 t i ≤ 2 * countArray 1 s i := by
  decide

theorem i2 : ∀ s ∈ S2, ∀ t ∈ S2, s ≠ t → ¬ ∀ i : Fin 2,
    countArray 2 s i ≤ 2 * countArray 2 t i ∧ countArray 2 t i ≤ 2 * countArray 2 s i := by
  decide

theorem i3 : ∀ s ∈ S3, ∀ t ∈ S3, s ≠ t → ¬ ∀ i : Fin 3,
    countArray 3 s i ≤ 2 * countArray 3 t i ∧ countArray 3 t i ≤ 2 * countArray 3 s i := by
  decide

end OMA.P215343

open OMA.S_mo_215343 OMA.P215343 in
theorem OMA.solution : type_of% @OMA.S_mo_215343.main := by
  refine ⟨⟨⟨S1, i1, by decide⟩, ?_⟩, ⟨⟨S2, i2, by decide⟩, ?_⟩, ⟨⟨S3, i3, by decide⟩, ?_⟩⟩
  · rintro k ⟨S, -, rfl⟩
    exact (Finset.card_le_univ S).trans (by decide)
  · rintro k ⟨S, hS, rfl⟩
    exact bound (Match 2) cls2 4 f2 t2 S hS
  · rintro k ⟨S, hS, rfl⟩
    exact bound (Match 3) cls3 10 f3 t1 S hS

