import OMAStatements.S_mo_513919_c2
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_513919_c2

theorem OMA.solution : type_of% @OMA.S_mo_513919_c2.main := by
  intro M O inst E code level A lam p hsep inj ext cof abs
  refine ⟨Delta.someIn 1 p, ?_⟩
  intro a t ht X seg
  have reduce (k : O) (hk : t < k) (hl : k < lam) (ha : A k) (b : M) :
      (E b X ∧ sat E (push b (fun _ => level k)) (.someIn 1 p)) ↔
        ∃ i, a ≤ i ∧ i ≤ t ∧ A i ∧ b = code i := by
    constructor
    · rintro ⟨hb, hs⟩
      obtain ⟨i, hi, ht', rfl⟩ := (seg b).mp hb
      exact ⟨i, hi, ht', (abs k ha hl i (lt_of_le_of_lt ht' hk)).mpr hs, rfl⟩
    · rintro ⟨i, hi, ht', hA, rfl⟩
      exact ⟨(seg _).mpr ⟨i, hi, ht', rfl⟩,
        (abs k ha hl i (lt_of_le_of_lt ht' hk)).mp hA⟩
  refine ⟨cof t ht, ?_⟩
  obtain ⟨k, hk, hl, ha⟩ := cof t ht
  obtain ⟨Y, hY⟩ := hsep X (fun _ => level k) (.someIn 1 p)
  have spec := fun b => (hY b).trans (reduce k hk hl ha b)
  refine ⟨Y, ⟨spec, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [spec]
    constructor
    · rintro ⟨j, hj, _, hA, he⟩
      have eq := inj he
      subst j
      exact ⟨hj, hA⟩
    · rintro ⟨h, hA⟩
      exact ⟨i, h, hi, hA, rfl⟩
  · intro r hr hu hA b
    exact (spec b).trans (reduce r hr hu hA b).symm
  · intro Z hz
    exact ext Z Y fun b => (hz.1 b).trans (spec b).symm
