import OMAStatements.S_mo_462776_c2
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Data.Countable.Basic

open OMA.S_mo_462776_c2

theorem OMA.solution : type_of% @OMA.S_mo_462776_c2.main := by
  classical
  intro S R _ _ _ φ q hq fg C D _ _ Z base injective spec
  obtain ⟨F,onto⟩ := exists_surjective_nat (List S)
  let good (n : ℕ) := ∀ y, zeroLocus (F n) y → Z y = 0
  let E (n : ℕ) := if good n then (F n).map φ else [1]
  have compare (n : ℕ) (x : Pt R) :
      zeroLocus (E n) x ↔ good n ∧ zeroLocus (F n) (q x) := by
    by_cases hn : good n
    · simp only [E, if_pos hn, hn, true_and]
      constructor
      · intro he s hs
        exact (hq x s).mpr (he _ (List.mem_map.mpr ⟨s,hs,rfl⟩))
      · intro he t ht
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact (hq x s).mp (he s hs)
    · simp only [E, if_neg hn, hn, false_and, iff_false]
      intro he
      exact x.property.one_notMem (he 1 (by simp))
  refine ⟨E,fun x => ?_⟩
  constructor
  · intro hx
    have hz : Z (q x) = 0 := injective x (hx.trans (map_zero (base x)).symm)
    obtain ⟨L,hL⟩ := fg (q x)
    obtain ⟨n,rfl⟩ := onto L
    refine ⟨n,(compare n x).mpr ⟨?_, (hL _).mpr le_rfl⟩⟩
    exact fun y hy => spec _ _ ((hL y).mp hy) hz
  · rintro ⟨n,hn⟩
    obtain ⟨hgood,hy⟩ := (compare n x).mp hn
    rw [hgood (q x) hy, map_zero]
