import OMAStatements.S_mo_383872_c2
import Mathlib

namespace W1_mo_383872

open OMA.S_mo_383872_c2

lemma sum_ones (a j : ℕ) (hj : j ≤ a) : ∑ i ∈ Finset.range j, kk a i = j := by
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [kk]
    rw [if_neg (by omega)]

lemma total (a : ℕ) : ∑ i ∈ Finset.range (a + 1), kk a i = a + 2 := by
  rw [Finset.sum_range_succ, sum_ones a a le_rfl]
  simp [kk]

lemma s1 (a : ℕ) (ha : 1 ≤ a) : S1 (a + 1) (kk a) := by
  intro m hm
  rw [total] at hm
  by_cases h1 : m ≤ a
  · exact ⟨Finset.range m, Finset.range_subset_range.2 (by omega), sum_ones a m h1⟩
  by_cases h2 : m = a + 1
  · refine ⟨insert a (Finset.range (a - 1)), ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi ⊢
      omega
    · rw [Finset.sum_insert (by simp), sum_ones a (a - 1) (by omega)]
      simp [kk]
      omega
  · exact ⟨Finset.range (a + 1), le_rfl, by rw [total]; omega⟩

def Q : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}

lemma bad (u v : ℤ × ℤ) (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v)
    (h1 : (2 : ℤ) ∣ u.1 + v.1) (h2 : (2 : ℤ) ∣ u.2 + v.2) : False := by
  simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp_all

lemma fails (a : ℕ) (A : Finset (ℤ × ℤ)) (hAQ : A ⊆ Q) (hA : A.card = a + 2)
    (h : S2d (a + 1) (kk a)) : False := by
  obtain ⟨f, -, hf⟩ := h A (by rw [hA, total])
  obtain ⟨hc, hd1, hd2⟩ := hf a (by omega)
  simp only [kk] at hc hd1 hd2
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.1 hc
  rw [he, Finset.sum_pair huv] at hd1 hd2
  have hu : u ∈ A := (Finset.mem_filter.1 (he ▸ Finset.mem_insert_self u {v})).1
  have hv : v ∈ A := (Finset.mem_filter.1 (he ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self v))).1
  exact bad u v (hAQ hu) (hAQ hv) huv (by simpa using hd1) (by simpa using hd2)

lemma works (a : ℕ) (ha : 3 ≤ a) : S2d (a + 1) (kk a) := by
  classical
  intro A hA
  rw [total] at hA
  have hc : (Finset.univ : Finset (ZMod 2 × ZMod 2)).card < A.card := by
    rw [hA, Finset.card_univ]; simp; omega
  obtain ⟨x, hx, y, hy, hxy, hpar⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun z : ℤ × ℤ => ((z.1 : ZMod 2), (z.2 : ZMod 2))) (fun _ _ => Finset.mem_univ _)
  simp only [Prod.mk.injEq] at hpar
  have p1 := (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 2).1 hpar.1
  have p2 := (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 2).1 hpar.2
  push_cast at p1 p2
  set B := (A.erase x).erase y with hBdef
  have hyx : y ∈ A.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hB : B.card = a := by
    rw [hBdef, Finset.card_erase_of_mem hyx, Finset.card_erase_of_mem hx, hA]; omega
  let g : B ≃ Fin a := B.equivFin.trans (finCongr hB)
  let f : ℤ × ℤ → ℕ := fun z => if h : z ∈ B then (g ⟨z, h⟩ : ℕ) else a
  have hfB : ∀ z (h : z ∈ B), f z = (g ⟨z, h⟩ : ℕ) := fun z h => dif_pos h
  have hfnB : ∀ z, z ∉ B → f z = a := fun z h => dif_neg h
  have hBA : ∀ z, z ∈ B → z ∈ A := fun z h =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
  have hxB : x ∉ B := fun h => by
    rw [hBdef] at h
    exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
  have hyB : y ∉ B := fun h => by
    rw [hBdef] at h
    exact (Finset.mem_erase.1 h).1 rfl
  refine ⟨f, ?_, ?_⟩
  · intro z _
    by_cases h : z ∈ B
    · rw [hfB z h]; have := (g ⟨z, h⟩).2; omega
    · rw [hfnB z h]; omega
  intro i hi
  by_cases hia : i = a
  · subst hia
    have he : A.filter (fun z => f z = i) = {x, y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hfz⟩
        by_cases h : z ∈ B
        · rw [hfB z h] at hfz; have := (g ⟨z, h⟩).2; omega
        · by_contra hne
          push Not at hne
          exact h (Finset.mem_erase.2 ⟨hne.2, Finset.mem_erase.2 ⟨hne.1, hz⟩⟩)
      · rintro (rfl | rfl)
        · exact ⟨hx, hfnB _ hxB⟩
        · exact ⟨hy, hfnB _ hyB⟩
    rw [he, Finset.card_pair hxy, Finset.sum_pair hxy]
    simp only [kk, Prod.fst_add, Prod.snd_add]
    refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> omega
  · have hia' : i < a := by omega
    set w : B := g.symm ⟨i, hia'⟩ with hw
    have he : A.filter (fun z => f z = i) = {(w : ℤ × ℤ)} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hfz⟩
        by_cases h : z ∈ B
        · rw [hfB z h] at hfz
          have : g ⟨z, h⟩ = ⟨i, hia'⟩ := Fin.ext hfz
          rw [hw, ← this, Equiv.symm_apply_apply]
        · rw [hfnB z h] at hfz; omega
      · rintro rfl
        refine ⟨hBA _ w.2, ?_⟩
        rw [hfB _ w.2]
        simp [hw]
    rw [he, Finset.card_singleton]
    simp only [kk, if_neg hia]
    exact ⟨trivial, by simp, by simp⟩

end W1_mo_383872

open W1_mo_383872 OMA.S_mo_383872_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_383872_c2.main := by
  intro a
  refine ⟨s1 a, ⟨fun h => ?_, works a⟩⟩
  by_contra hlt
  push Not at hlt
  interval_cases a
  · exact fails 0 {(0, 0), (1, 0)} (by decide) (by decide) h
  · exact fails 1 {(0, 0), (1, 0), (0, 1)} (by decide) (by decide) h
  · exact fails 2 Q le_rfl (by decide) h
