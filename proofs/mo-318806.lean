import OMAStatements.S_mo_318806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if s < 1 ∧ 1 ≤ t then 1/2 else if i = j then 1 else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp only
    split_ifs <;> norm_num
  · intro s t _ i
    dsimp only
    cases i <;> simp
  · intro t i j
    have : ¬ (t < 1 ∧ 1 ≤ t) := fun h => absurd h.2 (not_le.mpr h.1)
    simp [this]
  · intro s u t hsu hut i j
    by_cases h1 : s < 1 ∧ 1 ≤ u
    · have h2 : s < 1 ∧ 1 ≤ t := ⟨h1.1, le_trans h1.2 hut⟩
      have h3 : ¬ (u < 1 ∧ 1 ≤ t) := fun h => absurd h1.2 (not_le.mpr h.1)
      cases i <;> cases j <;> simp [h1, h2, h3]
    · by_cases h3 : u < 1 ∧ 1 ≤ t
      · have h2 : s < 1 ∧ 1 ≤ t := ⟨lt_of_le_of_lt hsu h3.1, h3.2⟩
        cases i <;> cases j <;> simp [h1, h2, h3]
      · have h2 : ¬ (s < 1 ∧ 1 ≤ t) := by
          rintro ⟨ha, hb⟩
          by_cases hu : 1 ≤ u
          · exact h1 ⟨ha, hu⟩
          · exact h3 ⟨not_le.mp hu, hb⟩
        cases i <;> cases j <;> simp [h1, h2, h3]
  · intro hc
    change ContinuousAt (fun t : ℝ => if (0:ℝ) < 1 ∧ 1 ≤ t then (1:ℝ)/2 else if false = true then 1 else 0) 1 at hc
    have hval : (fun t : ℝ => if (0:ℝ) < 1 ∧ 1 ≤ t then (1:ℝ)/2 else if false = true then 1 else 0) 1 = 1/2 := by
      norm_num
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
    simp only [hval] at h1
    have h2 : Filter.Tendsto (fun t : ℝ => if (0:ℝ) < 1 ∧ 1 ≤ t then (1:ℝ)/2 else if false = true then 1 else 0)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : ¬ (1:ℝ) ≤ t := not_le.mpr ht
      simp [this]
    have := tendsto_nhds_unique h1 h2
    norm_num at this
