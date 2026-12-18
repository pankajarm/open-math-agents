import OMAStatements.S_mo_289889
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hG hhom hGx
  constructor
  · constructor
    · rintro ⟨hx0, t, ht, ha⟩
      choose m hm using ha
      refine ⟨m, 1/t, ?_, by positivity, ?_⟩
      · intro hm0
        apply hx0
        funext i
        have h := hm i
        rw [hm0] at h
        simp only [Pi.zero_apply, Int.cast_zero, mul_eq_zero] at h
        rcases h with h | h
        · exact absurd h ht.ne'
        · exact h
      · have hm' : (fun j => (m j : ℝ)) = fun j => t * x j := funext fun j => (hm j).symm
        rw [hm', hhom, ← hGx]
        funext i
        show G x i = 1 / t * (t * G x i)
        field_simp
    · rintro ⟨m, s, hm0, hs, hF⟩
      have hx : x = fun i => s * (m i : ℝ) := by
        apply hG
        rw [hGx, hF, hhom]
      refine ⟨?_, 1/s, by positivity, fun i => ⟨m i, ?_⟩⟩
      · intro h0
        apply hm0
        funext i
        have h := congrFun hx i
        rw [h0] at h
        simp only [Pi.zero_apply] at h
        have h' : (m i : ℝ) = 0 := by
          rcases mul_eq_zero.mp h.symm with h2 | h2
          · exact absurd h2 hs.ne'
          · exact h2
        exact_mod_cast h'
      · rw [hx]
        field_simp
  · constructor
    · rintro ⟨hx0, t, ht, ha⟩
      refine ⟨hx0, 1/t, by positivity, fun i => ?_⟩
      obtain ⟨a, ha⟩ := ha i
      refine ⟨a, 1, one_pos, ?_⟩
      rw [← ha]
      field_simp
      simp
    · rintro ⟨hx0, s, hs, h⟩
      choose a b hb hab using h
      have hP : 0 < ∏ j, (b j : ℝ) := Finset.prod_pos (fun j _ => by exact_mod_cast hb j)
      refine ⟨hx0, (∏ j, (b j : ℝ)) / s, div_pos hP hs, fun i => ?_⟩
      refine ⟨a i * ∏ j ∈ Finset.univ.erase i, (b j : ℤ), ?_⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (b j : ℝ)) (Finset.mem_univ i)]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
      linear_combination (∏ j ∈ Finset.univ.erase i, (b j : ℝ)) * hab i
