import OMAStatements.S_mo_386891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386891.main := by
  intro C V _ I s t H D h d speed hH hI hdec
  classical
  have key : ∀ c ∈ I, (d (t c) - d (s c)) / (h (t c) - h (s c)) = D c / H c := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := hI c hc
    rw [h2, h3, mul_div_mul_left _ _ h1.ne']
  constructor
  · constructor
    · intro hD
      have : ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ I, ε * H c ≤ D c := by
        let f : V × V → ℝ := fun p => (d p.2 - d p.1) / (h p.2 - h p.1)
        let P : Finset (V × V) := Finset.univ.filter (fun p => ∃ c ∈ I, s c = p.1 ∧ t c = p.2)
        have hmem : ∀ c ∈ I, (s c, t c) ∈ P := by
          intro c hc
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨c, hc, rfl, rfl⟩
        by_cases hP : P.Nonempty
        · obtain ⟨p, hp, hmin⟩ := P.exists_min_image f hP
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨c0, hc0, e1, e2⟩ := hp
          have hf : f p = D c0 / H c0 := by
            simp only [f, ← e1, ← e2]
            exact key c0 hc0
          refine ⟨f p, ?_, ?_⟩
          · rw [hf]; exact div_pos (hD c0 hc0) (hH c0)
          · intro c hc
            have := hmin _ (hmem c hc)
            have e : f (s c, t c) = D c / H c := key c hc
            rw [e] at this
            exact (le_div_iff₀ (hH c)).1 this
        · exact ⟨1, one_pos, fun c hc => absurd ⟨_, hmem c hc⟩ hP⟩
      obtain ⟨ε, hε, hb⟩ := this
      refine ⟨ε, hε, fun c => ?_⟩
      obtain ⟨n, u, w, hu, e1, e2⟩ := hdec c
      rw [e1, e2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hb _ (hu i).1) (hu i).2
      linarith
    · rintro ⟨ε, hε, hb⟩ c _
      exact lt_of_lt_of_le (mul_pos hε (hH c)) (hb c)
  · constructor
    · rintro hD x y ⟨c, hc, rfl, rfl⟩
      obtain ⟨h1, _, h3⟩ := hI c hc
      have := mul_pos h1 (hD c hc)
      linarith
    · intro hm c hc
      obtain ⟨h1, _, h3⟩ := hI c hc
      have := hm _ _ ⟨c, hc, rfl, rfl⟩
      have h4 : 0 < speed c * D c := by linarith
      exact pos_of_mul_pos_right h4 h1.le
