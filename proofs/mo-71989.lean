import OMAStatements.S_mo_71989

open OMA.S_mo_71989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71989.main) := by
  intro h
  let γ : Curve := ![fun t => t, fun _ => 0, fun t => -(t ^ 2 / 2)]
  have hd2 : ∀ s : ℝ, deriv (fun t : ℝ => -(t ^ 2 / 2)) s = -s := by
    intro s
    have : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-((2 : ℕ) * s ^ (2 - 1) / 2)) s :=
      ((hasDerivAt_pow 2 s).div_const 2).neg
    rw [this.deriv]
    norm_num
  have hv : ∀ s, velocity γ s = ![1, 0, -s] := by
    intro s
    funext i
    fin_cases i
    · simp [velocity, γ]
    · simp [velocity, γ]
    · simp [velocity, γ, hd2]
  have ha : ∀ t, acceleration γ t = ![0, 0, -1] := by
    intro t
    funext i
    fin_cases i
    · simp [acceleration, hv]
    · simp [acceleration, hv]
    · simp [acceleration, hv]
  have hsmooth : ∀ i : Fin 3, ContDiffOn ℝ ⊤ (γ i) Set.univ := by
    intro i
    fin_cases i
    · exact contDiff_id.contDiffOn
    · exact contDiff_const.contDiffOn
    · exact ((contDiff_id.pow 2).div_const 2).neg.contDiffOn
  have hne : ∀ t ∈ (Set.univ : Set ℝ), velocity γ t ≠ 0 := by
    intro t _ h0
    have := congrFun h0 0
    simp [hv] at this
  have key := h Set.univ γ isOpen_univ Set.ordConnected_univ Set.univ_nonempty hsmooth hne
  have hrail : RailLaw Set.univ γ := by
    intro t _
    refine ⟨0, by simp [dot], ?_⟩
    intro i
    rw [ha]
    fin_cases i <;> simp [gravity]
  have hpost := key.mpr hrail 0 (Set.mem_univ _) 2
  rw [ha, hv] at hpost
  simp [dot, gravity] at hpost
