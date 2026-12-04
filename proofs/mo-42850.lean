import OMAStatements.S_mo_42850
import Mathlib

noncomputable def lft42850 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 1 1]
noncomputable def rgt42850 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1]

lemma key42850 (p : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (hp : OMA.S_mo_42850.fits (n := 1) lft42850 rgt42850 p) :
    1 ≤ OMA.S_mo_42850.edgeLength p 0 := by
  obtain ⟨s, -, hs⟩ := hp 0
  obtain ⟨r, -, hr⟩ := hp 1
  unfold OMA.S_mo_42850.edgeLength
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [hs, hr, EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  simp [lft42850, rgt42850, Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  have H := h 1 one_pos lft42850 rgt42850 (by
    intro i h0 h1
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1)
  have crit : ∃ p t, OMA.S_mo_42850.critical lft42850 rgt42850 p t := by
    refine ⟨lft42850, 1, ?_, ?_, ?_⟩
    · intro i
      exact ⟨0, by simp, by simp⟩
    · intro i
      fin_cases i
      simp [OMA.S_mo_42850.edgeLength, lft42850, EuclideanSpace.dist_eq, Fin.sum_univ_two,
        ]
    · intro other hb i
      fin_cases i
      exact le_antisymm (hb.2 0) (key42850 other hb.1)
  obtain ⟨q, hq, huniq⟩ := H.2 crit
  have mm : ∀ p, OMA.S_mo_42850.fits (n := 1) lft42850 rgt42850 p →
      (∀ i, OMA.S_mo_42850.edgeLength p i = 1) →
      OMA.S_mo_42850.minimax lft42850 rgt42850 (p, 1) := by
    intro p hp he
    refine ⟨⟨hp, fun i => (he i).le⟩, ?_⟩
    intro p' t hb
    exact (key42850 p' hb.1).trans (hb.2 0)
  have e1 := huniq (lft42850, 1) (mm _ (fun i => ⟨0, by simp, by simp⟩) (by
    intro i; fin_cases i
    simp [OMA.S_mo_42850.edgeLength, lft42850, EuclideanSpace.dist_eq, Fin.sum_univ_two,
        ]))
  have e2 := huniq (rgt42850, 1) (mm _ (fun i => ⟨1, by simp, by simp⟩) (by
    intro i; fin_cases i
    simp [OMA.S_mo_42850.edgeLength, rgt42850, EuclideanSpace.dist_eq, Fin.sum_univ_two,
        ]))
  have : lft42850 = rgt42850 := by
    have := e1.trans e2.symm
    exact congrArg Prod.fst this
  have h0 := congrFun this 0
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
  simp [lft42850, rgt42850] at this
