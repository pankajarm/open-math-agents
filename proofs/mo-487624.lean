import OMAStatements.S_mo_487624

open OMA.S_mo_487624

private lemma part1 (f : Poly2) : IsSingularAtOrigin f ↔ VanishesOrder f 2 := by
  simp only [IsSingularAtOrigin, VanishesOrder, dx, dy]
  constructor
  · rintro ⟨h00, h10, h01⟩ i j hij
    have h10' : f 1 0 = 0 := by simpa using h10
    have h01' : f 0 1 = 0 := by simpa using h01
    have hcases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · intro h
    refine ⟨h 0 0 (by omega), ?_, ?_⟩
    · simp [h 1 0 (by omega)]
    · simp [h 0 1 (by omega)]

private lemma blowup_polyAk {k : Nat} (hk : 3 ≤ k) :
    blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
  funext a b
  dsimp only [blowupChartX, polyAk]
  split
  · split <;> (try split) <;> (try split) <;> (try split) <;> (try rfl) <;> omega
  · split
    · omega
    · split
      · omega
      · rfl

private lemma part2 (k : Nat) (hk : 1 ≤ k) :
    HasMultiplicity (polyAk k) 2 ∧
    (3 ≤ k → blowupChartX (polyAk k) 2 = polyAk (k - 2)) ∧
    ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) := by
  refine ⟨?_, fun h3 => blowup_polyAk h3, ?_⟩
  · refine ⟨fun i j hij => ?_, 0, 2, rfl, by dsimp [polyAk]; decide⟩
    dsimp only [polyAk]
    split
    · omega
    · split
      · omega
      · rfl
  · induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h3 : 3 ≤ k
      · have hdiv : (k + 1) / 2 = (k - 2 + 1) / 2 + 1 := by omega
        rw [hdiv, iterBlowupX2, blowup_polyAk h3]
        exact ih (k - 2) (by omega) (by omega)
      · have h12 : k = 1 ∨ k = 2 := by omega
        rcases h12 with rfl | rfl
        · intro ⟨h00, _, _⟩
          simp [iterBlowupX2, blowupChartX, polyAk] at h00
        · intro ⟨_, h10, _⟩
          simp [iterBlowupX2, blowupChartX, polyAk, dx] at h10

private def polyD4 : Poly2 := fun i j => if i = 3 ∧ j = 0 then 1 else if i = 0 ∧ j = 3 then 1 else 0
private def polyE6 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 4 ∧ j = 0 then 1 else 0
private def polyE7 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 3 ∧ j = 1 then 1 else 0
private def polyE8 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 5 ∧ j = 0 then 1 else 0
private def polyX9 : Poly2 := fun i j => if i = 4 ∧ j = 0 then 1 else if i = 0 ∧ j = 4 then 1 else 0
private def polyJ10 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 6 ∧ j = 0 then 1 else 0

private lemma part3 :
    ∃ D4 E6 E7 E8 X9 J10 : Poly2,
      HasMultiplicity D4 3 ∧ ¬ IsSingularAtOrigin (blowupChartX D4 3) ∧
      HasMultiplicity E6 3 ∧ ¬ IsSingularAtOrigin (blowupChartX E6 3) ∧
      HasMultiplicity E7 3 ∧ HasMultiplicity (blowupChartX E7 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartX (blowupChartX E7 3) 2) ∧
      HasMultiplicity E8 3 ∧ HasMultiplicity (blowupChartX E8 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartY (blowupChartX E8 3) 2) ∧
      HasMultiplicity X9 4 ∧
      HasMultiplicity J10 3 ∧ HasMultiplicity (blowupChartX J10 3) 3 := by
  refine ⟨polyD4, polyE6, polyE7, polyE8, polyX9, polyJ10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasMultiplicity D4 3
    refine ⟨fun i j hij => by dsimp [polyD4]; split <;> (try split) <;> (try rfl) <;> omega,
      3, 0, rfl, by decide⟩
  · -- ¬ IsSingularAtOrigin (blowupChartX D4 3)
    intro ⟨h00, _, _⟩; simp [blowupChartX, polyD4] at h00
  · -- HasMultiplicity E6 3
    refine ⟨fun i j hij => by dsimp [polyE6]; split <;> (try split) <;> (try rfl) <;> omega,
      0, 3, rfl, by decide⟩
  · -- ¬ IsSingularAtOrigin (blowupChartX E6 3)
    intro ⟨_, h10, _⟩; simp [blowupChartX, polyE6, dx] at h10
  · -- HasMultiplicity E7 3
    refine ⟨fun i j hij => by dsimp [polyE7]; split <;> (try split) <;> (try rfl) <;> omega,
      0, 3, rfl, by decide⟩
  · -- HasMultiplicity (blowupChartX E7 3) 2
    refine ⟨fun i j hij => by
      dsimp [blowupChartX, polyE7]; split <;> (try split) <;> (try split) <;> (try rfl) <;> omega,
      1, 1, rfl, by decide⟩
  · -- ¬ IsSingularAtOrigin (blowupChartX (blowupChartX E7 3) 2)
    intro ⟨_, _, h01⟩; simp [blowupChartX, polyE7, dy] at h01
  · -- HasMultiplicity E8 3
    refine ⟨fun i j hij => by dsimp [polyE8]; split <;> (try split) <;> (try rfl) <;> omega,
      0, 3, rfl, by decide⟩
  · -- HasMultiplicity (blowupChartX E8 3) 2
    refine ⟨fun i j hij => by
      dsimp [blowupChartX, polyE8]; split <;> (try split) <;> (try split) <;> (try rfl) <;> omega,
      2, 0, rfl, by decide⟩
  · -- ¬ IsSingularAtOrigin (blowupChartY (blowupChartX E8 3) 2)
    intro ⟨_, _, h01⟩; simp [blowupChartY, blowupChartX, polyE8, dy] at h01
  · -- HasMultiplicity X9 4
    refine ⟨fun i j hij => by dsimp [polyX9]; split <;> (try split) <;> (try rfl) <;> omega,
      4, 0, rfl, by decide⟩
  · -- HasMultiplicity J10 3
    refine ⟨fun i j hij => by dsimp [polyJ10]; split <;> (try split) <;> (try rfl) <;> omega,
      0, 3, rfl, by decide⟩
  · -- HasMultiplicity (blowupChartX J10 3) 3
    refine ⟨fun i j hij => by
      dsimp [blowupChartX, polyJ10]; split <;> (try split) <;> (try split) <;> (try rfl) <;> omega,
      3, 0, rfl, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_487624.main :=
  ⟨part1, part2, part3⟩
