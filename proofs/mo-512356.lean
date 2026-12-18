import OMAStatements.S_mo_512356

open OMA.S_mo_512356 in
theorem W40_eq_const (A : Type) (z : A) (p : Chart A) (a : A)
    (hx : ∀ i, p.x i = if i = 0 then a else z) (hy : ∀ i, p.y i = z) :
    p = constantChart z a := by
  cases p
  simp only [constantChart, Chart.mk.injEq]
  exact ⟨funext hx, funext hy⟩

open OMA.S_mo_512356 in
theorem W40_part1 (A : Type) (z : A) (mul : A → A → A) (p q : Chart A) :
    glue z mul p q ↔ ∃ a, mul a a = z ∧ p = constantChart z a ∧ q = constantChart z a := by
  constructor
  · rintro ⟨-, -, hpx, hqx, hqy, hm⟩
    have hpy : ∀ i, p.y i = z := fun i => by simpa using hm (i+1)
    have hp0 : p.x 0 = q.x 0 := by simpa using hpx 0
    refine ⟨p.x 0, by simpa using hm 0, ?_, ?_⟩
    · refine W40_eq_const A z p _ (fun i => ?_) hpy
      rw [hpx i, hp0]
    · refine W40_eq_const A z q _ (fun i => ?_) hqy
      cases i with
      | zero => simp [hp0]
      | succ n => simp [hqx n]
  · rintro ⟨a, ha, rfl, rfl⟩
    refine ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have : i ≠ 0 := by omega
      simp [constantChart, this]
    · have : i ≠ 0 := by omega
      simp [constantChart, this]
    · simp [constantChart]
    · simp [constantChart]
    · simp [constantChart]
    · cases i with
      | zero => simp [constantChart, ha]
      | succ n => simp [constantChart]

open OMA.S_mo_512356 in
theorem OMA.solution : type_of% @OMA.S_mo_512356.main := by
  refine ⟨W40_part1, ?_⟩
  intro A z u add mul hu h1 h2 h3 h4
  refine ⟨constantChart (z,z) (z,u), (W40_part1 _ _ _ _ _).2 ⟨(z,u), ?_, rfl, rfl⟩, ?_⟩
  · simp [dualMul, h2, h3, h4, h1]
  · simp [constantChart, hu]
