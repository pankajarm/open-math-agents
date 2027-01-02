import OMAStatements.S_mo_101611_c2
open OMA.S_mo_101611_c2 Set Metric

private lemma box_good {n : ℕ} (s : Set (Fin n)) : Good s := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨{x | ∀ i, x i ∈ ball (b.1 i) (b.2 i)}, ?_, rfl⟩
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_apply i)
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      exact hb.1
    · intro hx
      exact ⟨(x, fun _ => 1), hx, fun i => mem_ball_self zero_lt_one⟩
  · intro J hJ W hW
    obtain ⟨x, hx⟩ := hW
    let C := fun i => ∀ b ∈ J, (0 : ℂ) ∈ ball (b.1 i) (b.2 i)
    let z : Point n := fun i => if C i then 0 else x i
    have coords (b) (hb : b ∈ J) (i) : z i ∈ ball (b.1 i) (b.2 i) := by
      by_cases h : C i
      · simpa only [z, if_pos h] using h b hb
      · simpa only [z, if_neg h] using (mem_iInter₂.mp hx b hb).2 i
    have star : StarConvex ℝ z W := by
      intro y hy a d ha hd had
      obtain ⟨c,hc⟩ := hJ
      obtain ⟨i,hi,hy0⟩ := (mem_iInter₂.mp hy c hc).1
      have h0 : C i := by
        intro b hb
        simpa only [hy0] using (mem_iInter₂.mp hy b hb).2 i
      refine mem_iInter₂.mpr fun b hb => ⟨⟨i, hi, ?_⟩, ?_⟩
      · simp [z, h0, hy0]
      · intro j
        exact convex_ball (b.1 j) (b.2 j) (coords b hb j) ((mem_iInter₂.mp hy b hb).2 j) ha hd had
    exact ⟨⟨z, star.mem ⟨x, hx⟩, star⟩, star.contractibleSpace ⟨x, hx⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_101611_c2.main := by
  intro n s
  refine ⟨box_good s, fun i _ => box_good _, ?_⟩
  intro b
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨⟨i, hi, h⟩, hp⟩
    exact ⟨i, hi, ⟨i, rfl, h⟩, hp⟩
  · rintro ⟨i, hi, ⟨j, hj, h⟩, hp⟩
    have he : j = i := hj
    exact ⟨⟨j, he.symm ▸ hi, h⟩, hp⟩
