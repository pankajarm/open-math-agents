import OMAStatements.S_mo_71128
import Mathlib

open OMA.S_mo_71128 in
theorem OMA.aux71128 {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ) (size : S → ℕ)
    (f : Op → ℕ → ℝ) (ops : List Op) (o : Op) : ∀ s : S,
    run step s (ops ++ [o]) = step (run step s ops) o ∧
    totalTime step time s (ops ++ [o]) = totalTime step time s ops + time (run step s ops) o ∧
    totalBound step size f s (ops ++ [o]) = totalBound step size f s ops + f o (size (run step s ops)) := by
  induction ops with
  | nil => intro s; simp [run, totalTime, totalBound]
  | cons p ps ih =>
    intro s
    obtain ⟨h1, h2, h3⟩ := ih (step s p)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.cons_append, run]; exact h1
    · simp only [List.cons_append, totalTime, run]; rw [h2]; ring
    · simp only [List.cons_append, totalBound, run]; rw [h3]; ring

open OMA.S_mo_71128 in
theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S Op s₀ step time size f C D hyp
  let V : S → Set ℝ := fun s => {v | ∃ ops : List Op, run step s₀ ops = s ∧
    v = C * totalBound step size f s₀ ops + D - totalTime step time s₀ ops}
  have hV : ∀ s, ∀ v ∈ V s, 0 ≤ v := by
    rintro s v ⟨ops, -, rfl⟩
    linarith [hyp ops]
  have hB : ∀ s, BddBelow (V s) := fun s => ⟨0, fun v hv => hV s v hv⟩
  refine ⟨fun s => sInf (V s), fun s => Real.sInf_nonneg (hV s), ?_, ?_⟩
  · apply csInf_le (hB s₀)
    exact ⟨[], rfl, by simp [totalBound, totalTime]⟩
  · intro ops o
    have hne : (V (run step s₀ ops)).Nonempty := ⟨_, ops, rfl, rfl⟩
    have key : ∀ v ∈ V (run step s₀ ops),
        sInf (V (step (run step s₀ ops) o)) ≤ v + C * f o (size (run step s₀ ops))
          - time (run step s₀ ops) o := by
      rintro v ⟨ops', hrun, rfl⟩
      obtain ⟨h1, h2, h3⟩ := OMA.aux71128 step time size f ops' o s₀
      apply csInf_le (hB _)
      refine ⟨ops' ++ [o], by rw [h1, hrun], ?_⟩
      rw [h2, h3, hrun]; ring
    have : sInf (V (step (run step s₀ ops) o)) - C * f o (size (run step s₀ ops))
        + time (run step s₀ ops) o ≤ sInf (V (run step s₀ ops)) :=
      le_csInf hne fun v hv => by linarith [key v hv]
    show time (run step s₀ ops) o + (sInf (V (step (run step s₀ ops) o)) - sInf (V (run step s₀ ops)))
      ≤ C * f o (size (run step s₀ ops))
    linarith
