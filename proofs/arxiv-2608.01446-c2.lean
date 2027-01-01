import OMAStatements.S_arxiv_2608_01446_c2
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Real.Basic

open OMA.S_arxiv_2608_01446_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01446_c2.main := by
  intro X inst h δ N U _ cover conn osc
  let cell := fun x => Classical.choose (cover x)
  have into (x : X) : x ∈ U (cell x) := Classical.choose_spec (cover x)
  let d := fun A : Deep h δ => Classical.choose A.property
  let z := fun B : NearZeros h δ => Classical.choose B.property
  have hd (A : Deep h δ) :
      δ < h (d A) ∧ A.val = connectedComponentIn {y | h y ≠ 0} (d A) :=
    Classical.choose_spec A.property
  have hz (B : NearZeros h δ) :
      h (z B) = 0 ∧ B.val = connectedComponentIn {y | h y ≤ δ} (z B) :=
    Classical.choose_spec B.property
  have nz (A : Deep h δ) : U (cell (d A)) ⊆ {y | h y ≠ 0} := by
    intro y hy ey
    have b := osc _ _ (into (d A)) y hy
    rw [ey, zero_add] at b
    exact (not_le.mpr (hd A).1) b
  have lo (B : NearZeros h δ) : U (cell (z B)) ⊆ {y | h y ≤ δ} := by
    intro y hy
    have b := osc _ y hy _ (into (z B))
    rw [(hz B).1, zero_add] at b
    exact b
  have diff (A : Deep h δ) (B : NearZeros h δ) : cell (d A) ≠ cell (z B) := by
    intro e
    have hy := into (z B)
    rw [← e] at hy
    exact nz A hy (hz B).1
  refine ⟨⟨Sum.elim (fun A => cell (d A)) (fun B => cell (z B)), ?_⟩⟩
  intro a b he
  cases a with
  | inl A =>
    cases b with
    | inl A' =>
      change cell (d A) = cell (d A') at he
      have hy := into (d A')
      rw [← he] at hy
      apply congrArg Sum.inl
      apply Subtype.ext
      rw [(hd A).2, (hd A').2]
      exact connectedComponentIn_eq
        ((conn _).subset_connectedComponentIn (into (d A)) (nz A) hy)
    | inr B => exact (diff A B he).elim
  | inr B =>
    cases b with
    | inl A => exact (diff A B he.symm).elim
    | inr B' =>
      change cell (z B) = cell (z B') at he
      have hy := into (z B')
      rw [← he] at hy
      apply congrArg Sum.inr
      apply Subtype.ext
      rw [(hz B).2, (hz B').2]
      exact connectedComponentIn_eq
        ((conn _).subset_connectedComponentIn (into (z B)) (lo B) hy)
