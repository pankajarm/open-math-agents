import OMAStatements.S_mo_93151
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_93151.main := by
  intro X _ _ f hf
  have hc : IsClosed {x : X | f x = x} := isClosed_eq hf continuous_id
  refine ⟨hc, fun _ => hc.isCompact, fun _ hiso => ?_⟩
  have hK : IsCompact {x : X | f x = x} := hc.isCompact
  choose! U hU hUx using hiso
  obtain ⟨t, htb, htf, hcov⟩ := hK.elim_finite_subcover_image (b := {x : X | f x = x}) (c := U)
    (fun x hx => hU x hx) (fun x hx => Set.mem_iUnion₂.2 ⟨x, hx, by
      have := (hUx x hx).symm ▸ Set.mem_singleton x
      exact this.1⟩)
  refine htf.subset ?_
  intro y hy
  have := hcov hy
  rw [Set.mem_iUnion₂] at this
  obtain ⟨x, hxt, hyU⟩ := this
  have : y ∈ U x ∩ {x : X | f x = x} := ⟨hyU, hy⟩
  rw [hUx x (htb hxt)] at this
  rw [Set.mem_singleton_iff.1 this]
  exact hxt
