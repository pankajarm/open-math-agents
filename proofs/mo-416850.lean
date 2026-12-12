import OMAStatements.S_mo_416850
import Mathlib
-- Credit: @pankajarm

namespace OMA.Sol_mo_416850

/-- One extra point `none` whose neighbourhoods are cocountable; points `some r` are isolated. -/
def tight_top : TopologicalSpace (Option ℝ) where
  IsOpen U := none ∈ U → (Uᶜ).Countable
  isOpen_univ := fun _ => by simp
  isOpen_inter := fun U V hU hV h => by
    rw [Set.compl_inter]
    exact (hU h.1).union (hV h.2)
  isOpen_sUnion := fun S hS h => by
    obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.1 h
    exact (hS U hUS hU).mono (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hUS))

lemma isOpen_iff (U : Set (Option ℝ)) :
    @IsOpen _ tight_top U ↔ (none ∈ U → (Uᶜ).Countable) := Iff.rfl

lemma t2 : @T2Space _ tight_top := by
  letI := tight_top
  refine ⟨fun x y hxy => ?_⟩
  rcases x with _ | a <;> rcases y with _ | b
  · exact absurd rfl hxy
  · refine ⟨{some b}ᶜ, {some b}, ?_, ?_, by simp, by simp, ?_⟩
    · rw [isOpen_iff]; intro _; simp
    · rw [isOpen_iff]; intro h; simp at h
    · simp
  · refine ⟨{some a}, {some a}ᶜ, ?_, ?_, by simp, by simp, ?_⟩
    · rw [isOpen_iff]; intro h; simp at h
    · rw [isOpen_iff]; intro _; simp
    · simp
  · refine ⟨{some a}, {some b}, ?_, ?_, by simp, by simp, ?_⟩
    · rw [isOpen_iff]; intro h; simp at h
    · rw [isOpen_iff]; intro h; simp at h
    · simpa using hxy

lemma not_tight : ¬ @OMA.S_mo_416850.CountablyTight _ tight_top := by
  letI := tight_top
  intro h
  have hcl : (none : Option ℝ) ∈ closure (Set.range some) := by
    rw [mem_closure_iff]
    intro U hU hn
    by_contra hdis
    rw [Set.not_nonempty_iff_eq_empty] at hdis
    have hc : (Set.range (some : ℝ → Option ℝ)).Countable := by
      refine ((isOpen_iff U).1 hU hn).mono ?_
      intro x hx hxU
      have : x ∈ U ∩ Set.range some := ⟨hxU, hx⟩
      rw [hdis] at this; exact this
    have : (Set.univ : Set ℝ).Countable := by
      have := hc.preimage (Option.some_injective ℝ)
      simpa using this
    exact Cardinal.not_countable_real (by simpa using this)
  obtain ⟨B, hBA, hBc, hB⟩ := h _ _ hcl
  have hBopen : IsOpen (Bᶜ) := by
    rw [isOpen_iff]; intro _; simpa using hBc
  have hnB : (none : Option ℝ) ∉ B := by
    intro hn; obtain ⟨r, hr⟩ := hBA hn; cases hr
  rw [mem_closure_iff] at hB
  obtain ⟨z, hz1, hz2⟩ := hB _ hBopen hnB
  exact hz1 hz2

lemma unit_tight : @OMA.S_mo_416850.CountablyTight Unit ⊥ := by
  intro A x hx
  exact ⟨A, subset_rfl, A.toFinite.countable, hx⟩

end OMA.Sol_mo_416850

theorem OMA.solution : type_of% @OMA.S_mo_416850.main := by
  by_cases hCH : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · refine ⟨Unit, ⊥, ?_, fun _ => OMA.Sol_mo_416850.unit_tight, fun h => absurd hCH h⟩
    letI : TopologicalSpace Unit := ⊥
    haveI : DiscreteTopology Unit := ⟨rfl⟩
    infer_instance
  · exact ⟨Option ℝ, OMA.Sol_mo_416850.tight_top, OMA.Sol_mo_416850.t2,
      fun h => absurd h hCH, fun _ => OMA.Sol_mo_416850.not_tight⟩
