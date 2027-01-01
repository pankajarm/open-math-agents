import OMAStatements.S_arxiv_2609_02346_c2
import Mathlib

open OMA.S_arxiv_2609_02346_c2

private theorem ladderInj : ∀ s t : List ℕ, ladder s = ladder t → s = t := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons d u => simp [ladder] at h
  | cons d s ih =>
    intro t h
    cases t with
    | nil => simp [ladder] at h
    | cons e u =>
      simp only [ladder, Forest.cons.injEq] at h
      obtain ⟨rfl, h2, _⟩ := h
      rw [ih u h2]

private theorem unbranchedIffLadder : ∀ f : Forest, Unbranched f ↔ ∃ s : List ℕ, f = ladder s := by
  intro f
  induction f with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => trivial⟩
  | cons d c r ihc _ =>
    constructor
    · rintro ⟨hc, rfl⟩
      obtain ⟨s, rfl⟩ := ihc.1 hc
      exact ⟨d :: s, rfl⟩
    · rintro ⟨s, hs⟩
      cases s with
      | nil => simp [ladder] at hs
      | cons e u =>
        simp only [ladder, Forest.cons.injEq] at hs
        obtain ⟨_, h2, h3⟩ := hs
        exact ⟨ihc.2 ⟨u, h2⟩, h3⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346_c2.main := by
  refine ⟨ladderInj, ?_, unbranchedIffLadder, ?_⟩
  · have hinj : Function.Injective ladder := fun s t h => ladderInj s t h
    intro u v huv
    have h : Finsupp.mapDomain ladder u = Finsupp.mapDomain ladder v := by
      simpa only [Finsupp.lmapDomain_apply] using huv
    exact Finsupp.mapDomain_injective hinj h
  · intro evA evZ R hcomp hker
    ext v
    rw [← hker]
    simp only [Submodule.mem_comap, LinearMap.mem_ker, hcomp v]
