import OMAStatements.S_arxiv_2112_02247_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2112_02247_c2

private theorem cut {I Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → I → Bool)
    (i : I) (A B : List I) :
    mass w f (i::A) B = mass w f A B - mass w f A (i::B) := by
  classical
  unfold mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : f x i <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_02247_c2.main := by
  intro I X Y xi yi w v P Q void A
  induction A with
  | nil => exact void
  | cons i A ih =>
    intro B ε hp
    obtain ⟨N,hN⟩ := ih B (ε/2) (by linarith)
    obtain ⟨M,hM⟩ := ih (i::B) (ε/2) (by linarith)
    refine ⟨max N M, ?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    have h := hN n h1
    have k := hM n h2
    dsimp only at h k ⊢
    rw [cut, cut]
    obtain ⟨l₁,u₁⟩ := abs_lt.mp h
    obtain ⟨l₂,u₂⟩ := abs_lt.mp k
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
