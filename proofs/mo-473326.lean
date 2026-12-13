import OMAStatements.S_mo_473326
import Mathlib
-- Credit: @pankajarm

namespace OMA.X473326

open OMA.S_mo_473326

theorem key {k : ℕ} (φ : ArithNNF k) :
    ∀ ρ : Fin k → ℕ, (∃ f : ℕ → ℕ, Tracks f ρ φ) ↔ evalNNF ρ φ := by
  induction φ with
  | eq s t =>
    intro ρ
    simp only [Tracks, evalNNF]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | neq s t =>
    intro ρ
    simp only [Tracks, evalNNF]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | and ψ θ ihψ ihθ =>
    intro ρ
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, h1, h2⟩
      exact ⟨(ihψ ρ).1 ⟨_, h1⟩, (ihθ ρ).1 ⟨_, h2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨f1, hf1⟩ := (ihψ ρ).2 h1
      obtain ⟨f2, hf2⟩ := (ihθ ρ).2 h2
      refine ⟨fun m => if m % 2 = 0 then f1 (m / 2) else f2 (m / 2), ?_, ?_⟩
      · have e : (fun x => (fun m => if m % 2 = 0 then f1 (m / 2) else f2 (m / 2)) (2 * x)) = f1 := by
          funext x
          simp only
          rw [if_pos (by omega)]
          congr 1; omega
        rw [e]; exact hf1
      · have e : (fun x => (fun m => if m % 2 = 0 then f1 (m / 2) else f2 (m / 2)) (2 * x + 1)) = f2 := by
          funext x
          simp only
          rw [if_neg (by omega)]
          congr 1; omega
        rw [e]; exact hf2
  | or ψ θ ihψ ihθ =>
    intro ρ
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, (⟨_, h⟩ | ⟨_, h⟩)⟩
      · exact Or.inl ((ihψ ρ).1 ⟨_, h⟩)
      · exact Or.inr ((ihθ ρ).1 ⟨_, h⟩)
    · rintro (h | h)
      · obtain ⟨g, hg⟩ := (ihψ ρ).2 h
        refine ⟨fun m => if m = 0 then 0 else g (m - 1), Or.inl ⟨by simp, ?_⟩⟩
        have e : (fun x => (fun m => if m = 0 then 0 else g (m - 1)) (x + 1)) = g := by
          funext x; simp
        rw [e]; exact hg
      · obtain ⟨g, hg⟩ := (ihθ ρ).2 h
        refine ⟨fun m => if m = 0 then 1 else g (m - 1), Or.inr ⟨by simp, ?_⟩⟩
        have e : (fun x => (fun m => if m = 0 then 1 else g (m - 1)) (x + 1)) = g := by
          funext x; simp
        rw [e]; exact hg
  | ex ψ ih =>
    intro ρ
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, h⟩
      exact ⟨f 0, (ih _).1 ⟨_, h⟩⟩
    · rintro ⟨n, h⟩
      obtain ⟨g, hg⟩ := (ih _).2 h
      refine ⟨fun m => if m = 0 then n else g (m - 1), ?_⟩
      have e : (fun x => (fun m => if m = 0 then n else g (m - 1)) (x + 1)) = g := by
        funext x; simp
      have e0 : (fun m => if m = 0 then n else g (m - 1)) 0 = n := by simp
      rw [e, e0]; exact hg
  | all ψ ih =>
    intro ρ
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, h⟩ n
      exact (ih _).1 ⟨_, h n⟩
    · intro h
      choose g hg using fun n => (ih _).2 (h n)
      refine ⟨fun m => g (Nat.unpair m).1 (Nat.unpair m).2, fun n => ?_⟩
      have e : (fun x => (fun m => g (Nat.unpair m).1 (Nat.unpair m).2) (Nat.pair n x)) = g n := by
        funext x; simp [Nat.unpair_pair]
      rw [e]; exact hg n

theorem solve : type_of% @OMA.S_mo_473326.main := fun φ => key φ Fin.elim0

end OMA.X473326

theorem OMA.solution : type_of% @OMA.S_mo_473326.main := OMA.X473326.solve
