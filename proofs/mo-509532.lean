import OMAStatements.S_mo_509532
import Mathlib
-- Credit: @pankajarm

namespace OMA.X509532

noncomputable def seqA (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) : ℕ → ℕ
  | 0 => (hW 0).nonempty.some
  | n + 1 => ((hW (n + 1)).exists_gt (seqA W hW n + 1)).choose

lemma seqA_mem (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) (n : ℕ) :
    seqA W hW n ∈ W n := by
  cases n with
  | zero => exact (hW 0).nonempty.some_mem
  | succ n => exact ((hW (n + 1)).exists_gt (seqA W hW n + 1)).choose_spec.1

lemma seqA_succ (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) (n : ℕ) :
    seqA W hW n + 1 < seqA W hW (n + 1) :=
  ((hW (n + 1)).exists_gt (seqA W hW n + 1)).choose_spec.2

lemma seqA_mono (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) :
    StrictMono (seqA W hW) :=
  strictMono_nat_of_lt_succ fun n => by have := seqA_succ W hW n; omega

lemma seqA_ne (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) (n m : ℕ) :
    seqA W hW m ≠ seqA W hW n + 1 := by
  rcases le_or_gt m n with h | h
  · have := (seqA_mono W hW).monotone h; omega
  · have h1 := (seqA_mono W hW).monotone (show n + 1 ≤ m by omega)
    have := seqA_succ W hW n; omega

theorem sol (W : ℕ → Set ℕ) (hW : ∀ n : ℕ, (W n).Infinite) :
    ∃ I : Set ℕ, I.Infinite ∧ ∀ n : ℕ, ¬ (W n ⊆ I) := by
  refine ⟨(Set.range (seqA W hW))ᶜ, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun n => seqA W hW n + 1) ?_ ?_
    · intro a b h; exact (seqA_mono W hW).injective (by simpa using h)
    · intro n ⟨m, hm⟩; exact seqA_ne W hW n m hm
  · intro n h; exact h (seqA_mem W hW n) ⟨n, rfl⟩

end OMA.X509532

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := OMA.X509532.sol
