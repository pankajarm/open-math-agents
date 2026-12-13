import OMAStatements.S_mo_489405
import Mathlib
-- Credit: @pankajarm

namespace OMA.X489405

open OMA.S_mo_489405

noncomputable def eseq {P : Type} [Preorder P] (D : Set P) (f : ℕ → P) (hf : ∀ n, f n ∈ D)
    (hd : DirectedOn (· ≥ ·) D) : ℕ → {x : P // x ∈ D}
  | 0 => ⟨f 0, hf 0⟩
  | n + 1 =>
    let p := eseq D f hf hd n
    ⟨(hd p.1 p.2 (f (n + 1)) (hf (n + 1))).choose,
      (hd p.1 p.2 (f (n + 1)) (hf (n + 1))).choose_spec.1⟩

lemma eseq_succ {P : Type} [Preorder P] (D : Set P) (f : ℕ → P) (hf : ∀ n, f n ∈ D)
    (hd : DirectedOn (· ≥ ·) D) (n : ℕ) :
    (eseq D f hf hd (n + 1)).1 ≤ (eseq D f hf hd n).1 ∧ (eseq D f hf hd (n + 1)).1 ≤ f (n + 1) :=
  (hd _ (eseq D f hf hd n).2 (f (n + 1)) (hf (n + 1))).choose_spec.2

lemma eseq_le {P : Type} [Preorder P] (D : Set P) (f : ℕ → P) (hf : ∀ n, f n ∈ D)
    (hd : DirectedOn (· ≥ ·) D) (n : ℕ) : (eseq D f hf hd n).1 ≤ f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (eseq_succ D f hf hd n).2

theorem sol : ∀ (P : Type) [Preorder P], IsCountablyClosed P ↔ IsCountablyDirectedClosed P := by
  intro P _
  constructor
  · intro hc D hne hcount hd
    obtain ⟨f, rfl⟩ := hcount.exists_eq_range hne
    have hf : ∀ n, f n ∈ Set.range f := fun n => ⟨n, rfl⟩
    obtain ⟨q, hq⟩ := hc (fun n => (eseq _ f hf hd n).1)
      (antitone_nat_of_succ_le fun n => (eseq_succ _ f hf hd n).1)
    refine ⟨q, ?_⟩
    rintro d ⟨n, rfl⟩
    exact (hq n).trans (eseq_le _ f hf hd n)
  · intro hc f hf
    obtain ⟨q, hq⟩ := hc (Set.range f) ⟨f 0, 0, rfl⟩ (Set.countable_range f) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨f (max i j), ⟨_, rfl⟩, hf (le_max_left i j), hf (le_max_right i j)⟩)
    exact ⟨q, fun n => hq _ ⟨n, rfl⟩⟩

end OMA.X489405

theorem OMA.solution : type_of% @OMA.S_mo_489405.main := OMA.X489405.sol
