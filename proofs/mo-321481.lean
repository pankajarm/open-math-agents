import OMAStatements.S_mo_321481
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212W1RC

open OMA.S_mo_321481

variable {X : Type} [TopologicalSpace X]

theorem rc_closed (A : RegClosed X) : IsClosed A.1 := by
  rw [← A.2]; exact isClosed_closure

theorem reg_of_open {U : Set X} (hU : IsOpen U) :
    closure (interior (closure U)) = closure U := by
  apply Set.Subset.antisymm
  · exact closure_minimal (interior_subset) isClosed_closure
  · exact closure_mono (interior_maximal subset_closure hU)

theorem reg_cl_int (S : Set X) :
    closure (interior (closure (interior S))) = closure (interior S) :=
  reg_of_open isOpen_interior

def rsup (A B : RegClosed X) : RegClosed X :=
  ⟨A.1 ∪ B.1, by
    apply Set.Subset.antisymm
    · exact closure_minimal interior_subset ((rc_closed A).union (rc_closed B))
    · intro x hx
      rcases hx with h | h
      · rw [← A.2] at h
        exact closure_mono (interior_mono Set.subset_union_left) h
      · rw [← B.2] at h
        exact closure_mono (interior_mono Set.subset_union_right) h⟩

def rinf (A B : RegClosed X) : RegClosed X :=
  ⟨closure (interior (A.1 ∩ B.1)), reg_cl_int _⟩

def rcompl (A : RegClosed X) : RegClosed X :=
  ⟨closure (A.1ᶜ), reg_of_open (rc_closed A).isOpen_compl⟩

def rtop : RegClosed X := ⟨Set.univ, by simp⟩

def rbot : RegClosed X := ⟨∅, by simp⟩

def rpo : PartialOrder (RegClosed X) :=
  PartialOrder.lift (fun A : RegClosed X => A.1) (fun _ _ h => Subtype.ext h)

theorem rinf_sub_left (A B : RegClosed X) : (rinf A B).1 ⊆ A.1 :=
  closure_minimal (interior_subset.trans Set.inter_subset_left) (rc_closed A)

theorem rinf_sub_right (A B : RegClosed X) : (rinf A B).1 ⊆ B.1 :=
  closure_minimal (interior_subset.trans Set.inter_subset_right) (rc_closed B)

theorem sub_rinf (A B C : RegClosed X) (h1 : C.1 ⊆ A.1) (h2 : C.1 ⊆ B.1) :
    C.1 ⊆ (rinf A B).1 := by
  rw [← C.2]
  exact closure_mono (interior_mono (Set.subset_inter h1 h2))

def rlat : Lattice (RegClosed X) :=
  { rpo with
    sup := rsup
    le_sup_left := fun A B => (Set.subset_union_left : A.1 ⊆ A.1 ∪ B.1)
    le_sup_right := fun A B => (Set.subset_union_right : B.1 ⊆ A.1 ∪ B.1)
    sup_le := fun A B C h1 h2 => (Set.union_subset h1 h2 : A.1 ∪ B.1 ⊆ C.1)
    inf := rinf
    inf_le_left := rinf_sub_left
    inf_le_right := rinf_sub_right
    le_inf := fun A B C h1 h2 => sub_rinf B C A h1 h2 }

theorem distrib_aux (A B C : RegClosed X) :
    (rinf (rsup A B) (rsup A C)).1 ⊆ (rsup A (rinf B C)).1 := by
  show closure (interior ((A.1 ∪ B.1) ∩ (A.1 ∪ C.1))) ⊆ A.1 ∪ closure (interior (B.1 ∩ C.1))
  apply closure_minimal _ ((rc_closed A).union isClosed_closure)
  intro x hx
  by_cases hxA : x ∈ A.1
  · exact Or.inl hxA
  · right
    apply subset_closure
    have hV : IsOpen (interior ((A.1 ∪ B.1) ∩ (A.1 ∪ C.1)) ∩ A.1ᶜ) :=
      isOpen_interior.inter (rc_closed A).isOpen_compl
    have hsub : interior ((A.1 ∪ B.1) ∩ (A.1 ∪ C.1)) ∩ A.1ᶜ ⊆ B.1 ∩ C.1 := by
      rintro y ⟨hy1, hy2⟩
      have := interior_subset hy1
      rcases this with ⟨h1 | h1, h2 | h2⟩
      · exact absurd h1 hy2
      · exact absurd h1 hy2
      · exact absurd h2 hy2
      · exact ⟨h1, h2⟩
    exact interior_maximal hsub hV ⟨hx, hxA⟩

theorem inf_compl_aux (A : RegClosed X) : (rinf A (rcompl A)).1 ⊆ ∅ := by
  show closure (interior (A.1 ∩ closure (A.1ᶜ))) ⊆ ∅
  have : interior (A.1 ∩ closure (A.1ᶜ)) = ∅ := by
    rw [interior_inter, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2⟩
    have h3 := interior_subset h2
    rw [mem_closure_iff] at h3
    obtain ⟨y, hy1, hy2⟩ := h3 _ isOpen_interior h1
    exact hy2 (interior_subset hy1)
  rw [this, closure_empty]

def rba : BooleanAlgebra (RegClosed X) :=
  { rlat with
    le_sup_inf := fun A B C => distrib_aux A B C
    compl := rcompl
    top := rtop
    bot := rbot
    inf_compl_le_bot := inf_compl_aux
    top_le_sup_compl := fun A => (fun x _ => by
      by_cases h : x ∈ A.1
      · exact Or.inl h
      · exact Or.inr (subset_closure h) : Set.univ ⊆ A.1 ∪ closure (A.1ᶜ))
    le_top := fun A => (Set.subset_univ A.1)
    bot_le := fun A => (Set.empty_subset A.1) }

end OMA.X212W1RC

theorem OMA.solution : type_of% @OMA.S_mo_321481.main := by
  intro X _
  exact ⟨OMA.X212W1RC.rba, fun _ _ => Iff.rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩
