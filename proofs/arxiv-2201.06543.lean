import OMAStatements.S_arxiv_2201_06543
import Mathlib

namespace OMA.W248

open OMA.S_arxiv_2201_06543

theorem proj_nil {A : Type} (S : Set A) : project S [] = [] := by
  simp [project]

open Classical in
theorem proj_cons {A : Type} (S : Set A) (a : A) (w : List A) :
    project S (a :: w) = if a ∈ S then a :: project S w else project S w := by
  classical
  unfold project
  rw [List.filter_cons]
  by_cases h : a ∈ S <;> simp [h]

theorem proj_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  unfold project
  rw [List.filter_append]

theorem mem_proj {A : Type} (S : Set A) (w : List A) (c : A) :
    c ∈ project S w ↔ c ∈ w ∧ c ∈ S := by
  unfold project
  simp

theorem lift_cons {A : Type} (I : SimpleGraph A) (c : A) (x y : List A)
    (h : Relation.EqvGen (Swap I) x y) : Relation.EqvGen (Swap I) (c :: x) (c :: y) := by
  induction h with
  | rel x y hs =>
    cases hs with
    | step pre a b post hab =>
      apply Relation.EqvGen.rel
      have := Swap.step (c :: pre) a b post hab
      simpa using this
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem move {A : Type} (I : SimpleGraph A) (a : A) (v2 : List A) :
    ∀ v1 : List A, (∀ c ∈ v1, I.Adj c a) →
      Relation.EqvGen (Swap I) (v1 ++ a :: v2) (a :: (v1 ++ v2)) := by
  intro v1
  induction v1 with
  | nil => intro _; exact Relation.EqvGen.refl _
  | cons c v1 ih =>
    intro h
    have h1 := lift_cons I c _ _ (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))
    have h2 : Swap I (c :: a :: (v1 ++ v2)) (a :: c :: (v1 ++ v2)) := by
      have := Swap.step [] c a (v1 ++ v2) (h c List.mem_cons_self)
      simpa using this
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)

theorem split_first {A : Type} (a : A) : ∀ v : List A, a ∈ v →
    ∃ v1 v2, v = v1 ++ a :: v2 ∧ a ∉ v1 := by
  intro v
  induction v with
  | nil => intro h; simp at h
  | cons c v ih =>
    intro h
    by_cases hc : c = a
    · exact ⟨[], v, by simp [hc], by simp⟩
    · have : a ∈ v := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      obtain ⟨v1, v2, rfl, hn⟩ := ih this
      refine ⟨c :: v1, v2, by simp, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hc h.symm, hn⟩

theorem fwd {A : Type} (I : SimpleGraph A) (k : ℕ) (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) (u v : List A)
    (h : Relation.EqvGen (Swap I) u v) : ∀ i, project (S i) u = project (S i) v := by
  induction h with
  | rel x y hs =>
    cases hs with
    | step pre a b post hab =>
      intro i
      have hn : ¬ (a ∈ S i ∧ b ∈ S i) := fun hh => (hS a b).mpr ⟨i, hh⟩ hab
      simp only [proj_append, proj_cons]
      by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i <;> simp_all
  | refl x => intro i; rfl
  | symm x y _ ih => intro i; exact (ih i).symm
  | trans x y z _ _ ih1 ih2 => intro i; exact (ih1 i).trans (ih2 i)

theorem bwd {A : Type} (I : SimpleGraph A) (k : ℕ) (S : Fin k → Set A)
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) :
    ∀ u v : List A, (∀ i, project (S i) u = project (S i) v) →
      Relation.EqvGen (Swap I) u v := by
  have hcov : ∀ a, ∃ i, a ∈ S i := by
    intro a
    obtain ⟨i, hi, _⟩ := (hS a a).mp (I.irrefl (v := a))
    exact ⟨i, hi⟩
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => exact Relation.EqvGen.refl _
    | cons c v =>
      exfalso
      obtain ⟨i, hi⟩ := hcov c
      have := hv i
      rw [proj_nil, proj_cons, if_pos hi] at this
      exact List.cons_ne_nil _ _ this.symm
  | cons a u ih =>
    intro v hv
    obtain ⟨i0, hi0⟩ := hcov a
    have hav : a ∈ v := by
      have h1 : a ∈ project (S i0) (a :: u) := by
        rw [proj_cons, if_pos hi0]; exact List.mem_cons_self
      rw [hv i0, mem_proj] at h1
      exact h1.1
    obtain ⟨v1, v2, rfl, hn⟩ := split_first a v hav
    have hind : ∀ c ∈ v1, ∀ i, ¬ (c ∈ S i ∧ a ∈ S i) := by
      intro c hc i ⟨hci, hai⟩
      have h1 := hv i
      rw [proj_cons, if_pos hai, proj_append, proj_cons, if_pos hai] at h1
      have hne : project (S i) v1 ≠ [] := by
        intro h0
        have : c ∈ project (S i) v1 := (mem_proj _ _ _).mpr ⟨hc, hci⟩
        rw [h0] at this
        simp at this
      obtain ⟨d, p, hdp⟩ := List.exists_cons_of_ne_nil hne
      rw [hdp, List.cons_append] at h1
      have had : a = d := (List.cons.inj h1).1
      have : d ∈ project (S i) v1 := by rw [hdp]; exact List.mem_cons_self
      rw [mem_proj] at this
      exact hn (had ▸ this.1)
    have hadj : ∀ c ∈ v1, I.Adj c a := by
      intro c hc
      by_contra hna
      obtain ⟨i, hh⟩ := (hS c a).mp hna
      exact hind c hc i hh
    have hrest : ∀ i, project (S i) u = project (S i) (v1 ++ v2) := by
      intro i
      have h1 := hv i
      rw [proj_cons, proj_append, proj_cons] at h1
      rw [proj_append]
      by_cases hai : a ∈ S i
      · rw [if_pos hai, if_pos hai] at h1
        have h0 : project (S i) v1 = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro c hc
          rw [mem_proj] at hc
          exact hind c hc.1 i ⟨hc.2, hai⟩
        rw [h0] at h1 ⊢
        simpa using h1
      · rw [if_neg hai, if_neg hai] at h1
        exact h1
    have e1 := lift_cons I a _ _ (ih _ hrest)
    exact Relation.EqvGen.trans _ _ _ e1
      (Relation.EqvGen.symm _ _ (move I a v2 v1 hadj))

theorem aux : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hS u v
  exact ⟨fwd I k S hS u v, bwd I k S hS u v⟩

end OMA.W248

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := OMA.W248.aux
