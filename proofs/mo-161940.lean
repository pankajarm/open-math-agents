import OMAStatements.S_mo_161940
import Mathlib

theorem OMA.S161940_head {G : Type*} [Group G] (S A : Set G) (u : G) (w : List G)
    (h : OMA.S_mo_161940.stays S A u w) : u ∈ A := by
  cases w with
  | nil => exact h
  | cons s w => exact h.1

theorem OMA.S161940_toWord {G : Type*} [Group G] (S A : Set G) {a b : A}
    (p : ((OMA.S_mo_161940.cayley S).induce A).Walk a b) :
    ∃ w : List G, OMA.S_mo_161940.stays S A a w ∧ (a : G) * w.prod = b ∧
      w.length = p.length := by
  induction p with
  | nil => exact ⟨[], by exact (Subtype.prop _), by simp, rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨w, hw1, hw2, hw3⟩ := ih
    refine ⟨((a : G)⁻¹ * c) :: w, ⟨a.2, h, ?_⟩, ?_, ?_⟩
    · have : (a : G) * ((a : G)⁻¹ * c) = c := by group
      rw [this]; exact hw1
    · rw [List.prod_cons, ← mul_assoc, mul_inv_cancel_left, hw2]
    · simp [hw3]

theorem OMA.S161940_toWalk {G : Type*} [Group G] (S A : Set G) (w : List G) :
    ∀ (u : G) (hu : u ∈ A) (v : A), OMA.S_mo_161940.stays S A u w → u * w.prod = v →
      ∃ p : ((OMA.S_mo_161940.cayley S).induce A).Walk ⟨u, hu⟩ v, p.length = w.length := by
  induction w with
  | nil =>
    intro u hu v _ huv
    simp only [List.prod_nil, mul_one] at huv
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons s w ih =>
    intro u hu v hs huv
    obtain ⟨_, hl, hrest⟩ := hs
    have hus : u * s ∈ A := OMA.S161940_head S A _ w hrest
    obtain ⟨p, hp⟩ := ih (u * s) hus v hrest (by rw [mul_assoc, ← List.prod_cons]; exact huv)
    have hadj : ((OMA.S_mo_161940.cayley S).induce A).Adj ⟨u, hu⟩ ⟨u * s, hus⟩ := by
      show OMA.S_mo_161940.Letter S (u⁻¹ * (u * s))
      rw [inv_mul_cancel_left]; exact hl
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  rw [SimpleGraph.edist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := OMA.S161940_toWord S A p
    exact ⟨w, h1, h2, by simp [h3]⟩
  · rintro ⟨w, h1, h2, rfl⟩
    obtain ⟨p, hp⟩ := OMA.S161940_toWalk S A w u u.2 v h1 h2
    exact ⟨p, by simp [hp]⟩

