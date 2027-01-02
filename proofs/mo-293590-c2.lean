import OMAStatements.S_mo_293590_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Data.Set.Lattice

open OMA.S_mo_293590_c2

theorem OMA.solution : type_of% @OMA.S_mo_293590_c2.main := by
  intro T Y G _ _ _ _ nontriv right mul
  have free (x : Join T Y G) (a : G) (h : act a x = x) :
      a = 1 ∨ ∃ y, x = .fixed y := by
    cases x with
    | fixed y => exact .inr ⟨y,rfl⟩
    | middle t y g =>
      have e : a*g = g := (Join.middle.inj h).2.2
      exact .inl (mul_right_cancel (e.trans (one_mul g).symm))
    | endpt g =>
      have e : a*g = g := Join.endpt.inj h
      exact .inl (mul_right_cancel (e.trans (one_mul g).symm))
  refine ⟨?_,?_,free,?_,?_⟩
  · intro x
    cases x <;> simp [act,mul_assoc]
  · intro x
    obtain ⟨a,ha⟩ := nontriv
    constructor
    · intro h
      exact (free x a (h a)).resolve_left ha
    · rintro ⟨y,rfl⟩ a
      rfl
  · intro V
    constructor
    · intro hv
      let P : Join T Y G → Prop
        | .fixed y => y ∈ V
        | .middle _ y _ => y ∈ V
        | .endpt _ => False
      have iffP (t : Param T) (y : Y) (g : G) : P (q t y g) ↔ t ≠ .right ∧ y ∈ V := by
        cases t <;> simp [q,P]
      refine ⟨{x | P x},?_,fun _ => Iff.rfl⟩
      intro t y g hx
      obtain ⟨ht,hy⟩ := (iffP t y g).mp hx
      exact ⟨_,_,_,right,hv,isOpen_univ,ht,hy,trivial,
        fun s hs z hz h _ => (iffP s z h).mpr ⟨hs,hz⟩⟩
    · rintro ⟨U,hu,e⟩
      let F := {B : Set Y | IsOpen B ∧ ∀ z ∈ B, z ∈ V}
      have eq : V = ⋃₀ F := by
        apply Set.ext
        intro y
        constructor
        · intro hy
          obtain ⟨A,B,C,_,hb,_,ha,hb',hc,p⟩ := hu .left y 1 ((e y).mp hy)
          exact ⟨B,⟨hb,fun z hz => (e z).mpr (p _ ha z hz 1 hc)⟩,hb'⟩
        · rintro ⟨B,hb,hy⟩
          exact hb.2 y hy
      rw [eq]
      exact isOpen_sUnion fun _ h => h.1
  · intro U hu a t y g hx
    have E (a : G) (t : Param T) (y : Y) (g : G) : act a (q t y g) = q t y (a*g) := by
      cases t <;> rfl
    rw [E] at hx
    obtain ⟨B,C,L,hb,hc,hl,ht,hy,hag,p⟩ := hu t y _ hx
    obtain ⟨A,D,ha,hd,ha',hg,m⟩ := mul a g L hl hag
    refine ⟨A,B,C,D,ha,hb,hc,hd,ha',ht,hy,hg,?_⟩
    intro b hba s hs z hz h hh
    rw [E]
    exact p s hs z hz _ (m b hba h hh)
