import OMAStatements.S_mo_346037_c2
import Mathlib

namespace P346037
open OMA.S_mo_346037_c2 Polynomial

theorem slope {k : Type} [Field k] [Infinite k] (q : k[X]) (h : ∀ y, q.eval (q.eval y) = y) :
    ∃ a b : k, a * a = 1 ∧ ∀ y, q.eval y = a * y + b := by
  have hc : q.comp q = X := Polynomial.funext fun y => by rw [eval_comp, h, eval_X]
  have hd : q.natDegree * q.natDegree = 1 := by rw [← natDegree_comp, hc, natDegree_X]
  have hd1 : q.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hd
  obtain ⟨a, _, b, hq⟩ := natDegree_eq_one.1 hd1
  have he : ∀ y, q.eval y = a * y + b := fun y => by rw [← hq]; simp
  refine ⟨a, b, ?_, he⟩
  have h0 := h 0
  have h1 := h 1
  rw [he, he] at h0 h1
  linear_combination h1 - h0

theorem line (k : Type) [Field k] [Infinite k] (P : Polynomial (Polynomial k)) :
    IsLoos (zariskiLine k) (fun x y => P.evalEval x y) ↔ ((2 : k) ≠ 0 ∧ ∀ x y, P.evalEval x y = 2 * x - y) := by
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    have key : ∀ x, (-1 : k) ≠ 1 ∧ ∀ y, P.evalEval x y = 2 * x - y := by
      intro x
      have he : ∀ y, (P.map (evalRingHom x)).eval y = P.evalEval x y := fun y => map_evalRingHom_eval x y P
      obtain ⟨a, b, ha, hab⟩ := slope (P.map (evalRingHom x)) (fun y => by rw [he, he]; exact h2 x y)
      simp only [he] at hab
      have hx : a * x + b = x := by rw [← hab]; exact h1 x
      have hne : a ≠ 1 := by
        rintro rfl
        have hb : b = 0 := by linear_combination hx
        obtain ⟨U, hU, hxU, hf⟩ := h4 x
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
        have hfin : (Vᶜ).Finite := CofiniteTopology.isOpen_iff.1 hV ⟨_, hxU⟩
        have hfin' : ((CofiniteTopology.of : k ≃ CofiniteTopology k) ⁻¹' Vᶜ ∪ {x}).Finite :=
          (hfin.preimage (Equiv.injective _).injOn).union (Set.finite_singleton x)
        obtain ⟨y, hy⟩ := hfin'.exists_notMem
        simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, not_or, not_not] at hy
        exact hy.2 (hf y hy.1 (by show P.evalEval x y = y; rw [hab, hb]; ring))
      have ha1 : a = -1 := by
        have : (a - 1) * (a + 1) = 0 := by linear_combination ha
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by linear_combination h) hne
        · linear_combination h
      subst ha1
      exact ⟨hne, fun y => by rw [hab]; linear_combination hx⟩
    exact ⟨fun h => (key 0).1 (by linear_combination -h), fun x => (key x).2⟩
  · rintro ⟨h2, h⟩
    simp only [IsLoos, h]
    refine ⟨fun x => by ring, fun x y => by ring, fun x y z => by ring, fun x => ⟨Set.univ, ?_, trivial, fun y _ hy => ?_⟩⟩
    · exact @isOpen_univ k (zariskiLine k)
    · exact mul_left_cancel₀ h2 (by linear_combination -hy)

def m (x y : Fin 3) : Fin 3 := if x = 0 then -y else y

theorem pts : IsLoos ⊥ m ∧
      ∀ (G : Type) [Group G] [MulAction G (Fin 3)], (∀ (g : G) (x y : Fin 3), g • m x y = m (g • x) (g • y)) →
        ¬ MulAction.IsPretransitive G (Fin 3) := by
  refine ⟨⟨by decide, by decide, by decide, fun x => ⟨{x}, ?_, rfl, fun y hy _ => hy⟩⟩, ?_⟩
  · exact @isOpen_discrete _ ⊥ ⟨rfl⟩ _
  · intro G _ _ h ht
    obtain ⟨g, hg⟩ := ht.exists_smul_eq 0 1
    have h1 := h g 0 1
    rw [hg] at h1
    have h2 : m 0 1 = 2 := by decide
    have h3 : ∀ y, m 1 y = y := by decide
    rw [h2, h3] at h1
    exact absurd (MulAction.injective g h1) (by decide)

end P346037

theorem OMA.solution : type_of% @OMA.S_mo_346037_c2.main := ⟨P346037.line, P346037.m, P346037.pts⟩
