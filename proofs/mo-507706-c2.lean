import OMAStatements.S_mo_507706_c2
import Mathlib

namespace MO507706C2
open OMA.S_mo_507706_c2 MvPolynomial

variable {V : Type}

theorem edge_eval (x : V → ZMod 3) (u v : V) : eval x (edgePoly u v) = 0 ↔ x u ≠ x v := by
  simp only [edgePoly, map_mul, map_sub, eval_X, map_one, map_ofNat]
  generalize x u = a; generalize x v = b
  revert a b; decide

theorem field_eval (x : V → ZMod 3) (v : V) : eval x (X v ^ 3 - X v) = 0 := by
  simp only [map_sub, map_pow, eval_X]
  generalize x v = a; revert a; decide

theorem edge_eval_eq (x : V → ZMod 3) (u v : V) (h : x u = x v) : eval x (edgePoly u v) = 2 := by
  simp only [edgePoly, map_mul, map_sub, eval_X, map_one, map_ofNat, h]
  generalize x v = a; revert a; decide

theorem field_mem (G : SimpleGraph V) (v : V) : X v ^ 3 - X v ∈ colIdeal G :=
  Ideal.subset_span (Or.inr ⟨v, rfl⟩)

theorem edge_mem (G : SimpleGraph V) (u v : V) (h : G.Adj u v) : edgePoly u v ∈ colIdeal G :=
  Ideal.subset_span (Or.inl ⟨u, v, h, rfl⟩)

theorem zero_of_mem (G : SimpleGraph V) (x : V → ZMod 3) (hx : IsProper G x) :
    ∀ p ∈ colIdeal G, eval x p = 0 := by
  intro p hp
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
  rintro q (⟨u, v, h, rfl⟩ | ⟨v, rfl⟩)
  · exact (edge_eval x u v).2 (hx u v h)
  · exact field_eval x v

theorem prod_eq (v : V) : ∏ r ∈ (Finset.univ : Finset (ZMod 3)), (X v - C r : MvPolynomial V (ZMod 3)) =
    X v ^ 3 - X v := by
  have h3 : (3 : MvPolynomial V (ZMod 3)) = 0 := by
    have : ((3 : ZMod 3) : ZMod 3) = 0 := by decide
    rw [← map_ofNat (C (σ := V) (R := ZMod 3)) 3, this, C_0]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have c2 : C (2 : ZMod 3) = (2 : MvPolynomial V (ZMod 3)) := map_ofNat C 2
  rw [C_0, C_1, c2]
  linear_combination (X v - X v ^ 2) * h3

theorem mem_of_vanish [Fintype V] (G : SimpleGraph V) (p : MvPolynomial V (ZMod 3))
    (hp : ∀ x, IsProper G x → eval x p = 0) : p ∈ colIdeal G := by
  classical
  have bad : ∀ a : V → ZMod 3, ¬ IsProper G a → ∃ e : V × V, G.Adj e.1 e.2 ∧ a e.1 = a e.2 := by
    intro a ha
    simp only [IsProper, not_forall, not_not] at ha
    obtain ⟨u, v, h, h'⟩ := ha
    exact ⟨(u, v), h, h'⟩
  let T : (V → ZMod 3) → MvPolynomial V (ZMod 3) := fun a => if h : IsProper G a then 0 else
    C (2 * eval a p) * indicator a * edgePoly (Classical.choose (bad a h)).1 (Classical.choose (bad a h)).2
  let q := p - ∑ a, T a
  have hq : ∀ x : V → ZMod 3, (∀ i, x i ∈ (Finset.univ : Finset (ZMod 3))) → eval x q = 0 := by
    intro x _
    simp only [q, map_sub, map_sum]
    by_cases hx : IsProper G x
    · rw [Finset.sum_eq_zero, hp x hx, sub_zero]
      intro a _
      simp only [T]
      split_ifs with ha
      · simp
      · have : x ≠ a := fun h => ha (h ▸ hx)
        rw [map_mul, map_mul, eval_indicator_apply_eq_zero _ _ this, mul_zero, zero_mul]
    · rw [Finset.sum_eq_single x]
      · have hs := Classical.choose_spec (bad x hx)
        simp only [T, dif_neg hx, map_mul, eval_C]
        rw [eval_indicator_apply_eq_one, edge_eval_eq x _ _ hs.2]
        generalize eval x p = c; revert c; decide
      · intro a _ hne
        simp only [T]
        split_ifs with ha
        · simp
        · rw [map_mul, map_mul, eval_indicator_apply_eq_zero _ _ (Ne.symm hne), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨h, -, hh⟩ := combinatorial_nullstellensatz_exists_linearCombination (fun _ => Finset.univ)
    (fun _ => Finset.univ_nonempty) q hq
  have hqI : q ∈ colIdeal G := by
    rw [hh, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul, prod_eq]
    exact Ideal.mul_mem_left _ _ (field_mem G i)
  have hsum : ∑ a, T a ∈ colIdeal G := by
    refine Ideal.sum_mem _ fun a _ => ?_
    simp only [T]
    split_ifs with hna
    · exact Ideal.zero_mem _
    · exact Ideal.mul_mem_left _ _ (edge_mem G _ _ (Classical.choose_spec (bad a hna)).1)
  have : p = q + ∑ a, T a := by simp only [q, sub_add_cancel]
  rw [this]
  exact Ideal.add_mem _ hqI hsum

theorem col_iff (G : SimpleGraph V) : G.Colorable 3 ↔ ∃ x : V → ZMod 3, IsProper G x := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun v => (c v : ZMod 3), fun u v h => c.valid h⟩
  · rintro ⟨x, hx⟩
    exact ⟨SimpleGraph.Coloring.mk (α := Fin 3) x fun {u v} h => hx u v h⟩

end MO507706C2

open OMA.S_mo_507706_c2 MO507706C2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_507706_c2.main := by
  intro V _ G
  have key : ∀ p : MvPolynomial V (ZMod 3), p ∈ colIdeal G ↔ ∀ x, IsProper G x → eval x p = 0 :=
    fun p => ⟨fun hp x hx => zero_of_mem G x hx p hp, mem_of_vanish G p⟩
  refine ⟨key, fun x => ⟨fun h => ?_, zero_of_mem G x⟩, fun p n hp => ?_, ?_⟩
  · intro u v huv
    exact (edge_eval x u v).1 (h _ (edge_mem G u v huv))
  · rw [key] at hp ⊢
    intro x hx
    have := hp x hx
    rw [map_pow] at this
    exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 this
  · rw [key, col_iff]
    constructor
    · rintro h ⟨x, hx⟩
      simpa using h x hx
    · intro h x hx
      exact absurd ⟨x, hx⟩ h
