import OMAStatements.S_mse_3550096_c2
import Mathlib

namespace InvolutionCriterion

open Finset

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The elements squaring to one. -/
def S (G : Type) [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  univ.filter fun x : G => x ^ 2 = 1

lemma inv_eq_of_sq {x : G} (h : x ^ 2 = 1) : x⁻¹ = x := by
  rw [inv_eq_iff_mul_eq_one, ← sq, h]

lemma card_S_big (h : 3 * Fintype.card G < 4 * (univ.filter fun x : G => orderOf x = 2).card) :
    3 * Fintype.card G < 4 * (S G).card := by
  refine lt_of_lt_of_le h (Nat.mul_le_mul_left 4 (card_le_card ?_))
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  simp only [S, mem_filter, mem_univ, true_and]
  rw [← hx]; exact pow_orderOf_eq_one x

lemma big_sub (K : Subgroup G) [DecidablePred (· ∈ K)]
    (h : Fintype.card G < 2 * (univ.filter (· ∈ K)).card) : K = ⊤ := by
  classical
  have hK : Nat.card K = (univ.filter (· ∈ K)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdvd := Subgroup.card_subgroup_dvd_card K
  rw [hK, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : m = 1 := by
    rcases m with _ | _ | m
    · rw [mul_zero] at hm; exact absurd hm Fintype.card_ne_zero
    · rfl
    · nlinarith
  subst hm1
  apply Subgroup.eq_top_of_card_eq
  rw [hK, Nat.card_eq_fintype_card, hm, mul_one]

lemma central (hS : 3 * Fintype.card G < 4 * (S G).card) {g : G} (hg : g ^ 2 = 1) :
    ∀ z : G, g * z = z * g := by
  classical
  set C : Subgroup G := Subgroup.centralizer {g}
  have hT : (univ.filter fun x : G => x ^ 2 = 1 ∧ (g * x) ^ 2 = 1) ⊆ univ.filter (· ∈ C) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h2 : g * x * (g * x) = 1 := by rw [← sq]; exact hx.2
    have e := eq_inv_of_mul_eq_one_left h2
    have hc : g * x = x * g := by
      rw [e, mul_inv_rev, inv_eq_of_sq hg, inv_eq_of_sq hx.1]
    first | exact hc | exact hc.symm
  have hS' : (univ.filter fun x : G => (g * x) ^ 2 = 1).card = (S G).card := by
    refine card_bij' (fun x _ => g * x) (fun y _ => g⁻¹ * y) ?_ ?_ ?_ ?_
    · intro x hx; simpa [S] using hx
    · intro y hy; simpa [S] using hy
    · intro x _; simp
    · intro y _; simp
  have hunion := card_union_add_card_inter (S G) (univ.filter fun x : G => (g * x) ^ 2 = 1)
  have hle : (S G ∪ univ.filter fun x : G => (g * x) ^ 2 = 1).card ≤ Fintype.card G :=
    card_le_univ _
  have hinter : S G ∩ (univ.filter fun x : G => (g * x) ^ 2 = 1) =
      univ.filter fun x : G => x ^ 2 = 1 ∧ (g * x) ^ 2 = 1 := by
    rw [S, ← filter_and]
  rw [hinter, hS'] at hunion
  have h1 := card_le_card hT
  have htop : C = ⊤ := big_sub C (by omega)
  intro z
  have hz : z ∈ C := htop ▸ Subgroup.mem_top z
  rw [Subgroup.mem_centralizer_singleton_iff] at hz
  exact hz.symm

theorem crit (h : 3 * Fintype.card G < 4 * (univ.filter fun x : G => orderOf x = 2).card) :
    ∀ x : G, x ^ 2 = 1 := by
  have hS := card_S_big h
  set H : Subgroup G := Subgroup.closure ((S G : Finset G) : Set G)
  have key : ∀ x ∈ H, x ^ 2 = 1 ∧ ∀ z : G, x * z = z * x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      have hx2 : x ^ 2 = 1 := by simpa [S] using hx
      exact ⟨hx2, central hS hx2⟩
    | one => simp
    | mul x y _ _ hx hy =>
      refine ⟨?_, fun z => ?_⟩
      · rw [sq, mul_assoc, ← mul_assoc y, ← hx.2 y, mul_assoc, ← mul_assoc, ← sq, ← sq, hx.1,
          hy.1, one_mul]
      · rw [mul_assoc, hy.2 z, ← mul_assoc, hx.2 z, mul_assoc]
    | inv x _ hx =>
      rw [inv_eq_of_sq hx.1]; exact hx
  classical
  have hsub : S G ⊆ univ.filter (· ∈ H) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    exact Subgroup.subset_closure (by simpa using hx)
  have hSle := card_le_card hsub
  have htop : H = ⊤ := big_sub H (by omega)
  intro x
  exact (key x (htop ▸ Subgroup.mem_top x)).1

end InvolutionCriterion

theorem OMA.solution : type_of% @OMA.S_mse_3550096_c2.main := by
  intro G _ _ _ h
  exact InvolutionCriterion.crit h
