import OMAStatements.S_arxiv_2310_17837_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2310_17837_c2

private theorem separate {I : Type} (s : Finset I) (x p : I → ℂ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j)
    (h : ∀ n : ℕ, n < s.card → (∑ i ∈ s, x i ^ n * p i) = 0) :
    ∀ i ∈ s, p i = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have inj (i) (hi : i ∈ s) (j) (hj : j ∈ s) :=
      hinj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have diff (n : ℕ) (hn : n < s.card) :
        (∑ i ∈ s, x i ^ n * ((x i - x a) * p i)) = 0 := by
      have hn' := h (n+1) (by rw [Finset.card_insert_of_notMem ha]; omega)
      have hn0 := h n (by rw [Finset.card_insert_of_notMem ha]; omega)
      rw [Finset.sum_insert ha] at hn' hn0
      calc
        _ = (∑ i ∈ s, x i ^ (n+1) * p i) - x a * (∑ i ∈ s, x i ^ n * p i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by
          rw [eq_neg_of_add_eq_zero_right hn',eq_neg_of_add_eq_zero_right hn0]
          ring
    have reduced := ih (fun i => (x i - x a) * p i) inj diff
    have rest (i) (hi : i ∈ s) : p i = 0 := by
      have hne : x i ≠ x a := by
        intro eq
        have ia := hinj i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self ..) eq
        exact ha (ia ▸ hi)
      exact (mul_eq_zero.mp (reduced i hi)).resolve_left (sub_ne_zero.mpr hne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h0 := h 0 (by rw [Finset.card_insert_of_notMem ha]; omega)
      rw [Finset.sum_insert ha,Finset.sum_eq_zero (fun j hj => by rw [rest j hj,mul_zero])] at h0
      simpa using h0
    · exact rest i hi

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837_c2.main := by
  intro I s x H W C A S E hinj hH htrace i hi
  have mixed : H i * star (W i) = C i / A i := by
    apply sub_eq_zero.mp
    apply separate s x (fun j => H j * star (W j) - C j / A j) hinj _ i hi
    intro n hn
    simp only [mul_sub,Finset.sum_sub_distrib,htrace n hn,sub_self]
  refine ⟨mixed,?_⟩
  intro hc ha hs hr
  have conj := congrArg star mixed
  rw [star_mul,star_star,hr] at conj
  apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero hc ha) hs)
  calc
    _ = (H i * star (H i)) * (W i * star (W i)) := by rw [hH i hi]
    _ = (H i * star (W i)) * (W i * star (H i)) := by ring
    _ = (C i / A i) * (C i / A i) := by rw [mixed,conj]
    _ = _ := by
      rw [mul_assoc (A i) (S i) (E i),mul_assoc (C i / A i)]
      rw [← div_div, mul_div_cancel₀ _ hs]
