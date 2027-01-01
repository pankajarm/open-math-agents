import OMAStatements.S_mo_108131_c2
import Mathlib

namespace LusztigCech
open OMA.S_mo_108131_c2 LaurentPolynomial

lemma sec_eq (I : Set ℤ) : sections I = Finsupp.supported ℂ ℂ I :=
  (Finsupp.supported_eq_span_single ℂ I).symm

lemma sec_single (i : ℤ) : sections {i} = Submodule.span ℂ {Finsupp.single i 1} := by
  simp [sections]

lemma h0_eq (n i : ℤ) : h0 n i = if 0 ≤ i ∧ i ≤ n then 1 else 0 := by
  unfold h0
  split_ifs with h
  · have : sections {j | 0 ≤ j} ⊓ sections {j | j ≤ n} ⊓ sections {i} = sections {i} := by
      rw [inf_eq_right, sec_eq, sec_eq, sec_eq, ← Finsupp.supported_inter]
      apply Finsupp.supported_mono
      rintro _ rfl
      exact h
    rw [this, sec_single]
    exact finrank_span_singleton (by simp)
  · have : sections {j | 0 ≤ j} ⊓ sections {j | j ≤ n} ⊓ sections {i} = ⊥ := by
      rw [sec_eq, sec_eq, sec_eq, ← Finsupp.supported_inter, ← Finsupp.supported_inter,
        ← Finsupp.supported_empty (M := ℂ) (R := ℂ)]
      congr 1
      ext j
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨a, rfl⟩
      exact h a
    rw [this, finrank_bot]

lemma h1_eq (n i : ℤ) : h1 n i = if n < i ∧ i < 0 then 1 else 0 := by
  unfold h1
  rw [sec_single, Submodule.map_span, Set.image_singleton]
  have key : (sections {j | 0 ≤ j} ⊔ sections {j | j ≤ n}).mkQ (Finsupp.single i 1) = 0 ↔
      ¬ (n < i ∧ i < 0) := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sec_eq, sec_eq,
      ← Finsupp.supported_union, Finsupp.mem_supported, Finsupp.support_single_ne_zero _ one_ne_zero]
    simp only [Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_union, Set.mem_setOf_eq]
    omega
  split_ifs with h
  · exact finrank_span_singleton (fun h0 => key.mp h0 h)
  · rw [key.mpr h, Submodule.span_zero_singleton, finrank_bot]

/-- The signed multiplicity of `x^i`. -/
def mult (n i : ℤ) : ℤ := (if 0 ≤ i ∧ i ≤ n then 1 else 0) - (if n < i ∧ i < 0 then 1 else 0)

lemma mult_eq (n i : ℤ) : (h0 n i : ℤ) - (h1 n i : ℤ) = mult n i := by
  rw [h0_eq, h1_eq, mult]; push_cast; rfl

lemma mult_step (n i : ℤ) : mult (n + 1) i = mult n i + if i = n + 1 then 1 else 0 := by
  unfold mult; split_ifs <;> omega

variable {P : Type} [AddCommGroup P]

lemma e_mul (a b : P) : e a * e b = e (a + b) := by
  simp [e, AddMonoidAlgebra.single_mul_single]

noncomputable def E (α l : P) (n : ℤ) : 𝓡 P := ∑ᶠ i : ℤ, mult n i • e (l - i • α)

lemma E_fin (α l : P) (n : ℤ) : (Function.support fun i => mult n i • e (l - i • α)).Finite := by
  apply (Set.finite_Icc (min 0 n) (max 0 n)).subset
  intro i hi
  by_contra h
  apply hi
  have : mult n i = 0 := by
    simp only [Set.mem_Icc] at h
    unfold mult; split_ifs <;> omega
  simp [this]

lemma E_step (α l : P) (n : ℤ) : E α l (n + 1) = E α l n + e (l - (n + 1) • α) := by
  have hf : (Function.support fun i : ℤ =>
      (if i = n + 1 then (1 : ℤ) else 0) • e (l - i • α)).Finite := by
    apply (Set.finite_singleton (n + 1)).subset
    intro i hi
    by_contra h
    exact hi (by simp [show i ≠ n + 1 from h])
  have h1 : ∑ᶠ i : ℤ, (if i = n + 1 then (1 : ℤ) else 0) • e (l - i • α) =
      e (l - (n + 1) • α) := by
    rw [finsum_eq_single _ (n + 1) (fun i hi => by simp [hi])]
    simp
  unfold E
  rw [← h1, ← finsum_add_distrib (E_fin α l n) hf]
  simp only [mult_step, add_smul]

lemma E_formula (α l : P) (n : ℤ) :
    (e α - 1) * E α l n = e (l + α) - e (l - n • α) := by
  have st : ∀ n : ℤ, (e α - 1) * e (l - (n + 1) • α) = e (l - n • α) - e (l - (n + 1) • α) := by
    intro n
    rw [sub_mul, e_mul, one_mul]
    congr 2
    rw [add_smul, one_smul]; abel
  induction n using Int.inductionOn' (b := -1) with
  | zero =>
    have : E α l (-1) = 0 := by
      unfold E
      apply finsum_eq_zero_of_forall_eq_zero
      intro i
      have : mult (-1) i = 0 := by unfold mult; split_ifs <;> omega
      simp [this]
    rw [this, mul_zero]; simp
  | succ k _ ih =>
    rw [E_step, mul_add, ih, st]; abel
  | pred k _ ih =>
    have a := E_step α l (k - 1)
    have b := st (k - 1)
    rw [sub_add_cancel] at a b
    rw [a, mul_add, b] at ih
    linear_combination ih

lemma euler_eq (α : P) (c : P →+ ℤ) (l : P) : euler α c l = E α l (c l) := by
  unfold euler E
  simp only [mult_eq]

lemma cancel (α : P) (c : P →+ ℤ) (hc : c α = 2) (t : 𝓡 P) (h : (e α - 1) * t = 0) : t = 0 := by
  by_contra ht
  have hs : t.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h0 => ht (AddMonoidAlgebra.coeff_eq_zero.mp h0))
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image t.coeff.support c hs
  have h2 : e α * t = t := by rw [sub_mul, one_mul] at h; exact sub_eq_zero.mp h
  have h3 : t.coeff (x - α) = t.coeff x := by
    have := AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := t) (r := (1 : LaurentPolynomial ℤ))
      (m := α) (m₁ := x) (x - α) (fun m' _ => by rw [eq_sub_iff_add_eq, add_comm])
    rw [one_mul] at this
    rw [← this]
    exact DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h2) x
  have h4 : x - α ∈ t.coeff.support := by
    rw [Finsupp.mem_support_iff, h3]; exact Finsupp.mem_support_iff.mp hx
  have := hmin _ h4
  rw [_root_.map_sub, hc] at this
  omega

lemma Ts_formula (α : P) (c : P →+ ℤ) (hc : c α = 2) (l : P) :
    (e α - 1) * Ts α c l =
      (e l - e (l - c l • α)) - q P * (e l - e (l - c l • α) * e α) := by
  have h1 := E_formula α l (c l)
  have h2 := E_formula α (l - α) (c (l - α))
  rw [← euler_eq] at h1 h2
  have a : l - α - c (l - α) • α = l - c l • α + α := by
    rw [_root_.map_sub, hc, sub_smul, two_smul]; abel
  rw [a, sub_add_cancel, ← e_mul] at h2
  have h3 : e α * e l = e (l + α) := by rw [e_mul, add_comm]
  unfold Ts
  linear_combination h1 - q P * h2 - h3

end LusztigCech

open LusztigCech OMA.S_mo_108131_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_108131_c2.main := by
  intro P _ α c hc l
  refine ⟨?_, fun t => ⟨?_, fun h => ?_⟩⟩
  · apply (Set.finite_Icc (min 0 (c l)) (max 0 (c l))).subset
    intro i hi
    simp only [Set.mem_setOf_eq, h0_eq, h1_eq] at hi
    simp only [Set.mem_Icc]
    split_ifs at hi <;> omega
  · rintro rfl
    exact Ts_formula α c hc l
  · apply sub_eq_zero.mp
    apply cancel α c hc
    rw [mul_sub, h, Ts_formula α c hc l, sub_self]
