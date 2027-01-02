import OMAStatements.S_arxiv_2308_02649_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_arxiv_2308_02649_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649_c2.main := by
  classical
  intro R cr fr nt dec χ ψ h1 mul primitive add orth
  have scale (a : R) (u : Rˣ) : χ u.val * gauss χ ψ (a*u.val) = gauss χ ψ a := by
    unfold gauss
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Units.mulLeft u)
    intro x
    change χ u.val * (χ x * ψ (a*u.val*x)) = χ (u.val*x) * ψ (a*(u.val*x))
    rw [mul u x,mul_assoc a,mul_assoc (χ u.val)]
  have van (a : R) (ha : ¬IsUnit a) : gauss χ ψ a = 0 := by
    obtain ⟨u,hu,hne⟩ := primitive a ha
    have h := scale a u
    rw [hu] at h
    have z : (χ u.val - 1) * gauss χ ψ a = 0 := by rw [sub_mul,h,one_mul,sub_self]
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne)
  have total : (∑ a : R, gauss χ ψ a * ψ (-a)) = (Fintype.card R : ℂ) := by
    unfold gauss
    simp only [Finset.sum_mul, mul_assoc,add]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,orth]
    rw [Finset.sum_eq_single_of_mem (1:R) (Finset.mem_univ _)]
    · simp [h1]
    · intro x _ hx
      simp [sub_ne_zero.mpr hx]
  have one : gauss χ ψ 1 ≠ 0 := by
    intro h
    have bad (a : R) : gauss χ ψ a = 0 := by
      by_cases u : IsUnit a
      · obtain ⟨u,rfl⟩ := u
        have eq := scale u.val u⁻¹
        simpa [h] using eq.symm
      · exact van a u
    have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    exact hn (by simpa [bad] using total.symm)
  have criterion (a : R) : gauss χ ψ a ≠ 0 ↔ IsUnit a := by
    constructor
    · intro h
      by_contra hn
      exact h (van a hn)
    · rintro ⟨u,rfl⟩ h
      have eq := scale 1 u
      rw [one_mul,h,mul_zero] at eq
      exact one eq.symm
  refine ⟨criterion,?_⟩
  intro I J fi fj D W j₀ unique
  unfold shells
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
  · have prod : (∏ i, gauss χ ψ (D j₀ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (criterion _).mpr ((unique j₀).mpr rfl i)
    simp [prod]
  · intro j _ hj
    obtain ⟨i,hi⟩ := not_forall.mp (mt (unique j).mp hj)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (van _ hi),mul_zero]
