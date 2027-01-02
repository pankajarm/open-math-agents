import OMAStatements.S_mo_44608_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Logic.Function.Iterate

open OMA.S_mo_44608_c2

theorem OMA.solution : type_of% @OMA.S_mo_44608_c2.main := by
  intro D H V _ _ _ _ σ m hm per b p F P q hq kerB exactB equivB equivP pure x z nz eig
  by_cases px : p x = 0
  · obtain ⟨f,hf⟩ := (exactB x).mp px
    have iter (n : Nat) : b (fun i => f (σ^[n] i)) = z^n • x := by
      induction n with
      | zero => simpa using hf
      | succ n ih =>
        calc
          _ = F (b (fun i => f (σ^[n] i))) := by
            rw [equivB]
            simp only [Function.iterate_succ_apply]
          _ = z^(n+1) • x := by rw [ih, map_smul, eig, pow_succ, mul_smul]
    have h : b (fun i => f (σ^[m] i)) = x := by simpa only [per] using hf
    have e := (iter m).symm.trans h
    by_cases r : z^m = 1
    · have n : Complex.normSq z = 1 := by
        apply (pow_left_inj₀ (Complex.normSq_nonneg z) zero_le_one hm.ne').mp
        rw [← map_pow, r, map_one, one_pow]
      exact ⟨Or.inl ⟨px, r, n⟩, n.le.trans hq.le⟩
    · have c : b ((z^m - 1) • f) = 0 := by rw [map_smul, hf, sub_smul, e, one_smul, sub_self]
      apply False.elim
      apply nz
      rw [← hf]
      apply (kerB f).mpr
      intro i j
      have a := (kerB _).mp c i j
      exact mul_left_cancel₀ (sub_ne_zero.mpr r) a
  · have e : P (p x) = z • p x := by rw [← equivP, eig, map_smul]
    have h := pure _ _ px e
    exact ⟨Or.inr ⟨px,h⟩, h.le⟩
