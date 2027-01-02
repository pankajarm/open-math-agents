import OMAStatements.S_mo_353713_c2
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.GeomSum
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_353713_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_353713_c2.main := by
  intro K inst ft hm
  let m := Fintype.card Kˣ
  have eig (f : Functions K) (r : ℕ) (g : Kˣ) :
      scale g (part r f) = (g : K)^r • part r f := by
    funext p
    simp only [part, scale, Pi.smul_apply, sum_apply, smul_eq_mul]
    rw [mul_left_comm ((g : K)^r)]
    apply congrArg ((m : K)⁻¹ * ·)
    rw [← Equiv.sum_comp (Equiv.mulLeft g), mul_sum]
    apply sum_congr rfl
    intro h _
    have aux (x : K) : (↑((g*h)⁻¹) : K) * ((g : K)*x) = (↑(h⁻¹):K)*x := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc (↑g⁻¹ : K), Units.inv_mul, one_mul]
    change (↑(g*h) : K)^r * f ((↑((g*h)⁻¹) : K)*((g : K)*p.1), (↑((g*h)⁻¹) : K)*((g : K)*p.2)) = _
    rw [aux, aux, Units.val_mul, mul_pow, mul_assoc]
  have recon (f : Functions K) : (∑ r ∈ range m, part r f) = f := by
    funext p
    simp only [part, sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    rw [sum_comm, sum_eq_single_of_mem (1 : Kˣ) (mem_univ _)]
    · simp [scale, m, hm]
    · intro g _ hg
      have hn : (g : K) ≠ 1 := fun h => hg (Units.ext h)
      have hp : (g : K)^m = 1 := by
        rw [← Units.val_pow_eq_pow_val]
        simp [m]
      rw [← sum_mul, geom_sum_eq hn, hp, sub_self, zero_div, zero_mul]
  refine ⟨eig, recon, ?_⟩
  intro W
  constructor
  · intro hw f hf r _
    unfold part
    apply W.smul_mem
    exact W.sum_mem fun g _ => W.smul_mem _ (hw f hf g⁻¹)
  · intro hw f hf g
    have he : scale g f = ∑ r ∈ range m, scale g (part r f) := by
      funext p
      simp only [sum_apply, scale]
      exact (congrFun (recon f) _).symm.trans (sum_apply _ _ _)
    rw [he]
    apply W.sum_mem
    intro r hr
    rw [eig]
    exact W.smul_mem _ (hw f hf r (mem_range.mp hr))
