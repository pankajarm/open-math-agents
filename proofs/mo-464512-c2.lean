import OMAStatements.S_mo_464512_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_464512_c2
namespace Series464512
variable {K : Type} [Field K] {n : ℕ}

lemma left (f : Series n K) : conv (scalar n 1) f = f := by
  funext w
  unfold conv
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [scalar]
  · intro i hi hn
    have hi' := Finset.mem_range.mp hi
    have h : w.take i ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_take_of_le (Nat.le_of_lt_succ hi'), List.length_nil] at this
      exact hn this
    simp [scalar,h]

lemma right (f : Series n K) : conv f (scalar n 1) = f := by
  funext w
  unfold conv
  rw [Finset.sum_eq_single_of_mem w.length (by simp)]
  · simp [scalar]
  · intro i hi hn
    have hi' := Finset.mem_range.mp hi
    have h : w.drop i ≠ [] := fun h => by
      have := List.drop_eq_nil_iff.mp h
      omega
    simp [scalar,h]

lemma fixed (D : Series n K →ₗ[K] Series n K) (h : vectorField D) (c : K) :
    D (scalar n c) = 0 := by
  have h1 := h.1 (scalar n 1) (scalar n 1)
  rw [left, right, left] at h1
  have z : D (scalar n 1) = 0 := add_left_cancel
    (show D (scalar n 1) + D (scalar n 1) = D (scalar n 1) + 0 by rw [← h1,add_zero])
  have hc : scalar n c = c • scalar n (1 : K) := by
    funext w
    by_cases hw : w = [] <;> simp [scalar,hw]
  rw [hc,map_smul,z,smul_zero]
end Series464512

theorem OMA.solution : type_of% @OMA.S_mo_464512_c2.main := by
  intro K _ _ n
  let E : Series n K →ₗ[K] Series n K := {
    toFun := fun f w => (w.length : K) * f w
    map_add' := by intros; funext; simp [mul_add]
    map_smul' := by intros; funext; simp [mul_left_comm]
  }
  have evalE (f : Series n K) (w) : E f w = (w.length : K) * f w := rfl
  have he : vectorField E := by
    constructor
    · intro f g
      funext w
      simp only [evalE,Pi.add_apply,conv,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have h : i ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [List.length_take_of_le h, List.length_drop, Nat.cast_sub h]
      ring
    · intro m
      exact ⟨m,fun f hf w hw => by rw [evalE,hf w hw,mul_zero]⟩
  refine ⟨E,he,evalE,?_⟩
  intro f
  have eq (h : E f = 0) : f = scalar n (f []) := by
    funext w
    by_cases hw : w = []
    · simp [hw,scalar]
    · have hn : (w.length : K) ≠ 0 := Nat.cast_ne_zero.mpr (by simpa using hw)
      have hf : (w.length : K) * f w = 0 := congrFun h w
      simpa [scalar,hw] using (mul_eq_zero.mp hf).resolve_left hn
  constructor
  · exact ⟨fun h => h E he,fun h D hd => by rw [eq h]; exact Series464512.fixed D hd _⟩
  · constructor
    · intro h
      refine ⟨f [],eq h,?_⟩
      intro c hc
      simpa [scalar] using (congrFun hc []).symm
    · rintro ⟨c,rfl,_⟩
      exact Series464512.fixed E he c
