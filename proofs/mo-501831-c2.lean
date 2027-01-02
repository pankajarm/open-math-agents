import OMAStatements.S_mo_501831_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_501831_c2

variable {I K : Type} [Field K]

private theorem distinct (ι : ℚ →+* K) {p : ℕ} (hp : 1 < p) :
    Function.Injective (eig ι p) := by
  have h1 : (1:ℚ) < p := by exact_mod_cast hp
  have hι : Function.Injective ι := by
    intro a b e
    by_contra h
    have he := congrArg ι (mul_inv_cancel₀ (sub_ne_zero.mpr h))
    rw [map_mul, map_sub, e, sub_self, zero_mul, map_one] at he
    exact zero_ne_one he
  exact hι.comp (zpow_right_strictMono₀ h1).injective

private theorem extract (ι : ℚ →+* K) {p : ℕ} (hp : 1 < p)
    (w : I → ℤ) (W : Submodule K (I → K)) (hW : ∀ x ∈ W, phi ι p w x ∈ W)
    (x : I → K) (hx : x ∈ W) (r : ℤ) (s : Finset ℤ) :
    ∃ y ∈ W, (∀ i, w i = r → y i = x i) ∧
      (∀ i, w i ∈ s → w i ≠ r → y i = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ _ => rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y,hy,hkeep,hkill⟩ := ih
    by_cases h : a = r
    · subst a
      refine ⟨y, hy, hkeep, ?_⟩
      intro i hmem hne
      exact hkill i ((Finset.mem_insert.mp hmem).resolve_left hne) hne
    · let c := eig ι p r - eig ι p a
      have hc : c ≠ 0 := sub_ne_zero.mpr ((distinct ι hp).ne (Ne.symm h))
      refine ⟨c⁻¹ • (phi ι p w y - eig ι p a • y),
        W.smul_mem _ (W.sub_mem (hW y hy) (W.smul_mem _ hy)), ?_, ?_⟩
      · intro i hi
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, phi, hi, hkeep i hi]
        rw [← sub_mul, ← mul_assoc]
        exact (congrArg (fun z => z * x i) (inv_mul_cancel₀ hc)).trans (one_mul _)
      · intro i hmem hne
        rcases Finset.mem_insert.mp hmem with hi | hi
        · simp [phi, hi]
        · simp [phi, hkill i hi hne]

theorem OMA.solution : type_of% @OMA.S_mo_501831_c2.main := by
  intro I J K k fi fj ι p hp w v
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A
    constructor
    · intro ha
      constructor
      · intro x
        funext j
        simp only [act, phi, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : v j = w i
        · rw [h, mul_left_comm]
        · simp [ha j i h]
      · intro r x hx j hj
        apply Finset.sum_eq_zero
        intro i _
        by_cases h : v j = w i
        · simp [hx i (by omega)]
        · simp [ha j i h]
    · rintro ⟨hc, _⟩ j i hne
      let e := fun a => if a = i then (1:K) else 0
      have h := congrFun (hc e) j
      simp [act, phi, e] at h
      by_contra hji
      apply hne
      apply distinct ι hp
      apply mul_left_cancel₀ hji
      rw [mul_comm (A j i) (eig ι p (v j))]
      exact h.symm
  · intro x y
    constructor
    · funext t
      have h : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      simp only [phi, pureTensor, eig, zpow_add₀ h, map_mul]
      ring
    · intro r s hx hy t ht
      change w t.1 + v t.2 < r+s at ht
      by_cases h : w t.1 < r
      · simp [pureTensor, hx _ h]
      · simp [pureTensor, hy t.2 (by omega)]
  · intro W hW x hx
    have mem (i : I) : w i ∈ Finset.univ.image w :=
      Finset.mem_image_of_mem w (Finset.mem_univ _)
    constructor
    · intro r
      obtain ⟨y, hy, keep, kill⟩ := extract ι hp w W hW x hx r (Finset.univ.image w)
      have he : part w r x = y := by
        funext i
        by_cases h : w i = r
        · simp [part, h, keep i h]
        · simp [part, h, kill i (mem i) h]
      exact he.symm ▸ hy
    · funext i
      simp [Finset.sum_apply, part, mem i]
