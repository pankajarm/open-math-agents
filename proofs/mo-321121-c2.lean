import OMAStatements.S_mo_321121_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_321121_c2

private theorem size_nn (x : V) : 0 ≤ size x :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

private theorem e_big (x : V) : size x ≤ energy x := by
  unfold energy
  linarith [size_nn (J x), size_nn (J (J x))]

private theorem nilJ (x : V) : J (J (J x)) = (0,0,0) := by
  simp only [J,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

private theorem linearJ (w : ℝ) (x y : V) :
    J (mix w x y) = mix w (J x) (J y) := by
  simp only [J,mix,Prod.mk.injEq]
  constructor
  · ring
  · constructor <;> ring

private theorem mix_le (w : ℝ) (hw : 0 < w) (h1 : w ≤ 1) (x y : V) :
    size (mix w x y) ≤ (1-w)*size x + w*size y := by
  have h (a b : ℝ) : |(1-w)*a+w*b| ≤ (1-w)*|a|+w*|b| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_pos hw]
  dsimp [size,mix]
  linarith [h x.1 y.1,h x.2.1 y.2.1,h x.2.2 y.2.2]

private theorem contract (w : ℝ) (hw : 0 < w) (h1 : w ≤ 1) (x : V) :
    energy (mix w x (J x)) ≤ (1-w/2)*energy x := by
  unfold energy
  simp only [linearJ,nilJ]
  have h := mix_le w hw h1 (J (J x)) (0,0,0)
  have hz : size (0,0,0) = 0 := by simp [size]
  rw [hz] at h
  linarith [mix_le w hw h1 x (J x),mix_le w hw h1 (J x) (J (J x)),
    mul_nonneg hw.le (size_nn x)]

theorem OMA.solution : type_of% @OMA.S_mo_321121_c2.main := by
  constructor
  · rintro ⟨a,b,c⟩
    simp only [solved,Prod.mk.injEq]
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨by linarith,by linarith,by linarith⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp
  intro w hw h1
  have hq : 0 ≤ 1-w/2 := by linarith
  have hlt : 1-w/2 < 1 := by linarith
  have decay (x : V) (n : ℕ) : size (run J w x n) ≤ (1-w/2)^n * energy x := by
    apply (e_big _).trans
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,pow_succ',mul_assoc]
      exact (contract w hw h1 _).trans (mul_le_mul_of_nonneg_left ih hq)
  have gs (n : ℕ) : run GS w (1,2,0) n = ((1+w)^n,2*(1+w)^n,0) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,ih,pow_succ]
      simp only [mix,GS,Prod.mk.injEq]
      constructor
      · ring
      · constructor <;> ring
  refine ⟨decay,?_,gs,?_⟩
  · intro x ε he
    have h : 0 ≤ energy x := (size_nn x).trans (e_big x)
    have hp : 0 < energy x + 1 := by linarith
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos he hp) hlt
    refine ⟨N,?_⟩
    intro n hn
    have hn' := pow_le_pow_of_le_one hq hlt.le hn
    apply lt_of_le_of_lt (decay x n)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show energy x ≤ energy x + 1 by linarith) (pow_nonneg hq n))
    exact (lt_div_iff₀ hp).mp (lt_of_le_of_lt hn' hN)
  · intro M
    have hw' : 1 < 1+w := by linarith
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt M hw'
    refine ⟨N,?_⟩
    intro n hn
    rw [gs]
    exact hN.trans_le (pow_le_pow_right₀ hw'.le hn)
