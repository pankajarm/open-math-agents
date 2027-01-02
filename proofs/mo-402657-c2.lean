import OMAStatements.S_mo_402657_c2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_402657_c2 MeasureTheory Filter
open scoped Topology

private def cell (n : ℕ) := Set.Ico ((n:ℝ)+1) ((n:ℝ)+1+1)

private lemma floor_cell {n : ℕ} {x : ℝ} (hx : x ∈ cell n) : ⌊x⌋₊ = n + 1 := by
  rw [Nat.floor_eq_iff' (by omega), Nat.cast_add,Nat.cast_one]
  exact hx

private lemma cover : (⋃ n, cell n) = Set.Ici 1 := by
  ext x
  rw [Set.mem_iUnion,Set.mem_Ici]
  constructor
  · rintro ⟨n,hx⟩
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hx.1
  · intro hx
    have hp : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    refine ⟨⌊x⌋₊ - 1,?_⟩
    have e : ((⌊x⌋₊ - 1 : ℕ):ℝ)+1 = (⌊x⌋₊:ℝ) := by
      rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel]
    rw [cell,e]
    exact ⟨Nat.floor_le (zero_le_one.trans hx),Nat.lt_floor_add_one x⟩

private lemma area (n : ℕ) : (∫ x in cell n, step x) = energy n := by
  have e : Set.EqOn step (fun x => M (n+1)^2 * x⁻¹) (cell n) := by
    intro x hx
    rw [step,floor_cell hx]
  rw [cell,setIntegral_congr_fun measurableSet_Ico e,integral_const_mul,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    integral_inv_of_pos (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]
  simp [energy,L]

private lemma nextC (n : ℕ) : C (n+1) = C n + M (n+1) * (L (n+1) - L n) := by
  unfold C M
  rw [Finset.sum_range_succ,Finset.sum_range_succ,add_mul,← add_assoc,add_left_inj,
    Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma parts (n : ℕ) :
    ∑ i ∈ Finset.range n, energy i = M n * C n + triangle n := by
  induction n with
  | zero => simp [M,triangle]
  | succ n ih =>
    have eq : M (n+1) = M n + a n := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ,ih,nextC,energy,eq]
    unfold triangle
    rw [Finset.sum_range_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_402657_c2.main := by
  intro int pl
  have ds : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j ne
    rw [Set.disjoint_left]
    intro x hi hj
    exact ne (Nat.succ.inj ((floor_cell hi).symm.trans (floor_cell hj)))
  have h : HasSum energy I := by
    have h := hasSum_integral_iUnion (s := cell) (fun i => measurableSet_Ico) ds
      (show IntegrableOn step (⋃ i, cell i) volume from cover.symm ▸ int)
    simp only [cover,area] at h
    rw [pl]
    exact h
  refine ⟨h,parts,?_⟩
  intro hm hc
  have p := h.tendsto_sum_nat.sub (hm.mul hc)
  simpa only [parts,add_sub_cancel_left,zero_mul,sub_zero] using p
