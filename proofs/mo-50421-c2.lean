import OMAStatements.S_mo_50421_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_50421_c2

private lemma leading {F G : Series} {α β : ℝ} {n m : ℕ}
    (hf : First F n) (hg : First G m) (h : Solves α β F G) : β + m = α + n := by
  have e := h (n+m)
  unfold wronskian at e
  rw [Finset.sum_eq_single_of_mem n (by simp)] at e
  · rw [show n+m-n=m by omega] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hg.1)).resolve_right hf.1)
  · intro i hi0 hi
    have gi := Finset.mem_range.mp hi0
    rcases lt_or_gt_of_ne hi with l|g
    · rw [hf.2 i l,mul_zero,zero_mul]
    · rw [hg.2 _ (by omega),mul_zero]

private lemma multiple (F : Series) (α c : ℝ) :
    Solves α α F (fun i => c * F i) := by
  intro k
  let t := fun i : ℕ =>
    (α + ((k-i : ℕ) : ℝ) - (α + (i:ℝ))) * F i * (c * F (k-i))
  have e : (∑ i ∈ Finset.range (k+1), t i) = ∑ i ∈ Finset.range (k+1), -t i := by
    rw [← Finset.sum_range_reflect t (k+1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [t, Nat.add_sub_cancel, show k-(k-i) = i by omega]
    ring
  rw [Finset.sum_neg_distrib] at e
  change (∑ i ∈ Finset.range (k+1), t i) = 0
  linarith

private lemma force {F G : Series} {n : ℕ} {α c : ℝ}
    (hf : First F n) (h : Solves α α F G) (e : G n = c * F n) :
    ∀ i, G i = c * F i := by
  classical
  let D : Series := fun i => G i - c * F i
  have hd : Solves α α F D := by
    intro k
    have eq : wronskian α α F D k =
        wronskian α α F G k - wronskian α α F (fun i => c * F i) k := by
      unfold wronskian
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_sub _ _ _
    rw [eq,h k,multiple F α c k,sub_self]
  intro i
  by_contra bad
  have hex : ∃ j, D j ≠ 0 := ⟨i,sub_ne_zero.mpr bad⟩
  have hfirst : First D (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun j hj => not_not.mp (Nat.find_min hex hj)⟩
  have eq : Nat.find hex = n := Nat.cast_injective (add_left_cancel (leading hf hfirst hd))
  rw [eq] at hfirst
  exact hfirst.1 (sub_eq_zero.mpr e)

private lemma shift {F G : Series} {α β : ℝ} {n m : ℕ}
    (hf : First F n) (hg : First G m) (k : ℕ) :
    wronskian α β F G (n+m+k) =
      wronskian (α+n) (β+m) (fun i => F (n+i)) (fun i => G (m+i)) k := by
  let w := fun i : ℕ =>
    (β + ((n+m+k-i : ℕ) : ℝ) - (α + (i:ℝ))) * F i * G (n+m+k-i)
  change (∑ i ∈ Finset.range (n+m+k+1), w i) = _
  have h0 : ∑ i ∈ Finset.range n, w i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [w,hf.2 _ (Finset.mem_range.mp hi)]
  have h1 : (∑ i ∈ Finset.range m, w (n+(k+1+i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have gi := Finset.mem_range.mp hi
    simp only [w,hg.2 (n+m+k-(n+(k+1+i))) (by omega),mul_zero]
  rw [show n+m+k+1=n+(k+1+m) by omega, Finset.sum_range_add, h0, zero_add,
    Finset.sum_range_add, h1, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have gi := Finset.mem_range.mp hi
  dsimp [w]
  rw [show n+m+k-(n+i) = m+(k-i) by omega,Nat.cast_add m,Nat.cast_add n]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_50421_c2.main := by
  constructor
  · intro F n hf G e
    constructor
    · intro h
      funext i
      simpa only [one_mul] using force (c := 1) hf h (by rw [one_mul,e]) i
    · rintro rfl
      simpa only [one_mul] using multiple G 0 1
  intro F G n m α β hf hg
  constructor
  · intro h
    have hlead := leading hf hg h
    refine ⟨hlead, ?_⟩
    have h0 : First (fun i => F (n+i)) 0 :=
      ⟨by simpa using hf.1, fun i hi => by omega⟩
    have hshift : Solves (α+n) (α+n) (fun i => F (n+i)) (fun i => G (m+i)) := by
      intro k
      have e := h (n+m+k)
      rw [shift hf hg,hlead] at e
      exact e
    exact force (c := G m / F n) h0 hshift (by simp [div_mul_cancel₀ _ hf.1])
  · rintro ⟨hlead, hcoeff⟩ k
    by_cases h : n+m ≤ k
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [shift hf hg,hlead,show (fun i => G (m+i)) =
        (fun i => G m / F n * F (n+i)) from funext hcoeff]
      exact multiple _ _ _ l
    · unfold wronskian
      refine Finset.sum_eq_zero fun i hi => ?_
      have gi := Finset.mem_range.mp hi
      by_cases e : i < n
      · rw [hf.2 i e,mul_zero,zero_mul]
      · rw [hg.2 _ (by omega),mul_zero]
