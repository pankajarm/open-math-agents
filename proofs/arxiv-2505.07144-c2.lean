import OMAStatements.S_arxiv_2505_07144_c2
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2505_07144_c2

variable {K : Type} [Field K]

private def wt (K : Type) [Field K] (r i : ℕ) : K :=
  ∏ j ∈ Finset.range r, ((i+(j+1) : ℕ) : K)

private theorem iterE (f : ℕ → K) (r i : ℕ) :
    ((E^[r]) f) i = wt K r i * f (i+r) := by
  induction r generalizing f with
  | zero => simp [wt]
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih (E f), E]
    unfold wt
    rw [Finset.prod_range_succ, mul_assoc]
    simp only [Nat.add_assoc]

private theorem van {p : ℕ} [CharP K p] {f : ℕ → K}
    (hf : E f = 0) {i : ℕ} (hi : ¬ p ∣ i) : f i = 0 := by
  cases i with
  | zero => exact (hi (dvd_zero _)).elim
  | succ i =>
    have h : ((i+1 : ℕ) : K) * f (i+1) = 0 := congrFun hf i
    exact (mul_eq_zero.mp h).resolve_left (mt (CharP.cast_eq_zero_iff K p _).mp hi)

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_07144_c2.main := by
  intro F _ p k _ hp d
  have hd : (d : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr (dvd_mul_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    constructor
    · intro i hi
      rw [E, hh _ (by omega), mul_zero]
    · funext i
      have hm := Nat.mod_lt i (show 0 < p by omega)
      let j := p-1-i%p
      have hj : j ∈ Finset.range p := Finset.mem_range.mpr (by unfold j; omega)
      have hc : ((i+(j+1) : ℕ) : F) = 0 := by
        apply (CharP.cast_eq_zero_iff F p _).mpr
        refine ⟨i/p+1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.mod_add_div i p
        unfold j
        omega
      rw [iterE, wt, Finset.prod_eq_zero hj hc, zero_mul]
      rfl
  · intro c
    refine ⟨fun i => if i = d then c else 0, ?_, ?_, if_pos rfl⟩
    · intro i hi
      exact if_neg (by omega)
    · funext i
      by_cases hi : i+1 = d
      · simp only [E, hi, hd, zero_mul, Pi.zero_apply]
      · simp only [E, if_neg hi, mul_zero, Pi.zero_apply]
  · intro f g hf hg hEf hEg
    constructor
    · intro he
      let h := fun t : ℕ => if t ≤ d then
        (f (t-(p-1)) - g (t-(p-1))) / wt F (p-1) (t-(p-1)) else 0
      refine ⟨h, fun t ht => if_neg (by omega), ?_⟩
      funext i
      rw [Pi.sub_apply, iterE]
      simp only [h, Nat.add_sub_cancel]
      by_cases hlarge : d ≤ i
      · have eq : f i = g i := by
          rcases hlarge.eq_or_lt with rfl | hlt
          · exact he
          · rw [hf i hlt, hg i hlt]
        rw [eq, sub_self, if_neg (by omega), mul_zero]
      by_cases hi : p ∣ i
      · have hgap : i+(p-1) ≤ d := by
          obtain ⟨j, hj⟩ := hi
          have hjk : j < k := by
            by_contra! hjk
            apply hlarge
            rw [hj]
            exact Nat.mul_le_mul_left p hjk
          have := Nat.mul_le_mul_left p hjk
          rw [Nat.mul_succ] at this
          unfold d
          omega
        have hw : wt F (p-1) i ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro j hj
          have hj' := Finset.mem_range.mp hj
          have hiz := (CharP.cast_eq_zero_iff F p i).mpr hi
          rw [Nat.cast_add, hiz, zero_add]
          intro hc
          have := Nat.le_of_dvd (show 0 < j+1 by omega)
            ((CharP.cast_eq_zero_iff F p _).mp hc)
          omega
        rw [if_pos hgap, mul_div_cancel₀ _ hw]
      · simp [van hEf hi, van hEg hi]
    · rintro ⟨h, hh, he⟩
      have hz := congrFun he d
      rw [Pi.sub_apply, iterE, hh _ (by omega), mul_zero] at hz
      exact sub_eq_zero.mp hz
