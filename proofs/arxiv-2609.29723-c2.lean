import OMAStatements.S_arxiv_2609_29723_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2609_29723_c2 Finset

private lemma fixed :
    ∀ r M : ℕ → ℝ, (∀ i, 0 < r (i+1) ∧ r (i+1) < r i ∧ 0 < M i) →
      (∀ n > 0, ∃ d, admissible d n ∧ energy r M d n = (resistance r M n)⁻¹ ∧
         ∀ e, admissible e n →
           energy r M e n = energy r M d n + energy r M (fun i => e i - d i) n ∧
           energy r M d n ≤ energy r M e n) ∧
      ((∀ ε > 0, ∃ n > 0, ∃ d, admissible d n ∧ energy r M d n < ε) ↔
       ∀ B > 0, ∃ n > 0, B < resistance r M n) := by
  intro r M h
  have pos (i : ℕ) : 0 < weight r M i :=
    div_pos (h i).2.2 (pow_pos (sub_pos.mpr (h i).2.1) 2)
  have rp (n : ℕ) (hn : 0 < n) : 0 < resistance r M n := by
    unfold resistance
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (pos i)) ⟨0,mem_range.mpr hn⟩
  have opt (n : ℕ) (hn : 0 < n) :
      ∃ d, admissible d n ∧ energy r M d n = (resistance r M n)⁻¹ ∧
         ∀ e, admissible e n →
           energy r M e n = energy r M d n + energy r M (fun i => e i - d i) n ∧
           energy r M d n ≤ energy r M e n := by
    let c := (resistance r M n)⁻¹
    let d (i : ℕ) := (weight r M i)⁻¹ * c
    have uniform (i : ℕ) : weight r M i * d i = c := by
      unfold d
      rw [← mul_assoc,mul_inv_cancel₀ (pos i).ne',one_mul]
    have valid : admissible d n := by
      refine ⟨fun i _ => mul_nonneg (inv_pos.mpr (pos i)).le (inv_pos.mpr (rp n hn)).le,?_⟩
      unfold d
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (rp n hn).ne'
    refine ⟨d,valid,?_,?_⟩
    · unfold energy
      calc
        _ = ∑ i ∈ range n, c * d i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_two,← mul_assoc,uniform]
        _ = _ := by rw [← Finset.mul_sum,valid.2,mul_one]
    · intro e he
      have cross : (∑ i ∈ range n, 2*c*(e i - d i)) = 0 := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,he.2,valid.2,sub_self,mul_zero]
      have eq : energy r M e n = energy r M d n + energy r M (fun i => e i-d i) n := by
        conv_rhs => rw [← add_zero (energy _ _ _ _ + _),← cross]
        unfold energy
        rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← uniform i]
        ring
      have nonneg : 0 ≤ energy r M (fun i => e i-d i) n :=
        Finset.sum_nonneg fun i _ => mul_nonneg (pos i).le (sq_nonneg _)
      exact ⟨eq,by linarith⟩
  refine ⟨opt,?_⟩
  constructor
  · intro small B hB
    obtain ⟨n,hn,e,he,low⟩ := small _ (inv_pos.mpr hB)
    obtain ⟨d,hd,exactval,minimal⟩ := opt n hn
    have below := lt_of_le_of_lt (minimal e he).2 low
    rw [exactval] at below
    exact ⟨n,hn,(inv_lt_inv₀ (rp n hn) hB).mp below⟩
  · intro large ε he
    obtain ⟨n,hn,high⟩ := large _ (inv_pos.mpr he)
    obtain ⟨d,hd,exactval,minimal⟩ := opt n hn
    refine ⟨n,hn,d,hd,?_⟩
    rw [exactval]
    have below := (inv_lt_inv₀ (rp n hn) (inv_pos.mpr he)).mpr high
    simpa using below

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29723_c2.main := by
  intro r M h
  have zero (X : ℕ → ℝ) : shift X 0 = X := by
    funext i
    simp [shift]
  refine ⟨(fixed r M h).1, ?_⟩
  constructor
  · intro small
    apply (fixed r M h).2.mp
    simpa only [zero] using small 0
  · intro large s
    have hs (i : ℕ) : 0 < shift r s (i+1) ∧ shift r s (i+1) < shift r s i ∧
        0 < shift M s i := h (s+i)
    apply (fixed _ _ hs).2.mpr
    intro B hB
    have nonneg (k n : ℕ) : 0 ≤ resistance (shift r k) (shift M k) n := by
      unfold resistance
      apply Finset.sum_nonneg
      intro i _
      apply inv_nonneg.mpr
      exact div_nonneg (h (k+i)).2.2.le (sq_nonneg _)
    have decomp (i j : ℕ) : resistance r M (i+j) =
        resistance r M i + resistance (shift r i) (shift M i) j :=
      Finset.sum_range_add (fun k => (weight r M k)⁻¹) i j
    have pos : 0 ≤ resistance r M s := by
      simpa only [zero] using nonneg 0 s
    obtain ⟨n, hn, high⟩ := large _ (add_pos_of_pos_of_nonneg hB pos)
    refine ⟨n,hn,?_⟩
    have balance := decomp s n
    rw [Nat.add_comm s n, decomp] at balance
    linarith [nonneg n s]
