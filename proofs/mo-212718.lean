import OMAStatements.S_mo_212718
import Mathlib

namespace OMA_H_S
open OMA.S_mo_212718

lemma tab (ops : ℕ → IntOp) : ∀ k j, j ≤ k → evalSLPTable ops k j = evalSLP ops j := by
  intro k
  induction k with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            rfl
  | succ k ih =>
    intro j hj
    by_cases h : j = k+1
    · subst h; rfl
    · simp only [evalSLPTable, if_neg h]; exact ih j (by omega)

lemma step (ops : ℕ → IntOp) (k : ℕ) : evalSLP ops (k+1) = (ops k).eval (evalSLPTable ops k) := by
  simp [evalSLP, evalSLPTable]

lemma ptab (ops : ℕ → PolyOp) : ∀ k j, j ≤ k → evalPolySLPTable ops k j = evalPolySLP ops j := by
  intro k
  induction k with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            rfl
  | succ k ih =>
    intro j hj
    by_cases h : j = k+1
    · subst h; rfl
    · simp only [evalPolySLPTable, if_neg h]; exact ih j (by omega)

lemma pstep (ops : ℕ → PolyOp) (k : ℕ) : evalPolySLP ops (k+1) = (ops k).eval (evalPolySLPTable ops k) := by
  simp [evalPolySLP, evalPolySLPTable]

lemma bound (ops : ℕ → IntOp) (L : ℕ) (hv : ValidSLP ops L) :
    ∀ k, k ≤ L → |evalSLP ops k| ≤ (2 : ℤ) ^ (2 ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp [evalSLP, evalSLPTable]
    | succ k =>
      have h : ∀ i, i ≤ k → |evalSLPTable ops k i| ≤ (2:ℤ) ^ (2^k) := by
        intro i hi
        rw [tab ops k i hi]
        refine le_trans (ih i (by omega) (by omega)) ?_
        exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)
      have e : (2:ℤ) ^ (2^(k+1)) = 2^(2^k) * 2^(2^k) := by rw [← pow_add, pow_succ]; congr 1; omega
      have two : (2:ℤ) ≤ 2^(2^k) := by
        calc (2:ℤ) = 2^1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
      have dbl : (2:ℤ) ^ (2^k) + 2^(2^k) ≤ 2^(2^(k+1)) := by
        rw [e]; nlinarith
      have hv' := hv k (by omega)
      rw [step]
      cases hop : ops k with
      | const0 => simp [IntOp.eval]
      | const1 => simp only [IntOp.eval, abs_one]; exact one_le_pow₀ (by norm_num)
      | add i j =>
        rw [hop] at hv'
        exact le_trans (abs_add_le _ _) (le_trans (add_le_add (h i hv'.1) (h j hv'.2)) dbl)
      | sub i j =>
        rw [hop] at hv'
        exact le_trans (abs_sub _ _) (le_trans (add_le_add (h i hv'.1) (h j hv'.2)) dbl)
      | mul i j =>
        rw [hop] at hv'
        simp only [IntOp.eval, abs_mul, e]
        exact mul_le_mul (h i hv'.1) (h j hv'.2) (abs_nonneg _) (by positivity)

lemma deg (ops : ℕ → PolyOp) (L : ℕ) (hv : ValidPolySLP ops L) :
    ∀ k, k ≤ L → (evalPolySLP ops k).natDegree ≤ 2 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp [evalPolySLP, evalPolySLPTable]
    | succ k =>
      have h : ∀ i, i ≤ k → (evalPolySLPTable ops k i).natDegree ≤ 2^k := by
        intro i hi
        rw [ptab ops k i hi]
        exact le_trans (ih i (by omega) (by omega)) (Nat.pow_le_pow_right (by norm_num) hi)
      have e : 2^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
      have hv' := hv k (by omega)
      rw [pstep]
      cases hop : ops k with
      | const0 => simp [PolyOp.eval]
      | const1 => simp [PolyOp.eval]
      | varX => simp only [PolyOp.eval, Polynomial.natDegree_X]; exact Nat.one_le_two_pow
      | add i j =>
        rw [hop] at hv'
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (h i hv'.1) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))) (le_trans (h j hv'.2) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
      | sub i j =>
        rw [hop] at hv'
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_trans (h i hv'.1) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))) (le_trans (h j hv'.2) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
      | mul i j =>
        rw [hop] at hv'
        exact le_trans Polynomial.natDegree_mul_le (e ▸ add_le_add (h i hv'.1) (h j hv'.2))

def fops (k : ℕ) : IntOp :=
  if k = 0 then .const1 else if k % 2 = 1 then .add (k-1) 1 else .mul (k-1) k

lemma fac (m : ℕ) : evalSLP fops (2*m+1) = (m.factorial : ℤ) ∧ evalSLP fops (2*m) = m := by
  induction m with
  | zero => constructor
            · simp [step, fops, IntOp.eval]
            · simp [evalSLP, evalSLPTable]
  | succ m ih =>
    have one : evalSLP fops 1 = 1 := by simp [step, fops, IntOp.eval]
    have h2 : evalSLP fops (2*m+2) = (m:ℤ)+1 := by
      have : fops (2*m+1) = .add (2*m) 1 := by
        unfold fops; rw [if_neg (by omega), if_pos (by omega)]; rfl
      rw [show 2*m+2 = (2*m+1)+1 by omega, step, this]
      simp only [IntOp.eval]
      rw [tab _ _ _ (by omega), tab _ _ _ (by omega), ih.2, one]
    have h3 : evalSLP fops (2*m+3) = ((m+1).factorial : ℤ) := by
      have : fops (2*m+2) = .mul (2*m+1) (2*m+2) := by
        unfold fops; rw [if_neg (by omega), if_neg (by omega)]; rfl
      rw [show 2*m+3 = (2*m+2)+1 by omega, step, this]
      simp only [IntOp.eval]
      rw [tab _ _ _ (by omega), tab _ _ _ (by omega), ih.1, h2, Nat.factorial_succ]
      push_cast; ring
    constructor
    · rw [show 2*(m+1)+1 = 2*m+3 by omega]; exact h3
    · rw [show 2*(m+1) = 2*m+2 by omega, h2]; push_cast; ring

lemma pf (n : ℕ) (hn : 4 ≤ n) : 2^n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) ih

end OMA_H_S

open OMA.S_mo_212718 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_212718.main := by
  refine ⟨bound, ?_, deg, ?_, ?_⟩
  · intro n L ops hn hv he
    have h := bound ops L hv L le_rfl
    rw [he, Nat.abs_cast] at h
    have h' : n.factorial ≤ 2^(2^L) := by exact_mod_cast h
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (le_trans (pf n hn) h')
  · intro n L ops hv h0 hr
    classical
    have sub : (Finset.Icc 1 n).image (fun j : ℕ => (j:ℤ)) ⊆ (evalPolySLP ops L).roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_Icc] at hj
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
      exact hr j hj.1 hj.2
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at this
    have h2 := le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' (evalPolySLP ops L))
    have h3 := deg ops L hv L le_rfl
    omega
  · intro n
    refine ⟨fops, fun k _ => ?_, (fac n).1⟩
    unfold fops
    split_ifs
    · trivial
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, le_rfl⟩
