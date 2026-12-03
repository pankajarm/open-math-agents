import OMAStatements.S_mo_201867
import Mathlib

namespace W242b

lemma clamp_le (R u w : ℝ) (hw : |w| ≤ R) :
    (max (-R) (min R u) - w) ^ 2 ≤ (u - w) ^ 2 := by
  rw [abs_le] at hw
  rcases le_total u R with h1 | h1 <;> rcases le_total (-R) u with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2]
  · rw [min_eq_right h1, max_eq_left (by linarith)]; nlinarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]; nlinarith
  · rw [min_eq_left h1, max_eq_right (by linarith)]; nlinarith

lemma orth_entry {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (hV : V.transpose * V = 1) (b j : Fin k) :
    |V b j| ≤ 1 := by
  have h := congrFun (congrFun hV j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [Matrix.transpose_apply] at h
  have : V b j * V b j ≤ ∑ x, V x j * V x j :=
    Finset.single_le_sum (f := fun x => V x j * V x j) (fun x _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  rw [h] at this
  rw [abs_le]; constructor <;> nlinarith

end W242b

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  intro n k _ D
  set R : ℝ := (∑ a, ∑ b, (D a b)^2) + (∑ a, ∑ b, |D a b|) + 1 with hR
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ a, ∑ b, (D a b)^2 := by positivity
    have : 0 ≤ ∑ a, ∑ b, |D a b| := by positivity
    linarith
  have hR1 : (∑ a, ∑ b, |D a b|) ≤ R := by
    have : 0 ≤ ∑ a, ∑ b, (D a b)^2 := by positivity
    linarith
  let S : Set (Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) :=
    {p | OMA.S_mo_201867.Toeplitz p.1 ∧ OMA.S_mo_201867.Orthogonal p.2 ∧
      (∀ i j, |p.1 i j| ≤ R) ∧ (∀ i j, |p.2 i j| ≤ 1)}
  have hbox1 : IsCompact {T : Matrix (Fin n) (Fin k) ℝ | ∀ i j, |T i j| ≤ R} := by
    have := isCompact_univ_pi (fun _ : Fin n => isCompact_univ_pi
      (fun _ : Fin k => (isCompact_Icc : IsCompact (Set.Icc (-R) R))))
    have e : {T : Matrix (Fin n) (Fin k) ℝ | ∀ i j, |T i j| ≤ R} =
        Set.univ.pi (fun _ : Fin n => Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R)) := by
      ext T; simp only [Set.mem_setOf_eq, abs_le]
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [e]; exact this
  have hbox2 : IsCompact {Q : Matrix (Fin k) (Fin k) ℝ | ∀ i j, |Q i j| ≤ 1} := by
    have := isCompact_univ_pi (fun _ : Fin k => isCompact_univ_pi
      (fun _ : Fin k => (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))))
    have e : {T : Matrix (Fin k) (Fin k) ℝ | ∀ i j, |T i j| ≤ 1} =
        Set.univ.pi (fun _ : Fin k => Set.univ.pi (fun _ : Fin k => Set.Icc (-1 : ℝ) 1)) := by
      ext T; simp only [Set.mem_setOf_eq, abs_le]
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [e]; exact this
  have hcl : IsClosed S := by
    have e : S = (⋂ i, ⋂ j, ⋂ i', ⋂ j',
        {p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ |
          (i.val : ℤ) - j.val = (i'.val : ℤ) - (j' : Fin k).val → p.1 i j = p.1 i' j'}) ∩
        ({p | p.2.transpose * p.2 = 1} ∩
        ((⋂ i, ⋂ j, {p | |p.1 i j| ≤ R}) ∩ (⋂ i, ⋂ j, {p | |p.2 i j| ≤ 1}))) := by
      ext p
      simp only [S, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        OMA.S_mo_201867.Toeplitz, OMA.S_mo_201867.Orthogonal]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun i' =>
        isClosed_iInter fun j' => ?_
      by_cases h : (i.val : ℤ) - j.val = (i'.val : ℤ) - j'.val
      · simp only [h, forall_const]
        exact isClosed_eq (by fun_prop) (by fun_prop)
      · simp [h]
    · exact isClosed_eq (Continuous.matrix_mul (Continuous.matrix_transpose (by fun_prop))
        (by fun_prop)) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have hcpt : IsCompact S := by
    refine (hbox1.prod hbox2).of_isClosed_subset hcl ?_
    rintro p ⟨_, _, h3, h4⟩
    exact ⟨h3, h4⟩
  have hne : S.Nonempty := by
    refine ⟨(0, 1), ?_, ?_, ?_, ?_⟩
    · intro i j i' j' _; rfl
    · show (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1 = 1; simp
    · intro i j; simp; linarith [hR1, show 0 ≤ ∑ a, ∑ b, |D a b| by positivity]
    · intro i j; simp only [Matrix.one_apply]; split_ifs <;> simp
  have hcont : ContinuousOn (fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
      OMA.S_mo_201867.loss D p.1 p.2) S := by
    apply Continuous.continuousOn
    unfold OMA.S_mo_201867.loss
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => p.1 i j := by
      fun_prop
    have h2 : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ =>
        (D * p.2) i j := by
      have : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ => D * p.2 :=
        Continuous.matrix_mul continuous_const continuous_snd
      exact (continuous_apply j).comp ((continuous_apply i).comp this)
    exact (h1.sub h2).pow 2
  obtain ⟨⟨T, Q⟩, ⟨hT, hQ, hTb, hQb⟩, hmin⟩ := hcpt.exists_isMinOn hne hcont
  refine ⟨T, Q, hT, hQ, hTb, hQb, ?_⟩
  intro U V hU hV
  let U' : Matrix (Fin n) (Fin k) ℝ := fun i j => max (-R) (min R (U i j))
  have hmem : (U', V) ∈ S := by
    refine ⟨?_, hV, ?_, fun b j => W242b.orth_entry V hV b j⟩
    · intro i j i' j' h
      simp only [U', hU i j i' j' h]
    · intro i j
      simp only [U']
      rw [abs_le]; constructor
      · exact le_max_left _ _
      · refine max_le (by linarith) (min_le_left _ _)
  have h1 := hmin hmem
  simp only at h1
  refine h1.trans ?_
  unfold OMA.S_mo_201867.loss
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply W242b.clamp_le
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∑ b, |D i b * V b j| ≤ ∑ b, |D i b| := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]
    have := W242b.orth_entry V hV b j
    have := abs_nonneg (D i b)
    nlinarith
  refine this.trans (le_trans ?_ hR1)
  exact Finset.single_le_sum (f := fun a => ∑ b, |D a b|) (fun a _ => by positivity)
    (Finset.mem_univ i)
