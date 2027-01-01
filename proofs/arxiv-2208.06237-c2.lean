import OMAStatements.S_arxiv_2208_06237_c2
import Mathlib

namespace P2208
open OMA.S_arxiv_2208_06237_c2 MvPolynomial

variable {k d : ℕ}

def simp1 (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

lemma simp1_convex : Convex ℝ (simp1 d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => ?_, ?_⟩
  · have := hx.1 j; have := hy.1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

lemma simp1_compact : IsCompact (simp1 d) := by
  refine (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {x : Fin d → ℝ | ∀ j, 0 ≤ x j} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {x : Fin d → ℝ | ∑ j, x j ≤ 1} := isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · intro x hx
    refine ⟨hx.1, fun j => ?_⟩
    exact (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)).trans hx.2

lemma val_eq {K : Type} [Field K] (A : Matrix (Fin k) (Fin d) ℝ) (f : MvPolynomial (Fin d) K) (hf : f ≠ 0) :
    ∃ m ∈ f.support, val A f hf = wt A m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_inf' (support_nonempty.2 hf) fun m => toLex (wt A m)
  exact ⟨m, hm, by unfold val; rw [h]; rfl⟩

lemma val_monomial {K : Type} [Field K] (A : Matrix (Fin k) (Fin d) ℝ) (m : Fin d →₀ ℕ)
    (h : monomial m (1 : K) ≠ 0) : val A (monomial m (1 : K)) h = wt A m := by
  obtain ⟨m', hm', e⟩ := val_eq A _ h
  rw [e]
  have := support_monomial_subset hm'
  rw [Finset.mem_singleton.1 this]

lemma body_eq (K : Type) [Field K] (A : Matrix (Fin k) (Fin d) ℝ) : body K A = A.mulVec '' simp1 d := by
  have lin : A.mulVec = ⇑(Matrix.mulVecLin A) := rfl
  have cont : Continuous A.mulVec := by rw [lin]; exact LinearMap.continuous_of_finiteDimensional _
  apply subset_antisymm
  · refine closure_minimal (convexHull_min ?_ ?_) (simp1_compact.image cont).isClosed
    · rintro x ⟨n, f, hf, hn, hd, rfl⟩
      obtain ⟨m, hm, e⟩ := val_eq A f hf
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨(n : ℝ)⁻¹ • fun j => (m j : ℝ), ⟨fun j => ?_, ?_⟩, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_le_iff₀ n0, mul_one]
        have a := (le_totalDegree hm).trans hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at a
        exact_mod_cast a
      · rw [Matrix.mulVec_smul, e]; rfl
    · rw [lin]; exact simp1_convex.linear_image _
  · refine subset_trans ?_ subset_closure
    rintro _ ⟨x, hx, rfl⟩
    set S := {x | ∃ (n : ℕ) (f : MvPolynomial (Fin d) K) (hf : f ≠ 0),
      1 ≤ n ∧ f.totalDegree ≤ n ∧ x = (n : ℝ)⁻¹ • val A f hf} with hS
    have mem : ∀ m : Fin d →₀ ℕ, (m.sum fun _ e => e) ≤ 1 → wt A m ∈ S := by
      intro m hm
      have h : monomial m (1 : K) ≠ 0 := by simp
      refine ⟨1, monomial m 1, h, le_rfl, ?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]; exact hm
      · rw [val_monomial]; simp
    have z : (0 : Fin k → ℝ) ∈ S := by
      have := mem 0 (by simp)
      convert this using 1
      ext i; simp [wt, Matrix.mulVec, dotProduct]
    have c : ∀ j, A.mulVec (Pi.single j 1) ∈ S := by
      intro j
      have := mem (Finsupp.single j 1) (by simp)
      convert this using 1
      unfold wt
      congr 1
      ext i
      by_cases h : i = j
      · subst h; simp
      · simp [h, Finsupp.single_apply, Ne.symm h]
    have key := (convex_convexHull ℝ S).sum_mem (t := (Finset.univ : Finset (Option (Fin d))))
      (w := fun o => o.elim (1 - ∑ j, x j) x) (z := fun o => o.elim 0 fun j => A.mulVec (Pi.single j 1))
      (by rintro (_ | j) -
          · simpa using hx.2
          · exact hx.1 j)
      (by simp [Fintype.sum_option])
      (by rintro (_ | j) -
          · exact subset_convexHull ℝ S z
          · exact subset_convexHull ℝ S (c j))
    convert key using 1
    rw [Fintype.sum_option]
    simp only [Option.elim, smul_zero, zero_add]
    simp only [← Matrix.mulVec_smul]
    rw [← Matrix.mulVec_sum]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

lemma near (A B : Matrix (Fin k) (Fin d) ℝ) (ε : ℝ) (h0 : 0 ≤ ε) (h : ∀ i j, |A i j - B i j| ≤ ε) (x : Fin d → ℝ)
    (hx : x ∈ simp1 d) : dist (A.mulVec x) (B.mulVec x) ≤ ε := by
  rw [dist_pi_le_iff h0]
  intro i
  rw [Real.dist_eq]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  calc |∑ j, (A i j - B i j) * x j| ≤ ∑ j, |(A i j - B i j) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ε * x j := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hx.1 j)]; exact mul_le_mul_of_nonneg_right (h i j) (hx.1 j)
    _ = ε * ∑ j, x j := (Finset.mul_sum _ _ _).symm
    _ ≤ ε := by nlinarith [hx.2]

end P2208

open OMA.S_arxiv_2208_06237_c2 P2208 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237_c2.main := by
  intro K _ k d A
  refine ⟨body_eq K A, fun B ε h0 h => ?_⟩
  rw [body_eq, body_eq]
  refine Metric.hausdorffDist_le_of_mem_dist h0 ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, near A B ε h0 h x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, near B A ε h0 (fun i j => by rw [abs_sub_comm]; exact h i j) x hx⟩
