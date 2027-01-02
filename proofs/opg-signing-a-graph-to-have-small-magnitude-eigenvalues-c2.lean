import OMAStatements.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2
import Mathlib

namespace G2Sig

open Matrix OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {σ : V → V → ℝ}

lemma abs_entry (hσ : ∀ u v, σ u v = 1 ∨ σ u v = -1) (u w : V) :
    |signedAdj G σ u w| = if G.Adj u w then 1 else 0 := by
  unfold signedAdj
  simp only [Matrix.of_apply]
  split_ifs
  · rcases hσ u w with h | h <;> simp [h]
  · simp

lemma sum_abs_row (hσ : ∀ u v, σ u v = 1 ∨ σ u v = -1) {d : ℕ} (hG : G.IsRegularOfDegree d)
    (u : V) : ∑ w, |signedAdj G σ u w| = d := by
  simp_rw [abs_entry hσ]
  rw [Finset.sum_boole]
  have h1 : (Finset.univ.filter fun w => G.Adj u w) = G.neighborFinset u := by
    ext w; simp
  rw [h1, SimpleGraph.card_neighborFinset_eq_degree, hG u]

lemma eig_le (hσ : ∀ u v, σ u v = 1 ∨ σ u v = -1) {d : ℕ} (hG : G.IsRegularOfDegree d)
    (h : (signedAdj G σ).IsHermitian) (i : V) : |h.eigenvalues i| ≤ d := by
  set v : V → ℝ := ⇑(h.eigenvectorBasis i) with hv
  have hmul := h.mulVec_eigenvectorBasis i
  have hne : v ≠ 0 := by
    intro h0
    have hn : ‖h.eigenvectorBasis i‖ = 1 := (h.eigenvectorBasis).orthonormal.1 i
    have : h.eigenvectorBasis i = 0 := by
      ext j
      have := congrFun h0 j
      simpa [hv] using this
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have : Nonempty V := ⟨i⟩
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun w => |v w|)
    Finset.univ_nonempty
  have hpos : 0 < |v u| := by
    by_contra hc
    have hc : |v u| ≤ 0 := not_lt.mp hc
    apply hne
    funext w
    have := hu w (Finset.mem_univ w)
    have h2 : |v w| = 0 := le_antisymm (this.trans hc) (abs_nonneg _)
    simpa using h2
  have hrow := congrFun hmul u
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hrow
  have key : |h.eigenvalues i| * |v u| ≤ d * |v u| := by
    rw [← abs_mul, ← hrow]
    calc |∑ w, signedAdj G σ u w * v w| ≤ ∑ w, |signedAdj G σ u w * v w| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w, |signedAdj G σ u w| * |v w| := by simp_rw [abs_mul]
      _ ≤ ∑ w, |signedAdj G σ u w| * |v u| := by
          apply Finset.sum_le_sum
          intro w _
          exact mul_le_mul_of_nonneg_left (hu w (Finset.mem_univ w)) (abs_nonneg _)
      _ = d * |v u| := by rw [← Finset.sum_mul, sum_abs_row hσ hG u]
  exact le_of_mul_le_mul_right key hpos

lemma trace_sq (hσ : ∀ u v, σ u v = 1 ∨ σ u v = -1) (hs : ∀ u v, σ u v = σ v u) {d : ℕ}
    (hG : G.IsRegularOfDegree d) :
    (signedAdj G σ * signedAdj G σ).trace = Fintype.card V * d := by
  have hsym : ∀ u w, signedAdj G σ w u = signedAdj G σ u w := by
    intro u w
    unfold signedAdj
    simp only [Matrix.of_apply]
    rw [hs w u]
    by_cases hadj : G.Adj u w
    · simp [hadj, hadj.symm]
    · have : ¬ G.Adj w u := fun h' => hadj h'.symm
      simp [hadj, this]
  have hsq : ∀ u w, signedAdj G σ u w * signedAdj G σ w u = |signedAdj G σ u w| := by
    intro u w
    rw [hsym u w, abs_entry hσ]
    unfold signedAdj
    simp only [Matrix.of_apply]
    split_ifs
    · rcases hσ u w with h | h <;> simp [h]
    · simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hsq, sum_abs_row hσ hG]
  simp

lemma trace_eq_sum_sq (h : (signedAdj G σ).IsHermitian) :
    (signedAdj G σ * signedAdj G σ).trace = ∑ i, h.eigenvalues i ^ 2 := by
  set U : Matrix V V ℝ := (h.eigenvectorUnitary : Matrix V V ℝ)
  set D : Matrix V V ℝ := diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have hA : signedAdj G σ = U * D * star U := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h2 : signedAdj G σ * signedAdj G σ = U * (D * D) * star U := by
    rw [hA]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  simp [D, Matrix.trace, Matrix.diagonal_mul_diagonal, sq]

lemma exists_big (hσ : ∀ u v, σ u v = 1 ∨ σ u v = -1) (hs : ∀ u v, σ u v = σ v u) {d : ℕ}
    (hG : G.IsRegularOfDegree d) [Nonempty V] (h : (signedAdj G σ).IsHermitian) :
    ∃ i, Real.sqrt d ≤ |h.eigenvalues i| := by
  by_contra hc
  simp only [not_exists, not_le] at hc
  have hlt : ∀ i, h.eigenvalues i ^ 2 < d := by
    intro i
    have h1 := hc i
    have h2 : |h.eigenvalues i| ^ 2 < Real.sqrt d ^ 2 :=
      pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    rwa [sq_abs, Real.sq_sqrt (Nat.cast_nonneg d)] at h2
  have hsum : ∑ i, h.eigenvalues i ^ 2 < ∑ _i : V, (d : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  rw [← trace_eq_sum_sq h, trace_sq hσ hs hG] at hsum
  simp at hsum

end G2Sig

open G2Sig in
theorem OMA.solution : type_of% @OMA.S_opg_signing_a_graph_to_have_small_magnitude_eigenvalues_c2.main := by
  intro V _ _ _ G _ d hd hG σ hσ hs h
  refine ⟨eig_le hσ hG h, exists_big hσ hs hG h, ?_⟩
  intro hd2 i
  subst hd2
  have := eig_le hσ hG h i
  norm_num at this ⊢
  exact this
