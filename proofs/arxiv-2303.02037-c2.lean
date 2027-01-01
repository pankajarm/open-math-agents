import OMAStatements.S_arxiv_2303_02037_c2
import Mathlib

namespace W230302037
open OMA.S_arxiv_2303_02037_c2

private lemma pert {K E ι : Type} [Field K] [Infinite K] [AddCommGroup E] [Module K E] [Fintype ι]
    (f g : ι → E) (hf : LinearIndependent K f) : ∃ t : K, t ≠ 0 ∧ LinearIndependent K (f + t • g) := by
  classical
  have hF : LinearMap.ker (Fintype.linearCombination K f) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun x hx => funext fun i => Fintype.linearIndependent_iff.1 hf x
      (by simpa [Fintype.linearCombination_apply] using hx) i
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hF
  let N : Module.End K (ι → K) := L ∘ₗ Fintype.linearCombination K g
  have hfin : (Set.insert 0 {μ | N.HasEigenvalue μ}).Finite := (Module.End.finite_hasEigenvalue N).insert 0
  obtain ⟨s, hs⟩ := hfin.exists_notMem
  have hs0 : s ≠ 0 := fun h => hs (Or.inl h)
  have hs1 : ¬ N.HasEigenvalue s := fun h => hs (Or.inr h)
  refine ⟨-s⁻¹, by simpa using hs0, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h1 : Fintype.linearCombination K f x + (-s⁻¹) • Fintype.linearCombination K g x = 0 := by
    rw [← hx]
    simp only [Fintype.linearCombination_apply, Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_add]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_comm]
  have h2 := congrArg L h1
  rw [map_add, map_smul, map_zero] at h2
  have h3 : L (Fintype.linearCombination K f x) = x := by
    have := LinearMap.congr_fun hL x; simpa using this
  rw [h3] at h2
  have h4 : N x = s • x := by
    have h5 : x = s⁻¹ • N x := by
      have : x + -s⁻¹ • N x = 0 := h2
      rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    conv_rhs => rw [h5]
    rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have h6 : x = 0 := by
    by_contra hx0
    exact hs1 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h4, hx0⟩)
  exact fun i => congrFun h6 i

private lemma sing {K : Type} [Field K] [Infinite K] {n : ℕ} (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (h : ∀ A ∈ V, A.det = 0) :
    ∃ w v : Fin n → K, w ≠ 0 ∧ v ≠ 0 ∧ ∀ B ∈ V, w ⬝ᵥ (B.mulVec v) = 0 := by
  classical
  obtain ⟨A, hA, hmax⟩ := (measure fun A : Matrix (Fin n) (Fin n) K => n - A.rank).wf.has_min
    (V : Set (Matrix (Fin n) (Fin n) K)) ⟨0, V.zero_mem⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (h A hA)
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (h A hA)
  refine ⟨w, v, hw0, hv0, fun B hB => ?_⟩
  by_contra hc
  let b := Module.finBasis K (LinearMap.range A.mulVecLin)
  have hu : ∀ i, ∃ u, A.mulVec u = (b i : Fin n → K) := fun i => (b i).2
  choose u hu using hu
  have hb : LinearIndependent K (fun i => (b i : Fin n → K)) :=
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hnot : B.mulVec v ∉ Submodule.span K (Set.range fun i => (b i : Fin n → K)) := by
    intro hm
    have hle : Submodule.span K (Set.range fun i => (b i : Fin n → K)) ≤ LinearMap.range A.mulVecLin :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2)
    obtain ⟨z, hz⟩ := hle hm
    apply hc
    rw [← hz, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hw, zero_dotProduct]
  have hli := hb.option hnot
  obtain ⟨t, ht, hti⟩ := pert _ (fun o : Option (Fin _) => o.elim 0 fun i => B.mulVec (u i)) hli
  have hAt : A + t • B ∈ V := V.add_mem hA (V.smul_mem _ hB)
  have hr : ∀ o, (((fun o : Option (Fin _) => o.casesOn' (B.mulVec v) fun i => (b i : Fin n → K)) +
      t • (fun o : Option (Fin _) => o.elim 0 fun i => B.mulVec (u i))) o) ∈
      LinearMap.range (A + t • B).mulVecLin := by
    rintro (_ | i)
    · refine ⟨t⁻¹ • v, ?_⟩
      simp [Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, hv, smul_smul, ht]
    · refine ⟨u i, ?_⟩
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, hu]
  have hcard : Module.finrank K (LinearMap.range A.mulVecLin) + 1 ≤ (A + t • B).rank := by
    have h1 : LinearIndependent K (fun o => (⟨_, hr o⟩ : LinearMap.range (A + t • B).mulVecLin)) :=
      LinearIndependent.of_comp (Submodule.subtype _) hti
    have := h1.fintype_card_le_finrank
    simpa [Matrix.rank] using this
  have h2 : (A + t • B).rank ≤ n := by simpa using (A + t • B).rank_le_width
  apply hmax _ hAt
  show n - (A + t • B).rank < n - A.rank
  have : A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
  omega

private lemma schan (hS : SchanuelForLogs) (n : ℕ) : MatrixCoefficientConjecture n := by
  classical
  intro M hM hdet
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_linearIndependent ℚ (Set.range fun p : Fin n × Fin n => M p.1 p.2)
  have hfin : s.Finite := (Set.finite_range _).subset hs1
  haveI := hfin.fintype
  let e := Fintype.equivFin s
  let y : Fin (Fintype.card s) → ℂ := fun i => (e.symm i : ℂ)
  have hy : LinearIndependent ℚ y := hs3.comp _ e.symm.injective
  have hylog : ∀ i, IsLog (y i) := by
    intro i
    obtain ⟨p, hp⟩ := hs1 (e.symm i).2
    show IsLog ((e.symm i : s) : ℂ)
    rw [← hp]; exact hM _ _
  have halg := hS _ y hylog hy
  have hry : Set.range y = s := by
    ext z; constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hz; exact ⟨e ⟨z, hz⟩, by simp [y]⟩
  have hc : ∀ i j, ∃ c : Fin (Fintype.card s) → ℚ, ∑ l, c l • y l = M i j := by
    intro i j
    rw [← Submodule.mem_span_range_iff_exists_fun, hry, hs2]
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  choose c hc using hc
  let Mx : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (Fintype.card s)) ℚ) :=
    Matrix.of fun i j => ∑ l, MvPolynomial.C (c i j l) * MvPolynomial.X l
  have hMx : Mx.det = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.1 halg)
    rw [map_zero, AlgHom.map_det, ← hdet]
    congr 1
    ext i j
    simp [Mx, ← hc, Algebra.smul_def]
  let C : Fin (Fintype.card s) → Matrix (Fin n) (Fin n) ℚ := fun l => Matrix.of fun i j => c i j l
  obtain ⟨w, v, hw, hv, hwv⟩ := sing (Submodule.span ℚ (Set.range C)) (by
    intro A hA
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
    have := congrArg (MvPolynomial.aeval a) hMx
    rw [map_zero, AlgHom.map_det] at this
    rw [← this]
    congr 1
    ext i j
    simp [Mx, C, Matrix.sum_apply, mul_comm])
  refine ⟨w, v, hw, hv, ?_⟩
  have h1 : ∀ l, ∑ i, ∑ j, w i * c i j l * v j = 0 := by
    intro l
    rw [← hwv (C l) (Submodule.subset_span ⟨l, rfl⟩)]
    simp [dotProduct, Matrix.mulVec, C, Finset.mul_sum, mul_assoc]
  have h2 : ∑ i, ∑ j, (w i : ℂ) * M i j * (v j : ℂ) = ∑ l, ((∑ i, ∑ j, w i * c i j l * v j : ℚ) : ℂ) * y l := by
    simp only [← hc, Finset.mul_sum, Finset.sum_mul, Algebra.smul_def, Rat.cast_sum, Rat.cast_mul, eq_ratCast]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h2]
  simp [h1]

private lemma dep2 (a b : Fin 2 → ℂ) : (¬ LinearIndependent ℚ ![a, b]) ↔
    ∃ p q : ℚ, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ i, (p : ℂ) * a i + q * b i = 0 := by
  rw [LinearIndependent.pair_iff]
  push Not
  constructor
  · rintro ⟨p, q, h, h0⟩
    refine ⟨p, q, by by_cases hp : p = 0 <;> [exact Or.inr (h0 hp); exact Or.inl hp], fun i => ?_⟩
    have := congrFun h i
    simpa [Algebra.smul_def] using this
  · rintro ⟨p, q, h, h0⟩
    refine ⟨p, q, ?_, by rintro rfl; simpa using h⟩
    ext i
    simpa [Algebra.smul_def] using h0 i

private lemma ne2 (w : Fin 2 → ℚ) : w ≠ 0 ↔ (w 0 ≠ 0 ∨ w 1 ≠ 0) := by
  rw [Ne, funext_iff, Fin.forall_fin_two]; simp only [Pi.zero_apply]; tauto

private lemma four (M : Matrix (Fin 2) (Fin 2) ℂ) (hd : M.det = 0) : HasRationalZero M ↔
    (¬ LinearIndependent ℚ (fun i j => M i j) ∨ ¬ LinearIndependent ℚ (fun j i => M i j)) := by
  have e1 : (fun i j => M i j) = ![fun j => M 0 j, fun j => M 1 j] := by
    ext i j; fin_cases i <;> rfl
  have e2 : (fun j i => M i j) = ![fun i => M i 0, fun i => M i 1] := by
    ext i j; fin_cases i <;> rfl
  rw [e1, e2, dep2, dep2]
  rw [Matrix.det_fin_two] at hd
  simp only [Fin.forall_fin_two]
  constructor
  · rintro ⟨w, v, hw, hv, h⟩
    rw [ne2] at hw hv
    simp only [Fin.sum_univ_two] at h
    by_cases hr : (w 0 : ℂ) * M 0 0 + w 1 * M 1 0 = 0 ∧ (w 0 : ℂ) * M 0 1 + w 1 * M 1 1 = 0
    · exact Or.inl ⟨_, _, hw, hr⟩
    · right
      refine ⟨_, _, hv, ?_⟩
      by_cases h0 : (w 0 : ℂ) * M 0 0 + w 1 * M 1 0 = 0
      · have h1 : (w 0 : ℂ) * M 0 1 + w 1 * M 1 1 ≠ 0 := fun h' => hr ⟨h0, h'⟩
        constructor
        · apply mul_left_cancel₀ h1
          linear_combination M 0 1 * h + (w 1 : ℂ) * v 0 * hd
        · apply mul_left_cancel₀ h1
          linear_combination M 1 1 * h - (w 0 : ℂ) * v 0 * hd
      · constructor
        · apply mul_left_cancel₀ h0
          linear_combination M 0 0 * h - (w 1 : ℂ) * v 1 * hd
        · apply mul_left_cancel₀ h0
          linear_combination M 1 0 * h + (w 0 : ℂ) * v 1 * hd
  · rintro (⟨p, q, h, h0, h1⟩ | ⟨p, q, h, h0, h1⟩)
    · refine ⟨![p, q], ![1, 0], (ne2 _).2 (by simpa using h), (ne2 _).2 (by simp), ?_⟩
      simp [Fin.sum_univ_two]; linear_combination h0
    · refine ⟨![1, 0], ![p, q], (ne2 _).2 (by simp), (ne2 _).2 (by simpa using h), ?_⟩
      simp [Fin.sum_univ_two]; linear_combination h0

private lemma small (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : Module.finrank ℚ (Submodule.span ℚ (Set.range fun p : Fin n × Fin n => M p.1 p.2)) < n) :
    HasRationalZero M := by
  classical
  let S := Submodule.span ℚ (Set.range fun p : Fin n × Fin n => M p.1 p.2)
  haveI : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hn : 0 < n := by omega
  let j0 : Fin n := ⟨0, hn⟩
  let F : (Fin n → ℚ) →ₗ[ℚ] S :=
    Fintype.linearCombination ℚ fun i => (⟨M i j0, Submodule.subset_span ⟨(i, j0), rfl⟩⟩ : S)
  have hk : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨w, Pi.single j0 1, hw0, by simp, ?_⟩
  have h1 := congrArg (Subtype.val) (LinearMap.mem_ker.1 hw)
  simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at h1
  have h2 : ∀ i, ∑ j, (w i : ℂ) * M i j * ((Pi.single j0 1 : Fin n → ℚ) j : ℂ) = (w i : ℂ) * M i j0 := by
    intro i
    rw [Finset.sum_eq_single j0] <;> simp +contextual [Pi.single_apply]
  simp only [h2]
  simpa using h1

end W230302037

open OMA.S_arxiv_2303_02037_c2 W230302037 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037_c2.main := by
  refine ⟨schan, ⟨fun h M h1 h2 => (four M h2).1 (h M h1 h2), fun h M h1 h2 => (four M h2).2 (h M h1 h2)⟩, small⟩
