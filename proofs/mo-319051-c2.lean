import OMAStatements.S_mo_319051_c2
import Mathlib

open OMA.S_mo_319051_c2 DirectSum

namespace W4hCone

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

/-- finite-dimensional quotient: a finite set spans modulo the ideal -/
private lemma exists_span (I : Ideal A) (h : Module.Finite K (A ⧸ I)) :
    ∃ S : Finset A, ∀ a : A, ∃ s ∈ Submodule.span K (S : Set A), a - s ∈ I := by
  classical
  obtain ⟨T, hT⟩ := h.fg_top
  choose g hg using Ideal.Quotient.mk_surjective (I := I)
  refine ⟨T.image g, fun a => ?_⟩
  have h1 : (Ideal.Quotient.mkₐ K I).toLinearMap a ∈
      (Submodule.span K ((T.image g : Finset A) : Set A)).map
        (Ideal.Quotient.mkₐ K I).toLinearMap := by
    rw [Submodule.map_span]
    have : (Ideal.Quotient.mkₐ K I).toLinearMap '' ((T.image g : Finset A) : Set A) = T := by
      rw [Finset.coe_image, Set.image_image]
      convert Set.image_id _ using 2
      funext x
      exact hg x
    rw [this, hT]
    trivial
  obtain ⟨s, hs, hsa⟩ := h1
  exact ⟨s, hs, Ideal.Quotient.eq.mp hsa.symm⟩

private lemma graded_gen (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] {n : ℕ} (y : Fin n → A)
    (e : Fin n → ℕ) (he : ∀ i, 0 < e i ∧ y i ∈ 𝒜 (e i)) (S : Finset A)
    (hS : ∀ a : A, ∃ s ∈ Submodule.span K (S : Set A), a - s ∈ Ideal.span (Set.range y)) :
    ∃ T : Finset A, ∀ M : Submodule K A, (T : Set A) ⊆ M → (∀ i, ∀ m ∈ M, m * y i ∈ M) →
      ∀ a, a ∈ M := by
  classical
  refine ⟨S.biUnion fun s => (decompose 𝒜 s).support.image fun d => (decompose 𝒜 s d : A),
    fun M hT hM => ?_⟩
  -- components of elements of the span of S lie in M
  have hcomp : ∀ s ∈ Submodule.span K (S : Set A), ∀ d, (decompose 𝒜 s d : A) ∈ M := by
    intro s hs d
    induction hs using Submodule.span_induction with
    | mem x hx =>
      by_cases h0 : decompose 𝒜 x d = 0
      · rw [h0]; exact M.zero_mem
      · exact hT (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx,
          Finset.mem_image.mpr ⟨d, DFinsupp.mem_support_iff.mpr h0, rfl⟩⟩))
    | zero => simp
    | add x z _ _ hx hz => rw [decompose_add]; exact M.add_mem hx hz
    | smul c x _ hx => rw [decompose_smul]; exact M.smul_mem c hx
  have hdeg : ∀ d, ∀ a ∈ 𝒜 d, a ∈ M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a ha
      obtain ⟨s, hs, hI⟩ := hS a
      obtain ⟨b, hb⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hI
      have h1 : a = (decompose 𝒜 s d : A) + ∑ i, (decompose 𝒜 (b i * y i) d : A) := by
        have h2 : (decompose 𝒜 a d : A) = a := decompose_of_mem_same 𝒜 ha
        have h3 : a = s + ∑ i, b i * y i := by rw [hb]; ring
        conv_lhs => rw [← h2, h3]
        rw [decompose_add, decompose_sum]
        simp
      rw [h1]
      refine M.add_mem (hcomp s hs d) (M.sum_mem fun i _ => ?_)
      rw [coe_decompose_mul_of_right_mem 𝒜 d (he i).2]
      split_ifs with hle
      · exact hM i _ (ih (d - e i) (by have := (he i).1; omega) _ (SetLike.coe_mem _))
      · exact M.zero_mem
  intro a
  rw [← sum_support_decompose 𝒜 a]
  exact M.sum_mem fun d _ => hdeg d _ (SetLike.coe_mem _)

private lemma part1 (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] {n : ℕ} (y : Fin n → A)
    (e : Fin n → ℕ) (he : ∀ i, 0 < e i ∧ y i ∈ 𝒜 (e i))
    (h0 : Module.Finite K (A ⧸ fibreIdeal y (0 : Fin n → K))) :
    (MvPolynomial.aeval y : MvPolynomial (Fin n) K →ₐ[K] A).Finite ∧
      ∀ c : Fin n → K, Module.Finite K (A ⧸ fibreIdeal y c) := by
  have hI : fibreIdeal y (0 : Fin n → K) = Ideal.span (Set.range y) := by
    simp [fibreIdeal]
  rw [hI] at h0
  obtain ⟨S, hS⟩ := exists_span _ h0
  obtain ⟨T, hT⟩ := graded_gen 𝒜 y e he S hS
  constructor
  · let := (MvPolynomial.aeval y : MvPolynomial (Fin n) K →ₐ[K] A).toRingHom.toAlgebra
    have : IsScalarTower K (MvPolynomial (Fin n) K) A :=
      IsScalarTower.of_algebraMap_eq fun c =>
        ((MvPolynomial.aeval y : MvPolynomial (Fin n) K →ₐ[K] A).commutes c).symm
    change Module.Finite (MvPolynomial (Fin n) K) A
    refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    intro a _
    refine hT ((Submodule.span (MvPolynomial (Fin n) K) (T : Set A)).restrictScalars K)
      Submodule.subset_span (fun i m hm => ?_) a
    have h := (Submodule.span (MvPolynomial (Fin n) K) (T : Set A)).smul_mem
      (MvPolynomial.X i) hm
    have e1 : (MvPolynomial.X i : MvPolynomial (Fin n) K) • m = m * y i := by
      rw [Algebra.smul_def, mul_comm]
      congr 1
      exact MvPolynomial.aeval_X y i
    rw [e1] at h
    exact h
  · intro c
    classical
    let π := (Ideal.Quotient.mkₐ K (fibreIdeal y c)).toLinearMap
    refine ⟨⟨T.image π, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine hT ((Submodule.span K ((T.image π : Finset _) : Set (A ⧸ fibreIdeal y c))).comap π)
      (fun t ht => Submodule.subset_span (by
        rw [Finset.coe_image]; exact Set.mem_image_of_mem _ ht)) (fun i m hm => ?_) a
    have e1 : π (m * y i) = c i • π m := by
      rw [← map_smul]
      refine Ideal.Quotient.eq.mpr ?_
      rw [Algebra.smul_def, show m * y i - algebraMap K A (c i) * m =
        m * (y i - algebraMap K A (c i)) by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    change π (m * y i) ∈
      Submodule.span K ((T.image π : Finset _) : Set (A ⧸ fibreIdeal y c))
    rw [e1]
    exact Submodule.smul_mem _ _ hm

end W4hCone

open W4hCone in
theorem OMA.solution : type_of% @OMA.S_mo_319051_c2.main := by
  refine ⟨fun K A _ _ _ 𝒜 _ n y e he h0 => part1 𝒜 y e he h0, fun K _ _ => ⟨?_, ?_, ?_⟩⟩
  · rintro l p hp
    refine ⟨?_, by funext i; fin_cases i <;> simp [f, act]⟩
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [act, h1, h2]
    · right
      refine ⟨by simp [act, h1], ?_⟩
      change ((l : K) * p 0) * (((l⁻¹ : Kˣ) : K) * p 2) = 1
      rw [mul_mul_mul_comm, h2, Units.mul_inv, one_mul]
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hf⟩
      have h0 : p 0 = 0 := congrFun hf 0
      have h1 : p 1 = 0 := congrFun hf 1
      rcases hp with ⟨h2, h3⟩ | ⟨_, h2⟩
      · funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      · simp [h0] at h2
    · rintro rfl
      exact ⟨Or.inl ⟨rfl, rfl⟩, by funext i; fin_cases i <;> rfl⟩
  · refine (Set.infinite_range_of_injective (f := fun t : K => (![1, 0, 1, t] : Fin 4 → K))
      fun s t h => congrFun h 3).mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨Or.inr ⟨rfl, by simp⟩, by funext i; fin_cases i <;> rfl⟩
