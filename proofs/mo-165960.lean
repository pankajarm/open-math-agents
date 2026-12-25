import OMAStatements.S_mo_165960

namespace OMA.S_mo_165960.Sol3

open MvPolynomial OMA.S_mo_165960

theorem key (K : Type) [Field K] (t : K) : line K * pt K t ≤ fam K t := by
  have h1 : (X 1 : MvPolynomial (Fin 3) K) ∈ fam K t := Ideal.subset_span (by simp)
  have h2 : (X 0 * (X 0 - C t) : MvPolynomial (Fin 3) K) ∈ fam K t := Ideal.subset_span (by simp)
  have h3 : (X 0 * X 2 : MvPolynomial (Fin 3) K) ∈ fam K t := Ideal.subset_span (by simp)
  unfold line pt
  rw [Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact h2
  · exact Ideal.mul_mem_left _ _ h1
  · exact h3
  · exact Ideal.mul_mem_right _ _ h1
  · exact Ideal.mul_mem_right _ _ h1
  · exact Ideal.mul_mem_right _ _ h1

theorem notmem (K : Type) [Field K] : (X 0 : MvPolynomial (Fin 3) K) ∉ fam K 0 := by
  intro h
  let φ : MvPolynomial (Fin 3) K →ₐ[K] DualNumber K :=
    aeval (fun i : Fin 3 => if i = 0 then DualNumber.eps else 0)
  have hle : fam K 0 ≤ RingHom.ker φ := by
    unfold fam
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> simp [φ, RingHom.mem_ker]
  have := hle h
  rw [RingHom.mem_ker] at this
  simp [φ] at this
  have h2 := congrArg TrivSqZeroExt.snd this
  simp at h2

end OMA.S_mo_165960.Sol3

open OMA.S_mo_165960.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_165960.main := by
  intro K _
  open MvPolynomial OMA.S_mo_165960 in
  refine ⟨fun t ht => ?_, ?_, ?_, notmem K, fun f hf g hg => key K 0 (Ideal.mul_mem_mul hf hg)⟩
  · have hsup : line K ⊔ pt K t = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ (x := C t)
      · have hx : (X 0 : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t :=
          Ideal.mem_sup_left (Ideal.subset_span (by simp))
        have hy : (X 0 - C t : MvPolynomial (Fin 3) K) ∈ line K ⊔ pt K t :=
          Ideal.mem_sup_right (Ideal.subset_span (by simp))
        have := Ideal.sub_mem _ hx hy
        simpa using this
      · exact (isUnit_iff_ne_zero.mpr ht).map C
    refine ⟨le_antisymm ?_ ?_, hsup⟩
    · apply le_inf
      · unfold fam line
        rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · unfold fam pt
        rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [← Ideal.mul_eq_inf_of_coprime hsup]
      exact key K t
  · unfold fam line
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · have hfl : fam K 0 ≤ line K := by
      unfold fam line
      rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    apply le_antisymm
    · unfold line
      rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span (by simp))
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · exact sup_le hfl (by rw [Ideal.span_le]; intro p hp; simp only [Set.mem_singleton_iff] at hp; subst hp; exact Ideal.subset_span (by simp))
