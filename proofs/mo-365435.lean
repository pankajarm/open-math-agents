import OMAStatements.S_mo_365435
import Mathlib

-- Credit: @pankajarm

namespace X213w1E

open OMA.S_mo_365435

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A)

lemma mB_sub {y : B} (hy : y ∈ m.map (algebraMap A B)) : y ∈ pinchSubring A B m :=
  ⟨0, by simpa using hy⟩

lemma mem_pinchIdeal (x : pinchSubring A B m) :
    x ∈ pinchIdeal A B m ↔ (x : B) ∈ m.map (algebraMap A B) := Iff.rfl

@[simp] lemma pinchAlgebraMap_val (a : A) :
    ((pinchAlgebraMap A B m a : pinchSubring A B m) : B) = algebraMap A B a := rfl

lemma comap_eq [hm : m.IsMaximal] (hne : m.map (algebraMap A B) ≠ ⊤) :
    (pinchIdeal A B m).comap (pinchAlgebraMap A B m) = m := by
  symm
  apply hm.eq_of_le
  · intro h
    apply hne
    rw [Ideal.eq_top_iff_one]
    have : (1 : A) ∈ (pinchIdeal A B m).comap (pinchAlgebraMap A B m) := by rw [h]; trivial
    rw [Ideal.mem_comap, mem_pinchIdeal, pinchAlgebraMap_val, map_one] at this
    exact this
  · intro a ha
    rw [Ideal.mem_comap, mem_pinchIdeal, pinchAlgebraMap_val]
    exact Ideal.mem_map_of_mem _ ha

lemma surj : Function.Surjective
    ((Ideal.Quotient.mk (pinchIdeal A B m)).comp (pinchAlgebraMap A B m)) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, ha⟩ := x.2
  refine ⟨a, ?_⟩
  simp only [RingHom.comp_apply]
  rw [Ideal.Quotient.eq, mem_pinchIdeal]
  have : ((pinchAlgebraMap A B m a - x : pinchSubring A B m) : B) =
      -((x : B) - algebraMap A B a) := by
    show algebraMap A B a - (x : B) = _
    ring
  rw [this]
  exact (Submodule.neg_mem_iff _).mpr ha

lemma ker_eq [m.IsMaximal] (hne : m.map (algebraMap A B) ≠ ⊤) :
    RingHom.ker ((Ideal.Quotient.mk (pinchIdeal A B m)).comp (pinchAlgebraMap A B m)) = m := by
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact comap_eq m hne

lemma sq_mem (P : Ideal (pinchSubring A B m))
    (hP : P.comap (pinchAlgebraMap A B m) = m) :
    ∀ y ∈ m.map (algebraMap A B), ∀ z ∈ m.map (algebraMap A B),
      ∀ h : y * z ∈ pinchSubring A B m, (⟨y * z, h⟩ : pinchSubring A B m) ∈ P := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    intro z hz h
    have e : (⟨algebraMap A B a * z, h⟩ : pinchSubring A B m) =
        pinchAlgebraMap A B m a * ⟨z, mB_sub m hz⟩ := rfl
    rw [e]
    apply Ideal.mul_mem_right
    rw [← Ideal.mem_comap, hP]
    exact ha
  | zero =>
    intro z _ h
    have e : (⟨0 * z, h⟩ : pinchSubring A B m) = 0 := Subtype.ext (zero_mul z)
    rw [e]; exact P.zero_mem
  | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    intro z hz h
    have h₁ : y₁ * z ∈ pinchSubring A B m := mB_sub m (Ideal.mul_mem_right _ _ hy₁)
    have h₂ : y₂ * z ∈ pinchSubring A B m := mB_sub m (Ideal.mul_mem_right _ _ hy₂)
    have e : (⟨(y₁ + y₂) * z, h⟩ : pinchSubring A B m) = ⟨y₁ * z, h₁⟩ + ⟨y₂ * z, h₂⟩ :=
      Subtype.ext (add_mul y₁ y₂ z)
    rw [e]
    exact P.add_mem (ih₁ z hz h₁) (ih₂ z hz h₂)
  | smul c y hy ih =>
    intro z hz h
    have hcz : c * z ∈ m.map (algebraMap A B) := Ideal.mul_mem_left _ _ hz
    have h' : y * (c * z) ∈ pinchSubring A B m := mB_sub m (Ideal.mul_mem_right _ _ hy)
    have e : (⟨(c • y) * z, h⟩ : pinchSubring A B m) = ⟨y * (c * z), h'⟩ :=
      Subtype.ext (by simp only [smul_eq_mul]; ring)
    rw [e]
    exact ih (c * z) hcz h'

end X213w1E

open OMA.S_mo_365435 in
theorem OMA.solution : type_of% @OMA.S_mo_365435.main := by
  intro A B _ _ _ _ m hm hne
  have hker := X213w1E.ker_eq m hne
  let e : (A ⧸ m) ≃+* (pinchSubring A B m ⧸ pinchIdeal A B m) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (X213w1E.surj m))
  have hmax : (pinchIdeal A B m).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact MulEquiv.isField (Ideal.Quotient.maximal_ideal_iff_isField_quotient m |>.mp hm)
      e.symm.toMulEquiv
  refine ⟨⟨e⟩, hmax, X213w1E.comap_eq m hne, fun P hP hPc => ?_⟩
  symm
  apply hmax.eq_of_le hP.ne_top
  intro x hx
  rw [X213w1E.mem_pinchIdeal] at hx
  have h2 : x * x ∈ P := by
    have := X213w1E.sq_mem m P hPc _ hx _ hx (x * x).2
    exact this
  rcases hP.mem_or_mem h2 with h | h <;> exact h
