import OMAStatements.S_mo_161863
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_161863

/-- Applying `P` termwise to a bounded sequence. -/
noncomputable def seqMap {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) : boundedSeq X →ₗ[ℝ] boundedSeq X where
  toFun x := ⟨fun n => P (x.1 n), by
    obtain ⟨C, hC⟩ := x.2
    exact ⟨‖P‖ * C, fun n => (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))⟩⟩
  map_add' x y := by
    apply Subtype.ext; funext n; simp
  map_smul' c x := by
    apply Subtype.ext; funext n; simp

theorem seqMap_apply {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X →L[ℝ] X) (x : boundedSeq X) (n : ℕ) : (seqMap P x).1 n = P (x.1 n) := rfl

theorem null_le {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒰 : Filter ℕ) (P : X →L[ℝ] X) :
    nullSeq X 𝒰 ≤ (nullSeq X 𝒰).comap (seqMap P) := by
  intro x hx
  change Filter.Tendsto (fun n => ‖x.1 n‖) 𝒰 (nhds 0) at hx
  change Filter.Tendsto (fun n => ‖P (x.1 n)‖) 𝒰 (nhds 0)
  have h : Filter.Tendsto (fun n => ‖P‖ * ‖x.1 n‖) 𝒰 (nhds (‖P‖ * 0)) := hx.const_mul ‖P‖
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => P.le_opNorm _) h

theorem solution_aux {X : Type} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (𝒰 : Filter ℕ) (P : X →L[ℝ] X) (hP : P.comp P = P) :
    ∃ P_U : ultrapower X 𝒰 →ₗ[ℝ] ultrapower X 𝒰,
        (∀ x : boundedSeq X, ∃ y : boundedSeq X,
          (∀ n, y.1 n = P (x.1 n)) ∧
          P_U (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        P_U.comp P_U = P_U ∧
        (∀ q : ultrapower X 𝒰,
          q ∈ LinearMap.range P_U ↔
            ∃ x : boundedSeq X,
              (∀ n, x.1 n ∈ LinearMap.range P.toLinearMap) ∧
              Submodule.Quotient.mk x = q) := by
  have hPP : ∀ v, P (P v) = P v := fun v => by
    have := congrArg (fun T : X →L[ℝ] X => T v) hP
    simpa using this
  let PU : ultrapower X 𝒰 →ₗ[ℝ] ultrapower X 𝒰 :=
    (nullSeq X 𝒰).mapQ (nullSeq X 𝒰) (seqMap P) (null_le 𝒰 P)
  have hPU : ∀ x, PU (Submodule.Quotient.mk x) = Submodule.Quotient.mk (seqMap P x) :=
    fun x => rfl
  have hfix : ∀ x : boundedSeq X, (∀ n, x.1 n ∈ LinearMap.range P.toLinearMap) →
      seqMap P x = x := by
    intro x hx
    apply Subtype.ext; funext n
    obtain ⟨v, hv⟩ := hx n
    rw [seqMap_apply, ← hv]
    exact hPP v
  refine ⟨PU, fun x => ⟨seqMap P x, fun n => rfl, hPU x⟩, ?_, ?_⟩
  · apply Submodule.linearMap_qext
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hPU]
    congr 1
    apply hfix
    intro n
    exact ⟨x.1 n, rfl⟩
  · intro q
    constructor
    · rintro ⟨r, rfl⟩
      induction r using Submodule.Quotient.induction_on with
      | H z =>
        exact ⟨seqMap P z, fun n => ⟨z.1 n, rfl⟩, (hPU z).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Submodule.Quotient.mk x, by rw [hPU, hfix x hx]⟩

end OMA.S_mo_161863

theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  intro X _ _ 𝒰 P hP
  exact OMA.S_mo_161863.solution_aux 𝒰 P hP
