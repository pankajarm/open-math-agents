import OMAStatements.S_mo_412382
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198A

theorem detAlt_ex (K : Type) [Field K] :
    ∃ g : ExteriorAlgebra K (Fin 2 → K) →ₗ[K] K,
      ∀ a b : Fin 2 → K, g (ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b) = a 0 * b 1 - a 1 * b 0 := by
  classical
  let D : (Fin 2 → K) [⋀^Fin 2]→ₗ[K] K := (Pi.basisFun K (Fin 2)).det
  let f : ∀ i, (Fin 2 → K) [⋀^Fin i]→ₗ[K] K := Function.update (0 : ∀ i, (Fin 2 → K) [⋀^Fin i]→ₗ[K] K) 2 D
  refine ⟨ExteriorAlgebra.liftAlternating f, fun a b => ?_⟩
  have h : ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b = ExteriorAlgebra.ιMulti K 2 ![a, b] := by
    rw [ExteriorAlgebra.ιMulti_apply]
    simp [List.ofFn_succ]
  rw [h, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  have hf : f 2 = D := by simp [f]
  rw [hf]
  simp only [D, Pi.basisFun_det]
  rw [show Matrix.detRowAlternating ![a, b] = Matrix.det (Matrix.of ![a, b]) from rfl,
    Matrix.det_fin_two]
  simp

theorem expand (K : Type) [Field K] (a b : Fin 2 → K) :
    ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b =
      (a 0 * b 1 - a 1 * b 0) • (ExteriorAlgebra.ι K (Pi.single 0 1) * ExteriorAlgebra.ι K (Pi.single 1 1)) := by
  have ha : a = a 0 • (Pi.single 0 1 : Fin 2 → K) + a 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hb : b = b 0 • (Pi.single 0 1 : Fin 2 → K) + b 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  set u := ExteriorAlgebra.ι K (Pi.single 0 1 : Fin 2 → K)
  set v := ExteriorAlgebra.ι K (Pi.single 1 1 : Fin 2 → K)
  have huu : u * u = 0 := ExteriorAlgebra.ι_sq_zero _
  have hvv : v * v = 0 := ExteriorAlgebra.ι_sq_zero _
  have hvu : v * u = -(u * v) := by
    have := ExteriorAlgebra.ι_add_mul_swap (R := K) (Pi.single 0 1 : Fin 2 → K) (Pi.single 1 1)
    exact eq_neg_of_add_eq_zero_right this
  conv_lhs => rw [ha, hb]
  simp only [map_add, map_smul]
  change (a 0 • u + a 1 • v) * (b 0 • u + b 1 • v) = _
  simp only [add_mul, mul_add, smul_mul_smul_comm, huu, hvv, hvu, smul_zero, zero_add, add_zero, smul_neg]
  rw [sub_smul, mul_comm (a 1) (b 0), sub_eq_add_neg, add_comm]

theorem span_iff (K : Type) [Field K] (a b : Fin 2 → K) :
    Submodule.span K ({a, b} : Set (Fin 2 → K)) = ⊤ ↔ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
  constructor
  · intro h
    have h0 : (Pi.single 0 1 : Fin 2 → K) ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := h ▸ Submodule.mem_top
    have h1 : (Pi.single 1 1 : Fin 2 → K) ∈ Submodule.span K ({a, b} : Set (Fin 2 → K)) := h ▸ Submodule.mem_top
    rw [Submodule.mem_span_pair] at h0 h1
    obtain ⟨x, y, hxy⟩ := h0
    obtain ⟨z, w, hzw⟩ := h1
    have e1 := congrFun hxy 0
    have e2 := congrFun hxy 1
    have e3 := congrFun hzw 0
    have e4 := congrFun hzw 1
    simp at e1 e2 e3 e4
    intro hd
    have : (x * w - y * z) * (a 0 * b 1 - a 1 * b 0) = 1 := by
      linear_combination (z * a 1 + w * b 1) * e1 + e4 - (z * a 0 + w * b 0) * e2
    rw [hd, mul_zero] at this
    exact zero_ne_one this
  · intro hd
    rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_span_pair]
    refine ⟨(v 0 * b 1 - v 1 * b 0) / (a 0 * b 1 - a 1 * b 0),
      (a 0 * v 1 - a 1 * v 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      simp; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      simp; ring

theorem wedge_ne (K : Type) [Field K] (a b : Fin 2 → K) :
    ExteriorAlgebra.ι K a * ExteriorAlgebra.ι K b ≠ 0 ↔ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := detAlt_ex K
  constructor
  · intro h hd
    apply h
    rw [expand, hd, zero_smul]
  · intro hd h
    apply hd
    rw [← hg, h, map_zero]

end OMA.X198A

theorem OMA.solution : type_of% @OMA.S_mo_412382.main := by
  intro K _ a b
  exact ⟨(OMA.X198A.span_iff K a b).trans (OMA.X198A.wedge_ne K a b).symm, OMA.X198A.wedge_ne K a b⟩
