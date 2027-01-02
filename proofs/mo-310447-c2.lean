import OMAStatements.S_mo_310447_c2
import Mathlib

namespace OMA.P_mo_310447_c2

open Matrix
open OMA.S_mo_310447_c2

/-- transvection in SL -/
def tv {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  ⟨transvection i j c, det_transvection_of_ne i j h c⟩

def dg {n : ℕ} (d : Fin n → ℝ) (h : ∏ i, d i = 1) : SpecialLinearGroup (Fin n) ℝ :=
  ⟨diagonal d, by rw [det_diagonal, h]⟩

lemma dg_mem {n : ℕ} (S : Finset (Fin n)) (d : Fin n → ℝ) (h) : dg d h ∈ blockSubgroup S := by
  change sgn S * diagonal d = diagonal d * sgn S
  simp only [sgn, diagonal_mul_diagonal]
  congr 1; ext i; ring

lemma tv_cont {n : ℕ} {i j : Fin n} (h : i ≠ j) : Continuous (tv h) := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun c : ℝ => (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i j c
  refine continuous_const.add ?_
  refine continuous_matrix fun a b => ?_
  by_cases h : i = a ∧ j = b
  · simpa [Matrix.single_apply, h] using continuous_id'
  · simpa [Matrix.single_apply, h] using continuous_const

/-- the diagonal with r at i, r⁻¹ at j -/
lemma prod_d {n : ℕ} {i j : Fin n} (h : i ≠ j) (r : ℝ) (hr : r ≠ 0) :
    ∏ k, (Function.update (Function.update (1 : Fin n → ℝ) j r⁻¹) i r) k = 1 := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
  rw [Finset.prod_update_of_mem (by simp [h.symm])]
  simp [hr]

lemma mautner {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Rep n H) (hc : StronglyContinuous π) (v : H)
    (hv : ∀ d h, π (dg d h) v = v) {i j : Fin n} (hij : i ≠ j) (c : ℝ) : π (tv hij c) v = v := by
  have key : ∀ m : ℕ, ‖π (tv hij ((1/2 : ℝ) ^ m * ((1/2) ^ m * c))) v - v‖ = ‖π (tv hij c) v - v‖ := by
    intro m
    have hr : ((1/2 : ℝ) ^ m) ≠ 0 := by positivity
    set D := dg _ (prod_d hij _ hr) with hD
    have e : tv hij ((1/2 : ℝ) ^ m * ((1/2) ^ m * c)) * D = D * tv hij c := by
      apply Subtype.ext
      change transvection i j _ * diagonal _ = diagonal _ * transvection i j c
      simp only [transvection, add_mul, mul_add, one_mul, mul_one]
      congr 1
      ext a b
      simp only [mul_diagonal, diagonal_mul, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : j = b
      · subst ha; subst hb
        simp [Function.update_of_ne hij.symm]
        field_simp
      · simp [hb]
      · simp [ha]
      · simp [ha]
    have h1 : π (tv hij ((1/2 : ℝ) ^ m * ((1/2) ^ m * c))) v = π D (π (tv hij c) v) := by
      conv_lhs => rw [← hv _ (prod_d hij _ hr)]
      change (π _ * π D) v = (π D * π _) v
      rw [← map_mul, ← map_mul, e]
    have h2 : π D v = v := hv _ _
    calc _ = ‖π D (π (tv hij c) v) - π D v‖ := by rw [h1, h2]
      _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  have t1 : Filter.Tendsto (fun m : ℕ => (1/2 : ℝ) ^ m * ((1/2) ^ m * c)) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    simpa using this.mul (this.mul_const c)
  have t2 := (((hc v).comp (tv_cont hij)).tendsto 0).comp t1
  have h0 : tv hij 0 = 1 := Subtype.ext (by simp [tv])
  simp only [Function.comp_def, h0, map_one] at t2
  have t3 := (t2.sub_const v).norm
  simp only [key] at t3
  have := tendsto_nhds_unique t3 tendsto_const_nhds
  rw [show (1 : H ≃ₗᵢ[ℂ] H) v = v from rfl, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

lemma fixed_all {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Rep n H) (hc : StronglyContinuous π) (v : H)
    (hv : ∀ d h, π (dg d h) v = v) (g : SpecialLinearGroup (Fin n) ℝ) : π g v = v := by
  have hl : ∀ L : List (TransvectionStruct (Fin n) ℝ), ∃ x : SpecialLinearGroup (Fin n) ℝ,
      (x : Matrix _ _ ℝ) = (L.map TransvectionStruct.toMatrix).prod ∧ π x v = v := by
    intro L
    induction L with
    | nil => exact ⟨1, by simp, by simp⟩
    | cons t L ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      refine ⟨tv t.hij t.c * x, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, ← hx]; rfl
      · rw [map_mul]; change π _ (π x v) = v; rw [hx', mautner π hc v hv]
  obtain ⟨L, L', d, hd⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec
    (g : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨x, hx, hx'⟩ := hl L
  obtain ⟨y, hy, hy'⟩ := hl L'
  have hdet : ∏ i, d i = 1 := by
    have := congrArg Matrix.det hd
    rw [← hx, ← hy] at this
    simpa using this.symm
  have : g = x * dg d hdet * y := Subtype.ext (by
    rw [hd, ← hx, ← hy]; rfl)
  rw [this, map_mul, map_mul]
  change π x (π _ (π y v)) = v
  rw [hy', hv, hx']

theorem result :
    ∀ (n : ℕ) (S : Finset (Fin n)) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (π : Rep n H), StronglyContinuous π →
      (∀ v : H, (∀ g ∈ blockSubgroup S, π g v = v) → ∀ g, π g v = v) ∧
      (IsIrred π → ¬ FiniteDimensional ℂ H →
        ∀ v : H, (∀ g ∈ blockSubgroup S, π g v = v) → v = 0) := by
  intro n S H _ _ _ π hc
  have A : ∀ v : H, (∀ g ∈ blockSubgroup S, π g v = v) → ∀ g, π g v = v :=
    fun v hv g => fixed_all π hc v (fun d h => hv _ (dg_mem S d h)) g
  refine ⟨A, fun hi hf v hv => ?_⟩
  by_contra h0
  rcases hi.2 (ℂ ∙ v) (Submodule.closed_of_finiteDimensional _) (by
    intro g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, A v hv g]; exact hw) with h | h
  · exact h0 (by simpa using h)
  · exact hf (Module.finite_def.2 (h ▸ Submodule.fg_span_singleton v))

end OMA.P_mo_310447_c2

theorem OMA.solution : type_of% @OMA.S_mo_310447_c2.main := @OMA.P_mo_310447_c2.result
