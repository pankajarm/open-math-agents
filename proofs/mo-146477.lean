import OMAStatements.S_mo_146477
import Mathlib

namespace W200A
open MeasureTheory Filter Topology OMA.S_mo_146477

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

noncomputable def e : ℕ → L2 := ⇑(default : HilbertBasis ℕ ℝ L2)

lemma e_on : Orthonormal ℝ e := (default : HilbertBasis ℕ ℝ L2).orthonormal

lemma pettis_const {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (c : V) :
    HasPettisIntegral (Measure.dirac ()) (fun _ : Unit => c) c := by
  refine ⟨fun φ => integrable_const _, fun A _ => ⟨((Measure.dirac ()).real A) • c, fun φ => ?_⟩,
    fun φ => ?_⟩
  · simp [map_smul]
  · simp

noncomputable def Ev (k : ℕ) : L2 := ((k + 1 : ℕ) : ℝ) • e k - (k : ℝ) • e (k - 1)

lemma sum_Ev (N : ℕ) : ∑ k ∈ Finset.range (N + 1), Ev k = ((N + 1 : ℕ) : ℝ) • e N := by
  have := Finset.sum_range_sub (fun k : ℕ => (k : ℝ) • e (k - 1)) (N + 1)
  simp only [Nat.cast_zero, zero_smul, sub_zero, Nat.add_sub_cancel] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Ev]

lemma ces_Ev (N : ℕ) : cesaroAvg Ev N = e N := by
  unfold cesaroAvg
  rw [sum_Ev, smul_smul]
  have : ((N : ℝ) + 1)⁻¹ * ((N + 1 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, one_smul]

lemma norm_sq_ces (σ : Equiv.Perm ℕ) (N : ℕ) :
    ‖cesaroAvg (fun n => e (σ n)) N‖ ^ 2 = 1 / ((N : ℝ) + 1) := by
  have hw : Orthonormal ℝ (e ∘ σ) := e_on.comp σ σ.injective
  have h1 := hw.inner_sum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (Finset.range (N + 1))
  simp only [one_smul, conj_trivial, mul_one, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Function.comp] at h1
  have h2 : ‖∑ n ∈ Finset.range (N + 1), e (σ n)‖ ^ 2 = ((N + 1 : ℕ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq]; exact h1
  unfold cesaroAvg
  rw [norm_smul, mul_pow, h2]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  push_cast
  field_simp

lemma tend_ces (σ : Equiv.Perm ℕ) :
    Tendsto (fun N => cesaroAvg (fun n => e (σ n)) N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun N => ‖cesaroAvg (fun n => e (σ n)) N‖) =
      fun N : ℕ => Real.sqrt (1 / ((N : ℝ) + 1)) := by
    funext N
    rw [← norm_sq_ces σ N, Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  simpa using this

lemma weak (φ : L2 →L[ℝ] ℝ) : Tendsto (fun N => φ (e N)) atTop (𝓝 0) := by
  set u := (InnerProductSpace.toDual ℝ L2).symm φ
  have hφ : ∀ x, φ x = inner ℝ u x := fun x => (InnerProductSpace.toDual_symm_apply).symm
  have hs := e_on.inner_products_summable (x := u)
  have h0 := hs.tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun N => Real.sqrt (‖inner ℝ (e N) u‖ ^ 2)) atTop (𝓝 0) := by
    simpa using h0.sqrt
  refine h1.congr fun N => ?_
  rw [Real.sqrt_sq (norm_nonneg _), hφ, real_inner_comm]

end W200A

open W200A in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146477.main) := by
  intro h
  have key := h Unit (MeasureTheory.Measure.dirac ()) L2 (fun x y hxy => by
      have := hxy (InnerProductSpace.toDual ℝ L2 (x - y))
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply] at this
      have h2 : inner ℝ (x - y) (x - y) = (0 : ℝ) := by
        rw [inner_sub_right, this, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h2))
    (fun n _ => Ev n) Ev 0 (fun n => pettis_const _)
    (fun N => by
      have : OMA.S_mo_146477.sampleAvg (fun n (_ : Unit) => Ev n) N =
          fun _ => OMA.S_mo_146477.cesaroAvg Ev N := rfl
      rw [this]; exact pettis_const _)
    (fun σ => by simpa only [ces_Ev] using tend_ces σ)
    (fun φ => by simpa only [ces_Ev, map_zero] using weak φ)
  simp only [ces_Ev] at key
  have hn := (tendsto_zero_iff_norm_tendsto_zero.mp key)
  have : (fun N => ‖e N‖) = fun _ => (1 : ℝ) := funext fun N => e_on.norm_eq_one N
  rw [this] at hn
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)
