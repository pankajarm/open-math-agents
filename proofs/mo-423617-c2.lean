import OMAStatements.S_mo_423617_c2
import Mathlib

namespace OMA.S_mo_423617_c2

open TensorProduct

theorem dirB (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : ¬ IsSquare d) (D : Type) [Ring D] [Algebra ℚ D]
    (i : Quad d →ₐ[ℚ] D) (hD : Nontrivial D) (h : SkewAt p D) : ¬ IsSquare (d : ℚ_[p]) := by
  rintro ⟨r, hr⟩
  let w : Quad d := ⟨0, 1⟩
  have hw : w * w = algebraMap ℚ (Quad d) d := by ext <;> simp [w]
  have hs : i w * i w = algebraMap ℚ D d := by rw [← map_mul, hw, AlgHom.commutes]
  generalize i w = s at hs
  have hsn : s ∉ Submodule.span ℚ {(1 : D)} := by
    intro hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    apply hd
    refine ⟨c, (algebraMap ℚ D).injective ?_⟩
    rw [← hs, Algebra.smul_def, mul_one, ← map_mul]
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hsn inferInstance
  have hf0 : f 1 = 0 := by
    have : f 1 ∈ (Submodule.span ℚ {(1 : D)}).map f := ⟨1, Submodule.mem_span_singleton_self 1, rfl⟩
    rwa [hf2, Submodule.mem_bot] at this
  let F : ℚ_[p] ⊗[ℚ] D →ₗ[ℚ] ℚ_[p] := (TensorProduct.rid ℚ ℚ_[p]).toLinearMap ∘ₗ LinearMap.lTensor ℚ_[p] f
  have hF : ∀ x y, F (x ⊗ₜ y) = f y • x := fun x y => by simp [F]
  have key : ∀ t : ℚ_[p], (1 : ℚ_[p]) ⊗ₜ[ℚ] s + t ⊗ₜ 1 ≠ 0 := by
    intro t h0
    have := congrArg F h0
    rw [map_add, hF, hF, hf0, zero_smul, add_zero, map_zero, smul_eq_zero] at this
    exact this.elim hf1 one_ne_zero
  have hprod : ((1 : ℚ_[p]) ⊗ₜ[ℚ] s + r ⊗ₜ 1) * ((1 : ℚ_[p]) ⊗ₜ[ℚ] s + (-r) ⊗ₜ 1) = 0 := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hs, mul_neg, ← hr]
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    simp [TensorProduct.neg_tmul]
  obtain ⟨u, hu⟩ := h _ (key r)
  rw [← hu] at hprod
  exact key (-r) ((Units.mul_right_eq_zero u).1 hprod)

theorem o1 (d : ℚ) : (1 : Quad d).re = 1 := rfl
theorem o2 (d : ℚ) : (1 : Quad d).im = 0 := rfl

theorem form (p : ℕ) [Fact p.Prime] (d : ℚ) (z : ℚ_[p] ⊗[ℚ] Quad d) :
    ∃ x y : ℚ_[p], z = x ⊗ₜ 1 + y ⊗ₜ (⟨0, 1⟩ : Quad d) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a b =>
    refine ⟨b.re • a, b.im • a, ?_⟩
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp [o1, o2]
  | add a b ha hb =>
    obtain ⟨x, y, rfl⟩ := ha
    obtain ⟨x', y', rfl⟩ := hb
    exact ⟨x + x', y + y', by rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; abel⟩

theorem dirA (p : ℕ) [Fact p.Prime] (d : ℚ) (h : ¬ IsSquare (d : ℚ_[p])) : SkewAt p (Quad d) := by
  intro z hz
  obtain ⟨x, y, rfl⟩ := form p d z
  have hN : x * x - d * (y * y) ≠ 0 := by
    intro h0
    by_cases hy : y = 0
    · subst hy
      have : x = 0 := by simpa using h0
      subst this
      simp at hz
    · exact h ⟨x / y, by field_simp; linear_combination -h0⟩
  have hw : (⟨0, 1⟩ : Quad d) * ⟨0, 1⟩ = d • 1 := by ext <;> simp [o1, o2]
  have hprod : (x ⊗ₜ[ℚ] (1 : Quad d) + y ⊗ₜ (⟨0, 1⟩ : Quad d)) * (x ⊗ₜ 1 + (-y) ⊗ₜ (⟨0, 1⟩ : Quad d)) =
      (x * x - d * (y * y)) ⊗ₜ 1 := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hw, mul_neg]
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, TensorProduct.sub_tmul, mul_comm y x]
    simp [TensorProduct.neg_tmul]; abel
  refine IsUnit.of_mul_eq_one ((x ⊗ₜ 1 + (-y) ⊗ₜ (⟨0, 1⟩ : Quad d)) * ((x * x - d * (y * y))⁻¹ ⊗ₜ 1)) ?_
  rw [← mul_assoc, hprod, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hN, one_mul]; rfl

theorem neg_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : ¬ IsSquare (((-1 : ℚ)) : ℚ_[p]) := by
  rintro ⟨r, hr⟩
  push_cast at hr
  have hn : ‖r‖ = 1 := by
    have := congrArg norm hr
    rw [norm_neg, norm_one, norm_mul] at this
    nlinarith [norm_nonneg r]
  let z : ℤ_[p] := ⟨r, hn.le⟩
  have hz : z * z = -1 := Subtype.ext (by push_cast; exact hr.symm)
  have h2 := congrArg PadicInt.toZMod hz
  rw [map_mul, map_neg, map_one] at h2
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 ⟨_, h2.symm⟩ hp

theorem isf : IsField (Quad (-1)) := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  have hN : a.re * a.re + a.im * a.im ≠ 0 := by
    intro h0
    apply ha
    ext <;> simp <;> nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
  refine ⟨⟨a.re / (a.re * a.re + a.im * a.im), -a.im / (a.re * a.re + a.im * a.im)⟩, ?_⟩
  have hN' : a.re ^ 2 + a.im ^ 2 ≠ 0 := by rwa [pow_two, pow_two]
  ext
  · simp only [QuadraticAlgebra.re_mul, o1]; field_simp
  · simp only [QuadraticAlgebra.im_mul, o2]; field_simp; ring


theorem aux :
    (∀ (p : ℕ) [Fact p.Prime] (d : ℚ), ¬ IsSquare d → ∀ (D : Type) [Ring D] [Algebra ℚ D] (_ : Quad d →ₐ[ℚ] D),
      Nontrivial D → SkewAt p D → ¬ IsSquare (d : ℚ_[p])) ∧
    (∀ (p : ℕ) [Fact p.Prime] (d : ℚ), ¬ IsSquare d → (SkewAt p (Quad d) ↔ ¬ IsSquare (d : ℚ_[p]))) ∧
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      IsField (Quad (-1)) ∧ SkewAt p (Quad (-1)) ∧ (Ideal.span {(p : GaussianInt)}).IsPrime) := by
  refine ⟨fun p _ d hd D _ _ i hD h => dirB p d hd D i hD h, fun p _ d hd => ⟨fun h => dirB p d hd _ (AlgHom.id ℚ _) ?_ h, dirA p d⟩,
    fun p _ hp => ⟨isf, dirA p _ (neg_one p hp), ?_⟩⟩
  · exact ⟨0, 1, fun h => zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
  · have h := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp
    exact (Ideal.span_singleton_prime h.ne_zero).2 h

end OMA.S_mo_423617_c2

theorem OMA.solution : type_of% @OMA.S_mo_423617_c2.main := @OMA.S_mo_423617_c2.aux
