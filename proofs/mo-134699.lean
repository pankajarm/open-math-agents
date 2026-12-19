import OMAStatements.S_mo_134699
import Mathlib

namespace OMA.W3040.A

open OMA.S_mo_134699

theorem eq_mk {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) (k : ι) (hk : x k ≠ 0)
    (P : ι → ι → K) (h : equations x d P) (i j : ι) :
    P i j = x i * (P k j / x k) - x j * (P k i / x k) := by
  obtain ⟨_, _, hcoc, _⟩ := h
  have h1 := hcoc k i j
  field_simp
  linear_combination h1

theorem part1 {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) (hx : tangent d x) (k : ι)
    (hk : x k ≠ 0) (P : ι → ι → K) :
    equations x d P ↔ ∃ v, tangent d v ∧ P = wedge x v := by
  constructor
  · intro h
    refine ⟨fun j => P k j / x k, ?_, ?_⟩
    · obtain ⟨_, _, _, hd⟩ := h
      unfold tangent
      have h2 := hd k
      calc ∑ j, d j * (P k j / x k) = (∑ j, d j * P k j) / x k := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
        _ = 0 := by rw [h2, zero_div]
    · funext i j
      unfold wedge
      exact eq_mk x d k hk P h i j
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simp [wedge]
    · intro i j
      simp only [wedge]
      ring
    · intro i j l
      simp only [wedge]
      ring
    · intro i
      unfold tangent at hv hx
      simp only [wedge]
      calc ∑ j, d j * (x i * v j - x j * v i)
          = x i * ∑ j, d j * v j - v i * ∑ j, d j * x j := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
        _ = 0 := by rw [hv, hx]; ring

theorem part2 {K ι : Type} [Field K] [Fintype ι] (x : ι → K) (k : ι)
    (hk : x k ≠ 0) (v u : ι → K) :
    wedge x v = wedge x u ↔ ∃ r : K, ∀ j, v j = u j + r * x j := by
  constructor
  · intro h
    refine ⟨(v k - u k) / x k, ?_⟩
    intro j
    have h1 := congrFun (congrFun h k) j
    simp only [wedge] at h1
    field_simp
    linear_combination h1
  · rintro ⟨r, hr⟩
    funext i j
    simp only [wedge, hr]
    ring

theorem part3 {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) (k : ι)
    (hk : x k ≠ 0) (P : ι → ι → K) (h : equations x d P) :
    tangent d (chart x P k) ∧ chart x P k k = 0 ∧
        (∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i)) ∧
        (∀ i j, x i ≠ 0 → chart x P i j =
          x k * (x i * chart x P k j - x j * chart x P k i) / x i ^ 2) := by
  have key : ∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i) := by
    intro i j
    rw [eq_mk x d k hk P h i j]
    simp only [chart]
    field_simp
  refine ⟨?_, ?_, key, ?_⟩
  · obtain ⟨_, _, _, hd⟩ := h
    unfold tangent
    have h2 := hd k
    simp only [chart]
    calc ∑ j, d j * (P k j / x k ^ 2) = (∑ j, d j * P k j) / x k ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
      _ = 0 := by rw [h2, zero_div]
  · obtain ⟨h0, _, _, _⟩ := h
    simp only [chart, h0 k, zero_div]
  · intro i j _
    show P i j / x i ^ 2 = _
    rw [← key i j]

theorem eqs_zero {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) :
    equations x d (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp

theorem eqs_add {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) (P Q : ι → ι → K)
    (hP : equations x d P) (hQ : equations x d Q) : equations x d (P + Q) := by
  obtain ⟨a1, a2, a3, a4⟩ := hP
  obtain ⟨b1, b2, b3, b4⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp [a1 i, b1 i]
  · intro i j
    simp only [Pi.add_apply]
    rw [a2 i j, b2 i j]
    ring
  · intro i j l
    simp only [Pi.add_apply]
    linear_combination a3 i j l + b3 i j l
  · intro i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, a4 i, b4 i, add_zero]

theorem eqs_smul {K ι : Type} [Field K] [Fintype ι] (x d : ι → K) (P : ι → ι → K) (a : K)
    (hP : equations x d P) : equations x d (a • P) := by
  obtain ⟨a1, a2, a3, a4⟩ := hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp [a1 i]
  · intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [a2 i j]
    ring
  · intro i j l
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * a3 i j l
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    have := a4 i
    calc ∑ j, d j * (a * P i j) = a * ∑ j, d j * P i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
      _ = 0 := by rw [this, mul_zero]

theorem quad_zero {K ι : Type} [Field K] [Fintype ι] (x : ι → K) :
    quad x (0 : Coeff ι K) = fun _ _ => 0 := by
  funext i j
  simp [quad]

theorem quad_add {K ι : Type} [Field K] [Fintype ι] (x : ι → K) (c c' : Coeff ι K) :
    quad x (c + c') = quad x c + quad x c' := by
  funext i j
  simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem quad_smul {K ι : Type} [Field K] [Fintype ι] (x : ι → K) (a : K) (c : Coeff ι K) :
    quad x (a • c) = a • quad x c := by
  funext i j
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def solSpace {K ι : Type} [Field K] [Fintype ι] (S : Type) (x d : S → ι → K) :
    Submodule K (Coeff ι K) where
  carrier := {c | ∀ s, equations (x s) (d s) (quad (x s) c)}
  add_mem' := by
    intro c c' hc hc' s
    show equations (x s) (d s) (quad (x s) (c + c'))
    rw [quad_add]
    exact eqs_add _ _ _ _ (hc s) (hc' s)
  zero_mem' := by
    intro s
    show equations (x s) (d s) (quad (x s) 0)
    rw [quad_zero]
    exact eqs_zero _ _
  smul_mem' := by
    intro a c hc s
    show equations (x s) (d s) (quad (x s) (a • c))
    rw [quad_smul]
    exact eqs_smul _ _ _ _ (hc s)

theorem part4 {K ι : Type} [Field K] [Fintype ι] (S : Type) (x d : S → ι → K) :
    ∃ (n : ℕ) (gen : (Fin n → K) →ₗ[K] Coeff ι K),
        ∀ c, (∀ s, equations (x s) (d s) (quad (x s) c)) ↔ ∃ a, gen a = c := by
  let W := solSpace S x d
  let b := Module.finBasis K W
  refine ⟨Module.finrank K W, W.subtype.comp b.equivFun.symm.toLinearMap, ?_⟩
  intro c
  constructor
  · intro hc
    have hcW : c ∈ W := hc
    refine ⟨b.equivFun ⟨c, hcW⟩, ?_⟩
    simp
  · rintro ⟨a, rfl⟩
    have : (W.subtype.comp b.equivFun.symm.toLinearMap) a ∈ W := by
      show ((b.equivFun.symm a : W) : Coeff ι K) ∈ W
      exact SetLike.coe_mem _
    exact this

theorem final : ∀ (K ι : Type) [Field K] [Fintype ι],
    (∀ (x d : ι → K), tangent d x → ∀ k, x k ≠ 0 →
      (∀ P, equations x d P ↔ ∃ v, tangent d v ∧ P = wedge x v) ∧
      (∀ v u, wedge x v = wedge x u ↔ ∃ r : K, ∀ j, v j = u j + r * x j) ∧
      (∀ P, equations x d P →
        tangent d (chart x P k) ∧ chart x P k k = 0 ∧
        (∀ i j, P i j = x k * (x i * chart x P k j - x j * chart x P k i)) ∧
        (∀ i j, x i ≠ 0 → chart x P i j =
          x k * (x i * chart x P k j - x j * chart x P k i) / x i ^ 2))) ∧
    (∀ (S : Type) (x d : S → ι → K),
      ∃ (n : ℕ) (gen : (Fin n → K) →ₗ[K] Coeff ι K),
        ∀ c, (∀ s, equations (x s) (d s) (quad (x s) c)) ↔ ∃ a, gen a = c) := by
  intro K ι _ _
  refine ⟨?_, ?_⟩
  · intro x d hx k hk
    exact ⟨part1 x d hx k hk, part2 x k hk, part3 x d k hk⟩
  · intro S x d
    exact part4 S x d

end OMA.W3040.A

theorem OMA.solution : type_of% @OMA.S_mo_134699.main := OMA.W3040.A.final
