import OMAStatements.S_arxiv_1905_02246
import Mathlib

theorem OMA.W283.fix {D L : Type*} [DivisionRing D] [Field L] (ι : L →+* D)
    (σ : L ≃+* L) (hc : ∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D)
    (y : L) (hy : ι y ∉ Subring.center D) : σ y = y := by
  have hy0 : y ≠ 0 := by
    rintro rfl; apply hy; simp
  have hy1 : 1 + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    apply hy; subst this; simp
  have he := hc y hy0
  have hf := hc (1 + y) hy1
  set e := ι (y⁻¹ * σ y) with he_def
  set f := ι ((1 + y)⁻¹ * σ (1 + y)) with hf_def
  have h1 : ι (σ y) = ι y * e := by
    rw [he_def, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  have h2 : ι (σ (1 + y)) = (1 + ι y) * f := by
    rw [hf_def, ← map_one ι, ← map_add, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hy1, one_mul]
  have h3 : ι (σ (1 + y)) = 1 + ι (σ y) := by
    rw [map_add, map_one, map_add, map_one]
  rw [Subring.mem_center_iff] at he hf
  have key : ι y * (f - e) = 1 - f := by
    have : (1 + ι y) * f = 1 + ι y * e := by rw [← h2, h3, h1]
    rw [mul_sub]; rw [add_mul, one_mul] at this
    calc ι y * f - ι y * e = (f + ι y * f) - (1 + ι y * e) + 1 - f := by abel
      _ = 1 - f := by rw [this]; abel
  by_cases hfe : f - e = 0
  · have hf1 : f = 1 := by
      rw [hfe, mul_zero] at key; exact (sub_eq_zero.mp key.symm).symm
    have he1 : e = 1 := by rw [← hf1]; exact (sub_eq_zero.mp hfe).symm
    apply ι.injective; rw [h1, he1, mul_one]
  · exfalso; apply hy
    rw [Subring.mem_center_iff]
    intro g
    apply mul_right_cancel₀ hfe
    have hcf : g * (f - e) = (f - e) * g := by
      rw [mul_sub, sub_mul, hf g, he g]
    have hc1 : g * (1 - f) = (1 - f) * g := by
      rw [mul_sub, sub_mul, hf g, mul_one, one_mul]
    rw [mul_assoc, key, hc1, ← key, mul_assoc, ← hcf, ← mul_assoc]

theorem OMA.W283.aux : ∀ (D L : Type*) [DivisionRing D] [Field L] (ι : L →+* D),
      (∀ d : D, (∀ x : L, Commute d (ι x)) → d ∈ Set.range ι) →
      ∀ σ : L ≃+* L, (∃ x : L, σ x ≠ x) →
        (∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) →
        ∀ a b : D, a * b = b * a := by
  intro D L _ _ ι hmax σ ⟨x0, hx0⟩ hc
  have hall : ∀ y : L, ι y ∈ Subring.center D := by
    intro y
    by_contra hy
    have hx0c : ι x0 ∈ Subring.center D := by
      by_contra h; exact hx0 (OMA.W283.fix ι σ hc x0 h)
    have hx00 : x0 ≠ 0 := by rintro rfl; exact hx0 (by simp)
    have hprod : ι (x0 * y) ∉ Subring.center D := by
      intro h; apply hy
      rw [Subring.mem_center_iff] at h hx0c ⊢
      intro g
      have hι0 : ι x0 ≠ 0 := by simpa using hx00
      apply mul_left_cancel₀ hι0
      have := h g
      rw [map_mul] at this
      rw [← mul_assoc, ← hx0c g, mul_assoc, this, mul_assoc]
    have := OMA.W283.fix ι σ hc (x0 * y) hprod
    rw [map_mul, OMA.W283.fix ι σ hc y hy] at this
    have hy0 : y ≠ 0 := by rintro rfl; apply hy; simp
    exact hx0 (mul_right_cancel₀ hy0 this)
  have hr : ∀ d : D, d ∈ Set.range ι := fun d =>
    hmax d (fun x => (Subring.mem_center_iff.mp (hall x)) d)
  intro a b
  obtain ⟨u, rfl⟩ := hr a
  obtain ⟨v, rfl⟩ := hr b
  rw [← map_mul, ← map_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_02246.main := OMA.W283.aux
