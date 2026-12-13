import OMAStatements.S_mo_384365
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_384365

theorem x213w8_irr (m n : ℤ) (h : (m : ℝ) = (n : ℝ) * Real.sqrt 2) : m = 0 ∧ n = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨(m : ℚ) / n, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    rw [h]
    field_simp

theorem x213w8_irr' (m n : ℤ) (h : (m : ℝ) = (n : ℝ) * Real.sqrt 2) : m = 0 :=
  (x213w8_irr m n h).1

theorem x213w8_mem1_0 : (0 : ℂ) ∈ Λ₁ := ⟨0, 0, by simp⟩
theorem x213w8_mem1_1 : (1 : ℂ) ∈ Λ₁ := ⟨1, 0, by simp⟩
theorem x213w8_mem1_I : Complex.I ∈ Λ₁ := ⟨0, 1, by simp⟩
theorem x213w8_mem2_0 : (0 : ℂ) ∈ Λ₂ := ⟨0, 0, by simp⟩
theorem x213w8_mem2_1 : (1 : ℂ) ∈ Λ₂ := ⟨1, 0, by simp⟩
theorem x213w8_mem2_I : (Real.sqrt 2 : ℂ) * Complex.I ∈ Λ₂ := ⟨0, 1, by simp⟩

theorem x213w8_hom (α : ℂ) (h : ∀ z ∈ Λ₁, α * z ∈ Λ₂) : α = 0 := by
  obtain ⟨a, b, hab⟩ := h 1 x213w8_mem1_1
  obtain ⟨c, d, hcd⟩ := h Complex.I x213w8_mem1_I
  rw [mul_one] at hab
  rw [hab] at hcd
  have hre := congrArg Complex.re hcd
  have him := congrArg Complex.im hcd
  simp at hre him
  -- hre : -(b * √2) = c ; him : a = d * √2
  have ha := x213w8_irr' a d him
  have hb : b = 0 := by
    have := x213w8_irr' (-c) (b) (by push_cast; linarith)
    have h2 := x213w8_irr (-c) b (by push_cast; linarith)
    exact h2.2
  rw [hab, ha, hb]
  simp

theorem x213w8_ns (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H ∈ NS) : H 0 1 = 0 ∧ H 1 0 = 0 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor
  · obtain ⟨m1, h1⟩ := hH 1 0 x213w8_mem1_1 x213w8_mem1_0 0 1 x213w8_mem2_0 x213w8_mem2_1
    obtain ⟨m2, h2⟩ := hH 1 0 x213w8_mem1_1 x213w8_mem1_0 0 _ x213w8_mem2_0 x213w8_mem2_I
    obtain ⟨m3, h3⟩ := hH Complex.I 0 x213w8_mem1_I x213w8_mem1_0 0 1 x213w8_mem2_0 x213w8_mem2_1
    obtain ⟨m4, h4⟩ := hH Complex.I 0 x213w8_mem1_I x213w8_mem1_0 0 _ x213w8_mem2_0 x213w8_mem2_I
    simp at h1 h2 h3 h4
    have e3 : m3 = 0 := neg_eq_zero.1 (x213w8_irr m2 (-m3) (by push_cast; rw [← h2, h3]; ring)).2
    have e1 : m1 = 0 := (x213w8_irr m4 m1 (by rw [← h4, h1])).2
    apply Complex.ext
    · simp [h3, e3]
    · simp [h1, e1]
  · obtain ⟨m1, h1⟩ := hH 0 1 x213w8_mem1_0 x213w8_mem1_1 1 0 x213w8_mem2_1 x213w8_mem2_0
    obtain ⟨m2, h2⟩ := hH 0 Complex.I x213w8_mem1_0 x213w8_mem1_I 1 0 x213w8_mem2_1 x213w8_mem2_0
    obtain ⟨m3, h3⟩ := hH 0 1 x213w8_mem1_0 x213w8_mem1_1 _ 0 x213w8_mem2_I x213w8_mem2_0
    obtain ⟨m4, h4⟩ := hH 0 Complex.I x213w8_mem1_0 x213w8_mem1_I _ 0 x213w8_mem2_I x213w8_mem2_0
    simp at h1 h2 h3 h4
    have e2 : m2 = 0 := neg_eq_zero.1 (x213w8_irr m3 (-m2) (by push_cast; rw [← h3, ← h2]; ring)).2
    have e1 : m1 = 0 := (x213w8_irr m4 m1 (by rw [← h4, h1])).2
    apply Complex.ext
    · simp only [Complex.zero_re]; rw [e2] at h2; push_cast at h2; linarith
    · simp [h1, e1]

def x213w8_S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {H | H 0 1 = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_384365.main := by
  refine ⟨x213w8_hom, x213w8_ns, ?_⟩
  intro h
  have hle : Submodule.span ℂ NS ≤ x213w8_S :=
    Submodule.span_le.2 (fun H hH => (x213w8_ns H hH).1)
  have := hle h
  change dz1_wedge_dz2bar 0 1 = 0 at this
  simp [dz1_wedge_dz2bar] at this
