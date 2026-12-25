import OMAStatements.S_mo_389391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389391.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W M _ _ _ σ Φ hsemi c eig Wfix
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Φ 0 = c • 0
      simp
    · intro x hx y hy
      change Φ x = c • x at hx
      change Φ y = c • y at hy
      show Φ (x + y) = c • (x + y)
      rw [map_add, hx, hy, smul_add]
    · intro x hx
      change Φ x = c • x at hx
      show Φ (-x) = c • (-x)
      rw [map_neg, hx, smul_neg]
    · intro w hw z hz
      change σ w = w at hw
      change Φ z = c • z at hz
      show Φ (w • z) = c • (w • z)
      rw [hsemi, hw, hz, smul_comm]
    · intro w z hz hne hmem
      change Φ z = c • z at hz
      change Φ (w • z) = c • (w • z) at hmem
      apply hne
      rw [hsemi, hz, smul_smul, smul_smul] at hmem
      rw [mul_sub, sub_smul, mul_comm c (σ w), hmem, sub_self]
  · intro R M I _ _ _ S cof uni
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show ∀ᶠ v in Filter.cofinite, (0:M) ∈ S v
      exact Filter.Eventually.of_forall fun v => (S v).zero_mem
    · intro x hx y hy
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      change ∀ᶠ v in Filter.cofinite, y ∈ S v at hy
      show ∀ᶠ v in Filter.cofinite, x + y ∈ S v
      filter_upwards [hx, hy] with v h1 h2
      exact (S v).add_mem h1 h2
    · intro x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      show ∀ᶠ v in Filter.cofinite, -x ∈ S v
      filter_upwards [hx] with v h1
      exact (S v).neg_mem h1
    · intro r x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      show ∀ᶠ v in Filter.cofinite, r • x ∈ S v
      filter_upwards [hx] with v h1
      exact (S v).smul_mem r h1
    · intro _ x hx
      change ∀ᶠ v in Filter.cofinite, x ∈ S v at hx
      show ∃ v, x ∈ S v
      exact hx.exists
  · refine ⟨fun b => cond b (Submodule.span ℤ {((0:ℤ), (1:ℤ))}) (Submodule.span ℤ {((1:ℤ), (0:ℤ))}),
      (1, 0), (0, 1), Submodule.mem_span_singleton_self _, Submodule.mem_span_singleton_self _, ?_⟩
    rintro ⟨b, hb⟩
    cases b
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hb
      have := congrArg Prod.snd ha
      simp at this
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hb
      have := congrArg Prod.fst ha
      simp at this
