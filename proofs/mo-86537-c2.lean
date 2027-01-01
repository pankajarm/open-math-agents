import OMAStatements.S_mo_86537_c2
import Mathlib

namespace Aux86537

open OMA.S_mo_86537_c2

variable {K : Type} [Field K] {n n₀ n₁ : ℕ}

/-- The subspace cut out by one map `v ↦ v * B`. -/
def S (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) (B : Matrix (Fin n₀) (Fin n₁) K) :
    Submodule K (Matrix (Fin n) (Fin n₀) K) where
  carrier := {v | ∃ w ∈ W, v * B = w * B}
  add_mem' := by
    rintro a b ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩
    exact ⟨w₁ + w₂, W.add_mem h₁ h₂, by rw [Matrix.add_mul, Matrix.add_mul, e₁, e₂]⟩
  zero_mem' := ⟨0, W.zero_mem, rfl⟩
  smul_mem' := by
    rintro c a ⟨w, h, e⟩
    exact ⟨c • w, W.smul_mem c h, by rw [Matrix.smul_mul, Matrix.smul_mul, e]⟩

lemma mem_S {W : Submodule K (Matrix (Fin n) (Fin n₀) K)} {B : Matrix (Fin n₀) (Fin n₁) K}
    {v : Matrix (Fin n) (Fin n₀) K} : v ∈ S W B ↔ ∃ w ∈ W, v * B = w * B := Iff.rfl

noncomputable def T (W : Submodule K (Matrix (Fin n) (Fin n₀) K))
    (s : Finset (Matrix (Fin n₀) (Fin n₁) K)) : Submodule K (Matrix (Fin n) (Fin n₀) K) :=
  ⨅ B ∈ s, S W B

lemma mem_T {W : Submodule K (Matrix (Fin n) (Fin n₀) K)} {s : Finset (Matrix (Fin n₀) (Fin n₁) K)}
    {v : Matrix (Fin n) (Fin n₀) K} : v ∈ T W s ↔ ∀ B ∈ s, v ∈ S W B := by
  simp [T, Submodule.mem_iInf]

end Aux86537

open Aux86537 OMA.S_mo_86537_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_86537_c2.main := by
  intro K _ n n₀ n₁ W
  refine ⟨⟨⨅ B : Matrix (Fin n₀) (Fin n₁) K, S W B, ?_, ?_⟩, ?_, ?_⟩
  · ext v
    simp only [SetLike.mem_coe, Submodule.mem_iInf, OMA.S_mo_86537_c2.closure]
    rfl
  · intro w hw
    rw [Submodule.mem_iInf]
    intro B
    exact ⟨w, hw, rfl⟩
  · ext v
    constructor
    · intro hv B
      obtain ⟨w', hw', e⟩ := hv B
      obtain ⟨w, hw, e'⟩ := hw' B
      exact ⟨w, hw, e.trans e'⟩
    · intro hv B
      obtain ⟨w, hw, e⟩ := hv B
      exact ⟨w, fun B' => ⟨w, hw, rfl⟩, e⟩
  · classical
    have hex : ∃ k, ∃ s : Finset (Matrix (Fin n₀) (Fin n₁) K), Module.finrank K (T W s) = k :=
      ⟨_, ∅, rfl⟩
    obtain ⟨s₀, hs₀⟩ := Nat.find_spec hex
    have hmin : ∀ B : Matrix (Fin n₀) (Fin n₁) K, T W s₀ ≤ S W B := by
      intro B
      by_contra hB
      have hle : T W (insert B s₀) ≤ T W s₀ := by
        intro v hv
        rw [mem_T] at hv ⊢
        exact fun B' hB' => hv B' (Finset.mem_insert_of_mem hB')
      have hne : T W (insert B s₀) ≠ T W s₀ := by
        intro heq
        apply hB
        rw [← heq]
        intro v hv
        rw [mem_T] at hv
        exact hv B (Finset.mem_insert_self B s₀)
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      rw [hs₀] at hlt
      exact Nat.find_min hex hlt ⟨_, rfl⟩
    refine ⟨s₀, ?_⟩
    ext v
    constructor
    · intro hv B _
      exact hv B
    · intro hv B
      have : v ∈ T W s₀ := mem_T.2 (fun B' hB' => hv B' hB')
      exact hmin B this
