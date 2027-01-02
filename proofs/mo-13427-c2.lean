import OMAStatements.S_mo_13427_c2
import Mathlib

namespace OMA.S_mo_13427_c2
namespace P2
lemma fwd (B : Type) [Ring B] [Algebra ℝ B] (h : IsContextAlgebra B) :
    ∃ φ : B →ₗ[ℝ] ℝ, ∀ b : B, (∀ y z : B, φ (y * b * z) = 0) → b = 0 := by
  obtain ⟨A, L, e, h1, hm⟩ := h
  let ev : contextSpace L →ₗ[ℝ] ℝ := (LinearMap.proj ((1, 1) : FreeMonoid A × FreeMonoid A)).comp (contextSpace L).subtype
  refine ⟨ev.comp e.symm.toLinearMap, fun b hb => ?_⟩
  have key : ∀ (f : FreeMonoid A × FreeMonoid A → ℝ) (hf : f ∈ contextSpace L) (u v : FreeMonoid A),
      f (u, v) = ev (e.symm (e (hat L u) * e ⟨f, hf⟩ * e (hat L v))) := by
    intro f hf u v
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      change _ = ev (e.symm (e (hat L u) * e (hat L x) * e (hat L v)))
      rw [← hm, ← hm, LinearEquiv.symm_apply_apply]
      change L (u * x * v) = L (1 * (u * x * v) * 1)
      rw [one_mul, mul_one]
    | zero =>
      have : (⟨0, Submodule.zero_mem _⟩ : contextSpace L) = 0 := rfl
      rw [this]; simp
    | add f g hf hg h1 h2 =>
      have : (⟨f + g, Submodule.add_mem _ hf hg⟩ : contextSpace L) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
      rw [this, map_add, mul_add, add_mul, map_add, map_add, ← h1, ← h2]; rfl
    | smul c f hf h1 =>
      have : (⟨c • f, Submodule.smul_mem _ c hf⟩ : contextSpace L) = c • ⟨f, hf⟩ := rfl
      rw [this, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, map_smul, ← h1]; rfl
  have h0 : e.symm b = 0 := by
    apply Subtype.ext
    funext ⟨u, v⟩
    rw [key (e.symm b).1 (e.symm b).2 u v]
    have := hb (e (hat L u)) (e (hat L v))
    simpa using this
  simpa using h0

lemma bwd (B : Type) [Ring B] [Algebra ℝ B] (φ : B →ₗ[ℝ] ℝ)
    (h : ∀ b : B, (∀ y z : B, φ (y * b * z) = 0) → b = 0) : IsContextAlgebra B := by
  let π : FreeMonoid B →* B := FreeMonoid.lift id
  have hπ : ∀ b, π (FreeMonoid.of b) = b := fun b => FreeMonoid.lift_eval_of id b
  let L : FreeMonoid B → ℝ := fun x => φ (π x)
  let g : B →ₗ[ℝ] (FreeMonoid B × FreeMonoid B → ℝ) :=
    { toFun := fun b p => φ (π p.1 * b * π p.2)
      map_add' := by intro a b; funext p; simp [mul_add, add_mul]
      map_smul' := by intro c b; funext p; simp }
  have hg : ∀ x, g (π x) = contextVec L x := by
    intro x; funext p
    change φ (π p.1 * π x * π p.2) = φ (π (p.1 * x * p.2))
    rw [map_mul π, map_mul π]
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    apply h
    intro y z
    have := congrFun hb (FreeMonoid.of y, FreeMonoid.of z)
    change φ (π (FreeMonoid.of y) * b * π (FreeMonoid.of z)) = 0 at this
    rwa [hπ, hπ] at this
  have hr : LinearMap.range g = contextSpace L := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      rw [← hπ b, hg]
      exact Submodule.subset_span ⟨_, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨π x, hg x⟩
  let e : B ≃ₗ[ℝ] contextSpace L := (LinearEquiv.ofInjective g hinj).trans (LinearEquiv.ofEq _ _ hr)
  have he : ∀ x, e.symm (hat L x) = π x := by
    intro x
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    exact (hg x).symm
  refine ⟨B, L, e.symm, by rw [he, map_one], fun x y => by rw [he, he, he, map_mul]⟩

lemma simple (B : Type) [Ring B] [Algebra ℝ B] (hs : IsSimpleRing B) : IsContextAlgebra B := by
  have h1 : (1 : B) ≠ 0 := one_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ B, φ 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h1 ((Module.forall_dual_apply_eq_zero_iff ℝ (1 : B)).mp hc)
  refine bwd B φ fun b hb => ?_
  by_contra hb0
  let I : TwoSidedIdeal B := TwoSidedIdeal.mk' {b | ∀ y z : B, φ (y * b * z) = 0} (by simp)
    (by intro x y hx hy u v; rw [mul_add, add_mul, map_add, hx, hy, add_zero])
    (by intro x hx u v; rw [mul_neg, neg_mul, map_neg, hx, neg_zero])
    (by intro x y hy u v; rw [← mul_assoc]; exact hy _ _)
    (by intro x y hy u v; rw [← mul_assoc u x y, mul_assoc (u * x) y v]; exact hy _ _)
  have hI : ∀ x, x ∈ I ↔ ∀ y z : B, φ (y * x * z) = 0 := fun x => by
    simp only [I]; exact TwoSidedIdeal.mem_mk' ..
  rcases hs.simple.eq_bot_or_eq_top I with h | h
  · apply hb0
    have : b ∈ I := (hI b).2 hb
    rw [h] at this
    exact (TwoSidedIdeal.mem_bot B).1 this
  · have : (1 : B) ∈ I := by rw [h]; trivial
    have := (hI 1).1 this 1 1
    simp at this
    exact hφ this

lemma counter : ¬ IsContextAlgebra (TrivSqZeroExt ℝ (ℝ × ℝ)) := by
  intro h
  obtain ⟨φ, hφ⟩ := fwd _ h
  have : ∃ m : ℝ × ℝ, m ≠ 0 ∧ φ (TrivSqZeroExt.inr m) = 0 := by
    let a := φ (TrivSqZeroExt.inr (1, 0))
    let b := φ (TrivSqZeroExt.inr (0, 1))
    have hab : ∀ s t : ℝ, φ (TrivSqZeroExt.inr (s, t)) = s * a + t * b := by
      intro s t
      have : (TrivSqZeroExt.inr (s, t) : TrivSqZeroExt ℝ (ℝ × ℝ)) =
          s • TrivSqZeroExt.inr (1, 0) + t • TrivSqZeroExt.inr (0, 1) := by
        rw [← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_add]; simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hb : b = 0
    · exact ⟨(0, 1), by simp, hb⟩
    · exact ⟨(b, -a), by simp [hb], by rw [hab]; ring⟩
  obtain ⟨m, hm, h0⟩ := this
  apply hm
  have := hφ (TrivSqZeroExt.inr m) (fun y z => by
    have : y * TrivSqZeroExt.inr m * z = (y.fst * z.fst) • TrivSqZeroExt.inr m := by
      ext <;> simp <;> ring
    rw [this, map_smul, h0, smul_zero])
  simpa using congrArg TrivSqZeroExt.snd this
end P2
end OMA.S_mo_13427_c2

theorem OMA.solution : type_of% @OMA.S_mo_13427_c2.main :=
  ⟨fun B _ _ => ⟨OMA.S_mo_13427_c2.P2.fwd B, fun ⟨φ, h⟩ => OMA.S_mo_13427_c2.P2.bwd B φ h⟩,
    fun B _ _ h => OMA.S_mo_13427_c2.P2.simple B h, OMA.S_mo_13427_c2.P2.counter⟩
