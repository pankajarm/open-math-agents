import OMAStatements.S_mo_513055_c2
import Mathlib

namespace W513055

open Submodule

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

/-- Linear endomorphisms preserve `I^k • ⊤`. -/
lemma map_mem (I : Ideal B) (k : ℕ) (h : Module.End B M) {x : M}
    (hx : x ∈ (I ^ k) • (⊤ : Submodule B M)) : h x ∈ (I ^ k) • (⊤ : Submodule B M) := by
  have h1 : h x ∈ map h ((I ^ k) • (⊤ : Submodule B M)) := mem_map_of_mem hx
  rw [map_smul''] at h1
  exact (smul_mono_right (I ^ k) (le_top : map h (⊤ : Submodule B M) ≤ ⊤) : _) h1

/-- An endomorphism with values in `I • M` has `k`-th power with values in `I^k • M`. -/
lemma pow_mem (I : Ideal B) (n : Module.End B M)
    (hn : ∀ x, n x ∈ I • (⊤ : Submodule B M)) :
    ∀ k : ℕ, ∀ x, (n ^ k) x ∈ (I ^ k) • (⊤ : Submodule B M) := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [show n ^ (k + 1) = n * n ^ k from pow_succ' n k, Module.End.mul_apply]
    have h1 : n ((n ^ k) x) ∈ map n ((I ^ k) • (⊤ : Submodule B M)) := mem_map_of_mem (ih x)
    rw [map_smul''] at h1
    have h2 : map n (⊤ : Submodule B M) ≤ I • (⊤ : Submodule B M) := by
      rintro _ ⟨y, -, rfl⟩
      exact hn y
    have h3 : (I ^ k) • map n (⊤ : Submodule B M) ≤ (I ^ (k + 1)) • (⊤ : Submodule B M) := by
      rw [pow_succ, mul_smul]
      exact smul_mono_right _ h2
    exact h3 h1

/-- An endomorphism congruent to the identity modulo a nilpotent ideal is a unit. -/
lemma isUnit_of_congr (I : Ideal B) (N : ℕ) (hN : I ^ N = ⊥) (u : Module.End B M)
    (hu : ∀ x, u x - x ∈ I • (⊤ : Submodule B M)) : IsUnit u := by
  set n : Module.End B M := u - 1 with hn_def
  have hn : ∀ x, n x ∈ I • (⊤ : Submodule B M) := by
    intro x
    simpa [hn_def] using hu x
  have hnil : IsNilpotent n := by
    refine ⟨N, ?_⟩
    ext x
    have := pow_mem I n hn N x
    rw [hN, bot_smul] at this
    simpa using this
  have : u = 1 + n := by rw [hn_def]; abel
  rw [this]
  exact hnil.isUnit_one_add

end W513055

open W513055 in
theorem OMA.solution : type_of% @OMA.S_mo_513055_c2.main := by
  intro B M _ _ _ I N hN f g hfg hgf
  obtain ⟨u, hu⟩ := isUnit_of_congr I N hN (f * g) (by
    intro x; simpa using hfg x)
  obtain ⟨v, hv⟩ := isUnit_of_congr I N hN (g * f) (by
    intro x; simpa using hgf x)
  -- right inverse `a` and left inverse `b` of `f`
  set a : Module.End B M := g * (↑u⁻¹ : Module.End B M) with ha
  set b : Module.End B M := (↑v⁻¹ : Module.End B M) * g with hb
  have hfa : f * a = 1 := by
    rw [ha, ← mul_assoc, ← hu, Units.mul_inv]
  have hbf : b * f = 1 := by
    rw [hb, mul_assoc, ← hv, Units.inv_mul]
  have hab : a = b := by
    calc a = (b * f) * a := by rw [hbf, one_mul]
      _ = b * (f * a) := by rw [mul_assoc]
      _ = b := by rw [hfa, mul_one]
  have haf : a * f = 1 := by rw [hab, hbf]
  refine ⟨⟨f, a, hfa, haf⟩, rfl, ?_⟩
  intro x
  have hx : x - f (g x) ∈ I • (⊤ : Submodule B M) := by
    have := neg_mem (hfg x)
    simpa using this
  have h1 : a (x - f (g x)) ∈ I • (⊤ : Submodule B M) := by
    have h2 := map_mem I 1 a (x := x - f (g x)) (by rwa [pow_one])
    rwa [pow_one] at h2
  have h3 : a (x - f (g x)) = a x - g x := by
    rw [map_sub]
    congr 1
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, haf, one_mul]
  change a x - g x ∈ _
  rw [← h3]
  exact h1
