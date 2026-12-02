import OMAStatements.S_mo_146766
import Mathlib

open TensorProduct in
theorem OMA.S_mo_146766.range_top_281 {k R N : Type*} [Field k] [CharZero k] [CommRing R]
    [Algebra k R] [AddCommGroup N] [Module k N] (D : Derivation k R R) (DN : N →ₗ[k] N)
    (hDN : OMA.S_mo_146766.LocNilp DN) (hD : OMA.S_mo_146766.LocNilp D.toLinearMap)
    (s : R) (hs : D s = 1) :
    LinearMap.range (OMA.S_mo_146766.tensorOp DN D.toLinearMap) = ⊤ := by
  set T := OMA.S_mo_146766.tensorOp DN D.toLinearMap with hT
  have claim : ∀ M0 : ℕ, ∀ a b : ℕ, a + b ≤ M0 → ∀ (n : N) (r : R), (DN ^ a) n = 0 →
      (D.toLinearMap ^ b) r = 0 → ∀ j : ℕ, n ⊗ₜ[k] (r * s ^ j) ∈ LinearMap.range T := by
    intro M0
    induction M0 with
    | zero =>
      intro a b hab n r ha hb j
      have : a = 0 := by omega
      subst this
      simp at ha
      subst ha
      simp
    | succ M0 ih =>
      intro a b hab n r ha hb j
      rcases a with _ | a
      · simp at ha; subst ha; simp
      rcases b with _ | b
      · simp at hb; subst hb; simp
      rw [pow_succ, Module.End.mul_apply] at ha hb
      have h1 := ih a (b + 1) (by omega) (DN n) r ha
        (by rw [pow_succ, Module.End.mul_apply]; exact hb) (j + 1)
      have h2 := ih (a + 1) b (by omega) n (D r)
        (by rw [pow_succ, Module.End.mul_apply]; exact ha) hb (j + 1)
      have h3 : T (n ⊗ₜ[k] (r * s ^ (j + 1))) ∈ LinearMap.range T := LinearMap.mem_range_self _ _
      have hDr : D (r * s ^ (j + 1)) = ((j + 1 : ℕ) : k) • (r * s ^ j) + D r * s ^ (j + 1) := by
        rw [Derivation.leibniz, Derivation.leibniz_pow, hs]
        simp only [smul_eq_mul, Nat.add_sub_cancel, mul_one, Algebra.smul_def,
          map_natCast]
        simp only [eq_natCast]
        ring
      have hTX : T (n ⊗ₜ[k] (r * s ^ (j + 1))) = DN n ⊗ₜ[k] (r * s ^ (j + 1)) +
          ((j + 1 : ℕ) : k) • (n ⊗ₜ[k] (r * s ^ j)) + n ⊗ₜ[k] (D r * s ^ (j + 1)) := by
        rw [hT, OMA.S_mo_146766.tensorOp, LinearMap.add_apply, TensorProduct.map_tmul,
          TensorProduct.map_tmul]
        simp only [LinearMap.id_apply, Derivation.coeFn_coe]
        rw [hDr, TensorProduct.tmul_add, TensorProduct.tmul_smul]
        abel
      have h4 : ((j + 1 : ℕ) : k) • (n ⊗ₜ[k] (r * s ^ j)) ∈ LinearMap.range T := by
        have : ((j + 1 : ℕ) : k) • (n ⊗ₜ[k] (r * s ^ j)) = T (n ⊗ₜ[k] (r * s ^ (j + 1))) -
            DN n ⊗ₜ[k] (r * s ^ (j + 1)) - n ⊗ₜ[k] (D r * s ^ (j + 1)) := by
          rw [hTX]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ h3 h1) h2
      have hne : ((j + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have := Submodule.smul_mem _ (((j + 1 : ℕ) : k))⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  rw [eq_top_iff]
  intro z _
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul n r =>
    obtain ⟨a, ha⟩ := hDN n
    obtain ⟨b, hb⟩ := hD r
    simpa using claim (a + b) a b le_rfl n r ha hb 0
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)

theorem OMA.solution : type_of% @OMA.S_mo_146766.main := by
  intro k _ _ R _ _ D hD ⟨s, hs⟩
  refine ⟨k, inferInstance, inferInstance, 0, fun x => ⟨1, by simp⟩, inferInstance, ?_⟩
  intro N _ _ DN hDN f hf
  have hr := OMA.S_mo_146766.range_top_281 D DN hDN hD s hs
  apply LinearMap.ext
  intro z
  have hz : z ∈ LinearMap.range (OMA.S_mo_146766.tensorOp DN D.toLinearMap) := by
    rw [hr]; trivial
  obtain ⟨w, rfl⟩ := hz
  have := LinearMap.congr_fun hf w
  simpa using this
