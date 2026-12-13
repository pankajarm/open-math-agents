import OMAStatements.S_mo_488946
import Mathlib
-- Credit: @pankajarm

theorem x5_gen : ∀ (N : Type) [Group N] (x : ℤ → N),
      Subgroup.closure (Set.range x) = ⊤ →
      ∀ (φ : Multiplicative ℤ →* MulAut N),
        (∀ n : ℤ, φ (Multiplicative.ofAdd (1 : ℤ)) (x n) = x (n + 1)) →
        Subgroup.closure
          ({SemidirectProduct.inl (x 0),
            SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))} :
            Set (N ⋊[φ] Multiplicative ℤ)) = ⊤ := by
  intro N _ x hx φ hφ
  set t : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ) with ht
  set H := Subgroup.closure
    ({SemidirectProduct.inl (x 0), SemidirectProduct.inr t} : Set (N ⋊[φ] Multiplicative ℤ))
  have h0 : (SemidirectProduct.inl (x 0) : N ⋊[φ] Multiplicative ℤ) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have ht1 : (SemidirectProduct.inr t : N ⋊[φ] Multiplicative ℤ) ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hinrt : ∀ m : Multiplicative ℤ, (SemidirectProduct.inr m : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro m
    have e : m = t ^ (Multiplicative.toAdd m) := by
      rw [ht, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl
    rw [e, map_zpow]
    exact zpow_mem ht1 _
  have hxn : ∀ n : ℤ, (SemidirectProduct.inl (x n) : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro n
    induction n using Int.induction_on with
    | zero => exact h0
    | succ k ih =>
      rw [← hφ k, SemidirectProduct.inl_aut]
      exact H.mul_mem (H.mul_mem (hinrt _) ih) (hinrt _)
    | pred k ih =>
      have e : x (-(k : ℤ) - 1) = φ t⁻¹ (x (-(k : ℤ))) := by
        have := hφ (-(k : ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [← this, map_inv]
        simp
      rw [e, SemidirectProduct.inl_aut]
      exact H.mul_mem (H.mul_mem (hinrt _) ih) (hinrt _)
  have hinl : ∀ a : N, (SemidirectProduct.inl a : N ⋊[φ] Multiplicative ℤ) ∈ H := by
    intro a
    have ha : a ∈ Subgroup.closure (Set.range x) := by rw [hx]; trivial
    have : Subgroup.closure (Set.range x) ≤ H.comap SemidirectProduct.inl := by
      rw [Subgroup.closure_le]
      rintro _ ⟨n, rfl⟩
      exact hxn n
    exact this ha
  rw [eq_top_iff]
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact H.mul_mem (hinl _) (hinrt _)

theorem OMA.solution : type_of% @OMA.S_mo_488946.main := x5_gen
