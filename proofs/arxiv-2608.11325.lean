import OMAStatements.S_arxiv_2608_11325

open OMA.S_arxiv_2608_11325 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hdd n hsub
  have h_le : ∀ k, LinearMap.range (d k) ≤ Z C d k := by
    intro k
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro y ⟨x, rfl⟩
      show d k (d (k + 1) x) = 0
      have h := LinearMap.congr_fun (hdd k) x
      simpa using h
  have h_comap : ∀ k,
      Module.finrank K ((LinearMap.range (d k)).comap (Z C d k).subtype) = r C d (k + 1) := by
    intro k
    let e : ((LinearMap.range (d k)).comap (Z C d k).subtype) ≃ₗ[K] LinearMap.range (d k) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, h_le k y.2⟩, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h_Z : ∀ k, Module.finrank K (Z C d k) = Module.finrank K (H C d k) + r C d (k + 1) := by
    intro k
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range (d k)).comap (Z C d k).subtype)
    rw [h_comap k] at hq
    exact hq.symm
  have h_deg : ∀ k,
      Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
    intro k
    cases k with
    | zero =>
      have htop : Module.finrank K (Z C d 0) = Module.finrank K (C 0) := by
        show Module.finrank K (⊤ : Submodule K (C 0)) = Module.finrank K (C 0)
        exact finrank_top K (C 0)
      have hz := h_Z 0
      have hr0 : r C d 0 = 0 := rfl
      omega
    | succ k =>
      have hrn := LinearMap.finrank_range_add_finrank_ker (d k)
      have hz : Module.finrank K (LinearMap.ker (d k)) =
          Module.finrank K (H C d (k + 1)) + r C d (k + 1 + 1) := h_Z (k + 1)
      have hrk : r C d (k + 1) = Module.finrank K (LinearMap.range (d k)) := rfl
      omega
  have hr_top : r C d (n + 1) = 0 := by
    show Module.finrank K (LinearMap.range (d n)) = 0
    haveI : Subsingleton (C (n + 1)) := hsub (n + 1) (Nat.lt_succ_self n)
    haveI : Subsingleton (LinearMap.range (d n)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      rcases a with ⟨_, x, rfl⟩
      rcases b with ⟨_, y, rfl⟩
      rw [Subsingleton.elim x y]
    exact Module.finrank_zero_of_subsingleton
  have h_poly :
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
        ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
          (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    have hshift :
        ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k =
          X * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have hr0 : r C d 0 = 0 := rfl
      simp only [hr0, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ]
      simp only [hr_top, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsum_deg :
        ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
          ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
          ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k +
          ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h_deg k]
      push_cast
      ring
    rw [hsum_deg, hshift]
    ring
  refine ⟨h_deg, h_poly, ?_⟩
  have hev := congrArg (Polynomial.eval (-1 : ℤ)) h_poly
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at hev
  linarith
