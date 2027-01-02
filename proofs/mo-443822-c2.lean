import OMAStatements.S_mo_443822_c2
open OMA.S_mo_443822_c2

theorem OMA.solution : type_of% @OMA.S_mo_443822_c2.main := by
  intro G H X Y _ _ _ _ φ f he
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g x h
    rw [he, mul_smul, inv_smul_smul]
  · intro ht x g hg hk
    exact ht (f x) x x 1 1 (one_smul _ _) (one_smul _ _) g 1 hg
      (by rw [hk, mul_one]) (one_smul _ _) (by rw [map_one, mul_one])
  · intro hf y x x' h h' _ _ g k hg hφg hk hφk
    have e : φ g = φ k := mul_left_cancel (hφg.trans hφk.symm)
    have hfix : (k⁻¹ * g) • x = x := by
      rw [mul_smul, hg, ← hk, inv_smul_smul]
    have hker : φ (k⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
    exact (inv_mul_eq_one.mp (hf x _ hfix hker)).symm
  · intro x J Z _ _ z u v h hcomp hu hv g hg hφ
    obtain ⟨hfix, eq⟩ := hcomp g hg
    apply hu g hg
    apply hv _ hfix
    have ht : v (u g) * h = 1 * h := by rw [← eq, hφ, mul_one, one_mul]
    exact mul_right_cancel ht
  · intro x hx
    constructor
    · intro h g k hEq
      have hker : φ (g⁻¹ * k) = 1 := by rw [map_mul, map_inv, hEq, inv_mul_cancel]
      exact inv_mul_eq_one.mp (h _ (hx _) hker)
    · intro h g _ hφ
      exact h (hφ.trans (map_one φ).symm)
