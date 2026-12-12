import OMAStatements.S_mo_237436
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_237436.main := by
  intro R K G M V _ _ _ _ _ _ _ k I rho tau alpha phi chi i q j p red hi hiq hq hrho hqrho
    hphi hchi hj hjp hp htau hptau hred hredeq
  have hiy : ∀ y : R, i y = y • i 1 := by
    intro y
    rw [← map_smul, smul_eq_mul, mul_one]
  have hredi : ∀ y : R, red (i y) = k y • red (i 1) := by
    intro y
    rw [hiy y, LinearMap.map_smulₛₗ]
  have hker : ∀ m, q m = 0 → ∃ y, red m = k y • red (i 1) := by
    intro m hm
    obtain ⟨y, rfl⟩ := (hiq m).1 hm
    exact ⟨y, hredi y⟩
  have hjx : ∀ x : K, j x = x • j 1 := by
    intro x
    rw [← map_smul, smul_eq_mul, mul_one]
  have hj1 : j 1 ≠ 0 := by
    intro h
    have : j 1 = j 0 := by rw [h, map_zero]
    exact one_ne_zero (hj this)
  obtain ⟨g0, hg0I, hg0⟩ := hchi
  obtain ⟨m1, hm1⟩ := hred (j 1)
  obtain ⟨y, hy⟩ := hker (rho g0 m1 - m1) (by
    rw [map_sub, hqrho, hphi g0 hg0I, one_mul, sub_self])
  rw [map_sub, hredeq, hm1, htau, mul_one, hjx (chi g0)] at hy
  have hy' : (chi g0 - 1) • j 1 = k y • red (i 1) := by rw [sub_smul, one_smul]; exact hy
  clear hy
  have hky : k y ≠ 0 := by
    intro h0
    have : (chi g0 - 1) • j 1 = 0 := by rw [hy', h0, zero_smul]
    rcases smul_eq_zero.1 this with h | h
    · exact hg0 (sub_eq_zero.1 h)
    · exact hj1 h
  set a : K := (k y)⁻¹ * (chi g0 - 1) with ha_def
  have hv : red (i 1) = j a := by
    rw [hjx a, ha_def, mul_smul, hy', smul_smul, inv_mul_cancel₀ hky, one_smul]
  have ha : a ≠ 0 := by
    rw [ha_def]
    exact mul_ne_zero (inv_ne_zero hky) (sub_ne_zero.2 hg0)
  have hredix : ∀ x, red (i x) = j (a * k x) := by
    intro x
    rw [hredi x, hv, ← map_smul, smul_eq_mul, mul_comm]
  have hpj : ∀ x, p (j x) = 0 := fun x => (hjp (j x)).2 ⟨x, rfl⟩
  obtain ⟨m0, hm0⟩ := hq 1
  set b := p (red m0) with hb_def
  have hpred : ∀ m, p (red m) = b * k (q m) := by
    intro m
    obtain ⟨z, hz⟩ := (hiq (m - q m • m0)).1 (by
      rw [map_sub, map_smul, hm0, smul_eq_mul, mul_one, sub_self])
    have : m = i z + q m • m0 := by rw [hz, sub_add_cancel]
    have hqi : q (i z) = 0 := (hiq (i z)).2 ⟨z, rfl⟩
    rw [this, map_add, map_add, LinearMap.map_smulₛₗ, map_smul, hredix, hpj, zero_add,
      smul_eq_mul, map_add, map_smul, hm0, hqi, zero_add, smul_eq_mul, mul_one, mul_comm]
  have hb : b ≠ 0 := by
    intro h0
    obtain ⟨v', hv'⟩ := hp 1
    obtain ⟨m', rfl⟩ := hred v'
    rw [hpred, h0, zero_mul] at hv'
    exact zero_ne_one hv'
  refine ⟨?_, ?_, a, b, ha, hb, hredix, hpred⟩
  · intro g
    have h1 : red (rho g (i 1)) = tau g (red (i 1)) := hredeq g (i 1)
    rw [hrho, mul_one, hredix, hv, htau] at h1
    have h2 := hj h1
    rw [mul_comm] at h2
    exact mul_right_cancel₀ ha h2
  · intro g
    have h1 := hpred (rho g m0)
    rw [hredeq, hptau, hqrho, hm0, mul_one, ← hb_def] at h1
    have : b * k (phi g) = b * 1 := by rw [mul_one]; exact h1.symm
    exact mul_left_cancel₀ hb this
