import OMAStatements.S_mo_473507
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198w7B

open OMA.S_mo_473507

theorem solB : type_of% @OMA.S_mo_473507.main := by
  intro M M' C C' P P' _ _ _ _ _ _ u v w u' v' w' m c p
    e1 e2 e3 e1' e2' e3' s1 s2 s3 n hm hmn hc hcn
  have inj : ∀ k, k < n → Function.Injective (p k) := by
    intro k hk
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : m k (w k x) = 1 := by rw [s3, hx, map_one]
    have h2 : w k x = 1 := (hm k hk).1 (by rw [h1, map_one])
    obtain ⟨y, rfl⟩ := ((e2 k) x).1 h2
    have h3 : v' k (c (k + 1) y) = 1 := by rw [← s2]; exact hx
    obtain ⟨z, hz⟩ := ((e1' k) _).1 h3
    have hmsurj : Function.Surjective (m (k + 1)) := by
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · exact (hm _ h).2
      · have : k + 1 = n := by omega
        rw [this]; exact hmn
    obtain ⟨z0, rfl⟩ := hmsurj z
    have h4 : c (k + 1) (u (k + 1) z0) = c (k + 1) y := by rw [s1, hz]
    have h5 := (hc (k + 1) (by omega)).1 h4
    rw [← h5]
    exact ((e1 k) _).2 ⟨z0, rfl⟩
  have surj : ∀ k, k ≤ n → Function.Surjective (p k) := by
    intro k hk x'
    have hmk : Function.Surjective (m k) := by
      rcases Nat.lt_or_ge k n with h | h
      · exact (hm _ h).2
      · have : k = n := by omega
        rw [this]; exact hmn
    obtain ⟨a, ha⟩ := hmk (w' k x')
    have h1 : c k (u k a) = 1 := by
      rw [s1, ha]; exact ((e3' k) _).2 ⟨x', rfl⟩
    have h2 : u k a = 1 := (hc k hk).1 (by rw [h1, map_one])
    obtain ⟨x, rfl⟩ := ((e3 k) a).1 h2
    have h3 : w' k ((p k x)⁻¹ * x') = 1 := by
      rw [map_mul, map_inv, ← s3, ha, inv_mul_cancel]
    obtain ⟨y', hy'⟩ := ((e2' k) _).1 h3
    have hcs : Function.Surjective (c (k + 1)) := by
      rcases Nat.lt_or_ge k n with h | h
      · exact (hc _ (by omega)).2
      · have : k = n := by omega
        rw [this]; exact hcn
    obtain ⟨y, rfl⟩ := hcs y'
    refine ⟨x * v k y, ?_⟩
    rw [map_mul, s2, hy', mul_inv_cancel_left]
  exact ⟨fun k hk => ⟨inj k hk, surj k hk.le⟩, surj n le_rfl⟩

end OMA.X198w7B

theorem OMA.solution : type_of% @OMA.S_mo_473507.main := OMA.X198w7B.solB
