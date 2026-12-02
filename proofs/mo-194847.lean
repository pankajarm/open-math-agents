import OMAStatements.S_mo_194847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  intro 𝕜 E ι _ _ _ _ c A v hv hc i j hij z hz
  classical
  obtain ⟨h1, h2, h3⟩ := hv
  set a := inner 𝕜 (v i) (v j) with ha
  have hna : ‖a‖ = c := h2 i j hij
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hna; linarith
  let u : ι → 𝕜 := fun k => if k = j then z / a else 1
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    by_cases hk : k = j
    · simp only [u, hk, if_true, norm_div, hz, hna]
      exact div_self hc.ne'
    · simp [u, hk]
  have hL : ∀ k (y : E), ‖inner 𝕜 (u k • v k) y‖ = ‖inner 𝕜 (v k) y‖ := by
    intro k y
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu k, one_mul]
  have hR : ∀ k (y : E), ‖inner 𝕜 y (u k • v k)‖ = ‖inner 𝕜 y (v k)‖ := by
    intro k y
    rw [inner_smul_right, norm_mul, hu k, one_mul]
  refine ⟨u, hu, fun k hk => by simp [u, hk], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    rw [norm_smul, hu k, h1 k, one_mul]
  · intro k l hkl
    rw [hL, hR]
    exact h2 k l hkl
  · intro x
    rw [← h3 x]
    exact Finset.sum_congr rfl (fun k _ => by rw [hL])
  · have hui : u i = 1 := by simp [u, hij]
    have huj : u j = z / a := by simp [u]
    rw [hui, one_smul, huj, inner_smul_right, ← ha]
    field_simp
