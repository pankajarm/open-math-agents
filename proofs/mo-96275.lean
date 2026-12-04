import OMAStatements.S_mo_96275
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hcomm r hrB hrmin
  have hAi : ∀ w, A (i w) = i (B w) := fun w => LinearMap.congr_fun hcomm w
  constructor
  · rintro ⟨_, hmin⟩ s x _ hx0 hAx
    exact hmin s ⟨x, hx0, hAx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv0, hBv⟩ := hrB
      refine ⟨i v, ?_, ?_⟩
      · intro h0
        apply hv0
        apply hi
        rw [h0, map_zero]
      · rw [hAi, hBv, map_smul]
    · rintro s ⟨x, hx0, hAx⟩
      set K := LinearMap.range i with hK
      obtain ⟨y, hy, z, hz, hxyz⟩ := K.exists_add_mem_mem_orthogonal x
      have hAyK : A y ∈ K := by
        obtain ⟨w, rfl⟩ := hy
        rw [hAi]; exact ⟨B w, rfl⟩
      have hAzK : A z ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [← hA u z]
        obtain ⟨w, rfl⟩ := hu
        rw [hAi]
        exact (Submodule.mem_orthogonal K z).mp hz _ ⟨B w, rfl⟩
      have hsplit : A y - s • y = s • z - A z := by
        have : A x = s • x := hAx
        rw [hxyz, map_add, smul_add] at this
        rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
      have hu1 : A y - s • y ∈ K := K.sub_mem hAyK (K.smul_mem s hy)
      have hu2 : A y - s • y ∈ Kᗮ := by
        rw [hsplit]; exact Kᗮ.sub_mem (Kᗮ.smul_mem s hz) hAzK
      have hu0 : A y - s • y = 0 := by
        have := (Submodule.mem_orthogonal K _).mp hu2 _ hu1
        exact inner_self_eq_zero.mp this
      by_cases hz0 : z = 0
      · have hy0 : y ≠ 0 := by
          intro hy0; apply hx0; rw [hxyz, hy0, hz0, add_zero]
        obtain ⟨w, rfl⟩ := hy
        have hw0 : w ≠ 0 := by
          intro hw; apply hy0; rw [hw, map_zero]
        apply hrmin s ⟨w, hw0, ?_⟩
        apply hi
        rw [← hAi, map_smul]
        exact sub_eq_zero.mp hu0
      · have hz2 : s • z - A z = 0 := by rw [← hsplit, hu0]
        exact h s z hz hz0 (sub_eq_zero.mp hz2).symm
