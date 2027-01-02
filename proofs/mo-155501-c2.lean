import OMAStatements.S_mo_155501_c2
open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_155501_c2.main := by
  intro A B _ _ _ f J K e he hK
  intro L D
  have hL : L ≤ span {e} := hK ▸ Ideal.map_mono (show J ⊓ K ≤ K from inf_le_right)
  have hJ : L ≤ J.map f := Ideal.map_mono inf_le_left
  have div (x : B) : x ∈ D ↔ e * x ∈ L := by
    rw [mul_comm e x]
    exact Ideal.mem_colon_span_singleton
  have fac : span {e} * D = L := by
    refine le_antisymm (span_singleton_mul_le_iff.mpr fun x hx => (div x).mp hx) ?_
    intro x hx
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp (hL hx)
    exact mem_span_singleton_mul.mpr ⟨y, (div y).mpr hx, rfl⟩
  have keep : J.map f ≤ D := by
    have h : K.map f * J.map f ≤ L := by
      rw [← Ideal.map_mul, mul_comm]
      exact Ideal.map_mono Ideal.mul_le_inf
    rw [hK, span_singleton_mul_le_iff] at h
    exact fun x hx => (div x).mpr (h x hx)
  refine ⟨fac, ?_, keep, ?_⟩
  · intro I hI
    ext x
    rw [div, ← hI, mem_span_singleton_mul]
    exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨y,hy,h⟩ => mul_left_cancel₀ he h ▸ hy⟩
  · intro P hp
    have base : D ≤ P → J ≤ P.comap f := fun h => map_le_iff_le_comap.mp (keep.trans h)
    refine ⟨base, fun hKp => ⟨base, ?_⟩⟩
    intro hj x hx
    have heP : e ∉ P := by
      intro hex
      apply hKp
      rw [← map_le_iff_le_comap, hK, span_singleton_le_iff_mem]
      exact hex
    exact (hp.mem_or_mem ((map_le_iff_le_comap.mpr hj) (hJ ((div x).mp hx)))).resolve_left heP
