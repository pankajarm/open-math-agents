import OMAStatements.S_mo_509860_c2
import Mathlib

open OMA.S_mo_509860_c2

namespace Unknot0W3b

theorem subsingleton_of (N : Type) [TopologicalSpace N] [ConnectedSpace N]
    [ChartedSpace (Rn 0) N] : Subsingleton N := by
  have hd : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro p
    let e := chartAt (Rn 0) p
    have hs : e.source = {p} := by
      ext q
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hq
        exact e.injOn hq (mem_chart_source (Rn 0) p) (Subsingleton.elim _ _)
      · rintro rfl
        exact mem_chart_source (Rn 0) q
    rw [← hs]
    exact e.open_source
  constructor
  intro a b
  exact (isPreconnected_univ (α := N)).subsingleton (Set.mem_univ a) (Set.mem_univ b)

end Unknot0W3b

theorem OMA.solution : type_of% @OMA.S_mo_509860_c2.main := by
  intro N _ _ _ m f g
  have hsub := Unknot0W3b.subsingleton_of N
  refine ⟨hsub, ?_⟩
  by_cases hN : Nonempty N
  · obtain ⟨p0⟩ := hN
    let v : Rn m := g p0 - f p0
    refine ⟨fun z => z.2 + z.1 • v, fun z => z.2 - z.1 • v, by fun_prop, by fun_prop, ?_, ?_, ?_⟩
    · intro t x; constructor <;> simp
    · intro x; simp
    · intro p
      rw [Subsingleton.elim p p0]
      simp [v]
  · refine ⟨fun z => z.2, fun z => z.2, by fun_prop, by fun_prop, ?_, ?_, ?_⟩
    · intro t x; simp
    · intro x; rfl
    · intro p; exact absurd ⟨p⟩ hN
