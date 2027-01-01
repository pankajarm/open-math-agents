import OMAStatements.S_oeis_a081314_c2
import Mathlib.Data.List.Permutation

open OMA.S_oeis_a081314_c2

private def symmetries (g : Gram) (n : Nat) :=
  let w := List.range n
  w.permutations'.filter (fun v => matrix g v == matrix g w)

private theorem complete (g : Gram) (n k : Nat)
    (h : (symmetries g n).length = k) : order g n k := by
  refine ⟨symmetries g n,?_,h,?_⟩
  · dsimp only [symmetries]
    apply List.Nodup.filter
    exact (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ List.nodup_range)
  · intro w
    unfold symmetries
    simp only [List.mem_filter,List.mem_permutations',beq_iff_eq]

private theorem four : (symmetries tetra 4).length = 24 := by
  decide +kernel

private theorem five : (symmetries bipyramid 5).length = 12 := by
  decide +kernel

private theorem six : (symmetries octa 6).length = 48 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a081314_c2.main := by
  refine ⟨complete _ _ _ four,complete _ _ _ five,complete _ _ _ six⟩
