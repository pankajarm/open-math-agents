import OMAStatements.S_mo_374196
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_374196

theorem open_notin {X : Type} [TopologicalSpace X] (a : X → ℝ × ℝ) (b : X → PlanarCurve)
    (ha : Continuous a) (hb : Continuous b) : IsOpen {q | a q ∉ Set.range (b q)} := by
  have hK : IsClosed {r : X × unitInterval | b r.1 r.2 = a r.1} := by
    apply isClosed_eq
    · exact continuous_eval.comp ((hb.comp continuous_fst).prodMk continuous_snd)
    · exact ha.comp continuous_fst
  have hC : IsClosed (Prod.fst '' {r : X × unitInterval | b r.1 r.2 = a r.1}) :=
    isClosedMap_fst_of_compactSpace _ hK
  have he : {q | a q ∉ Set.range (b q)} = (Prod.fst '' {r : X × unitInterval | b r.1 r.2 = a r.1})ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_compl_iff, Set.mem_image,
      Prod.exists, exists_and_right, exists_eq_right, not_exists]
  rw [he]
  exact hC.isOpen_compl

theorem sol_aux : IsOpen entangledPairs ∧
      Equivalence (fun p q : entangledPairs => JoinedIn entangledPairs p.1 q.1) := by
  refine ⟨?_, ⟨fun p => JoinedIn.refl p.2, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  have e0 : Continuous fun f : PlanarCurve => f 0 := continuous_eval_const 0
  have e1 : Continuous fun f : PlanarCurve => f 1 := continuous_eval_const 1
  refine IsOpen.inter (open_notin _ _ (e0.comp continuous_fst) continuous_snd)
    (IsOpen.inter (open_notin _ _ (e1.comp continuous_fst) continuous_snd)
    (IsOpen.inter (open_notin _ _ (e0.comp continuous_snd) continuous_fst)
      (open_notin _ _ (e1.comp continuous_snd) continuous_fst)))

end OMA.S_mo_374196

theorem OMA.solution : type_of% @OMA.S_mo_374196.main :=
  OMA.S_mo_374196.sol_aux
