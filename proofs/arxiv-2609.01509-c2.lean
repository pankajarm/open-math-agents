import OMAStatements.S_arxiv_2609_01509_c2
import Mathlib

namespace WH04B

open OMA.S_arxiv_2609_01509_c2 Polynomial

lemma sub1 (a b : Pts 1) : a = b := Subtype.ext (by have := a.2; have := b.2; omega)

lemma tol_top : tolerance gId Set.univ = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have hν : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  refine le_trans ?_ (le_iSup₂_of_le ((r : ℝ) + 1) hν (le_iSup_of_le (Set.subset_univ _) le_rfl))
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma res_zero : residual fSwap gId Enc Set.univ = 0 := by
  unfold OMA.S_arxiv_2609_01509_c2.residual
  refine le_antisymm (iSup₂_le fun x _ => ?_) bot_le
  have : gId (Enc x) = Enc (fSwap x) := sub1 _ _
  rw [this, edist_self]

instance (n : ℕ) : Finite (Pts n) := Finite.of_injective (fun x : Pts n => (⟨x.val, x.2⟩ : Fin n))
  (fun a b h => Subtype.ext (by simpa using congrArg Fin.val h))

lemma block_g : IsAttractingBlock gId Set.univ :=
  ⟨Set.finite_univ.isCompact, by simp⟩

lemma block_f : IsAttractingBlock fSwap (Enc ⁻¹' Set.univ) :=
  ⟨by simp, by simp⟩

lemma cp_g : (inducedH0 gId).charpoly = X - 1 := by
  rw [Matrix.charpoly, Matrix.det_unique]
  simp [inducedH0, gId]

lemma cp_f : (inducedH0 fSwap).charpoly = X ^ 2 - 1 := by
  rw [Matrix.charpoly_fin_two]
  have h00 : inducedH0 fSwap 0 0 = 0 := by simp [inducedH0, fSwap]
  have h11 : inducedH0 fSwap 1 1 = 0 := by simp [inducedH0, fSwap]
  have h01 : inducedH0 fSwap 0 1 = 1 := by simp [inducedH0, fSwap]
  have h10 : inducedH0 fSwap 1 0 = 1 := by simp [inducedH0, fSwap]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, h00, h11, h01, h10]
  simp
  ring

end WH04B

open OMA.S_arxiv_2609_01509_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01509_c2.main := by
  refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
    continuous_of_discreteTopology, ?_, ?_, WH04B.block_g, WH04B.res_zero, WH04B.tol_top,
    WH04B.block_f, WH04B.cp_g, WH04B.cp_f⟩
  · intro z
    exact ⟨⟨0, by omega⟩, WH04B.sub1 _ _⟩
  · intro x
    exact WH04B.sub1 _ _
