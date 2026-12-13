import OMAStatements.S_mo_495083
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217_deg_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (v : V) : H.degree (φ v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun u _ => φ u) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact φ.map_adj_iff.mpr hu
  · intro a _ b _ hab
    exact φ.injective hab
  · intro w hw
    obtain ⟨u, rfl⟩ := φ.surjective w
    refine ⟨u, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact φ.map_adj_iff.mp hw

theorem OMA.solution : type_of% @OMA.S_mo_495083.main := by
  intro V W _ _ _ _ G H _ _ φ
  have hd := OMA.x217_deg_iso G H φ
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro d
    constructor
    · intro h w
      obtain ⟨v, rfl⟩ := φ.surjective w
      rw [hd]; exact h v
    · intro h v
      rw [← hd]; exact h (φ v)
  · exact (SimpleGraph.Iso.card_edgeFinset_eq φ).symm
  · have : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map φ := by
      have h := congrArg Finset.val (Finset.map_univ_equiv φ.toEquiv)
      rw [Finset.map_val] at h
      exact h.symm
    rw [this, Multiset.map_map]
    congr 1
    funext v
    exact hd v
