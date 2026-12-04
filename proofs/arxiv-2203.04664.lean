import OMAStatements.S_arxiv_2203_04664
import Mathlib

namespace OMA.W238

open SimpleGraph

lemma mainStep {V : Type} [Fintype V] (G : SimpleGraph V) (hT : G.IsTree)
    (p : V → EuclideanSpace ℝ (Fin 2))
    (greedy : ∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) (t : V) :
    ∀ n : ℕ, ∀ x : V,
      (Finset.univ.filter (fun w => dist (p w) (p t) < dist (p x) (p t))).card = n →
      ∀ (y : V) (h : G.Adj x y) (r : G.Walk y t), (Walk.cons h r).IsPath →
        dist (p y) (p t) < dist (p x) (p t) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x hn y h r hP
  by_contra hcon
  rw [not_lt] at hcon
  have hxt : x ≠ t := by
    rintro rfl
    have := (Walk.isPath_iff_nil.mp hP)
    simp at this
  obtain ⟨z, hz, hzd⟩ := greedy x t hxt
  have hzy : z ≠ y := by
    rintro rfl
    linarith
  have hzP : z ∉ (Walk.cons h r).support := by
    intro hm
    have h2 : ((Walk.cons h r).takeUntil z hm).IsPath := hP.takeUntil hm
    have h1 : (Walk.cons hz Walk.nil : G.Walk x z).IsPath := by
      apply Walk.IsPath.cons Walk.IsPath.nil
      simp [hz.ne]
    have heq := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, h1⟩ ⟨_, h2⟩)
    simp only at heq
    have hs := Walk.take_spec (Walk.cons h r) hm
    rw [← heq] at hs
    have := congrArg (fun w => w.getVert 1) hs
    simp at this
    exact hzy this
  have hP' : (Walk.cons hz.symm (Walk.cons h r)).IsPath := hP.cons hzP
  have hlt : (Finset.univ.filter (fun w => dist (p w) (p t) < dist (p z) (p t))).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨z, ?_, ?_⟩
      · simp [hzd]
      · simp
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      linarith
  have := IH _ hlt z rfl x hz.symm (Walk.cons h r) hP'
  linarith

theorem aux : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → ∀ p : V → EuclideanSpace ℝ (Fin 2),
      ((∀ s t, s ≠ t → ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)) ↔
      (∀ u v t, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u t →
        dist (p t) (p u) < dist (p t) (p v))) := by
  intro V _ G hT p
  classical
  constructor
  · intro greedy u v t huv hreach
    obtain ⟨w⟩ := hreach
    let r' := w.bypass
    have hr' : r'.IsPath := Walk.bypass_isPath _
    have hbr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
    have hv : v ∉ r'.support := by
      intro hm
      exact hbr ⟨r'.takeUntil v hm⟩
    let r : G.Walk u t := r'.mapLe (deleteEdges_le _)
    have hr : r.IsPath := hr'.mapLe _
    have hv' : v ∉ r.support := by
      simp only [r, Walk.support_mapLe_eq_support]
      exact hv
    have hP : (Walk.cons huv.symm r).IsPath := hr.cons hv'
    have := mainStep G hT p greedy t _ v rfl u huv.symm r hP
    rw [dist_comm (p t), dist_comm (p t)]
    exact this
  · intro H s t hst
    obtain ⟨q⟩ := hT.connected.preconnected s t
    let P := q.bypass
    have hP : P.IsPath := Walk.bypass_isPath _
    cases hc : P with
    | nil => exact absurd rfl hst
    | @cons _ u _ h r =>
      rw [hc, Walk.cons_isPath_iff] at hP
      refine ⟨u, h, ?_⟩
      have hs : s(s, u) ∉ r.edges := fun he => hP.2 (Walk.fst_mem_support_of_mem_edges r he)
      have hreach : (G.deleteEdges {s(u, s)}).Reachable u t := by
        refine ⟨r.toDeleteEdge s(u, s) ?_⟩
        rwa [Sym2.eq_swap]
      have := H u s t h.symm hreach
      rw [dist_comm (p u), dist_comm (p s)]
      exact this

end OMA.W238

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_04664.main := OMA.W238.aux
