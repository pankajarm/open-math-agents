import OMAStatements.S_mo_177214
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X242w1B

theorem preconn_sub (S : Set C(ℕ × ℝ, Bool)) (hS : IsPreconnected S) : S.Subsingleton := by
  intro f hf g hg
  ext x
  have h := (hS.image (fun h : C(ℕ × ℝ, Bool) => h x)
    (continuous_eval_const x).continuousOn).subsingleton
  exact h ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩

instance tds : TotallyDisconnectedSpace C(ℕ × ℝ, Bool) :=
  ⟨fun S _ hS => preconn_sub S hS⟩

def seqf (n : ℕ) : C(ℕ × ℝ, Bool) :=
  ⟨fun p => decide (p.1 = n), by
    have : Continuous (fun m : ℕ => decide (m = n)) := continuous_of_discreteTopology
    exact this.comp continuous_fst⟩

theorem seqf_tendsto : Tendsto seqf atTop (𝓝 (ContinuousMap.const (ℕ × ℝ) false)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W _ hmaps
  have hfin : (Prod.fst '' K).Finite := (hK.image continuous_fst).finite_of_discrete
  obtain ⟨N, hN⟩ := hfin.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  intro p hp
  have hle : p.1 ≤ N := hN ⟨p, hp, rfl⟩
  have : seqf n p = false := by
    simp only [seqf, ContinuousMap.coe_mk, decide_eq_false_iff_not]
    omega
  rw [this]
  exact hmaps hp

theorem not_open_single : ¬ IsOpen ({ContinuousMap.const (ℕ × ℝ) false} : Set C(ℕ × ℝ, Bool)) := by
  intro h
  have := seqf_tendsto.eventually (h.mem_nhds rfl)
  obtain ⟨n, hn⟩ := this.exists
  have h2 : seqf n (n, 0) = false := by rw [Set.mem_singleton_iff.mp hn]; rfl
  simp [seqf] at h2

theorem res :
    ∀ (U : Set C(ℕ × ℝ, Bool)), IsOpen U → ContinuousMap.const (ℕ × ℝ) false ∈ U →
      ∀ (E : Type) [TopologicalSpace E] [LocallyConnectedSpace E] (chart : U → E),
        ¬ Topology.IsOpenEmbedding chart := by
  intro U hU h0 E _ _ chart hc
  have : LocallyConnectedSpace U := hc.locallyConnectedSpace
  let p : U := ⟨_, h0⟩
  have ho : IsOpen (connectedComponent p) := isOpen_connectedComponent
  rw [connectedComponent_eq_singleton] at ho
  apply not_open_single
  have := hU.isOpenMap_subtype_val _ ho
  simpa [p] using this

end OMA.X242w1B

theorem OMA.solution : type_of% @OMA.S_mo_177214.main := OMA.X242w1B.res
