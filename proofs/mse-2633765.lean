import OMAStatements.S_mse_2633765
import Mathlib

open Set Topology

namespace OMA_H_O

theorem sub {M : Type*} [MetricSpace M] {S : Set M} (hS : IsPreconnected S) (hc : S.Countable)
    {a b : M} (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  by_contra hne
  have hf : Continuous (fun x => dist a x) := by fun_prop
  have h1 : IsPreconnected ((fun x => dist a x) '' S) := hS.image _ hf.continuousOn
  have h2 : ((fun x => dist a x) '' S).Countable := hc.image _
  have h3 : Icc (dist a a) (dist a b) ⊆ (fun x => dist a x) '' S :=
    h1.Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have h4 := (h2.mono h3).measure_zero MeasureTheory.volume
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, dist_self, sub_zero] at h4
  exact absurd (dist_pos.2 hne) (not_lt.2 h4)

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mse_2633765.main := by
  intro B M P ι _ _ _ X _ F hinj heval c hd
  constructor
  · intro h
    refine ⟨inferInstance, fun i p => ⟨{p}, by simp [nhds_discrete], ?_⟩⟩
    exact (Set.countable_singleton p).image _
  · rintro ⟨hl, h⟩
    have key : ∀ (i : ι) (x : X i), IsLocallyConstant (fun q => F q (c i x)) := by
      intro i x
      rw [IsLocallyConstant.iff_eventually_eq]
      intro p
      obtain ⟨U, hU, hUc⟩ := h i p
      obtain ⟨V, ⟨hVo, hpV, hVc⟩, hVU⟩ :=
        (LocallyConnectedSpace.open_connected_basis p).mem_iff.1 hU
      filter_upwards [hVo.mem_nhds hpV] with q hq
      have hc2 : ((fun q => F q (c i x)) '' V).Countable := by
        refine (hUc.image (fun g : C(X i, M) => g x)).mono ?_
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨_, ⟨r, hVU hr, rfl⟩, rfl⟩
      exact OMA_H_O.sub (hVc.isPreconnected.image _ (heval (c i x)).continuousOn) hc2
        ⟨q, hq, rfl⟩ ⟨p, hpV, rfl⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro p
    have : connectedComponent p = {p} := by
      ext q
      simp only [mem_singleton_iff]
      refine ⟨fun hq => hinj ?_, fun hq => hq ▸ mem_connectedComponent⟩
      apply DFunLike.coe_injective
      refine Continuous.ext_on hd (F q).continuous (F p).continuous ?_
      intro b hb
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hb
      exact (key i x).apply_eq_of_isPreconnected isPreconnected_connectedComponent hq
        mem_connectedComponent
    rw [← this]
    exact isOpen_connectedComponent
