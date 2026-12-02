import OMAStatements.S_mo_383304
import Mathlib

theorem OMA.mo383304_mem_iff (G : Type) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (a : ℕ → ℕ → G) :
    a ∈ OMA.S_mo_383304.nullSequences G ↔ ∀ k, ∀ᶠ n in Filter.atTop, a n k = 0 := by
  change Filter.Tendsto a Filter.atTop (nhds 0) ↔ _
  rw [tendsto_pi_nhds]
  refine forall_congr' fun k => ?_
  rw [Pi.zero_apply, nhds_discrete, Filter.tendsto_pure]

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hfin : ∀ a : OMA.S_mo_383304.nullSequences G, ∀ k,
      (Function.support fun n => (a : ℕ → ℕ → G) n k).Finite := by
    intro a k
    have h := ((OMA.mo383304_mem_iff G a).mp a.2 k)
    rw [Filter.eventually_atTop] at h
    obtain ⟨N, hN⟩ := h
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    by_contra hc
    exact hn (hN n (not_lt.mp hc))
  refine ⟨{
    toFun := fun a k => Finsupp.ofSupportFinite (fun n => (a : ℕ → ℕ → G) n k) (hfin a k)
    invFun := fun f => ⟨fun n k => f k n, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_ }⟩
  · rw [OMA.mo383304_mem_iff]
    intro k
    rw [Filter.eventually_atTop]
    refine ⟨(f k).support.sup id + 1, fun n hn => ?_⟩
    by_contra hc
    have hmem : n ∈ (f k).support := Finsupp.mem_support_iff.mpr hc
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  · intro a
    rfl
  · intro f
    funext k
    ext n
    rfl
  · intro a b
    funext k
    ext n
    rfl

