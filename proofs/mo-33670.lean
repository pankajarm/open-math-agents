import OMAStatements.S_mo_33670
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X242w2A

theorem part1 (f : ℂ → ℂ) (S : Set ℂ) (hf : MeromorphicOn f S) (K : Set ℂ) (hK : K ⊆ S)
    (hc : IsCompact K) : OMA.S_mo_33670.Admissible f K := by
  refine ⟨hf.mono_set hK, ?_⟩
  refine (Function.locallyFinsuppWithin.finiteSupport (MeromorphicOn.divisor f K) hc).subset ?_
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  simp only [Function.mem_support]
  exact hz.ne

theorem sin_mero : MeromorphicOn (Complex.sin)⁻¹ Set.univ :=
  fun x _ => (Complex.analyticAt_sin (x := x)).meromorphicAt.inv

theorem sin_order_pos (k : ℤ) : 0 < meromorphicOrderAt Complex.sin ((k : ℂ) * Real.pi) := by
  have ha : AnalyticAt ℂ Complex.sin ((k : ℂ) * Real.pi) := Complex.analyticAt_sin
  rw [← tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt]
  have h0 : Complex.sin ((k : ℂ) * Real.pi) = 0 := Complex.sin_int_mul_pi k
  have := ha.continuousAt.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem sin_order_ne_top (k : ℤ) : meromorphicOrderAt Complex.sin ((k : ℂ) * Real.pi) ≠ ⊤ := by
  have hm : MeromorphicOn Complex.sin Set.univ :=
    fun x _ => (Complex.analyticAt_sin (x := x)).meromorphicAt
  refine hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (x := ((Real.pi / 2 : ℝ) : ℂ)) (Set.mem_univ _) (Set.mem_univ _) ?_
  have ha : AnalyticAt ℂ Complex.sin ((Real.pi / 2 : ℝ) : ℂ) := Complex.analyticAt_sin
  rw [ha.meromorphicOrderAt_eq]
  have : analyticOrderAt Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [ha.analyticOrderAt_eq_zero]
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  rw [this]
  simp

theorem part2 : ¬ OMA.S_mo_33670.Admissible (Complex.sin)⁻¹ Set.univ := by
  rintro ⟨_, hfin⟩
  apply Set.infinite_range_of_injective (f := fun k : ℤ => (k : ℂ) * Real.pi) ?_
  · refine hfin.subset ?_
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [MeromorphicOn.divisor_apply sin_mero (Set.mem_univ _), meromorphicOrderAt_inv]
    have h1 := sin_order_pos k
    have h2 := sin_order_ne_top k
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h2
    rw [← hn] at h1 ⊢
    have : (0 : ℤ) < n := by exact_mod_cast h1
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.untop₀_coe]
    omega
  · intro a b hab
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have := mul_right_cancel₀ hpi hab
    exact_mod_cast this

theorem part3 (c : ℂ) : OMA.S_mo_33670.Admissible (fun _ => c) Set.univ ∧
      OMA.S_mo_33670.Window c = {c} ∧ ¬ IsOpen (OMA.S_mo_33670.Window c) := by
  classical
  have hw : OMA.S_mo_33670.Window c = {c} := by
    ext d
    simp only [OMA.S_mo_33670.Window, Set.mem_setOf_eq, Set.mem_singleton_iff,
      meromorphicOrderAt_const]
    constructor
    · rintro ⟨h1, -⟩
      by_contra hne
      rw [if_neg (sub_ne_zero.2 hne)] at h1
      exact lt_irrefl _ h1
    · rintro rfl
      simp
  refine ⟨⟨fun x _ => MeromorphicAt.const c x, ?_⟩, hw, ?_⟩
  · simp [MeromorphicOn.divisor_const]
  · rw [hw]
    exact not_isOpen_singleton c

end OMA.X242w2A

theorem OMA.solution : type_of% @OMA.S_mo_33670.main :=
  ⟨fun f S hf K hK hc => OMA.X242w2A.part1 f S hf K hK hc,
    ⟨OMA.X242w2A.sin_mero, OMA.X242w2A.part2⟩, OMA.X242w2A.part3⟩
