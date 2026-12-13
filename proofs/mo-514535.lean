import OMAStatements.S_mo_514535
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Countable.Basic

open Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

def mo514535_code (f : ℕ → Bool) (m : ℕ) : ℕ := Encodable.encode ((List.range m).map f)

lemma mo514535_code_eq {f g : ℕ → Bool} {m m' : ℕ}
    (h : mo514535_code f m = mo514535_code g m') : m = m' ∧ ∀ i < m, f i = g i := by
  have hl : (List.range m).map f = (List.range m').map g := Encodable.encode_injective h
  have hlen : m = m' := by
    have := congrArg List.length hl
    simpa using this
  subst hlen
  exact ⟨rfl, fun i hi => List.map_inj_left.mp hl i (List.mem_range.mpr hi)⟩

lemma mo514535_inter_finite {f g : ℕ → Bool} (hfg : f ≠ g) :
    (Set.range (mo514535_code f) ∩ Set.range (mo514535_code g)).Finite := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
  refine ((Set.finite_Iic i).image (mo514535_code f)).subset ?_
  rintro x ⟨⟨m, rfl⟩, ⟨m', hm'⟩⟩
  refine ⟨m, ?_, rfl⟩
  obtain ⟨_, hall⟩ := mo514535_code_eq hm'.symm
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hi (hall i hlt)

lemma mo514535_code_inj (f : ℕ → Bool) : Function.Injective (mo514535_code f) :=
  fun _ _ h => (mo514535_code_eq h).1

open scoped Classical in
def mo514535_chi (f : ℕ → Bool) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun x => if x ∈ Set.range (mo514535_code f) then (1:ℝ) else 0) 1
    (by intro x y; split_ifs <;> simp)

open scoped Classical in
lemma mo514535_chi_apply (f : ℕ → Bool) (x : ℕ) :
    mo514535_chi f x = if x ∈ Set.range (mo514535_code f) then (1:ℝ) else 0 := rfl

lemma mo514535_sum_apply {ι : Type} (F : Finset ι) (u : ι → (ℕ →ᵇ ℝ)) (x : ℕ) :
    (∑ f ∈ F, u f) x = ∑ f ∈ F, u f x :=
  map_sum (BoundedContinuousFunction.evalCLM ℝ x) u F

lemma mo514535_finite (T : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ))
    (hT : ∀ u : ℕ →ᵇ ℝ, Tendsto u atTop (𝓝 0) → T u = 0) (n k : ℕ) :
    {f : ℕ → Bool | 1 / ((k:ℝ) + 1) ≤ T (mo514535_chi f) n}.Finite := by
  classical
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (⌈((k:ℝ) + 1) * ‖T‖⌉₊ + 1)
  set g : ℕ →ᵇ ℝ := ∑ f ∈ F, mo514535_chi f with hg
  have hgx : ∀ x, g x = ∑ f ∈ F, mo514535_chi f x := fun x => mo514535_sum_apply F _ x
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    rw [hgx]
    apply Finset.sum_nonneg
    intro f _
    rw [mo514535_chi_apply]
    split_ifs <;> norm_num
  let h : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfDiscrete (fun x => min (g x) 1) 1 (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have h1 := hg0 x
      have h2 := hg0 y
      have h3 := min_le_right (g x) 1
      have h4 := le_min h2 zero_le_one
      have h5 := min_le_right (g y) 1
      have h6 := le_min h1 zero_le_one
      constructor <;> linarith)
  have hh : ∀ x, h x = min (g x) 1 := fun x => rfl
  have hhn : ‖h‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro x
    rw [hh, Real.norm_eq_abs, abs_le]
    constructor
    · have := le_min (hg0 x) zero_le_one
      linarith
    · exact min_le_right _ _
  have hfin : {x : ℕ | 1 < g x}.Finite := by
    have hsub : {x : ℕ | 1 < g x} ⊆ ⋃ f ∈ F, ⋃ f' ∈ F.erase f,
        (Set.range (mo514535_code f) ∩ Set.range (mo514535_code f')) := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      rw [hgx] at hx
      simp only [mo514535_chi_apply] at hx
      rw [Finset.sum_boole] at hx
      have hx' : 1 < (F.filter (fun f => x ∈ Set.range (mo514535_code f))).card := by
        exact_mod_cast hx
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hx'
      rw [Finset.mem_filter] at ha hb
      exact Set.mem_iUnion₂.mpr ⟨a, ha.1, Set.mem_iUnion₂.mpr
        ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hab, hb.1⟩, ⟨ha.2, hb.2⟩⟩⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion F.finite_toSet fun f _ => ?_
    refine Set.Finite.biUnion (F.erase f).finite_toSet fun f' hf' => ?_
    exact mo514535_inter_finite (Finset.ne_of_mem_erase hf').symm
  have htend : Tendsto (g - h) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    rw [EventuallyEq, ← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [Set.mem_setOf_eq, not_lt] at hx
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hh, min_eq_left hx, sub_self]
  have hTgh : T g = T h := by
    have := hT _ htend
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hlow : ((⌈((k:ℝ) + 1) * ‖T‖⌉₊ + 1 : ℕ) : ℝ) * (1 / ((k:ℝ) + 1)) ≤ T g n := by
    rw [hg, map_sum, mo514535_sum_apply]
    calc ((⌈((k:ℝ) + 1) * ‖T‖⌉₊ + 1 : ℕ) : ℝ) * (1 / ((k:ℝ) + 1))
        = ∑ f ∈ F, (1 / ((k:ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ f ∈ F, T (mo514535_chi f) n := Finset.sum_le_sum fun f hf => hFsub hf
  have hup : T h n ≤ ‖T‖ := by
    calc T h n ≤ ‖T h n‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖T h‖ := BoundedContinuousFunction.norm_coe_le_norm _ _
      _ ≤ ‖T‖ * ‖h‖ := T.le_opNorm h
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hhn (ContinuousLinearMap.opNorm_nonneg T)
      _ = ‖T‖ := mul_one _
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hmbig : ‖T‖ < ((⌈((k:ℝ) + 1) * ‖T‖⌉₊ + 1 : ℕ) : ℝ) * (1 / ((k:ℝ) + 1)) := by
    rw [mul_one_div, lt_div_iff₀ hk]
    have := Nat.le_ceil (((k:ℝ) + 1) * ‖T‖)
    push_cast
    nlinarith
  rw [hTgh] at hlow
  linarith

lemma mo514535_not_countable : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hs (fun n => !(s n n))
  have := congrFun hn n
  cases hsn : s n n <;> simp [hsn] at this

end

theorem OMA.solution : type_of% @OMA.S_mo_514535.main := by
  rintro ⟨P, hP0, hPid⟩
  let Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := ContinuousLinearMap.id ℝ _ - P
  have hQ : ∀ u : ℕ →ᵇ ℝ, Tendsto u atTop (𝓝 0) → Q u = 0 := by
    intro u hu
    show u - P u = 0
    rw [hPid u hu, sub_self]
  have hQ' : ∀ u : ℕ →ᵇ ℝ, Tendsto u atTop (𝓝 0) → (-Q) u = 0 := by
    intro u hu
    rw [ContinuousLinearMap.neg_apply, hQ u hu, neg_zero]
  set S : Set (ℕ → Bool) := ⋃ (n : ℕ) (k : ℕ),
    ({f | 1 / ((k:ℝ) + 1) ≤ Q (mo514535_chi f) n} ∪
      {f | 1 / ((k:ℝ) + 1) ≤ (-Q) (mo514535_chi f) n}) with hS
  have hSc : S.Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun k => ?_
    exact ((mo514535_finite Q hQ n k).union (mo514535_finite (-Q) hQ' n k)).countable
  have hne : ∃ f, f ∉ S := by
    by_contra hall
    push_neg at hall
    apply mo514535_not_countable
    have : S = Set.univ := Set.eq_univ_of_forall hall
    rw [this] at hSc
    exact Set.countable_univ_iff.mp hSc
  obtain ⟨f, hf⟩ := hne
  have hQf : Q (mo514535_chi f) = 0 := by
    ext n
    by_contra hn
    apply hf
    rw [hS, Set.mem_iUnion]
    refine ⟨n, ?_⟩
    rw [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
      refine ⟨k, Or.inr ?_⟩
      show 1 / ((k:ℝ) + 1) ≤ ((-Q) (mo514535_chi f)) n
      rw [ContinuousLinearMap.neg_apply, BoundedContinuousFunction.neg_apply]
      exact hk.le
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, Or.inl hk.le⟩
  have hPf : P (mo514535_chi f) = mo514535_chi f := by
    have : mo514535_chi f - P (mo514535_chi f) = 0 := hQf
    exact (sub_eq_zero.mp this).symm
  have ht := hP0 (mo514535_chi f)
  rw [hPf] at ht
  have hinf : (Set.range (mo514535_code f)).Infinite :=
    Set.infinite_range_of_injective (mo514535_code_inj f)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1/2) (by norm_num)
  obtain ⟨x, hx, hNx⟩ := hinf.exists_gt N
  have := hN x hNx.le
  rw [mo514535_chi_apply, if_pos hx, Real.dist_eq] at this
  norm_num at this
