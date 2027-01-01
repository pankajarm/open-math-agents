import OMAStatements.S_arxiv_2109_09042_c2
import Mathlib

namespace MeasureDilation

open Set Filter Topology OMA.S_arxiv_2109_09042_c2

variable {𝕜 Ω X : Type} [RCLike 𝕜] [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- countably additive set functions, `0` off the measurable sets and on the sets in `N` -/
structure Good (N : Set Ω → Prop) (φ : Set Ω → X) : Prop where
  nm : ∀ A, ¬ MeasurableSet A → φ A = 0
  nul : ∀ A, N A → φ A = 0
  add : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → φ (A ∪ B) = φ A + φ B
  cont : ∀ R : ℕ → Set Ω, (∀ n, MeasurableSet (R n)) → Antitone R → ⋂ n, R n = ∅ → Tendsto (fun n => φ (R n)) atTop (𝓝 0)

variable {N : Set Ω → Prop} {φ : Set Ω → X}

lemma Good.diff (h : Good N φ) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    φ A = φ B + φ (A \ B) := by
  rw [← h.add B (A \ B) hB (hA.diff hB) disjoint_sdiff_right, union_diff_cancel hBA]

/-- disjoint sets have small values -/
lemma Good.disj (h : Good N φ) {D : ℕ → Set Ω} (hD : ∀ n, MeasurableSet (D n)) (hdis : Pairwise (Function.onFun Disjoint D)) :
    Tendsto (fun n => φ (D n)) atTop (𝓝 0) := by
  let R : ℕ → Set Ω := fun n => ⋃ k, D (n + k)
  have hR : ∀ n, MeasurableSet (R n) := fun n => MeasurableSet.iUnion fun k => hD _
  have hanti : Antitone R := by
    intro a b hab x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨b - a + k, by rw [show a + (b - a + k) = b + k by omega]; exact hk⟩
  have hemp : ⋂ n, R n = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hx 0)
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hx (0 + k + 1))
    exact disjoint_left.1 (hdis (show 0 + k ≠ 0 + k + 1 + l by omega)) hk hl
  have h1 := h.cont R hR hanti hemp
  have h2 := h1.sub (h1.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at h2
  refine h2.congr fun n => ?_
  have e : R n = D n ∪ R (n + 1) := by
    ext x
    simp only [R, mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact Or.inl hk
      | succ k => exact Or.inr ⟨k, by rw [show n + 1 + k = n + (k + 1) by omega]; exact hk⟩
    · rintro (hk | ⟨k, hk⟩)
      · exact ⟨0, hk⟩
      · exact ⟨k + 1, by rw [show n + (k + 1) = n + 1 + k by omega]; exact hk⟩
  have hdj : Disjoint (D n) (R (n + 1)) := by
    rw [disjoint_iUnion_right]
    exact fun k => hdis (by omega)
  simp only [Function.comp]
  rw [e, h.add _ _ (hD n) (hR _) hdj, add_sub_cancel_right]

/-- disjointness of differences of a decreasing sequence -/
lemma diff_disjoint {R D : ℕ → Set Ω} (hR : ∀ n, R (n + 1) ⊆ R n) (hD : ∀ n, D n ⊆ R n \ R (n + 1)) :
    Pairwise (Function.onFun Disjoint D) := by
  have hanti : Antitone R := antitone_nat_of_succ_le hR
  have key : ∀ a b, a < b → Disjoint (D a) (D b) := fun a b hab =>
    disjoint_left.2 fun x hx hy => (hD a hx).2 (hanti (Nat.succ_le_of_lt hab) (hD b hy).1)
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact (key b a h).symm

lemma Good.bounded (h : Good N φ) : ∃ C, ∀ A, ‖φ A‖ ≤ C := by
  by_contra hcon
  push Not at hcon
  let Ub : Set Ω → Prop := fun A => MeasurableSet A ∧ ∀ K : ℝ, ∃ B, MeasurableSet B ∧ B ⊆ A ∧ K < ‖φ B‖
  have h0 : Ub univ := by
    refine ⟨MeasurableSet.univ, fun K => ?_⟩
    obtain ⟨A, hA⟩ := hcon (max K 0)
    refine ⟨A, ?_, subset_univ _, lt_of_le_of_lt (le_max_left _ _) hA⟩
    by_contra hm
    rw [h.nm A hm, norm_zero] at hA
    exact absurd hA (not_lt.2 (le_max_right _ _))
  have split : ∀ A B, MeasurableSet B → B ⊆ A → Ub A → Ub B ∨ Ub (A \ B) := by
    intro A B hB hBA hA
    by_contra hno
    push Not at hno
    obtain ⟨n1, n2⟩ := hno
    have n1' : ∃ K : ℝ, ∀ C, MeasurableSet C → C ⊆ B → ‖φ C‖ ≤ K := by
      by_contra hh; push Not at hh; exact n1 ⟨hB, hh⟩
    have n2' : ∃ K : ℝ, ∀ C, MeasurableSet C → C ⊆ A \ B → ‖φ C‖ ≤ K := by
      by_contra hh; push Not at hh; exact n2 ⟨hA.1.diff hB, hh⟩
    obtain ⟨K1, h1⟩ := n1'
    obtain ⟨K2, h2⟩ := n2'
    obtain ⟨C, hC, hCA, hK⟩ := hA.2 (K1 + K2)
    have e := h.diff hC (hC.inter hB) inter_subset_left
    have b1 := h1 (C ∩ B) (hC.inter hB) inter_subset_right
    have b2 := h2 (C \ (C ∩ B)) (hC.diff (hC.inter hB)) (fun x hx => ⟨hCA hx.1, fun hxB => hx.2 ⟨hx.1, hxB⟩⟩)
    have := norm_add_le (φ (C ∩ B)) (φ (C \ (C ∩ B)))
    rw [← e] at this
    linarith
  have step : ∀ A : {A // Ub A}, ∃ A' : {A // Ub A}, A'.1 ⊆ A.1 ∧ 1 ≤ ‖φ (A.1 \ A'.1)‖ := by
    rintro ⟨A, hA⟩
    obtain ⟨B, hB, hBA, hK⟩ := hA.2 (1 + ‖φ A‖)
    have e := h.diff hA.1 hB hBA
    have e2 : A \ (A \ B) = B := by rw [diff_diff_right_self]; exact inter_eq_right.2 hBA
    rcases split A B hB hBA hA with hu | hu
    · refine ⟨⟨B, hu⟩, hBA, ?_⟩
      have : φ B = φ A - φ (A \ B) := by rw [e]; abel
      have h3 := norm_sub_le (φ A) (φ (A \ B))
      rw [← this] at h3
      simp only
      linarith
    · refine ⟨⟨A \ B, hu⟩, diff_subset, ?_⟩
      simp only [e2]
      have := norm_nonneg (φ A)
      linarith
  choose nx hnx1 hnx2 using step
  let Q : ℕ → {A // Ub A} := fun n => Nat.rec ⟨univ, h0⟩ (fun _ A => nx A) n
  have hQ : ∀ n, Q (n + 1) = nx (Q n) := fun n => rfl
  have hlim := h.disj (D := fun n => (Q n).1 \ (Q (n + 1)).1) (fun n => (Q n).2.1.diff (Q (n + 1)).2.1)
    (diff_disjoint (R := fun n => (Q n).1) (fun n => by rw [hQ]; exact hnx1 _) fun n => le_rfl)
  have := hlim.norm
  rw [norm_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const one_pos).exists
  exact absurd (hnx2 (Q n)) (not_le.2 hn)

/-- uniform smallness on subsets of sets decreasing to the empty set -/
lemma Good.strong (h : Good N φ) {R : ℕ → Set Ω} (hR : ∀ n, MeasurableSet (R n)) (hanti : Antitone R) (hemp : ⋂ n, R n = ∅)
    {ε : ℝ} (hε : 0 < ε) : ∃ n, ∀ A, MeasurableSet A → A ⊆ R n → ‖φ A‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have step : ∀ n, ∃ m, n < m ∧ ∃ D, MeasurableSet D ∧ D ⊆ R n \ R m ∧ ε / 2 ≤ ‖φ D‖ := by
    intro n
    obtain ⟨A, hA, hAR, hlt⟩ := hcon n
    have hc := (h.cont (fun k => A ∩ R k) (fun k => hA.inter (hR k)) (fun a b hab => inter_subset_inter_right _ (hanti hab))
      (by rw [← inter_iInter, hemp, inter_empty])).norm
    rw [norm_zero] at hc
    obtain ⟨m, hm1, hm2⟩ := ((hc.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop n)).exists
    refine ⟨m, hm2, A \ (A ∩ R m), hA.diff (hA.inter (hR m)), fun x hx => ⟨hAR hx.1, fun hxm => hx.2 ⟨hx.1, hxm⟩⟩, ?_⟩
    have e := h.diff hA (hA.inter (hR m)) inter_subset_left
    have := norm_add_le (φ (A ∩ R m)) (φ (A \ (A ∩ R m)))
    rw [← e] at this
    linarith
  choose nx hnx D hD1 hD2 hD3 using step
  let q : ℕ → ℕ := fun n => Nat.rec 0 (fun _ k => nx k) n
  have hq : ∀ n, q (n + 1) = nx (q n) := fun n => rfl
  have hlim := (h.disj (D := fun n => D (q n)) (fun n => hD1 _)
    (diff_disjoint (R := fun n => R (q n)) (fun n => by rw [hq]; exact hanti (hnx _).le) fun n => by rw [hq]; exact hD2 _)).norm
  rw [norm_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  exact absurd (hD3 (q n)) (not_le.2 hn)

/-- the dilation space -/
def Zs (𝕜 : Type) [RCLike 𝕜] {Ω X : Type} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace 𝕜 X] (N : Set Ω → Prop) :
    Submodule 𝕜 (lp (fun _ : Set Ω => X) ⊤) where
  carrier := {φ | Good N (φ : Set Ω → X)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  add_mem' := fun {a b} ha hb => by
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A B hA hB hd => ?_, fun R h1 h2 h3 => ?_⟩
    · rw [lp.coeFn_add, Pi.add_apply, ha.nm A hA, hb.nm A hA, add_zero]
    · rw [lp.coeFn_add, Pi.add_apply, ha.nul A hA, hb.nul A hA, add_zero]
    · rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, ha.add A B hA hB hd, hb.add A B hA hB hd]; abel
    · simpa using (ha.cont R h1 h2 h3).add (hb.cont R h1 h2 h3)
  smul_mem' := fun c a ha => by
    refine ⟨fun A hA => ?_, fun A hA => ?_, fun A B hA hB hd => ?_, fun R h1 h2 h3 => ?_⟩
    · rw [lp.coeFn_smul, Pi.smul_apply, ha.nm A hA, smul_zero]
    · rw [lp.coeFn_smul, Pi.smul_apply, ha.nul A hA, smul_zero]
    · rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ha.add A B hA hB hd, smul_add]
    · simpa using (ha.cont R h1 h2 h3).const_smul c

lemma ev_le (a : lp (fun _ : Set Ω => X) ⊤) (A : Set Ω) : ‖a A‖ ≤ ‖a‖ := lp.norm_apply_le_norm (by simp) a A

lemma Zs_closed : IsClosed (Zs 𝕜 N (X := X) : Set (lp (fun _ : Set Ω => X) ⊤)) := by
  refine isClosed_of_closure_subset fun a ha => ?_
  rw [Metric.mem_closure_iff] at ha
  have small : ∀ v : X, (∀ ε > 0, ‖v‖ ≤ 3 * ε) → v = 0 := fun v hv => by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hv (ε / 3) (by positivity)
    linarith
  have near : ∀ ε > 0, ∃ b : lp (fun _ : Set Ω => X) ⊤, Good N (b : Set Ω → X) ∧ ∀ A, ‖a A - b A‖ ≤ ε := fun ε hε => by
    obtain ⟨b, hb, hd⟩ := ha ε hε
    refine ⟨b, hb, fun A => ?_⟩
    have := ev_le (a - b) A
    rw [lp.coeFn_sub, Pi.sub_apply] at this
    rw [dist_eq_norm] at hd
    linarith
  refine ⟨fun A hA => small _ fun ε hε => ?_, fun A hA => small _ fun ε hε => ?_, fun A B hA hB hd => ?_, fun R h1 h2 h3 => ?_⟩
  · obtain ⟨b, hb, hab⟩ := near ε hε
    have := hab A
    rw [hb.nm A hA, sub_zero] at this; linarith
  · obtain ⟨b, hb, hab⟩ := near ε hε
    have := hab A
    rw [hb.nul A hA, sub_zero] at this; linarith
  · rw [← sub_eq_zero]
    refine small _ fun ε hε => ?_
    obtain ⟨b, hb, hab⟩ := near ε hε
    have e : a (A ∪ B) - (a A + a B) = (a (A ∪ B) - b (A ∪ B)) - ((a A - b A) + (a B - b B)) := by
      rw [hb.add A B hA hB hd]; abel
    rw [e]
    have := norm_sub_le (a (A ∪ B) - b (A ∪ B)) ((a A - b A) + (a B - b B))
    have := norm_add_le (a A - b A) (a B - b B)
    have := hab A
    have := hab B
    have := hab (A ∪ B)
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨b, hb, hab⟩ := near (ε / 2) (by positivity)
    obtain ⟨n0, hn⟩ := Metric.tendsto_atTop.1 (hb.cont R h1 h2 h3) (ε / 2) (by positivity)
    refine ⟨n0, fun n hn' => ?_⟩
    have h4 := hn n hn'
    rw [dist_zero_right] at h4 ⊢
    have h5 := hab (R n)
    have h6 := norm_add_le (a (R n) - b (R n)) (b (R n))
    rw [sub_add_cancel] at h6
    linarith

open Classical in
/-- restriction of a set function -/
noncomputable def res (B : Set Ω) (φ : Set Ω → X) : Set Ω → X :=
  fun A => if MeasurableSet A ∧ MeasurableSet B then φ (A ∩ B) else 0

lemma res_good (hN : ∀ A B, N A → MeasurableSet B → N (B ∩ A)) (h : Good N φ) (B : Set Ω) : Good N (res B φ) := by
  by_cases hB : MeasurableSet B
  · refine ⟨fun A hA => if_neg fun hh => hA hh.1, fun A hA => ?_, fun A A' hA hA' hd => ?_, fun R h1 h2 h3 => ?_⟩
    · unfold res
      split_ifs
      · rw [inter_comm]; exact h.nul _ (hN A B hA hB)
      · rfl
    · simp only [res, hB, hA, hA', hA.union hA', and_self, if_true]
      rw [union_inter_distrib_right, h.add _ _ (hA.inter hB) (hA'.inter hB) (hd.mono inter_subset_left inter_subset_left)]
    · simp only [res, hB, h1, and_self, if_true]
      exact h.cont (fun n => R n ∩ B) (fun n => (h1 n).inter hB) (fun a b hab => inter_subset_inter_left _ (h2 hab))
        (by rw [← iInter_inter, h3, empty_inter])
  · have e : res B φ = fun _ => 0 := by funext A; simp [res, hB]
    rw [e]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => by simp, fun _ _ _ _ => tendsto_const_nhds⟩

lemma res_le (B : Set Ω) (a : lp (fun _ : Set Ω => X) ⊤) (A : Set Ω) : ‖res B a A‖ ≤ ‖a‖ := by
  unfold res
  split_ifs
  · exact ev_le a _
  · rw [norm_zero]; exact norm_nonneg _

lemma mem_infty {ψ : Set Ω → X} {C : ℝ} (h : ∀ A, ‖ψ A‖ ≤ C) : Memℓp ψ ⊤ :=
  memℓp_infty ⟨C, by rintro _ ⟨A, rfl⟩; exact h A⟩

/-- the projections -/
noncomputable def Pr (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 X] (hN : ∀ A B, N A → MeasurableSet B → N (B ∩ A)) (B : Set Ω) :
    Zs 𝕜 N (X := X) →L[𝕜] Zs 𝕜 N (X := X) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨⟨res B z.1, mem_infty (res_le B z.1)⟩, res_good hN z.2 B⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply lp.ext; funext A
        change res B (fun C => a.1 C + b.1 C) A = res B a.1 A + res B b.1 A
        unfold res
        split_ifs
        · rfl
        · simp
      map_smul' := fun c a => by
        apply Subtype.ext; apply lp.ext; funext A
        change res B (fun C => c • a.1 C) A = c • res B a.1 A
        unfold res
        split_ifs
        · rfl
        · simp }
    1 (fun z => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg _) (res_le B z.1))

lemma Pr_apply (hN : ∀ A B, N A → MeasurableSet B → N (B ∩ A)) (B : Set Ω) (z : Zs 𝕜 N (X := X)) (A : Set Ω) :
    (Pr 𝕜 hN B z).1 A = res B z.1 A := rfl

lemma Pr_measure (hN : ∀ A B, N A → MeasurableSet B → N (B ∩ A)) : IsOperatorMeasure (Pr 𝕜 (X := X) hN) := by
  intro A hA hdis z
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  let R : ℕ → Set Ω := fun n => ⋃ k, A (n + k)
  have hanti : Antitone R := by
    intro a b hab x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨b - a + k, by rw [show a + (b - a + k) = b + k by omega]; exact hk⟩
  have hemp : ⋂ n, R n = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hx 0)
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hx (0 + k + 1))
    exact disjoint_left.1 (hdis (show 0 + k ≠ 0 + k + 1 + l by omega)) hk hl
  obtain ⟨n, hn⟩ := z.2.strong (fun n => MeasurableSet.iUnion fun k => hA _) hanti hemp (half_pos hε)
  refine ⟨Finset.range n, fun F hF => ?_⟩
  have hU : MeasurableSet (⋃ k, A k) := MeasurableSet.iUnion hA
  -- value of the finite sum
  have hfin : ∀ (F : Finset ℕ) (C : Set Ω), MeasurableSet C →
      (∑ k ∈ F, Pr 𝕜 hN (A k) z).1 C = z.1 (C ∩ ⋃ k ∈ F, A k) := by
    intro F C hC
    induction F using Finset.induction_on with
    | empty =>
      have h0 := z.2.add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (disjoint_empty _)
      simp only [union_empty] at h0
      have : z.1 ∅ = 0 := by simpa using h0
      simp only [Finset.sum_empty, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, inter_empty, this]
      rfl
    | insert i F hi ih =>
      rw [Finset.sum_insert hi, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, ih, Pr_apply, Finset.set_biUnion_insert,
        inter_union_distrib_left]
      have hm : MeasurableSet (⋃ k ∈ F, A k) := Finset.measurableSet_biUnion _ fun k _ => hA k
      rw [z.2.add _ _ (hC.inter (hA i)) (hC.inter hm)]
      · simp only [res, hC, hA i, and_self, if_true]
      · refine Disjoint.mono inter_subset_right inter_subset_right ?_
        rw [disjoint_iUnion₂_right]
        exact fun k hk => hdis (fun e => hi (e ▸ hk))
  rw [dist_eq_norm, norm_sub_rev]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine lp.norm_le_of_forall_le (half_pos hε).le fun C => ?_
  change ‖(Pr 𝕜 hN (⋃ k, A k) z).1 C - (∑ k ∈ F, Pr 𝕜 hN (A k) z).1 C‖ ≤ ε / 2
  by_cases hC : MeasurableSet C
  · have hm : MeasurableSet (⋃ k ∈ F, A k) := Finset.measurableSet_biUnion _ fun k _ => hA k
    rw [hfin F C hC, Pr_apply]
    simp only [res, hC, hU, and_self, if_true]
    rw [z.2.diff (hC.inter hU) (hC.inter hm) (inter_subset_inter_right _ (iUnion₂_subset fun k _ => subset_iUnion A k)),
      add_sub_cancel_left]
    refine hn _ ((hC.inter hU).diff (hC.inter hm)) ?_
    rintro x ⟨⟨hxC, hxU⟩, hxn⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
    have hkn : n ≤ k := by
      by_contra hlt
      exact hxn ⟨hxC, mem_iUnion₂.2 ⟨k, hF (Finset.mem_range.2 (not_le.1 hlt)), hk⟩⟩
    exact mem_iUnion.2 ⟨k - n, by rw [show n + (k - n) = k by omega]; exact hk⟩
  · rw [(Pr 𝕜 hN (⋃ k, A k) z).2.nm C hC, (∑ k ∈ F, Pr 𝕜 hN (A k) z).2.nm C hC, sub_zero, norm_zero]
    exact (half_pos hε).le

section main
variable [CompleteSpace X] {E : Set Ω → X →L[𝕜] X}

/-- null sets of `E` -/
def Nul (E : Set Ω → X →L[𝕜] X) (A : Set Ω) : Prop := MeasurableSet A ∧ ∀ B, MeasurableSet B → B ⊆ A → E B = 0

lemma nul_inter (A B : Set Ω) (h : Nul E A) (hB : MeasurableSet B) : Nul E (B ∩ A) :=
  ⟨hB.inter h.1, fun C hC hCA => h.2 C hC (hCA.trans inter_subset_right)⟩

open Classical in
noncomputable def vec (E : Set Ω → X →L[𝕜] X) (x : X) (A : Set Ω) : X := if MeasurableSet A then E A x else 0

lemma vec_good (hE : IsOperatorMeasure E) (x : X) : Good (Nul E) (vec E x) := by
  have h0 : E ∅ x = 0 := by
    have := (hE (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => disjoint_empty _) x).summable
    exact (summable_const_iff _).1 this
  let v : MeasureTheory.VectorMeasure Ω X :=
    { measureOf' := vec E x
      empty' := by simp [vec, h0]
      not_measurable' := fun A hA => if_neg hA
      m_iUnion' := fun A hA hd => by
        have := hE A hA hd x
        simpa [vec, hA, MeasurableSet.iUnion hA] using this }
  refine ⟨fun A hA => if_neg hA, fun A hA => ?_, fun A B hA hB hd => ?_, fun R h1 h2 h3 => ?_⟩
  · simp [vec, hA.2 A hA.1 le_rfl]
  · exact MeasureTheory.VectorMeasure.of_union (v := v) hd hA hB
  · have := MeasureTheory.VectorMeasure.tendsto_vectorMeasure_iInter_atTop_nat (v := v) h2 h1
    rw [h3, v.empty] at this
    exact this

lemma vec_bound (hE : IsOperatorMeasure E) : ∃ C, ∀ A, MeasurableSet A → ‖E A‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun A : {A : Set Ω // MeasurableSet A} => E A.1) fun x => by
    obtain ⟨C, hC⟩ := (vec_good hE x).bounded
    exact ⟨C, fun A => by have := hC A.1; rwa [vec, if_pos A.2] at this⟩
  exact ⟨C, fun A hA => hC ⟨A, hA⟩⟩

theorem final (hE : IsOperatorMeasure E) :
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
      (T : X →L[𝕜] Z) (S : Z →L[𝕜] X) (P : Set Ω → Z →L[𝕜] Z),
      IsOperatorMeasure P ∧
      (∀ A, MeasurableSet A → ∀ x, E A x = S (P A (T x))) ∧
      (∀ A, MeasurableSet A → ∀ z, P A (P A z) = P A z) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → ∀ z, P (A ∩ B) z = P A (P B z)) ∧
      (∀ z, P univ z = z) ∧
      (∀ A, MeasurableSet A → (∀ B, MeasurableSet B → B ⊆ A → E B = 0) → P A = 0) := by
  obtain ⟨C, hC⟩ := vec_bound hE
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ∅ MeasurableSet.empty)
  have hb : ∀ x A, ‖vec E x A‖ ≤ C * ‖x‖ := fun x A => by
    unfold vec
    split_ifs with hA
    · exact (E A).le_of_opNorm_le (hC A hA) x
    · rw [norm_zero]; positivity
  let T : X →L[𝕜] Zs 𝕜 (Nul E) (X := X) := LinearMap.mkContinuous
    { toFun := fun x => ⟨⟨vec E x, mem_infty (hb x)⟩, vec_good hE x⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply lp.ext; funext A
        change vec E (a + b) A = vec E a A + vec E b A
        unfold vec; split_ifs <;> simp
      map_smul' := fun c a => by
        apply Subtype.ext; apply lp.ext; funext A
        change vec E (c • a) A = c • vec E a A
        unfold vec; split_ifs <;> simp }
    C (fun x => lp.norm_le_of_forall_le (by positivity) (hb x))
  let S : Zs 𝕜 (Nul E) (X := X) →L[𝕜] X := LinearMap.mkContinuous
    { toFun := fun z => z.1 univ
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl } 1 (fun z => by rw [one_mul]; exact ev_le z.1 univ)
  have hmul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ z : Zs 𝕜 (Nul E) (X := X),
      Pr 𝕜 nul_inter (A ∩ B) z = Pr 𝕜 nul_inter A (Pr 𝕜 nul_inter B z) := by
    intro A B hA hB z
    apply Subtype.ext; apply lp.ext; funext D
    rw [Pr_apply, Pr_apply]
    by_cases hD : MeasurableSet D
    · simp only [res, hD, hA, hB, hA.inter hB, and_self, if_true]
      rw [Pr_apply]
      simp only [res, hD.inter hA, hB, and_self, if_true, inter_assoc]
    · simp [res, hD]
  refine ⟨Zs 𝕜 (Nul E) (X := X), inferInstance, inferInstance, Zs_closed.completeSpace_coe, T, S, Pr 𝕜 nul_inter,
    Pr_measure _, fun A hA x => ?_, fun A hA z => ?_, hmul, fun z => ?_, fun A hA hz => ?_⟩
  · change E A x = res A (vec E x) univ
    simp [res, vec, hA]
  · rw [← hmul A A hA hA, inter_self]
  · apply Subtype.ext; apply lp.ext; funext D
    rw [Pr_apply]
    by_cases hD : MeasurableSet D
    · simp [res, hD]
    · simp [res, hD, z.2.nm D hD]
  · refine ContinuousLinearMap.ext fun z => ?_
    apply Subtype.ext; apply lp.ext; funext D
    rw [Pr_apply]
    change res A z.1 D = 0
    unfold res
    split_ifs with h
    · exact z.2.nul _ (nul_inter A D ⟨hA, hz⟩ h.1)
    · rfl

end main

end MeasureDilation

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042_c2.main := by
  intro 𝕜 Ω X _ _ _ _ _ E hE
  exact MeasureDilation.final hE
