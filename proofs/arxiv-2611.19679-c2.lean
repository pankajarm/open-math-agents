import OMAStatements.S_arxiv_2611_19679_c2
import Mathlib

namespace WH05A
open OMA.S_arxiv_2611_19679_c2

lemma set_graze : {r : ℝ | r ∈ Set.Icc 0 3 ∧ (brake 0 ((1:ℝ), (-2:ℝ)) r).1 = 0 ∧
    (brake 0 ((1:ℝ), (-2:ℝ)) r).2 < 0} = ∅ := by
  ext r
  simp only [brake, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h1 h2
  have : (r - 1) ^ 2 = 0 := by nlinarith
  have hr : r = 1 := by nlinarith [sq_nonneg (r - 1), pow_eq_zero_iff (n := 2) (a := r - 1) two_ne_zero |>.mp this]
  subst hr; norm_num at h2

lemma ttc_graze : ttc brake 3 0 (1, -2) = 3 := by
  unfold ttc
  rw [set_graze]
  simp

lemma set_near (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    {r : ℝ | r ∈ Set.Icc 0 3 ∧ (brake 0 ((1 - δ : ℝ), (-2:ℝ)) r).1 = 0 ∧
      (brake 0 ((1 - δ:ℝ), (-2:ℝ)) r).2 < 0} = {1 - Real.sqrt δ} := by
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr h0
  have hs1 : Real.sqrt δ < 1 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt h0.le h1
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt h0.le
  ext r
  simp only [brake, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Icc, sub_zero]
  constructor
  · rintro ⟨_, hg, hv⟩
    have hq : (r - 1) ^ 2 = Real.sqrt δ ^ 2 := by nlinarith
    have hlt : r - 1 < 0 := by linarith
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp hq
    rw [abs_of_neg hlt, abs_of_pos hs0] at h
    linarith
  · rintro rfl
    refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by linarith⟩

lemma ttc_near (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    ttc brake 3 0 (1 - δ, -2) = 1 - Real.sqrt δ := by
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr h0
  unfold ttc
  rw [set_near δ h0 h1, csInf_pair]
  simp only [sub_zero]
  exact inf_eq_right.mpr (by linarith)

lemma no_approx (g : State → ℝ) (ε : ℝ) (hg : ContinuousAt g (1, -2)) (hε : ε < 1) :
    ¬ ∀ x : State, |g x - ttc brake 3 0 x| ≤ ε := by
  intro hall
  have hA := hall (1, -2)
  rw [ttc_graze] at hA
  -- path δ ↦ (1 - δ, -2) as δ → 0 from the right
  have hpath : Filter.Tendsto (fun δ : ℝ => ((1 - δ, -2) : State)) (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds ((1, -2) : State)) := by
    have : Continuous (fun δ : ℝ => ((1 - δ, -2) : State)) := by fun_prop
    have h := this.tendsto 0
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hgl : Filter.Tendsto (fun δ : ℝ => g (1 - δ, -2)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g (1, -2))) :=
    hg.tendsto.comp hpath
  have hsq : Filter.Tendsto (fun δ : ℝ => 1 - Real.sqrt δ) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 1) := by
    have : Continuous (fun δ : ℝ => 1 - Real.sqrt δ) := by fun_prop
    have h := this.tendsto 0
    simp only [Real.sqrt_zero, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have habs : Filter.Tendsto (fun δ : ℝ => |g (1 - δ, -2) - (1 - Real.sqrt δ)|)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (|g (1, -2) - 1|)) :=
    (hgl.sub hsq).abs
  have hne : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num)]
    simp
  have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioo 0 1), |g (1 - δ, -2) - (1 - Real.sqrt δ)| ≤ ε := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have := hall (1 - δ, -2)
    rwa [ttc_near δ hδ.1 hδ.2] at this
  have hB : |g (1, -2) - 1| ≤ ε := le_of_tendsto habs hev
  have h1 := abs_le.mp hA
  have h2 := abs_le.mp hB
  linarith [h1.1, h1.2, h2.1, h2.2]

end WH05A

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679_c2.main := by
  refine ⟨?_, ?_, WH05A.ttc_graze, WH05A.ttc_near, WH05A.no_approx⟩
  · intro s x
    simp [OMA.S_arxiv_2611_19679_c2.brake]
  · intro s x r u
    simp only [OMA.S_arxiv_2611_19679_c2.brake, Prod.mk.injEq]
    constructor <;> ring
