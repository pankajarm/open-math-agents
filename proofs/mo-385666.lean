import OMAStatements.S_mo_385666
import Mathlib

namespace OMA.W211

open Set OMA.S_mo_385666

variable {X : Type*} [PseudoMetricSpace X]

lemma split_len (γ : ℝ → X) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    edist (γ 0) (γ s) + edist (γ s) (γ 1) ≤ curveLength γ := by
  have h := eVariationOn.Icc_add_Icc γ (s := Icc (0:ℝ) 1) hs.1 hs.2 hs
  rw [inter_self] at h
  unfold curveLength
  rw [← h]
  gcongr
  · exact eVariationOn.edist_le γ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, hs.1⟩ ⟨hs, hs.1, le_rfl⟩
  · exact eVariationOn.edist_le γ ⟨hs, le_rfl, hs.2⟩ ⟨⟨zero_le_one, le_rfl⟩, hs.2, le_rfl⟩

lemma le_intrinsic (Ω : Set X) (γ : ℝ → X) (hc : ContinuousOn γ (Icc (0:ℝ) 1))
    (hmem : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ Ω) : intrinsicDist Ω (γ 0) (γ 1) ≤ curveLength γ :=
  iInf_le_of_le γ (iInf_le_of_le hc (iInf_le_of_le rfl (iInf_le_of_le rfl (iInf_le _ hmem))))

lemma exists_curve (hL : IsLengthSpace X) (a b : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc (0:ℝ) 1) ∧ γ 0 = a ∧ γ 1 = b ∧
      curveLength γ < ENNReal.ofReal (dist a b + ε) := by
  have h : intrinsicDist univ a b < ENNReal.ofReal (dist a b + ε) := by
    rw [hL a b, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  unfold intrinsicDist at h
  simp only [iInf_lt_iff] at h
  obtain ⟨γ, hc, h0, h1, _, hγ⟩ := h
  exact ⟨γ, hc, h0, h1, hγ⟩

lemma dist_lt_of {a b : X} {L : ENNReal} {c : ℝ} (h1 : edist a b ≤ L)
    (h2 : L < ENNReal.ofReal c) : dist a b < c := by
  have := lt_of_le_of_lt h1 h2
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff'] at this
  exact this.1

lemma dist_add_lt {a b c : X} {L : ENNReal} {k : ℝ} (h1 : edist a b + edist b c ≤ L)
    (h2 : L < ENNReal.ofReal k) : dist a b + dist b c < k := by
  have := lt_of_le_of_lt h1 h2
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff'] at this
  exact this.1

lemma concat (γ1 γ2 : ℝ → X) (h1 : ContinuousOn γ1 (Icc 0 1)) (h2 : ContinuousOn γ2 (Icc 0 1))
    (hj : γ1 1 = γ2 0) :
    ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ1 0 ∧ γ 1 = γ2 1 ∧
      curveLength γ ≤ curveLength γ1 + curveLength γ2 ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, γ s = γ1 u ∨ γ s = γ2 u := by
  classical
  let γ : ℝ → X := fun s => if s ≤ 1/2 then γ1 (2*s) else γ2 (2*s-1)
  have eA : EqOn γ (γ1 ∘ fun s => 2*s) (Icc 0 (1/2)) := by
    intro s hs
    simp only [γ, Function.comp, if_pos hs.2]
  have eB : EqOn γ (γ2 ∘ fun s => 2*s-1) (Icc (1/2) 1) := by
    intro s hs
    by_cases h : s ≤ 1/2
    · have : s = 1/2 := le_antisymm h hs.1
      subst this
      simp only [γ, Function.comp, if_pos (le_refl _)]
      norm_num
      exact hj
    · simp only [γ, Function.comp, if_neg h]
  have mA : MapsTo (fun s : ℝ => 2*s) (Icc 0 (1/2)) (Icc 0 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mB : MapsTo (fun s : ℝ => 2*s-1) (Icc (1/2) 1) (Icc 0 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have cA : ContinuousOn γ (Icc 0 (1/2)) := (h1.comp (by fun_prop) mA).congr eA
  have cB : ContinuousOn γ (Icc (1/2) 1) := (h2.comp (by fun_prop) mB).congr eB
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cA.union_of_isClosed cB isClosed_Icc isClosed_Icc).mono ?_
    intro s hs
    by_cases h : s ≤ 1/2
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨(not_le.mp h).le, hs.2⟩
  · simp [γ]
  · norm_num [γ]
  · unfold curveLength
    have h := eVariationOn.Icc_add_Icc γ (s := Icc (0:ℝ) 1) (a := 0) (b := 1/2) (c := 1)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    rw [inter_self] at h
    have i1 : Icc (0:ℝ) 1 ∩ Icc 0 (1/2) = Icc 0 (1/2) := by
      rw [Icc_inter_Icc]; norm_num
    have i2 : Icc (0:ℝ) 1 ∩ Icc (1/2) 1 = Icc (1/2) 1 := by
      rw [Icc_inter_Icc]; norm_num
    rw [i1, i2] at h
    rw [← h, eVariationOn.eq_of_eqOn eA, eVariationOn.eq_of_eqOn eB]
    exact add_le_add
      (eVariationOn.comp_le_of_monotoneOn γ1 _ (fun a _ b _ hab => show 2*a ≤ 2*b by linarith) mA)
      (eVariationOn.comp_le_of_monotoneOn γ2 _ (fun a _ b _ hab => show 2*a-1 ≤ 2*b-1 by linarith) mB)
  · intro s hs
    by_cases h : s ≤ 1/2
    · exact ⟨2*s, mA ⟨hs.1, h⟩, Or.inl (by simp only [γ, if_pos h])⟩
    · exact ⟨2*s-1, mB ⟨(not_le.mp h).le, hs.2⟩, Or.inr (by simp only [γ, if_neg h])⟩

end OMA.W211

open Set OMA.S_mo_385666 OMA.W211 in
theorem OMA.solution : type_of% @OMA.S_mo_385666.main := by
  intro X _ hL Ω x r δ hδ0 hδ1 hball y y' hy hy'
  rw [Metric.mem_ball] at hy hy'
  have h1d : 0 < 1 - δ := by linarith
  have hr : 0 < r := by
    by_contra hcon
    push Not at hcon
    nlinarith [dist_nonneg (x := y) (y := x)]
  set D := dist y y' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have part1 : edist y y' ≤ intrinsicDist Ω y y' :=
    le_iInf fun γ => le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => by
      rw [← h0, ← h1]
      exact eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have part2 : intrinsicDist Ω y y' ≤ ENNReal.ofReal (D / (1 - δ)) := by
    by_cases hcase : D < 2 * (1 - δ) * r
    · have hDD : D ≤ D / (1 - δ) := by
        rw [le_div_iff₀ h1d]; nlinarith
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hDD)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      set e : ℝ := min (ε : ℝ) (2 * (1 - δ) * r - D) with he
      have he0 : 0 < e := lt_min (by exact_mod_cast hε) (by linarith)
      have he1 : e ≤ ε := min_le_left _ _
      have he2 : e ≤ 2 * (1 - δ) * r - D := min_le_right _ _
      obtain ⟨γ, hc, h0, h1, hlen⟩ := exists_curve hL y y' he0
      have hmem : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ Ω := by
        intro s hs
        apply hball
        rw [Metric.mem_ball]
        have := dist_add_lt (split_len γ hs) hlen
        rw [h0, h1] at this
        have t1 := dist_triangle (γ s) y x
        have t2 := dist_triangle (γ s) y' x
        rw [dist_comm (γ s) y] at t1
        linarith
      have := le_intrinsic Ω γ hc hmem
      rw [h0, h1] at this
      refine le_trans this (le_trans hlen.le ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hD0 (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hcase
      have he0 : 0 < (1 - δ) * r := by positivity
      obtain ⟨γ1, hc1, h10, h11, hlen1⟩ := exists_curve hL y x he0
      obtain ⟨γ2, hc2, h20, h21, hlen2⟩ := exists_curve hL x y' he0
      obtain ⟨γ, hc, h0, h1, hlen, hpts⟩ := concat γ1 γ2 hc1 hc2 (h11.trans h20.symm)
      have hmem : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ Ω := by
        intro s hs
        apply hball
        rw [Metric.mem_ball]
        obtain ⟨u, hu, hγu | hγu⟩ := hpts s hs
        · have := dist_lt_of (eVariationOn.edist_le γ1 hu (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)) hlen1
          rw [h11] at this
          rw [hγu, dist_comm y x] at *
          nlinarith
        · have := dist_lt_of (eVariationOn.edist_le γ2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hu) hlen2
          rw [h20] at this
          rw [hγu, dist_comm]
          rw [dist_comm x y'] at this
          nlinarith
      have := le_intrinsic Ω γ hc hmem
      rw [h0, h1, h10, h21] at this
      refine le_trans this (le_trans hlen (le_trans (add_le_add hlen1.le hlen2.le) ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ h1d]
      have hs : dist y x + (1 - δ) * r + (dist x y' + (1 - δ) * r) ≤ 2 * r := by
        rw [dist_comm x y']; linarith
      calc (dist y x + (1 - δ) * r + (dist x y' + (1 - δ) * r)) * (1 - δ)
          ≤ 2 * r * (1 - δ) := mul_le_mul_of_nonneg_right hs h1d.le
        _ ≤ D := by linarith
  refine ⟨part1, ?_, ?_⟩
  · rw [edist_dist, ← ENNReal.ofReal_mul (by positivity)]
    convert part2 using 2
    ring
  · intro C t hC ht
    have hfin : (intrinsicDist Ω y y').toReal ≤ D / (1 - δ) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) part2
    have hsq : (intrinsicDist Ω y y').toReal ^ 2 ≤ D ^ 2 / (1 - δ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hfin 2
    have hm : C * (intrinsicDist Ω y y').toReal ^ 2 ≤ C / (1 - δ) ^ 2 * D ^ 2 := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsq hC
    apply Real.exp_le_exp.2
    rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hm ht.le
