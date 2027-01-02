import OMAStatements.S_arxiv_2308_07668_c2
import Mathlib

namespace EllOneSphere

open Finsupp

variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def S (a : I →₀ ℝ) : ℝ := ∑ i ∈ a.support, |a i|

lemma S_eq (a : I →₀ ℝ) (s : Finset I) (h : a.support ⊆ s) : S a = ∑ i ∈ s, |a i| := by
  unfold S
  refine Finset.sum_subset h fun i _ hi => ?_
  simp [Finsupp.notMem_support_iff.mp hi]

lemma S_smul (t : ℝ) (a : I →₀ ℝ) : S (t • a) = |t| * S a := by
  rw [S_eq (t • a) a.support Finsupp.support_smul, S, Finset.mul_sum]
  simp [abs_mul]

lemma S_nonneg (a : I →₀ ℝ) : 0 ≤ S a := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma S_sub (a b : I →₀ ℝ) (h : Disjoint a.support b.support) : S (a - b) = S a + S b := by
  classical
  rw [S_eq (a - b) (a.support ∪ b.support) Finsupp.support_sub,
    S_eq a (a.support ∪ b.support) Finset.subset_union_left,
    S_eq b (a.support ∪ b.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ a.support
  · have : b i = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi)
    simp [this]
  · have : a i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [this]

/-- Norms of combinations with coefficient sum one supported off J. -/
def vals (L : (I →₀ ℝ) →ₗ[ℝ] X) (J : Set I) : Set ℝ :=
  {t | ∃ a : I →₀ ℝ, S a = 1 ∧ (∀ i ∈ a.support, i ∉ J) ∧ ‖L a‖ = t}

lemma key [Uncountable I] (L : (I →₀ ℝ) →ₗ[ℝ] X) (c : ℝ) (hc : 0 < c)
    (hL : ∀ a, c * S a ≤ ‖L a‖) (C : ℝ) (hC : ∀ i, ‖L (single i 1)‖ ≤ C) (t : ℝ) (ht : 1 < t) :
    ∃ Z ⊆ Metric.sphere (0 : X) 1, ¬ Z.Countable ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 / t < dist x y := by
  classical
  have hbdd : ∀ J, BddBelow (vals L J) := fun J => ⟨0, by
    rintro _ ⟨a, _, _, rfl⟩; exact norm_nonneg _⟩
  have hsing : ∀ J : Set I, J.Countable → ∃ i, ‖L (single i 1)‖ ∈ vals L J := by
    intro J hJ
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push Not at h
      exact Set.not_countable_univ (hJ.mono fun i _ => h i)
    refine ⟨i, single i 1, ?_, ?_, rfl⟩
    · rw [S_eq _ {i} (Finsupp.support_single_subset)]; simp
    · intro j hj
      have := Finsupp.support_single_subset hj
      simp only [Finset.mem_singleton] at this
      rwa [this]
  have hne : ∀ J : Set I, J.Countable → (vals L J).Nonempty := fun J hJ =>
    let ⟨i, hi⟩ := hsing J hJ; ⟨_, hi⟩
  set K : Set I → ℝ := fun J => sInf (vals L J) with hK
  have hKC : ∀ J : Set I, J.Countable → K J ≤ C := fun J hJ =>
    let ⟨i, hi⟩ := hsing J hJ; (csInf_le (hbdd J) hi).trans (hC i)
  have hKc : ∀ J : Set I, J.Countable → c ≤ K J := by
    intro J hJ
    refine le_csInf (hne J hJ) ?_
    rintro _ ⟨a, ha, _, rfl⟩
    simpa [ha] using hL a
  have hKmono : ∀ J J' : Set I, J'.Countable → J ⊆ J' → K J ≤ K J' := by
    intro J J' hJ' h
    refine csInf_le_csInf (hbdd J) (hne J' hJ') ?_
    rintro _ ⟨a, ha, h1, rfl⟩
    exact ⟨a, ha, fun i hi hij => h1 i hi (h hij), rfl⟩
  -- the supremum over countable sets is attained
  set V : Set ℝ := K '' {J | J.Countable} with hV
  have hVne : V.Nonempty := ⟨_, ∅, Set.countable_empty, rfl⟩
  have hVb : BddAbove V := ⟨C, by rintro _ ⟨J, hJ, rfl⟩; exact hKC J hJ⟩
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup hVne hVb
  choose J hJ hJu using huV
  set J₀ : Set I := ⋃ n, J n with hJ₀
  have hJ₀c : J₀.Countable := Set.countable_iUnion hJ
  set s := K J₀ with hs
  have hsup : ∀ J' : Set I, J'.Countable → K J' ≤ s := by
    intro J' hJ'
    refine (le_csSup hVb ⟨J', hJ', rfl⟩).trans ?_
    refine le_of_tendsto' hu fun n => ?_
    rw [← hJu n]
    exact hKmono _ _ hJ₀c (Set.subset_iUnion J n)
  have hspos : 0 < s := hc.trans_le (hKc J₀ hJ₀c)
  have hlow : ∀ d : I →₀ ℝ, (∀ i ∈ d.support, i ∉ J₀) → s * S d ≤ ‖L d‖ := by
    intro d hd
    rcases (S_nonneg d).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 : s ≤ ‖L ((S d)⁻¹ • d)‖ := by
        refine csInf_le (hbdd J₀) ⟨(S d)⁻¹ • d, ?_, ?_, rfl⟩
        · rw [S_smul, abs_of_pos (inv_pos.mpr h0), inv_mul_cancel₀ h0.ne']
        · exact fun i hi => hd i (Finsupp.support_smul hi)
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)] at h1
      calc s * S d ≤ ((S d)⁻¹ * ‖L d‖) * S d := by gcongr
        _ = ‖L d‖ := by field_simp
  -- a maximal disjoint family of good blocks
  let good : Set (I →₀ ℝ) := {a | S a = 1 ∧ (∀ i ∈ a.support, i ∉ J₀) ∧ ‖L a‖ < t * s}
  let P : Set (Set (I →₀ ℝ)) :=
    {F | F ⊆ good ∧ F.Pairwise fun a b => Disjoint a.support b.support}
  obtain ⟨F, hF⟩ : ∃ F, Maximal (· ∈ P) F := by
    refine zorn_subset P ?_
    intro ch hch hchain
    refine ⟨⋃₀ ch, ⟨Set.sUnion_subset fun F hF => (hch hF).1, ?_⟩,
      fun F hF => Set.subset_sUnion_of_mem hF⟩
    exact (Set.pairwise_sUnion hchain.directedOn).mpr fun F hF => (hch hF).2
  have hFunc : ¬ F.Countable := by
    intro hFc
    set J' : Set I := J₀ ∪ ⋃ a ∈ F, (a.support : Set I) with hJ'
    have hJ'c : J'.Countable :=
      hJ₀c.union (hFc.biUnion fun a _ => a.support.countable_toSet)
    have hlt : K J' < t * s := (hsup J' hJ'c).trans_lt (by nlinarith)
    obtain ⟨_, ⟨a, ha1, ha2, rfl⟩, ha3⟩ := exists_lt_of_csInf_lt (hne J' hJ'c) hlt
    have hmem : insert a F ∈ P := by
      refine ⟨Set.insert_subset ⟨ha1, fun i hi h => ha2 i hi (Or.inl h), ha3⟩ hF.prop.1, ?_⟩
      refine Set.pairwise_insert.mpr ⟨hF.prop.2, ?_⟩
      intro b hb _
      suffices hab : Disjoint a.support b.support from ⟨hab, hab.symm⟩
      refine Finset.disjoint_left.mpr fun i hi hib => ha2 i hi (Or.inr ?_)
      exact Set.mem_biUnion hb hib
    have haF : a ∈ F := hF.le_of_ge hmem (Set.subset_insert a F) (Set.mem_insert a F)
    have hsupp : a.support = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ha2 i hi (Or.inr ?_)
      exact Set.mem_biUnion haF hi
    rw [S, hsupp] at ha1
    simp at ha1
  have hpos : ∀ a ∈ F, 0 < ‖L a‖ := by
    intro a ha
    have := hL a
    rw [(hF.prop.1 ha).1] at this
    linarith
  set g : (I →₀ ℝ) → X := fun a => ‖L a‖⁻¹ • L a with hg
  have hdist : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 / t < dist (g a) (g b) := by
    intro a ha b hb hab
    have ha' := hF.prop.1 ha
    have hb' := hF.prop.1 hb
    have hd := hF.prop.2 ha hb hab
    have e : g a - g b = L (‖L a‖⁻¹ • a - ‖L b‖⁻¹ • b) := by simp [hg]
    have hd' : Disjoint (‖L a‖⁻¹ • a).support (‖L b‖⁻¹ • b).support :=
      Disjoint.mono Finsupp.support_smul Finsupp.support_smul hd
    have h1 := hlow (‖L a‖⁻¹ • a - ‖L b‖⁻¹ • b) (by
      intro i hi
      rcases Finset.mem_union.mp (Finsupp.support_sub hi) with h | h
      · exact ha'.2.1 i (Finsupp.support_smul h)
      · exact hb'.2.1 i (Finsupp.support_smul h))
    rw [S_sub _ _ hd', S_smul, S_smul, ha'.1, hb'.1, mul_one, mul_one,
      abs_of_pos (inv_pos.mpr (hpos a ha)), abs_of_pos (inv_pos.mpr (hpos b hb))] at h1
    rw [dist_eq_norm, e]
    refine lt_of_lt_of_le ?_ h1
    have i1 : (t * s)⁻¹ < ‖L a‖⁻¹ := inv_strictAnti₀ (hpos a ha) ha'.2.2
    have i2 : (t * s)⁻¹ < ‖L b‖⁻¹ := inv_strictAnti₀ (hpos b hb) hb'.2.2
    have ht0 : 0 < t := by linarith
    calc 2 / t = s * ((t * s)⁻¹ + (t * s)⁻¹) := by field_simp; ring
      _ < s * (‖L a‖⁻¹ + ‖L b‖⁻¹) := by gcongr
  refine ⟨g '' F, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    simp [hg, norm_smul, (hpos a ha).ne']
  · intro h
    refine hFunc (Set.countable_of_injective_of_countable_image ?_ h)
    intro a ha b hb hab
    by_contra hne'
    have := hdist a ha b hb hne'
    rw [hab, dist_self] at this
    have : 0 < 2 / t := by positivity
    linarith
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hdist a ha b hb fun h => hab (by rw [h])

lemma sep [Uncountable I] (h : OMA.S_arxiv_2308_07668_c2.ContainsEllOne I X) (r : ℝ) (hr : r < 2) :
    ∃ Z ⊆ Metric.sphere (0 : X) 1, ¬ Z.Countable ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → r < dist x y := by
  classical
  obtain ⟨T, c, hc, hT⟩ := h
  let e : I → lp (fun _ : I => ℝ) 1 := fun i => lp.single 1 i 1
  let E : (I →₀ ℝ) →ₗ[ℝ] lp (fun _ : I => ℝ) 1 := Finsupp.linearCombination ℝ e
  have hE : ∀ a : I →₀ ℝ, ‖E a‖ = S a := by
    intro a
    have := lp.norm_sum_single (E := fun _ : I => ℝ) (p := 1) (by simp) (fun i => a i) a.support
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at this
    rw [S, ← this]
    congr 1
    simp only [E, e, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lp.single_smul]; simp
  have hE1 : ∀ i, ‖E (single i 1)‖ = 1 := by
    intro i
    rw [hE, S_eq _ {i} (Finsupp.support_single_subset)]; simp
  obtain ⟨t, ht, hrt⟩ : ∃ t : ℝ, 1 < t ∧ r ≤ 2 / t := by
    rcases le_or_gt r 1 with h1 | h1
    · exact ⟨3 / 2, by norm_num, by norm_num; linarith⟩
    · refine ⟨2 / r, by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
      have : r ≠ 0 := by linarith
      field_simp; exact le_refl _
  obtain ⟨Z, hZ, hZc, hZd⟩ := key (T.toLinearMap ∘ₗ E) c hc (fun a => by
    rw [← hE a]; exact hT (E a)) ‖T‖ (fun i => by
    have := T.le_opNorm (E (single i 1)); rw [hE1, mul_one] at this; exact this) t ht
  exact ⟨Z, hZ, hZc, fun x hx y hy hxy => hrt.trans_lt (hZd x hx y hy hxy)⟩

end EllOneSphere

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_07668_c2.main := by
  intro X _ _ _ I _ h
  have h2 : ∀ x ∈ Metric.sphere (0 : X) 1, ∀ y ∈ Metric.sphere (0 : X) 1, dist x y ≤ 2 := by
    intro x hx y hy
    have := dist_triangle_right x y 0
    rw [mem_sphere_iff_norm, sub_zero] at hx hy
    rw [dist_zero_right, dist_zero_right, hx, hy] at this
    linarith
  refine ⟨fun ε hε => ?_, fun r hr _ => ?_⟩
  · obtain ⟨Z, hZ, hZc, hZd⟩ := EllOneSphere.sep h (2 - ε) (by linarith)
    exact ⟨Z, hZ, hZc, fun x hx y hy hxy => ⟨hZd x hx y hy hxy, h2 x (hZ hx) y (hZ hy)⟩⟩
  · rcases lt_or_ge r 2 with h3 | h3
    · exact Or.inl (EllOneSphere.sep h r h3)
    · refine Or.inr ⟨fun _ => Metric.sphere (0 : X) 1, (Set.iUnion_const _).symm, fun _ => ?_⟩
      exact Metric.diam_le_of_forall_dist_le hr.le fun x hx y hy => (h2 x hx y hy).trans h3
