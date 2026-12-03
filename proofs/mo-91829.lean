import OMAStatements.S_mo_91829
import Mathlib

open MeasureTheory Set in
theorem OMA.W252.rearr (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Icc a b) ∧
        g a = sInf (f '' Icc a b) ∧ g b = sSup (f '' Icc a b) ∧
        ∀ s t : ℝ,
          ∫ x in Icc a b, {x | s ≤ g x ∧ g x ≤ t}.indicator g x =
            ∫ x in Icc a b, {x | s ≤ f x ∧ f x ≤ t}.indicator f x := by
  set f' : ℝ → ℝ := IccExtend hab.le ((Icc a b).restrict f) with hf'def
  have hf' : Continuous f' := continuous_IccExtend_iff.2 hf.restrict
  have heq : ∀ x ∈ Icc a b, f' x = f x := fun x hx => IccExtend_of_mem hab.le _ hx
  set m := sInf (f '' Icc a b) with hm
  set M := sSup (f '' Icc a b) with hM
  have hcpt : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hne : (f '' Icc a b).Nonempty := (nonempty_Icc.2 hab.le).image f
  have hmle : ∀ x ∈ Icc a b, m ≤ f' x := fun x hx => by
    rw [heq x hx]; exact csInf_le hcpt.bddBelow (mem_image_of_mem f hx)
  have hleM : ∀ x ∈ Icc a b, f' x ≤ M := fun x hx => by
    rw [heq x hx]; exact le_csSup hcpt.bddAbove (mem_image_of_mem f hx)
  have hmM : m ≤ M := (hmle a (left_mem_Icc.2 hab.le)).trans (hleM a (left_mem_Icc.2 hab.le))
  set F : ℝ → ENNReal := fun t => volume (Icc a b ∩ f' ⁻¹' Iic t) with hFdef
  have hFmeas : ∀ t, MeasurableSet (Icc a b ∩ f' ⁻¹' Iic t) :=
    fun t => measurableSet_Icc.inter (hf'.measurable measurableSet_Iic)
  have hFmono : Monotone F := fun t t' htt' =>
    measure_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 htt')))
  have hFle : ∀ t, F t ≤ ENNReal.ofReal (b - a) := fun t => by
    rw [← Real.volume_Icc]; exact measure_mono inter_subset_left
  have hFlow : ∀ t, t < m → F t = 0 := fun t ht => by
    have : Icc a b ∩ f' ⁻¹' Iic t = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro hx; exact lt_of_lt_of_le ht (hmle x hx)
    simp only [hFdef, this, measure_empty]
  have hFtop : F M = ENNReal.ofReal (b - a) := by
    have : Icc a b ∩ f' ⁻¹' Iic M = Icc a b := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_left_iff_imp]
      exact hleM x
    simp only [hFdef, this, Real.volume_Icc]
  have hFright : ∀ t, F t = ⨅ n : ℕ, F (t + 1 / ((n : ℝ) + 1)) := by
    intro t
    have hanti : Antitone (fun n : ℕ => Icc a b ∩ f' ⁻¹' Iic (t + 1 / ((n : ℝ) + 1))) := by
      intro n n' hnn'
      refine inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.2 ?_))
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (n : ℝ) + 1 ≤ (n' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnn' 1
      have := one_div_le_one_div_of_le h1 h2
      linarith
    have hI : (⋂ n : ℕ, Icc a b ∩ f' ⁻¹' Iic (t + 1 / ((n : ℝ) + 1))) = Icc a b ∩ f' ⁻¹' Iic t := by
      ext x
      simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Iic]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        refine le_of_forall_pos_lt_add (fun ε hε => ?_)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact lt_of_le_of_lt (h n).2 (by linarith)
      · rintro ⟨hx1, hx2⟩ n
        refine ⟨hx1, ?_⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have := hanti.measure_iInter (μ := volume) (fun n => (hFmeas _).nullMeasurableSet)
      ⟨0, (lt_of_le_of_lt (hFle _) ENNReal.ofReal_lt_top).ne⟩
    rw [hI] at this
    exact this
  -- the quantile function
  set T : ℝ → Set ℝ := fun x => {t | ENNReal.ofReal (x - a) ≤ F t} with hTdef
  have hTne : ∀ x, x < b → M ∈ T x := fun x hx => by
    show ENNReal.ofReal (x - a) ≤ F M
    rw [hFtop]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hTlow : ∀ x, a < x → ∀ t ∈ T x, m ≤ t := fun x hx t ht => by
    by_contra hcon
    have h0 := hFlow t (lt_of_not_ge hcon)
    have : ENNReal.ofReal (x - a) ≤ F t := ht
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  set g : ℝ → ℝ := fun x => if x ≤ a then m else if b ≤ x then M else sInf (T x) with hgdef
  have hg_iff : ∀ x, a < x → x < b → ∀ t, g x ≤ t ↔ ENNReal.ofReal (x - a) ≤ F t := by
    intro x hxa hxb t
    have hgx : g x = sInf (T x) := by
      simp only [hgdef, if_neg (not_le.2 hxa), if_neg (not_le.2 hxb)]
    have hbdd : BddBelow (T x) := ⟨m, hTlow x hxa⟩
    rw [hgx]
    constructor
    · intro h
      rw [hFright t]
      refine le_iInf (fun n => ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : sInf (T x) < t + 1 / ((n : ℝ) + 1) := by linarith
      obtain ⟨t', ht', ht'lt⟩ := exists_lt_of_csInf_lt ⟨M, hTne x hxb⟩ hlt
      exact le_trans ht' (hFmono ht'lt.le)
    · intro h
      exact csInf_le hbdd h
  have hg_range : ∀ x, m ≤ g x ∧ g x ≤ M := by
    intro x
    by_cases hxa : x ≤ a
    · simp only [hgdef, if_pos hxa]; exact ⟨le_rfl, hmM⟩
    by_cases hxb : b ≤ x
    · simp only [hgdef, if_neg hxa, if_pos hxb]; exact ⟨hmM, le_rfl⟩
    have hxa' := lt_of_not_ge hxa
    have hxb' := lt_of_not_ge hxb
    have hgx : g x = sInf (T x) := by
      simp only [hgdef, if_neg hxa, if_neg hxb]
    rw [hgx]
    exact ⟨le_csInf ⟨M, hTne x hxb'⟩ (hTlow x hxa'), csInf_le ⟨m, hTlow x hxa'⟩ (hTne x hxb')⟩
  have hgmono : Monotone g := by
    intro x y hxy
    by_cases hxa : x ≤ a
    · have : g x = m := by simp only [hgdef, if_pos hxa]
      rw [this]; exact (hg_range y).1
    by_cases hyb : b ≤ y
    · have : g y = M := by simp only [hgdef, if_neg (not_le.2 (lt_of_lt_of_le (lt_of_not_ge hxa) hxy)), if_pos hyb]
      rw [this]; exact (hg_range x).2
    have hxa' := lt_of_not_ge hxa
    have hyb' := lt_of_not_ge hyb
    rw [hg_iff x hxa' (lt_of_le_of_lt hxy hyb')]
    have := (hg_iff y (lt_of_lt_of_le hxa' hxy) hyb' (g y)).1 le_rfl
    exact le_trans (ENNReal.ofReal_le_ofReal (by linarith)) this
  have hgmeas : Measurable g := hgmono.measurable
  refine ⟨g, hgmono.monotoneOn _, ?_, ?_, ?_⟩
  · simp only [hgdef, if_pos le_rfl]
  · simp only [hgdef, if_neg (not_le.2 hab), if_pos le_rfl]
  -- distributions agree
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hdist : (volume.restrict (Icc a b)).map g = (volume.restrict (Icc a b)).map f' := by
    refine Measure.ext_of_Iic _ _ (fun t => ?_)
    rw [Measure.map_apply hgmeas measurableSet_Iic, Measure.map_apply hf'.measurable measurableSet_Iic,
      Measure.restrict_apply (hgmeas measurableSet_Iic),
      Measure.restrict_apply (hf'.measurable measurableSet_Iic), inter_comm (f' ⁻¹' Iic t)]
    show volume (g ⁻¹' Iic t ∩ Icc a b) = F t
    have hFt : F t ≠ ⊤ := (lt_of_le_of_lt (hFle t) ENNReal.ofReal_lt_top).ne
    set c := (F t).toReal with hc
    have hFc : F t = ENNReal.ofReal c := (ENNReal.ofReal_toReal hFt).symm
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hcb : c ≤ b - a := by
      have := hFle t
      rw [hFc] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 this
    have hin : ∀ x, a < x → x < b → (g x ≤ t ↔ x ≤ a + c) := by
      intro x hxa hxb
      rw [hg_iff x hxa hxb, hFc, ENNReal.ofReal_le_ofReal_iff hc0]
      constructor <;> intro h <;> linarith
    rw [hFc]
    apply le_antisymm
    · calc volume (g ⁻¹' Iic t ∩ Icc a b) ≤ volume (Icc a (a + c) ∪ {b}) := by
            refine measure_mono (fun x hx => ?_)
            obtain ⟨hx1, hx2, hx3⟩ := hx
            rcases eq_or_lt_of_le hx3 with h | h
            · exact Or.inr h
            rcases eq_or_lt_of_le hx2 with h' | h'
            · left; subst h'; exact ⟨le_rfl, by linarith⟩
            left; exact ⟨hx2, (hin x h' h).1 hx1⟩
        _ ≤ volume (Icc a (a + c)) + volume ({b} : Set ℝ) := measure_union_le _ _
        _ = ENNReal.ofReal c := by
            rw [Real.volume_Icc, measure_singleton, add_zero]; congr 1; ring
    · calc ENNReal.ofReal c = volume (Ioo a (a + c)) := by
            rw [Real.volume_Ioo]; congr 1; ring
        _ ≤ volume (g ⁻¹' Iic t ∩ Icc a b) := by
            refine measure_mono (fun x hx => ?_)
            obtain ⟨hx1, hx2⟩ := hx
            have hxb : x < b := by linarith
            exact ⟨(hin x hx1 hxb).2 hx2.le, hx1.le, hxb.le⟩
  intro s t
  have hind : Measurable ((Icc s t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  have e1 : ∫ x in Icc a b, {x | s ≤ g x ∧ g x ≤ t}.indicator g x =
      ∫ x in Icc a b, (Icc s t).indicator id (g x) := by
    congr 1
  have e2 : ∫ x in Icc a b, {x | s ≤ f x ∧ f x ≤ t}.indicator f x =
      ∫ x in Icc a b, (Icc s t).indicator id (f' x) := by
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    simp only [indicator_apply, mem_setOf_eq, mem_Icc, id, heq x hx]
  rw [e1, e2, ← integral_map hgmeas.aemeasurable hind.aestronglyMeasurable,
    ← integral_map hf'.measurable.aemeasurable hind.aestronglyMeasurable, hdist]

theorem OMA.solution : type_of% @OMA.S_mo_91829.main :=
  fun a b hab f hf _ => OMA.W252.rearr a b hab f hf
