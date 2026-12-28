import OMAStatements.S_mo_307560_c2
import Mathlib.Tactic

namespace WA307560

open Set MeasureTheory

noncomputable def G (p : ℝ) : ℝ := 7 / (9 * p ^ 3) + 2 / 9 - 2 * Real.log p / (3 * p ^ 3)

noncomputable def F (p u : ℝ) : ℝ :=
  -1 / (9 * u) + u ^ 2 / 9 + 2 * Real.log u / (3 * u)
    - p * (-2 / (9 * u ^ 2) + 2 * u / 9 + Real.log u / (3 * u ^ 2))

lemma hasDerivF (p u : ℝ) (hu : 0 < u) : HasDerivAt (F p) ((u - p) * G u) u := by
  have hu' : u ≠ 0 := hu.ne'
  have hl := Real.hasDerivAt_log hu'
  have hid := hasDerivAt_id u
  have h1 : HasDerivAt (fun u : ℝ => -1 / (9 * u)) (1 / (9 * u ^ 2)) u := by
    have this : HasDerivAt (fun u : ℝ => -1 / (9 * u)) _ u := ((hasDerivAt_const u (-1 : ℝ)).div (hid.const_mul 9) (by simpa using hu'))
    convert this using 1
    try simp only [id]
    field_simp
    try ring
  have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 9) (2 * u / 9) u := by
    have this : HasDerivAt (fun u : ℝ => u ^ 2 / 9) _ u := (hid.pow 2).div_const 9
    convert this using 1
    try simp only [id]
    ring
  have h3 : HasDerivAt (fun u : ℝ => 2 * Real.log u / (3 * u))
      (2 / (3 * u ^ 2) - 2 * Real.log u / (3 * u ^ 2)) u := by
    have this : HasDerivAt (fun u : ℝ => 2 * Real.log u / (3 * u)) _ u := (hl.const_mul 2).div (hid.const_mul 3) (by simpa using hu')
    convert this using 1
    try simp only [id]
    field_simp
    try ring
  have h4 : HasDerivAt (fun u : ℝ => -2 / (9 * u ^ 2)) (4 / (9 * u ^ 3)) u := by
    have this : HasDerivAt (fun u : ℝ => -2 / (9 * u ^ 2)) _ u := ((hasDerivAt_const u (-2 : ℝ)).div ((hid.pow 2).const_mul 9) (by simpa using hu'))
    convert this using 1
    try simp only [id]
    field_simp
    try ring
  have h5 : HasDerivAt (fun u : ℝ => 2 * u / 9) (2 / 9) u := by
    have this : HasDerivAt (fun u : ℝ => 2 * u / 9) _ u := (hid.const_mul 2).div_const 9
    convert this using 1
    try simp only [id]
    ring
  have h6 : HasDerivAt (fun u : ℝ => Real.log u / (3 * u ^ 2))
      (1 / (3 * u ^ 3) - 2 * Real.log u / (3 * u ^ 3)) u := by
    have this : HasDerivAt (fun u : ℝ => Real.log u / (3 * u ^ 2)) _ u := hl.div ((hid.pow 2).const_mul 3) (by simpa using hu')
    convert this using 1
    try simp only [id]
    field_simp
    try ring
  have := ((h1.add h2).add h3).sub (((h4.add h5).add h6).const_mul p)
  have key : HasDerivAt (F p) _ u := this
  convert key using 1
  unfold G; field_simp; ring

lemma contG : ContinuousOn G (Ioi 0) := by
  intro u hu
  have hu' : u ≠ 0 := (mem_Ioi.1 hu).ne'
  unfold G
  apply ContinuousAt.continuousWithinAt
  have hl := Real.continuousAt_log hu'
  have hp : (9 * u ^ 3) ≠ 0 := by positivity
  have hp3 : (3 * u ^ 3) ≠ 0 := by positivity
  fun_prop (disch := assumption)

lemma contG' (p : ℝ) (hp : 0 < p) : ContinuousOn (fun u => (u - p) * G u) (uIcc p 1) := by
  have : uIcc p 1 ⊆ Ioi 0 := by
    intro u hu
    rcases le_total p 1 with h | h
    · rw [uIcc_of_le h] at hu; exact lt_of_lt_of_le hp hu.1
    · rw [uIcc_of_ge h] at hu; exact lt_of_lt_of_le one_pos hu.1
  exact (continuousOn_id.sub continuousOn_const).mul (contG.mono this)

lemma posU (p : ℝ) (hp : 0 < p) {u : ℝ} (hu : u ∈ uIcc p 1) : 0 < u := by
  rcases le_total p 1 with h | h
  · rw [uIcc_of_le h] at hu; exact lt_of_lt_of_le hp hu.1
  · rw [uIcc_of_ge h] at hu; exact lt_of_lt_of_le one_pos hu.1

lemma intG (p : ℝ) (hp : 0 < p) :
    ∫ u in p..1, (u - p) * G u = -1 / (9 * p) + p ^ 2 / 9 - Real.log p / (3 * p) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F p)
    (fun u hu => hasDerivF p u (posU p hp hu)) (contG' p hp).intervalIntegrable]
  unfold F
  simp
  field_simp
  ring

lemma eqG (p : ℝ) (hp : 0 < p) :
    G p = 1 / p ^ 3 + 2 / p ^ 2 * ∫ u in p..1, (u - p) * G u := by
  rw [intG p hp]; unfold G; field_simp; ring


lemma contPrim (f : ℝ → ℝ) (hf : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable f volume a b)
    (p : ℝ) (hp : 0 < p) : ContinuousAt (fun b => ∫ x in (1:ℝ)..b, f x) p := by
  have hb1 : 0 < min p 1 / 2 := by positivity
  have hlt1 : min p 1 / 2 < p := by
    have := min_le_left p 1; linarith [lt_min hp one_pos]
  have hlt1' : min p 1 / 2 < 1 := by
    have := min_le_right p 1; linarith [lt_min hp one_pos]
  have hlt2 : p < max p 1 + 1 := by have := le_max_left p 1; linarith
  have hlt2' : (1:ℝ) < max p 1 + 1 := by have := le_max_right p 1; linarith
  have hle : min p 1 / 2 ≤ max p 1 + 1 := by linarith
  have hc := intervalIntegral.continuousOn_primitive_interval' (a := 1)
    (hf (min p 1 / 2) (max p 1 + 1) hb1 (by linarith))
    (by rw [uIcc_of_le hle]; exact ⟨hlt1'.le, hlt2'.le⟩)
  rw [uIcc_of_le hle] at hc
  exact hc.continuousAt (Icc_mem_nhds hlt1 hlt2)

lemma homog (h : ℝ → ℝ)
    (hint : ∀ p : ℝ, 0 < p → IntervalIntegrable (fun u => (u - p) * h u) volume p 1)
    (heq : ∀ p : ℝ, 0 < p → h p = 2 / p ^ 2 * ∫ u in p..1, (u - p) * h u) :
    ∀ p : ℝ, 0 < p → h p = 0 := by
  -- integrability of h
  have hI : ∀ p : ℝ, 0 < p → IntervalIntegrable h volume p 1 := by
    intro p hp
    obtain ⟨p', hp', hne, hsub⟩ : ∃ p' : ℝ, 0 < p' ∧ p' ≠ p ∧ uIcc p 1 ⊆ uIcc p' 1 := by
      rcases le_total p 1 with h1 | h1
      · refine ⟨p / 2, by positivity, by linarith, ?_⟩
        apply uIcc_subset_uIcc
        · rw [mem_uIcc]; left; constructor <;> linarith
        · exact right_mem_uIcc
      · refine ⟨2 * p, by positivity, by linarith, ?_⟩
        apply uIcc_subset_uIcc
        · rw [mem_uIcc]; right; constructor <;> linarith
        · exact right_mem_uIcc
    have I1 := hint p hp
    have I2 := (hint p' hp').mono_set hsub
    have I3 := (I1.sub I2).const_mul (1 / (p' - p))
    have hne' : p' - p ≠ 0 := sub_ne_zero.2 hne
    convert I3 using 1
    funext u
    try simp only [Pi.sub_apply]
    field_simp
    ring
  have hI2 : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable h volume a b :=
    fun a b ha hb => (hI a ha).trans (hI b hb).symm
  have hJ2 : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun u => u * h u) volume a b :=
    fun a b ha hb => (hI2 a b ha hb).continuousOn_mul continuousOn_id
  have heq' : ∀ p : ℝ, 0 < p →
      h p = 2 / p ^ 2 * (p * (∫ u in (1:ℝ)..p, h u) - ∫ u in (1:ℝ)..p, u * h u) := by
    intro p hp
    rw [heq p hp]
    congr 1
    have e : (fun u => (u - p) * h u) = fun u => u * h u - p * h u := by
      funext u; ring
    rw [e, intervalIntegral.integral_sub (hJ2 p 1 hp one_pos) ((hI2 p 1 hp one_pos).const_mul p),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_symm 1 p,
      intervalIntegral.integral_symm 1 p (f := h)]
    ring
  have hcΦ := contPrim h hI2
  have hcΨ := contPrim (fun u => u * h u) hJ2
  have hcont : ContinuousOn h (Ioi 0) := by
    intro p hp
    have hp0 : p ≠ 0 := (mem_Ioi.1 hp).ne'
    apply ContinuousAt.continuousWithinAt
    have hca : ContinuousAt (fun p : ℝ =>
        2 / p ^ 2 * (p * (∫ u in (1:ℝ)..p, h u) - ∫ u in (1:ℝ)..p, u * h u)) p := by
      have h1 := hcΦ p hp
      have h2 := hcΨ p hp
      have h3 : ContinuousAt (fun p : ℝ => 2 / p ^ 2) p :=
        continuousAt_const.div (continuousAt_id.pow 2) (by positivity)
      exact h3.mul ((continuousAt_id.mul h1).sub h2)
    refine hca.congr ?_
    filter_upwards [Ioi_mem_nhds (mem_Ioi.1 hp)] with q hq
    exact (heq' q hq).symm
  have hcont2 : ContinuousOn (fun u => u * h u) (Ioi 0) := continuousOn_id.mul hcont
  have hdΦ : ∀ q : ℝ, 0 < q → HasDerivAt (fun p => ∫ u in (1:ℝ)..p, h u) (h q) q := by
    intro q hq
    exact intervalIntegral.integral_hasDerivAt_right (hI2 1 q one_pos hq)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi q hq) (hcont.continuousAt (Ioi_mem_nhds hq))
  have hdΨ : ∀ q : ℝ, 0 < q →
      HasDerivAt (fun p => ∫ u in (1:ℝ)..p, u * h u) (q * h q) q := by
    intro q hq
    exact intervalIntegral.integral_hasDerivAt_right (f := fun u => u * h u)
      (hJ2 1 q one_pos hq)
      (hcont2.stronglyMeasurableAtFilter isOpen_Ioi q hq) (hcont2.continuousAt (Ioi_mem_nhds hq))
  intro p hp
  set a := min p 1 with ha
  set b := max p 1 with hb
  have ha0 : 0 < a := lt_min hp one_pos
  have hab : ∀ s ∈ Icc (0:ℝ) 1, a ≤ 1 + s * (p - 1) ∧ 1 + s * (p - 1) ≤ b := by
    intro s hs
    have h1 := min_le_left p 1
    have h2 := min_le_right p 1
    have h3 := le_max_left p 1
    have h4 := le_max_right p 1
    rcases le_total p 1 with hp1 | hp1
    · constructor
      · nlinarith [hs.1, hs.2]
      · nlinarith [hs.1, hs.2]
    · constructor
      · nlinarith [hs.1, hs.2]
      · nlinarith [hs.1, hs.2]
  set Φ : ℝ → ℝ := fun p => ∫ u in (1:ℝ)..p, h u with hΦ
  set Ψ : ℝ → ℝ := fun p => ∫ u in (1:ℝ)..p, u * h u with hΨ
  set Fn : ℝ → ℝ × ℝ := fun s => (Φ (1 + s * (p - 1)), Ψ (1 + s * (p - 1))) with hFn
  set Fd : ℝ → ℝ × ℝ := fun s => (h (1 + s * (p - 1)) * (p - 1),
    (1 + s * (p - 1)) * h (1 + s * (p - 1)) * (p - 1)) with hFd
  have hder : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt Fn (Fd s) s := by
    intro s hs
    have hq : 0 < 1 + s * (p - 1) := lt_of_lt_of_le ha0 (hab s hs).1
    have hin : HasDerivAt (fun s : ℝ => 1 + s * (p - 1)) (p - 1) s := by
      simpa using ((hasDerivAt_id s).mul_const (p - 1)).const_add 1
    have d1 : HasDerivAt (fun s : ℝ => Φ (1 + s * (p - 1))) (h (1 + s * (p - 1)) * (p - 1)) s :=
      HasDerivAt.comp s (hdΦ _ hq) hin
    have d2 : HasDerivAt (fun s : ℝ => Ψ (1 + s * (p - 1)))
        ((1 + s * (p - 1)) * h (1 + s * (p - 1)) * (p - 1)) s :=
      HasDerivAt.comp s (hdΨ _ hq) hin
    exact d1.prodMk d2
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := Fn) (f' := Fd)
    (K := |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2)) (a := 0) (b := 1)
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by simp [hFn, hΦ, hΨ])
    (by
      intro s hs
      have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
      obtain ⟨hq1, hq2⟩ := hab s hs'
      set q := 1 + s * (p - 1) with hqdef
      have hq : 0 < q := lt_of_lt_of_le ha0 hq1
      have hb1 : 1 ≤ b := le_max_right p 1
      set N := ‖Fn s‖ with hN
      have hN1 : |Φ q| ≤ N := by
        rw [hN, hFn]; exact le_max_left _ _
      have hN2 : |Ψ q| ≤ N := by
        rw [hN, hFn]; exact le_max_right _ _
      have hN0 : 0 ≤ N := norm_nonneg _
      have hC : |h q| ≤ 2 * (b + 1) / a ^ 2 * N := by
        have e1 : h q * q ^ 2 = 2 * (q * Φ q - Ψ q) := by
          rw [heq' q hq]; field_simp; rfl
        have e2 : |h q| * q ^ 2 = 2 * |q * Φ q - Ψ q| := by
          rw [← abs_of_pos (pow_pos hq 2), ← abs_mul, e1, abs_mul]; simp
        have e3 : |q * Φ q - Ψ q| ≤ (b + 1) * N := by
          calc |q * Φ q - Ψ q| ≤ |q * Φ q| + |Ψ q| := abs_sub _ _
            _ = q * |Φ q| + |Ψ q| := by rw [abs_mul, abs_of_pos hq]
            _ ≤ b * N + N := by
                have : q * |Φ q| ≤ b * N := mul_le_mul hq2 hN1 (abs_nonneg _) (by linarith)
                linarith
            _ = (b + 1) * N := by ring
        have e4 : |h q| * a ^ 2 ≤ |h q| * q ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hq1 2) (abs_nonneg _)
        have e5 : |h q| * a ^ 2 ≤ 2 * (b + 1) * N := by nlinarith
        have : 2 * (b + 1) / a ^ 2 * N = 2 * (b + 1) * N / a ^ 2 := by ring
        rw [this, le_div_iff₀ (pow_pos ha0 2)]
        exact e5
      have hC0 : 0 ≤ 2 * (b + 1) / a ^ 2 * N := le_trans (abs_nonneg _) hC
      have hK : |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2) * N
          = |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2 * N) := by ring
      rw [hK]
      have hpn : 0 ≤ |p - 1| := abs_nonneg _
      have t1 : |h q * (p - 1)| ≤ |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2 * N) := by
        rw [abs_mul]
        calc |h q| * |p - 1| ≤ (2 * (b + 1) / a ^ 2 * N) * |p - 1| :=
              mul_le_mul_of_nonneg_right hC hpn
          _ = |p - 1| * 1 * (2 * (b + 1) / a ^ 2 * N) := by ring
          _ ≤ |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2 * N) := by
              apply mul_le_mul_of_nonneg_right _ hC0
              apply mul_le_mul_of_nonneg_left _ hpn
              linarith
      have t2 : |q * h q * (p - 1)| ≤ |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2 * N) := by
        rw [abs_mul, abs_mul, abs_of_pos hq]
        calc q * |h q| * |p - 1| ≤ (b + 1) * (2 * (b + 1) / a ^ 2 * N) * |p - 1| := by
              apply mul_le_mul_of_nonneg_right _ hpn
              exact mul_le_mul (by linarith) hC (abs_nonneg _) (by linarith)
          _ = |p - 1| * (b + 1) * (2 * (b + 1) / a ^ 2 * N) := by ring
      show ‖Fd s‖ ≤ _
      rw [hFd]
      exact max_le t1 t2)
    1 ⟨zero_le_one, le_rfl⟩
  have hz1 : Φ p = 0 := by
    have := congrArg Prod.fst hz
    simpa [hFn] using this
  have hz2 : Ψ p = 0 := by
    have := congrArg Prod.snd hz
    simpa [hFn] using this
  rw [heq' p hp]
  show 2 / p ^ 2 * (p * Φ p - Ψ p) = 0
  rw [hz1, hz2]; simp

end WA307560

theorem OMA.solution : type_of% @OMA.S_mo_307560_c2.main := by
  intro g
  constructor
  · intro hs p hp
    have key := WA307560.homog (fun u => g u - WA307560.G u)
      (by
        intro p hp
        have := ((hs p hp).1).sub (WA307560.contG' p hp).intervalIntegrable
        convert this using 1
        funext u
        try simp only [Pi.sub_apply]
        ring)
      (by
        intro p hp
        have e : (fun u => (u - p) * (g u - WA307560.G u)) = fun u => (u - p) * g u - (u - p) * WA307560.G u := by
          funext u; ring
        rw [e, intervalIntegral.integral_sub (hs p hp).1 (WA307560.contG' p hp).intervalIntegrable,
          (hs p hp).2, WA307560.eqG p hp]
        ring) p hp
    have : g p = WA307560.G p := by linarith
    rw [this]; rfl
  · intro hg p hp
    have hEq : Set.EqOn (fun u => (u - p) * WA307560.G u) (fun u => (u - p) * g u) (Set.uIcc p 1) := by
      intro u hu
      have hu0 := WA307560.posU p hp hu
      have : g u = WA307560.G u := by rw [hg u hu0]; rfl
      simp only [this]
    refine ⟨?_, ?_⟩
    · exact (intervalIntegrable_congr (fun u hu => hEq (Set.uIoc_subset_uIcc hu))).1
        (WA307560.contG' p hp).intervalIntegrable
    · rw [← intervalIntegral.integral_congr hEq]
      have : g p = WA307560.G p := by rw [hg p hp]; rfl
      rw [this]
      exact WA307560.eqG p hp
