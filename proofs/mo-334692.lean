import OMAStatements.S_mo_334692
import Mathlib

namespace W275_334692

open MeasureTheory Set OMA.S_mo_334692

lemma K_pos {t : ℝ} (ht : 0 < t) : 0 < trigammaKernel t := by
  unfold trigammaKernel
  have h1 : Real.exp (-t) < 1 := by
    have := Real.exp_lt_exp.mpr (show -t < 0 by linarith); simpa using this
  have h2 : 0 < 1 - Real.exp (-t) := by linarith
  have h3 : (1 + t) * Real.exp (-t) < 1 := by
    have := Real.add_one_lt_exp (ne_of_gt ht)
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos (-t)
    nlinarith
  apply div_pos <;> nlinarith

lemma K_le_one {t : ℝ} (ht : 0 < t) : trigammaKernel t ≤ 1 := by
  unfold trigammaKernel
  have h1 : Real.exp (-t) < 1 := by
    have := Real.exp_lt_exp.mpr (show -t < 0 by linarith); simpa using this
  have h2 : 0 < (1 - Real.exp (-t)) ^ 2 := by
    have : 0 < 1 - Real.exp (-t) := by linarith
    positivity
  rw [div_le_one h2]
  have h4 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have hpos := Real.exp_pos (-t)
  have he : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith

lemma K_meas : Measurable trigammaKernel := by
  unfold trigammaKernel
  fun_prop

lemma integrable_I {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * t) * trigammaKernel t) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hx) ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ => Real.exp (-x * t)).mul K_meas).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have hK := K_pos ht
    have hK1 := K_le_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hK.le)]
    have := Real.exp_pos (-x * t)
    nlinarith

lemma I_nonneg (x : ℝ) : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * trigammaKernel t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact mul_nonneg (Real.exp_pos _).le (K_pos ht).le

lemma I_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-b * t) * trigammaKernel t) <
      ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * trigammaKernel t := by
  rw [← sub_pos, ← integral_sub (integrable_I ha) (integrable_I (ha.trans hab))]
  have hpos : ∀ t ∈ Ioi (0 : ℝ),
      0 < Real.exp (-a * t) * trigammaKernel t - Real.exp (-b * t) * trigammaKernel t := by
    intro t ht
    have hK := K_pos ht
    have : Real.exp (-b * t) < Real.exp (-a * t) := by
      rw [Real.exp_lt_exp]; have : (0 : ℝ) < t := ht; nlinarith
    nlinarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ (Function.support fun t =>
        Real.exp (-a * t) * trigammaKernel t - Real.exp (-b * t) * trigammaKernel t) ∩ Ioi 0 :=
      fun t ht => ⟨(hpos t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall (fun t ht => (hpos t ht).le)
  · exact (integrable_I ha).sub (integrable_I (ha.trans hab))

lemma tg_pos {x : ℝ} (hx : 0 < x) : 0 < trigamma x := by
  unfold trigamma
  have := I_nonneg x
  positivity

end W275_334692

open W275_334692 OMA.S_mo_334692 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_334692.main := by
  intro k N α γ φ hα hγ hφ hφ1 S R
  have hS : 0 < S := Finset.sum_pos (fun i _ => hγ i) Finset.univ_nonempty
  refine ⟨tg_pos hS, ?_⟩
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inl hk
    right
    have hlt : ∀ i, γ i < S := by
      intro i
      have hne : (⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin (k+1)) ≠ i := by
        intro he
        have := congrArg Fin.val he
        simp only at this
        split_ifs at this with h0 <;> omega
      calc γ i < γ i + γ ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩ := by linarith [hγ ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩]
        _ = ∑ j ∈ {i, ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩}, γ j := by
          rw [Finset.sum_pair (Ne.symm hne)]
        _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => (hγ j).le)
    set Q := trigamma S with hQ
    set T := ∑ j, R j with hT
    have hP : ∀ i, 0 < trigamma (γ i) := fun i => tg_pos (hγ i)
    have hQpos : 0 < Q := tg_pos hS
    have hlt1 : ∀ i, Q / trigamma (γ i) < γ i / S := by
      intro i
      rw [div_lt_div_iff₀ (hP i) hS]
      have e1 : Q * S = 1 + ∫ t in Ioi (0 : ℝ), Real.exp (-S * t) * trigammaKernel t := by
        rw [hQ]; unfold trigamma; field_simp
      have e2 : γ i * trigamma (γ i) =
          1 + ∫ t in Ioi (0 : ℝ), Real.exp (-(γ i) * t) * trigammaKernel t := by
        unfold trigamma; have := hγ i; field_simp
      rw [e1, e2]
      have := I_strict (hγ i) (hlt i)
      linarith
    have hsum : ∑ i, Q / trigamma (γ i) < 1 := by
      calc ∑ i, Q / trigamma (γ i) < ∑ i, γ i / S :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt1 i)
        _ = 1 := by rw [← Finset.sum_div]; exact div_self hS.ne'
    have hR : ∀ i, R i = Q / trigamma (γ i) * T := by
      intro i
      have := h i
      have hp := (hP i).ne'
      field_simp
      linarith
    have hT0 : T = 0 := by
      by_contra hne
      have : T = (∑ i, Q / trigamma (γ i)) * T := by
        rw [Finset.sum_mul]
        conv_lhs => rw [hT]
        exact Finset.sum_congr rfl (fun i _ => hR i)
      have h1 : ∑ i, Q / trigamma (γ i) = 1 := by
        have := mul_right_cancel₀ hne (this.symm.trans (one_mul T).symm)
        exact this
      linarith
    refine ⟨hT0, fun i => ?_⟩
    have := hR i
    rw [hT0, mul_zero] at this
    have hRi : α i + ∑ n, φ n i - γ i = 0 := this
    linarith
  · rintro (hk | ⟨hT, hg⟩)
    · subst hk
      intro i
      fin_cases i
      simp [S, R]
    · intro i
      have hRi : R i = 0 := by
        show α i + ∑ n, φ n i - γ i = 0
        rw [← hg i]; ring
      rw [hRi, hT]; ring

