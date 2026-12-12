import OMAStatements.S_mo_308305
import Mathlib

-- Credit: @pankajarm
namespace OMA.S_mo_308305

open MeasureTheory Set Filter Topology

noncomputable instance finiteRestrictIcc :
    IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩

theorem uIcc01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

theorem sub_uIcc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : uIcc 0 x ⊆ Icc 0 1 := by
  rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2

theorem cont_L2 {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) :
    MemLp v 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  exact MemLp.of_bound (hv.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

theorem mul_cont_L2 {u v : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Icc (0:ℝ) 1)))
    (hv : ContinuousOn v (Icc 0 1)) :
    MemLp (fun x => u x * v x) 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine MemLp.of_le (hu.const_mul C)
    (hu.aestronglyMeasurable.mul (hv.aestronglyMeasurable measurableSet_Icc)) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
  have h1 := hC x hx
  have h0 : 0 ≤ ‖v x‖ := norm_nonneg _
  simp only [norm_mul, Real.norm_eq_abs] at h1 ⊢
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self C)) (abs_nonneg _)

theorem L2_ii {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc (0:ℝ) 1))) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume 0 x := by
  have hI : IntegrableOn f (Icc 0 1) := hf.integrable (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
    (hI.mono_set (Icc_subset_Icc le_rfl hx.2))

theorem ac_const (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem prim_ac {f' : ℝ → ℝ} (hf : MemLp f' 2 (volume.restrict (Icc (0:ℝ) 1))) (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ t in (0:ℝ)..x, f' t) 0 1 :=
  (ac_const c).add ((L2_ii hf (right_mem_Icc.2 zero_le_one)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp))

theorem prim_der {f' : ℝ → ℝ} (hf : MemLp f' 2 (volume.restrict (Icc (0:ℝ) 1))) (c : ℝ) :
    ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → HasDerivAt (fun x => c + ∫ t in (0:ℝ)..x, f' t) (f' x) x := by
  filter_upwards [(L2_ii hf (right_mem_Icc.2 zero_le_one)).ae_hasDerivAt_integral] with x hx hxI
  rw [uIcc01] at hx
  exact (hx hxI 0 (left_mem_Icc.2 zero_le_one)).const_add c

theorem ftc_ac {F F' : ℝ → ℝ} (hF : AbsolutelyContinuousOnInterval F 0 1)
    (hd : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → HasDerivAt F (F' x) x) :
    ∀ x ∈ Icc (0:ℝ) 1, ∫ t in (0:ℝ)..x, F' t = F x - F 0 := by
  intro x hx
  rw [← (hF.mono (by rw [uIcc01]; exact sub_uIcc hx)).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with t ht htx
  have : t ∈ Icc (0:ℝ) 1 := sub_uIcc hx (uIoc_subset_uIcc htx)
  exact (ht this).deriv.symm

theorem cont_of_rep {f f' : ℝ → ℝ} (hf : MemLp f' 2 (volume.restrict (Icc (0:ℝ) 1)))
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t) : ContinuousOn f (Icc 0 1) := by
  have h := (prim_ac hf (f 0)).continuousOn
  rw [uIcc01] at h
  exact h.congr hrep

theorem S_L2 : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → MemLp f 2 (volume.restrict (Icc (0:ℝ) 1))
  | 0, _, h => h
  | k + 1, _, ⟨_, hf', hrep⟩ => cont_L2 (cont_of_rep (S_L2 k _ hf') hrep)

theorem S_cont {k : ℕ} {f : ℝ → ℝ} (h : IsSobolev (k + 1) f) : ContinuousOn f (Icc 0 1) := by
  obtain ⟨f', hf', hrep⟩ := h
  exact cont_of_rep (S_L2 k _ hf') hrep

theorem S_congr : ∀ (k : ℕ) (f g : ℝ → ℝ), (∀ x ∈ Icc (0:ℝ) 1, f x = g x) →
    IsSobolev k f → IsSobolev k g
  | 0, f, g, he, h => by
    refine MemLp.ae_eq ?_ h
    exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall he)
  | k + 1, f, g, he, ⟨f', hf', hrep⟩ => by
    refine ⟨f', hf', fun x hx => ?_⟩
    rw [← he x hx, ← he 0 (left_mem_Icc.2 zero_le_one)]
    exact hrep x hx

theorem S_mono : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k f
  | 0, _, h => cont_L2 (S_cont h)
  | k + 1, _, ⟨f', hf', hrep⟩ => ⟨f', S_mono k f' hf', hrep⟩

theorem S_neg : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev k (fun x => -f x)
  | 0, _, h => h.neg
  | k + 1, f, ⟨f', hf', hrep⟩ => by
    refine ⟨fun x => -f' x, S_neg k f' hf', fun x hx => ?_⟩
    show -f x = -f 0 + ∫ t in (0:ℝ)..x, -f' t
    rw [intervalIntegral.integral_neg, hrep x hx]
    ring

theorem S_add : ∀ (k : ℕ) (f g : ℝ → ℝ), IsSobolev k f → IsSobolev k g →
    IsSobolev k (fun x => f x + g x)
  | 0, _, _, hf, hg => hf.add hg
  | k + 1, f, g, ⟨f', hf', hrepf⟩, ⟨g', hg', hrepg⟩ => by
    refine ⟨fun x => f' x + g' x, S_add k f' g' hf' hg', fun x hx => ?_⟩
    show f x + g x = (f 0 + g 0) + ∫ t in (0:ℝ)..x, (f' t + g' t)
    rw [intervalIntegral.integral_add (L2_ii (S_L2 k _ hf') hx) (L2_ii (S_L2 k _ hg') hx),
      hrepf x hx, hrepg x hx]
    ring

theorem prod_rep {u u' v v' : ℝ → ℝ} (hu' : MemLp u' 2 (volume.restrict (Icc (0:ℝ) 1)))
    (hu : ∀ x ∈ Icc (0:ℝ) 1, u x = u 0 + ∫ t in (0:ℝ)..x, u' t)
    (hv' : MemLp v' 2 (volume.restrict (Icc (0:ℝ) 1)))
    (hv : ∀ x ∈ Icc (0:ℝ) 1, v x = v 0 + ∫ t in (0:ℝ)..x, v' t) :
    ∀ x ∈ Icc (0:ℝ) 1, u x * v x = u 0 * v 0 + ∫ t in (0:ℝ)..x, (u' t * v t + u t * v' t) := by
  set U := fun x => u 0 + ∫ t in (0:ℝ)..x, u' t
  set V := fun x => v 0 + ∫ t in (0:ℝ)..x, v' t
  have hac : AbsolutelyContinuousOnInterval (fun x => U x * V x) 0 1 :=
    (prim_ac hu' (u 0)).fun_mul (prim_ac hv' (v 0))
  have hd : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 →
      HasDerivAt (fun x => U x * V x) (u' x * V x + U x * v' x) x := by
    filter_upwards [prim_der hu' (u 0), prim_der hv' (v 0)] with x h1 h2 hx
    exact (h1 hx).mul (h2 hx)
  intro x hx
  have h := ftc_ac hac hd x hx
  have e0 : U 0 * V 0 = u 0 * v 0 := by simp [U, V]
  have ex : U x * V x = u x * v x := by rw [hu x hx, hv x hx]
  have hcongr : ∫ t in (0:ℝ)..x, (u' t * V t + U t * v' t) =
      ∫ t in (0:ℝ)..x, (u' t * v t + u t * v' t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI := sub_uIcc hx ht
    simp only [U, V]
    rw [← hu t htI, ← hv t htI]
  rw [← hcongr, h, e0, ex]
  ring

theorem S_prod : ∀ (k : ℕ) (u v : ℝ → ℝ), IsSobolev k u → IsSobolev (k + 1) v →
    IsSobolev k (fun x => u x * v x)
  | 0, _, _, hu, hv => mul_cont_L2 hu (S_cont hv)
  | k + 1, u, v, ⟨u', hu', hrepu⟩, ⟨v', hv', hrepv⟩ => by
    have huk : IsSobolev (k + 1) u := ⟨u', hu', hrepu⟩
    have hvk : IsSobolev (k + 1) v := S_mono (k + 1) v ⟨v', hv', hrepv⟩
    refine ⟨fun x => u' x * v x + u x * v' x,
      S_add k _ _ (S_prod k u' v hu' hvk) (S_prod k u v' (S_mono k u huk) hv'), ?_⟩
    exact prod_rep (S_L2 k _ hu') hrepu (S_L2 (k + 1) _ hv') hrepv

theorem S_alg (k : ℕ) (u v : ℝ → ℝ) (hu : IsSobolev (k + 1) u) (hv : IsSobolev (k + 1) v) :
    IsSobolev (k + 1) (fun x => u x * v x) := by
  obtain ⟨u', hu', hrepu⟩ := hu
  obtain ⟨v', hv', hrepv⟩ := hv
  have huk : IsSobolev (k + 1) u := ⟨u', hu', hrepu⟩
  have hvk : IsSobolev (k + 1) v := ⟨v', hv', hrepv⟩
  have h2 : IsSobolev k (fun x => u x * v' x) :=
    S_congr k _ _ (fun x _ => mul_comm (v' x) (u x)) (S_prod k v' u hv' huk)
  refine ⟨fun x => u' x * v x + u x * v' x, S_add k _ _ (S_prod k u' v hu' hvk) h2, ?_⟩
  exact prod_rep (S_L2 k _ hu') hrepu (S_L2 k _ hv') hrepv

theorem ac_inv {G : ℝ → ℝ} {m : ℝ} (hG : AbsolutelyContinuousOnInterval G 0 1) (hm : 0 < m)
    (hGm : ∀ x ∈ uIcc (0:ℝ) 1, m ≤ G x) :
    AbsolutelyContinuousOnInterval (fun x => (G x)⁻¹) 0 1 := by
  unfold AbsolutelyContinuousOnInterval at hG ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using hG.const_mul (m⁻¹ * m⁻¹))
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg (fun i hi => dist_nonneg)
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum]
  gcongr with i hi
  have ha := hGm _ (hE.1 i hi).1
  have hb := hGm _ (hE.1 i hi).2
  set a := G (E.2 i).1
  set b := G (E.2 i).2
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  rw [Real.dist_eq, Real.dist_eq, inv_sub_inv ha0.ne' hb0.ne', abs_div,
    abs_of_pos (mul_pos ha0 hb0), abs_sub_comm, div_eq_mul_inv, mul_comm]
  gcongr
  rw [mul_inv]
  gcongr

theorem inv_rep {g g' : ℝ → ℝ} (hg' : MemLp g' 2 (volume.restrict (Icc (0:ℝ) 1)))
    (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = g 0 + ∫ t in (0:ℝ)..x, g' t)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x) :
    ∀ x ∈ Icc (0:ℝ) 1, (g x)⁻¹ = (g 0)⁻¹ + ∫ t in (0:ℝ)..x, -(g' t * ((g t)⁻¹ * (g t)⁻¹)) := by
  set G := fun x => g 0 + ∫ t in (0:ℝ)..x, g' t
  have hGg : ∀ x ∈ Icc (0:ℝ) 1, G x = g x := fun x hx => (hg x hx).symm
  have hGc : ContinuousOn G (Icc 0 1) := by
    have h := (prim_ac hg' (g 0)).continuousOn
    rwa [uIcc01] at h
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hGc
  have hm : 0 < G x0 := by rw [hGg x0 hx0]; exact hpos x0 hx0
  have hac : AbsolutelyContinuousOnInterval (fun x => (G x)⁻¹) 0 1 :=
    ac_inv (prim_ac hg' (g 0)) hm (fun x hx => by rw [uIcc01] at hx; exact hmin hx)
  have hd : ∀ᵐ x, x ∈ Icc (0:ℝ) 1 → HasDerivAt (fun x => (G x)⁻¹) (-(g' x) / (G x) ^ 2) x := by
    filter_upwards [prim_der hg' (g 0)] with x h1 hx
    exact (h1 hx).inv (by rw [show g 0 + ∫ t in (0:ℝ)..x, g' t = g x from hGg x hx]; exact (hpos x hx).ne')
  intro x hx
  have h := ftc_ac hac hd x hx
  have hcongr : ∫ t in (0:ℝ)..x, -(g' t) / (G t) ^ 2 =
      ∫ t in (0:ℝ)..x, -(g' t * ((g t)⁻¹ * (g t)⁻¹)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI := sub_uIcc hx ht
    simp only
    rw [hGg t htI]
    have := (hpos t htI).ne'
    field_simp
  rw [← hcongr, h]
  rw [hGg x hx, hGg 0 (left_mem_Icc.2 zero_le_one)]
  ring

theorem S_inv : ∀ (k : ℕ) (g : ℝ → ℝ), IsSobolev (k + 1) g →
    (∀ x ∈ Icc (0:ℝ) 1, 0 < g x) → IsSobolev (k + 1) (fun x => (g x)⁻¹)
  | 0, g, ⟨g', hg', hrep⟩, hpos => by
    refine ⟨fun x => -(g' x * ((g x)⁻¹ * (g x)⁻¹)), ?_, inv_rep hg' hrep hpos⟩
    have hc : ContinuousOn (fun x => (g x)⁻¹ * (g x)⁻¹) (Icc 0 1) := by
      have h1 : ContinuousOn (fun x => (g x)⁻¹) (Icc 0 1) :=
        (cont_of_rep hg' hrep).inv₀ (fun x hx => (hpos x hx).ne')
      exact h1.mul h1
    exact (mul_cont_L2 hg' hc).neg
  | k + 1, g, ⟨g', hg', hrep⟩, hpos => by
    have hgk : IsSobolev (k + 1) g := S_mono (k + 1) g ⟨g', hg', hrep⟩
    have hinv := S_inv k g hgk hpos
    have hsq := S_alg k _ _ hinv hinv
    refine ⟨fun x => -(g' x * ((g x)⁻¹ * (g x)⁻¹)), ?_,
      inv_rep (S_L2 (k + 1) _ hg') hrep hpos⟩
    exact S_neg (k + 1) _ (S_alg k g' _ hg' hsq)

end OMA.S_mo_308305

theorem OMA.solution : type_of% @OMA.S_mo_308305.main := fun k g hg hpos =>
  OMA.S_mo_308305.S_inv k g hg hpos
