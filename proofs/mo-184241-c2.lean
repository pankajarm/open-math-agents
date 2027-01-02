import OMAStatements.S_mo_184241_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_184241_c2 Filter MeasureTheory Set
open scoped Topology ContDiff

private theorem sa : ContDiff ℝ ∞ a := by unfold a; fun_prop
private theorem sb : ContDiff ℝ ∞ b := by unfold b; fun_prop

private theorem coef (x y : ℝ) :
    y^2 ≤ ((1 + Real.smoothTransition x) * y)^2 ∧
      ((1 + Real.smoothTransition x) * y)^2 ≤ 4*y^2 := by
  have hl := Real.smoothTransition.nonneg x
  have hu := Real.smoothTransition.le_one x
  rw [mul_pow]
  constructor
  · simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (1+Real.smoothTransition x)^2
        by nlinarith) (sq_nonneg y)
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y)

private theorem bounds (p u : V) : ‖u‖ ≤ speed p u ∧ speed p u ≤ 3*‖u‖ := by
  have ha := coef p.1 u.2.1
  have hb := coef (-1-p.1) u.2.2
  have hu : ‖u‖ = max |u.1| (max |u.2.1| |u.2.2|) := by
    simp only [Prod.norm_def, Real.norm_eq_abs]
  unfold speed
  have nn : 0 ≤ dot (frame p.1 u) (frame p.1 u) := by
    simp only [frame,dot,← sq]
    positivity
  rw [Real.le_sqrt (norm_nonneg _) nn, Real.sqrt_le_iff]
  simp only [dot,frame,a,b,← sq]
  constructor
  · rw [hu]
    rcases max_choice |u.1| (max |u.2.1| |u.2.2|) with h|h
    · rw [h,sq_abs]; nlinarith
    · rw [h]
      rcases max_choice |u.2.1| |u.2.2| with e|e <;> rw [e,sq_abs] <;> nlinarith
  · refine ⟨by positivity,?_⟩
    obtain ⟨hx,hy,hz⟩ : |u.1| ≤ ‖u‖ ∧ |u.2.1| ≤ ‖u‖ ∧ |u.2.2| ≤ ‖u‖ := by
      simpa only [max_le_iff] using (show max |u.1| (max |u.2.1| |u.2.2|) ≤ ‖u‖ from hu.ge)
    rw [abs_le] at hx hy hz
    nlinarith

private theorem path_integrable {c : ℝ → V} (hc : ContDiff ℝ 1 c) :
    IntervalIntegrable (fun t => speed (c t) (deriv c t)) volume 0 1 := by
  have hc' := hc.continuous_deriv le_rfl
  have h := hc.continuous
  have ha := sa.continuous
  have hb := sb.continuous
  apply Continuous.intervalIntegrable
  unfold speed frame dot
  fun_prop

private theorem compareD (p q : V) : dist p q ≤ d p q ∧ d p q ≤ 3*dist p q := by
  let c : ℝ → V := fun t => p + t • (q-p)
  have hc : ContDiff ℝ 1 c := by unfold c; fun_prop
  have h0 : c 0 = p := by simp [c]
  have h1 : c 1 = q := by simp [c]
  have hv (t : ℝ) : deriv c t = q-p := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (q-p)).const_add p).deriv
  let X := {r : ℝ | ∃ g : ℝ → V, ContDiff ℝ 1 g ∧ g 0 = p ∧ g 1 = q ∧ length g = r}
  have mem : length c ∈ X := ⟨c,hc,h0,h1,rfl⟩
  have lower : dist p q ∈ lowerBounds X := by
    rintro _ ⟨g,hg,hp,hq,rfl⟩
    have hl := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
      hg.continuous.continuousOn (hg.differentiable one_ne_zero).differentiableOn
      (ae_of_all _ fun t _ => (bounds (g t) (deriv g t)).1) (path_integrable hg)
    rw [dist_comm,dist_eq_norm,← hq,← hp]
    exact hl
  refine ⟨le_csInf ⟨_,mem⟩ lower, (csInf_le (show BddBelow X from ⟨_,lower⟩) mem).trans ?_⟩
  have upper := intervalIntegral.integral_mono_on zero_le_one (path_integrable hc)
    (intervalIntegrable_const (c := 3*‖q-p‖)) (fun t _ => by rw [hv]; exact (bounds _ _).2)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at upper
  rw [dist_comm,dist_eq_norm]
  exact upper

private theorem frameDeriv (x : ℝ) (u v : V) :
    deriv (fun t => frame (x+t*u.1) v) 0 =
      (0,deriv a x*u.1*v.2.1,deriv b x*u.1*v.2.2) := by
  have hx : HasDerivAt (fun t => x+t*u.1) u.1 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const u.1).const_add x)
  have ha := (sa.differentiable (by simp) (x+0*u.1)).hasDerivAt
  have hb := (sb.differentiable (by simp) (x+0*u.1)).hasDerivAt
  have h := ((hasDerivAt_const (0 : ℝ) v.1).prodMk
    (((ha.comp 0 hx).mul_const v.2.1).prodMk ((hb.comp 0 hx).mul_const v.2.2))).deriv
  simpa only [Function.comp_def,zero_mul,add_zero,frame] using h

private theorem leftEnd (x : ℝ) (hx : x < 0) : ∀ᶠ t in 𝓝 x, a t = 1 := by
  filter_upwards [gt_mem_nhds hx] with t ht
  simp [a, Real.smoothTransition.zero_of_nonpos ht.le]

private theorem rightEnd (x : ℝ) (hx : -1 < x) : ∀ᶠ t in 𝓝 x, b t = 1 := by
  filter_upwards [lt_mem_nhds hx] with t ht
  simp [b, Real.smoothTransition.zero_of_nonpos (by linarith : -1-t ≤ 0)]

private theorem turning {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℝ) (h : f x ≠ f y) :
    ∃ r, deriv f r ≠ 0 := by
  by_contra! he
  exact h (is_const_of_deriv_eq_zero (hf.differentiable (by simp)) he x y)

private theorem noField (F : V → V) (hf : parallel F) : ∀ p, F p = 0 := by
  rintro ⟨x,y,z⟩
  have along (u v y z : ℝ) : F (u,y,z) = F (v,y,z) :=
    is_const_of_deriv_eq_zero (f := fun t => F (t,y,z))
      (fun t => (hf t y z).1.differentiableAt) (fun t => (hf t y z).1.deriv) u v
  obtain ⟨r,hr⟩ := turning sa 0 1 (by norm_num [a])
  obtain ⟨s,hs⟩ := turning sb (-1) (-2) (by norm_num [b])
  have ea : a =ᶠ[𝓝 (-1)] fun _ => 1 := leftEnd _ (by norm_num)
  have eb : b =ᶠ[𝓝 0] fun _ => 1 := rightEnd _ (by norm_num)
  have da : deriv a (-1) = 0 := by rw [ea.deriv_eq]; simp
  have db : deriv b 0 = 0 := by rw [eb.deriv_eq]; simp
  have h1 := (hf r y z).2.1.deriv
  have h2 := (hf s y z).2.2.deriv
  rw [show (fun t => F (r,t,z)) = (fun t => F (-1,t,z)) from
    funext fun t => along _ _ _ _, (hf (-1) y z).2.1.deriv, along r x y z] at h1
  rw [show (fun t => F (s,y,t)) = (fun t => F (0,y,t)) from
    funext fun t => along _ _ _ _, (hf 0 y z).2.2.deriv, along s x y z] at h2
  have u := congrArg Prod.fst h1
  have v := congrArg (fun w : V => w.2.1) h1
  have w := congrArg Prod.fst h2
  simp [omega,da,db,hr,hs,eq_comm (a := (0:ℝ))] at u v w
  exact Prod.ext v (Prod.ext u w)

theorem OMA.solution : type_of% @OMA.S_mo_184241_c2.main := by
  refine ⟨sa,sb,?_,bounds,compareD,?_,?_,?_,noField⟩
  · intro x
    rcases lt_or_ge x 0 with hx|hx
    · exact Or.inl (leftEnd x hx)
    · exact Or.inr (rightEnd x (by linarith))
  · intro f hf
    have hc : CauchySeq f := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N,hN⟩ := hf ε hε
      exact ⟨N,fun i hi j hj => lt_of_le_of_lt (compareD _ _).1 (hN i hi j hj)⟩
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨p,Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hp (ε/3) (by linarith)] with n hn
    have h0 := dist_nonneg.trans (compareD (f n) p).1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
    linarith [(compareD (f n) p).2]
  · intro x u v w
    simp only [omega,dot]
    ring
  · intro x u v
    rw [frameDeriv,frameDeriv]
    ext <;> simp [omega,frame] <;> ring
