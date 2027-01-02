import OMAStatements.S_mo_344324_c2

open OMA.S_mo_344324_c2
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AnnulusPaths

private theorem join {s t u : ℝ} {v : ℝ → ℝ} (hs : s ≤ u) (ht : u ≤ t)
    (h : IntegrableOn v (Icc s t)) :
    (∫ x in s..u, v x) + (∫ x in u..t, v x) = ∫ x in s..t, v x := by
  apply intervalIntegral.integral_add_adjacent_intervals
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs]
    exact h.mono_set (Icc_subset_Icc le_rfl ht)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact h.mono_set (Icc_subset_Icc hs le_rfl)

private theorem bound {F v : ℝ → ℝ} (E : Finset ℝ) {s t : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn F (Icc s t)) (hv : IntegrableOn v (Icc s t))
    (hd : ∀ x ∈ Ioo s t, x ∉ E → ∃ z : ℝ, HasDerivAt F z x ∧ z ≤ v x) :
    F t - F s ≤ ∫ x in s..t, v x := by
  classical
  induction E using Finset.induction_on generalizing s t with
  | empty =>
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := deriv F) hst hc _ hv
    · intro x hx
      obtain ⟨z,d,h⟩ := hd x hx (by simp)
      rw [d.deriv]
      exact h
    · intro x hx
      obtain ⟨z,d,_⟩ := hd x hx (by simp)
      rw [d.deriv]
      exact d.hasDerivWithinAt
  | @insert u E _ ih =>
    by_cases hu : u ∈ Ioo s t
    · have l := Icc_subset_Icc (a₁ := s) le_rfl hu.2.le
      have r := Icc_subset_Icc (b₂ := t) hu.1.le le_rfl
      have h1 := ih hu.1.le (hc.mono l) (hv.mono_set l)
        (fun x hx hxE => hd x ⟨hx.1,hx.2.trans hu.2⟩
          (by simpa only [Finset.mem_insert,not_or] using And.intro hx.2.ne hxE))
      have h2 := ih hu.2.le (hc.mono r) (hv.mono_set r)
        (fun x hx hxE => hd x ⟨hu.1.trans hx.1,hx.2⟩
          (by simpa only [Finset.mem_insert,not_or] using And.intro hx.1.ne' hxE))
      rw [← join hu.1.le hu.2.le hv]
      linarith
    · apply ih hst hc hv
      intro x hx hxE
      exact hd x hx (by simp only [Finset.mem_insert,not_or]; exact ⟨by rintro rfl; contradiction,hxE⟩)

private def F (b r : ℝ) := √(r^2-b^2) - b * arctan (√(r^2-b^2)/b)

private theorem fr {b r : ℝ} (hb : 0 < b) (h : b < r) :
    HasDerivAt (F b) (√(r^2-b^2)/r) r := by
  have hd : 0 < r^2 - b^2 := by nlinarith
  have hr := hb.trans h
  have e : HasDerivAt (fun x => √(x^2-b^2)) (r / √(r^2-b^2)) r := by
    apply (((hasDerivAt_id' r).pow 2).sub_const (b^2) |>.sqrt hd.ne').congr_deriv
    norm_num
    ring
  apply (e.sub ((e.div_const b).arctan.const_mul b)).congr_deriv
  have he : 1 + (√(r^2-b^2)/b)^2 = r^2/b^2 := by
    rw [div_pow,Real.sq_sqrt hd.le]
    field_simp
    ring
  rw [he]
  have hu := Real.sqrt_pos.mpr hd
  field_simp
  rw [Real.sq_sqrt hd.le]

private theorem fb {b r : ℝ} (hb : 0 < b) (h : b < r) :
    HasDerivAt (fun x => F x r) (-arctan (√(r^2-b^2)/b)) b := by
  have hd : 0 < r^2 - b^2 := by nlinarith
  have hr := hb.trans h
  have e : HasDerivAt (fun x => √(r^2-x^2)) (-b / √(r^2-b^2)) b := by
    apply ((((hasDerivAt_id' b).pow 2).const_sub (r^2)).sqrt hd.ne').congr_deriv
    norm_num
    ring
  apply (e.sub ((hasDerivAt_id' b).mul (e.div (hasDerivAt_id' b) hb.ne').arctan)).congr_deriv
  have he : 1 + (√(r^2-b^2)/b)^2 = r^2/b^2 := by
    rw [div_pow,Real.sq_sqrt hd.le]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [he]
  have hu := Real.sqrt_pos.mpr hd
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

private theorem fc {b : ℝ} (hb : 0 < b) (r : ℝ) :
    ContinuousAt (fun u => F u r) b := by
  unfold F
  have h : ContinuousAt (fun u => √(r^2-u^2)/u) b :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt.div continuousAt_id hb.ne'
  exact (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt.sub
    (continuousAt_id.mul (Real.continuous_arctan.continuousAt.comp h))

private theorem fst {b r : ℝ} (hb : 0 < b) (h : b < r) (u v e j : ℝ)
    (he : e^2 = 1) (hj : j^2 = 1) :
    e*b*v + j*(√(r^2-b^2)/r*u) ≤ √(u^2+(r*v)^2) := by
  have hd : 0 < r^2 - b^2 := by nlinarith
  have hr := hb.trans h
  let a := e*b/r
  let c := j*√(r^2-b^2)/r
  have heq : a^2+c^2 = 1 := by
    unfold a c
    rw [div_pow,div_pow,mul_pow,he,mul_pow,hj,Real.sq_sqrt hd.le]
    field_simp
    ring
  rw [show e*b*v+j*(√(r^2-b^2)/r*u) = a*(r*v)+c*u by unfold a c; field_simp]
  apply le_trans (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (a*(r*v)+c*u)^2+(a*u-c*(r*v))^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (a^2+c^2)*(u^2+(r*v)^2) := by ring
    _ = _ := by rw [heq,one_mul]

private theorem segment {r θ : ℝ → ℝ} {s t b : ℝ} (E : Finset ℝ) (hst : s ≤ t)
    (hr : ContinuousOn r (Icc s t)) (hq : ContinuousOn θ (Icc s t))
    (hb : 0 < b) (hrt : ∀ x ∈ Icc s t, b < r x)
    (hi : IntegrableOn (speed r θ) (Icc s t))
    (hp : ∀ x ∈ Ioo s t, x ∉ E → DifferentiableAt ℝ r x ∧ DifferentiableAt ℝ θ x)
    {e j : ℝ} (he : e^2 = 1) (hj : j^2 = 1) :
    (e*b*θ t + j*F b (r t)) - (e*b*θ s + j*F b (r s)) ≤ arcLength r θ s t := by
  apply bound (F := fun x => e*b*θ x + j*F b (r x)) E hst _ hi
  · intro x hx hE
    obtain ⟨u,v⟩ := hp x hx hE
    have h := hrt x (Ioo_subset_Icc_self hx)
    refine ⟨_,(v.hasDerivAt.const_mul (e*b)).add
      (((fr hb h).comp x u.hasDerivAt).const_mul j),?_⟩
    exact fst hb h _ _ _ _ he hj
  · have f : Continuous (F b) := by unfold F; fun_prop
    exact (continuousOn_const.mul hq).add (continuousOn_const.mul (f.comp_continuousOn hr))

private theorem angleBound {s t α : ℝ} (hu : 2*α ≤ π)
    (h : ∃ k : ℤ, t-s = 2*α + 2*π*k) :
    ∃ e : ℝ, e^2 = 1 ∧ 2*α ≤ e*(t-s) := by
  obtain ⟨k,hk⟩ := h
  rcases le_or_gt 0 k with hk0|hk0
  · refine ⟨1,one_pow _,?_⟩
    rw [hk,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · refine ⟨-1,by norm_num,?_⟩
    have hk1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [hk]
    nlinarith [Real.pi_pos]

private theorem basicLower {r θ : ℝ → ℝ} {s t α R : ℝ}
    (hu : 2*α ≤ π) (hc : competitor R α s t r θ) :
    ∃ u ∈ Icc s t, (∀ x ∈ Icc s t, r u ≤ r x) ∧
      2 * (α * r u + F (r u) R) ≤ arcLength r θ s t := by
  obtain ⟨hst,hr,hq,hb,hs,ht,hk,hi,E,hp⟩ := hc
  obtain ⟨e,he,hθ⟩ := angleBound hu hk
  obtain ⟨u,hu',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst) hr
  refine ⟨u,hu',fun _ h => hm h,?_⟩
  have ha := hu'.1
  have hz := hu'.2
  have hp0 : 0 < r u := lt_of_lt_of_le zero_lt_one (hb _ hu').1
  let G (b : ℝ) := 2 * (α*b + F b R - F b (r u))
  have ge : ContinuousAt G (r u) :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id |>.add (fc hp0 R)).sub
      (fc hp0 (r u)))
  suffices G (r u) ≤ arcLength r θ s t by simpa [G,F] using this
  apply le_of_tendsto (ge.continuousWithinAt (s := Iio (r u))).tendsto
  filter_upwards [Ioo_mem_nhdsLT hp0] with b hb'
  have hb0 := hb'.1
  have hl : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hz
  have hr' : Icc u t ⊆ Icc s t := Icc_subset_Icc ha le_rfl
  have l := segment E ha (hr.mono hl) (hq.mono hl) hb0
    (fun x hx => hb'.2.trans_le (hm (hl hx))) (hi.mono_set hl)
    (fun x hx => hp x ⟨hx.1,hx.2.trans_le hz⟩) he (show (-1:ℝ)^2=1 by norm_num)
  have r' := segment E hz (hr.mono hr') (hq.mono hr') hb0
    (fun x hx => hb'.2.trans_le (hm (hr' hx))) (hi.mono_set hr')
    (fun x hx => hp x ⟨ha.trans_lt hx.1,hx.2⟩) he (show (1:ℝ)^2=1 by norm_num)
  rw [hs] at l
  rw [ht] at r'
  rw [arcLength,← join ha hz hi]
  unfold arcLength at l r'
  unfold G
  linarith [mul_le_mul_of_nonneg_left hθ hb0.le]

private theorem osq (a : ℝ) : outer a ^ 2 = 1+a^2 := Real.sq_sqrt (by positivity)
private theorem opos (a : ℝ) : 0 < outer a := by unfold outer; positivity

private theorem shell {a m : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m) (hU : m ≤ outer a) :
    a ≤ arctan a*m + F m (outer a) := by
  let g (x : ℝ) := arctan a*x + F x (outer a)
  have h0 : g 1 = a := by
    simp [g,F,osq,Real.sqrt_sq ha]
  have co : ContinuousOn g (Icc 1 m) := by
    intro x hx
    have hp : 0 < x := zero_lt_one.trans_le hx.1
    exact ((continuousAt_const.mul continuousAt_id).add (fc hp _)).continuousWithinAt
  have d : ∀ x ∈ interior (Icc 1 m),
      ∃ z : ℝ, HasDerivAt g z x ∧ 0 ≤ z := by
    rw [interior_Icc]
    intro x hx
    have hp : 0 < x := zero_lt_one.trans hx.1
    refine ⟨_,((hasDerivAt_id' x).const_mul (arctan a)).add
      (fb hp (hx.2.trans_le hU)),?_⟩
    rw [mul_one,← sub_eq_add_neg,sub_nonneg]
    apply Real.arctan_mono
    rw [div_le_iff₀ hp]
    apply le_trans _ (show a ≤ a*x by nlinarith [hx.1])
    rw [osq,Real.sqrt_le_iff]
    exact ⟨ha,by nlinarith [hx.1]⟩
  have mono : MonotoneOn g (Icc 1 m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) co
    · intro x hx
      obtain ⟨z,hz,_⟩ := d x hx
      exact hz.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨z,hz,h⟩ := d x hx
      rwa [hz.deriv]
  calc
    _ = g 1 := h0.symm
    _ ≤ g m := mono (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm) hm

private theorem estimate {a b : ℝ} (ha : 0 < a) (hu : 2*(b+arctan a) ≤ π)
    {r θ : ℝ → ℝ} {s t : ℝ} (hc : competitor (outer a) (b+arctan a) s t r θ) :
    ∃ u ∈ Icc s t, (∀ x ∈ Icc s t, r u ≤ r x) ∧
      2*(a+b*r u) ≤ arcLength r θ s t := by
  obtain ⟨u,hu',hm,h⟩ := basicLower hu hc
  have hx := hc.2.2.2.1 _ hu'
  exact ⟨u,hu',hm,by linarith [shell ha.le hx.1 hx.2]⟩

private theorem glue {g p q h : ℝ → ℝ} {b : ℝ}
    (hl : ∀ t ≤ b, g t = p t) (hr : ∀ t ≥ b, g t = q t)
    (dl : ∀ t ≤ b, HasDerivAt p (h t) t)
    (dr : ∀ t ≥ b, HasDerivAt q (h t) t)
    (t : ℝ) : HasDerivAt g (h t) t := by
  have l (a : t ≤ b) : HasDerivWithinAt g (h t) (Iic b) t :=
    (dl _ a).hasDerivWithinAt.congr hl (hl _ a)
  have r (a : b ≤ t) : HasDerivWithinAt g (h t) (Ici b) t :=
    (dr _ a).hasDerivWithinAt.congr hr (hr _ a)
  rcases lt_trichotomy t b with a|a|a
  · exact (l a.le).hasDerivAt (Iic_mem_nhds a)
  · have z := (l a.le).union (r a.ge)
    rw [Iic_union_Ici] at z
    exact hasDerivWithinAt_univ.mp z
  · exact (r a.le).hasDerivAt (Ici_mem_nhds a)

private theorem flat {g h : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (h t) t)
    (hz : h 0 = 0) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (fun x => g (run b x)) (h (run b t)) t := by
  let right (x : ℝ) := max (x-b) 0
  have l (x : ℝ) (hx : x ≤ -b) : run b x = x+b := by
    unfold run
    split_ifs <;> linarith
  have r (x : ℝ) (hx : -b ≤ x) : run b x = right x := by
    unfold run right
    rw [if_neg (not_lt_of_ge hx)]
    split
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  have hd' (x : ℝ) : HasDerivAt (fun y => g (right y)) (h (right x)) x := by
    have l' (z : ℝ) (hz : z ≤ b) : right z = 0 := max_eq_right (sub_nonpos.mpr hz)
    have r' (z : ℝ) (hz : b ≤ z) : right z = z-b := max_eq_left (sub_nonneg.mpr hz)
    apply glue (h := fun y => h (right y)) (p := fun _ => g 0) (q := fun y => g (y-b))
      (b := b) (fun z a => congrArg g (l' z a)) (fun z a => congrArg g (r' z a))
    · intro z a
      rw [l' z a,hz]
      exact hasDerivAt_const _ _
    · intro z a
      rw [r' z a]
      simpa only [Function.comp_def,mul_one] using
        (hd (z-b)).comp z ((hasDerivAt_id' z).sub_const b)
  apply glue (h := fun x => h (run b x)) (p := fun x => g (x+b)) (q := fun x => g (right x))
    (b := -b) (fun x a => congrArg g (l x a)) (fun x a => congrArg g (r x a))
  · intro z a
    rw [l z a]
    simpa only [Function.comp_def,mul_one] using
      (hd (z+b)).comp z ((hasDerivAt_id' z).add_const b)
  · intro z a
    rw [r z a]
    exact hd' z

private theorem dout (t : ℝ) :
    HasDerivAt outer (t / outer t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_add 1).sqrt (show 1+t^2 ≠ 0 by positivity)).congr_deriv
  unfold outer
  norm_num
  ring

private theorem polar {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (radius b) (run b x / outer (run b x)) x ∧
    HasDerivAt (angle b) (1 / (1+(run b x)^2)) x := by
  refine ⟨flat dout (by simp) hb _,?_⟩
  have h := flat (h := fun t => 1 / (1+t^2) - 1)
    (fun t => (Real.hasDerivAt_arctan t).sub (hasDerivAt_id' t)) (by simp) hb x
  have e : angle b = fun t => t + (arctan (run b t) - run b t) := by
    funext t
    unfold angle
    ring
  rw [e]
  exact ((hasDerivAt_id' x).add h).congr_deriv (by ring)

private theorem unit {b : ℝ} (hb : 0 < b) :
    speed (radius b) (angle b) = fun _ => 1 := by
  funext x
  obtain ⟨r,t⟩ := polar hb x
  unfold speed radius
  unfold radius at r
  rw [r.deriv,t.deriv,div_pow,mul_pow,div_pow,osq]
  have h : 0 < 1 + run b x ^ 2 := by positivity
  rw [show run b x ^ 2 / (1 + run b x ^ 2) +
      (1 + run b x ^ 2) * (1 ^ 2 / (1 + run b x ^ 2) ^ 2) = (1:ℝ) by field_simp; ring,
    Real.sqrt_one]

private theorem runLip {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |run b x - run b y| ≤ |x-y| := by
  suffices ∀ s t, s ≤ t → run b s ≤ run b t ∧ run b t - run b s ≤ t - s by
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr (this x y h).1),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(this x y h).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr (this y x h).1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact (this y x h).2
  intro s t st
  unfold run
  split_ifs <;> constructor <;> linarith

private theorem mvt {g : ℝ → ℝ}
    (h : ∀ t, ∃ z, HasDerivAt g z t ∧ -1 ≤ z ∧ z ≤ 1)
    (x y : ℝ) : |g x - g y| ≤ |x-y| := by
  have d : Differentiable ℝ g := by
    intro t
    obtain ⟨z,hz,_⟩ := h t
    exact hz.differentiableAt
  have hi (x : ℝ) : deriv g x ≤ 1 := by
    obtain ⟨z,hz,_,u⟩ := h x
    rwa [hz.deriv]
  have lo (x : ℝ) : -1 ≤ deriv g x := by
    obtain ⟨z,hz,u,_⟩ := h x
    rwa [hz.deriv]
  have e (s t : ℝ) (st : s ≤ t) : |g t - g s| ≤ |t-s| := by
    have u := image_sub_le_mul_sub_of_deriv_le d hi st
    have l := mul_sub_le_image_sub_of_le_deriv d lo st
    rw [abs_of_nonneg (sub_nonneg.mpr st),abs_le]
    constructor <;> linarith
  rcases le_total y x with a|a
  · exact e _ _ a
  · rw [abs_sub_comm,abs_sub_comm x]
    exact e _ _ a

private theorem lipR (x y : ℝ) :
    |x / outer x - y / outer y| ≤ |x-y| := by
  apply mvt (g := fun t => t / outer t)
  intro t
  have ht := opos t
  have ht1 : 1 ≤ outer t := by nlinarith [osq t, sq_nonneg t]
  refine ⟨1 / outer t ^ 3,?_,?_,?_⟩
  · apply ((hasDerivAt_id' t).div (dout t) ht.ne').congr_deriv
    field_simp
    nlinarith [osq t]
  · exact le_trans (by norm_num) (show 0 ≤ 1 / outer t ^ 3 by positivity)
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ ht1

private theorem lipA (x y : ℝ) :
    |1 / (1+x^2) - 1 / (1+y^2)| ≤ |x-y| := by
  apply mvt (g := fun t => 1 / (1+t^2))
  intro t
  have hp : 0 < 1 + t^2 := by positivity
  refine ⟨-2*t / (1+t^2)^2,?_,?_,?_⟩
  · apply ((hasDerivAt_const t (1:ℝ)).div (((hasDerivAt_id' t).pow 2).const_add 1)
      hp.ne').congr_deriv
    norm_num
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-t),sq_nonneg (t^2)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1+t),sq_nonneg (t^2)]

private theorem lin {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    |deriv (radius b) x - deriv (radius b) y| ≤ |x-y| ∧
    |deriv (angle b) x - deriv (angle b) y| ≤ |x-y| := by
  rw [(polar hb x).1.deriv,(polar hb y).1.deriv,(polar hb x).2.deriv,(polar hb y).2.deriv]
  exact ⟨(lipR _ _).trans (runLip hb _ _),(lipA _ _).trans (runLip hb _ _)⟩

private theorem middle {b x : ℝ} (h : x ∈ Icc (-b) b) : run b x = 0 := by
  rw [run,if_neg (not_lt_of_ge h.1),if_neg (not_lt_of_ge h.2)]

private theorem jump {b : ℝ} (hb : 0 < b) : ¬ DifferentiableAt ℝ (deriv (radius b)) b := by
  intro h
  have eq : run b = fun t => deriv (radius b) t * radius b t := by
    funext t
    rw [(polar hb t).1.deriv]
    exact (div_mul_cancel₀ _ (opos _).ne').symm
  have h' : DifferentiableAt ℝ (run b) b := by
    rw [eq]
    exact h.mul (polar hb b).1.differentiableAt
  have hl : HasDerivWithinAt (run b) 0 (Icc (-b) b) b := by
    apply (hasDerivWithinAt_const _ _ (0:ℝ)).congr
    · exact fun _ hx => middle hx
    · exact middle ⟨by linarith,le_rfl⟩
  have hr : HasDerivWithinAt (run b) 1 (Ici b) b := by
    apply ((hasDerivAt_id' b).sub_const b).hasDerivWithinAt.congr
    · intro x hx
      change b ≤ x at hx
      unfold run
      split_ifs <;> linarith
    · rw [middle (show b ∈ Icc (-b) b from ⟨by linarith,le_rfl⟩),sub_self]
  have hl' := uniqueDiffOn_Icc (show -b < b by linarith) b (right_mem_Icc.mpr (by linarith))
  have hr' := uniqueDiffWithinAt_Ici b
  have h1 := (hl.derivWithin hl').symm.trans (h'.hasDerivAt.hasDerivWithinAt.derivWithin hl')
  have h2 := (hr.derivWithin hr').symm.trans (h'.hasDerivAt.hasDerivWithinAt.derivWithin hr')
  linarith

private theorem contact (b x : ℝ) : radius b x = 1 ↔ x ∈ Icc (-b) b := by
  constructor
  · intro h
    have hw := osq (run b x)
    unfold radius at h
    rw [h] at hw
    have hz : run b x = 0 := by nlinarith
    unfold run at hz
    split_ifs at hz <;> constructor <;> linarith
  · intro h
    simp [radius,middle h,outer]

private theorem radialBound {a b : ℝ} (ha : 0 < a) (x : ℝ)
    (hx : x ∈ Icc (-(a+b)) (a+b)) : radius b x ∈ Icc 1 (outer a) := by
  have h : -a ≤ run b x ∧ run b x ≤ a := by
    obtain ⟨l,r⟩ := hx
    unfold run
    split_ifs <;> constructor <;> linarith
  have h' : run b x ^ 2 ≤ a ^ 2 := by nlinarith [h.1,h.2]
  unfold radius
  exact ⟨by nlinarith [opos (run b x),osq (run b x),sq_nonneg (run b x)],
    Real.sqrt_le_sqrt (by linarith)⟩

private theorem eligible {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    competitor (outer a) (b+arctan a) (-(a+b)) (a+b) (radius b) (angle b) := by
  have l : run b (-(a+b)) = -a := by rw [run,if_pos (by linarith)]; ring
  have r : run b (a+b) = a := by rw [run,if_neg (by linarith),if_pos (by linarith)]; ring
  refine ⟨by linarith,?_,?_,radialBound ha,?_,?_,⟨0,?_⟩,?_,?_⟩
  · exact (show Continuous (radius b) from continuous_iff_continuousAt.mpr
      (fun x => (polar hb x).1.continuousAt)).continuousOn
  · exact (show Continuous (angle b) from continuous_iff_continuousAt.mpr
      (fun x => (polar hb x).2.continuousAt)).continuousOn
  · rw [radius,l,outer,outer,neg_sq]
  · simp [radius,r]
  · simp only [angle,l,r,Real.arctan_neg,Int.cast_zero]
    ring
  · rw [unit hb]
    exact continuousOn_const.integrableOn_Icc
  · exact ⟨∅,fun x _ _ => ⟨(polar hb x).1.differentiableAt,(polar hb x).2.differentiableAt⟩⟩

private theorem actual {b : ℝ} (hb : 0 < b) (a : ℝ) :
    arcLength (radius b) (angle b) (-(a+b)) (a+b) = 2*(a+b) := by
  rw [arcLength,unit hb,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- The polar lower estimate below the running minimum m.
The lifted angular change is recorded modulo turns. -/
private def cert (r x s y L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ (m : ℝ) (k : ℤ), 1 ≤ m ∧ m ≤ r ∧ m ≤ s ∧
    ∀ b ∈ Ioo 0 m, ∀ e : ℝ, e^2 = 1 →
      e*b*(y-x+2*π*k) + F b r + F b s - 2*F b m ≤ L

private theorem certOf {R : ℝ} (A : Arc R) :
    cert (A.r A.s) (A.θ A.s) (A.r A.t) (A.θ A.t) (arcLength A.r A.θ A.s A.t) := by
  rcases A with ⟨s,t,r,θ,hst,hr,hq,hb,hi,E,hp⟩
  obtain ⟨u,hu',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst) hr
  refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => Real.sqrt_nonneg _),
    r u,0,(hb _ hu').1,hm (left_mem_Icc.mpr hst),hm (right_mem_Icc.mpr hst),?_⟩
  intro b hb' e he
  have ha := hu'.1
  have hz := hu'.2
  have hb0 := hb'.1
  have hl : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hz
  have hr' : Icc u t ⊆ Icc s t := Icc_subset_Icc ha le_rfl
  have l := segment E ha (hr.mono hl) (hq.mono hl) hb0
    (fun x hx => hb'.2.trans_le (hm (hl hx))) (hi.mono_set hl)
    (fun x hx => hp x ⟨hx.1,hx.2.trans_le hz⟩) he (show (-1:ℝ)^2=1 by norm_num)
  have z := segment E hz (hr.mono hr') (hq.mono hr') hb0
    (fun x hx => hb'.2.trans_le (hm (hr' hx))) (hi.mono_set hr')
    (fun x hx => hp x ⟨ha.trans_lt hx.1,hx.2⟩) he (show (1:ℝ)^2=1 by norm_num)
  dsimp only
  rw [arcLength,← join ha hz hi,Int.cast_zero]
  unfold arcLength at l z
  linarith

private theorem fm {b m r : ℝ} (hb : 0 < b) (h : b < m) (hr : m ≤ r) :
    F b m ≤ F b r := by
  have df (x : ℝ) (hx : x ∈ interior (Icc m r)) := fr hb
    (h.trans_le (interior_subset hx).1)
  have co : Continuous (F b) := by unfold F; fun_prop
  have hd : MonotoneOn (F b) (Icc m r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) co.continuousOn
    · exact fun x hx => (df x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(df x hx).deriv]
      exact div_nonneg (Real.sqrt_nonneg _) ((hb.trans h).le.trans (interior_subset hx).1)
  exact hd (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

section
variable {r x s y L t z H : ℝ}

private theorem stay (x : ℝ) (hr : 1 ≤ r) : cert r x r x 0 := by
  refine ⟨le_rfl,r,0,hr,le_rfl,le_rfl,?_⟩
  intro b _ e _
  rw [Int.cast_zero]
  linarith

private theorem back (h : cert r x s y L) : cert s y r x L := by
  obtain ⟨hl,m,k,hm,hr,hs,h⟩ := h
  refine ⟨hl,m,-k,hm,hs,hr,?_⟩
  intro b hb e he
  rw [Int.cast_neg]
  linarith [h b hb (-e) (by rw [neg_sq,he])]

private theorem turns (n : ℤ) (h : cert r x s y L) : cert r x s (y+2*π*n) L := by
  obtain ⟨hl,m,k,hm,hr,hs,h⟩ := h
  refine ⟨hl,m,k-n,hm,hr,hs,?_⟩
  intro b hb e he
  rw [Int.cast_sub]
  linarith [h b hb e he]

private theorem follow (h : cert r x s y L) (g : cert s y t z H) :
    cert r x t z (L+H) := by
  obtain ⟨hl,m,k,hm,hr,hs,h⟩ := h
  obtain ⟨hg,n,j,hn,hs',ht,g⟩ := g
  refine ⟨add_nonneg hl hg,min m n,k+j,le_min hm hn,(min_le_left _ _).trans hr,
    (min_le_right _ _).trans ht,?_⟩
  intro b hb e he
  have hp := hb.1
  obtain ⟨u,v⟩ := lt_min_iff.mp hb.2
  have A := h b ⟨hp,u⟩ e he
  have B := g b ⟨hp,v⟩ e he
  rw [Int.cast_add]
  rcases le_total m n with a|a
  · rw [min_eq_left a]
    linarith [fm hp v hs']
  · rw [min_eq_right a]
    linarith [fm hp u hs]

private def D (r x K s y : ℝ) :=
  sInf {L | K ≤ L ∨ cert r x s y L}

private theorem periodic (r x K s y : ℝ) (k : ℤ) : D r x K s (y+2*π*k) = D r x K s y := by
  unfold D
  congr 1
  ext L
  simp only [mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun h => ?_,turns k⟩
  convert turns (-k) h using 1
  rw [Int.cast_neg]; ring

private theorem bounded (r x K s y : ℝ) :
    BddBelow {L | K ≤ L ∨ cert r x s y L} := by
  refine ⟨min K 0,?_⟩
  intro L h
  rcases h with h|h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans h.1

private theorem stepD (p q K : ℝ) (h : cert r x s y L) :
    D p q K s y - D p q K r x ≤ L := by
  rw [sub_le_comm]
  apply le_csInf
  · exact ⟨K,Or.inl le_rfl⟩
  · intro u hu
    rw [sub_le_iff_le_add]
    apply csInf_le (bounded _ _ _ _ _)
    rcases hu with hK|h'
    · exact Or.inl (hK.trans (le_add_of_nonneg_right h.1))
    · exact Or.inr (follow h' h)
end

private theorem dualBound {R : ℝ} (p q K : ℝ) (c : Chain R) :
    boundary c (D p q K) ≤ cost c := by
  induction c with
  | nil => simp [boundary,cost]
  | cons a c ih =>
    obtain ⟨n,u⟩ := a
    change (n:ℝ)*(D p q K (u.r u.t) (u.θ u.t)- D p q K (u.r u.s) (u.θ u.s)) +
      boundary c (D p q K) ≤ |(n:ℝ)| * arcLength u.r u.θ u.s u.t + cost c
    apply add_le_add _ ih
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le]
    exact ⟨by linarith [stepD p q K (back (certOf u))],stepD p q K (certOf u)⟩

private theorem endD {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 2*(b+arctan a) ≤ π) :
    2*(a+b) ≤ D (outer a) (-(b+arctan a)) (2*(a+b)) (outer a) (b+arctan a) := by
  let α := b+arctan a
  apply le_csInf
  · exact ⟨2*(a+b),Or.inl le_rfl⟩
  intro L h
  rcases h with h|⟨_,m,k,hm,hR,_,g⟩
  · exact h
  have angle : ∃ j : ℤ, (α-(-α)+2*π*k)-0 = 2*α+2*π*j := ⟨k,by ring⟩
  obtain ⟨e,he,hw⟩ := angleBound hu angle
  rw [sub_zero] at hw
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  let G (c : ℝ) := 2 * (α*c + F c (outer a) - F c m)
  have ge : ContinuousAt G m :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id |>.add (fc hm0 _)).sub
      (fc hm0 _))
  have h : G m ≤ L := by
    apply le_of_tendsto (ge.continuousWithinAt (s := Iio m)).tendsto
    filter_upwards [Ioo_mem_nhdsLT hm0] with c hc
    have t := g c hc e he
    change e*c*(α-(-α)+2*π*k) + _ + _ - _ ≤ _ at t
    unfold G
    linarith [mul_le_mul_of_nonneg_left hw hc.1.le]
  have z : F m m = 0 := by simp [F]
  unfold G α at h
  rw [z] at h
  linarith [shell ha.le hm hR, mul_le_mul_of_nonneg_left hm hb.le]

private theorem chains {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 2*(b+arctan a) ≤ π)
    (c : Chain (outer a)) (h : spans (b+arctan a) c) :
    2*(a+b) ≤ cost c := by
  let α := b+arctan a
  let K := 2*(a+b)
  have hr : 1 ≤ outer a := by nlinarith [opos a,osq a,sq_nonneg a]
  have start : D (outer a) (-α) K (outer a) (-α) ≤ 0 :=
    csInf_le (bounded _ _ _ _ _) (Or.inr (stay _ hr))
  have t := dualBound (outer a) (-α) K c
  rw [h _ (periodic _ _ _)] at t
  have u := endD ha hb hu
  unfold K α at start t
  linarith

private theorem witness {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ u : Arc (outer a), u.s = -(a+b) ∧ u.t = a+b ∧ u.r = radius b ∧ u.θ = angle b ∧
      spans (b+arctan a) [(1,u)] ∧ cost [(1,u)] = 2*(a+b) := by
  obtain ⟨o,r,q,h,l,z,_,i,j⟩ := eligible ha hb
  let u : Arc (outer a) := ⟨_,_,_,_,o,r,q,h,i,j⟩
  refine ⟨u,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro φ _
    have hl : run b (-(a+b)) = -a := by rw [run,if_pos (by linarith)]; ring
    have hr : run b (a+b) = a := by rw [run,if_neg (by linarith),if_pos (by linarith)]; ring
    have ea : angle b (-(a+b)) = -(b+arctan a) := by rw [angle,hl,Real.arctan_neg]; ring
    have eb : angle b (a+b) = b+arctan a := by rw [angle,hr]; ring
    change (1:ℤ) * (φ (radius b (a+b)) (angle b (a+b)) -
      φ (radius b (-(a+b))) (angle b (-(a+b)))) + 0 = _
    rw [l,z,ea,eb]
    norm_num
  · simp only [cost,u,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,
      abs_one,one_mul,add_zero,actual hb]

private theorem tangentForm (b x : ℝ) : pos b x = tangent (x-run b x) (run b x) := by
  have h : 0 < √(1+(run b x)^2) := opos _
  unfold pos tangent radius angle outer
  rw [Real.cos_add,Real.sin_add,Real.cos_arctan,Real.sin_arctan]
  apply Prod.ext <;> simp only <;> field_simp

private theorem shape (b : ℝ) (hb : 0 < b) (x : ℝ) :
    (x ≤ -b → pos b x = tangent (-b) (x+b)) ∧
    (x ∈ Icc (-b) b → pos b x = (cos x,sin x)) ∧
    (b ≤ x → pos b x = tangent b (x-b)) := by
  rw [tangentForm]
  refine ⟨?_,?_,?_⟩
  · intro h
    have e : run b x = x+b := by unfold run; split_ifs <;> linarith
    rw [e,show x-(x+b) = -b by ring]
  · intro h
    simp [middle h,tangent]
  · intro h
    have e : run b x = x-b := by unfold run; split_ifs <;> linarith
    rw [e,show x-(x-b) = b by ring]

private theorem smooth {b : ℝ} (hb : 0 < b) (x : ℝ) (hx : 1 < radius b x)
    (k : ℕ) : ContDiffAt ℝ k (radius b) x ∧ ContDiffAt ℝ k (angle b) x := by
  have h : x ∉ Icc (-b) b := mt (contact b x).mpr hx.ne'
  have u : ContDiffAt ℝ k (run b) x := by
    by_cases l : x < -b
    · apply (contDiffAt_id.add contDiffAt_const : ContDiffAt ℝ k (fun y => y+b) x).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds l] with y hy
      change y < -b at hy
      rw [run,if_pos hy,id_eq]
    · have r : b < x := lt_of_not_ge fun p => h ⟨not_lt.mp l,p⟩
      apply (contDiffAt_id.sub contDiffAt_const : ContDiffAt ℝ k (fun y => y-b) x).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds r] with y hy
      change b < y at hy
      rw [run,if_neg (by linarith),if_pos hy,id_eq]
  exact ⟨(contDiffAt_const.add (u.pow 2)).sqrt (show 1+run b x ^ 2 ≠ 0 by positivity),
    (contDiffAt_id.sub u).add u.arctan⟩

private theorem strict {b : ℝ} (hb : 0 < b) : StrictMono (angle b) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(polar hb x).2.deriv]
  positivity

private theorem embedded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 2*(b+arctan a) ≤ π)
    {x y : ℝ} (hx : x ∈ Icc (-(a+b)) (a+b)) (hy : y ∈ Icc (-(a+b)) (a+b))
    (k : ℤ) (h : angle b y = angle b x + 2*π*k) : y = x := by
  have l : run b (-(a+b)) = -a := by rw [run,if_pos (by linarith)]; ring
  have r : run b (a+b) = a := by rw [run,if_neg (by linarith),if_pos (by linarith)]; ring
  have ea : angle b (-(a+b)) = -(b+arctan a) := by rw [angle,l,Real.arctan_neg]; ring
  have eb : angle b (a+b) = b+arctan a := by rw [angle,r]; ring
  have lim {z : ℝ} (hz : z ∈ Icc (-(a+b)) (a+b)) :
      -(b+arctan a) ≤ angle b z ∧ angle b z ≤ b+arctan a := by
    have ll := (strict hb).monotone hz.1
    have rr := (strict hb).monotone hz.2
    exact ⟨ea.ge.trans ll,rr.trans eb.le⟩
  have he : k = 0 := by
    rcases lt_trichotomy k 0 with n|n|n
    · have j : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos,(lim hy).1,(lim hx).2]
    · exact n
    · have j : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [Real.pi_pos,(lim hy).2,(lim hx).1]
  apply (strict hb).injective
  simpa [he] using h

end AnnulusPaths
end

open AnnulusPaths

theorem OMA.solution : type_of% @OMA.S_mo_344324_c2.main := by
  intro a b ha hb hu
  dsimp only
  refine ⟨eligible ha hb,actual hb a,?_,lin hb,jump hb,
    fun _ hx _ hy => embedded ha hb hu hx hy,?_,witness ha hb,chains ha hb hu⟩
  · intro x
    obtain ⟨p,q⟩ := polar hb x
    exact ⟨congrFun (unit hb) x,p.differentiableAt,q.differentiableAt,
      contact b x,smooth hb x,shape b hb x⟩
  · intro s t r θ hc
    obtain ⟨u,h,hmin,hg⟩ := estimate ha hu hc
    have lo := (hc.2.2.2.1 u h).1
    refine ⟨by nlinarith,u,h,hmin,hg,?_⟩
    intro eq
    apply le_antisymm _ lo
    by_contra! hr
    nlinarith
