import OMAStatements.S_mo_266717_c2

/-!
# Proof of `mo-266717-c2`: Clarke generalized Jacobian of an inverse function

Source: https://mathoverflow.net/questions/266717
Credit: @pankajarm, @xor2k

Prior edition credits:
- Parent statement `statements/mo-266717.lean` (PR #137180): @pankajarm.
- Parent first proof `proofs/mo-266717.lean` (PR #180751): @pankajarm.
- Parent shortened proof on `main` (PR #188699): @xor2k (adapted below in
  `ClarkeInverseExample` for the first conjunct).
- This completing edition `mo-266717-c2` (general inclusion, `n = 1`, strict
  differentiability, and rank-at-most-one affine line special cases): @pankajarm.
-/

open OMA.S_mo_266717_c2
open Filter

namespace ClarkeInverseExample

abbrev Plane := Fin 2 → ℝ
abbrev PlaneMap := Plane →L[ℝ] Plane

def pairVec (a b : ℝ) : Plane := fun i => if i = 0 then a else b

lemma pair_zero (a b : ℝ) : pairVec a b 0 = a := rfl

lemma pair_one (a b : ℝ) : pairVec a b 1 = b := rfl

lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma vector_add (u v : Plane) (i : Fin 2) : (u + v) i = u i + v i := rfl

lemma vector_smul (a : ℝ) (v : Plane) (i : Fin 2) : (a • v) i = a * v i := rfl

noncomputable def axis0 : Plane := pairVec 1 0

noncomputable def axis1 : Plane := pairVec 0 1

noncomputable def direction : Plane := pairVec (-2) 1

noncomputable def coordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

noncomputable def triangle (a b c : ℝ) : PlaneMap :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then a • coordinate 0 else b • coordinate 0 + c • coordinate 1

lemma triangle_zero (a b c : ℝ) (v : Plane) :
    triangle a b c v 0 = a * v 0 := rfl

lemma triangle_one (a b c : ℝ) (v : Plane) :
    triangle a b c v 1 = b * v 0 + c * v 1 := rfl

lemma combination_apply (a b : ℝ) (A B : PlaneMap) (v : Plane) (i : Fin 2) :
    (a • A + b • B) v i = a * A v i + b * B v i := rfl

lemma triangle_inverse (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    triangle a b c * triangle (1 / a) (-b / (a * c)) (1 / c) = 1 ∧
    triangle (1 / a) (-b / (a * c)) (1 / c) * triangle a b c = 1 := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change triangle a b c (triangle (1 / a) (-b / (a * c)) (1 / c) v) = v
    apply plane_ext
    · simp only [triangle_zero]; field_simp [ha]
    · simp only [triangle_zero, triangle_one]; field_simp [ha, hc, mul_ne_zero ha hc]; ring
  · apply ContinuousLinearMap.ext
    intro v
    change triangle (1 / a) (-b / (a * c)) (1 / c) (triangle a b c v) = v
    apply plane_ext
    · simp only [triangle_zero]; field_simp [ha]
    · simp only [triangle_zero, triangle_one]; field_simp [ha, hc, mul_ne_zero ha hc]; ring

lemma triangle_from_columns (L : PlaneMap) (hz : L axis1 0 = 0) :
    L = triangle (L axis0 0) (L axis0 1) (L axis1 1) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • axis0 + v 1 • axis1 := by
    apply plane_ext <;> simp [axis0, axis1, pair_zero, pair_one]
  calc
    L v = L (v 0 • axis0 + v 1 • axis1) := congrArg (fun w : Plane => L w) hv
    _ = triangle (L axis0 0) (L axis0 1) (L axis1 1) v := by
      rw [map_add, map_smul, map_smul]
      apply plane_ext
      · simp only [vector_add, vector_smul, triangle_zero, hz, mul_zero, add_zero]; ring
      · simp only [vector_add, vector_smul, triangle_one]; ring

noncomputable def ramp (t : ℝ) : ℝ := max t 0

noncomputable def grow (t : ℝ) : ℝ := t + ramp t

noncomputable def shrink (t : ℝ) : ℝ := t - ramp t / 2

lemma ramp_mono : Monotone ramp := by
  intro s t h
  exact max_le_max h le_rfl

lemma shrink_grow (t : ℝ) : shrink (grow t) = t := by
  by_cases ht : 0 ≤ t
  · have hsum : 0 ≤ t + t := add_nonneg ht ht
    simp only [shrink, grow, ramp, max_eq_left ht, max_eq_left hsum]; ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [shrink, grow, ramp, max_eq_right hn]

lemma grow_shrink (t : ℝ) : grow (shrink t) = t := by
  by_cases ht : 0 ≤ t
  · have hhalf : 0 ≤ t - t / 2 := by linarith
    simp only [grow, shrink, ramp, max_eq_left ht, max_eq_left hhalf]; ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [grow, shrink, ramp, max_eq_right hn]

lemma ramp_shrink (t : ℝ) : ramp (shrink t) = ramp t / 2 := by
  by_cases ht : 0 ≤ t
  · have hhalf : 0 ≤ t - t / 2 := by linarith
    simp only [shrink, ramp, max_eq_left ht, max_eq_left hhalf]; ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [shrink, ramp, max_eq_right hn]

noncomputable def forwardMap (x : Plane) : Plane :=
  pairVec (grow (x 0)) (grow (x 1 + ramp (x 0)) - ramp (x 0))

noncomputable def inverseMap (x : Plane) : Plane :=
  pairVec (shrink (x 0))
    (shrink (x 1 + ramp (shrink (x 0))) - ramp (shrink (x 0)))

lemma forward_zero (x : Plane) : forwardMap x 0 = x 0 + ramp (x 0) := rfl

lemma forward_one (x : Plane) :
    forwardMap x 1 = x 1 + ramp (x 1 + ramp (x 0)) := by
  simp only [forwardMap, pair_one, grow]; ring

lemma inverse_one (x : Plane) :
    inverseMap x 1 = x 1 - ramp (x 1 + ramp (x 0) / 2) / 2 := by
  simp only [inverseMap, pair_one, ramp_shrink]
  unfold shrink
  ring

lemma inverse_left : Function.LeftInverse inverseMap forwardMap := by
  intro x
  apply plane_ext <;> simp [forwardMap, inverseMap, pair_zero, pair_one, shrink_grow]

lemma inverse_right : Function.RightInverse inverseMap forwardMap := by
  intro x
  apply plane_ext <;> simp [forwardMap, inverseMap, pair_zero, pair_one, grow_shrink]

lemma ramp_lipschitz : LipschitzWith 1 ramp :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).max_const 0

lemma half_ramp_lipschitz : LipschitzWith 1 (fun t : ℝ => ramp t / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := ramp_lipschitz.dist_le_mul s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h ⊢
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hn := abs_nonneg (ramp s - ramp t)
  linarith

lemma grow_lipschitz : LipschitzWith (1 + 1) grow :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).add ramp_lipschitz

lemma shrink_lipschitz : LipschitzWith (1 + 1) shrink :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).sub half_ramp_lipschitz

lemma pair_lipschitz {a b : Plane → ℝ} {K J : NNReal}
    (ha : LipschitzWith K a) (hb : LipschitzWith J b) :
    LipschitzWith (max K J) (fun x => pairVec (a x) (b x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hn : 0 ≤ (↑(max K J) : ℝ) * dist x y := by positivity
  refine (dist_pi_le_iff hn).2 ?_
  intro i
  fin_cases i
  · exact (ha.weaken (le_max_left K J)).dist_le_mul x y
  · exact (hb.weaken (le_max_right K J)).dist_le_mul x y

lemma forward_lipschitz : ∃ K, LipschitzWith K forwardMap := by
  have h0 : LipschitzWith 1 (fun x : Plane => x 0) := LipschitzWith.eval 0
  have h1 : LipschitzWith 1 (fun x : Plane => x 1) := LipschitzWith.eval 1
  have hr := ramp_lipschitz.comp h0
  exact ⟨_, pair_lipschitz (grow_lipschitz.comp h0)
    ((grow_lipschitz.comp (h1.add hr)).sub hr)⟩

lemma inverse_lipschitz : ∃ K, LipschitzWith K inverseMap := by
  have h0 : LipschitzWith 1 (fun x : Plane => x 0) := LipschitzWith.eval 0
  have h1 : LipschitzWith 1 (fun x : Plane => x 1) := LipschitzWith.eval 1
  have hs := shrink_lipschitz.comp h0
  have hr := ramp_lipschitz.comp hs
  exact ⟨_, pair_lipschitz hs ((shrink_lipschitz.comp (h1.add hr)).sub hr)⟩

lemma line_derivative {F : Plane → Plane} {x : Plane} (h : DifferentiableAt ℝ F x)
    (v : Plane) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => F (x + t • v) i) (fderiv ℝ F x v i) 0 := by
  have hspan : HasFDerivAt (fun t : ℝ => t • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hspan.hasDerivAt.const_add x
  have hF : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  have hi : HasFDerivAt (coordinate i) (coordinate i) (F (x + (0 : ℝ) • v)) :=
    (coordinate i).hasFDerivAt
  exact hi.comp_hasDerivAt 0 (hF.comp_hasDerivAt 0 ht)

lemma monotone_derivative_nonneg {u : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt u d 0) (hu : Monotone u) : 0 ≤ d := by
  apply ge_of_tendsto h.tendsto_slope_zero_right
  have hs : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hs] with t ht
  have ht' : 0 < t := ht
  have hd : 0 ≤ u t - u 0 := sub_nonneg.mpr (hu ht'.le)
  simpa only [zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht'.le) hd

lemma forward_diag_zero (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    1 ≤ fderiv ℝ forwardMap x axis0 0 := by
  have hm : Monotone (fun t : ℝ => forwardMap (x + t • axis0) 0 - t) := by
    intro s t hst
    simp only [forward_zero, vector_add, vector_smul, axis0, pair_zero, mul_one]
    have hr : ramp (x 0 + s) ≤ ramp (x 0 + t) := ramp_mono (by linarith)
    linarith
  have hd := monotone_derivative_nonneg
    ((line_derivative hx axis0 0).sub (hasDerivAt_id' (0 : ℝ))) hm
  linarith

lemma forward_diag_one (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    1 ≤ fderiv ℝ forwardMap x axis1 1 := by
  have hm : Monotone (fun t : ℝ => forwardMap (x + t • axis1) 1 - t) := by
    intro s t hst
    simp only [forward_one, vector_add, vector_smul, axis1, pair_zero, pair_one,
      mul_zero, mul_one, add_zero]
    have hr : ramp (x 1 + s + ramp (x 0)) ≤ ramp (x 1 + t + ramp (x 0)) :=
      ramp_mono (by linarith)
    linarith
  have hd := monotone_derivative_nonneg
    ((line_derivative hx axis1 1).sub (hasDerivAt_id' (0 : ℝ))) hm
  linarith

lemma forward_off_diag (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    fderiv ℝ forwardMap x axis1 0 = 0 := by
  have heq : (fun t : ℝ => forwardMap (x + t • axis1) 0) = fun _ => forwardMap x 0 := by
    funext t
    simp only [forward_zero, vector_add, vector_smul, axis1, pair_zero, mul_zero, add_zero]
  have hd := line_derivative hx axis1 0
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (forwardMap x 0))

lemma ramp_affine (a b t : ℝ) :
    b + t + ramp (a - 2 * t) / 2 = max (b + t) (b + a / 2) := by
  by_cases ht : 0 ≤ a - 2 * t
  · have hmax : b + t ≤ b + a / 2 := by linarith
    rw [ramp, max_eq_left ht, max_eq_right hmax]; ring
  · have hn : a - 2 * t ≤ 0 := le_of_not_ge ht
    have hmax : b + a / 2 ≤ b + t := by linarith
    rw [ramp, max_eq_right hn, max_eq_left hmax]; ring

lemma inverse_deviation (x : Plane) (t : ℝ) :
    t - inverseMap (x + t • direction) 1 =
      ramp (max (x 1 + t) (x 1 + x 0 / 2)) / 2 - x 1 := by
  have h0 : (x + t • direction) 0 = x 0 - 2 * t := by
    simp only [vector_add, vector_smul, direction, pair_zero]; ring
  have h1 : (x + t • direction) 1 = x 1 + t := by
    simp only [vector_add, vector_smul, direction, pair_one, mul_one]
  rw [inverse_one, h0, h1, ramp_affine]
  ring

lemma inverse_derivative_bound (x : Plane) (hx : DifferentiableAt ℝ inverseMap x) :
    fderiv ℝ inverseMap x direction 1 ≤ 1 := by
  have hm : Monotone (fun t : ℝ => t - inverseMap (x + t • direction) 1) := by
    intro s t hst
    simp only [inverse_deviation]
    have hadd : x 1 + s ≤ x 1 + t := by linarith
    have hmax : max (x 1 + s) (x 1 + x 0 / 2) ≤ max (x 1 + t) (x 1 + x 0 / 2) :=
      max_le_max hadd le_rfl
    have hr := ramp_mono hmax
    linarith
  have hd := monotone_derivative_nonneg
    ((hasDerivAt_id' (0 : ℝ)).sub (line_derivative hx direction 1)) hm
  linarith

noncomputable def entry (v : Plane) (i : Fin 2) : PlaneMap →L[ℝ] ℝ :=
  (coordinate i).comp (ContinuousLinearMap.apply ℝ Plane v)

lemma jacobian_le (F : Plane → Plane) (x : Plane) (ell : PlaneMap →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ y, DifferentiableAt ℝ F y → ell (fderiv ℝ F y) ≤ c)
    {L : PlaneMap} (hL : L ∈ clarkeJacobian F x) : ell L ≤ c := by
  have hcomb (A B : PlaneMap) (hA : ell A ≤ c) (hB : ell B ≤ c)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      ell (a • A + b • B) ≤ c := by
    rw [map_add, map_smul, map_smul]
    change a * ell A + b * ell B ≤ c
    calc
      _ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hc : Convex ℝ {M : PlaneMap | ell M ≤ c} := by
    apply convex_iff_add_mem.mpr
    intros
    apply hcomb <;> assumption
  have hs : clarkeJacobian F x ⊆ {M : PlaneMap | ell M ≤ c} := by
    unfold clarkeJacobian
    refine convexHull_min ?_ hc
    rintro M ⟨u, _, hd, hlim⟩
    change ell M ≤ c
    exact le_of_tendsto ((ell.continuous.tendsto M).comp hlim)
      (Eventually.of_forall fun j => h (u j) (hd j))
  exact hs hL

lemma jacobian_ge (F : Plane → Plane) (x : Plane) (ell : PlaneMap →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ y, DifferentiableAt ℝ F y → c ≤ ell (fderiv ℝ F y))
    {L : PlaneMap} (hL : L ∈ clarkeJacobian F x) : c ≤ ell L := by
  have hh := jacobian_le F x (-ell) (-c) (fun y hy => by
    change -(ell (fderiv ℝ F y)) ≤ -c
    exact neg_le_neg (h y hy)) hL
  change -(ell L) ≤ -c at hh
  linarith

lemma forward_units (L : PlaneMap) (hL : L ∈ clarkeJacobian forwardMap (0 : Plane)) :
    IsUnit L := by
  have ha := jacobian_ge forwardMap 0 (entry axis0 0) 1
    (fun y hy => forward_diag_zero y hy) hL
  have hc := jacobian_ge forwardMap 0 (entry axis1 1) 1
    (fun y hy => forward_diag_one y hy) hL
  have hzu := jacobian_le forwardMap 0 (entry axis1 0) 0
    (fun y hy => (forward_off_diag y hy).le) hL
  have hzl := jacobian_ge forwardMap 0 (entry axis1 0) 0
    (fun y hy => (forward_off_diag y hy).ge) hL
  change 1 ≤ L axis0 0 at ha
  change 1 ≤ L axis1 1 at hc
  have hz : L axis1 0 = 0 := le_antisymm hzu hzl
  have ha' : L axis0 0 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  have hc' : L axis1 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
  rw [triangle_from_columns L hz]
  obtain ⟨hab, hba⟩ := triangle_inverse (L axis0 0) (L axis0 1) (L axis1 1) ha' hc'
  exact ⟨⟨_, _, hab, hba⟩, rfl⟩

lemma inverse_jacobian_bound (x : Plane) (L : PlaneMap)
    (hL : L ∈ clarkeJacobian inverseMap x) : L direction 1 ≤ 1 :=
  jacobian_le inverseMap x (entry direction 1) 1
    (fun y hy => inverse_derivative_bound y hy) hL

lemma derivative_negative {x : Plane} (hx0 : x 0 < 0) (hx1 : x 1 < 0) :
    HasFDerivAt forwardMap (triangle 1 0 1) x := by
  have hc : ContinuousAt (fun _ : Plane => (0 : ℝ)) x := continuousAt_const
  have h0 : ∀ᶠ y in nhds x, y 0 < 0 :=
    (coordinate 0).continuous.continuousAt.eventually_lt hc hx0
  have h1 : ∀ᶠ y in nhds x, y 1 < 0 :=
    (coordinate 1).continuous.continuousAt.eventually_lt hc hx1
  have heq : forwardMap =ᶠ[nhds x] (fun y : Plane => triangle 1 0 1 y) := by
    filter_upwards [h0, h1] with y hy0 hy1
    apply plane_ext
    · simp only [forward_zero, triangle_zero, ramp, max_eq_right hy0.le, add_zero, one_mul]
    · simp only [forward_one, triangle_one, ramp, max_eq_right hy0.le, max_eq_right hy1.le,
        add_zero, zero_mul, one_mul, zero_add]
  exact (triangle 1 0 1).hasFDerivAt.congr_of_eventuallyEq heq

lemma derivative_positive {x : Plane} (hx0 : 0 < x 0) (hx1 : 0 < x 1 + x 0) :
    HasFDerivAt forwardMap (triangle 2 1 2) x := by
  have hc : ContinuousAt (fun _ : Plane => (0 : ℝ)) x := continuousAt_const
  have hsum : Continuous (fun y : Plane => y 1 + y 0) :=
    (coordinate 1).continuous.add (coordinate 0).continuous
  have h0 : ∀ᶠ y in nhds x, 0 < y 0 :=
    hc.eventually_lt (coordinate 0).continuous.continuousAt hx0
  have h1 : ∀ᶠ y in nhds x, 0 < y 1 + y 0 :=
    hc.eventually_lt hsum.continuousAt hx1
  have heq : forwardMap =ᶠ[nhds x] (fun y : Plane => triangle 2 1 2 y) := by
    filter_upwards [h0, h1] with y hy0 hy1
    apply plane_ext
    · simp only [forward_zero, triangle_zero, ramp, max_eq_left hy0.le]; ring
    · simp only [forward_one, triangle_one, ramp, max_eq_left hy0.le, max_eq_left hy1.le]; ring
  exact (triangle 2 1 2).hasFDerivAt.congr_of_eventuallyEq heq

lemma ray_jacobian (L : PlaneMap) (v : Plane)
    (h : ∀ t : ℝ, 0 < t → HasFDerivAt forwardMap L (t • v)) :
    L ∈ clarkeJacobian forwardMap (0 : Plane) := by
  unfold clarkeJacobian
  apply subset_convexHull ℝ
  let t : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have ht : Tendsto t atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun _ : ℕ => v) atTop (nhds v) := tendsto_const_nhds
  have hd (j : ℕ) : HasFDerivAt forwardMap L (t j • v) :=
    h (t j) (by
      dsimp [t]
      positivity)
  refine ⟨fun j => t j • v, ?_, fun j => (hd j).differentiableAt, ?_⟩
  · simpa only [zero_smul] using ht.smul hv
  · have heq : (fun j => fderiv ℝ forwardMap (t j • v)) = fun _ => L :=
      funext fun j => (hd j).fderiv
    rw [heq]
    exact tendsto_const_nhds

lemma negative_piece_mem : triangle 1 0 1 ∈ clarkeJacobian forwardMap (0 : Plane) := by
  apply ray_jacobian _ (pairVec (-1) (-1))
  intro t ht
  apply derivative_negative <;> simp only [vector_smul, pair_zero, pair_one] <;> linarith

lemma positive_piece_mem : triangle 2 1 2 ∈ clarkeJacobian forwardMap (0 : Plane) := by
  apply ray_jacobian _ axis0
  intro t ht
  apply derivative_positive <;> simpa only [vector_smul, axis0, pair_zero, pair_one,
    mul_zero, mul_one, zero_add] using ht

lemma midpoint_mem : triangle (3 / 2) (1 / 2) (3 / 2) ∈ clarkeJacobian forwardMap (0 : Plane) := by
  have hm : (1 / 2 : ℝ) • triangle 1 0 1 + (1 / 2 : ℝ) • triangle 2 1 2
      ∈ clarkeJacobian forwardMap (0 : Plane) := by
    apply (convex_iff_add_mem.mp (convex_convexHull ℝ _))
      negative_piece_mem positive_piece_mem <;> norm_num
  have heq : (1 / 2 : ℝ) • triangle 1 0 1 + (1 / 2 : ℝ) • triangle 2 1 2 =
      triangle (3 / 2) (1 / 2) (3 / 2) := by
    apply ContinuousLinearMap.ext
    intro v
    apply plane_ext <;> simp only [combination_apply, triangle_zero, triangle_one] <;> ring
  rwa [heq] at hm

lemma counterexample_dim2 :
    ¬ ∀ (n : ℕ) (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ),
      (∃ K, LipschitzWith K f) →
      (∃ K, LipschitzWith K g) →
      Function.LeftInverse g f →
      Function.RightInverse g f →
      (∀ M ∈ clarkeJacobian f x, IsUnit M) →
      clarkeJacobian g (f x) =
        convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  intro claimed
  have heq := claimed 2 forwardMap inverseMap (0 : Plane)
    forward_lipschitz inverse_lipschitz inverse_left inverse_right forward_units
  let N : PlaneMap := triangle (1 / (3 / 2)) (-(1 / 2) / ((3 / 2) * (3 / 2))) (1 / (3 / 2))
  have hproducts : triangle (3 / 2) (1 / 2) (3 / 2) * N = 1 ∧
      N * triangle (3 / 2) (1 / 2) (3 / 2) = 1 :=
    triangle_inverse (3 / 2) (1 / 2) (3 / 2) (by norm_num) (by norm_num)
  have hN : N ∈ convexHull ℝ {T : PlaneMap | ∃ M ∈ clarkeJacobian forwardMap (0 : Plane),
      M * T = 1 ∧ T * M = 1} := by
    apply subset_convexHull ℝ
    exact ⟨triangle (3 / 2) (1 / 2) (3 / 2), midpoint_mem, hproducts⟩
  rw [← heq] at hN
  have hb := inverse_jacobian_bound (forwardMap 0) N hN
  norm_num [N, triangle_one, direction, pair_zero, pair_one] at hb

end ClarkeInverseExample

namespace ClarkeInverseSpecialCases

def bouligandJacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Set ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  {L | ∃ u : ℕ → (Fin n → ℝ),
    Tendsto u atTop (nhds x) ∧
    (∀ i, DifferentiableAt ℝ f (u i)) ∧
    Tendsto (fun i => fderiv ℝ f (u i)) atTop (nhds L)}

lemma clarke_eq_convexHull_bouligand {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    clarkeJacobian f x = convexHull ℝ (bouligandJacobian f x) := rfl

lemma norm_le_mul_fderiv_apply {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : NNReal} (hg : LipschitzWith K g) (hl : Function.LeftInverse g f)
    {u : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt f L u) (w : Fin n → ℝ) :
    ‖w‖ ≤ (K : ℝ) * ‖L w‖ := by
  have hspan : HasFDerivAt (fun t : ℝ => t • w)
      (ContinuousLinearMap.toSpanSingleton ℝ w) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hspan.hasDerivAt.const_add u
  have hcomp : HasDerivAt (fun t : ℝ => f (u + t • w)) (L w) 0 := by
    have hfu : HasFDerivAt f L (u + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hf
    exact hfu.comp_hasDerivAt 0 ht
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (u + t • w) - f u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L w)) := by
    simpa only [zero_add, zero_smul, add_zero] using hcomp.tendsto_slope_zero_right
  have hlim : Tendsto (fun t : ℝ => (K : ℝ) * ‖t⁻¹ • (f (u + t • w) - f u)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((K : ℝ) * ‖L w‖)) :=
    ((continuous_const.mul continuous_norm).tendsto (L w)).comp hslope
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have htpos : 0 < t := ht'
  have hdist := hg.dist_le_mul (f (u + t • w)) (f u)
  rw [hl, hl, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg htpos.le] at hdist
  have hmul : t⁻¹ * (t * ‖w‖) ≤ t⁻¹ * ((K : ℝ) * ‖f (u + t • w) - f u‖) :=
    mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr htpos.le)
  rw [← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul] at hmul
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
  linarith

noncomputable def cleOfNormLowerBound {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (C : ℝ)
    (h : ∀ w, ‖w‖ ≤ C * ‖L w‖) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := by
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hle := h w
    change L w = 0 at hw
    rw [hw, norm_zero, mul_zero] at hle
    exact norm_le_zero_iff.mp hle
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv

lemma cleOfNormLowerBound_toCLM {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (C : ℝ)
    (h : ∀ w, ‖w‖ ≤ C * ‖L w‖) :
    (cleOfNormLowerBound L C h).toContinuousLinearMap = L := by
  ext v
  rfl

lemma cleOfNormLowerBound_symm_norm_le {n : ℕ}
    (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ w, ‖w‖ ≤ C * ‖L w‖) :
    ‖(cleOfNormLowerBound L C h).symm.toContinuousLinearMap‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have h1 := h ((cleOfNormLowerBound L C h).symm v)
  have h2 : L ((cleOfNormLowerBound L C h).symm v) = v := by
    change (cleOfNormLowerBound L C h) ((cleOfNormLowerBound L C h).symm v) = v
    exact (cleOfNormLowerBound L C h).apply_symm_apply v
  rw [h2] at h1
  exact h1

lemma hasFDerivAt_inverse {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : NNReal} (hg : LipschitzWith K g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    {u : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hf : HasFDerivAt f L u)
    (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (he : e.toContinuousLinearMap = L) :
    HasFDerivAt g e.symm.toContinuousLinearMap (f u) := by
  rw [hasFDerivAt_iff_isLittleO]
  have hcont : Tendsto g (nhds (f u)) (nhds u) := by
    simpa only [hl u] using hg.continuous.tendsto (f u)
  have h1 : (fun y => f (g y) - f u - L (g y - u)) =o[nhds (f u)] (fun y => g y - u) :=
    hf.isLittleO.comp_tendsto hcont
  have h2 : (fun y => g y - u) =O[nhds (f u)] (fun y => y - f u) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(K : ℝ), Eventually.of_forall fun y => ?_⟩
    have hdist := hg.dist_le_mul y (f u)
    simpa only [hl u, dist_eq_norm] using hdist
  have h3 := h1.trans_isBigO h2
  have h4 : (fun y => -e.symm (f (g y) - f u - L (g y - u))) =o[nhds (f u)]
      (fun y => y - f u) := by
    rw [Asymptotics.isLittleO_iff] at h3 ⊢
    intro c hc
    set M := ‖e.symm.toContinuousLinearMap‖ + 1
    have hM : 0 < M := by positivity
    filter_upwards [h3 (div_pos hc hM)] with y hy
    have hbound : ‖-e.symm (f (g y) - f u - L (g y - u))‖ ≤
        M * ‖f (g y) - f u - L (g y - u)‖ := by
      rw [norm_neg]
      calc ‖e.symm (f (g y) - f u - L (g y - u))‖
          ≤ ‖e.symm.toContinuousLinearMap‖ * ‖f (g y) - f u - L (g y - u)‖ :=
            e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ M * ‖f (g y) - f u - L (g y - u)‖ := by
            gcongr
            linarith
    calc ‖-e.symm (f (g y) - f u - L (g y - u))‖
        ≤ M * ‖f (g y) - f u - L (g y - u)‖ := hbound
      _ ≤ M * (c / M * ‖y - f u‖) := mul_le_mul_of_nonneg_left hy hM.le
      _ = c * ‖y - f u‖ := by field_simp [hM.ne']
  have heq : (fun y => g y - g (f u) - e.symm.toContinuousLinearMap (y - f u)) =
      fun y => -e.symm (f (g y) - f u - L (g y - u)) := by
    funext y
    have hLe : L (g y - u) = e (g y - u) := by
      rw [← he]
      rfl
    rw [hr y, hl u, hLe]
    change g y - u - e.symm (y - f u) = -e.symm (y - f u - e (g y - u))
    rw [map_sub e.symm (y - f u) (e (g y - u)), e.symm_apply_apply]
    abel
  rwa [heq]

lemma bouligand_inv_mem {n : ℕ} {f g : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    {Kf Kg : NNReal} (hfL : LipschitzWith Kf f) (hgL : LipschitzWith Kg g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hL : L ∈ bouligandJacobian f x) :
    ∃ N ∈ bouligandJacobian g (f x), L * N = 1 ∧ N * L = 1 := by
  rcases hL with ⟨u, hu, hd, hlim⟩
  have hbi : ∀ i w, ‖w‖ ≤ (Kg : ℝ) * ‖fderiv ℝ f (u i) w‖ := fun i w =>
    norm_le_mul_fderiv_apply hgL hl (hd i).hasFDerivAt w
  have hbL : ∀ w, ‖w‖ ≤ (Kg : ℝ) * ‖L w‖ := fun w => by
    have heval : Tendsto (fun i => (Kg : ℝ) * ‖fderiv ℝ f (u i) w‖) atTop
        (nhds ((Kg : ℝ) * ‖L w‖)) := by
      have h1 : Tendsto (fun i => fderiv ℝ f (u i) w) atTop (nhds (L w)) :=
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) w).continuous.tendsto L).comp hlim
      exact ((continuous_const.mul continuous_norm).tendsto (L w)).comp h1
    exact ge_of_tendsto heval (Eventually.of_forall fun i => hbi i w)
  let e := cleOfNormLowerBound L (Kg : ℝ) hbL
  have he : e.toContinuousLinearMap = L := cleOfNormLowerBound_toCLM L (Kg : ℝ) hbL
  let N : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := e.symm.toContinuousLinearMap
  have hLN : L * N = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change L (e.symm v) = v
    rw [← he]
    exact e.apply_symm_apply v
  have hNL : N * L = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    change e.symm (L v) = v
    rw [← he]
    exact e.symm_apply_apply v
  let ei : ℕ → ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) := fun i =>
    cleOfNormLowerBound (fderiv ℝ f (u i)) (Kg : ℝ) (hbi i)
  let Ni : ℕ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := fun i => (ei i).symm.toContinuousLinearMap
  have hgd : ∀ i, HasFDerivAt g (Ni i) (f (u i)) := fun i =>
    hasFDerivAt_inverse hgL hl hr (hd i).hasFDerivAt (ei i)
      (cleOfNormLowerBound_toCLM (fderiv ℝ f (u i)) (Kg : ℝ) (hbi i))
  have hNiL : ∀ i, Ni i * fderiv ℝ f (u i) = 1 := fun i => by
    apply ContinuousLinearMap.ext
    intro v
    change (ei i).symm (fderiv ℝ f (u i) v) = v
    rw [← cleOfNormLowerBound_toCLM (fderiv ℝ f (u i)) (Kg : ℝ) (hbi i)]
    exact (ei i).symm_apply_apply v
  have hNi_norm : ∀ i, ‖Ni i‖ ≤ (Kg : ℝ) := fun i =>
    cleOfNormLowerBound_symm_norm_le (fderiv ℝ f (u i)) (Kg : ℝ) Kg.coe_nonneg (hbi i)
  have hNlim : Tendsto Ni atTop (nhds N) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun i => (Kg : ℝ) * ‖L - fderiv ℝ f (u i)‖ * ‖N‖)
        atTop (nhds 0) := by
      have hsub : Tendsto (fun i => ‖fderiv ℝ f (u i) - L‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hlim
      have hsub' : Tendsto (fun i => ‖L - fderiv ℝ f (u i)‖) atTop (nhds 0) := by
        simpa only [norm_sub_rev] using hsub
      simpa only [mul_zero, zero_mul] using
        (tendsto_const_nhds.mul hsub').mul tendsto_const_nhds
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hupper
    have hid : Ni i - N = Ni i * (L - fderiv ℝ f (u i)) * N := by
      calc Ni i - N = Ni i * 1 - 1 * N := by rw [mul_one, one_mul]
        _ = Ni i * (L * N) - (Ni i * fderiv ℝ f (u i)) * N := by rw [hLN, hNiL i]
        _ = Ni i * (L - fderiv ℝ f (u i)) * N := by
            rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
    rw [hid]
    calc ‖Ni i * (L - fderiv ℝ f (u i)) * N‖
        ≤ ‖Ni i * (L - fderiv ℝ f (u i))‖ * ‖N‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Ni i‖ * ‖L - fderiv ℝ f (u i)‖) * ‖N‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((Kg : ℝ) * ‖L - fderiv ℝ f (u i)‖) * ‖N‖ := by
          gcongr
          exact hNi_norm i
  refine ⟨N, ⟨fun i => f (u i), (hfL.continuous.tendsto x).comp hu,
    fun i => (hgd i).differentiableAt, ?_⟩, hLN, hNL⟩
  have heq : (fun i => fderiv ℝ g (f (u i))) = Ni := funext fun i => (hgd i).fderiv
  rwa [heq]

lemma general_inclusion {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hf : ∃ K, LipschitzWith K f) (hg : ∃ K, LipschitzWith K g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f) :
    clarkeJacobian g (f x) ⊆
      convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  rcases hf with ⟨Kf, hfL⟩
  rcases hg with ⟨Kg, hgL⟩
  rw [clarke_eq_convexHull_bouligand]
  apply convexHull_mono
  intro N hN
  obtain ⟨L, hL, hNL, hLN⟩ := bouligand_inv_mem hgL hfL hr hl hN
  rw [hl x] at hL
  exact ⟨L, subset_convexHull ℝ _ hL, hLN, hNL⟩

lemma mem_convexHull_real_bounds {S : Set ℝ} {t : ℝ} (ht : t ∈ convexHull ℝ S) :
    ∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≤ t ∧ t ≤ t₂ := by
  let I : Set ℝ := {y | ∃ t₁ ∈ S, ∃ t₂ ∈ S, t₁ ≤ y ∧ y ≤ t₂}
  have hSI : S ⊆ I := fun s hs => ⟨s, hs, s, hs, le_rfl, le_rfl⟩
  have hconv : Convex ℝ I := by
    rw [convex_iff_add_mem]
    rintro x ⟨a₁, ha₁, a₂, ha₂, hax1, hax2⟩ y ⟨b₁, hb₁, b₂, hb₂, hby1, hby2⟩ u v hu hv huv
    refine ⟨min a₁ b₁, ?_, max a₂ b₂, ?_, ?_, ?_⟩
    · rcases min_choice a₁ b₁ with h | h <;> rw [h] <;> assumption
    · rcases max_choice a₂ b₂ with h | h <;> rw [h] <;> assumption
    · change min a₁ b₁ ≤ u * x + v * y
      have h1 : min a₁ b₁ ≤ x := le_trans (min_le_left a₁ b₁) hax1
      have h2 : min a₁ b₁ ≤ y := le_trans (min_le_right a₁ b₁) hby1
      calc min a₁ b₁ = u * min a₁ b₁ + v * min a₁ b₁ := by rw [← add_mul, huv, one_mul]
        _ ≤ u * x + v * y := add_le_add (mul_le_mul_of_nonneg_left h1 hu)
            (mul_le_mul_of_nonneg_left h2 hv)
    · change u * x + v * y ≤ max a₂ b₂
      have h1 : x ≤ max a₂ b₂ := le_trans hax2 (le_max_left a₂ b₂)
      have h2 : y ≤ max a₂ b₂ := le_trans hby2 (le_max_right a₂ b₂)
      calc u * x + v * y ≤ u * max a₂ b₂ + v * max a₂ b₂ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)
        _ = max a₂ b₂ := by rw [← add_mul, huv, one_mul]
  exact convexHull_min hSI hconv ht

lemma inv_unique {n : ℕ} {M N₁ N₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (h1 : M * N₁ = 1 ∧ N₁ * M = 1) (h2 : M * N₂ = 1 ∧ N₂ * M = 1) :
    N₁ = N₂ := by
  calc N₁ = N₁ * 1 := (mul_one N₁).symm
    _ = N₁ * (M * N₂) := by rw [h2.1]
    _ = (N₁ * M) * N₂ := (mul_assoc N₁ M N₂).symm
    _ = 1 * N₂ := by rw [h1.2]
    _ = N₂ := one_mul N₂

lemma sherman_morrison {n : ℕ}
    (A₀ B₀ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hAB : A₀ * B₀ = 1) (hBA : B₀ * A₀ = 1)
    (u : Fin n → ℝ) (φ : (Fin n → ℝ) →L[ℝ] ℝ)
    (s : ℝ) (hs : 1 + s * φ (B₀ u) ≠ 0) :
    let R := φ.smulRight u
    let S := (φ.comp B₀).smulRight (B₀ u)
    let Q := B₀ - (s / (1 + s * φ (B₀ u))) • S
    (A₀ + s • R) * Q = 1 ∧ Q * (A₀ + s • R) = 1 := by
  intro R S Q
  have hABv : ∀ v, A₀ (B₀ v) = v := fun v => by
    change (A₀ * B₀) v = v
    rw [hAB]
    rfl
  have hBAv : ∀ v, B₀ (A₀ v) = v := fun v => by
    change (B₀ * A₀) v = v
    rw [hBA]
    rfl
  set α := φ (B₀ u)
  set c := s / (1 + s * α)
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change (A₀ + s • R) (B₀ v - c • (φ (B₀ v) • B₀ u)) = v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, R, map_sub,
      map_smul, hABv]
    have hu1 : u + s • (α • u) = (1 + s * α) • u := by
      rw [smul_smul, add_smul, one_smul]
    rw [hu1, smul_smul, smul_smul, smul_smul]
    have hcoeff : s * φ (B₀ v) - c * φ (B₀ v) * (1 + s * α) = 0 := by
      dsimp only [c]
      field_simp [hs]
      ring
    calc v + (s * φ (B₀ v)) • u - (c * φ (B₀ v) * (1 + s * α)) • u
        = v + (s * φ (B₀ v) - c * φ (B₀ v) * (1 + s * α)) • u := by
            rw [sub_smul]
            abel
      _ = v := by rw [hcoeff, zero_smul, add_zero]
  · apply ContinuousLinearMap.ext
    intro v
    change B₀ (A₀ v + s • (φ v • u)) - c • (φ (B₀ (A₀ v + s • (φ v • u))) • B₀ u) = v
    simp only [map_add, map_smul, hBAv]
    have hcoeff : s - c * (1 + s * α) = 0 := by
      dsimp only [c]
      field_simp [hs]
      ring
    have hvec : s • (φ v • B₀ u) - c • ((φ v + s * (φ v * α)) • B₀ u) = 0 := by
      rw [smul_smul, smul_smul, ← sub_smul]
      have hfactor : s * φ v - c * (φ v + s * (φ v * α)) = (s - c * (1 + s * α)) * φ v := by ring
      rw [hfactor, hcoeff, zero_mul, zero_smul]
    calc v + s • (φ v • B₀ u) - c • ((φ v + s * (φ v * α)) • B₀ u)
        = v + (s • (φ v • B₀ u) - c • ((φ v + s * (φ v * α)) • B₀ u)) := by abel
      _ = v := by rw [hvec, add_zero]

lemma affine_no_zero_same_sign {t₁ t₂ a b α : ℝ}
    (ha : a ∈ Set.Icc t₁ t₂) (hb : b ∈ Set.Icc t₁ t₂)
    (hno : ∀ s ∈ Set.Icc t₁ t₂, 1 + s * α ≠ 0) :
    0 < (1 + a * α) * (1 + b * α) := by
  by_contra hle
  push Not at hle
  have hne_a : 1 + a * α ≠ 0 := hno a ha
  have hne_b : 1 + b * α ≠ 0 := hno b hb
  have hlt : (1 + a * α) * (1 + b * α) < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hne_a hne_b)
  have hα : α ≠ 0 := by
    rintro rfl
    norm_num at hlt
  let s : ℝ := -1 / α
  have hs0 : 1 + s * α = 0 := by
    dsimp only [s]
    field_simp [hα]
    ring
  have hs_mem : s ∈ Set.Icc t₁ t₂ := by
    rcases lt_or_gt_of_ne hα with hαn | hαp
    · have hcases : (1 + a * α < 0 ∧ 0 < 1 + b * α) ∨ (0 < 1 + a * α ∧ 1 + b * α < 0) :=
        mul_neg_iff.mp hlt |>.symm
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · have : b < s := by
            dsimp only [s]
            rw [lt_div_iff_of_neg hαn]
            linarith
          linarith [hb.1]
        · have : s < a := by
            dsimp only [s]
            rw [div_lt_iff_of_neg hαn]
            linarith
          linarith [ha.2]
      · constructor
        · have : a < s := by
            dsimp only [s]
            rw [lt_div_iff_of_neg hαn]
            linarith
          linarith [ha.1]
        · have : s < b := by
            dsimp only [s]
            rw [div_lt_iff_of_neg hαn]
            linarith
          linarith [hb.2]
    · have hcases : (1 + a * α < 0 ∧ 0 < 1 + b * α) ∨ (0 < 1 + a * α ∧ 1 + b * α < 0) :=
        mul_neg_iff.mp hlt |>.symm
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · have : a < s := by
            dsimp only [s]
            rw [lt_div_iff₀ hαp]
            linarith
          linarith [ha.1]
        · have : s < b := by
            dsimp only [s]
            rw [div_lt_iff₀ hαp]
            linarith
          linarith [hb.2]
      · constructor
        · have : b < s := by
            dsimp only [s]
            rw [lt_div_iff₀ hαp]
            linarith
          linarith [hb.1]
        · have : s < a := by
            dsimp only [s]
            rw [div_lt_iff₀ hαp]
            linarith
          linarith [ha.2]
  exact hno s hs_mem hs0

lemma rank_one_line_equality {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hf : ∃ K, LipschitzWith K f) (hg : ∃ K, LipschitzWith K g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hunit : ∀ M ∈ clarkeJacobian f x, IsUnit M)
    (hline : ∃ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (u : Fin n → ℝ) (φ : (Fin n → ℝ) →L[ℝ] ℝ),
      ∀ M ∈ clarkeJacobian f x, ∃ t : ℝ, M = A + t • φ.smulRight u) :
    clarkeJacobian g (f x) =
      convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  apply Set.Subset.antisymm (general_inclusion f g x hf hg hl hr)
  rcases hf with ⟨Kf, hfL⟩
  rcases hg with ⟨Kg, hgL⟩
  rcases hline with ⟨A, u, φ, hMline⟩
  set R : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := φ.smulRight u
  by_cases hBempty : (bouligandJacobian f x).Nonempty
  · rcases hBempty with ⟨A₀, hA₀B⟩
    have hA₀C : A₀ ∈ clarkeJacobian f x := subset_convexHull ℝ _ hA₀B
    obtain ⟨B₀, hB₀B, hA₀B₀, hB₀A₀⟩ := bouligand_inv_mem hfL hgL hl hr hA₀B
    obtain ⟨t₀, ht₀⟩ := hMline A₀ hA₀C
    have hMline0 : ∀ M ∈ clarkeJacobian f x, ∃ t : ℝ, M = A₀ + t • R := by
      intro M hM
      obtain ⟨t, rfl⟩ := hMline M hM
      refine ⟨t - t₀, ?_⟩
      rw [ht₀, add_assoc, ← add_smul]
      congr 2
      ring
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro N ⟨M, hMC, hMN, hNM⟩
    by_cases hR0 : R = 0
    · obtain ⟨t, rfl⟩ := hMline0 M hMC
      simp only [hR0, smul_zero, add_zero] at hMN hNM
      have hNB₀ : N = B₀ := inv_unique ⟨hMN, hNM⟩ ⟨hA₀B₀, hB₀A₀⟩
      rw [hNB₀]
      exact subset_convexHull ℝ _ hB₀B
    · have hu0 : u ≠ 0 := by
        intro hu
        apply hR0
        ext v
        simp [R, hu]
      let T : Set ℝ := {t : ℝ | A₀ + t • R ∈ bouligandJacobian f x}
      let ψ : ℝ →ᵃ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
        { toFun := fun t => A₀ + t • R
          linear := ContinuousLinearMap.toSpanSingleton ℝ R |>.toLinearMap
          map_vadd' := fun p v => by
            simp only [vadd_eq_add, ContinuousLinearMap.coe_coe,
              ContinuousLinearMap.toSpanSingleton_apply]
            rw [add_smul]
            abel }
      have hψB : bouligandJacobian f x ⊆ ψ '' T := by
        intro L hLB
        obtain ⟨t, ht⟩ := hMline0 L (subset_convexHull ℝ _ hLB)
        refine ⟨t, ?_, ht.symm⟩
        show A₀ + t • R ∈ bouligandJacobian f x
        rwa [← ht]
      have hMCψ : M ∈ ψ '' convexHull ℝ T := by
        have hsub : clarkeJacobian f x ⊆ convexHull ℝ (ψ '' T) := convexHull_mono hψB
        rw [← ψ.image_convexHull] at hsub
        exact hsub hMC
      rcases hMCψ with ⟨t, htT, rfl⟩
      obtain ⟨t₁, ht₁, t₂, ht₂, hle1, hle2⟩ := mem_convexHull_real_bounds htT
      have hM1B : A₀ + t₁ • R ∈ bouligandJacobian f x := ht₁
      have hM2B : A₀ + t₂ • R ∈ bouligandJacobian f x := ht₂
      have hM1C : A₀ + t₁ • R ∈ clarkeJacobian f x := subset_convexHull ℝ _ hM1B
      have hM2C : A₀ + t₂ • R ∈ clarkeJacobian f x := subset_convexHull ℝ _ hM2B
      set α := φ (B₀ u)
      have hno : ∀ s ∈ Set.Icc t₁ t₂, 1 + s * α ≠ 0 := by
        intro s hs hzero
        have hsC : A₀ + s • R ∈ clarkeJacobian f x := by
          by_cases h12 : t₁ = t₂
          · have hst : s = t₁ := le_antisymm (h12 ▸ hs.2) hs.1
            rwa [hst]
          · have hlt : t₁ < t₂ := lt_of_le_of_ne (le_trans hs.1 hs.2) h12
            let lam := (s - t₁) / (t₂ - t₁)
            have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hlt).le
            have hlam1 : 0 ≤ 1 - lam := by
              dsimp only [lam]
              rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]
              linarith [hs.2]
            have hcomb := (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hM1C hM2C hlam1 hlam0
              (by ring)
            have heq : (1 - lam) • (A₀ + t₁ • R) + lam • (A₀ + t₂ • R) = A₀ + s • R := by
              rw [smul_add, smul_add, smul_smul, smul_smul]
              have hA : (1 - lam) • A₀ + lam • A₀ = A₀ := by
                rw [← add_smul]
                simp
              have hR : ((1 - lam) * t₁) • R + (lam * t₂) • R = s • R := by
                rw [← add_smul]
                congr 1
                dsimp only [lam]
                field_simp [(sub_pos.mpr hlt).ne']
                ring
              calc (1 - lam) • A₀ + ((1 - lam) * t₁) • R + (lam • A₀ + (lam * t₂) • R)
                  = ((1 - lam) • A₀ + lam • A₀) + (((1 - lam) * t₁) • R + (lam * t₂) • R) := by
                      abel
                _ = A₀ + s • R := by rw [hA, hR]
            rwa [heq] at hcomb
        rcases hunit _ hsC with ⟨U, hU⟩
        have hker : (A₀ + s • R) (B₀ u) = 0 := by
          simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, R]
          have hABu : A₀ (B₀ u) = u := by
            change (A₀ * B₀) u = u
            rw [hA₀B₀]
            rfl
          rw [hABu]
          calc u + s • (α • u) = (1 + s * α) • u := by rw [smul_smul, add_smul, one_smul]
            _ = 0 := by rw [hzero, zero_smul]
        have hB₀u0 : B₀ u = 0 := by
          have hUinv : (↑(U⁻¹) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) * (A₀ + s • R) = 1 := by
            rw [← hU]
            exact_mod_cast U.inv_mul
          calc B₀ u = (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (B₀ u) := rfl
            _ = ((↑(U⁻¹) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) * (A₀ + s • R)) (B₀ u) := by
                rw [hUinv]
            _ = (↑(U⁻¹) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ((A₀ + s • R) (B₀ u)) := rfl
            _ = 0 := by rw [hker, map_zero]
        apply hu0
        calc u = (A₀ * B₀) u := by rw [hA₀B₀]; rfl
          _ = A₀ (B₀ u) := rfl
          _ = 0 := by rw [hB₀u0, map_zero]
      let S_op := (φ.comp B₀).smulRight (B₀ u)
      let Q : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
        fun s => B₀ - (s / (1 + s * α)) • S_op
      have hQ1_inv := sherman_morrison A₀ B₀ hA₀B₀ hB₀A₀ u φ t₁ (hno t₁ ⟨le_rfl, le_trans hle1 hle2⟩)
      have hQ2_inv := sherman_morrison A₀ B₀ hA₀B₀ hB₀A₀ u φ t₂ (hno t₂ ⟨le_trans hle1 hle2, le_rfl⟩)
      have hQt_inv := sherman_morrison A₀ B₀ hA₀B₀ hB₀A₀ u φ t (hno t ⟨hle1, hle2⟩)
      obtain ⟨N₁, hN₁B, h1a, h1b⟩ := bouligand_inv_mem hfL hgL hl hr hM1B
      obtain ⟨N₂, hN₂B, h2a, h2b⟩ := bouligand_inv_mem hfL hgL hl hr hM2B
      have hQ1C : Q t₁ ∈ clarkeJacobian g (f x) := by
        have : Q t₁ = N₁ := inv_unique hQ1_inv ⟨h1a, h1b⟩
        rw [this]
        exact subset_convexHull ℝ _ hN₁B
      have hQ2C : Q t₂ ∈ clarkeJacobian g (f x) := by
        have : Q t₂ = N₂ := inv_unique hQ2_inv ⟨h2a, h2b⟩
        rw [this]
        exact subset_convexHull ℝ _ hN₂B
      have hNQt : N = Q t := inv_unique ⟨hMN, hNM⟩ hQt_inv
      rw [hNQt]
      let h : ℝ → ℝ := fun s => s / (1 + s * α)
      have hd1 : 1 + t₁ * α ≠ 0 := hno t₁ ⟨le_rfl, le_trans hle1 hle2⟩
      have hdt : 1 + t * α ≠ 0 := hno t ⟨hle1, hle2⟩
      have hd2 : 1 + t₂ * α ≠ 0 := hno t₂ ⟨le_trans hle1 hle2, le_rfl⟩
      have hpos1 : 0 < (1 + t₁ * α) * (1 + t * α) :=
        affine_no_zero_same_sign ⟨le_rfl, le_trans hle1 hle2⟩ ⟨hle1, hle2⟩ hno
      have hpos2 : 0 < (1 + t * α) * (1 + t₂ * α) :=
        affine_no_zero_same_sign ⟨hle1, hle2⟩ ⟨le_trans hle1 hle2, le_rfl⟩ hno
      have hh1 : h t₁ ≤ h t := by
        rw [← sub_nonneg]
        have hdiff : h t - h t₁ = (t - t₁) / ((1 + t₁ * α) * (1 + t * α)) := by
          dsimp only [h]
          rw [div_sub_div _ _ hdt hd1]
          congr 1 <;> ring
        rw [hdiff]
        exact div_nonneg (sub_nonneg.mpr hle1) hpos1.le
      have hh2 : h t ≤ h t₂ := by
        rw [← sub_nonneg]
        have hdiff : h t₂ - h t = (t₂ - t) / ((1 + t * α) * (1 + t₂ * α)) := by
          dsimp only [h]
          rw [div_sub_div _ _ hd2 hdt]
          congr 1 <;> ring
        rw [hdiff]
        exact div_nonneg (sub_nonneg.mpr hle2) hpos2.le
      by_cases hheq : h t₁ = h t₂
      · have hht : h t = h t₁ := le_antisymm (hheq ▸ hh2) hh1
        have hQeq : Q t = Q t₁ := by
          dsimp only [Q]
          change B₀ - h t • S_op = B₀ - h t₁ • S_op
          rw [hht]
        rwa [hQeq]
      · have hhlt : h t₁ < h t₂ := lt_of_le_of_ne (le_trans hh1 hh2) hheq
        let lam := (h t - h t₁) / (h t₂ - h t₁)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hh1) (sub_pos.mpr hhlt).le
        have hlam1 : 0 ≤ 1 - lam := by
          dsimp only [lam]
          rw [sub_nonneg, div_le_one (sub_pos.mpr hhlt)]
          linarith
        have hcomb := (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hQ1C hQ2C hlam1 hlam0
          (by ring)
        have hQeq : (1 - lam) • Q t₁ + lam • Q t₂ = Q t := by
          dsimp only [Q]
          change (1 - lam) • (B₀ - h t₁ • S_op) + lam • (B₀ - h t₂ • S_op) = B₀ - h t • S_op
          rw [smul_sub, smul_sub, smul_smul, smul_smul]
          have hB : (1 - lam) • B₀ + lam • B₀ = B₀ := by
            rw [← add_smul]
            simp
          have hS : ((1 - lam) * h t₁) • S_op + (lam * h t₂) • S_op = h t • S_op := by
            rw [← add_smul]
            congr 1
            dsimp only [lam]
            field_simp [(sub_pos.mpr hhlt).ne']
            ring
          calc (1 - lam) • B₀ - ((1 - lam) * h t₁) • S_op +
                (lam • B₀ - (lam * h t₂) • S_op)
              = ((1 - lam) • B₀ + lam • B₀) -
                (((1 - lam) * h t₁) • S_op + (lam * h t₂) • S_op) := by abel
            _ = B₀ - h t • S_op := by rw [hB, hS]
        rwa [hQeq] at hcomb
  · rw [Set.not_nonempty_iff_eq_empty] at hBempty
    have hCempty : clarkeJacobian f x = ∅ := by
      rw [clarke_eq_convexHull_bouligand, hBempty, convexHull_empty]
    have hSempty : {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} = ∅ := by
      ext N
      simp [hCempty]
    rw [hSempty, convexHull_empty]
    exact Set.empty_subset _

lemma dim_one_equality (f g : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (x : Fin 1 → ℝ)
    (hf : ∃ K, LipschitzWith K f) (hg : ∃ K, LipschitzWith K g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hunit : ∀ M ∈ clarkeJacobian f x, IsUnit M) :
    clarkeJacobian g (f x) =
      convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  apply rank_one_line_equality f g x hf hg hl hr hunit
  refine ⟨0, fun _ => (1 : ℝ), ContinuousLinearMap.proj (0 : Fin 1), ?_⟩
  intro M _
  refine ⟨M (fun _ => 1) 0, ?_⟩
  ext v i
  fin_cases i
  have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℝ)) := by
    ext j
    fin_cases j
    simp
  conv_lhs => rw [hv, map_smul]
  simp [mul_comm]

lemma bouligand_eq_singleton_of_hasStrictFDerivAt {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hstrict : HasStrictFDerivAt f A x)
    {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (hL : L ∈ bouligandJacobian f x) :
    L = A := by
  rcases hL with ⟨u, hu, hd, hlim⟩
  apply eq_of_sub_eq_zero
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hiso := (Asymptotics.isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp hstrict)) hε
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hiso
  rcases hiso with ⟨U, hU, V, hV, hUV⟩
  have hW : U ∩ V ∈ nhds x := Filter.inter_mem hU hV
  rcases Metric.mem_nhds_iff.mp hW with ⟨δ, hδ, hball⟩
  have hev : ∀ᶠ i in atTop, u i ∈ Metric.ball x δ := hu (Metric.ball_mem_nhds x hδ)
  have hbound : ∀ᶠ i in atTop, ‖fderiv ℝ f (u i) - A‖ ≤ ε := by
    filter_upwards [hev] with i hui
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro v
    have hspan : HasFDerivAt (fun t : ℝ => t • v)
        (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
    have ht : HasDerivAt (fun t : ℝ => u i + t • v) v 0 := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hspan.hasDerivAt.const_add (u i)
    have hcomp : HasDerivAt (fun t : ℝ => f (u i + t • v)) (fderiv ℝ f (u i) v) 0 := by
      have hfu : HasFDerivAt f (fderiv ℝ f (u i)) (u i + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using (hd i).hasFDerivAt
      exact hfu.comp_hasDerivAt 0 ht
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (u i + t • v) - f (u i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f (u i) v)) := by
      simpa only [zero_add, zero_smul, add_zero] using hcomp.tendsto_slope_zero_right
    have hsub : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (u i + t • v) - f (u i)) - A v‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖(fderiv ℝ f (u i) - A) v‖) := by
      simpa only [sub_apply] using
        (hslope.sub tendsto_const_nhds).norm
    apply le_of_tendsto hsub
    have hball_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), u i + t • v ∈ Metric.ball x δ := by
      have hcont : ContinuousAt (fun t : ℝ => u i + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : u i + (0 : ℝ) • v ∈ Metric.ball x δ := by
        simpa only [zero_smul, add_zero] using hui
      exact nhdsWithin_le_nhds (hcont.eventually (Metric.isOpen_ball.mem_nhds h0))
    filter_upwards [self_mem_nhdsWithin, hball_ev] with t ht' htv
    have htpos : 0 < t := ht'
    have hp : (u i + t • v, u i) ∈ U ×ˢ V :=
      ⟨(hball htv).1, (hball hui).2⟩
    have hineq := hUV hp
    change ‖f (u i + t • v) - f (u i) - A ((u i + t • v) - u i)‖ ≤
      ε * ‖(u i + t • v) - u i‖ at hineq
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg htpos.le] at hineq
    have hrew : t⁻¹ • (f (u i + t • v) - f (u i)) - A v =
        t⁻¹ • (f (u i + t • v) - f (u i) - t • A v) := by
      symm
      rw [smul_sub, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    have hmul := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr htpos.le)
    have hrhs : t⁻¹ * (ε * (t * ‖v‖)) = ε * ‖v‖ := by
      field_simp [htpos.ne']
    linarith
  have hnorm_lim : Tendsto (fun i => ‖fderiv ℝ f (u i) - A‖) atTop (nhds ‖L - A‖) :=
    (hlim.sub tendsto_const_nhds).norm
  exact le_of_tendsto hnorm_lim hbound

lemma strict_diff_equality {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (hf : ∃ K, LipschitzWith K f) (hg : ∃ K, LipschitzWith K g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hstrict : HasStrictFDerivAt f A x) :
    clarkeJacobian g (f x) =
      convexHull ℝ {N | ∃ M ∈ clarkeJacobian f x, M * N = 1 ∧ N * M = 1} := by
  rcases hg with ⟨Kg, hgL⟩
  have hCsub : clarkeJacobian f x ⊆ {A} := by
    rw [clarke_eq_convexHull_bouligand]
    refine convexHull_min ?_ (convex_singleton A)
    intro L hL
    exact bouligand_eq_singleton_of_hasStrictFDerivAt hstrict hL
  have hunitA : IsUnit A := by
    have hbA : ∀ w, ‖w‖ ≤ (Kg : ℝ) * ‖A w‖ := fun w =>
      norm_le_mul_fderiv_apply hgL hl hstrict.hasFDerivAt w
    let e := cleOfNormLowerBound A (Kg : ℝ) hbA
    have he := cleOfNormLowerBound_toCLM A (Kg : ℝ) hbA
    refine ⟨⟨A, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
    · apply ContinuousLinearMap.ext
      intro v
      change A (e.symm v) = v
      rw [← he]
      exact e.apply_symm_apply v
    · apply ContinuousLinearMap.ext
      intro v
      change e.symm (A v) = v
      rw [← he]
      exact e.symm_apply_apply v
  apply rank_one_line_equality f g x hf ⟨Kg, hgL⟩ hl hr
  · intro M hM
    have hMA : M = A := hCsub hM
    rwa [hMA]
  · refine ⟨A, 0, 0, fun M hM => ⟨0, ?_⟩⟩
    have hMA : M = A := hCsub hM
    simp [hMA]

end ClarkeInverseSpecialCases

theorem OMA.solution : type_of% @OMA.S_mo_266717_c2.main :=
  ⟨ClarkeInverseExample.counterexample_dim2,
   fun _ f g x hf hg hl hr => ClarkeInverseSpecialCases.general_inclusion f g x hf hg hl hr,
   ClarkeInverseSpecialCases.dim_one_equality,
   fun _ f g x A hf hg hl hr hs =>
     ClarkeInverseSpecialCases.strict_diff_equality f g x A hf hg hl hr hs,
   fun _ f g x hf hg hl hr hu hline =>
     ClarkeInverseSpecialCases.rank_one_line_equality f g x hf hg hl hr hu hline⟩
