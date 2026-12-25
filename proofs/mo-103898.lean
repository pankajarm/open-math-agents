import OMAStatements.S_mo_103898
import Mathlib

namespace OMA_H_O
open OMA.S_mo_103898

lemma dcomm (x y : Vec4) : adsDot x y = adsDot y x := by unfold adsDot; ring

lemma dotD {A B : ℝ → Vec4} {A' B' : Vec4} {s : ℝ} (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun s => adsDot (A s) (B s)) (adsDot A' (B s) + adsDot (A s) B') s := by
  have a := hasDerivAt_pi.1 hA
  have b := hasDerivAt_pi.1 hB
  unfold adsDot
  refine ((((a 0).mul (b 0)).add ((a 1).mul (b 1))).sub ((a 2).mul (b 2))).sub ((a 3).mul (b 3)) |>.congr_deriv ?_
  ring

lemma pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Vec2 → E} {u : Vec2}
    (h : DifferentiableAt ℝ g u) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => g (u + s • (Pi.single i 1 : Vec2))) (partialDir g i u) 0 :=
  h.hasFDerivAt.hasLineDerivAt _

lemma pdDot {A B : Vec2 → Vec4} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (i : Fin 2) (u : Vec2) :
    partialDir (fun v => adsDot (A v) (B v)) i u
      = adsDot (partialDir A i u) (B u) + adsDot (A u) (partialDir B i u) := by
  have hd : DifferentiableAt ℝ (fun v => adsDot (A v) (B v)) u := by
    unfold adsDot
    have a := fun k => differentiableAt_pi.1 (hA u) k
    have b := fun k => differentiableAt_pi.1 (hB u) k
    exact ((((a 0).mul (b 0)).add ((a 1).mul (b 1))).sub ((a 2).mul (b 2))).sub ((a 3).mul (b 3))
  have := (pd hd i).unique (dotD (pd (hA u) i) (pd (hB u) i))
  simpa using this

lemma pdConst {A B : Vec2 → Vec4} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (c : ℝ)
    (h : ∀ v, adsDot (A v) (B v) = c) (i : Fin 2) (u : Vec2) :
    adsDot (partialDir A i u) (B u) + adsDot (A u) (partialDir B i u) = 0 := by
  rw [← pdDot hA hB, funext h]
  simp [partialDir]

lemma pdSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Vec2 → E} {m n : WithTop ℕ∞}
    (h : ContDiff ℝ n g) (hm : m + 1 ≤ n) (i : Fin 2) : ContDiff ℝ m (partialDir g i) :=
  (h.fderiv_right hm).clm_apply contDiff_const

lemma pdSymm {X : Vec2 → Vec4} (h : ContDiff ℝ 3 X) (i j : Fin 2) (u : Vec2) :
    partialDir (partialDir X i) j u = partialDir (partialDir X j) i u := by
  have hs : IsSymmSndFDerivAt ℝ X u := h.contDiffAt.isSymmSndFDerivAt (by simp; norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ X) u :=
    ((h.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) u
  have e : ∀ i j : Fin 2, partialDir (partialDir X i) j u
      = fderiv ℝ (fderiv ℝ X) u (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : Vec2) u)
    unfold partialDir
    rw [this.fderiv]
    simp
  rw [e, e]
  exact hs _ _

lemma frame (a b x n v w : Vec4) (D : ℝ) (hD : D ≠ 0)
    (hdef : D = adsDot a a * adsDot b b - adsDot a b * adsDot a b)
    (hxx : adsDot x x = -1) (hnn : adsDot n n = -1) (hnx : adsDot n x = 0)
    (hax : adsDot a x = 0) (hbx : adsDot b x = 0) (hna : adsDot n a = 0) (hnb : adsDot n b = 0) :
    adsDot v w = (adsDot b b * adsDot v a * adsDot w a
      - adsDot a b * (adsDot v a * adsDot w b + adsDot v b * adsDot w a)
      + adsDot a a * adsDot v b * adsDot w b) / D
      - adsDot v x * adsDot w x - adsDot v n * adsDot w n := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 4) (Fin 4) ℝ, ∀ i, M i = (![a, b, x, n] : Fin 4 → Vec4) i := ⟨![a, b, x, n], fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 4) (Fin 4) ℝ, ∀ i j, N i j =
    (![1, 1, -1, -1] : Fin 4 → ℝ) i * (![(adsDot b b * a i - adsDot a b * b i) / D,
      (adsDot a a * b i - adsDot a b * a i) / D, - x i, - n i] : Fin 4 → ℝ) j := ⟨fun _ _ => _, fun _ _ => rfl⟩
  have key : ∀ p q : Vec4, ∀ r s : ℝ, 
      adsDot p (fun i => (r * a i - s * b i) / D) = (r * adsDot p a - s * adsDot p b) / D := by
    intro p q r s; unfold adsDot; ring
  have h1 : M * N = 1 := by
    have row : ∀ i j, (M * N) i j = adsDot (M i) ((![fun k => (adsDot b b * a k - adsDot a b * b k) / D,
      fun k => (adsDot a a * b k - adsDot a b * a k) / D, fun k => - x k, fun k => - n k] : Fin 4 → Vec4) j) := by
      intro i j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, hN, adsDot] <;> ring
    have k1 : ∀ p : Vec4, adsDot p (fun k => (adsDot b b * a k - adsDot a b * b k) / D)
        = (adsDot b b * adsDot p a - adsDot a b * adsDot p b) / D := by
      intro p; simp only [adsDot]; ring
    have k2 : ∀ p : Vec4, adsDot p (fun k => (adsDot a a * b k - adsDot a b * a k) / D)
        = (adsDot a a * adsDot p b - adsDot a b * adsDot p a) / D := by
      intro p; simp only [adsDot]; ring
    have k3 : ∀ p q : Vec4, adsDot p (fun k => - q k) = - adsDot p q := by
      intro p q; simp only [adsDot]; ring
    have hD' := hD
    rw [hdef] at hD'
    ext i j
    rw [row]
    fin_cases i <;> fin_cases j <;>
      simp [hM, k1, k2, k3, hxx, hnn, hnx, hax, hbx, hna, hnb, dcomm x n, dcomm x a, dcomm x b,
        dcomm a n, dcomm b n, dcomm b a] <;>
      first
        | (rw [div_eq_one_iff_eq hD, hdef]; done)
        | (rw [div_eq_one_iff_eq hD, hdef]; ring; done)
        | (rw [hdef]; field_simp; done)
        | (rw [hdef, div_eq_one_iff_eq hD']; ring)
        | (left; ring)
        | (ring)
  have h2 : N * M = 1 := mul_eq_one_comm.1 h1
  have e : ∀ i j, (N * M) i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := fun i j => by rw [h2]
  have hw : ∀ i, w i = ∑ j, (N * M) i j * w j := by
    intro i; rw [h2]; simp [Matrix.one_apply]
  -- transpose version: v = v N M
  have hv : ∀ j, v j = ∑ i, v i * (N * M) i j := by
    intro j; rw [h2]; simp [Matrix.one_apply]
  have hfin : adsDot v w = adsDot (fun j => ∑ i, v i * (N * M) i j) w := by
    congr 1; exact funext hv
  rw [hfin]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hN, hM]
  simp
  generalize adsDot a a = p
  generalize adsDot b b = q
  generalize adsDot a b = r
  unfold adsDot
  ring

lemma nv1 {X ν : Vec2 → Vec4} {f : Vec2 → ℝ} (hX : Differentiable ℝ X) (hν : Differentiable ℝ ν)
    (hf : Differentiable ℝ f) (t : ℝ) (i : Fin 2) : partialDir (normalVariation X ν f t) i = fun v =>
      Real.cos (t * f v) • partialDir X i v + Real.sin (t * f v) • partialDir ν i v
      + (t * partialDir f i v) • (Real.cos (t * f v) • ν v - Real.sin (t * f v) • X v) := by
  funext v
  have hd : DifferentiableAt ℝ (normalVariation X ν f t) v := by
    unfold normalVariation adsGeodesic
    have := hX v; have := hν v; have := hf v
    fun_prop
  have a := (pd (hf v) i).const_mul t
  refine (pd hd i).unique (((a.cos.smul (pd (hX v) i)).add (a.sin.smul (pd (hν v) i))).congr_deriv ?_)
  ext k; simp; ring

lemma nv2 {X ν : Vec2 → Vec4} {f : Vec2 → ℝ} (hX : ContDiff ℝ 3 X) (hν : ContDiff ℝ 2 ν)
    (hf : ContDiff ℝ 2 f) (t : ℝ) (i j : Fin 2) (v : Vec2) :
    partialDir (partialDir (normalVariation X ν f t) i) j v =
      Real.cos (t * f v) • partialDir (partialDir X i) j v
      + Real.sin (t * f v) • partialDir (partialDir ν i) j v
      + (t * partialDir f j v) • (Real.cos (t * f v) • partialDir ν i v - Real.sin (t * f v) • partialDir X i v)
      + (t * partialDir (partialDir f i) j v) • (Real.cos (t * f v) • ν v - Real.sin (t * f v) • X v)
      + (t * partialDir f i v) • (Real.cos (t * f v) • partialDir ν j v - Real.sin (t * f v) • partialDir X j v
        - (t * partialDir f j v) • (Real.cos (t * f v) • X v + Real.sin (t * f v) • ν v)) := by
  have dX := hX.differentiable (by norm_num)
  have dν := hν.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have dX' := (pdSmooth (m := 1) hX (by norm_num) i).differentiable (by norm_num)
  have dν' := (pdSmooth (m := 1) hν (by norm_num) i).differentiable (by norm_num)
  have df' := (pdSmooth (m := 1) hf (by norm_num) i).differentiable (by norm_num)
  rw [nv1 dX dν df]
  have a := (pd (df v) j).const_mul t
  have b := (pd (df' v) j).const_mul t
  refine (pd (by
    have := dX v; have := dν v; have := df v; have := dX' v; have := dν' v; have := df' v
    fun_prop) j).unique ((((a.cos.smul (pd (dX' v) j)).add (a.sin.smul (pd (dν' v) j))).add
      (b.smul ((a.cos.smul (pd (dν v) j)).sub (a.sin.smul (pd (dX v) j))))).congr_deriv ?_)
  ext k; simp; ring

end OMA_H_O

open OMA.S_mo_103898 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_103898.main := by
  intro X ν f νt u hX hν hf hXX hνν hνX hνi hdet h0 hdiff hn ht ho
  have dX := hX.differentiable (by norm_num)
  have dν := hν.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have dX' := fun i => (pdSmooth (m := 1) hX (by norm_num) i).differentiable (by norm_num)
  have dν' := fun i => (pdSmooth (m := 1) hν (by norm_num) i).differentiable (by norm_num)
  constructor
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · have a := hXX u
      have b := hνν u
      have c := hνX u
      have d := Real.sin_sq_add_cos_sq s
      simp only [adsDot, adsGeodesic, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      linear_combination (Real.cos s)^2 * a + (Real.sin s)^2 * b + 2 * Real.sin s * Real.cos s * c - d
    · exact ((Real.hasDerivAt_cos s).smul_const (X u)).add ((Real.hasDerivAt_sin s).smul_const (ν u))
    · refine (((Real.hasDerivAt_sin s).neg.smul_const (X u)).add ((Real.hasDerivAt_cos s).smul_const (ν u))).congr_deriv ?_
      ext k; simp [adsGeodesic]; ring
  have hXi : ∀ i v, adsDot (partialDir X i v) (X v) = 0 := fun i v => by
    have := pdConst dX dX _ hXX i v
    rw [dcomm (X v)] at this; linarith
  have hνn : ∀ i v, adsDot (partialDir ν i v) (ν v) = 0 := fun i v => by
    have := pdConst dν dν _ hνν i v
    rw [dcomm (ν v)] at this; linarith
  have hνiX : ∀ i, adsDot (partialDir ν i u) (X u) = 0 := fun i => by
    have := pdConst dν dX _ hνX i u
    rw [hνi] at this; linarith
  have hνiXj : ∀ i j, adsDot (partialDir ν j u) (partialDir X i u) = - sffEntry X ν i j u := fun i j => by
    have := pdConst dν (dX' i) _ (fun v => hνi v i) j u
    rw [dcomm (ν u)] at this; unfold sffEntry; linarith
  have hXijX : ∀ i j, adsDot (partialDir (partialDir X i) j u) (X u) = - metricEntry X i j u := fun i j => by
    have := pdConst (dX' i) dX _ (hXi i) j u
    unfold metricEntry; linarith
  have hνij : ∀ i j, adsDot (partialDir (partialDir ν i) j u) (ν u)
      = - adsDot (partialDir ν i u) (partialDir ν j u) := fun i j => by
    have := pdConst (dν' i) dν _ (hνn i) j u
    linarith
  obtain ⟨N, hN⟩ : ∃ N, HasDerivAt (fun t => νt t u) N 0 := ⟨_, hdiff.hasDerivAt⟩
  have a0 : HasDerivAt (fun t : ℝ => t * f u) (f u) 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const (f u)
  have c0 : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const c
  have F0 : HasDerivAt (fun t => normalVariation X ν f t u) (f u • ν u) 0 := by
    refine ((a0.cos.smul_const (X u)).add (a0.sin.smul_const (ν u))).congr_deriv ?_
    ext k; simp
  have F1 : ∀ i, HasDerivAt (fun t => partialDir (normalVariation X ν f t) i u)
      (f u • partialDir ν i u + partialDir f i u • ν u) 0 := by
    intro i
    simp only [nv1 dX dν df]
    refine (((a0.cos.smul_const (partialDir X i u)).add (a0.sin.smul_const (partialDir ν i u))).add
      ((c0 (partialDir f i u)).smul ((a0.cos.smul_const (ν u)).sub (a0.sin.smul_const (X u))))).congr_deriv ?_
    ext k; simp
  have F2 : ∀ i j, HasDerivAt (fun t => partialDir (partialDir (normalVariation X ν f t) i) j u)
      (f u • partialDir (partialDir ν i) j u + partialDir f j u • partialDir ν i u
        + partialDir (partialDir f i) j u • ν u + partialDir f i u • partialDir ν j u) 0 := by
    intro i j
    simp only [nv2 hX hν hf]
    refine ((((a0.cos.smul_const (partialDir (partialDir X i) j u)).add
      (a0.sin.smul_const (partialDir (partialDir ν i) j u))).add
      ((c0 (partialDir f j u)).smul ((a0.cos.smul_const (partialDir ν i u)).sub (a0.sin.smul_const (partialDir X i u))))).add
      ((c0 (partialDir (partialDir f i) j u)).smul ((a0.cos.smul_const (ν u)).sub (a0.sin.smul_const (X u))))).add
      ((c0 (partialDir f i u)).smul (((a0.cos.smul_const (partialDir ν j u)).sub (a0.sin.smul_const (partialDir X j u))).sub
        ((c0 (partialDir f j u)).smul ((a0.cos.smul_const (X u)).add (a0.sin.smul_const (ν u)))))) |>.congr_deriv ?_
    ext k; simp
  have Z0 : normalVariation X ν f 0 u = X u := by simp [normalVariation, adsGeodesic]
  have Z1 : ∀ i, partialDir (normalVariation X ν f 0) i u = partialDir X i u := by
    intro i; rw [nv1 dX dν df]; simp
  have Z2 : ∀ i j, partialDir (partialDir (normalVariation X ν f 0) i) j u = partialDir (partialDir X i) j u := by
    intro i j; rw [nv2 hX hν hf]; simp
  have ladd : ∀ x y z : Vec4, adsDot (x + y) z = adsDot x z + adsDot y z := by
    intro x y z; simp [adsDot]; ring
  have lsm : ∀ (c : ℝ) (x z : Vec4), adsDot (c • x) z = c * adsDot x z := by
    intro c x z; simp [adsDot]; ring
  have N1 : adsDot N (ν u) = 0 := by
    have := (dotD hN hN).unique ((hasDerivAt_const (0:ℝ) (-1:ℝ)).congr_of_eventuallyEq hn)
    simp only [h0] at this
    rw [dcomm (ν u)] at this; linarith
  have N2 : adsDot N (X u) = f u := by
    have := (dotD hN F0).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ht)
    simp only [h0, Z0] at this
    rw [dcomm (ν u), lsm, hνν] at this; linarith
  have N3 : ∀ i, adsDot N (partialDir X i u) = partialDir f i u := by
    intro i
    have := (dotD hN (F1 i)).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (ho.mono fun t h => h i))
    simp only [h0, Z1] at this
    rw [dcomm (ν u), ladd, lsm, lsm, hνν, hνn] at this; linarith
  have gs : metricEntry X 1 0 u = metricEntry X 0 1 u := dcomm _ _
  have hs : sffEntry X ν 1 0 u = sffEntry X ν 0 1 u := by unfold sffEntry; rw [pdSymm hX]
  have hD0 : metricDet X u ≠ 0 := hdet.ne'
  have fr := fun v w => frame (partialDir X 0 u) (partialDir X 1 u) (X u) (ν u) v w (metricDet X u) hD0
    (by unfold metricDet; rw [gs]; rfl) (hXX u) (hνν u) (hνX u) (hXi 0 u) (hXi 1 u) (hνi u 0) (hνi u 1)
  have G : ∀ i j, HasDerivAt (fun t => metricEntry (normalVariation X ν f t) i j u)
      (-2 * f u * sffEntry X ν i j u) 0 := by
    intro i j
    refine (dotD (F1 i) (F1 j)).congr_deriv ?_
    have s : sffEntry X ν j i u = sffEntry X ν i j u := by unfold sffEntry; rw [pdSymm hX]
    simp only [Z1]
    rw [dcomm (partialDir X i u)]
    simp only [ladd, lsm, hνi, hνiXj, s]
    ring
  have Hh : ∀ i j, HasDerivAt (fun t => sffEntry (normalVariation X ν f t) (νt t) i j u)
      (- f u * adsDot (partialDir ν i u) (partialDir ν j u) - partialDir (partialDir f i) j u
        + adsDot (partialDir (partialDir X i) j u) N) 0 := by
    intro i j
    refine (dotD (F2 i j) hN).congr_deriv ?_
    simp only [Z2, h0, ladd, lsm, hνij, hνn, hνν]
    ring
  have G0 : ∀ i j, metricEntry (normalVariation X ν f 0) i j u = metricEntry X i j u := by
    intro i j; simp only [metricEntry, Z1]
  have H0 : ∀ i j, sffEntry (normalVariation X ν f 0) (νt 0) i j u = sffEntry X ν i j u := by
    intro i j; simp only [sffEntry, Z2, h0]
  have Dt := ((G 0 0).mul (G 1 1)).sub ((G 0 1).mul (G 1 0))
  have hDt : metricEntry (normalVariation X ν f 0) 0 0 u * metricEntry (normalVariation X ν f 0) 1 1 u
     - metricEntry (normalVariation X ν f 0) 0 1 u * metricEntry (normalVariation X ν f 0) 1 0 u ≠ 0 := by
    simp only [G0]; exact hD0
  have T := ((((((G 1 1).div Dt hDt).mul (Hh 0 0)).add (((G 0 1).neg.div Dt hDt).mul (Hh 0 1))).add
    ((((G 1 0).neg.div Dt hDt).mul (Hh 1 0)).add (((G 0 0).div Dt hDt).mul (Hh 1 1))))).const_mul (1/2 : ℝ)
  have dm : ∀ i j k, partialDir (metricEntry X i j) k u =
      adsDot (partialDir (partialDir X i) k u) (partialDir X j u)
      + adsDot (partialDir (partialDir X j) k u) (partialDir X i u) := by
    intro i j k
    rw [dcomm (partialDir (partialDir X j) k u)]
    exact pdDot (dX' i) (dX' j) k u
  refine (T.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [meanCurvature, metricInv, metricDet, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Pi.sub_apply]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Pi.sub_apply, G0, H0]
    simp only [fr (partialDir ν _ u) (partialDir ν _ u), fr _ N, hνiXj, hνiX, hνn, hXijX, N1, N2, N3]
    simp only [laplaceBeltrami, normSqShape, christoffel, Fin.sum_univ_two, metricInv, dm, pdSymm hX 1 0 u]
    change _ = _
    have e00 : adsDot (partialDir X 0 u) (partialDir X 0 u) = metricEntry X 0 0 u := rfl
    have e01 : adsDot (partialDir X 0 u) (partialDir X 1 u) = metricEntry X 0 1 u := rfl
    have e11 : adsDot (partialDir X 1 u) (partialDir X 1 u) = metricEntry X 1 1 u := rfl
    have hD : metricDet X u = metricEntry X 0 0 u * metricEntry X 1 1 u - metricEntry X 0 1 u * metricEntry X 0 1 u := by
      unfold metricDet; rw [gs]
    simp only [e00, e01, e11, gs, hs]
    rw [← hD]
    generalize metricDet X u = D at *
    generalize metricEntry X 0 0 u = g00 at *
    generalize metricEntry X 0 1 u = g01 at *
    generalize metricEntry X 1 1 u = g11 at *
    generalize sffEntry X ν 0 0 u = h00 at *
    generalize sffEntry X ν 0 1 u = h01 at *
    generalize sffEntry X ν 1 1 u = h11 at *
    generalize f u = fu at *
    generalize partialDir f 0 u = f0 at *
    generalize partialDir f 1 u = f1 at *
    clear * - hD0 hD
    field_simp
    rw [hD]
    ring
