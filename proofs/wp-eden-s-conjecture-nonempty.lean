import OMAStatements.S_wp_eden_s_conjecture_nonempty
import Mathlib
namespace OMA_H_O
open Real OMA.S_wp_eden_s_conjecture_nonempty

noncomputable def H (a b : ℝ) : ℝ := (a + √(a^2+4*b))/2
lemma H_eq {a b : ℝ} (hb : 0 ≤ b) : H a b ^2 - a * H a b - b = 0 := by
  have := Real.sq_sqrt (show 0 ≤ a^2+4*b by positivity)
  unfold H; nlinarith
lemma H_pos {a b : ℝ} (hb : 0 ≤ b) (h : b = 0 → 0 < a) : 0 < H a b := by
  unfold H
  rcases hb.eq_or_lt with h0 | h0
  · have := h h0.symm
    have := Real.sqrt_nonneg (a^2+4*b)
    linarith
  · have : |a| < √(a^2+4*b) := by
      apply Real.lt_sqrt_of_sq_lt; rw [sq_abs]; linarith
    have := neg_abs_le a
    linarith
lemma H_uniq {a b g : ℝ} (hb : 0 ≤ b) (h : b = 0 → 0 < a) (hg : 0 < g)
    (he : g^2 - a * g - b = 0) : H a b = g := by
  have h1 := H_eq (a := a) hb
  have h2 := H_pos hb h
  have h3 : (H a b - g) * (H a b + g - a) = 0 := by linear_combination h1 - he
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · have : H a b * g + b = 0 := by
      have : a = H a b + g := by linarith
      rw [this] at he; nlinarith
    have := mul_pos h2 hg
    linarith
lemma H_der {a : ℝ → ℝ} {a' b t : ℝ} (ha : HasDerivAt a a' t) (hD : a t^2+4*b ≠ 0) :
    HasDerivAt (fun h => H (a h) b) ((a' + (2 * a t * a')/(2*√(a t^2+4*b)))/2) t := by
  unfold H
  have := ((ha.pow 2).add_const (4*b)).sqrt hD
  refine ((ha.add this).div_const 2).congr_deriv ?_
  simp

noncomputable def G (s t : ℝ) : ℝ := H (exp (-t) * (1-s)) s
noncomputable def N (v t : ℝ) : ℝ := H (1-v^2+t*v) (v^2)
lemma G_c {s t : ℝ} : s = 0 → 0 < exp (-t) * (1-s) := by rintro rfl; simp [exp_pos]
lemma N_c {v t : ℝ} : v^2 = 0 → 0 < 1-v^2+t*v := by
  intro h; have : v = 0 := by simpa using h
  subst this; simp
lemma G_pos {s : ℝ} (t : ℝ) (hs : 0 ≤ s) : 0 < G s t := H_pos hs G_c
lemma N_pos (v t : ℝ) : 0 < N v t := H_pos (sq_nonneg v) N_c
lemma G_eq {s : ℝ} (t : ℝ) (hs : 0 ≤ s) : G s t^2 - exp (-t) * (1-s) * G s t - s = 0 := H_eq hs
lemma N_eq (v t : ℝ) : N v t^2 - (1-v^2+t*v) * N v t - v^2 = 0 := H_eq (sq_nonneg v)
lemma G_zero {s : ℝ} (hs : 0 ≤ s) : G s 0 = 1 := H_uniq hs G_c one_pos (by simp)
lemma N_zero (v : ℝ) : N v 0 = 1 := H_uniq (sq_nonneg v) N_c one_pos (by simp)
lemma G_one (t : ℝ) : G 1 t = 1 := H_uniq zero_le_one G_c one_pos (by simp)
lemma N_v0 (t : ℝ) : N 0 t = 1 := H_uniq (sq_nonneg 0) N_c one_pos (by simp)
lemma G_s0 (t : ℝ) : G 0 t = exp (-t) := H_uniq le_rfl G_c (exp_pos _) (by ring)
lemma G_add {s : ℝ} (t u : ℝ) (hs : 0 ≤ s) : G (s/G s t^2) u = G s (u+t) / G s t := by
  have h1 := G_eq t hs
  have h2 := G_eq (u+t) hs
  have p1 := G_pos t hs
  have p2 := G_pos (u+t) hs
  apply H_uniq (by positivity) G_c (by positivity)
  have e : exp (-(u+t)) = exp (-u) * exp (-t) := by rw [← exp_add]; ring_nf
  rw [e] at h2
  generalize G s (u+t) = k at *
  generalize G s t = g at *
  field_simp
  have : g^2 - s = exp (-t) * (1-s) * g := by linarith
  rw [this]
  linear_combination g * h2
lemma N_add (v t u : ℝ) : N (v/N v t) u = N v (u+t) / N v t := by
  have h1 := N_eq v t
  have h2 := N_eq v (u+t)
  have p1 := N_pos v t
  have p2 := N_pos v (u+t)
  apply H_uniq (by positivity) N_c (by positivity)
  generalize N v (u+t) = k at *
  generalize N v t = g at *
  field_simp
  linear_combination g * h2 - k * h1
lemma N_ge {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) : 1 ≤ N v t := by
  have h1 := N_eq v t
  have p1 := N_pos v t
  by_contra h
  push_neg at h
  have : (N v t - 1) * (N v t + v^2) = t * v * N v t := by linear_combination h1
  have h3 : 0 ≤ t * v * N v t := by positivity
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < N v t + v^2 by positivity)]
lemma G_der0 {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (fun t => G s t) (-(1-s)/(1+s)) 0 := by
  have ha : HasDerivAt (fun t : ℝ => exp (-t) * (1-s)) (-(1-s)) 0 := by
    have := ((hasDerivAt_neg (0:ℝ)).exp).mul_const (1-s)
    simpa using this
  have e : (exp (-0) * (1-s))^2 + 4*s = (1+s)^2 := by simp; ring
  have := H_der (b := s) ha (by simp only [e]; positivity)
  refine HasDerivAt.congr_deriv this ?_
  rw [e, Real.sqrt_sq (by positivity)]
  simp; field_simp; ring
lemma N_der0 (v : ℝ) : HasDerivAt (fun t => N v t) (v/(1+v^2)) 0 := by
  have ha : HasDerivAt (fun t : ℝ => 1-v^2+t*v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add (1-v^2)
  have e : (1-v^2+0*v)^2 + 4*v^2 = (1+v^2)^2 := by ring
  have := H_der (b := v^2) ha (by simp only [e]; positivity)
  refine HasDerivAt.congr_deriv this ?_
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp; ring
lemma G_ders (t : ℝ) : HasDerivAt (fun s => G s t) ((1-exp (-t))/2) 1 := by
  have ha : HasDerivAt (fun s : ℝ => exp (-t) * (1-s)) (-exp (-t)) 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).const_sub 1).const_mul (exp (-t))
  have h2 : HasDerivAt (fun s : ℝ => (exp (-t) * (1-s))^2 + 4*s) 4 1 := by
    refine ((ha.pow 2).add ((hasDerivAt_id (1:ℝ)).const_mul 4)).congr_deriv ?_
    simp
  have h3 := (ha.add (h2.sqrt (by simp))).div_const 2
  have h4 : √((exp (-t) * (1-1))^2 + 4*1) = 2 := by
    rw [show (exp (-t) * (1-1))^2 + 4*1 = (2:ℝ)^2 by ring]; exact Real.sqrt_sq (by norm_num)
  rw [h4] at h3
  refine HasDerivAt.congr_deriv h3 ?_
  ring

noncomputable def S (x : E 4) : ℝ := x 0^2 + x 1^2
noncomputable def W (x : E 4) : ℝ := x 2^2 + x 3^2
noncomputable def V (x : E 4) : ℝ := W x * S x^3
lemma S_nn (x) : 0 ≤ S x := by unfold S; positivity
lemma W_nn (x) : 0 ≤ W x := by unfold W; positivity
lemma V_nn (x) : 0 ≤ V x := mul_nonneg (W_nn x) (pow_nonneg (S_nn x) 3)
noncomputable def ph (t : ℝ) (x : E 4) : E 4 :=
  !₂[(cos t * x 0 - sin t * x 1) / G (S x) t, (sin t * x 0 + cos t * x 1) / G (S x) t,
    x 2 * (G (S x) t^3 / √(N (V x) t)), x 3 * (G (S x) t^3 / √(N (V x) t))]
noncomputable def ff (x : E 4) : E 4 :=
  !₂[-x 1 + x 0 * ((1 - S x)/(1+S x)), x 0 + x 1 * ((1 - S x)/(1+S x)),
    x 2 * (-3*((1 - S x)/(1+S x)) - V x/(2*(1+V x^2))),
    x 3 * (-3*((1 - S x)/(1+S x)) - V x/(2*(1+V x^2)))]
lemma S_ph (t x) : S (ph t x) = S x / G (S x) t^2 := by
  have := G_pos t (S_nn x)
  have h := sin_sq_add_cos_sq t
  have : S (ph t x) = (sin t^2+cos t^2) * S x / G (S x) t^2 := by
    generalize hg : G (S x) t = g at *
    simp only [S, ph, hg] at *; simp; linear_combination (x 0^2+x 1^2) * g⁻¹^2 * h
  rw [this, h, one_mul]
lemma W_ph (t x) : W (ph t x) = W x * G (S x) t^6 / N (V x) t := by
  have h := Real.sq_sqrt (N_pos (V x) t).le
  have : W (ph t x) = W x * G (S x) t^6 / √(N (V x) t)^2 := by
    simp only [W, ph]; simp; ring
  rw [this, h]
lemma V_ph (t x) : V (ph t x) = V x / N (V x) t := by
  have := G_pos t (S_nn x)
  have := N_pos (V x) t
  have e : V x = W x * S x^3 := rfl
  rw [show V (ph t x) = W (ph t x) * S (ph t x)^3 from rfl, S_ph, W_ph]
  generalize N (V x) t = n at *
  rw [e]; field_simp
lemma ph_zero (x) : ph 0 x = x := by
  ext i; fin_cases i <;> simp [ph, G_zero (S_nn x), N_zero]
lemma ph_add (s t x) : ph (s+t) x = ph s (ph t x) := by
  have p1 := G_pos t (S_nn x)
  have p2 := G_pos (s+t) (S_nn x)
  have q1 := Real.sqrt_pos.2 (N_pos (V x) t)
  have q2 := Real.sqrt_pos.2 (N_pos (V x) (s+t))
  have e1 : G (S (ph t x)) s = G (S x) (s+t) / G (S x) t := by rw [S_ph, G_add _ _ (S_nn x)]
  have e2 : √(N (V (ph t x)) s) = √(N (V x) (s+t)) / √(N (V x) t) := by
    rw [V_ph, N_add, Real.sqrt_div (N_pos _ _).le]
  unfold ph at e1 e2 ⊢
  rw [e1, e2]
  ext i; fin_cases i <;> simp [cos_add, sin_add] <;> field_simp <;> ring
lemma hf_eu {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → E 4} {L : F →L[ℝ] E 4} {x : F}
    (h : ∀ i, HasFDerivAt (fun y => f y i) ((EuclideanSpace.proj i : E 4 →L[ℝ] ℝ) ∘L L) x) : HasFDerivAt f L x := by
  have h1 : HasFDerivAt (fun y => (EuclideanSpace.equiv (Fin 4) ℝ) (f y))
      (((EuclideanSpace.equiv (Fin 4) ℝ : E 4 →L[ℝ] (Fin 4 → ℝ))) ∘L L) x := by
    rw [hasFDerivAt_pi']; exact h
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).comp_hasFDerivAt_iff).1 h1
lemma hd_eu {f : ℝ → E 4} {f' : E 4} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun y => f y i) (f' i) x) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hf_eu
  intro i
  refine (h i).hasFDerivAt.congr_fderiv ?_
  ext; simp
lemma ph_der0 (x) : HasDerivAt (fun s => ph s x) (ff x) 0 := by
  have g := G_der0 (S_nn x)
  have n := (N_der0 (V x)).sqrt (by rw [N_zero]; norm_num)
  have g0 := G_zero (S_nn x)
  have n0 := N_zero (V x)
  have sp : 0 < 1 + S x := by linarith [S_nn x]
  have c := hasDerivAt_cos 0
  have s := hasDerivAt_sin 0
  have k := (g.pow 3).div n (by simp [n0])
  apply hd_eu
  intro i
  have key : HasDerivAt (fun s => ph s x i) (ff x i) 0 := by
    fin_cases i
    · refine (((c.mul_const (x 0)).sub (s.mul_const (x 1))).div g (by simp [g0])).congr_deriv ?_
      simp [ff, g0]; ring
    · refine (((s.mul_const (x 0)).add (c.mul_const (x 1))).div g (by simp [g0])).congr_deriv ?_
      simp [ff, g0]; ring
    · refine (k.const_mul (x 2)).congr_deriv ?_
      simp [ff, g0, n0]; left; field_simp; ring
    · refine (k.const_mul (x 3)).congr_deriv ?_
      simp [ff, g0, n0]; left; field_simp; ring
  exact key
lemma ph_der (t x) : HasDerivAt (fun s => ph s x) (ff (ph t x)) t := by
  have h := ph_der0 (ph t x)
  rw [← sub_self t] at h
  have := h.comp_sub_const t t
  have e : (fun s => ph s x) = fun s => ph (s-t) (ph t x) := by
    funext s; rw [← ph_add]; simp
  rw [e]; exact this
lemma ff_cd : ContDiff ℝ 1 ff := by
  have hS : ContDiff ℝ 1 S := by unfold S; fun_prop
  have hW : ContDiff ℝ 1 W := by unfold W; fun_prop
  have hV : ContDiff ℝ 1 V := by unfold V; fun_prop
  have a : ContDiff ℝ 1 (fun x => (1 - S x)/(1+S x)) :=
    (contDiff_const.sub hS).div (contDiff_const.add hS) (fun x => by linarith [S_nn x] |> fun h : 0 < 1 + S x => h.ne')
  have b : ContDiff ℝ 1 (fun x => V x/(2*(1+V x^2))) :=
    hV.div (by fun_prop) (fun x => by positivity)
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [ff] <;> fun_prop
def KK : Set (E 4) := {x | x 2 = 0 ∧ x 3 = 0 ∧ S x ≤ 1}
lemma dist_sq (x y : E 4) : dist x y^2 = (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2+(x 3-y 3)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp [Real.dist_eq, sq_abs]
lemma nm_sq (x : E 4) : ‖x‖^2 = S x + W x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [S, W, sq_abs]; ring
lemma KK_inv (t x) (hx : x ∈ KK) : ph t x ∈ KK := by
  obtain ⟨a, b, c⟩ := hx
  refine ⟨by simp [ph, a], by simp [ph, b], ?_⟩
  have p := G_pos t (S_nn x)
  rw [S_ph, div_le_one (by positivity)]
  have := G_eq t (S_nn x)
  have : 0 ≤ exp (-t) * (1 - S x) * G (S x) t := by
    have := sub_nonneg.2 c
    positivity
  linarith
lemma KK_cpt : IsCompact KK := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h2 : Continuous S := by unfold S; fun_prop
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le h2 continuous_const))
  · apply (Metric.isBounded_closedBall (x := (0 : E 4)) (r := 1)).subset
    rintro x ⟨a, b, c⟩
    rw [mem_closedBall_zero_iff]
    have := nm_sq x
    have hw : W x = 0 := by simp [W, a, b]
    nlinarith [norm_nonneg x]
lemma near (x : E 4) (a : ℝ) (ha : 0 ≤ a) (h : 0 < a → True) :
    ∃ c : E 4, c = !₂[a * x 0, a * x 1, 0, 0] ∧ S c = a^2 * S x ∧
      dist x c^2 = (1-a)^2 * S x + W x := by
  refine ⟨_, rfl, by simp [S]; ring, ?_⟩
  rw [dist_sq]; simp [S, W]; ring
lemma lt_of_sq {a e : ℝ} (he : 0 < e) (h : a^2 < e^2) : a < e := lt_of_pow_lt_pow_left₀ 2 he.le h
lemma rad (x : E 4) (t : ℝ) (hx : 0 < S x) :
    √(S (ph t x)) - 1/√(S (ph t x)) = exp (-t) * (√(S x) - 1/√(S x)) := by
  have p := G_pos t hx.le
  have h := G_eq t hx.le
  have q := Real.sqrt_pos.2 hx
  have qq := Real.sq_sqrt hx.le
  rw [S_ph, Real.sqrt_div hx.le, Real.sqrt_sq p.le]
  generalize √(S x) = r at *
  rw [← qq] at h p ⊢
  generalize G (r^2) t = g at *
  field_simp
  linear_combination -h
lemma dK (x : E 4) (e : ℝ) (he : 0 < e) (h1 : W x < e^2/2) (h2 : √(S x) ≤ 1 + e/2) :
    Metric.infDist x KK < e := by
  by_cases hs : S x ≤ 1
  · obtain ⟨c, hc, h3, h4⟩ := near x 1 zero_le_one (fun _ => trivial)
    refine (Metric.infDist_le_dist_of_mem (y := c) (show c ∈ KK from ⟨by simp [hc], by simp [hc], by rw [h3]; linarith⟩)).trans_lt ?_
    apply lt_of_sq he
    rw [h4]; nlinarith
  · push_neg at hs
    have q := Real.sqrt_pos.2 (one_pos.trans hs)
    have q1 : 1 ≤ √(S x) := Real.one_le_sqrt.2 hs.le
    have qq := Real.sq_sqrt (one_pos.trans hs).le
    obtain ⟨c, hc, h3, h4⟩ := near x (1/√(S x)) (by positivity) (fun _ => trivial)
    refine (Metric.infDist_le_dist_of_mem (y := c) (show c ∈ KK from ⟨by simp [hc], by simp [hc], ?_⟩)).trans_lt ?_
    · rw [h3, div_pow, qq]; field_simp; exact le_rfl
    apply lt_of_sq he
    have : (1-1/√(S x))^2 * S x = (√(S x) - 1)^2 := by
      nth_rw 2 [← qq]; field_simp
    rw [h4, this]
    nlinarith
set_option maxHeartbeats 1000000 in
lemma attr (B : Set (E 4)) (hB : Bornology.IsBounded B) (e : ℝ) (he : 0 < e) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ y ∈ B, Metric.infDist (ph t y) KK < e := by
  obtain ⟨R, hR0, hR⟩ := hB.exists_pos_norm_le
  set M := R^2*(R^2)^3 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M + 1 + (16+128*R^2+1)/(e^2/2) + 2*R/e, fun t ht y hy => ?_⟩
  have a1 : 0 < (16+128*R^2+1)/(e^2/2) := by positivity
  have a2 : 0 < 2*R/e := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hn := nm_sq y
  have hR2 : ‖y‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) (hR y hy) 2
  have sn := S_nn y
  have wn := W_nn y
  have vn := V_nn y
  have hS : S y ≤ R^2 := by linarith
  have hW : W y ≤ R^2 := by linarith
  have hV : V y ≤ M := mul_le_mul hW (pow_le_pow_left₀ sn hS 3) (by positivity) (by positivity)
  have ex : exp (-t) * t ≤ 1 := by
    have h1 := add_one_le_exp t
    have h2 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-t)]
  have ex1 : exp (-t) ≤ 1 := by simp [ht0.le]
  have ep := exp_pos (-t)
  have gp := G_pos t sn
  have ge := G_eq t sn
  have np := N_pos (V y) t
  have n1 := N_ge vn ht0.le
  have ne := N_eq (V y) t
  apply dK _ _ he
  · set D := t - M with hD
    have hDp : 1 ≤ D := by linarith
    have hDt : D ≤ t := by linarith
    have hDe : (16+128*R^2+1) < D * (e^2/2) := by
      have : (16+128*R^2+1)/(e^2/2) < D := by linarith
      rwa [div_lt_iff₀ (by positivity)] at this
    suffices h : W (ph t y) * D ≤ 16+128*R^2 by
      by_contra hc
      push_neg at hc
      nlinarith
    rw [W_ph]
    by_cases hs : G (S y) t^2 ≤ 2 * S y
    · have h6 : G (S y) t^6 ≤ 8 * S y^3 := by
        have := pow_le_pow_left₀ (by positivity) hs 3
        linarith
      have hN : V y * D ≤ N (V y) t := by
        have h7 : 0 ≤ V y^2 := by positivity
        have h8 : (1 - V y^2 + t * V y) ≤ N (V y) t := by
          by_contra hc; push_neg at hc
          nlinarith [mul_pos np (sub_pos.2 hc)]
        nlinarith
      have h9 : W y * G (S y) t^6 ≤ 8 * V y := by
        have := mul_le_mul_of_nonneg_left h6 wn
        unfold V; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ np]
      have : W y * G (S y) t^6 * D ≤ 8 * V y * D := by gcongr
      nlinarith [sq_nonneg R]
    · push_neg at hs
      have g2 : G (S y) t < 2 * exp (-t) := by
        have : G (S y) t * G (S y) t < 2 * exp (-t) * G (S y) t := by
          have : 0 ≤ exp (-t) * S y * G (S y) t := by positivity
          nlinarith
        exact lt_of_mul_lt_mul_right this gp.le
      have g6 : G (S y) t^6 ≤ 64 * exp (-t) := by
        have h1 := pow_le_pow_left₀ gp.le g2.le 6
        have h2 : exp (-t)^6 ≤ exp (-t)^1 := pow_le_pow_of_le_one ep.le ex1 (by norm_num)
        linarith
      have h3 : W y * G (S y) t^6 / N (V y) t ≤ W y * G (S y) t^6 :=
        div_le_self (by positivity) n1
      have k1 : W y * G (S y) t^6 ≤ R^2 * (64 * exp (-t)) := mul_le_mul hW g6 (by positivity) (by positivity)
      have k2 := mul_le_mul (h3.trans k1) hDt (by linarith) (by positivity)
      have k3 := mul_le_mul_of_nonneg_left ex (show 0 ≤ 64 * R^2 by positivity)
      have k4 := sq_nonneg R
      linarith
  · by_cases h1 : √(S (ph t y)) ≤ 1
    · linarith
    push_neg at h1
    have sp : 0 < S y := by
      rcases sn.eq_or_lt with h | h
      · rw [S_ph, ← h] at h1; simp at h1; linarith
      · exact h
    have h2 := rad y t sp
    have h3 : 1/√(S (ph t y)) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1.le
    have h4 : √(S y) ≤ R := Real.sqrt_le_iff.2 ⟨hR0.le, hS⟩
    have h5 : 0 < 1/√(S y) := by positivity
    have h6 : exp (-t) * (√(S y) - 1/√(S y)) ≤ exp (-t) * R := by gcongr; linarith
    have h7 : 2*R/e ≤ t := by linarith
    rw [div_le_iff₀ he] at h7
    have h8 : exp (-t) * R ≤ e/2 := by nlinarith
    linarith
lemma glob : IsGlobalAttractor ph KK := by
  refine ⟨⟨0, by simp [KK, S]⟩, KK_cpt, fun t _ => ?_, attr⟩
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact KK_inv t y hy
  · intro hx
    exact ⟨ph (-t) x, KK_inv _ _ hx, by rw [← ph_add]; simp [ph_zero]⟩
lemma orb (p : E 4) (h2 : p 2 = 0) (h3 : p 3 = 0) (hs : S p = 1) (c : E 4) :
    c ∈ orbit ph p ↔ c 2 = 0 ∧ c 3 = 0 ∧ S c = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp [ph, h2], by simp [ph, h3], ?_⟩
    change S (ph t p) = 1
    rw [S_ph, hs, G_one]; simp
  · rintro ⟨c2, c3, cs⟩
    have hs' := hs
    unfold S at hs cs
    have hu : (p 0 * c 0 + p 1 * c 1)^2 + (p 0 * c 1 - p 1 * c 0)^2 = 1 := by
      linear_combination cs * (p 0^2+p 1^2) + hs
    let z : ℂ := ⟨p 0 * c 0 + p 1 * c 1, p 0 * c 1 - p 1 * c 0⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show ∀ a b : ℝ, a*a+b*b = a^2+b^2 by intros; ring, hu]; simp
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
    have h5 := Complex.cos_arg hz0
    have h6 := Complex.sin_arg z
    rw [hz, div_one] at h5 h6
    refine ⟨Complex.arg z, ?_⟩
    ext i; fin_cases i
    · simp [ph, hs', G_one, h5, h6, z]; linear_combination c 0 * hs
    · simp [ph, hs', G_one, h5, h6, z]; linear_combination c 1 * hs
    · simp [ph, h2, c2]
    · simp [ph, h3, c3]
set_option maxHeartbeats 1000000 in
lemma stab (p : E 4) (h2 : p 2 = 0) (h3 : p 3 = 0) (hs : S p = 1) (e : ℝ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E 4, Metric.infDist y (orbit ph p) < δ →
      ∀ t : ℝ, 0 ≤ t → Metric.infDist (ph t y) (orbit ph p) < e := by
  refine ⟨min (1/2) (e/64), by positivity, fun y hy t ht => ?_⟩
  obtain ⟨c, hc, hd⟩ := (Metric.infDist_lt_iff ⟨p, (orb p h2 h3 hs p).2 ⟨h2, h3, hs⟩⟩).1 hy
  rw [orb p h2 h3 hs] at hc
  obtain ⟨c2, c3, cs⟩ := hc
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  have d0 : 0 ≤ dist y c := dist_nonneg
  have hds := dist_sq y c
  set d := dist y c with hdd
  have sn := S_nn y
  have qq := Real.sq_sqrt sn
  have q0 := Real.sqrt_nonneg (S y)
  have hds' : d^2 = (y 0-c 0)^2+(y 1-c 1)^2 + W y := by rw [hds, c2, c3]; simp [W]; ring
  have wn := W_nn y
  have hWd : W y ≤ d^2 := by nlinarith [sq_nonneg (y 0-c 0), sq_nonneg (y 1-c 1)]
  have hr : (√(S y) - 1)^2 ≤ d^2 := by
    have : y 0 * c 0 + y 1 * c 1 ≤ √(S y) := by
      apply Real.le_sqrt_of_sq_le
      unfold S at cs ⊢
      nlinarith [sq_nonneg (y 0 * c 1 - y 1 * c 0)]
    have h1 : (√(S y) - 1)^2 = S y - 2*√(S y) + 1 := by linear_combination qq
    rw [h1, hds']
    unfold S at cs this ⊢
    nlinarith
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_le_of_sq_le_sq hr d0)
  have rp : 1/2 ≤ √(S y) := by linarith
  have sp : 0 < S y := by nlinarith
  have hrad := rad y t sp
  have gp := G_pos t sn
  have ge := G_eq t sn
  have ex1 : exp (-t) ≤ 1 := by simp [ht]
  have ep := exp_pos (-t)
  have hG : G (S y) t ≤ 2 := by
    by_contra hcon; push_neg at hcon
    have : S y ≤ 9/4 := by rw [← qq]; nlinarith only [r2, hd1, q0]
    have h0 : 1/4 ≤ S y := by rw [← qq]; nlinarith only [rp]
    have h1 : exp (-t) * (1 - S y) ≤ 3/4 := by nlinarith only [mul_nonneg ep.le (sub_nonneg.2 h0), ex1]
    have h2 := mul_le_mul_of_nonneg_right h1 gp.le
    nlinarith only [h2, ge, this, mul_pos (sub_pos.2 hcon) gp, hcon]
  have hW2 : W (ph t y) ≤ 64 * d^2 := by
    rw [W_ph]
    calc _ ≤ W y * G (S y) t^6 := div_le_self (by positivity) (N_ge (V_nn y) ht)
      _ ≤ d^2 * 2^6 := by gcongr
      _ = _ := by ring
  have sp2 : 0 < S (ph t y) := by rw [S_ph]; positivity
  have q2 := Real.sqrt_pos.2 sp2
  have qq2 := Real.sq_sqrt sp2.le
  have hrt : (√(S (ph t y)) - 1)^2 ≤ (3*d)^2 := by
    set ρ := √(S (ph t y))
    set r := √(S y)
    have rpos : 0 < r := by linarith
    have e1 : ρ - 1/ρ = (ρ-1)*((ρ+1)/ρ) := by field_simp; ring
    have e2 : r - 1/r = (r-1)*((r+1)/r) := by field_simp; ring
    have b1 : 1 ≤ (ρ+1)/ρ := by rw [le_div_iff₀ q2]; linarith
    have b2 : (r+1)/r ≤ 3 := by rw [div_le_iff₀ rpos]; linarith
    have b3 : 0 ≤ (r+1)/r := by positivity
    rw [e1, e2] at hrad
    generalize (ρ+1)/ρ = u at *
    generalize (r+1)/r = w at *
    generalize ρ = ρ' at *
    generalize exp (-t) = ee at *
    clear_value d r
    apply sq_le_sq'
    · by_contra hcon; push_neg at hcon
      have k0 : (ρ'-1)*u ≤ ρ'-1 := by
        have : 0 ≤ (u-1)*(-(ρ'-1)) := mul_nonneg (by linarith) (by linarith)
        linarith
      have k1 := mul_nonneg b3 (show 0 ≤ r-1+d by linarith)
      have k2 := mul_nonneg d0 (sub_nonneg.2 b2)
      have k3 := mul_nonneg ep.le (show 0 ≤ (r-1)*w+3*d by linarith)
      have k4 := mul_nonneg d0 (sub_nonneg.2 ex1)
      linarith
    · by_contra hcon; push_neg at hcon
      have k0 : ρ'-1 ≤ (ρ'-1)*u := by
        have : 0 ≤ (u-1)*(ρ'-1) := mul_nonneg (by linarith) (by linarith)
        linarith
      have k1 := mul_nonneg b3 (show 0 ≤ d-(r-1) by linarith)
      have k2 := mul_nonneg d0 (sub_nonneg.2 b2)
      have k3 := mul_nonneg ep.le (show 0 ≤ 3*d-(r-1)*w by linarith)
      have k4 := mul_nonneg d0 (sub_nonneg.2 ex1)
      linarith
  obtain ⟨c', hc', h3', h4'⟩ := near (ph t y) (1/√(S (ph t y))) (by positivity) (fun _ => trivial)
  refine (Metric.infDist_le_dist_of_mem (y := c') ((orb p h2 h3 hs _).2 ⟨by simp [hc'], by simp [hc'], ?_⟩)).trans_lt ?_
  · rw [h3', div_pow, qq2]; field_simp
  apply lt_of_sq he
  have : (1-1/√(S (ph t y)))^2 * S (ph t y) = (√(S (ph t y)) - 1)^2 := by
    nth_rw 2 [← qq2]; field_simp
  rw [h4', this]
  have k5 := mul_self_lt_mul_self (show 0 ≤ 64*d by linarith) (show 64*d < e by linarith)
  nlinarith only [k5, hrt, hW2, d0]
lemma mperm (f d : Fin 4 → ℝ) (h : Multiset.map f Finset.univ.val = Multiset.map d Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, f i = d (σ i) := by
  classical
  have hc : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // d i = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter, eq_comm] using this
  let e := fun c => Fintype.equivOfCardEq (hc c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv d)), fun i => ?_⟩
  exact ((e (f i)) ⟨i, rfl⟩).2.symm
lemma ev_perm (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsHermitian) (d : Fin 4 → ℝ) (h : A = Matrix.diagonal d) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, hA.eigenvalues i = d (σ i) := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h2 : A.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [h, Matrix.charpoly_of_upperTriangular _ (Matrix.blockTriangular_diagonal d)]
    simp only [Matrix.diagonal_apply_eq]
    exact Polynomial.roots_multiset_prod_X_sub_C (Multiset.map d Finset.univ.val) ▸ by
      simp [Finset.prod, Multiset.map_map, Function.comp_def]
  rw [h2] at h1
  exact mperm _ _ (by simpa [Function.comp_def] using h1.symm)
lemma ftle_eq (t : ℝ) (x : E 4) (d : Fin 4 → ℝ)
    (h : (mat (fderiv ℝ (ph t) x)).conjTranspose * mat (fderiv ℝ (ph t) x) = Matrix.diagonal d) :
    ∃ σ : Equiv.Perm (Fin 4), ftle ph t x = fun i => log (d (σ i)) / (2*t) := by
  obtain ⟨σ, hs⟩ := ev_perm _ (Matrix.isHermitian_conjTranspose_mul_self (mat (fderiv ℝ (ph t) x))) d h
  exact ⟨σ, funext fun i => by unfold ftle; rw [hs]⟩
lemma top_le (l : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) (m : ℕ) (c : ℝ) (hm : m ≤ 4)
    (h : ∀ s : Finset (Fin 4), s.card = m → ∑ i ∈ s, l i ≤ c) : topSum (fun i => l (σ i)) m ≤ c := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 4))) (n := m) (by simpa using hm)
  haveI : Nonempty {s : Finset (Fin 4) // s.card = m} := ⟨⟨s, hs⟩⟩
  apply ciSup_le
  rintro ⟨s, hs⟩
  have := h (s.map σ.toEmbedding) (by simpa using hs)
  simpa [Finset.sum_map] using this
lemma le_top (l : Fin 4 → ℝ) (s : Finset (Fin 4)) : ∑ i ∈ s, l i ≤ topSum l s.card :=
  le_ciSup (f := fun s' : {s' : Finset (Fin 4) // s'.card = s.card} => ∑ i ∈ s'.1, l i)
    (Set.finite_range _).bddAbove ⟨s, rfl⟩
lemma kY_nn (l : Fin 4 → ℝ) : 0 ≤ kaplanYorke l := Real.sSup_nonneg (fun _ h => h.1)
lemma kY_le (l : Fin 4 → ℝ) : kaplanYorke l ≤ 4 :=
  Real.sSup_le (fun _ h => by simpa using h.2.1) (by norm_num)
def o (i : Fin 4) : ℤ := if i.val < 2 then 1 else -3
lemma kY_o (σ : Equiv.Perm (Fin 4)) : kaplanYorke (fun i => ((o (σ i) : ℤ) : ℝ)) ≤ 8/3 := by
  have key : ∀ (m : ℕ) (c : ℤ), m ≤ 4 → (∀ s : Finset (Fin 4), s.card = m → ∑ i ∈ s, o i ≤ c) →
      topSum (fun i => ((o (σ i) : ℤ) : ℝ)) m ≤ c := fun m c hm h =>
    top_le (fun i => (o i : ℝ)) σ m c hm (fun s hs => by exact_mod_cast h s hs)
  have t2 := key 2 2 (by norm_num) (by decide)
  have t3 := key 3 (-1) (by norm_num) (by decide)
  have t4 := key 4 (-4) (by norm_num) (by decide)
  apply Real.sSup_le _ (by norm_num)
  rintro d ⟨h0, h4, h⟩
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one d
  have h4' : d ≤ 4 := by simpa using h4
  have f3 : ⌊d⌋₊ ≤ 4 := Nat.floor_le_of_le (by simpa using h4)
  generalize ⌊d⌋₊ = k at *
  push_cast at t2 t3 t4
  interval_cases k
  · norm_num at f2; linarith
  · norm_num at f2; linarith
  · norm_num at f1 f2 h; nlinarith
  · norm_num at f1 f2 h; nlinarith
  · norm_num at f1 f2 h
    have : d = 4 := le_antisymm h4' f1
    subst this; norm_num at h; linarith
lemma kY_c (l : Fin 4 → ℝ) (s : Finset (Fin 4)) (hs : s.card = 3) (h : 0 ≤ ∑ i ∈ s, l i) : 3 ≤ kaplanYorke l := by
  apply le_csSup ⟨4, fun _ h => by simpa using h.2.1⟩
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 := le_top l s
  rw [hs] at h1
  have : ⌊(3:ℝ)⌋₊ = 3 := by norm_num
  rw [this]; norm_num; linarith
lemma mat_eq (F : E 4 → E 4) (x : E 4) (l : Fin 4 → (E 4 →L[ℝ] ℝ))
    (h : ∀ i, HasFDerivAt (fun y => F y i) (l i) x) :
    mat (fderiv ℝ F x) = Matrix.of fun i j => l i (EuclideanSpace.single j 1) := by
  have h1 : HasFDerivAt F (((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] E 4) ∘L ContinuousLinearMap.pi l) x := by
    apply hf_eu
    intro i
    refine (h i).congr_fderiv ?_
    ext; simp
  rw [h1.fderiv]
  ext i j
  simp [mat, LinearMap.toMatrix_apply]
lemma S_d (x) : DifferentiableAt ℝ S x := by unfold S; fun_prop
lemma V_d (x) : DifferentiableAt ℝ V x := by unfold V W S; fun_prop
lemma g_d (t : ℝ) (x : E 4) (h : (exp (-t) * (1 - S x))^2 + 4 * S x ≠ 0) :
    DifferentiableAt ℝ (fun x => G (S x) t) x := by
  have := S_d x
  have a1 : DifferentiableAt ℝ (fun y => exp (-t) * (1 - S y)) x := (this.const_sub 1).const_mul _
  have a2 : DifferentiableAt ℝ (fun y => (exp (-t) * (1 - S y))^2 + 4 * S y) x := (a1.pow 2).add (this.const_mul 4)
  have a3 := a1.add (a2.sqrt h)
  exact (a3.mul_const (2⁻¹:ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
lemma n_d (t : ℝ) (x : E 4) (h : (1 - V x^2 + t * V x)^2 + 4 * V x^2 ≠ 0) :
    DifferentiableAt ℝ (fun x => N (V x) t) x := by
  have := V_d x
  have a1 : DifferentiableAt ℝ (fun y => 1 - V y^2 + t * V y) x :=
    (DifferentiableAt.const_sub (this.pow 2) 1).add (this.const_mul t)
  have a2 : DifferentiableAt ℝ (fun y => (1 - V y^2 + t * V y)^2 + 4 * V y^2) x :=
    (a1.pow 2).add ((this.pow 2).const_mul 4)
  have a3 := a1.add (a2.sqrt h)
  exact (a3.mul_const (2⁻¹:ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
lemma mul0 (L : E 4 →L[ℝ] ℝ) (h : E 4 → ℝ) (x : E 4) (hd : DifferentiableAt ℝ h x) (h0 : L x = 0) (c : ℝ)
    (hc : h x = c) : HasFDerivAt (fun y => L y * h y) (c • L) x := by
  refine (L.hasFDerivAt.mul hd.hasFDerivAt).congr_fderiv ?_
  rw [h0, hc]; simp
noncomputable abbrev P (i : Fin 4) : E 4 →L[ℝ] ℝ := EuclideanSpace.proj i
lemma M0 (t : ℝ) : (mat (fderiv ℝ (ph t) 0)).conjTranspose * mat (fderiv ℝ (ph t) 0)
    = Matrix.diagonal (fun i => exp (2*t*(o i : ℝ))) := by
  have s0 : S 0 = 0 := by simp [S]
  have v0 : V 0 = 0 := by simp [V, W]
  have g0 : G (S 0) t = exp (-t) := by rw [s0, G_s0]
  have n0 : N (V 0) t = 1 := by rw [v0, N_v0]
  have gd := g_d t 0 (by rw [s0]; simp)
  have nd := n_d t 0 (by rw [v0]; simp)
  have gi := gd.inv (by rw [g0]; exact (exp_pos _).ne')
  have q := nd.sqrt (by rw [n0]; simp)
  have hne : √(N (V 0) t) ≠ 0 := by rw [n0]; simp
  have k : DifferentiableAt ℝ (fun x => G (S x) t^3 / √(N (V x) t)) 0 := by
    have q3 := gd.pow 3
    exact (q3.mul (q.inv hne)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
  have e1 : (exp (-t))⁻¹ = exp t := by rw [← exp_neg]; simp
  rw [mat_eq (ph t) 0 ![exp t • (cos t • P 0 - sin t • P 1), exp t • (sin t • P 0 + cos t • P 1),
    exp (-t)^3 • P 2, exp (-t)^3 • P 3]]
  · have h := sin_sq_add_cos_sq t
    have e2 : exp (2*t*1) = exp t * exp t := by rw [← exp_add]; ring_nf
    have e3 : exp (2*t*(-3)) = exp (-t)^3 * exp (-t)^3 := by rw [← pow_add, ← exp_nat_mul]; congr 1; push_cast; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, o, -mul_neg] <;>
      first | (rw [e3]) | (rw [mul_one] at e2; rw [e2]; linear_combination (exp t * exp t) * h) | ring
  · intro i
    fin_cases i
    · exact mul0 (cos t • P 0 - sin t • P 1) _ 0 gi (by simp) _ (by show (G (S 0) t)⁻¹ = _; rw [g0, e1])
    · exact mul0 (sin t • P 0 + cos t • P 1) _ 0 gi (by simp) _ (by show (G (S 0) t)⁻¹ = _; rw [g0, e1])
    · exact mul0 (P 2) _ 0 k (by simp) _ (by show G (S 0) t^3 / √(N (V 0) t) = _; rw [g0, n0]; simp)
    · exact mul0 (P 3) _ 0 k (by simp) _ (by show G (S 0) t^3 / √(N (V 0) t) = _; rw [g0, n0]; simp)
noncomputable def pt : E 4 := !₂[1, 0, 0, 0]
lemma M1 (t : ℝ) : (mat (fderiv ℝ (ph t) pt)).conjTranspose * mat (fderiv ℝ (ph t) pt)
    = Matrix.diagonal ![exp (-t)^2, 1, 1, 1] := by
  have s0 : S pt = 1 := by simp [S, pt]
  have v0 : V pt = 0 := by simp [V, W, pt]
  have g0 : G (S pt) t = 1 := by rw [s0, G_one]
  have n0 : N (V pt) t = 1 := by rw [v0, N_v0]
  have gd := g_d t pt (by rw [s0]; simp)
  have nd := n_d t pt (by rw [v0]; simp)
  have q := nd.sqrt (by rw [n0]; simp)
  have hne : √(N (V pt) t) ≠ 0 := by rw [n0]; simp
  have k : DifferentiableAt ℝ (fun x => G (S x) t^3 / √(N (V x) t)) pt := by
    have q3 := gd.pow 3
    exact (q3.mul (q.inv hne)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
  have sd : HasFDerivAt S ((2:ℝ) • P 0) pt := by
    have := (((P 0).hasFDerivAt (x := pt)).pow 2).add (((P 1).hasFDerivAt (x := pt)).pow 2)
    refine this.congr_fderiv ?_
    ext; simp [pt]
  have gi : HasFDerivAt (fun x => (G (S x) t)⁻¹) ((-(1 - exp (-t))) • P 0) pt := by
    have h1 := G_ders t
    rw [← s0] at h1
    have h2 := (h1.comp_hasFDerivAt pt sd)
    have h3 := (hasDerivAt_inv (x := G (S pt) t) (by rw [g0]; simp)).comp_hasFDerivAt pt h2
    refine h3.congr_fderiv ?_
    rw [g0, s0]; ext; simp; ring
  rw [mat_eq (ph t) pt ![cos t • ((-(1 - exp (-t))) • P 0) + (cos t • P 0 - sin t • P 1),
    sin t • ((-(1 - exp (-t))) • P 0) + (sin t • P 0 + cos t • P 1), (1:ℝ) • P 2, (1:ℝ) • P 3]]
  · have h := sin_sq_add_cos_sq t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
      first | (linear_combination (exp (-t)^2) * h) | (linear_combination h) | ring
  · intro i
    fin_cases i
    · refine (((cos t • P 0 - sin t • P 1).hasFDerivAt (x := pt)).mul gi).congr_fderiv ?_
      rw [g0]; ext; simp [pt]
    · refine (((sin t • P 0 + cos t • P 1).hasFDerivAt (x := pt)).mul gi).congr_fderiv ?_
      rw [g0]; ext; simp [pt]
    · exact mul0 (P 2) _ pt k (by simp [pt]) _ (by show G (S pt) t^3 / √(N (V pt) t) = _; rw [g0, n0]; simp)
    · exact mul0 (P 3) _ pt k (by simp [pt]) _ (by show G (S pt) t^3 / √(N (V pt) t) = _; rw [g0, n0]; simp)
open Filter in
lemma bd1 (x : E 4) : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ => kaplanYorke (ftle ph t x)) :=
  isBoundedUnder_of ⟨4, fun _ => kY_le _⟩
open Filter in
lemma bd2 (x : E 4) : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ => kaplanYorke (ftle ph t x)) :=
  (isBoundedUnder_of ⟨0, fun _ => kY_nn _⟩ : IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
open Filter in
lemma dim_le (x : E 4) : localLyapunovDim ph x ≤ 4 :=
  limsup_le_of_le (bd2 x) (Eventually.of_forall fun _ => kY_le _)
open Filter in
lemma dim0 : localLyapunovDim ph 0 ≤ 8/3 := by
  apply limsup_le_of_le (bd2 0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨σ, h⟩ := ftle_eq t 0 _ (M0 t)
  rw [h]
  refine (le_of_eq (congrArg kaplanYorke (funext fun i => ?_))).trans (kY_o σ)
  rw [log_exp]; field_simp
open Filter in
lemma dim1 : 3 ≤ localLyapunovDim ph pt := by
  apply le_limsup_of_frequently_le _ (bd1 pt)
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨σ, h⟩ := ftle_eq t pt _ (M1 t)
  rw [h]
  apply kY_c _ ((Finset.univ.erase 0).map σ.symm.toEmbedding) (by simp)
  apply le_of_eq
  rw [Finset.sum_map]
  symm
  apply Finset.sum_eq_zero
  intro i hi
  fin_cases i <;> simp at hi ⊢
end OMA_H_O
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture_nonempty.main) := by
  intro H0
  obtain ⟨x, hxK, hx, he⟩ := H0 4 OMA_H_O.ff OMA_H_O.ph OMA_H_O.KK OMA_H_O.ff_cd OMA_H_O.ph_zero OMA_H_O.ph_add
    OMA_H_O.ph_der OMA_H_O.glob
  obtain ⟨x2, x3, xs⟩ := hxK
  have hp : OMA_H_O.pt ∈ OMA_H_O.KK := by simp [OMA_H_O.KK, OMA_H_O.pt, OMA_H_O.S]
  have h3 : 3 ≤ OMA.S_wp_eden_s_conjecture_nonempty.localLyapunovDim OMA_H_O.ph x := by
    rw [he]
    exact OMA_H_O.dim1.trans (le_csSup ⟨4, by rintro _ ⟨y, _, rfl⟩; exact OMA_H_O.dim_le y⟩ ⟨_, hp, rfl⟩)
  rcases hx with hx | ⟨hf, ⟨T, hT, hper⟩, hst⟩
  · have a0 : -x 1 + x 0 * ((1 - OMA_H_O.S x)/(1+OMA_H_O.S x)) = 0 := by
      simpa [OMA_H_O.ff] using congrArg (fun v => v 0) hx
    have a1 : x 0 + x 1 * ((1 - OMA_H_O.S x)/(1+OMA_H_O.S x)) = 0 := by
      simpa [OMA_H_O.ff] using congrArg (fun v => v 1) hx
    have a2 : x 0^2 + x 1^2 = 0 := by linear_combination x 0 * a1 - x 1 * a0
    have b0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have b1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have : x = 0 := by ext i; fin_cases i <;> simp [b0, b1, x2, x3]
    rw [this] at h3
    linarith [OMA_H_O.dim0]
  · have sn := OMA_H_O.S_nn x
    have sp : 0 < OMA_H_O.S x := by
      rcases sn.eq_or_lt with h | h
      · exfalso; apply hf
        have h' := h.symm
        unfold OMA_H_O.S at h'
        have b0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have b1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        ext i; fin_cases i <;> simp [OMA_H_O.ff, b0, b1, x2, x3]
      · exact h
    have h5 := OMA_H_O.S_ph T x
    rw [hper] at h5
    have gp := OMA_H_O.G_pos T sn
    have ge := OMA_H_O.G_eq T sn
    have g2 : OMA_H_O.G (OMA_H_O.S x) T^2 = 1 := by
      field_simp at h5
      nlinarith
    have g1 : OMA_H_O.G (OMA_H_O.S x) T = 1 := by nlinarith
    rw [g1] at ge
    have ex : Real.exp (-T) < 1 := by simp [hT]
    have hs : OMA_H_O.S x = 1 := by
      have : (1 - OMA_H_O.S x) * (1 - Real.exp (-T)) = 0 := by linear_combination ge
      rcases mul_eq_zero.1 this with h | h <;> linarith
    exact hst (fun e he => OMA_H_O.stab x x2 x3 hs e he)
