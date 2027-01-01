import OMAStatements.S_arxiv_2305_01814_c2
import Mathlib

namespace Z4Ak
open OMA.S_arxiv_2305_01814_c2 Set Filter Topology

noncomputable def ph (c x : ℝ) : ℝ := x + c * x ^ 2 / 2

lemma ph_deriv (c x : ℝ) : HasDerivAt (ph c) (1 + c * x) x := by
  have := (hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).const_mul c).div_const 2)
  refine this.congr_deriv ?_
  simp; ring

lemma V_ph (l : ℕ) {c x : ℝ} (h : 0 < 1 + c * x) : V l c (ph c x) = x ^ (2 * l) := by
  have h1 : 1 + 2 * c * ph c x = (1 + c * x) ^ 2 := by simp only [ph]; ring
  rw [V, h1, Real.sqrt_sq h.le]
  congr 1
  have : (1 + (1 + c * x)) ≠ 0 := by positivity
  rw [div_eq_iff this, ph]; ring

def U (c : ℝ) : Set ℝ := {y | 0 < 1 + 2 * c * y}

lemma U_open (c : ℝ) : IsOpen (U c) := isOpen_lt continuous_const (by fun_prop)

lemma ph_U {c x : ℝ} (h : 0 < 1 + c * x) : ph c x ∈ U c := by
  have h1 : 1 + 2 * c * ph c x = (1 + c * x) ^ 2 := by simp only [ph]; ring
  show 0 < 1 + 2 * c * ph c x
  rw [h1]; positivity

lemma V_smooth (l : ℕ) (c : ℝ) : ContDiffOn ℝ 3 (V l c) (U c) := by
  intro y hy
  have hy' : 1 + 2 * c * y ≠ 0 := (show 0 < 1 + 2 * c * y from hy).ne'
  have hs : ContDiffAt ℝ 3 (fun y : ℝ => √(1 + 2 * c * y)) y :=
    ContDiffAt.sqrt (by fun_prop) hy'
  have : ContDiffAt ℝ 3 (V l c) y := by
    unfold V
    exact ((contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add hs) (by positivity)).pow _
  exact this.contDiffWithinAt

lemma V1_smooth (l : ℕ) (c : ℝ) : ContDiffOn ℝ 2 (deriv (V l c)) (U c) :=
  (V_smooth l c).deriv_of_isOpen (U_open c) (by norm_num)

lemma V2_smooth (l : ℕ) (c : ℝ) : ContDiffOn ℝ 1 (deriv (deriv (V l c))) (U c) :=
  (V1_smooth l c).deriv_of_isOpen (U_open c) (by norm_num)

lemma chain {F G : ℝ → ℝ} {c x G' : ℝ} (hx : 0 < 1 + c * x) (hF : DifferentiableAt ℝ F (ph c x))
    (hG : HasDerivAt G G' x) (he : ∀ t, 0 < 1 + c * t → F (ph c t) = G t) :
    deriv F (ph c x) * (1 + c * x) = G' := by
  have h1 := hF.hasDerivAt.comp x (ph_deriv c x)
  have ho : IsOpen {t : ℝ | 0 < 1 + c * t} := isOpen_lt continuous_const (by fun_prop)
  have h2 : (F ∘ ph c) =ᶠ[𝓝 x] G := by
    filter_upwards [ho.mem_nhds hx] with t ht using he t ht
  exact h1.unique (hG.congr_of_eventuallyEq h2)

lemma V2_ph (l : ℕ) (hl : 2 ≤ l) {c x : ℝ} (hx : 0 < 1 + c * x) :
    deriv (deriv (V l c)) (ph c x) * (1 + c * x) =
      2 * l * x ^ (2 * l - 2) * ((2 * l - 1) + (2 * l - 2) * (c * x)) / (1 + c * x) ^ 2 := by
  have d0 : ∀ y ∈ U c, DifferentiableAt ℝ (V l c) y := fun y hy =>
    ((V_smooth l c).differentiableOn (by norm_num)).differentiableAt ((U_open c).mem_nhds hy)
  have d1 : ∀ y ∈ U c, DifferentiableAt ℝ (deriv (V l c)) y := fun y hy =>
    ((V1_smooth l c).differentiableOn (by norm_num)).differentiableAt ((U_open c).mem_nhds hy)
  have e1 : ∀ t, 0 < 1 + c * t → deriv (V l c) (ph c t) = 2 * l * t ^ (2 * l - 1) / (1 + c * t) := by
    intro t ht
    rw [eq_div_iff ht.ne']
    have := chain ht (d0 _ (ph_U ht)) (hasDerivAt_pow (2 * l) t) (fun s hs => V_ph l hs)
    rw [this]; push_cast; ring
  have hd : HasDerivAt (fun t : ℝ => 2 * l * t ^ (2 * l - 1) / (1 + c * t))
      ((2 * l * (((2 * l - 1 : ℕ) : ℝ) * x ^ (2 * l - 1 - 1)) * (1 + c * x) -
        2 * l * x ^ (2 * l - 1) * c) / (1 + c * x) ^ 2) x := by
    have h1 := (hasDerivAt_pow (2 * l - 1) x).const_mul (2 * (l : ℝ))
    have h2 : HasDerivAt (fun t : ℝ => 1 + c * t) c x := by
      simpa using ((hasDerivAt_id' x).const_mul c).const_add 1
    exact h1.div h2 hx.ne'
  rw [chain hx (d1 _ (ph_U hx)) hd e1]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have a1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have a2 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [a1, a2, Nat.add_sub_cancel]
  congr 1
  push_cast
  ring

noncomputable def R (l : ℕ) (r x : ℝ) : ℝ := 2 * √(r ^ (2 * l) - x ^ (2 * l))

lemma R_cont (l : ℕ) (r : ℝ) : Continuous (R l r) := by unfold R; fun_prop

lemma R_neg (l : ℕ) (r x : ℝ) : R l r (-x) = R l r x := by
  simp only [R, Even.neg_pow (even_two_mul l)]

lemma w_pos {c r x : ℝ} (hc : |c| * r < 1) (hx : x ∈ Icc (-r) r) : 0 < 1 + c * x := by
  have h1 : |c * x| ≤ |c| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 hx) (abs_nonneg c)
  have := neg_abs_le (c * x)
  linarith

lemma subst (l : ℕ) {c r : ℝ} (hr : 0 < r) (hc : |c| * r < 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (U c)) :
    ∫ y in (c * r ^ 2 / 2 - r)..(c * r ^ 2 / 2 + r), g y =
      ∫ x in (-r)..r, g (ph c x) * (1 + c * x) := by
  have hI : uIcc (-r) r = Icc (-r) r := uIcc_of_le (by linarith)
  have := intervalIntegral.integral_comp_mul_deriv' (a := -r) (b := r) (f := ph c)
    (f' := fun x => 1 + c * x) (g := g) (fun x _ => ph_deriv c x) (by fun_prop)
    (hg.mono (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hI] at hx
      exact ph_U (w_pos hc hx)))
  simp only [Function.comp] at this
  rw [this]
  congr 1 <;> simp only [ph] <;> ring

lemma symm_int (q : ℝ → ℝ) (r : ℝ) (hq : ContinuousOn q (Icc (-r) r)) (hr : 0 < r) :
    2 * ∫ x in (-r)..r, q x = ∫ x in (-r)..r, (q x + q (-x)) := by
  have h1 : ∫ x in (-r)..r, q (-x) = ∫ x in (-r)..r, q x := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have hi : IntervalIntegrable q MeasureTheory.volume (-r) r :=
    ContinuousOn.intervalIntegrable_of_Icc (by linarith) hq
  have hi' : IntervalIntegrable (fun x => q (-x)) MeasureTheory.volume (-r) r := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    refine hq.comp continuous_neg.continuousOn ?_
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [intervalIntegral.integral_add hi hi', h1]; ring

lemma area_eq (l : ℕ) {c r : ℝ} (hr : 0 < r) (hc : |c| * r < 1) :
    2 * area l c r = ∫ x in (-r)..r, 2 * R l r x := by
  have hs : ContinuousOn (fun y => 2 * √(r ^ (2 * l) - V l c y)) (U c) :=
    continuousOn_const.mul (continuousOn_const.sub (V_smooth l c).continuousOn).sqrt
  have h1 : area l c r = ∫ x in (-r)..r, R l r x * (1 + c * x) := by
    rw [area, subst l hr hc hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [V_ph l (w_pos hc hx), R]
  have hq : ContinuousOn (fun x => R l r x * (1 + c * x)) (Icc (-r) r) :=
    ((R_cont l r).mul (by fun_prop : Continuous fun x : ℝ => 1 + c * x)).continuousOn
  rw [h1, symm_int _ r hq hr]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [R_neg]; ring

noncomputable def S (l : ℕ) (u : ℝ) : ℝ := 2 * (2 * l - 1) / (1 - u) + 4 * u / (1 - u) ^ 2

lemma S_lt (l : ℕ) (hl : 2 ≤ l) {u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (hv : v < 1) :
    S l u < S l v := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : 0 < 1 - v := by linarith
  have h2 : 0 < 1 - u := by linarith
  have a : 2 * (2 * (l : ℝ) - 1) / (1 - u) < 2 * (2 * l - 1) / (1 - v) :=
    div_lt_div_of_pos_left (by linarith) h1 (by linarith)
  have b : 4 * u / (1 - u) ^ 2 ≤ 4 * v / (1 - v) ^ 2 :=
    div_le_div₀ (by linarith) (by linarith) (by positivity)
      (pow_le_pow_left₀ h1.le (by linarith) 2)
  unfold S; linarith

lemma u_lt {c r x : ℝ} (hr : 0 < r) (hc : |c| * r < 1) (hx : x ∈ Icc (-r) r) : (c * x) ^ 2 < 1 := by
  have h1 := w_pos hc hx
  have h2 := w_pos (x := -x) hc ⟨by linarith [hx.2], by linarith [hx.1]⟩
  nlinarith

lemma second_eq (l : ℕ) (hl : 2 ≤ l) {c r : ℝ} (hr : 0 < r) (hc : |c| * r < 1) :
    2 * second l c r = ∫ x in (-r)..r, 2 * l * x ^ (2 * l - 2) * R l r x * S l ((c * x) ^ 2) := by
  have hs : ContinuousOn (fun y => deriv (deriv (V l c)) y * (2 * √(r ^ (2 * l) - V l c y))) (U c) :=
    (V2_smooth l c).continuousOn.mul
      (continuousOn_const.mul (continuousOn_const.sub (V_smooth l c).continuousOn).sqrt)
  let q : ℝ → ℝ := fun x =>
    2 * l * x ^ (2 * l - 2) * ((2 * l - 1) + (2 * l - 2) * (c * x)) / (1 + c * x) ^ 2 * R l r x
  have h1 : second l c r = ∫ x in (-r)..r, q x := by
    rw [second, subst l hr hc hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hw := w_pos hc hx
    simp only [q, V_ph l hw, ← V2_ph l hl hw, R]
    ring
  have hq : ContinuousOn q (Icc (-r) r) := by
    refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (R_cont l r).continuousOn
    intro x hx
    exact pow_ne_zero 2 (w_pos hc hx).ne'
  rw [h1, symm_int q r hq hr]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith)] at hx
  have w1 := w_pos hc hx
  have w2 := w_pos (x := -x) hc ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have he : Even (2 * l - 2) := ⟨l - 1, by omega⟩
  simp only [q, R_neg, he.neg_pow, S]
  have w3 : 1 - c * x ≠ 0 := by intro h; linarith
  have w2' : 1 + c * -x = 1 - c * x := by ring
  have w4 : 1 - (c * x) ^ 2 = (1 + c * x) * (1 - c * x) := by ring
  rw [w2', w4]
  have w1' := w1.ne'
  field_simp
  ring

lemma second_lt (l : ℕ) (hl : 2 ≤ l) {c c' r : ℝ} (hr : 0 < r) (hc' : |c'| * r < 1)
    (h : |c| < |c'|) : second l c r < second l c' r := by
  have hc : |c| * r < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.le hr.le) hc'
  have cont : ∀ b : ℝ, |b| * r < 1 → ContinuousOn
      (fun x => 2 * l * x ^ (2 * l - 2) * R l r x * S l ((b * x) ^ 2)) (Icc (-r) r) := by
    intro b hb
    have hR := (R_cont l r).continuousOn (s := Icc (-r) r)
    have hS : ContinuousOn (fun x => S l ((b * x) ^ 2)) (Icc (-r) r) := by
      unfold S
      refine ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      · intro x hx; have := u_lt hr hb hx; exact (by linarith : 0 < 1 - (b * x) ^ 2).ne'
      · intro x hx; have := u_lt hr hb hx
        exact pow_ne_zero 2 (by linarith : 0 < 1 - (b * x) ^ 2).ne'
    exact ((by fun_prop : ContinuousOn (fun x : ℝ => 2 * l * x ^ (2 * l - 2)) (Icc (-r) r)).mul hR).mul hS
  have hsq : ∀ x : ℝ, x ≠ 0 → (c * x) ^ 2 < (c' * x) ^ 2 := by
    intro x hx
    rw [mul_pow, mul_pow]
    exact mul_lt_mul_of_pos_right (sq_lt_sq.2 h) (by positivity)
  have he : Even (2 * l - 2) := ⟨l - 1, by omega⟩
  have key : 2 * second l c r < 2 * second l c' r := by
    rw [second_eq l hl hr hc, second_eq l hl hr hc']
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
      (cont c hc) (cont c' hc') ?_ ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · intro x hx
      have hx' : x ∈ Icc (-r) r := ⟨hx.1.le, hx.2⟩
      rcases eq_or_ne x 0 with rfl | h0
      · simp
      · refine mul_le_mul_of_nonneg_left (S_lt l hl (sq_nonneg _) (hsq x h0) (u_lt hr hc' hx')).le ?_
        have := he.pow_nonneg x
        have : 0 ≤ R l r x := by unfold R; positivity
        positivity
    · have hx' : r / 2 ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
      refine mul_lt_mul_of_pos_left
        (S_lt l hl (sq_nonneg _) (hsq (r / 2) (by positivity)) (u_lt hr hc' hx')) ?_
      have h3 : (r / 2) ^ (2 * l) < r ^ (2 * l) :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
      have : 0 < R l r (r / 2) := by
        unfold R; exact mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
      have : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      positivity
  linarith

end Z4Ak

open Z4Ak OMA.S_arxiv_2305_01814_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01814_c2.main := by
  intro l r c c' hl hr hc hc'
  refine ⟨fun x hx => V_ph l (w_pos hc hx), ?_, ?_, ?_⟩
  · have h1 := area_eq l hr hc
    have h2 := area_eq l hr hc'
    linarith
  · intro h
    rcases lt_trichotomy |c| |c'| with h1 | h1 | h1
    · exact absurd h (second_lt l hl hr hc' h1).ne
    · exact h1
    · exact absurd h (second_lt l hl hr hc h1).ne'
  · intro h
    have h1 := second_eq l hl hr hc
    have h2 := second_eq l hl hr hc'
    have h3 : c ^ 2 = c' ^ 2 := sq_eq_sq_iff_abs_eq_abs c c' |>.2 h
    simp only [mul_pow, h3] at h1 h2
    linarith
