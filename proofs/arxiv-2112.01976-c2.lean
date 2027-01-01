import OMAStatements.S_arxiv_2112_01976_c2
import Mathlib

namespace GiniHardy
open OMA.S_arxiv_2112_01976_c2 Finset Real
open scoped ENNReal

lemma key0 {w α : ℝ} (hw : 0 < w) (hα : 1 ≤ α) : w - 1 ≤ w ^ α * log w := by
  have h1 := Real.one_sub_inv_le_log_of_pos hw
  have h2 : w - 1 ≤ w * log w := by
    have := mul_le_mul_of_nonneg_left h1 hw.le
    have e : w * (1 - w⁻¹) = w - 1 := by field_simp
    linarith
  refine h2.trans ?_
  rcases le_total 1 w with h | h
  · exact mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le h hα) (log_nonneg h)
  · exact mul_le_mul_of_nonpos_right (by simpa using Real.rpow_le_rpow_of_exponent_ge hw h hα)
      (log_nonpos hw.le h)

lemma key1 {w α β : ℝ} (hw : 0 < w) (hα : 1 ≤ α) (hβ : α < β) :
    (β - α) * (w - 1) ≤ w ^ β - w ^ α := by
  have h1 := key0 hw hα
  have h2 : 1 + (β - α) * log w ≤ w ^ (β - α) := by
    rw [Real.rpow_def_of_pos hw]; have := Real.add_one_le_exp (log w * (β - α)); linarith
  have h3 : w ^ β = w ^ α * w ^ (β - α) := by rw [← Real.rpow_add hw]; congr 1; ring
  have h4 : 0 < w ^ α := Real.rpow_pos_of_pos hw _
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le, mul_le_mul_of_nonneg_left h1 (sub_pos.2 hβ).le]

lemma tang {w p q : ℝ} (hw : 0 < w) (hp : p < 0) (hq : q < p) :
    (1 - q) * w ^ (p - q) - (1 - p) ≤ (p - q) * w ^ (1 - q) := by
  have hd : 0 < p - q := by linarith
  have h := one_add_mul_self_le_rpow_one_add (s := w ^ (p - q) - 1)
    (by linarith [Real.rpow_pos_of_pos hw (p - q)]) (p := (1 - q) / (p - q))
    (by rw [le_div_iff₀ hd]; linarith)
  have e : (1 + (w ^ (p - q) - 1)) ^ ((1 - q) / (p - q)) = w ^ (1 - q) := by
    rw [add_sub_cancel, ← Real.rpow_mul hw.le]; congr 1; field_simp
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hd.le
  have e2 : (p - q) * (1 + (1 - q) / (p - q) * (w ^ (p - q) - 1))
      = (1 - q) * w ^ (p - q) - (1 - p) := by field_simp; ring
  linarith

/-- the constant -/
noncomputable def H (p q : ℝ) : ℝ := ((1 - q) / (1 - p)) ^ (1 / (p - q))

lemma H_pos {p q : ℝ} (hp : p < 0) (hq : q < 0) : 0 < H p q :=
  Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

lemma H_pow {p q : ℝ} (hp : p < 0) (hq : q < p) : (1 - p) * H p q ^ (p - q) = 1 - q := by
  have hd : p - q ≠ 0 := by linarith
  have h1 : 0 < 1 - p := by linarith
  rw [H, ← Real.rpow_mul (div_pos (by linarith) h1).le, one_div_mul_cancel hd, Real.rpow_one]
  field_simp

/-- one step of the potential argument, `p ≠ q` -/
lemma step {p q g h x B : ℝ} (hp : p < 0) (hq : q < p) (hg : 0 < g) (hh : 0 < h) (hx : 0 < x)
    (hB : 0 ≤ B) (hA : (B + x ^ q) * g ^ (p - q) = B * h ^ (p - q) + x ^ p) :
    g + H p q ^ q / (1 - p) * ((B + x ^ q) * g ^ (1 - q))
      ≤ H p q * x + H p q ^ q / (1 - p) * (B * h ^ (1 - q)) := by
  have hq0 : q < 0 := by linarith
  have hd : 0 < p - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hH := H_pos hp hq0
  set C := H p q with hC
  have hCp := H_pow hp hq
  rw [← hC] at hCp
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ g = w * (C * x) := ⟨g / (C * x), by positivity, by field_simp⟩
  have hk := key1 (α := 1 - p) (β := 1 - q) hw (by linarith) (by linarith)
  have hCx : 0 < C * x := by positivity
  set g := w * (C * x) with hgdef
  have t := tang (w := h / g) (by positivity) hp hq
  rw [Real.div_rpow hh.le hg.le, Real.div_rpow hh.le hg.le] at t
  have gs : g ^ (1 - q) = g ^ (1 - p) * g ^ (p - q) := by
    rw [← Real.rpow_add hg]; congr 1; ring
  have p1 : 0 < g ^ (1 - p) := Real.rpow_pos_of_pos hg _
  have p2 : 0 < g ^ (p - q) := Real.rpow_pos_of_pos hg _
  have p3 : 0 < g ^ (1 - q) := Real.rpow_pos_of_pos hg _
  have t2 : (1 - q) * (g ^ (1 - p) * h ^ (p - q)) - (1 - p) * g ^ (1 - q) ≤ (p - q) * h ^ (1 - q) := by
    have := mul_le_mul_of_nonneg_left t p3.le
    have e1 : g ^ (1 - q) * ((1 - q) * (h ^ (p - q) / g ^ (p - q)) - (1 - p))
        = (1 - q) * (g ^ (1 - p) * h ^ (p - q)) - (1 - p) * g ^ (1 - q) := by
      rw [gs]; field_simp
    have e2 : g ^ (1 - q) * ((p - q) * (h ^ (1 - q) / g ^ (1 - q))) = (p - q) * h ^ (1 - q) := by
      field_simp
    linarith
  have t3 := mul_le_mul_of_nonneg_left t2 hB
  -- values of the two new terms
  have v1 : C ^ q * (g ^ (1 - q) * x ^ q) = w ^ (1 - q) * (C * x) := by
    rw [hgdef, Real.mul_rpow hw.le hCx.le, Real.mul_rpow hH.le hx.le]
    have a1 : C ^ q * C ^ (1 - q) = C := by rw [← Real.rpow_add hH]; simp
    have a2 : x ^ q * x ^ (1 - q) = x := by rw [← Real.rpow_add hx]; simp
    calc _ = w ^ (1 - q) * ((C ^ q * C ^ (1 - q)) * (x ^ q * x ^ (1 - q))) := by ring
      _ = _ := by rw [a1, a2]
  have v2 : (1 - q) * (C ^ q * (g ^ (1 - p) * x ^ p)) = (1 - p) * (w ^ (1 - p) * (C * x)) := by
    rw [hgdef, Real.mul_rpow hw.le hCx.le, Real.mul_rpow hH.le hx.le, ← hCp]
    have a1 : C ^ (p - q) * C ^ q * C ^ (1 - p) = C := by
      rw [← Real.rpow_add hH, ← Real.rpow_add hH]; ring_nf; simp
    have a2 : x ^ p * x ^ (1 - p) = x := by rw [← Real.rpow_add hx]; simp
    calc _ = (1 - p) * (w ^ (1 - p) * ((C ^ (p - q) * C ^ q * C ^ (1 - p)) * (x ^ p * x ^ (1 - p)))) := by ring
      _ = _ := by rw [a1, a2]
  have hCq : 0 < C ^ q := Real.rpow_pos_of_pos hH _
  -- potential difference
  have d1 : (p - q) * ((B + x ^ q) * g ^ (1 - q)) =
      (1 - q) * g ^ (1 - p) * (B * h ^ (p - q) + x ^ p) - (1 - p) * g ^ (1 - q) * (B + x ^ q) := by
    rw [← hA, gs]; ring
  have d2 : (p - q) * ((B + x ^ q) * g ^ (1 - q)) - (p - q) * (B * h ^ (1 - q)) ≤
      (1 - q) * (g ^ (1 - p) * x ^ p) - (1 - p) * (g ^ (1 - q) * x ^ q) := by
    rw [d1]; nlinarith [t3]
  have d3 := mul_le_mul_of_nonneg_left d2 hCq.le
  have d4 : C ^ q * ((1 - q) * (g ^ (1 - p) * x ^ p) - (1 - p) * (g ^ (1 - q) * x ^ q))
      = (1 - p) * ((C * x) * (w ^ (1 - p) - w ^ (1 - q))) := by linear_combination v2 - (1 - p) * v1
  rw [d4] at d3
  have d5 : (C * x) * ((1 - q - (1 - p)) * (w - 1)) ≤ (C * x) * (w ^ (1 - q) - w ^ (1 - p)) :=
    mul_le_mul_of_nonneg_left hk hCx.le
  have d6 : C ^ q * ((p - q) * ((B + x ^ q) * g ^ (1 - q)) - (p - q) * (B * h ^ (1 - q)))
      ≤ (1 - p) * ((p - q) * (C * x - g)) := by
    refine d3.trans (mul_le_mul_of_nonneg_left ?_ h1p.le)
    rw [hgdef]; linarith
  have d7 : C ^ q * ((B + x ^ q) * g ^ (1 - q)) - C ^ q * (B * h ^ (1 - q)) ≤ (1 - p) * (C * x - g) := by
    have : (p - q) * (C ^ q * ((B + x ^ q) * g ^ (1 - q)) - C ^ q * (B * h ^ (1 - q)))
      ≤ (p - q) * ((1 - p) * (C * x - g)) := by linarith
    exact le_of_mul_le_mul_left this hd
  have d8 : C ^ q / (1 - p) * ((B + x ^ q) * g ^ (1 - q)) - C ^ q / (1 - p) * (B * h ^ (1 - q))
      ≤ C * x - g := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ h1p]; linarith
  linarith

/-- one step of the potential argument, `p = q` -/
lemma step' {p g h x B : ℝ} (hp : p < 0) (hg : 0 < g) (hh : 0 < h) (hx : 0 < x)
    (hB : 0 ≤ B) (hA : (B + x ^ p) * log g = B * log h + x ^ p * log x) :
    g + exp (1 / (1 - p)) ^ p / (1 - p) * ((B + x ^ p) * g ^ (1 - p))
      ≤ exp (1 / (1 - p)) * x + exp (1 / (1 - p)) ^ p / (1 - p) * (B * h ^ (1 - p)) := by
  have h1p : 0 < 1 - p := by linarith
  have hH : 0 < exp (1 / (1 - p)) := exp_pos _
  have hl : (1 - p) * log (exp (1 / (1 - p))) = 1 := by rw [log_exp]; field_simp
  set C := exp (1 / (1 - p)) with hC
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 < w ∧ g = w * (C * x) := ⟨g / (C * x), by positivity, by field_simp⟩
  have hk := key0 (α := 1 - p) hw (by linarith)
  have hCx : 0 < C * x := by positivity
  have lg : log (w * (C * x)) = log w + log C + log x := by
    rw [log_mul hw.ne' hCx.ne', log_mul hH.ne' hx.ne']; ring
  set g := w * (C * x) with hgdef
  have p1 : 0 < g ^ (1 - p) := Real.rpow_pos_of_pos hg _
  have t2 : g ^ (1 - p) * (1 + (1 - p) * (log h - log g)) ≤ h ^ (1 - p) := by
    have a := Real.add_one_le_exp ((1 - p) * (log h - log g))
    have b : h ^ (1 - p) = g ^ (1 - p) * exp ((1 - p) * (log h - log g)) := by
      rw [Real.rpow_def_of_pos hh, Real.rpow_def_of_pos hg, ← exp_add]; congr 1; ring
    rw [b]; exact mul_le_mul_of_nonneg_left (by linarith) p1.le
  have t3 := mul_le_mul_of_nonneg_left t2 hB
  have v1 : C ^ p * (g ^ (1 - p) * x ^ p) = w ^ (1 - p) * (C * x) := by
    rw [hgdef, Real.mul_rpow hw.le hCx.le, Real.mul_rpow hH.le hx.le]
    have a1 : C ^ p * C ^ (1 - p) = C := by rw [← Real.rpow_add hH]; simp
    have a2 : x ^ p * x ^ (1 - p) = x := by rw [← Real.rpow_add hx]; simp
    calc _ = w ^ (1 - p) * ((C ^ p * C ^ (1 - p)) * (x ^ p * x ^ (1 - p))) := by ring
      _ = _ := by rw [a1, a2]
  have hCq : 0 < C ^ p := Real.rpow_pos_of_pos hH _
  have d2 : (B + x ^ p) * g ^ (1 - p) - B * h ^ (1 - p) ≤
      -((1 - p) * log w) * (g ^ (1 - p) * x ^ p) := by
    have e : B * (log h - log g) = x ^ p * (log g - log x) := by linear_combination -hA
    have e2 : B * (g ^ (1 - p) * (1 + (1 - p) * (log h - log g)))
        = g ^ (1 - p) * B + (1 - p) * g ^ (1 - p) * (x ^ p * (log g - log x)) := by rw [← e]; ring
    rw [e2, lg] at t3
    have e3 : (1 - p) * g ^ (1 - p) * (x ^ p * (log w + log C + log x - log x))
       = (1 - p) * log w * (g ^ (1 - p) * x ^ p) + g ^ (1 - p) * x ^ p := by
      linear_combination (g ^ (1 - p) * x ^ p) * hl
    rw [e3] at t3
    linarith
  have d3 := mul_le_mul_of_nonneg_left d2 hCq.le
  have d4 : C ^ p * (-((1 - p) * log w) * (g ^ (1 - p) * x ^ p))
      = -((1 - p) * ((C * x) * (w ^ (1 - p) * log w))) := by
    linear_combination (-((1 - p) * log w)) * v1
  rw [d4] at d3
  have d5 : (1 - p) * ((C * x) * (w - 1)) ≤ (1 - p) * ((C * x) * (w ^ (1 - p) * log w)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hCx.le) h1p.le
  have d8 : C ^ p / (1 - p) * ((B + x ^ p) * g ^ (1 - p)) - C ^ p / (1 - p) * (B * h ^ (1 - p))
      ≤ C * x - g := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ h1p]
    rw [hgdef] at d3 ⊢; linarith
  linarith

/-- mean of the first `n` terms, as range sums -/
lemma gini_ne {p q : ℝ} (h : p ≠ q) (x : ℕ → ℝ) (n : ℕ) :
    gini p q n (fun i => x i) = ((∑ i ∈ range n, x i ^ p) / ∑ i ∈ range n, x i ^ q) ^ (1 / (p - q)) := by
  rw [gini, if_neg h, Fin.sum_univ_eq_sum_range (fun i => x i ^ p), Fin.sum_univ_eq_sum_range (fun i => x i ^ q)]

lemma gini_eq (p : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    gini p p n (fun i => x i) =
      exp ((∑ i ∈ range n, x i ^ p * log (x i)) / ∑ i ∈ range n, x i ^ p) := by
  rw [gini, if_pos rfl, Fin.sum_univ_eq_sum_range (fun i => x i ^ p),
    Fin.sum_univ_eq_sum_range (fun i => x i ^ p * log (x i))]

lemma gini_symm (p q : ℝ) (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) : gini p q n x = gini q p n x := by
  by_cases h : p = q
  · subst h; rfl
  · rw [gini, gini, if_neg h, if_neg (Ne.symm h)]
    have h1 : (∑ i, x i ^ q) / (∑ i, x i ^ p) = ((∑ i, x i ^ p) / (∑ i, x i ^ q))⁻¹ := by rw [inv_div]
    have h0 : 0 ≤ (∑ i, x i ^ p) / (∑ i, x i ^ q) :=
      div_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _)
        (sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _)
    rw [h1, Real.inv_rpow h0, ← Real.rpow_neg h0]; congr 1
    have : p - q ≠ 0 := sub_ne_zero.2 h
    have : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    field_simp; ring

lemma hardy_symm (p q : ℝ) : hardyConst (gini p q) = hardyConst (gini q p) := by
  unfold hardyConst
  congr 1
  ext C
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  simp only [gini_symm p q _ _ (fun i => hx _)]

lemma spos {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (p : ℝ) (n : ℕ) : 0 < ∑ i ∈ range (n + 1), x i ^ p :=
  sum_pos (fun i _ => Real.rpow_pos_of_pos (hx i) _) (by simp)

lemma gini_pos {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (p q : ℝ) (n : ℕ) :
    0 < gini p q (n + 1) (fun i => x i) := by
  by_cases h : p = q
  · subst h; rw [gini_eq]; exact exp_pos _
  · rw [gini_ne h]; exact Real.rpow_pos_of_pos (div_pos (spos hx _ _) (spos hx _ _)) _

lemma upper_ne {p q : ℝ} (hp : p < 0) (hq : q < p) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (N : ℕ) :
    ∃ h, 0 < h ∧ (∑ i ∈ range N, x i ^ q) * h ^ (p - q) = ∑ i ∈ range N, x i ^ p ∧
    ∑ n ∈ range N, gini p q (n + 1) (fun i => x i) +
      H p q ^ q / (1 - p) * ((∑ i ∈ range N, x i ^ q) * h ^ (1 - q)) ≤ H p q * ∑ n ∈ range N, x n := by
  induction N with
  | zero => exact ⟨1, one_pos, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨h, hh, hA, hs⟩ := ih
    have g0 := gini_pos hx p q N
    have hA' : (∑ i ∈ range (N + 1), x i ^ q) * gini p q (N + 1) (fun i => x i) ^ (p - q)
        = ∑ i ∈ range (N + 1), x i ^ p := by
      have h1 := spos hx p N; have h2 := spos hx q N
      rw [gini_ne hq.ne', ← Real.rpow_mul (div_pos h1 h2).le,
        one_div_mul_cancel (by linarith), Real.rpow_one]
      field_simp
    refine ⟨_, g0, hA', ?_⟩
    have := step hp hq g0 hh (hx N) (B := ∑ i ∈ range N, x i ^ q)
      (sum_nonneg fun i _ => (Real.rpow_pos_of_pos (hx i) _).le)
      (by rw [hA, ← sum_range_succ, ← sum_range_succ, hA'])
    rw [sum_range_succ (fun n => gini p q (n + 1) _), sum_range_succ x, sum_range_succ (fun i => x i ^ q)]
    linarith

lemma upper_eq {p : ℝ} (hp : p < 0) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (N : ℕ) :
    ∃ h, 0 < h ∧ (∑ i ∈ range N, x i ^ p) * log h = ∑ i ∈ range N, x i ^ p * log (x i) ∧
    ∑ n ∈ range N, gini p p (n + 1) (fun i => x i) +
      exp (1 / (1 - p)) ^ p / (1 - p) * ((∑ i ∈ range N, x i ^ p) * h ^ (1 - p))
        ≤ exp (1 / (1 - p)) * ∑ n ∈ range N, x n := by
  induction N with
  | zero => exact ⟨1, one_pos, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨h, hh, hA, hs⟩ := ih
    have g0 := gini_pos hx p p N
    have hA' : (∑ i ∈ range (N + 1), x i ^ p) * log (gini p p (N + 1) (fun i => x i))
        = ∑ i ∈ range (N + 1), x i ^ p * log (x i) := by
      have h1 := spos hx p N
      rw [gini_eq, log_exp]; field_simp
    refine ⟨_, g0, hA', ?_⟩
    have := step' hp g0 hh (hx N) (B := ∑ i ∈ range N, x i ^ p)
      (sum_nonneg fun i _ => (Real.rpow_pos_of_pos (hx i) _).le)
      (by rw [hA, ← sum_range_succ, ← sum_range_succ (fun i => x i ^ p * log (x i)), hA'])
    rw [sum_range_succ (fun n => gini p p (n + 1) _), sum_range_succ x, sum_range_succ (fun i => x i ^ p)]
    linarith

lemma upper_of {M : (n : ℕ) → (Fin n → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → ∀ n, 0 ≤ M (n + 1) (fun i => x i))
    (h : ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → ∀ N, ∑ n ∈ range N, M (n + 1) (fun i => x i) ≤ C * ∑ n ∈ range N, x n) :
    hardyConst M ≤ ENNReal.ofReal C := by
  refine sInf_le fun x hx => ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 x hx i)]
  refine (ENNReal.ofReal_le_ofReal (h x hx N)).trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun i _ => (hx i).le)]
  gcongr
  exact ENNReal.sum_le_tsum _

lemma bern {y s β : ℝ} (hy : 0 < y) (hs : -y ≤ s) (hβ : 1 ≤ β) :
    y ^ β + β * s * y ^ (β - 1) ≤ (y + s) ^ β := by
  have h := one_add_mul_self_le_rpow_one_add (s := s / y) (by rw [le_div_iff₀ hy]; linarith) hβ
  have e : (y + s) ^ β = y ^ β * (1 + s / y) ^ β := by
    rw [← Real.mul_rpow hy.le (by have : -1 ≤ s / y := by rw [le_div_iff₀ hy]; linarith
                                  linarith)]
    congr 1; field_simp
  rw [e, Real.rpow_sub_one hy.ne']
  have := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hy β).le
  refine le_trans (le_of_eq ?_) this
  field_simp

lemma psum_lower {β : ℝ} (hβ : 1 ≤ β) (m : ℕ) :
    (m : ℝ) ^ β / β ≤ ∑ k ∈ range m, ((k : ℝ) + 1) ^ (β - 1) := by
  have hb : 0 < β := by linarith
  induction m with
  | zero => simp [Real.zero_rpow hb.ne']
  | succ m ih =>
    rw [sum_range_succ]
    have := bern (y := (m : ℝ) + 1) (s := -1) (by positivity)
      (by have : (0 : ℝ) ≤ m := by positivity
          linarith) hβ
    rw [add_neg_cancel_right] at this
    rw [div_le_iff₀ hb] at ih ⊢
    push_cast
    linarith

lemma psum_upper {β : ℝ} (hβ : 1 ≤ β) (m : ℕ) :
    ∑ k ∈ range m, ((k : ℝ) + 1) ^ (β - 1) ≤ ((m : ℝ) + 1) ^ β / β := by
  have hb : 0 < β := by linarith
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ]
    have := bern (y := (m : ℝ) + 1) (s := 1) (by positivity)
      (by have : (0 : ℝ) ≤ m := by positivity
          linarith) hβ
    rw [le_div_iff₀ hb] at ih ⊢
    push_cast
    linarith

/-- lower bound for the mean of `1, 1/2, ..., 1/(n+1)` -/
lemma mean_lower {p q : ℝ} (hp : p < 0) (hq : q < p) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℕ → ℝ) (n : ℕ),
    (∀ k ≤ n, x k = 1 / ((k : ℝ) + 1)) →
    H p q * (1 / ((n : ℝ) + 2)) - M * (1 / ((n : ℝ) + 2) ^ 2) ≤ gini p q (n + 1) (fun i => x i) := by
  have hq0 : q < 0 := by linarith
  have hd : 0 < p - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge ((1 - p) / (p - q))
  refine ⟨H p q * M, mul_nonneg (H_pos hp hq0).le (by positivity), fun x n hx => ?_⟩
  have hs : ∀ r : ℝ, ∑ i ∈ range (n + 1), x i ^ r = ∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ ((1 - r) - 1) := by
    intro r
    refine sum_congr rfl fun k hk => ?_
    rw [hx k (by simpa [Nat.lt_succ_iff] using hk), one_div, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [gini_ne hq.ne', hs, hs]
  have l := psum_lower (β := 1 - p) (by linarith) (n + 1)
  have u := psum_upper (β := 1 - q) (by linarith) (n + 1)
  push_cast at l u
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at u
  have e1 : (((n : ℝ) + 1) ^ (1 - p) / (1 - p)) / (((n : ℝ) + 2) ^ (1 - q) / (1 - q))
      = ((1 - q) / (1 - p)) * (((n + 1) / (n + 2)) ^ (1 - p) * (n + 2) ^ (-(p - q))) := by
    rw [Real.div_rpow ha.le hb.le, show -(p - q) = (1 - p) - (1 - q) by ring, Real.rpow_sub hb (1 - p) (1 - q)]
    have i1 := Real.rpow_pos_of_pos hb (1 - p)
    have i2 := Real.rpow_pos_of_pos hb (1 - q)
    have i3 := Real.rpow_pos_of_pos ha (1 - p)
    generalize ((n : ℝ) + 2) ^ (1 - p) = X at *
    generalize ((n : ℝ) + 2) ^ (1 - q) = Y at *
    generalize ((n : ℝ) + 1) ^ (1 - p) = Z at *
    field_simp
  have hS : 0 < ∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ ((1 - q) - 1) :=
    sum_pos (fun i _ => by positivity) (by simp)
  have h1 := Real.rpow_pos_of_pos ha (1 - p)
  have h2 := Real.rpow_pos_of_pos hb (1 - q)
  have c1 : (((n : ℝ) + 1) ^ (1 - p) / (1 - p)) / (((n : ℝ) + 2) ^ (1 - q) / (1 - q)) ≤
      (∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ ((1 - p) - 1)) / ∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ ((1 - q) - 1) := by
    gcongr
  have c2 := Real.rpow_le_rpow (by positivity) c1 (one_div_pos.2 hd).le
  refine le_trans ?_ c2
  have h3 : (0 : ℝ) < (n + 1) / (n + 2) := by positivity
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h3.le, ← Real.rpow_mul hb.le, show -(p - q) * (1 / (p - q)) = -1 by field_simp,
    Real.rpow_neg_one]
  have c3 : 1 - (M : ℝ) * (1 / (n + 2)) ≤ (((n : ℝ) + 1) / (n + 2)) ^ ((1 - p) * (1 / (p - q))) := by
    have a : (((n : ℝ) + 1) / (n + 2)) ^ (M : ℝ) ≤ (((n : ℝ) + 1) / (n + 2)) ^ ((1 - p) * (1 / (p - q))) := by
      apply Real.rpow_le_rpow_of_exponent_ge h3 (by rw [div_le_one hb]; linarith)
      rw [mul_one_div]; exact hM
    refine le_trans ?_ a
    rw [Real.rpow_natCast]
    have b := one_add_mul_le_pow (a := -(1 / ((n : ℝ) + 2))) (by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hb]; linarith
      linarith) M
    have e : (1 : ℝ) + -(1 / ((n : ℝ) + 2)) = (n + 1) / (n + 2) := by field_simp; ring
    rw [e] at b; linarith
  have hH := H_pos hp hq0
  have c4 := mul_le_mul_of_nonneg_left c3 (mul_pos hH (inv_pos.2 hb)).le
  refine le_trans (le_of_eq ?_) (c4.trans (le_of_eq ?_))
  · field_simp
  · rw [H]; ring

lemma lower_of {p q : ℝ} (hp : p < 0) (hq : q < p) {G : (n : ℕ) → (Fin n → ℝ) → ℝ}
    (hG : ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → ∀ n, gini p q (n + 1) (fun i => x i) ≤ G (n + 1) (fun i => x i)) :
    ENNReal.ofReal (H p q) ≤ hardyConst G := by
  refine le_sInf fun C hC => ?_
  by_cases hCt : C = ⊤
  · rw [hCt]; exact le_top
  obtain ⟨c, hc0, rfl⟩ : ∃ c : ℝ, 0 ≤ c ∧ C = ENNReal.ofReal c :=
    ⟨C.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hCt).symm⟩
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨M, hM0, hM⟩ := mean_lower hp hq
  set h : ℕ → ℝ := fun N => ∑ k ∈ range N, 1 / ((k : ℝ) + 1) with hh
  have hsq : Summable fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2 := by
    have := (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.2 (le_refl 2))
    simpa using this
  set S := ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2
  have key : ∀ N, H p q * (h N - 1) - M * S ≤ c * (h N + 2) := by
    intro N
    set x : ℕ → ℝ := fun k => if k < N then 1 / ((k : ℝ) + 1) else (1 / 2) ^ k with hxdef
    have hx : ∀ k, 0 < x k := fun k => by simp only [hxdef]; split_ifs <;> positivity
    have h1 := hC x hx
    have xs : Summable x := by
      refine (summable_geometric_two).of_norm_bounded_eventually_nat ?_
      filter_upwards [Filter.eventually_ge_atTop N] with k hk
      rw [Real.norm_of_nonneg (hx k).le]; simp [hxdef, not_lt.2 hk]
    have xt : ∑' k, x k ≤ h N + 2 := by
      rw [← xs.sum_add_tsum_nat_add N]
      have a1 : ∑ i ∈ range N, x i = h N :=
        sum_congr rfl fun k hk => by simp [hxdef, mem_range.1 hk]
      have a2 : ∑' i, x (i + N) ≤ 2 := by
        rw [← tsum_geometric_two]
        refine ((summable_nat_add_iff N).2 xs).tsum_le_tsum (fun k => ?_) summable_geometric_two
        simp only [hxdef, if_neg (not_lt.2 (Nat.le_add_left N k))]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k N)
      linarith
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hx k).le) xs, ← ENNReal.ofReal_mul hc0] at h1
    have h2 := (ENNReal.sum_le_tsum (range N)).trans h1
    have h0 : ∀ n, 0 ≤ G (n + 1) (fun i => x i) := fun n => (gini_pos hx p q n).le.trans (hG x hx n)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (tsum_nonneg fun k => (hx k).le))] at h2
    have h3 : ∑ n ∈ range N, (H p q * (1 / ((n : ℝ) + 2)) - M * (1 / ((n : ℝ) + 2) ^ 2))
        ≤ ∑ n ∈ range N, G (n + 1) (fun i => x i) := by
      refine sum_le_sum fun n hn => (hM x n fun k hk => ?_).trans (hG x hx n)
      simp [hxdef, lt_of_le_of_lt hk (mem_range.1 hn)]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h3
    have h4 : ∑ n ∈ range N, 1 / ((n : ℝ) + 2) ^ 2 ≤ S := hsq.sum_le_tsum _ (fun i _ => by positivity)
    have h5 : h N - 1 ≤ ∑ n ∈ range N, 1 / ((n : ℝ) + 2) := by
      have e1 := sum_range_succ' (fun k : ℕ => 1 / ((k : ℝ) + 1)) N
      have e2 := sum_range_succ (fun k : ℕ => 1 / ((k : ℝ) + 1)) N
      have e3 : ∑ n ∈ range N, 1 / ((n : ℝ) + 2) = ∑ k ∈ range N, 1 / (((k + 1 : ℕ) : ℝ) + 1) :=
        sum_congr rfl fun k _ => by push_cast; ring_nf
      have e4 : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      simp only [hh]; rw [e3]
      have e5 : 1 / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
      rw [e5] at e1; linarith
    have hH := H_pos hp (hq.trans hp)
    nlinarith [mul_le_mul_of_nonneg_left h5 hH.le, mul_le_mul_of_nonneg_left h4 hM0,
      mul_le_mul_of_nonneg_left xt hc0]
  by_contra hlt
  push Not at hlt
  have hT : Filter.Tendsto h Filter.atTop Filter.atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (hT.eventually_gt_atTop ((2 * c + M * S + H p q) / (H p q - c))).exists
  rw [div_lt_iff₀ (by linarith)] at hN
  have := key N
  nlinarith

lemma mono_diag {p q : ℝ} (hq : q < p) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (n : ℕ) :
    gini p q (n + 1) (fun i => x i) ≤ gini p p (n + 1) (fun i => x i) := by
  have hA := spos hx p n
  have hB := spos hx q n
  have hd : 0 < p - q := by linarith
  rw [gini_ne hq.ne', gini_eq, Real.rpow_def_of_pos (div_pos hA hB), exp_le_exp, mul_one_div, div_le_iff₀ hd]
  have hj := Real.add_one_le_exp
  set A := ∑ i ∈ range (n + 1), x i ^ p
  set L := ∑ i ∈ range (n + 1), x i ^ p * log (x i)
  set B := ∑ i ∈ range (n + 1), x i ^ q with hBdef
  have h1 : A * exp (-(L / A * (p - q))) ≤ B := by
    have : ∀ i ∈ range (n + 1), x i ^ p * (exp (-(L / A * (p - q))) *
        (1 + ((q - p) * log (x i) + L / A * (p - q)))) ≤ x i ^ q := by
      intro i _
      have e : x i ^ q = x i ^ p * (exp (-(L / A * (p - q))) * exp ((q - p) * log (x i) + L / A * (p - q))) := by
        rw [Real.rpow_def_of_pos (hx i), Real.rpow_def_of_pos (hx i), ← exp_add, ← exp_add]; congr 1; ring
      rw [e]
      have := hj ((q - p) * log (x i) + L / A * (p - q))
      have := Real.rpow_pos_of_pos (hx i) p
      gcongr
      linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    have e : ∀ i ∈ range (n + 1), x i ^ p * (exp (-(L / A * (p - q))) *
        (1 + ((q - p) * log (x i) + L / A * (p - q)))) =
        exp (-(L / A * (p - q))) * ((1 + L / A * (p - q)) * x i ^ p + (q - p) * (x i ^ p * log (x i))) :=
      fun i _ => by ring
    rw [sum_congr rfl e, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    change A * _ = _ * (_ * A + _ * L)
    field_simp; ring
  rw [Real.log_le_iff_le_exp (div_pos hA hB), div_le_iff₀ hB]
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (L / A * (p - q))).le
  have e : exp (L / A * (p - q)) * (A * exp (-(L / A * (p - q)))) = A := by
    rw [exp_neg]; field_simp
  linarith

lemma H_lim {p : ℝ} (hp : p < 0) :
    Filter.Tendsto (fun n : ℕ => H p (p - 1 / (n : ℝ))) Filter.atTop (nhds (exp (1 / (1 - p)))) := by
  refine (Real.tendsto_one_add_div_pow_exp (1 / (1 - p))).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1p : 0 < 1 - p := by linarith
  rw [H, sub_sub_cancel, one_div_one_div, Real.rpow_natCast]
  congr 1; field_simp; ring

lemma main_lt {p q : ℝ} (hp : p < 0) (hq : q < p) : hardyConst (gini p q) = ENNReal.ofReal (H p q) := by
  have hq0 : q < 0 := by linarith
  have hH := H_pos hp hq0
  refine le_antisymm (upper_of hH.le (fun x hx n => (gini_pos hx p q n).le) fun x hx N => ?_)
    (lower_of hp hq fun x _ n => le_rfl)
  obtain ⟨h, hh, -, hs⟩ := upper_ne hp hq hx N
  have : 0 ≤ H p q ^ q / (1 - p) * ((∑ i ∈ range N, x i ^ q) * h ^ (1 - q)) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hH.le _) (by linarith))
      (mul_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _) (Real.rpow_nonneg hh.le _))
  linarith

lemma main_eq {p : ℝ} (hp : p < 0) : hardyConst (gini p p) = ENNReal.ofReal (exp (1 / (1 - p))) := by
  refine le_antisymm (upper_of (exp_pos _).le (fun x hx n => (gini_pos hx p p n).le) fun x hx N => ?_) ?_
  · obtain ⟨h, hh, -, hs⟩ := upper_eq hp hx N
    have : 0 ≤ exp (1 / (1 - p)) ^ p / (1 - p) * ((∑ i ∈ range N, x i ^ p) * h ^ (1 - p)) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (exp_pos _).le _) (by linarith))
        (mul_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hx i).le _) (Real.rpow_nonneg hh.le _))
    linarith
  · refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (H_lim hp)) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have h1 : (0 : ℝ) < 1 / n := by positivity
    exact lower_of hp (by linarith) fun x hx n => mono_diag (by linarith) hx n

end GiniHardy

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976_c2.main := by
  intro p q hp hq
  rcases lt_trichotomy p q with h | h | h
  · rw [if_neg h.ne, GiniHardy.hardy_symm, GiniHardy.main_lt hq h, GiniHardy.H]
    have e : (1 - q) / (1 - p) = ((1 - p) / (1 - q))⁻¹ := by rw [inv_div]
    have h0 : 0 < (1 - p) / (1 - q) := div_pos (by linarith) (by linarith)
    rw [e, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    congr 2
    have : p - q ≠ 0 := by linarith
    have : q - p ≠ 0 := by linarith
    field_simp; ring
  · subst h; rw [if_pos rfl]; exact GiniHardy.main_eq hp
  · rw [if_neg h.ne', GiniHardy.main_lt hp h, GiniHardy.H]
