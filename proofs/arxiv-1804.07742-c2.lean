import OMAStatements.S_arxiv_1804_07742_c2
import Mathlib

namespace OMA.P_arxiv_1804_07742_c2
open OMA.S_arxiv_1804_07742_c2

open MeasureTheory

noncomputable def bump (ε a y : ℝ) := expNegInvGlue (ε^2 - (y-a)^2)

theorem bSmooth (ε a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump ε a) :=
  expNegInvGlue.contDiff.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ε^2 - (y-a)^2) by fun_prop)

theorem bCont (ε a : ℝ) : Continuous (bump ε a) := (bSmooth ε a).continuous

theorem bNonneg (ε a y : ℝ) : 0 ≤ bump ε a y := expNegInvGlue.nonneg _

theorem bOff {ε a y : ℝ} (hε : 0 < ε) (h : ε ≤ |y-a|) : bump ε a y = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith [sq_abs (y-a), abs_nonneg (y-a)]

theorem bPos {ε a y : ℝ} (hε : 0 < ε) (h : |y-a| < ε) : 0 < bump ε a y := by
  apply expNegInvGlue.pos_of_pos
  nlinarith [sq_abs (y-a), abs_nonneg (y-a)]

theorem glue_strict {u v : ℝ} (hu : 0 < u) (huv : u < v) : expNegInvGlue u < expNegInvGlue v := by
  have hv : 0 < v := hu.trans huv
  simp only [expNegInvGlue, not_le.mpr hu, not_le.mpr hv, if_false, Real.exp_lt_exp, neg_lt_neg_iff]
  exact (inv_lt_inv₀ hv hu).mpr huv

theorem bPeak {ε a y : ℝ} (hε : 0 < ε) (h : y ≠ a) : bump ε a y < bump ε a a := by
  have hd : 0 < (y-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have ha : bump ε a a = expNegInvGlue (ε^2) := by simp [bump]
  rw [ha]
  by_cases h1 : 0 < ε^2-(y-a)^2
  · exact glue_strict h1 (by linarith)
  · rw [show bump ε a y = 0 from expNegInvGlue.zero_of_nonpos (not_lt.mp h1)]
    exact expNegInvGlue.pos_of_pos (by positivity)

theorem bCompact {ε : ℝ} (hε : 0 < ε) (a : ℝ) : HasCompactSupport (bump ε a) := by
  apply HasCompactSupport.intro (K := Set.Icc (a-ε) (a+ε)) isCompact_Icc
  intro y hy
  apply bOff hε
  simp only [Set.mem_Icc,not_and_or,not_le] at hy
  rcases hy with h | h
  · have := neg_le_abs (y-a); linarith
  · linarith [le_abs_self (y-a)]

def ctr {n : ℕ} (ε : ℝ) (j : Fin n) : ℝ := 4 * ε * (j.val : ℝ)

theorem sep {n : ℕ} {ε : ℝ} (hε : 0 < ε) {i j : Fin n} (h : i ≠ j) : 4 * ε ≤ |ctr ε i - ctr ε j| := by
  have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hij with hh | hh
  · have e : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hh
    rw [abs_of_nonpos] <;> unfold ctr <;> nlinarith
  · have e : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hh
    rw [abs_of_nonneg] <;> unfold ctr <;> nlinarith

noncomputable def mix {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) (y : ℝ) :=
  ∑ j, w j * bump ε (ctr ε j) y

theorem mAt {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) (i : Fin n) :
    mix ε w (ctr ε i) = w i * expNegInvGlue (ε^2) := by
  unfold mix
  rw [Finset.sum_eq_single i]
  · simp [bump]
  · intro j _ h
    rw [bOff hε (by linarith [sep hε h.symm] : ε ≤ |ctr ε i - ctr ε j|),mul_zero]
  · simp

theorem mPeak {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℝ} {i : Fin n}
    (hpos : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hmax : ∀ j, j ≠ i → w j < w i)
    (y : ℝ) (h : y ≠ ctr ε i) : mix ε w y < mix ε w (ctr ε i) := by
  rw [mAt hε]
  have hp : 0 < expNegInvGlue (ε^2) := expNegInvGlue.pos_of_pos (by positivity)
  by_cases he : ∃ j : Fin n, |y-ctr ε j| < ε
  · obtain ⟨j,hj⟩ := he
    have hh : mix ε w y = w j * bump ε (ctr ε j) y := by
      apply Finset.sum_eq_single j
      · intro l _ hl
        rw [bOff hε (by linarith [sep hε hl,abs_sub_le (ctr ε l) y (ctr ε j),abs_sub_comm (ctr ε l) y] : ε ≤ |y-ctr ε l|),mul_zero]
      · simp
    rw [hh]
    by_cases heq : j = i
    · subst j
      have := mul_lt_mul_of_pos_left (bPeak hε h) hi
      simpa [bump] using this
    · have hb : bump ε (ctr ε j) y ≤ expNegInvGlue (ε^2) := expNegInvGlue.monotone (by nlinarith [sq_nonneg (y-ctr ε j)])
      exact (mul_le_mul_of_nonneg_left hb (hpos _)).trans_lt (mul_lt_mul_of_pos_right (hmax j heq) hp)
  · have hz : mix ε w y = 0 := Finset.sum_eq_zero fun j _ => by rw [bOff hε (not_lt.mp (fun h => he ⟨j,h⟩)),mul_zero]
    rw [hz]; positivity

/-- Mass that the window of radius `ε` around `x` takes from the bump centred at `a`. -/
noncomputable def win (ε a x : ℝ) : ℝ := ∫ y in (x-ε)..(x+ε), bump ε a y

theorem bII (ε a p q : ℝ) : IntervalIntegrable (bump ε a) volume p q :=
  (bCont ε a).intervalIntegrable p q

theorem win_zero {ε a x : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ |x-a|) : win ε a x = 0 := by
  unfold win
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
  intro y hy
  rw [Set.uIcc_of_le (by linarith)] at hy
  apply bOff hε
  rcases le_abs'.mp h with h1 | h1
  · have := neg_le_abs (y-a); linarith [hy.2]
  · have := le_abs_self (y-a); linarith [hy.1]

theorem left_zero {ε a p q : ℝ} (hε : 0 < ε) (hp : p ≤ a - ε) (hq : q ≤ a - ε) :
    (∫ y in p..q, bump ε a y) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
  intro y hy
  apply bOff hε
  have hy2 : y ≤ a - ε := by
    rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1, h.2]
  have := neg_le_abs (y-a); linarith

theorem right_zero {ε a p q : ℝ} (hε : 0 < ε) (hp : a + ε ≤ p) (hq : a + ε ≤ q) :
    (∫ y in p..q, bump ε a y) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
  intro y hy
  apply bOff hε
  have hy2 : a + ε ≤ y := by
    rcases Set.mem_uIcc.mp hy with h | h <;> linarith [h.1, h.2]
  have := le_abs_self (y-a); linarith

theorem pos_piece {ε a p q : ℝ} (hε : 0 < ε) (hp : a - ε ≤ p) (hpq : p < q) (hq : q ≤ a + ε) :
    0 < ∫ y in p..q, bump ε a y := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (bII ε a p q) _ hpq
  intro y hy
  apply bPos hε
  rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]

theorem nonneg_piece {ε a p q : ℝ} (hpq : p ≤ q) : 0 ≤ ∫ y in p..q, bump ε a y :=
  intervalIntegral.integral_nonneg hpq fun y _ => bNonneg ε a y

theorem win_le {ε a x : ℝ} (hε : 0 < ε) : win ε a x ≤ win ε a a := by
  unfold win
  have e1 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (x-ε) (a-ε)) (bII ε a (a-ε) (a+ε))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (x-ε) (x+ε)) (bII ε a (x+ε) (a+ε))
  rcases le_total x a with h | h
  · have z := left_zero (p := x-ε) (q := a-ε) hε (by linarith) le_rfl
    have nn := nonneg_piece (ε := ε) (a := a) (p := x+ε) (q := a+ε) (by linarith)
    linarith
  · have z := right_zero (p := x+ε) (q := a+ε) hε (by linarith) le_rfl
    have nn := nonneg_piece (ε := ε) (a := a) (p := a-ε) (q := x-ε) (by linarith)
    have := intervalIntegral.integral_symm (f := bump ε a) (μ := volume) (x-ε) (a-ε)
    linarith

theorem win_lt {ε a x : ℝ} (hε : 0 < ε) (hx : x ≠ a) : win ε a x < win ε a a := by
  unfold win
  have e1 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (x-ε) (a-ε)) (bII ε a (a-ε) (a+ε))
  have e2 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (x-ε) (x+ε)) (bII ε a (x+ε) (a+ε))
  rcases lt_or_gt_of_ne hx with h | h
  · have z := left_zero (p := x-ε) (q := a-ε) hε (by linarith) le_rfl
    have e3 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (x+ε) (max (x+ε) (a-ε))) (bII ε a (max (x+ε) (a-ε)) (a+ε))
    have nn := nonneg_piece (ε := ε) (a := a) (p := x+ε) (q := max (x+ε) (a-ε)) (le_max_left _ _)
    have pp := pos_piece (p := max (x+ε) (a-ε)) (q := a+ε) hε (le_max_right _ _) (max_lt (by linarith) (by linarith)) le_rfl
    linarith
  · have z := right_zero (p := x+ε) (q := a+ε) hε (by linarith) le_rfl
    have sy := intervalIntegral.integral_symm (f := bump ε a) (μ := volume) (x-ε) (a-ε)
    have e3 := intervalIntegral.integral_add_adjacent_intervals (bII ε a (a-ε) (min (x-ε) (a+ε))) (bII ε a (min (x-ε) (a+ε)) (x-ε))
    have nn := nonneg_piece (ε := ε) (a := a) (p := min (x-ε) (a+ε)) (q := x-ε) (min_le_left _ _)
    have pp := pos_piece (p := a-ε) (q := min (x-ε) (a+ε)) hε le_rfl (lt_min (by linarith) (by linarith)) (min_le_right _ _)
    linarith

theorem win_nonneg {ε a x : ℝ} (hε : 0 < ε) : 0 ≤ win ε a x :=
  nonneg_piece (by linarith)

/-- The full mass of one bump, which does not depend on the centre. -/
theorem win_self {ε : ℝ} (a : ℝ) : win ε a a = win ε 0 0 := by
  unfold win
  have := intervalIntegral.integral_comp_sub_right (fun y => bump ε 0 y) (a := a-ε) (b := a+ε) a
  simp only [bump, sub_zero] at this ⊢
  rw [this]; congr 1 <;> ring

theorem win_self_pos {ε : ℝ} (hε : 0 < ε) : 0 < win ε 0 0 :=
  pos_piece hε (by linarith) (by linarith) (by linarith)

theorem mixWin {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) (x : ℝ) :
    (∫ y in (x-ε)..(x+ε), mix ε w y) = ∑ j, w j * win ε (ctr ε j) x := by
  unfold mix win
  rw [intervalIntegral.integral_finsetSum fun j _ => (bII ε (ctr ε j) _ _).const_mul (w j)]
  simp only [intervalIntegral.integral_const_mul]

theorem mixWinAt {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) (i : Fin n) :
    (∫ y in (ctr ε i-ε)..(ctr ε i+ε), mix ε w y) = w i * win ε 0 0 := by
  rw [mixWin, Finset.sum_eq_single i, win_self]
  · intro j _ h
    rw [win_zero hε (by linarith [sep hε h.symm]), mul_zero]
  · simp

theorem mixWinPeak {n : ℕ} {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℝ} {i : Fin n}
    (hpos : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hmax : ∀ j, j ≠ i → w j < w i)
    (x : ℝ) (h : x ≠ ctr ε i) :
    (∫ y in (x-ε)..(x+ε), mix ε w y) < ∫ y in (ctr ε i-ε)..(ctr ε i+ε), mix ε w y := by
  rw [mixWinAt hε, mixWin]
  have hp := win_self_pos hε
  by_cases he : ∃ j : Fin n, |x-ctr ε j| < 2 * ε
  · obtain ⟨j,hj⟩ := he
    have hh : (∑ l, w l * win ε (ctr ε l) x) = w j * win ε (ctr ε j) x := by
      apply Finset.sum_eq_single j
      · intro l _ hl
        rw [win_zero hε (by linarith [sep hε hl,abs_sub_le (ctr ε l) x (ctr ε j),abs_sub_comm (ctr ε l) x]),mul_zero]
      · simp
    rw [hh]
    by_cases heq : j = i
    · subst j
      have := mul_lt_mul_of_pos_left (win_lt hε h) hi
      rwa [win_self] at this
    · have hb : win ε (ctr ε j) x ≤ win ε 0 0 := by rw [← win_self (ctr ε j)]; exact win_le hε
      exact (mul_le_mul_of_nonneg_left hb (hpos _)).trans_lt (mul_lt_mul_of_pos_right (hmax j heq) hp)
  · have hz : (∑ l, w l * win ε (ctr ε l) x) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [win_zero hε (not_lt.mp (fun h => he ⟨j,h⟩)),mul_zero]
    rw [hz]; positivity

noncomputable def law {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) (i : Fin n)
    (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hm : ∀ j, j ≠ i → w j < w i) : ModalDensity ε := by
  classical
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (mix ε w) := ContDiff.sum fun j _ => contDiff_const.mul (bSmooth _ _)
  have hc : HasCompactSupport (mix ε w) := by
    change HasCompactSupport (fun y => ∑ j, w j * bump ε (ctr ε j) y)
    rw [show (fun y => ∑ j, w j * bump ε (ctr ε j) y) = ∑ j, (fun y => w j * bump ε (ctr ε j) y) by funext y; simp]
    exact (HasCompactSupport.finset_sum (s := Finset.univ) (f := fun j y => w j * bump ε (ctr ε j) y) (fun j _ => (bCompact hε _).mul_left))
  have hnon (x : ℝ) : 0 ≤ mix ε w x := Finset.sum_nonneg fun j _ => mul_nonneg (hw _) (expNegInvGlue.nonneg _)
  have hpeak : 0 < mix ε w (ctr ε i) := by rw [mAt hε]; exact mul_pos hi (expNegInvGlue.pos_of_pos (by positivity))
  have hmass : 0 < ∫ x, mix ε w x :=
    smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hnon hpeak.ne'
  let c := (∫ x, mix ε w x)⁻¹
  have hcp : 0 < c := inv_pos.mpr hmass
  refine ⟨⟨fun x => c * mix ε w x,ctr ε i,contDiff_const.mul smooth,fun x => mul_nonneg hcp.le (hnon _),
    ⟨c * mix ε w (ctr ε i), fun y => ?_⟩,?_,fun y hy => mul_lt_mul_of_pos_left (mPeak hε hw hi hm y hy) hcp⟩,
    ctr ε i, fun x hx => ?_⟩
  · by_cases h : y = ctr ε i
    · rw [h]
    · exact (mul_lt_mul_of_pos_left (mPeak hε hw hi hm y h) hcp).le
  · rw [integral_const_mul]; exact inv_mul_cancel₀ hmass.ne'
  · simp only [intervalIntegral.integral_const_mul]
    exact mul_lt_mul_of_pos_left (mixWinPeak hε hw hi hm x hx) hcp

theorem law_scale {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) i hw hi hm :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ y, (law hε w i hw hi hm).pdf y = c * mix ε w y := by
  refine ⟨(∫ y, mix ε w y)⁻¹,?_,fun _ => rfl⟩
  intro hz
  have h := (law hε w i hw hi hm).mass
  change (∫ y, (∫ y, mix ε w y)⁻¹ * mix ε w y) = 1 at h
  simp [hz] at h

theorem law_mode {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) i hw hi hm :
    (law hε w i hw hi hm).mode = ctr ε i := rfl

theorem law_mid {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → ℝ) i hw hi hm :
    (law hε w i hw hi hm).midpoint = ctr ε i := rfl

theorem weighted {n : ℕ} {ε : ℝ} (w : Fin n → ℝ) (s : ℝ → ℝ)
    (hs : ∀ j : Fin n, Integrable (fun y => bump ε (ctr ε j) y * s y)) :
    (∫ y, mix ε w y * s y) = ∑ j, w j * (∫ y, bump ε (ctr ε j) y * s y) := by
  simp only [mix,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun j _ => (hs j).const_mul (w j)]
  simp only [integral_const_mul]

theorem bumpIntegrable {n : ℕ} {ε : ℝ} (hε : 0 < ε) (s : ℝ → ℝ)
    (h : ∀ P : ModalDensity ε, Integrable (fun y => P.pdf y * s y))
    (i : Fin n) : Integrable (fun y => bump ε (ctr ε i) y * s y) := by
  classical
  let w : Fin n → ℝ := fun j => if j = i then 1 else 0
  have hw (j) : 0 ≤ w j := by dsimp [w]; split <;> norm_num
  have hi : 0 < w i := by simp [w]
  have hm (j) (hj : j ≠ i) : w j < w i := by simp [w,hj]
  let P := law hε w i hw hi hm
  obtain ⟨c,hc,he⟩ := law_scale hε w i hw hi hm
  have hp := (h P).const_mul c⁻¹
  simpa [P,he,mix,w,Finset.sum_ite_eq',← mul_assoc,hc] using hp

theorem perturb {n k : ℕ} [NeZero n] (L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hn : k+1 < n) :
    ∃ (v : Fin n → ℝ) (i : Fin n), L v = 0 ∧ v 0 = 0 ∧ v i = 1 ∧ ∀ j, |v j| ≤ 1 := by
  classical
  let T := L.prod (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) 0)
  have hni : ¬ Function.Injective T := by
    intro h
    have hdim := T.finrank_le_finrank_of_injective h
    simp [Module.finrank_prod] at hdim
    omega
  rw [← LinearMap.ker_eq_bot] at hni
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hni
  have hT : (L x,x 0) = 0 := hx
  have hL : L x = 0 := congrArg Prod.fst hT
  have h0 := congrArg Prod.snd hT
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hi : x i ≠ 0 := by
    intro hz; apply hne; funext j
    simpa [hz] using hm j (Finset.mem_univ _)
  refine ⟨(x i)⁻¹ • x,i,by simp [hL],by change (x i)⁻¹ * x 0 = 0; simp [show x 0 = 0 from h0],
    by change (x i)⁻¹ * x i = 1; simp [hi],?_⟩
  intro j
  change |(x i)⁻¹ * x j| ≤ 1
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hi),mul_one]
  exact hm j (Finset.mem_univ _)

/-- Two densities of the class with the same report, different modes and different modal midpoints. -/
theorem core {ε : ℝ} (hε : 0 < ε) (k : ℕ) (report : ModalDensity ε → (Fin k → ℝ))
    (V : (Fin k → ℝ) → ℝ → Fin k → ℝ)
    (hint : ∀ (P : ModalDensity ε) r j, Integrable (fun y => P.pdf y * V r y j))
    (hid : ∀ (P : ModalDensity ε) r, report P = r ↔ ∀ j, (∫ y, P.pdf y * V r y j) = 0) :
    ∃ P Q : ModalDensity ε, report P = report Q ∧ P.mode ≠ Q.mode ∧ P.midpoint ≠ Q.midpoint := by
  classical
  let n := k + 3
  let _ : NeZero n := ⟨by dsimp [n]; omega⟩
  let w (i : Fin n) : ℝ := 2 - (i.val : ℝ) / (4 * n)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw0 : w 0 = 2 := by simp [w]
  have hw (i : Fin n) : 1 < w i ∧ w i ≤ 2 := by
    dsimp [w]
    have hlt : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    constructor
    · have h := (div_lt_iff₀ (show 0 < 4*(n:ℝ) by positivity)).mpr (show (i.val:ℝ) < 1*(4*n) by linarith)
      linarith
    · have := div_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (show 0 ≤ 4*(n:ℝ) by positivity)
      linarith
  have hwnear (i : Fin n) : 2 - 1/4 < w i := by
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    dsimp [w]
    have hh := (div_lt_iff₀ (show 0 < 4*(n:ℝ) by positivity)).mpr (show (i.val:ℝ) < (1/4)*(4*n) by linarith)
    linarith
  have hinj : Function.Injective w := by
    intro i j h
    apply Fin.ext
    have he : (i.val : ℝ) = j.val := by
      dsimp [w] at h
      exact (div_left_inj' (show (4*(n:ℝ)) ≠ 0 by positivity)).mp (by linarith)
    exact_mod_cast he
  have wpos (i : Fin n) : 0 ≤ w i := by linarith [(hw i).1]
  have topw (i : Fin n) (hi : i ≠ 0) : w i < w 0 := lt_of_le_of_ne (hw0 ▸ (hw i).2) (hinj.ne hi)
  have pos0 : 0 < w 0 := by rw [hw0]; norm_num
  let P := law hε w 0 wpos pos0 topw
  let r := report P
  let A (i : Fin n) (j : Fin k) := ∫ y, bump ε (ctr ε i) y * V r y j
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun b j => ∑ i, b i * A i j
      map_add' := by intro b c; funext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro c b; funext j; simp [Finset.mul_sum,mul_assoc] }
  have ident (b : Fin n → ℝ) i hb hi hm : report (law hε b i hb hi hm) = r ↔ L b = 0 := by
    obtain ⟨c,hc,hs⟩ := law_scale hε b i hb hi hm
    rw [hid]
    have ev (j : Fin k) : (∫ y, (law hε b i hb hi hm).pdf y * V r y j) = c * L b j := by
      simp_rw [hs,mul_assoc]
      rw [integral_const_mul,weighted b _ (bumpIntegrable hε _ (fun D => hint D r j))]
      rfl
    simpa [ev,hc,funext_iff]
  have hwker : L w = 0 := (ident w 0 wpos pos0 topw).mp rfl
  obtain ⟨d,idx,hker,hz,hd,hdle⟩ := perturb L (by dsimp [n]; omega)
  let bad := Finset.univ.image fun ij : Fin n × Fin n => (w ij.2 - w ij.1)/(d ij.1-d ij.2)
  obtain ⟨t,ht,hgood⟩ := (Set.Ioo_infinite (by norm_num : (1/4:ℝ)<1/2)).exists_notMem_finset bad
  let b := w + t • d
  have hb (j : Fin n) : 0 < b j := by
    change 0 < w j + t * d j
    have hj := (abs_le.mp (hdle j)).1
    nlinarith [(hw j).1,ht.1,ht.2,mul_nonneg (by linarith [ht.1] : 0 ≤ t) (by linarith : 0 ≤ d j + 1)]
  have hbi : Function.Injective b := by
    intro i j hij
    change w i + t*d i = w j + t*d j at hij
    by_cases hdij : d i = d j
    · apply hinj; rw [hdij] at hij; linarith
    · exfalso
      apply hgood
      apply Finset.mem_image.mpr
      refine ⟨(i,j),Finset.mem_univ _,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hdij)).mpr
      linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hpeak (j) (hj : j ≠ i) : b j < b i := lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hbi.ne hj)
  have hine : i ≠ 0 := by
    intro he
    have hh := hi idx (Finset.mem_univ _)
    rw [he] at hh
    change w idx + t*d idx ≤ w 0 + t*d 0 at hh
    rw [hd,hz,hw0] at hh
    linarith [hwnear idx,ht.1]
  let Q := law hε b i (fun j => (hb j).le) (hb i) hpeak
  have hq : report Q = r := (ident b i _ _ _).mpr (by dsimp [b]; simp [hwker,hker])
  have hne : ctr ε (0 : Fin n) ≠ ctr ε i := by
    intro he
    have := sep hε hine
    rw [he] at this
    simp at this
    linarith
  exact ⟨P, Q, hq.symm, hne, hne⟩

theorem main :
    (∀ k : ℕ, ¬ ∃ (report : Density → (Fin k → ℝ)) (link : (Fin k → ℝ) → ℝ)
      (V : (Fin k → ℝ) → ℝ → Fin k → ℝ),
      (∀ P, link (report P) = P.mode) ∧
      (∀ (P : Density) r j, Integrable (fun y => P.pdf y * V r y j)) ∧
      (∀ (P : Density) r, report P = r ↔ ∀ j, (∫ y, P.pdf y * V r y j) = 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ¬ ∃ (report : ModalDensity ε → (Fin k → ℝ)) (link : (Fin k → ℝ) → ℝ)
      (V : (Fin k → ℝ) → ℝ → Fin k → ℝ),
      (∀ P, link (report P) = P.midpoint) ∧
      (∀ (P : ModalDensity ε) r j, Integrable (fun y => P.pdf y * V r y j)) ∧
      (∀ (P : ModalDensity ε) r, report P = r ↔ ∀ j, (∫ y, P.pdf y * V r y j) = 0)) := by
  constructor
  · intro k
    rintro ⟨report,link,V,hlink,hint,hid⟩
    obtain ⟨P, Q, hPQ, hmode, -⟩ := core (ε := 1) one_pos k (fun P => report P.toDensity) V
      (fun P r j => hint P.toDensity r j) (fun P r => hid P.toDensity r)
    apply hmode
    rw [← hlink P.toDensity, ← hlink Q.toDensity]
    exact congrArg link hPQ
  · intro ε hε k
    rintro ⟨report,link,V,hlink,hint,hid⟩
    obtain ⟨P, Q, hPQ, -, hmid⟩ := core hε k report V hint hid
    apply hmid
    rw [← hlink P, ← hlink Q, hPQ]

end OMA.P_arxiv_1804_07742_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07742_c2.main := OMA.P_arxiv_1804_07742_c2.main
