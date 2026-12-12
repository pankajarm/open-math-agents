import OMAStatements.S_mo_397823
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_397823_pf
open OMA.S_mo_397823

lemma pos_side {I : Type*} [Fintype I] (a b : I → ℝ) (hb : ∀ i, 0 < b i) (k : I)
    (hk : 0 < a k) : ∃ T : ℝ, 0 ≤ T ∧ 0 < ∑ i, a i * (b i * Real.exp (T * a i)) := by
  set A := ∑ i, a i * b i
  have hkb : 0 < a k ^ 2 * b k := by have := hb k; positivity
  refine ⟨(|A| + 1) / (a k ^ 2 * b k), by positivity, ?_⟩
  set T := (|A| + 1) / (a k ^ 2 * b k)
  have hT : 0 ≤ T := by positivity
  have hterm : ∀ i, 0 ≤ a i * (b i * Real.exp (T * a i)) - a i * b i := by
    intro i
    have h : a i * (b i * Real.exp (T * a i)) - a i * b i =
        b i * (a i * (Real.exp (T * a i) - 1)) := by ring
    rw [h]
    apply mul_nonneg (hb i).le
    rcases le_or_gt 0 (a i) with h0 | h0
    · apply mul_nonneg h0
      have : 1 ≤ Real.exp (T * a i) := Real.one_le_exp (mul_nonneg hT h0)
      linarith
    · apply mul_nonneg_of_nonpos_of_nonpos h0.le
      have : Real.exp (T * a i) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT h0.le)
      linarith
  have hsum : a k * (b k * Real.exp (T * a k)) - a k * b k ≤
      ∑ i, (a i * (b i * Real.exp (T * a i)) - a i * b i) :=
    Finset.single_le_sum (f := fun i => a i * (b i * Real.exp (T * a i)) - a i * b i)
      (fun i _ => hterm i) (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib] at hsum
  have hexp : 1 + T * a k ≤ Real.exp (T * a k) := by
    have := Real.add_one_le_exp (T * a k); linarith
  have hk2 : a k * (b k * Real.exp (T * a k)) - a k * b k ≥ T * (a k ^ 2 * b k) := by
    have : a k * (b k * Real.exp (T * a k)) - a k * b k = a k * b k * (Real.exp (T * a k) - 1) := by
      ring
    rw [this]
    have hab : 0 ≤ a k * b k := (mul_pos hk (hb k)).le
    calc a k * b k * (Real.exp (T * a k) - 1) ≥ a k * b k * (T * a k) :=
          mul_le_mul_of_nonneg_left (by linarith) hab
      _ = T * (a k ^ 2 * b k) := by ring
  have hTval : T * (a k ^ 2 * b k) = |A| + 1 := by
    have := (hb k).ne'
    simp only [T]; field_simp
  have := neg_abs_le A
  linarith

lemma kl_term (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    q * Real.log p - q * Real.log q ≤ p - q := by
  rcases hq.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hp h)
    rw [Real.log_div hp.ne' h.ne'] at h1
    have h2 : q * (Real.log p - Real.log q) ≤ q * (p / q - 1) := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : q * (p / q - 1) = p - q := by field_simp
    nlinarith [h2, h3]

theorem pf : ∀ (N : ℕ), 0 < N → ∀ (e : Fin (2 * N + 1) → ℝ) (x : ℝ), -1 < x → x < 1 →
    ∃ t : ℝ, let w := fun i => Real.exp (e i + t * (coordinate N i - x))
              let p := fun i => w i / ∑ j, w j
              (∑ i, (coordinate N i - x) * w i) = 0 ∧
              (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, coordinate N i * p i) = x ∧
                ∀ q : Fin (2 * N + 1) → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
                  (∑ i, coordinate N i * q i) = x → objective e q ≤ objective e p := by
  intro N hN e x hx1 hx2
  set a : Fin (2 * N + 1) → ℝ := fun i => coordinate N i - x with ha
  set b : Fin (2 * N + 1) → ℝ := fun i => Real.exp (e i) with hb
  have hbpos : ∀ i, 0 < b i := fun i => Real.exp_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let top : Fin (2 * N + 1) := ⟨2 * N, by omega⟩
  let bot : Fin (2 * N + 1) := ⟨0, by omega⟩
  have htop : coordinate N top = 1 := by
    simp only [coordinate, top]; push_cast; field_simp; ring
  have hbot : coordinate N bot = -1 := by
    simp only [coordinate, bot]; push_cast; field_simp; ring
  let F : ℝ → ℝ := fun t => ∑ i, (coordinate N i - x) * Real.exp (e i + t * (coordinate N i - x))
  have hF : ∀ t, F t = ∑ i, a i * (b i * Real.exp (t * a i)) := by
    intro t; simp only [F, a, b, Real.exp_add]
  obtain ⟨T1, hT1, hF1⟩ := pos_side a b hbpos top (by simp only [a]; rw [htop]; linarith)
  obtain ⟨T2, hT2, hF2⟩ := pos_side (fun i => - a i) b hbpos bot
    (by simp only [a]; rw [hbot]; linarith)
  have hF1' : 0 < F T1 := by rw [hF]; exact hF1
  have hF2' : F (-T2) < 0 := by
    rw [hF]
    have : ∑ i, a i * (b i * Real.exp (-T2 * a i)) =
        -∑ i, -a i * (b i * Real.exp (T2 * -a i)) := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring_nf
    rw [this]; linarith
  have hcont : Continuous F := by
    simp only [F]; fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -T2 ≤ T1) hcont.continuousOn
    ⟨hF2'.le, hF1'.le⟩
  refine ⟨t, ?_⟩
  intro w p
  have hwpos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  set Z := ∑ j, w j with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => hwpos i) ⟨bot, Finset.mem_univ _⟩
  have h0 : ∑ i, (coordinate N i - x) * w i = 0 := ht
  have hcw : ∑ i, coordinate N i * w i = x * Z := by
    have : ∑ i, (coordinate N i - x) * w i = ∑ i, coordinate N i * w i - x * Z := by
      rw [hZ, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
    linarith
  have hp1 : ∑ i, p i = 1 := by
    simp only [p]; rw [← Finset.sum_div]; exact div_self hZpos.ne'
  have hpc : ∑ i, coordinate N i * p i = x := by
    simp only [p]
    have : ∑ i, coordinate N i * (w i / Z) = (∑ i, coordinate N i * w i) / Z := by
      rw [Finset.sum_div]; congr 1; ext i; ring
    rw [this, hcw]; field_simp
  have hlogp : ∀ i, Real.log (p i) = e i + t * (coordinate N i - x) - Real.log Z := by
    intro i
    simp only [p]
    rw [Real.log_div (hwpos i).ne' hZpos.ne']
    simp [w]
  refine ⟨h0, fun i => div_pos (hwpos i) hZpos, hp1, hpc, ?_⟩
  intro q hq hq1 hqc
  have hqa : ∑ i, (coordinate N i - x) * q i = 0 := by
    have : ∑ i, (coordinate N i - x) * q i = ∑ i, coordinate N i * q i - x * ∑ i, q i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
    rw [this, hqc, hq1]; ring
  have hpa : ∑ i, (coordinate N i - x) * p i = 0 := by
    have : ∑ i, (coordinate N i - x) * p i = ∑ i, coordinate N i * p i - x * ∑ i, p i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
    rw [this, hpc, hp1]; ring
  have hobjp : objective e p = Real.log Z := by
    unfold objective
    have : ∀ i, (e i - Real.log (p i)) * p i =
        Real.log Z * p i - t * ((coordinate N i - x) * p i) := by
      intro i; rw [hlogp]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hpa]; ring
  have hobjq : objective e q ≤ ∑ i, (p i - q i + (Real.log Z * q i - t * ((coordinate N i - x) * q i))) := by
    unfold objective
    apply Finset.sum_le_sum
    intro i _
    have hk := kl_term (p i) (q i) (div_pos (hwpos i) hZpos) (hq i)
    rw [hlogp] at hk
    nlinarith [hk]
  rw [hobjp]
  refine hobjq.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1,
    ← Finset.mul_sum, ← Finset.mul_sum, hq1, hqa]
  ring

end OMA.S_mo_397823_pf

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := OMA.S_mo_397823_pf.pf
