import OMAStatements.S_mo_145385
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P145385

open OMA.S_mo_145385

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

@[simp] theorem mul00 (g h : SL2) : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem mul01 (g h : SL2) : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem mul10 (g h : SL2) : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem mul11 (g h : SL2) : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem inv00 (g : SL2) : (g⁻¹).1 0 0 = g.1 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
@[simp] theorem inv01 (g : SL2) : (g⁻¹).1 0 1 = -g.1 0 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
@[simp] theorem inv10 (g : SL2) : (g⁻¹).1 1 0 = -g.1 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
@[simp] theorem inv11 (g : SL2) : (g⁻¹).1 1 1 = g.1 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
@[simp] theorem one00 : (1 : SL2).1 0 0 = 1 := by simp
@[simp] theorem one01 : (1 : SL2).1 0 1 = 0 := by simp
@[simp] theorem one10 : (1 : SL2).1 1 0 = 0 := by simp
@[simp] theorem one11 : (1 : SL2).1 1 1 = 1 := by simp
@[simp] theorem t00 (t : ℝ) : (transMat t).1 0 0 = 1 := by simp [transMat]
@[simp] theorem t01 (t : ℝ) : (transMat t).1 0 1 = t := by simp [transMat]
@[simp] theorem t10 (t : ℝ) : (transMat t).1 1 0 = 0 := by simp [transMat]
@[simp] theorem t11 (t : ℝ) : (transMat t).1 1 1 = 1 := by simp [transMat]

theorem det2 (g : SL2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := g.2; rwa [Matrix.det_fin_two] at this

theorem ext2 (g h : SL2) (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem small_entries (g : SL2) (ε : ℝ)
    (h00 : |g.1 0 0 - 1| < ε) (h01 : |g.1 0 1| < ε) (h10 : |g.1 1 0| < ε) (h11 : |g.1 1 1 - 1| < ε) :
    ∀ i j : Fin 2, |g.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε := by
  intro i j; fin_cases i <;> fin_cases j <;> simpa

/-- Conjugation sequence for Shimizu's lemma. -/
def shSeq (g T : SL2) : ℕ → SL2
  | 0 => g
  | k + 1 => shSeq g T k * T * (shSeq g T k)⁻¹

theorem conjT_entries (h : SL2) (lam : ℝ) :
    (h * transMat lam * h⁻¹).1 0 0 = 1 - lam * h.1 0 0 * h.1 1 0 ∧
    (h * transMat lam * h⁻¹).1 0 1 = lam * h.1 0 0 ^ 2 ∧
    (h * transMat lam * h⁻¹).1 1 0 = -lam * h.1 1 0 ^ 2 ∧
    (h * transMat lam * h⁻¹).1 1 1 = 1 + lam * h.1 0 0 * h.1 1 0 := by
  have hd := det2 h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;>
    first | ring1 | linear_combination hd

theorem conjTT_entries (h : SL2) (lam : ℝ) :
    (h * transMat lam * h⁻¹ * (transMat lam)⁻¹).1 0 0 = 1 - lam * h.1 0 0 * h.1 1 0 ∧
    (h * transMat lam * h⁻¹ * (transMat lam)⁻¹).1 0 1 =
      lam * h.1 0 0 ^ 2 - lam * (1 - lam * h.1 0 0 * h.1 1 0) ∧
    (h * transMat lam * h⁻¹ * (transMat lam)⁻¹).1 1 0 = -lam * h.1 1 0 ^ 2 ∧
    (h * transMat lam * h⁻¹ * (transMat lam)⁻¹).1 1 1 =
      1 + lam * h.1 0 0 * h.1 1 0 + lam ^ 2 * h.1 1 0 ^ 2 := by
  obtain ⟨e1, e2, e3, e4⟩ := conjT_entries h lam
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul00, e1, e2]; simp
  · rw [mul01, e1, e2]; simp; ring
  · rw [mul10, e3, e4]; simp
  · rw [mul11, e3, e4]; simp; ring

theorem shimizu (Γ : Subgroup SL2) (lam : ℝ) (hD : IsDiscreteSL2 Γ) (hlam : 0 < lam)
    (hT : transMat lam ∈ Γ) (g : SL2) (hg : g ∈ Γ) (hc : g.1 1 0 ≠ 0) :
    1 ≤ |g.1 1 0| * lam := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hdisc⟩ := hD
  set T := transMat lam
  set s := shSeq g T
  have hmem : ∀ k, s k ∈ Γ := by
    intro k; induction k with
    | zero => exact hg
    | succ k ih => exact Γ.mul_mem (Γ.mul_mem ih hT) (Γ.inv_mem ih)
  set a : ℕ → ℝ := fun k => (s k).1 0 0
  set c : ℕ → ℝ := fun k => (s k).1 1 0
  have ha_succ : ∀ k, a (k + 1) = 1 - lam * a k * c k := fun k => (conjT_entries (s k) lam).1
  have hc_succ : ∀ k, c (k + 1) = -lam * c k ^ 2 := fun k => (conjT_entries (s k) lam).2.2.1
  set r := |g.1 1 0| * lam
  have hr0 : 0 < r := by positivity
  have hcne : ∀ k, c k ≠ 0 := by
    intro k; induction k with
    | zero => exact hc
    | succ k ih => rw [hc_succ]; exact mul_ne_zero (neg_ne_zero.mpr hlam.ne') (pow_ne_zero 2 ih)
  -- r_k := lam * |c k|
  have hrk_succ : ∀ k, lam * |c (k + 1)| = (lam * |c k|) ^ 2 := by
    intro k; rw [hc_succ, abs_mul, abs_neg, abs_of_pos hlam, abs_pow, mul_pow, sq_abs]; ring
  have hrk_le : ∀ k, lam * |c k| ≤ r ^ (k + 1) := by
    intro k; induction k with
    | zero => simp [r, c, s, shSeq]; rw [mul_comm]
    | succ k ih =>
      rw [hrk_succ, pow_succ r, sq]
      have h0 : 0 ≤ lam * |c k| := by positivity
      have h1 : lam * |c k| ≤ r := le_trans ih (pow_le_of_le_one hr0.le hlt.le (by omega))
      calc lam * |c k| * (lam * |c k|) ≤ r ^ (k + 1) * r := mul_le_mul ih h1 h0 (by positivity)
        _ = _ := rfl
  have hrk_le_r : ∀ k, lam * |c k| ≤ r := fun k =>
    le_trans (hrk_le k) (pow_le_of_le_one hr0.le hlt.le (by omega))
  set B := max |a 0| (1 / (1 - r)) with hB
  have hB1 : 1 / (1 - r) ≤ B := le_max_right _ _
  have h1r : 0 < 1 - r := by linarith
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB1
  clear_value B
  have haB : ∀ k, |a k| ≤ B := by
    intro k; induction k with
    | zero => rw [hB]; exact le_max_left _ _
    | succ k ih =>
      rw [ha_succ]
      have e1 : |1 - lam * a k * c k| ≤ 1 + |a k| * (lam * |c k|) := by
        calc |1 - lam * a k * c k| ≤ |(1 : ℝ)| + |lam * a k * c k| := abs_sub _ _
          _ = 1 + |a k| * (lam * |c k|) := by
            rw [abs_one, abs_mul, abs_mul, abs_of_pos hlam]; ring
      have e2 : |a k| * (lam * |c k|) ≤ B * r :=
        mul_le_mul ih (hrk_le_r k) (by positivity) hBpos.le
      have e3 : 1 + B * r ≤ B := by
        have : 1 ≤ B * (1 - r) := by
          have := mul_le_mul_of_nonneg_right hB1 h1r.le
          rwa [div_mul_cancel₀ _ h1r.ne'] at this
        linarith
      linarith
  -- choose k with r_k small
  set K := (B + 1) * (lam * (B + 2) + 1 + 1 / lam) + 1 with hK
  have hKpos : 0 < K := by positivity
  clear_value K
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < min 1 (ε / K) by positivity) hlt
  have hrk : lam * |c k| < min 1 (ε / K) := lt_of_le_of_lt (hrk_le k)
    (lt_of_le_of_lt (pow_le_pow_of_le_one hr0.le hlt.le (by omega)) hk)
  set ρ := lam * |c k| with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := lt_of_lt_of_le hrk (min_le_left _ _)
  have hρε : ρ * K < ε := by
    have := lt_of_lt_of_le hrk (min_le_right _ _)
    rwa [lt_div_iff₀ hKpos] at this
  clear_value ρ
  -- the element x
  set x := s (k + 2) * T⁻¹
  have hx : x ∈ Γ := Γ.mul_mem (hmem _) (Γ.inv_mem hT)
  set a1 := a (k + 1)
  set c1 := c (k + 1)
  have ha1 : |a1 - 1| ≤ B * ρ := by
    have : a1 - 1 = -(lam * a k * c k) := by simp only [a1]; rw [ha_succ]; ring
    rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos hlam]
    calc lam * |a k| * |c k| = |a k| * ρ := by rw [hρ]; ring
      _ ≤ B * ρ := mul_le_mul_of_nonneg_right (haB k) hρ0
  have hc1 : lam * |c1| = ρ ^ 2 := by rw [hρ]; exact hrk_succ k
  have hB1' : |a1| ≤ B := haB (k + 1)
  have hE := conjT_entries (s (k + 1)) lam
  have hxe := conjTT_entries (s (k + 1)) lam
  have hxdef : x = s (k + 1) * transMat lam * (s (k + 1))⁻¹ * (transMat lam)⁻¹ := rfl
  rw [← hxdef] at hxe
  obtain ⟨x00, x01, x10, x11⟩ := hxe
  change x.1 0 0 = 1 - lam * a1 * c1 at x00
  change x.1 0 1 = lam * a1 ^ 2 - lam * (1 - lam * a1 * c1) at x01
  change x.1 1 0 = -lam * c1 ^ 2 at x10
  change x.1 1 1 = 1 + lam * a1 * c1 + lam ^ 2 * c1 ^ 2 at x11
  have hc1ne : c1 ≠ 0 := hcne (k + 1)
  clear_value a1 c1 x
  have hlc : |lam * a1 * c1| ≤ B * ρ := by
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    calc lam * |a1| * |c1| = |a1| * (lam * |c1|) := by ring
      _ ≤ B * ρ ^ 2 := by rw [hc1]; exact mul_le_mul_of_nonneg_right hB1' (by positivity)
      _ ≤ B * ρ := by
        apply mul_le_mul_of_nonneg_left _ hBpos.le
        nlinarith
  have hlc2 : |lam * c1 ^ 2| ≤ ρ / lam := by
    rw [abs_mul, abs_of_pos hlam, abs_pow, le_div_iff₀ hlam]
    have : lam * |c1| ^ 2 * lam = (lam * |c1|) ^ 2 := by ring
    rw [this, hc1]
    nlinarith [pow_le_one₀ hρ0 hρ1.le (n := 2), sq_nonneg ρ, mul_le_mul_of_nonneg_left
      (pow_le_one₀ hρ0 hρ1.le (n := 3)) hρ0]
  have hKexp : ρ * K = ρ * (B + 1) * (lam * (B + 2)) + ρ * (B + 1) + ρ * B * (1 / lam) +
      ρ * (1 / lam) + ρ := by rw [hK]; ring
  have hP1 : 0 ≤ ρ * (B + 1) * (lam * (B + 2)) := by positivity
  have hP2 : 0 ≤ ρ * B * (1 / lam) := by positivity
  have hP3 : 0 ≤ ρ * (1 / lam) := by positivity
  have hP4 : 0 ≤ ρ * (B + 1) := by positivity
  have hdl : ρ / lam = ρ * (1 / lam) := by ring
  have hx1 : x = 1 := by
    apply hdisc x hx
    apply small_entries
    · rw [x00]
      have : 1 - lam * a1 * c1 - 1 = -(lam * a1 * c1) := by ring
      rw [this, abs_neg]
      have : 0 ≤ ρ / lam := by positivity
      linarith
    · rw [x01]
      have e : lam * a1 ^ 2 - lam * (1 - lam * a1 * c1) =
          lam * ((a1 - 1) * (a1 + 1)) + lam * (lam * a1 * c1) := by ring
      rw [e]
      have q1 : |lam * ((a1 - 1) * (a1 + 1))| ≤ lam * (B * ρ * (B + 1)) := by
        rw [abs_mul, abs_of_pos hlam, abs_mul]
        apply mul_le_mul_of_nonneg_left _ hlam.le
        apply mul_le_mul ha1 _ (abs_nonneg _) (by positivity)
        calc |a1 + 1| ≤ |a1| + |(1 : ℝ)| := abs_add_le _ _
          _ ≤ B + 1 := by rw [abs_one]; linarith
      have q2 : |lam * (lam * a1 * c1)| ≤ lam * (B * ρ) := by
        rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left hlc hlam.le
      calc |lam * ((a1 - 1) * (a1 + 1)) + lam * (lam * a1 * c1)|
          ≤ |lam * ((a1 - 1) * (a1 + 1))| + |lam * (lam * a1 * c1)| := abs_add_le _ _
        _ ≤ lam * (B * ρ * (B + 1)) + lam * (B * ρ) := add_le_add q1 q2
        _ ≤ ρ * K := by
          have e : ρ * (B + 1) * (lam * (B + 2)) - (lam * (B * ρ * (B + 1)) + lam * (B * ρ)) =
            lam * ρ * (B + 2) := by ring
          have : 0 ≤ lam * ρ * (B + 2) := by positivity
          linarith
        _ < ε := hρε
    · rw [x10]
      have : -lam * c1 ^ 2 = -(lam * c1 ^ 2) := by ring
      rw [this, abs_neg]
      have : 0 ≤ B * ρ := by positivity
      linarith
    · rw [x11]
      have : 1 + lam * a1 * c1 + lam ^ 2 * c1 ^ 2 - 1 = lam * a1 * c1 + lam * (lam * c1 ^ 2) := by
        ring
      rw [this]
      have q2 : |lam * (lam * c1 ^ 2)| ≤ ρ := by
        rw [abs_mul, abs_of_pos hlam]
        calc lam * |lam * c1 ^ 2| ≤ lam * (ρ / lam) := mul_le_mul_of_nonneg_left hlc2 hlam.le
          _ = ρ := by field_simp
      calc |lam * a1 * c1 + lam * (lam * c1 ^ 2)| ≤ |lam * a1 * c1| + |lam * (lam * c1 ^ 2)| :=
            abs_add_le _ _
        _ ≤ B * ρ + ρ := add_le_add hlc q2
        _ ≤ ρ * K := by linarith
        _ < ε := hρε
  have := congrArg (fun y : SL2 => y.1 1 0) hx1
  simp only [x10, one10] at this
  have : lam * c1 ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hlam.ne' h
  · exact hc1ne (pow_eq_zero_iff (by norm_num) |>.mp h)

/-- The matrix `S`. -/
def Smat : SL2 := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] theorem s00 : Smat.1 0 0 = 0 := by simp [Smat]
@[simp] theorem s01 : Smat.1 0 1 = -1 := by simp [Smat]
@[simp] theorem s10 : Smat.1 1 0 = 1 := by simp [Smat]
@[simp] theorem s11 : Smat.1 1 1 = 0 := by simp [Smat]

theorem mem_sl2Z_iff (g : SL2) : g ∈ sl2Z ↔ ∀ i j : Fin 2, ∃ n : ℤ, g.1 i j = (n : ℝ) := Iff.rfl

theorem mem_sl2Z_of (g : SL2) (h00 : ∃ n : ℤ, g.1 0 0 = n) (h01 : ∃ n : ℤ, g.1 0 1 = n)
    (h10 : ∃ n : ℤ, g.1 1 0 = n) (h11 : ∃ n : ℤ, g.1 1 1 = n) : g ∈ sl2Z := by
  intro i j; fin_cases i <;> fin_cases j <;> assumption

theorem S_mem : Smat ∈ sl2Z := mem_sl2Z_of _ ⟨0, by simp⟩ ⟨-1, by simp⟩ ⟨1, by simp⟩ ⟨0, by simp⟩

theorem T_mem (n : ℤ) : transMat n ∈ sl2Z :=
  mem_sl2Z_of _ ⟨1, by simp⟩ ⟨n, by simp⟩ ⟨0, by simp⟩ ⟨1, by simp⟩

theorem negOne_mem : (-1 : SL2) ∈ sl2Z := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩

theorem T_mul (s t : ℝ) : transMat s * transMat t = transMat (s + t) :=
  ext2 _ _ (by simp) (by simp; ring) (by simp) (by simp)

theorem T_zero : transMat 0 = 1 :=
  ext2 _ _ (by simp) (by simp) (by simp) (by simp)

theorem T_inv (t : ℝ) : (transMat t)⁻¹ = transMat (-t) :=
  ext2 _ _ (by simp) (by simp) (by simp) (by simp)

theorem int_close (x : ℝ) (n m : ℤ) (hx : x = n) (h : |x - m| < 1) : x = m := by
  subst hx
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by push_cast; exact h
  rw [← Int.cast_abs] at h1
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  have : n - m = 0 := Int.abs_lt_one_iff.mp h2
  have : n = m := by omega
  rw [this]

theorem sl2Z_discrete : IsDiscreteSL2 sl2Z := by
  refine ⟨1, one_pos, fun g hg hsmall => ?_⟩
  ext i j
  obtain ⟨n, hn⟩ := hg i j
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = m :=
    ⟨if i = j then 1 else 0, by rw [Matrix.one_apply]; split_ifs <;> simp⟩
  have := hsmall i j
  rw [hm] at this
  rw [Matrix.SpecialLinearGroup.coe_one, hm]
  exact int_close _ n m hn this

/-- Translations in a discrete group containing `SL(2, ℤ)` are integral. -/
theorem trans_int (Δ : Subgroup SL2) (hD : IsDiscreteSL2 Δ) (hle : sl2Z ≤ Δ) (t : ℝ)
    (ht : transMat t ∈ Δ) : ∃ n : ℤ, t = n := by
  refine ⟨⌊t⌋, ?_⟩
  by_contra hne
  set u := t - ⌊t⌋
  have hu0 : 0 < u := by
    have := Int.floor_le t
    rcases this.lt_or_eq with h | h
    · simp only [u]; linarith
    · exact absurd h.symm hne
  have hu1 : u < 1 := by simp only [u]; linarith [Int.lt_floor_add_one t]
  have hmem : transMat u ∈ Δ := by
    have : transMat u = transMat t * transMat (-(⌊t⌋ : ℝ)) := by
      rw [T_mul]; simp [u, sub_eq_add_neg]
    rw [this]
    exact Δ.mul_mem ht (hle (by have := T_mem (-⌊t⌋); push_cast at this; exact this))
  have hS := hle S_mem
  have hx : Smat * transMat u * Smat⁻¹ ∈ Δ := Δ.mul_mem (Δ.mul_mem hS hmem) (Δ.inv_mem hS)
  have hc : (Smat * transMat u * Smat⁻¹).1 1 0 = -u := by simp
  have := shimizu Δ 1 hD one_pos (hle (by have := T_mem 1; simpa using this)) _ hx
    (by rw [hc]; exact neg_ne_zero.mpr hu0.ne')
  rw [hc, abs_neg, abs_of_pos hu0] at this
  linarith

theorem sq_int_eq_one (x y : ℝ) (hxy : x * y = 1) (hx : ∃ n : ℤ, x ^ 2 = n)
    (hy : ∃ n : ℤ, y ^ 2 = n) : x ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  have hnm : (n : ℝ) * m = 1 := by rw [← hn, ← hm, ← mul_pow, hxy, one_pow]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  have hn0 : 0 ≤ (n : ℝ) := by rw [← hn]; positivity
  have hn0' : 0 ≤ n := by exact_mod_cast hn0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h
  · rw [hn, h]; simp
  · omega

theorem upper_mem (Δ : Subgroup SL2) (hD : IsDiscreteSL2 Δ) (hle : sl2Z ≤ Δ) (g : SL2)
    (hg : g ∈ Δ) (hc : g.1 1 0 = 0) : g ∈ sl2Z := by
  have hdet := det2 g
  rw [hc, mul_zero, sub_zero] at hdet
  have hT1 : transMat 1 ∈ Δ := hle (by have := T_mem 1; simpa using this)
  have h1 : g * transMat 1 * g⁻¹ = transMat (g.1 0 0 ^ 2) :=
    ext2 _ _ (by simp [hc]; linarith) (by simp [hc]; ring) (by simp [hc]) (by simp [hc]; linarith)
  have h2 : g⁻¹ * transMat 1 * g = transMat (g.1 1 1 ^ 2) :=
    ext2 _ _ (by simp [hc]; linarith) (by simp [hc]; ring) (by simp [hc]) (by simp [hc]; linarith)
  have ha := trans_int Δ hD hle _ (h1 ▸ Δ.mul_mem (Δ.mul_mem hg hT1) (Δ.inv_mem hg))
  have hd := trans_int Δ hD hle _ (h2 ▸ Δ.mul_mem (Δ.mul_mem (Δ.inv_mem hg) hT1) hg)
  have ha2 := sq_int_eq_one _ _ hdet ha hd
  have hd_eq : g.1 1 1 = g.1 0 0 := by
    have : g.1 0 0 * (g.1 1 1 - g.1 0 0) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · rw [h] at hdet; simp at hdet
    · linarith
  rcases sq_eq_one_iff.mp ha2 with h | h
  · have hg' : g = transMat (g.1 0 1) := ext2 _ _ (by simp [h]) (by simp) (by simp [hc])
      (by simp [hd_eq, h])
    obtain ⟨n, hn⟩ := trans_int Δ hD hle _ (hg' ▸ hg)
    exact mem_sl2Z_of _ ⟨1, by simp [h]⟩ ⟨n, hn⟩ ⟨0, by simp [hc]⟩ ⟨1, by simp [hd_eq, h]⟩
  · have hg' : (-1 : SL2) * g = transMat (-g.1 0 1) := by
      apply ext2
      · simp [h]
      · simp
      · simp [hc]
      · simp [hd_eq, h]
    obtain ⟨n, hn⟩ := trans_int Δ hD hle _ (hg' ▸ Δ.mul_mem (hle negOne_mem) hg)
    exact mem_sl2Z_of _ ⟨-1, by simp [h]⟩ ⟨-n, by push_cast; linarith⟩ ⟨0, by simp [hc]⟩
      ⟨-1, by simp [hd_eq, h]⟩

theorem descent (Δ : Subgroup SL2) (hD : IsDiscreteSL2 Δ) (hle : sl2Z ≤ Δ) :
    ∀ N : ℕ, ∀ g ∈ Δ, |g.1 1 0| < 2 ^ N → g ∈ sl2Z := by
  have hT1 : transMat 1 ∈ Δ := hle (by have := T_mem 1; simpa using this)
  intro N
  induction N with
  | zero =>
    intro g hg hlt
    by_cases hc : g.1 1 0 = 0
    · exact upper_mem Δ hD hle g hg hc
    · have := shimizu Δ 1 hD one_pos hT1 g hg hc
      simp at hlt; linarith
  | succ N ih =>
    intro g hg hlt
    by_cases hc : g.1 1 0 = 0
    · exact upper_mem Δ hD hle g hg hc
    · set n := round (-(g.1 1 1) / g.1 1 0)
      have hn := abs_sub_round (-(g.1 1 1) / g.1 1 0)
      set g' := g * transMat n * Smat
      have hg'mem : g' ∈ Δ := Δ.mul_mem (Δ.mul_mem hg (hle (T_mem n))) (hle S_mem)
      have hc' : g'.1 1 0 = g.1 1 0 * n + g.1 1 1 := by simp [g']
      have hsmall : |g'.1 1 0| ≤ |g.1 1 0| / 2 := by
        rw [hc']
        have : g.1 1 0 * n + g.1 1 1 = -(g.1 1 0) * (-(g.1 1 1) / g.1 1 0 - n) := by
          field_simp; ring
        rw [this, abs_mul, abs_neg]
        have := mul_le_mul_of_nonneg_left hn (abs_nonneg (g.1 1 0))
        linarith
      have hlt' : |g'.1 1 0| < 2 ^ N := by
        rw [pow_succ] at hlt; linarith
      have hg' := ih g' hg'mem hlt'
      have : g = g' * Smat⁻¹ * transMat (-(n : ℝ)) := by
        simp only [g', mul_assoc, mul_inv_cancel, mul_one, T_mul]
        simp [T_mul, T_zero]
      rw [this]
      refine sl2Z.mul_mem (sl2Z.mul_mem hg' (sl2Z.inv_mem S_mem)) ?_
      have := T_mem (-n); push_cast at this; exact this

theorem sl2Z_maximal : IsMaximalDiscreteSL2 sl2Z := by
  refine ⟨sl2Z_discrete, fun Δ hD hle => le_antisymm (fun g hg => ?_) hle⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt |g.1 1 0| (by norm_num : (1 : ℝ) < 2)
  exact descent Δ hD hle N g hg hN

theorem term_bound (x y z M δ : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ δ) (hz : |z| ≤ M) (hM : 0 ≤ M) :
    |x * y * z| ≤ M * δ * M := by
  rw [abs_mul, abs_mul]
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hy
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hM) hz (abs_nonneg _) (by positivity)

theorem prod_bound (A D C : Matrix (Fin 2) (Fin 2) ℝ) (M δ : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (hD : ∀ i j, |D i j| ≤ δ) (hC : ∀ i j, |C i j| ≤ M) (i j : Fin 2) :
    |(A * D * C) i j| ≤ 4 * (M * δ * M) := by
  have e : (A * D * C) i j = A i 0 * D 0 0 * C 0 j + A i 1 * D 1 0 * C 0 j +
      (A i 0 * D 0 1 * C 1 j + A i 1 * D 1 1 * C 1 j) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [e]
  have b1 := term_bound _ _ _ M δ (hA i 0) (hD 0 0) (hC 0 j) hM
  have b2 := term_bound _ _ _ M δ (hA i 1) (hD 1 0) (hC 0 j) hM
  have b3 := term_bound _ _ _ M δ (hA i 0) (hD 0 1) (hC 1 j) hM
  have b4 := term_bound _ _ _ M δ (hA i 1) (hD 1 1) (hC 1 j) hM
  calc _ ≤ |A i 0 * D 0 0 * C 0 j + A i 1 * D 1 0 * C 0 j| +
        |A i 0 * D 0 1 * C 1 j + A i 1 * D 1 1 * C 1 j| := abs_add_le _ _
    _ ≤ (|A i 0 * D 0 0 * C 0 j| + |A i 1 * D 1 0 * C 0 j|) +
        (|A i 0 * D 0 1 * C 1 j| + |A i 1 * D 1 1 * C 1 j|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ _ := by linarith

theorem entry_le (P : SL2) (i j : Fin 2) :
    |P.1 i j| ≤ 1 + (|P.1 0 0| + |P.1 0 1| + |P.1 1 0| + |P.1 1 1|) := by
  have := abs_nonneg (P.1 0 0); have := abs_nonneg (P.1 0 1)
  have := abs_nonneg (P.1 1 0); have := abs_nonneg (P.1 1 1)
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem conj_discrete (P : SL2) (Γ : Subgroup SL2) (hD : IsDiscreteSL2 Γ) :
    IsDiscreteSL2 (conjSubgroup P Γ) := by
  obtain ⟨ε, hε, hdisc⟩ := hD
  set M := (1 + (|P.1 0 0| + |P.1 0 1| + |P.1 1 0| + |P.1 1 1|)) +
    (1 + (|(P⁻¹).1 0 0| + |(P⁻¹).1 0 1| + |(P⁻¹).1 1 0| + |(P⁻¹).1 1 1|)) with hMdef
  have hM : 0 < M := by positivity
  have hP : ∀ i j, |P.1 i j| ≤ M := fun i j => by
    have := entry_le P i j
    have : 0 ≤ 1 + (|(P⁻¹).1 0 0| + |(P⁻¹).1 0 1| + |(P⁻¹).1 1 0| + |(P⁻¹).1 1 1|) := by positivity
    linarith
  have hQ : ∀ i j, |(P⁻¹).1 i j| ≤ M := fun i j => by
    have := entry_le P⁻¹ i j
    have : 0 ≤ 1 + (|P.1 0 0| + |P.1 0 1| + |P.1 1 0| + |P.1 1 1|) := by positivity
    linarith
  refine ⟨ε / (4 * M * M + 1), by positivity, fun g hg hsmall => ?_⟩
  have hδ : 0 < ε / (4 * M * M + 1) := by positivity
  have key : P⁻¹ * g * P = 1 := by
    apply hdisc _ hg
    intro i j
    have e : (P⁻¹ * g * P).1 - 1 = (P⁻¹).1 * (g.1 - 1) * P.1 := by
      have h1 : (P⁻¹).1 * P.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      simp only [Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    have e2 : (P⁻¹ * g * P).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
        ((P⁻¹).1 * (g.1 - 1) * P.1) i j := by
      rw [← e]; rfl
    rw [e2]
    have hb := prod_bound (P⁻¹).1 (g.1 - 1) P.1 M (ε / (4 * M * M + 1)) hM.le hQ
      (fun k l => (hsmall k l).le) hP i j
    have : 4 * (M * (ε / (4 * M * M + 1)) * M) < ε := by
      have : 4 * (M * (ε / (4 * M * M + 1)) * M) = ε * (4 * M * M / (4 * M * M + 1)) := by
        field_simp
      rw [this]
      have : 4 * M * M / (4 * M * M + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith
    linarith
  calc g = P * (P⁻¹ * g * P) * P⁻¹ := by group
    _ = 1 := by rw [key]; group

theorem conj_conj (P : SL2) (Γ : Subgroup SL2) :
    conjSubgroup P (conjSubgroup P⁻¹ Γ) = Γ := by
  ext g
  change P⁻¹ * g * P ∈ conjSubgroup P⁻¹ Γ ↔ g ∈ Γ
  change P⁻¹⁻¹ * (P⁻¹ * g * P) * P⁻¹ ∈ Γ ↔ g ∈ Γ
  have : P⁻¹⁻¹ * (P⁻¹ * g * P) * P⁻¹ = g := by group
  rw [this]

theorem conj_maximal (P : SL2) (Γ : Subgroup SL2) (hΓ : IsMaximalDiscreteSL2 Γ) :
    IsMaximalDiscreteSL2 (conjSubgroup P Γ) := by
  refine ⟨conj_discrete P Γ hΓ.1, fun Δ hD hle => ?_⟩
  have h1 : Γ ≤ conjSubgroup P⁻¹ Δ := by
    intro γ hγ
    change P⁻¹⁻¹ * γ * P⁻¹ ∈ Δ
    apply hle
    change P⁻¹ * (P⁻¹⁻¹ * γ * P⁻¹) * P ∈ Γ
    have : P⁻¹ * (P⁻¹⁻¹ * γ * P⁻¹) * P = γ := by group
    rw [this]; exact hγ
  have h2 := hΓ.2 _ (conj_discrete P⁻¹ Δ hD) h1
  rw [← h2, conj_conj]

@[simp] theorem af00 (a b : ℝ) (ha : 0 < a) : (affineElem a b ha).1 0 0 = a := by simp [affineElem]
@[simp] theorem af01 (a b : ℝ) (ha : 0 < a) : (affineElem a b ha).1 0 1 = b := by simp [affineElem]
@[simp] theorem af10 (a b : ℝ) (ha : 0 < a) : (affineElem a b ha).1 1 0 = 0 := by simp [affineElem]
@[simp] theorem af11 (a b : ℝ) (ha : 0 < a) : (affineElem a b ha).1 1 1 = a⁻¹ := by
  simp [affineElem]

theorem conjT_af (a b t : ℝ) (ha : 0 < a) :
    (affineElem a b ha)⁻¹ * transMat t * affineElem a b ha = transMat (t / a ^ 2) := by
  have : a ≠ 0 := ha.ne'
  apply ext2 <;> simp <;> field_simp <;> ring

theorem mem_conj (P : SL2) (Γ : Subgroup SL2) (g : SL2) :
    g ∈ conjSubgroup P Γ ↔ P⁻¹ * g * P ∈ Γ := Iff.rfl

theorem T_mem_iff (t : ℝ) (ht : transMat t ∈ sl2Z) : ∃ n : ℤ, t = n := by
  obtain ⟨n, hn⟩ := ht 0 1
  exact ⟨n, by simpa using hn⟩

theorem partC1 : (∀ (a : ℝ) (ha : 0 < a),
        HasCuspInfty (conjSubgroup (affineElem a 0 ha) sl2Z) ∧
        IsMaximalDiscreteSL2 (conjSubgroup (affineElem a 0 ha) sl2Z)) ∧
     (∀ (a1 a2 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2),
        conjSubgroup (affineElem a1 0 h1) sl2Z = conjSubgroup (affineElem a2 0 h2) sl2Z →
        a1 = a2) := by
  refine ⟨fun a ha => ⟨⟨a ^ 2, by positivity, ?_⟩, conj_maximal _ _ sl2Z_maximal⟩, ?_⟩
  · rw [mem_conj, conjT_af, div_self (by positivity)]
    have := T_mem 1; simpa using this
  · intro a1 a2 h1 h2 heq
    have m1 : transMat (a1 ^ 2) ∈ conjSubgroup (affineElem a1 0 h1) sl2Z := by
      rw [mem_conj, conjT_af, div_self (by positivity)]
      have := T_mem 1; simpa using this
    have m2 : transMat (a2 ^ 2) ∈ conjSubgroup (affineElem a2 0 h2) sl2Z := by
      rw [mem_conj, conjT_af, div_self (by positivity)]
      have := T_mem 1; simpa using this
    rw [heq, mem_conj, conjT_af] at m1
    rw [← heq, mem_conj, conjT_af] at m2
    have i1 := T_mem_iff _ m1
    have i2 := T_mem_iff _ m2
    have hx := sq_int_eq_one (a1 / a2) (a2 / a1) (by field_simp)
      (by rw [div_pow]; exact i1) (by rw [div_pow]; exact i2)
    rw [div_pow, div_eq_one_iff_eq (by positivity)] at hx
    nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a2)]

theorem partC2 : (∀ b : ℝ,
        transMat 1 ∈ conjSubgroup (affineElem 1 b zero_lt_one) sl2Z ∧
        IsMaximalDiscreteSL2 (conjSubgroup (affineElem 1 b zero_lt_one) sl2Z)) ∧
     (∀ b1 b2 : ℝ, 0 ≤ b1 → b1 < 1 → 0 ≤ b2 → b2 < 1 →
        conjSubgroup (affineElem 1 b1 zero_lt_one) sl2Z =
          conjSubgroup (affineElem 1 b2 zero_lt_one) sl2Z →
        b1 = b2) := by
  refine ⟨fun b => ⟨?_, conj_maximal _ _ sl2Z_maximal⟩, ?_⟩
  · rw [mem_conj, conjT_af]; have := T_mem 1; simpa using this
  · intro b1 b2 hb1 hb1' hb2 hb2' heq
    set P1 := affineElem 1 b1 zero_lt_one
    set P2 := affineElem 1 b2 zero_lt_one
    have hx : P1 * Smat * P1⁻¹ ∈ conjSubgroup P1 sl2Z := by
      rw [mem_conj]
      have : P1⁻¹ * (P1 * Smat * P1⁻¹) * P1 = Smat := by group
      rw [this]; exact S_mem
    rw [heq, mem_conj] at hx
    obtain ⟨n, hn⟩ := hx 0 0
    have e : (P2⁻¹ * (P1 * Smat * P1⁻¹) * P2).1 0 0 = b1 - b2 := by
      simp [P1, P2]; ring
    rw [e] at hn
    have : |b1 - b2 - 0| < 1 := by rw [sub_zero, abs_lt]; constructor <;> linarith
    have := int_close _ n 0 hn (by simpa using this)
    simp at this
    linarith

theorem lift_nil : (do let a ← ([] : List ℕ); pure (a : ℚ) : List ℚ) = [] := rfl

theorem lift_cons (k : ℕ) (m : List ℕ) :
    (do let a ← (k :: m); pure (a : ℚ) : List ℚ) = (k : ℚ) :: (do let a ← m; pure (a : ℚ)) := rfl

theorem sum_ge (m : List ℕ) (h : ∀ k ∈ m, 2 ≤ k) :
    (m.length : ℚ) / 2 ≤ (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum := by
  induction m with
  | nil => simp
  | cons k m ih =>
    simp only [List.length_cons, lift_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one]
    have hk : (2 : ℚ) ≤ k := by exact_mod_cast h k (List.mem_cons_self ..)
    have h1 : 1 / (k : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    linarith

theorem inv_le (k n : ℕ) (hn : 0 < n) (h : n ≤ k) : (1 : ℚ) / k ≤ 1 / n :=
  one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast h)

theorem classify (g s : ℕ) (m : List ℕ) (hv : IsValidNonCocompactSig g s m) :
    orbifoldDefect g s m = 1 / 6 ∨ 1 / 4 ≤ orbifoldDefect g s m := by
  obtain ⟨hs, hk, hpos⟩ := hv
  have hS := sum_ge m hk
  unfold orbifoldDefect at hpos ⊢
  set S := (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum with hSdef
  have hlen : (0 : ℚ) ≤ m.length := by positivity
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with h | h | h
    · subst h
      match m, hk, hSdef with
      | [], _, hSdef => simp [hSdef, lift_nil] at hpos
      | [k1], hk, hSdef =>
        simp [hSdef, lift_cons, lift_nil] at hpos
        have : (0 : ℚ) < 1 / k1 := by
          have : (2 : ℚ) ≤ k1 := by exact_mod_cast hk k1 (by simp)
          positivity
        simp only [one_div] at *; norm_num at hpos; linarith
      | [k1, k2], hk, hSdef =>
        have hk1 : 2 ≤ k1 := hk k1 (by simp)
        have hk2 : 2 ≤ k2 := hk k2 (by simp)
        simp only [hSdef, lift_cons, lift_nil, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at hpos ⊢
        push_cast at hpos ⊢
        rcases (show k1 = 2 ∨ k1 = 3 ∨ 4 ≤ k1 by omega) with e1 | e1 | e1 <;>
        rcases (show k2 = 2 ∨ k2 = 3 ∨ 4 ≤ k2 by omega) with e2 | e2 | e2
        · subst e1 e2; norm_num at hpos
        · subst e1 e2; left; norm_num
        · subst e1; right; have := inv_le k2 4 (by norm_num) e2; push_cast at this; linarith
        · subst e1 e2; left; norm_num
        · subst e1 e2; right; norm_num
        · subst e1; right; have := inv_le k2 4 (by norm_num) e2; push_cast at this; norm_num; simp only [one_div] at *; linarith
        · subst e2; right; have := inv_le k1 4 (by norm_num) e1; push_cast at this; linarith
        · subst e2; right; have := inv_le k1 4 (by norm_num) e1; push_cast at this; norm_num; simp only [one_div] at *; linarith
        · right
          have := inv_le k1 4 (by norm_num) e1; have := inv_le k2 4 (by norm_num) e2
          push_cast at *; linarith
      | k1 :: k2 :: k3 :: rest, _, _ =>
        right
        simp only [List.length_cons] at hS
        push_cast at hS ⊢
        have : (0 : ℚ) ≤ rest.length := by positivity
        linarith
    · subst h
      right
      push_cast at hpos ⊢
      match m, hSdef with
      | [], hSdef => simp [hSdef, lift_nil] at hpos
      | k :: rest, _ =>
        simp only [List.length_cons] at hS
        push_cast at hS
        have : (0 : ℚ) ≤ rest.length := by positivity
        linarith
    · right
      have : (3 : ℚ) ≤ s := by exact_mod_cast h
      push_cast; linarith
  · right
    have : (1 : ℚ) ≤ g := by exact_mod_cast hg
    have : (1 : ℚ) ≤ s := by exact_mod_cast hs
    linarith

theorem partD : (∀ g s m, IsValidNonCocompactSig g s m → (1 : ℚ) / 6 ≤ orbifoldDefect g s m) ∧
     (IsValidNonCocompactSig 0 1 [2, 3] ∧ orbifoldDefect 0 1 [2, 3] = 1 / 6) ∧
     (∀ q : ℕ, 3 ≤ q →
        IsValidNonCocompactSig 0 1 [2, q] ∧
        ((∃ (d g' s' : ℕ) (m' : List ℕ),
            2 ≤ d ∧ IsValidNonCocompactSig g' s' m' ∧
            (d : ℚ) * orbifoldDefect g' s' m' = orbifoldDefect 0 1 [2, q]) ↔ q = 6)) := by
  have v23 : IsValidNonCocompactSig 0 1 [2, 3] :=
    ⟨le_refl _, by simp, by norm_num [orbifoldDefect]⟩
  refine ⟨fun g s m hv => ?_, ⟨v23, by norm_num [orbifoldDefect]⟩, fun q hq => ?_⟩
  · rcases classify g s m hv with h | h
    · rw [h]
    · linarith
  · have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq
    have hD : orbifoldDefect 0 1 [2, q] = 1 / 2 - 1 / q := by
      simp [orbifoldDefect, lift_cons, lift_nil]; ring
    have hq0 : (0 : ℚ) < 1 / q := by positivity
    refine ⟨⟨le_refl _, by simp; omega, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hD]
      have : (1 : ℚ) / q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq'
      linarith
    · rintro ⟨d, g', s', m', hd, hv, heq⟩
      rw [hD] at heq
      have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
      rcases classify g' s' m' hv with h | h
      · rw [h] at heq
        have hd3 : d < 3 := by
          by_contra hcon
          have : (3 : ℚ) ≤ d := by exact_mod_cast (not_lt.mp hcon)
          linarith
        have hd2 : d = 2 := by omega
        subst hd2
        have : (1 : ℚ) / q = 1 / 6 := by push_cast at heq; linarith
        have : (q : ℚ) = 6 := by
          have hq6 : (q : ℚ) ≠ 0 := by positivity
          field_simp at this; linarith
        exact_mod_cast this
      · have : (2 : ℚ) * (1 / 4) ≤ d * orbifoldDefect g' s' m' :=
          mul_le_mul hd' h (by norm_num) (by positivity)
        linarith
    · rintro rfl
      exact ⟨2, 0, 1, [2, 3], le_refl _, v23, by norm_num [orbifoldDefect]⟩

end OMA.X210W1.P145385

open OMA.X210W1.P145385 in
theorem OMA.solution : type_of% @OMA.S_mo_145385.main := by
  refine ⟨fun Γ lam hD hlam hT g hg hc => shimizu Γ lam hD hlam hT g hg hc,
    ⟨⟨1, one_pos, by have := T_mem 1; simpa using this⟩, sl2Z_maximal⟩, partC1, partC2, partD⟩
