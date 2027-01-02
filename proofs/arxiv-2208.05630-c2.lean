import OMAStatements.S_arxiv_2208_05630_c2
import Mathlib

/-!
Proof. Near `ξ_k` the population `y` of species `k + 1` satisfies `y'' = γ y' - p y` with `p → e₁ > 0`. Then `y' exp(-γ z)` is
nonincreasing, so either `y` becomes negative or `y` is nondecreasing; as `y ≥ 0` and `y → 0`, it vanishes near `∞`, and so
everywhere by uniqueness for the linear equation. For `e₁ = c₁` the plane `x_j + x_{j+1} = 1` carries the explicit front
`x_{j+1} = (1 + exp(-a z))⁻²`, `a = √(c₁/6)`.
-/

namespace OMA.S_arxiv_2208_05630_c2

open Filter Topology Set

lemma shift_ne {n : ℕ} {m : ℕ} (h0 : 0 < m) (h : m < n) (k : ZMod n) : k + (m : ZMod n) ≠ k := by
  intro h'
  have h1 : (m : ZMod n) = 0 := by simpa using h'
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd h0 h1) (by omega)

/-- Vanishing near infinity for `y'' = γ y' - p y` with `p ≥ 0`, `y ≥ 0`, `y → 0`. -/
lemma vanish_end {y v p : ℝ → ℝ} {γ Z : ℝ} (hγ : 0 < γ) (hy : ∀ z, HasDerivAt y (v z) z)
    (hv : ∀ z, HasDerivAt v (γ * v z - p z * y z) z) (h0 : ∀ z, 0 ≤ y z) (hp : ∀ z, Z ≤ z → 0 ≤ p z)
    (hl : Tendsto y atTop (𝓝 0)) : ∀ z, Z ≤ z → y z = 0 := by
  set w : ℝ → ℝ := fun z => v z * Real.exp (-γ * z) with hw
  have hwd : ∀ z, HasDerivAt w (-(p z * y z) * Real.exp (-γ * z)) z := by
    intro z
    have h1 : HasDerivAt (fun z => Real.exp (-γ * z)) (Real.exp (-γ * z) * (-γ * 1)) z :=
      ((hasDerivAt_id z).const_mul (-γ)).exp
    convert! (hv z).mul h1 using 1; ring
  have hanti : AntitoneOn w (Ici Z) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici Z) (fun z _ => (hwd z).continuousAt.continuousWithinAt)
      (fun z _ => (hwd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hwd z).deriv]
    have := mul_nonneg (hp z (le_of_lt hz)) (h0 z)
    nlinarith [Real.exp_pos (-γ * z)]
  have hvw : ∀ z, v z = w z * Real.exp (γ * z) := by
    intro z; simp only [hw]; rw [mul_assoc, ← Real.exp_add]; simp
  have hnn : ∀ z, Z ≤ z → 0 ≤ v z := by
    intro z1 hz1
    by_contra hneg
    push Not at hneg
    have hbound : ∀ z, z1 ≤ z → v z ≤ v z1 := by
      intro z hz
      have h1 := hanti (show z1 ∈ Ici Z from hz1) (show z ∈ Ici Z from hz1.trans hz) hz
      have hw1 : w z1 < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
      have he : Real.exp (γ * z1) ≤ Real.exp (γ * z) := Real.exp_le_exp.2 (by nlinarith)
      rw [hvw z, hvw z1]
      nlinarith [Real.exp_pos (γ * z), Real.exp_pos (γ * z1)]
    have hlin : AntitoneOn (fun z => y z - v z1 * z) (Ici z1) := by
      have hd : ∀ z, HasDerivAt (fun z => y z - v z1 * z) (v z - v z1 * 1) z := fun z =>
        (hy z).sub ((hasDerivAt_id z).const_mul (v z1))
      refine antitoneOn_of_deriv_nonpos (convex_Ici z1) (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Ici] at hz
      rw [(hd z).deriv]; linarith [hbound z (le_of_lt hz)]
    have hpos : 0 ≤ (y z1 + 1) / (-v z1) := div_nonneg (by linarith [h0 z1]) (by linarith)
    have h2 := hlin (self_mem_Ici (a := z1)) (show z1 + (y z1 + 1) / (-v z1) ∈ Ici z1 by simpa using hpos) (by linarith)
    have h3 : v z1 * ((y z1 + 1) / (-v z1)) = -(y z1 + 1) := by
      have : v z1 ≠ 0 := hneg.ne
      field_simp
    simp only at h2
    have := h0 (z1 + (y z1 + 1) / (-v z1))
    nlinarith
  have hmono : MonotoneOn y (Ici Z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici Z) (fun z _ => (hy z).continuousAt.continuousWithinAt)
      (fun z _ => (hy z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hy z).deriv]; exact hnn z (le_of_lt hz)
  intro z hz
  refine le_antisymm (ge_of_tendsto hl ?_) (h0 z)
  filter_upwards [eventually_ge_atTop z] with z' hz'
  exact hmono hz (hz.trans hz') hz'

/-- Backward uniqueness for the linear equation. -/
lemma vanish_all {y v p : ℝ → ℝ} {γ b : ℝ} (hγ : 0 < γ) (hpc : Continuous p) (hy : ∀ z, HasDerivAt y (v z) z)
    (hv : ∀ z, HasDerivAt v (γ * v z - p z * y z) z) (h1 : y b = 0) (h2 : v b = 0) : ∀ z, z ≤ b → y z = 0 := by
  intro a hab
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hpc.continuousOn
  set E : ℝ → ℝ := fun z => (y z ^ 2 + v z ^ 2) * Real.exp ((1 + B) * z) with hE
  have hd : ∀ z, HasDerivAt E ((2 * y z * v z + 2 * v z * (γ * v z - p z * y z) + (1 + B) * (y z ^ 2 + v z ^ 2)) *
      Real.exp ((1 + B) * z)) z := by
    intro z
    have e1 : HasDerivAt (fun z => Real.exp ((1 + B) * z)) (Real.exp ((1 + B) * z) * ((1 + B) * 1)) z :=
      ((hasDerivAt_id z).const_mul (1 + B)).exp
    convert! (((hy z).pow 2).add ((hv z).pow 2)).mul e1 using 1
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  have hmono : MonotoneOn E (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hd z).deriv]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hb := abs_le.1 (hB z ⟨hz.1.le, hz.2.le⟩)
    nlinarith [sq_nonneg (y z + v z), sq_nonneg (y z - v z), mul_nonneg hγ.le (sq_nonneg (v z)),
      mul_nonneg (by linarith [hb.2] : 0 ≤ B - p z) (sq_nonneg (y z + v z)),
      mul_nonneg (by linarith [hb.1] : 0 ≤ B + p z) (sq_nonneg (y z - v z))]
  have h := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  simp only [hE, h1, h2] at h
  have h3 := Real.exp_pos ((1 + B) * a)
  have h4 : y a ^ 2 + v a ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc h3
    norm_num at h; linarith
  have : y a ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (v a)]) (sq_nonneg _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- The growth rate of species `j`. -/
noncomputable def rate (n : ℕ) [NeZero n] (c e : ℝ) (t : ℕ → ℝ) (x : ZMod n → ℝ) (j : ZMod n) : ℝ :=
  1 - ∑ i, x i - c * x (j + 1) - ∑ i ∈ Finset.Icc 1 (n - 3), t i * x (j + 1 + i) + e * x (j - 1)

lemma rate_cont (n : ℕ) [NeZero n] (c e : ℝ) (t : ℕ → ℝ) (j : ZMod n) : Continuous fun x => rate n c e t x j := by
  unfold rate; fun_prop

lemma rate_xi {n : ℕ} [NeZero n] (c e : ℝ) (t : ℕ → ℝ) (hn : 3 ≤ n) (k : ZMod n) : rate n c e t (xi n k) (k + 1) = e := by
  have h1 : xi n k (k + 1 + 1) = 0 := by
    rw [xi, Pi.single_eq_of_ne]
    have := shift_ne (n := n) (m := 2) (by norm_num) (by omega) k
    convert this using 1; push_cast; ring
  have h2 : ∀ i ∈ Finset.Icc 1 (n - 3), t i * xi n k (k + 1 + 1 + i) = 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [xi, Pi.single_eq_of_ne, mul_zero]
    have := shift_ne (n := n) (m := 2 + i) (by omega) (by omega) k
    convert this using 1; push_cast; ring
  have h3 : ∑ i, xi n k i = 1 := by simp [xi]
  rw [rate, h1, Finset.sum_eq_zero h2, h3, add_sub_cancel_right]
  simp [xi]

lemma absent {n : ℕ} [NeZero n] {c e : ℝ} {t : ℕ → ℝ} (hn : 3 ≤ n) (he : 0 < e) {γ : ℝ} {k : ZMod n}
    {x u : ℝ → ZMod n → ℝ} (hγ : 0 < γ) (hw : IsWave n c e t γ x u) (h0 : ∀ z i, 0 ≤ x z i)
    (hl : Tendsto x atTop (𝓝 (xi n k))) : ∀ z, x z (k + 1) = 0 := by
  have hxc : Continuous x := continuous_pi fun j => continuous_iff_continuousAt.2 fun z => (hw z j).1.continuousAt
  have hpc : Continuous fun z => rate n c e t (x z) (k + 1) := (rate_cont n c e t (k + 1)).comp hxc
  have hlim : Tendsto (fun z => rate n c e t (x z) (k + 1)) atTop (𝓝 e) := by
    have := ((rate_cont n c e t (k + 1)).tendsto (xi n k)).comp hl
    rwa [rate_xi c e t hn k] at this
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds he))
  have hy : ∀ z, HasDerivAt (fun z => x z (k + 1)) (u z (k + 1)) z := fun z => (hw z _).1
  have hv : ∀ z, HasDerivAt (fun z => u z (k + 1))
      (γ * u z (k + 1) - rate n c e t (x z) (k + 1) * x z (k + 1)) z := by
    intro z
    have := (hw z (k + 1)).2
    rwa [reaction, mul_comm (x z (k + 1))] at this
  have hyl : Tendsto (fun z => x z (k + 1)) atTop (𝓝 0) := by
    have := (tendsto_pi_nhds.1 hl) (k + 1)
    have hne : k + 1 ≠ k := by simpa using shift_ne (n := n) (m := 1) one_pos (by omega) k
    rwa [xi, Pi.single_eq_of_ne hne] at this
  have hend := vanish_end hγ hy hv (fun z => h0 z _) (fun z hz => (hZ z hz).le) hyl
  have hub : u (Z + 1) (k + 1) = 0 := by
    have h1 : (fun z => x z (k + 1)) =ᶠ[𝓝 (Z + 1)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (show Z < Z + 1 by linarith)] with z hz using hend z hz.le
    exact (hy (Z + 1)).unique ((hasDerivAt_const (Z + 1) (0:ℝ)).congr_of_eventuallyEq h1)
  intro z
  rcases le_total z (Z + 1) with h | h
  · exact vanish_all hγ hpc hy hv (hend (Z + 1) (by linarith)) hub z h
  · exact hend z (by linarith)

/-! ### The explicit front -/

noncomputable def fr (a z : ℝ) : ℝ := ((1 + Real.exp (-a * z)) ^ 2)⁻¹

noncomputable def fr' (a z : ℝ) : ℝ := 2 * a * Real.exp (-a * z) * ((1 + Real.exp (-a * z)) ^ 3)⁻¹

lemma exp_d (a z : ℝ) : HasDerivAt (fun z => Real.exp (-a * z)) (-a * Real.exp (-a * z)) z := by
  have := ((hasDerivAt_id z).const_mul (-a)).exp
  convert! this using 1; simp only [id]; ring

lemma fr_d (a z : ℝ) : HasDerivAt (fr a) (fr' a z) z := by
  have hp := Real.exp_pos (-a * z)
  have h := (((exp_d a z).const_add 1).pow 2).inv (pow_pos (by linarith : 0 < 1 + Real.exp (-a * z)) 2).ne'
  convert! h using 1
  simp only [fr', Pi.pow_apply]; push_cast; field_simp

lemma fr'_d (a z : ℝ) : HasDerivAt (fr' a) (5 * a * fr' a z - fr a z * (6 * a ^ 2 * (1 - fr a z))) z := by
  have hp := Real.exp_pos (-a * z)
  have h := ((exp_d a z).const_mul (2 * a)).mul ((((exp_d a z).const_add 1).pow 3).inv (pow_pos (by linarith : 0 < 1 + Real.exp (-a * z)) 3).ne')
  convert! h using 1
  simp only [fr', fr, Pi.pow_apply, Pi.inv_apply]; push_cast; field_simp; ring

lemma fr_mem (a z : ℝ) : 0 ≤ fr a z ∧ fr a z ≤ 1 := by
  have hp := Real.exp_pos (-a * z)
  exact ⟨by unfold fr; positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩

lemma exp_top {a : ℝ} (ha : 0 < a) : Tendsto (fun z => Real.exp (-a * z)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)

lemma exp_bot {a : ℝ} (ha : 0 < a) : Tendsto (fun z => Real.exp (-a * z)) atBot atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg (by linarith)).2 tendsto_id)

lemma fr_top {a : ℝ} (ha : 0 < a) : Tendsto (fr a) atTop (𝓝 1) := by
  have := (((exp_top ha).const_add 1).pow 2).inv₀ (by norm_num)
  have e : fr a = fun z => ((1 + Real.exp (-a * z)) ^ 2)⁻¹ := rfl
  rw [e]; simpa using this

lemma fr'_top {a : ℝ} (ha : 0 < a) : Tendsto (fr' a) atTop (𝓝 0) := by
  have := ((exp_top ha).const_mul (2 * a)).mul ((((exp_top ha).const_add 1).pow 3).inv₀ (by norm_num))
  have e : fr' a = fun z => 2 * a * Real.exp (-a * z) * ((1 + Real.exp (-a * z)) ^ 3)⁻¹ := rfl
  rw [e]; simpa using this

lemma fr_bot {a : ℝ} (ha : 0 < a) : Tendsto (fr a) atBot (𝓝 0) := by
  have h1 : Tendsto (fun z => (1 + Real.exp (-a * z)) ^ 2) atBot atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ 1 (exp_bot ha))
  exact h1.inv_tendsto_atTop

lemma fr'_bot {a : ℝ} (ha : 0 < a) : Tendsto (fr' a) atBot (𝓝 0) := by
  have h := (fr_bot ha).const_mul (2 * a)
  rw [mul_zero] at h
  refine squeeze_zero (fun z => ?_) (fun z => ?_) h
  · have hp := Real.exp_pos (-a * z); unfold fr'; positivity
  · have hp := Real.exp_pos (-a * z)
    unfold fr' fr
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    field_simp
    linarith

lemma front {n : ℕ} [NeZero n] {c : ℝ} {t : ℕ → ℝ} (hn : 3 ≤ n) (hc : 0 < c) (j : ZMod n) :
    Connects n c c t (5 * √(c / 6)) j (j + 1) := by
  set a := √(c / 6) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hac : 6 * a ^ 2 = c := by rw [ha, Real.sq_sqrt (by positivity)]; ring
  have n1 : j + 1 ≠ j := by simpa using shift_ne (n := n) (m := 1) one_pos (by omega) j
  have n2 : j + 1 + 1 ≠ j := by
    have := shift_ne (n := n) (m := 2) (by norm_num) (by omega) j
    convert this using 1; push_cast; ring
  have n3 : ∀ i : ZMod n, i + 1 ≠ i := fun i => by simpa using shift_ne (n := n) (m := 1) one_pos (by omega) i
  let x : ℝ → ZMod n → ℝ := fun z i => if i = j then 1 - fr a z else if i = j + 1 then fr a z else 0
  let u : ℝ → ZMod n → ℝ := fun z i => if i = j then -fr' a z else if i = j + 1 then fr' a z else 0
  have xj : ∀ z, x z j = 1 - fr a z := fun z => by simp [x]
  have xj1 : ∀ z, x z (j + 1) = fr a z := fun z => by simp [x, n1]
  have xo : ∀ z i, i ≠ j → i ≠ j + 1 → x z i = 0 := fun z i h h' => by simp [x, h, h']
  have hsum : ∀ z, ∑ i, x z i = 1 := by
    intro z
    rw [Finset.sum_eq_add_of_mem j (j + 1) (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm n1)
      (fun i _ h => xo z i h.1 h.2), xj, xj1]; ring
  have r1 : ∀ z, reaction n c c t (x z) (j + 1) = fr a z * (6 * a ^ 2 * (1 - fr a z)) := by
    intro z
    have h2 : ∀ i ∈ Finset.Icc 1 (n - 3), t i * x z (j + 1 + 1 + i) = 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [xo, mul_zero]
      · have := shift_ne (n := n) (m := 2 + i) (by omega) (by omega) j
        convert this using 1; push_cast; ring
      · have := shift_ne (n := n) (m := 1 + i) (by omega) (by omega) (j + 1)
        convert this using 1; push_cast; ring
    rw [reaction, hsum, Finset.sum_eq_zero h2, xo z (j + 1 + 1) n2 (n3 _), add_sub_cancel_right, xj, xj1, hac]; ring
  have r0 : ∀ z, reaction n c c t (x z) j = -(fr a z * (6 * a ^ 2 * (1 - fr a z))) := by
    intro z
    have h2 : ∀ i ∈ Finset.Icc 1 (n - 3), t i * x z (j + 1 + i) = 0 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [xo, mul_zero]
      · have := shift_ne (n := n) (m := 1 + i) (by omega) (by omega) j
        convert this using 1; push_cast; ring
      · exact shift_ne (n := n) (m := i) (by omega) (by omega) (j + 1)
    have h3 : x z (j - 1) = 0 := by
      refine xo z _ (fun h => n3 (j - 1) (by rw [sub_add_cancel]; exact h.symm)) (fun h => n2 ?_)
      rw [← h]; ring
    rw [reaction, hsum, Finset.sum_eq_zero h2, h3, xj, xj1, hac]; ring
  refine ⟨x, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z i
    by_cases h : i = j
    · subst h
      have e1 : (fun z => x z i) = fun z => 1 - fr a z := funext xj
      have e2 : (fun z => u z i) = fun z => -fr' a z := by funext z; simp [u]
      have e3 : u z i = -fr' a z := by simp [u]
      rw [e1, e2, e3, r0]
      refine ⟨(fr_d a z).const_sub 1, ?_⟩
      convert! (fr'_d a z).neg using 1; ring
    · by_cases h' : i = j + 1
      · subst h'
        have e1 : (fun z => x z (j + 1)) = fr a := funext xj1
        have e2 : (fun z => u z (j + 1)) = fr' a := by funext z; simp [u, n1]
        have e3 : u z (j + 1) = fr' a z := by simp [u, n1]
        rw [e1, e2, e3, r1]
        exact ⟨fr_d a z, fr'_d a z⟩
      · have e1 : (fun z => x z i) = fun _ => 0 := funext fun z => xo z i h h'
        have e2 : (fun z => u z i) = fun _ => 0 := by funext z; simp [u, h, h']
        have e3 : u z i = 0 := by simp [u, h, h']
        rw [e1, e2, e3, reaction, xo z i h h']
        simpa using hasDerivAt_const z (0:ℝ)
  · intro z i
    have := fr_mem a z
    simp only [x]; split_ifs <;> linarith
  · refine tendsto_pi_nhds.2 fun i => ?_
    by_cases h : i = j
    · subst h
      simpa [x, xi] using (fr_bot ha0).const_sub 1
    · by_cases h' : i = j + 1
      · subst h'; simpa [x, xi, n1] using fr_bot ha0
      · simp [x, xi, h, h']
  · refine tendsto_pi_nhds.2 fun i => ?_
    by_cases h : i = j
    · subst h
      simpa [u] using (fr'_bot ha0).neg
    · by_cases h' : i = j + 1
      · subst h'; simpa [u, n1] using fr'_bot ha0
      · simp [u, h, h']
  · refine tendsto_pi_nhds.2 fun i => ?_
    by_cases h : i = j
    · subst h
      simpa [x, xi, Ne.symm n1] using (fr_top ha0).const_sub 1
    · by_cases h' : i = j + 1
      · subst h'; simpa [x, xi, n1] using fr_top ha0
      · simp [x, xi, h, h']
  · refine tendsto_pi_nhds.2 fun i => ?_
    by_cases h : i = j
    · subst h
      simpa [u] using (fr'_top ha0).neg
    · by_cases h' : i = j + 1
      · subst h'; simpa [u, n1] using fr'_top ha0
      · simp [u, h, h']

end OMA.S_arxiv_2208_05630_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_05630_c2.main := by
  intro n _ c e t hn hc he _
  refine ⟨fun γ k x u hγ hw h0 hl => OMA.S_arxiv_2208_05630_c2.absent hn he hγ hw h0 hl, ?_, ?_⟩
  · rintro γ k hγ ⟨x, u, hw, h0, hb, -, hl, -⟩
    have h := OMA.S_arxiv_2208_05630_c2.absent hn he hγ hw h0 hl
    have h1 := (tendsto_pi_nhds.1 hb) (k + 1)
    simp only [h, OMA.S_arxiv_2208_05630_c2.xi, Pi.single_eq_same] at h1
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h1)
  · rintro rfl j
    exact OMA.S_arxiv_2208_05630_c2.front hn hc j
