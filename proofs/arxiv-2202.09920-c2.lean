import OMAStatements.S_arxiv_2202_09920_c2
import Mathlib

/-! Proof of (1): the sum of `l_j |sin(θ - α_j)|` is twice the width of the polygon in one direction, so at most `2d`. With the side
directions `s_i` sorted modulo `π`, the weights `sin((s_{i+1} - s_i)/2)` at the bisecting directions reproduce each `l_j`, and
their sum is at most `n sin(π/2n)` by concavity of the sine. -/

namespace ReinhardtProof

open Real OMA.S_arxiv_2202_09920_c2

/-- The weights reproduce every direction. -/
lemma telescope (n : ℕ) (s : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → s i ≤ s j) (hn : s n = s 0 + π) (j : ℕ) (hj : j < n) :
    ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - s j)| = 1 := by
  have key : ∀ i, 2 * (sin ((s (i + 1) - s i) / 2) * sin ((s i + s (i + 1)) / 2 - s j)) =
      cos (s i - s j) - cos (s (i + 1) - s j) := fun i => by
    have h1 : s i - s j = ((s i + s (i + 1)) / 2 - s j) - (s (i + 1) - s i) / 2 := by ring
    have h2 : s (i + 1) - s j = ((s i + s (i + 1)) / 2 - s j) + (s (i + 1) - s i) / 2 := by ring
    rw [h1, h2, cos_sub, cos_add]; ring
  have h0j := hm 0 j (Nat.zero_le _) hj.le
  have hjn := hm j n hj.le le_rfl
  have hA : ∑ i ∈ Finset.range j, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - s j)| =
      (1 - cos (s 0 - s j)) / 2 := by
    have : ∀ i ∈ Finset.range j, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - s j)| =
        cos (s (i + 1) - s j) / 2 - cos (s i - s j) / 2 := fun i hi => by
      have hi := Finset.mem_range.mp hi
      have a1 := hm (i + 1) j hi hj.le
      have a2 := hm i (i + 1) (Nat.le_succ _) (by omega)
      have a3 := hm 0 i (Nat.zero_le _) (by omega)
      rw [abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))]
      linarith [key i]
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i => cos (s i - s j) / 2)]
    simp; ring
  have hB : ∑ i ∈ Finset.Ico j n, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - s j)| =
      (1 + cos (s 0 - s j)) / 2 := by
    have : ∀ i ∈ Finset.Ico j n, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - s j)| =
        -(cos (s (i + 1) - s j) / 2) - -(cos (s i - s j) / 2) := fun i hi => by
      have hi := Finset.mem_Ico.mp hi
      have a1 := hm j i hi.1 hi.2.le
      have a2 := hm i (i + 1) (Nat.le_succ _) (by omega)
      have a3 := hm (i + 1) n (by omega) le_rfl
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
      linarith [key i]
    rw [Finset.sum_congr rfl this, Finset.sum_Ico_sub (fun i => -(cos (s i - s j) / 2)) hj.le, hn,
      show s 0 + π - s j = (s 0 - s j) + π by ring, cos_add_pi]
    simp; ring
  rw [← Finset.sum_range_add_sum_Ico _ hj.le, hA, hB]; ring

/-- Concavity of the sine. -/
lemma jensen (n : ℕ) (hn1 : 1 ≤ n) (s : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j ≤ n → s i ≤ s j) (hn : s n = s 0 + π) :
    ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) ≤ n * sin (π / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := Finset.range n) (w := fun _ => 1 / (n : ℝ))
    (p := fun i => (s (i + 1) - s i) / 2) (fun _ _ => by positivity) (by simp [hn0.ne'])
    (fun i hi => by
      have hi := Finset.mem_range.mp hi
      have a1 := hm 0 i (Nat.zero_le _) (by omega)
      have a2 := hm i (i + 1) (Nat.le_succ _) (by omega)
      have a3 := hm (i + 1) n (by omega) le_rfl
      exact ⟨by linarith, by linarith [pi_pos]⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at h
  rw [Finset.sum_range_sub, hn] at h
  have e : 1 / (n : ℝ) * ((s 0 + π - s 0) / 2) = π / (2 * n) := by field_simp; ring
  rw [e, one_div, inv_mul_le_iff₀ hn0] at h
  exact h

/-- Cutting a monotone sequence at a value. -/
lemma cut (n : ℕ) (α : ℕ → ℝ) (hm : ∀ i j, i ≤ j → j < n → α i ≤ α j) (t : ℝ) :
    ∃ a ≤ n, ∀ j < n, j < a ↔ α j < t := by
  classical
  have hex : ∃ a, a = n ∨ (a < n ∧ t ≤ α a) := ⟨n, Or.inl rfl⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, by omega, fun j hj => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    exact Nat.find_min hex h (Or.inr ⟨hj, not_lt.mp hc⟩)
  · by_contra hc
    rcases hs with h1 | h1
    · omega
    · have := hm _ j (not_lt.mp hc) hj
      linarith [h1.2]

/-- Twice the width in one direction. -/
lemma width {n : ℕ} (hn : 1 ≤ n) {z : ℕ → ℂ} {d : ℝ} (hcl : z n = z 0) {α : ℕ → ℝ} (hm : ∀ i j, i ≤ j → j < n → α i ≤ α j)
    (h2 : ∀ j < n, α j ≤ α 0 + 2 * π) (he : ∀ j < n, z (j + 1) - z j = ‖z (j + 1) - z j‖ * Complex.exp (α j * Complex.I))
    (hd : DiamLe n z d) (θ : ℝ) : ∑ j ∈ Finset.range n, ‖z (j + 1) - z j‖ * |sin (θ - α j)| ≤ 2 * d := by
  obtain ⟨t, ht, k, hk⟩ : ∃ t ∈ Set.Ico (α 0) (α 0 + π), ∃ k : ℤ, θ = t + k * π := by
    refine ⟨toIcoMod pi_pos (α 0) θ, toIcoMod_mem_Ico _ _ _, toIcoDiv pi_pos (α 0) θ, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul pi_pos (α 0) θ
    rw [zsmul_eq_mul] at this; exact this.symm
  let c : ℕ → ℝ := fun j => ((z (j + 1) - z j) * Complex.exp (-t * Complex.I)).im
  have hc : ∀ j < n, c j = ‖z (j + 1) - z j‖ * sin (α j - t) := fun j hj => by
    simp only [c]
    conv_lhs => rw [he j hj]
    rw [mul_assoc, ← Complex.exp_add, Complex.im_ofReal_mul,
      show (α j : ℂ) * Complex.I + -t * Complex.I = ((α j - t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hsum : ∀ a b, a ≤ b → ∑ j ∈ Finset.Ico a b, c j = ((z b - z a) * Complex.exp (-t * Complex.I)).im := fun a b hab => by
    simp only [c]
    rw [← Complex.im_sum, ← Finset.sum_mul, Finset.sum_Ico_sub z hab]
  obtain ⟨a, han, ha⟩ := cut n α hm t
  obtain ⟨b, hbn, hb⟩ := cut n α hm (t + π)
  have hab : a ≤ b := by
    by_contra hlt
    have h3 := (ha b (by omega)).mp (by omega)
    exact absurd ((hb b (by omega)).mpr (by linarith [pi_pos])) (lt_irrefl _)
  have hterm : ∀ j ∈ Finset.range n, ‖z (j + 1) - z j‖ * |sin (θ - α j)| =
      2 * (if a ≤ j ∧ j < b then c j else 0) - c j := fun j hj => by
    have hj := Finset.mem_range.mp hj
    have e1 : |sin (θ - α j)| = |sin (α j - t)| := by
      rw [hk, show t + k * π - α j = -(α j - t) + k * π by ring, sin_add_int_mul_pi, abs_mul, sin_neg, abs_neg]
      simp
    have h0 := hm 0 j (Nat.zero_le _) hj
    have h3 := h2 j hj
    rw [e1, hc j hj]
    split_ifs with h
    · have h4 : t ≤ α j := not_lt.mp fun h5 => absurd ((ha j hj).mpr h5) (by omega)
      have h5 := (hb j hj).mp h.2
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]; ring
    · have : sin (α j - t) ≤ 0 := by
        by_cases h6 : j < a
        · have := (ha j hj).mp h6
          exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [ht.2])
        · have h7 : t + π ≤ α j := not_lt.mp fun h5 => h ⟨by omega, (hb j hj).mpr h5⟩
          have := sin_nonneg_of_nonneg_of_le_pi (x := α j - t - π) (by linarith) (by linarith [ht.1])
          rw [sin_sub_pi] at this; linarith
      rw [abs_of_nonpos this]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hf : (Finset.range n).filter (fun j => a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have h0 : ∑ j ∈ Finset.range n, c j = 0 := by
    rw [Finset.range_eq_Ico, hsum 0 n (Nat.zero_le _), hcl]; simp
  rw [hf, h0, hsum a b hab, sub_zero]
  have h7 : ((z b - z a) * Complex.exp (-t * Complex.I)).im ≤ d := by
    refine (Complex.im_le_norm _).trans ?_
    rw [norm_mul, show (-(t : ℂ)) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hd b hbn a han
  linarith

lemma part1 (n : ℕ) (z : ℕ → ℂ) (d : ℝ) (hn : 1 ≤ n) (hz : IsConvexPolygon n z) (hd : DiamLe n z d) :
    perimeter n z ≤ 2 * n * sin (π / (2 * n)) * d := by
  obtain ⟨hcl, α, hm, h2, he⟩ := hz
  have hd0 : 0 ≤ d := by have := hd 0 (Nat.zero_le _) 0 (Nat.zero_le _); simpa using this
  let γ : Fin n → ℝ := fun j => toIcoMod pi_pos 0 (α j)
  have hγ : ∀ j, γ j ∈ Set.Ico 0 (0 + π) := fun j => toIcoMod_mem_Ico _ _ _
  let σ := Tuple.sort γ
  have hσ : Monotone (γ ∘ σ) := Tuple.monotone_sort γ
  have h0n : 0 < n := hn
  let s : ℕ → ℝ := fun i => if h : i < n then γ (σ ⟨i, h⟩) else γ (σ ⟨0, h0n⟩) + π
  have hs1 : ∀ i (h : i < n), s i = γ (σ ⟨i, h⟩) := fun i h => by simp [s, h]
  have hsn : s n = s 0 + π := by rw [hs1 0 h0n]; simp [s]
  have hsm : ∀ i j, i ≤ j → j ≤ n → s i ≤ s j := fun i j hij hj => by
    rcases hj.eq_or_lt with h | h
    · subst h
      rw [hsn]
      rcases hij.eq_or_lt with h' | h'
      · rw [h', hsn]
      · rw [hs1 i h', hs1 0 h0n]
        have a1 := (hγ (σ ⟨i, h'⟩)).2
        have a2 := (hγ (σ ⟨0, h0n⟩)).1
        linarith
    · rw [hs1 i (by omega), hs1 j h]
      exact hσ (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, h⟩ from hij)
  have hrep : ∀ j ∈ Finset.range n,
      ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - α j)| = 1 := fun j hj => by
    have hj := Finset.mem_range.mp hj
    let i₀ := σ.symm ⟨j, hj⟩
    rw [← telescope n s hsm hsn i₀ i₀.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : s i₀ = toIcoMod pi_pos 0 (α j) := by rw [hs1 i₀ i₀.2]; simp [i₀, γ]
    have h4 := toIcoMod_add_toIcoDiv_zsmul pi_pos 0 (α j)
    rw [zsmul_eq_mul, ← h3] at h4
    have h5 : (s i + s (i + 1)) / 2 - s i₀ = ((s i + s (i + 1)) / 2 - α j) + (toIcoDiv pi_pos 0 (α j)) * π := by
      linarith
    rw [h5, sin_add_int_mul_pi, abs_mul]
    simp
  have hw : ∀ i ∈ Finset.range n, 0 ≤ sin ((s (i + 1) - s i) / 2) := fun i hi => by
    have hi := Finset.mem_range.mp hi
    have a1 := hsm 0 i (Nat.zero_le _) (by omega)
    have a2 := hsm i (i + 1) (Nat.le_succ _) (by omega)
    have a3 := hsm (i + 1) n (by omega) le_rfl
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  calc perimeter n z = ∑ j ∈ Finset.range n, ‖z (j + 1) - z j‖ *
        ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) * |sin ((s i + s (i + 1)) / 2 - α j)| :=
        Finset.sum_congr rfl fun j hj => by rw [hrep j hj, mul_one]
    _ = ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) *
        ∑ j ∈ Finset.range n, ‖z (j + 1) - z j‖ * |sin ((s i + s (i + 1)) / 2 - α j)| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i ∈ Finset.range n, sin ((s (i + 1) - s i) / 2) * (2 * d) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (width hn hcl hm h2 he hd _) (hw i hi)
    _ ≤ (n * sin (π / (2 * n))) * (2 * d) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (jensen n hn s hsm hsn) (by linarith)
    _ = _ := by ring

/-- The difference of two points of the unit circle. -/
lemma chord (x y : ℝ) : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
    (2 * sin ((x - y) / 2) : ℝ) * Complex.exp (((x + y) / 2 + π / 2 : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, cos_add_pi_div_two, cos_sub_cos]; ring
  · rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, sin_add_pi_div_two, sin_sub_sin]

lemma chord_norm (x y : ℝ) : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ = 2 * |sin ((x - y) / 2)| := by
  rw [chord, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_mul]; simp

/-- Distances of vertices of the regular polygon with an odd number of sides. -/
lemma odd_bound (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (k : ℤ) : |sin (π * k / n)| ≤ cos (π / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let m : ℤ := n - 2 * k
  let r : ℤ := round ((m : ℝ) / (2 * n))
  have h1 : |sin (π * k / n)| = |cos (π * m / (2 * n) - r * π)| := by
    rw [cos_sub_int_mul_pi, abs_mul]
    have : π * m / (2 * n) = π / 2 - π * k / n := by simp only [m]; push_cast; field_simp
    rw [this, cos_pi_div_two_sub]; simp
  set x := π * m / (2 * n) - r * π with hx
  have hx' : x = π * ((m : ℝ) / (2 * n) - r) := by rw [hx]; ring
  have hr := abs_sub_round ((m : ℝ) / (2 * n))
  have h2 : |x| ≤ π / 2 := by
    rw [hx', abs_mul, abs_of_pos pi_pos]
    have := mul_le_mul_of_nonneg_left hr pi_pos.le
    linarith
  have h3 : π / (2 * n) ≤ |x| := by
    have h4 : x = π / (2 * n) * ((m - 2 * n * r : ℤ) : ℝ) := by rw [hx]; push_cast; field_simp
    have h5 : (1 : ℤ) ≤ |m - 2 * n * r| := by
      refine Int.one_le_abs fun h0 => ?_
      obtain ⟨q, hq⟩ := ho
      have : (n : ℤ) = 2 * q + 1 := by exact_mod_cast hq
      have h6 : (n : ℤ) - 2 * k - 2 * n * r = 0 := h0
      have h7 : (n : ℤ) = 2 * (k + n * r) := by linarith
      omega
    have h6 : (1 : ℝ) ≤ |((m - 2 * n * r : ℤ) : ℝ)| := by exact_mod_cast h5
    have h7 : 0 < π / (2 * n) := by positivity
    rw [h4, abs_mul, abs_of_pos h7]
    nlinarith
  rw [h1, ← cos_abs x, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg x, pi_pos], h2⟩)]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) h3

end ReinhardtProof

open Real ReinhardtProof OMA.S_arxiv_2202_09920_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920_c2.main := by
  refine ⟨part1, fun n hn ho => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  intro z d
  have hpn : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hn0]; nlinarith [pi_pos])
  have hside : ∀ j : ℕ, (2 * π * (j + 1 : ℕ) / n - 2 * π * j / n) / 2 = π / n := fun j => by push_cast; field_simp; ring
  have hnorm : ∀ j : ℕ, ‖z (j + 1) - z j‖ = 2 * sin (π / n) := fun j => by
    simp only [z]; rw [chord_norm, hside, abs_of_pos hpn]
  refine ⟨⟨?_, fun j => 2 * π * j / n + (π / n + π / 2), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [z]
    rw [show (2 * π * n / n : ℝ) = 2 * π by field_simp]
    simp [Complex.exp_two_pi_mul_I]
  · intro i j hij _
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    have h1 : 2 * π * i / n ≤ 2 * π * j / n := by gcongr
    show 2 * π * i / n + (π / n + π / 2) ≤ 2 * π * j / n + (π / n + π / 2)
    linarith
  · intro j hj
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    have h2 : 2 * π * j / n ≤ 2 * π := by rw [div_le_iff₀ hn0]; gcongr
    simp only [Nat.cast_zero, mul_zero, zero_div]; linarith
  · intro j _
    rw [hnorm]
    simp only [z]
    rw [chord, hside]
    congr 3
    push_cast; field_simp; ring
  · intro i _ j _
    simp only [z, d]
    rw [chord_norm]
    have h1 := odd_bound n hn ho ((i : ℤ) - j)
    have h2 : (2 * π * i / n - 2 * π * j / n) / 2 = π * ((i : ℤ) - j : ℤ) / n := by push_cast; field_simp
    rw [h2]; linarith
  · have h0 : 0 < π / (2 * n) := by positivity
    have : 0 < cos (π / (2 * n)) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],
      by rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [pi_pos]⟩
    simp only [d]; linarith
  · simp only [perimeter, hnorm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, d]
    rw [show π / n = 2 * (π / (2 * n)) by field_simp, sin_two_mul]; ring
