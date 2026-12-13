import OMAStatements.S_mo_464723
import Mathlib
-- Credit: @pankajarm

namespace OMA.X464

open OMA.S_mo_464723

/-! Part 1 -/

theorem det_add_smul (v w u : Fin 2 → ℤ) (k : ℤ) :
    det2 v (w + k • u) = det2 v w + k * det2 v u := by
  simp [det2]; ring

theorem det_neg (v w : Fin 2 → ℤ) : det2 v (-w) = -det2 v w := by
  simp [det2]; ring

theorem det_sub (v w u : Fin 2 → ℤ) : det2 v (w - u) = det2 v w - det2 v u := by
  simp [det2]; ring

theorem det_add (v w u : Fin 2 → ℤ) : det2 v (w + u) = det2 v w + det2 v u := by
  simp [det2]; ring

theorem det_self (v : Fin 2 → ℤ) : det2 v v = 0 := by
  simp [det2]; ring

theorem eq_smul_of_det_zero (v u : Fin 2 → ℤ) (hv : IsPrimitive v) (h : det2 v u = 0) :
    ∃ k : ℤ, u = k • v := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨a * u 0 + b * u 1, ?_⟩
  unfold det2 at h
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    linear_combination (-u 0) * hab - b * h
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    linear_combination (-u 1) * hab + a * h

theorem exists_assoc (v : Fin 2 → ℤ) (hv : IsPrimitive v) : ∃ w₀, IsAssociated v w₀ := by
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨![-b, a], ?_⟩
  unfold IsAssociated det2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [show v 0 * a - v 1 * -b = 1 by linear_combination hab]
  simp

theorem assoc_prim (v w : Fin 2 → ℤ) (h : IsAssociated v w) : IsPrimitive w := by
  unfold IsAssociated det2 at h
  unfold IsPrimitive
  rcases abs_eq (zero_le_one' ℤ) |>.1 h with h1 | h1
  · exact ⟨-v 1, v 0, by linear_combination h1⟩
  · exact ⟨v 1, -v 0, by linear_combination -h1⟩

theorem assoc_iff (v w₀ w : Fin 2 → ℤ) (hv : IsPrimitive v) (h₀ : IsAssociated v w₀) :
    IsAssociated v w ↔ ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v := by
  unfold IsAssociated at *
  constructor
  · intro h
    have : |det2 v w| = |det2 v w₀| := by rw [h, h₀]
    rcases abs_eq_abs.1 this with h1 | h1
    · obtain ⟨k, hk⟩ := eq_smul_of_det_zero v (w - w₀) hv (by rw [det_sub, h1, sub_self])
      exact ⟨k, Or.inl (by rw [← hk]; abel)⟩
    · obtain ⟨k, hk⟩ := eq_smul_of_det_zero v (w + w₀) hv (by rw [det_add, h1, neg_add_cancel])
      exact ⟨k, Or.inr (by rw [← hk]; abel)⟩
  · rintro ⟨k, hk | hk⟩
    · rw [hk, det_add_smul, det_self, mul_zero, add_zero, h₀]
    · rw [hk, det_add_smul, det_self, mul_zero, add_zero, det_neg, abs_neg, h₀]

/-! Part 2 -/

theorem toR2_add_smul (w v : Fin 2 → ℤ) (k : ℤ) :
    toR2 (w + k • v) = toR2 w + (k : ℝ) • toR2 v := by
  ext i; simp [toR2]

theorem toR2_neg (w : Fin 2 → ℤ) : toR2 (-w) = -toR2 w := by
  ext i; simp [toR2]

theorem toR2_sub (w v : Fin 2 → ℤ) : toR2 (w - v) = toR2 w - toR2 v := by
  ext i; simp [toR2]

theorem toR2_add (w v : Fin 2 → ℤ) : toR2 (w + v) = toR2 w + toR2 v := by
  ext i; simp [toR2]

theorem seminorm_lower (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (t : ℝ) :
    |t| * N b - N a ≤ N (a + t • b) := by
  have h1 : N (t • b) ≤ N (a + t • b) + N a := by
    have := map_sub_le_add N (a + t • b) a
    simpa using this
  rw [map_smul_eq_mul, Real.norm_eq_abs] at h1
  linarith

theorem seminorm_lip (N : Seminorm ℝ (Fin 2 → ℝ)) (a b : Fin 2 → ℝ) (t s : ℝ) :
    N (a + t • b) ≤ N (a + s • b) + |t - s| * N b := by
  have := map_add_le_add N (a + s • b) ((t - s) • b)
  rw [map_smul_eq_mul, Real.norm_eq_abs] at this
  have e : a + s • b + (t - s) • b = a + t • b := by rw [sub_smul]; abel
  rw [e] at this
  exact this

theorem prim_ne_zero (v : Fin 2 → ℤ) (hv : IsPrimitive v) : toR2 v ≠ 0 := by
  intro h
  have h0 : v 0 = 0 := by
    have := congrFun h 0; simp [toR2] at this; exact this
  have h1 : v 1 = 0 := by
    have := congrFun h 1; simp [toR2] at this; exact this
  unfold IsPrimitive at hv
  rw [h0, h1] at hv
  exact not_isCoprime_zero_zero hv

theorem part2 (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ u, N u = 0 → u = 0)
    (v : Fin 2 → ℤ) (hv : IsPrimitive v) :
    ∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀ ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ + v)) ∧
      N (toR2 w₀) ≤ N (toR2 (w₀ - v)) ∧
      ∃ h : ℝ,
        (∀ w : Fin 2 → ℤ, IsAssociated v w →
          ∀ t : ℝ, h ≤ N (toR2 w + t • toR2 v)) ∧
        (∃ t₀ : ℝ, N (toR2 w₀ + t₀ • toR2 v) = h) ∧
        h ≤ N (toR2 w₀) ∧
        N (toR2 w₀) ≤ h + N (toR2 v) / 2 := by
  have hnv : 0 < N (toR2 v) := by
    rcases (apply_nonneg N (toR2 v)).lt_or_eq with h | h
    · exact h
    · exact absurd (hN _ h.symm) (prim_ne_zero v hv)
  set nv := N (toR2 v) with hnv_def
  obtain ⟨w₁, hw₁⟩ := exists_assoc v hv
  -- minimize over the coset w₁ + ℤ v
  set f : ℤ → ℝ := fun k => N (toR2 w₁ + (k : ℝ) • toR2 v) with hf
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * N (toR2 w₁) / nv)
  obtain ⟨k₀, -, hk₀⟩ := (Finset.Icc (-(M : ℤ)) M).exists_min_image f
    ⟨0, by simp⟩
  have hfmin : ∀ k : ℤ, f k₀ ≤ f k := by
    intro k
    by_cases hk : k ∈ Finset.Icc (-(M : ℤ)) M
    · exact hk₀ k hk
    · have h0 := hk₀ 0 (by simp)
      have hf0 : f 0 = N (toR2 w₁) := by simp [hf]
      have hkM : (M : ℝ) < |(k : ℝ)| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with hk | hk
        · rw [abs_of_neg (by exact_mod_cast (show k < 0 by omega))]
          have : (k : ℝ) < -(M : ℝ) := by exact_mod_cast hk
          linarith
        · rw [abs_of_pos (by exact_mod_cast (show 0 < k by omega))]
          exact_mod_cast hk
      have hlow := seminorm_lower N (toR2 w₁) (toR2 v) (k : ℝ)
      have h2 : 2 * N (toR2 w₁) < |(k : ℝ)| * nv := by
        rw [div_lt_iff₀ hnv] at hM
        nlinarith
      have : f 0 ≤ f k := by
        rw [hf0]; show N (toR2 w₁) ≤ N (toR2 w₁ + (k : ℝ) • toR2 v); linarith
      linarith
  set w₀ := w₁ + k₀ • v with hw₀
  have hw₀a : IsAssociated v w₀ := (assoc_iff v w₁ w₀ hv hw₁).2 ⟨k₀, Or.inl rfl⟩
  have hNw₀ : N (toR2 w₀) = f k₀ := by rw [hw₀, toR2_add_smul]
  have hglob : ∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w) := by
    intro w hw
    obtain ⟨k, hk | hk⟩ := (assoc_iff v w₁ w hv hw₁).1 hw
    · rw [hNw₀, hk, toR2_add_smul]; exact hfmin k
    · rw [hNw₀, hk, toR2_add_smul, toR2_neg]
      have e : -toR2 w₁ + (k : ℝ) • toR2 v = -(toR2 w₁ + ((-k : ℤ) : ℝ) • toR2 v) := by
        push_cast; rw [neg_smul]; abel
      rw [e, map_neg_eq_map]
      exact hfmin (-k)
  refine ⟨w₀, hw₀a, hglob, ?_, ?_, ?_⟩
  · apply hglob
    exact (assoc_iff v w₀ _ hv hw₀a).2 ⟨1, Or.inl (by simp)⟩
  · apply hglob
    exact (assoc_iff v w₀ _ hv hw₀a).2 ⟨-1, Or.inl (by simp [sub_eq_add_neg])⟩
  -- real minimization
  set g : ℝ → ℝ := fun t => N (toR2 w₀ + t • toR2 v) with hg
  have hgcont : Continuous g := by
    apply LipschitzWith.continuous (K := Real.toNNReal nv)
    apply LipschitzWith.of_dist_le'
    intro t s
    rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    have h1 := seminorm_lip N (toR2 w₀) (toR2 v) t s
    have h2 := seminorm_lip N (toR2 w₀) (toR2 v) s t
    rw [abs_sub_comm] at h2
    constructor
    · show g t - g s ≤ nv * |t - s|; simp only [hg]; linarith
    · show g s - g t ≤ nv * |t - s|; simp only [hg]; linarith
  set T := 2 * N (toR2 w₀) / nv with hT
  have hT0 : 0 ≤ T := div_nonneg (by linarith [apply_nonneg N (toR2 w₀)]) hnv.le
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (-T) T)
    ⟨0, by simp [hT0]⟩ hgcont.continuousOn
  have hg0 : g 0 = N (toR2 w₀) := by simp [hg]
  have hgmin : ∀ t, g t₀ ≤ g t := by
    intro t
    by_cases ht : t ∈ Set.Icc (-T) T
    · exact ht₀ ht
    · have h0 : g t₀ ≤ g 0 := ht₀ (by simp [hT0])
      have hTt : T < |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact ht
      have hlow := seminorm_lower N (toR2 w₀) (toR2 v) t
      have h2 : 2 * N (toR2 w₀) < |t| * nv := by
        rw [hT, div_lt_iff₀ hnv] at hTt
        linarith
      have : g 0 ≤ g t := by
        rw [hg0]; show N (toR2 w₀) ≤ N (toR2 w₀ + t • toR2 v); linarith
      linarith
  refine ⟨g t₀, ?_, ⟨t₀, rfl⟩, ?_, ?_⟩
  · intro w hw t
    obtain ⟨k, hk | hk⟩ := (assoc_iff v w₀ w hv hw₀a).1 hw
    · rw [hk, toR2_add_smul]
      have e : toR2 w₀ + (k : ℝ) • toR2 v + t • toR2 v = toR2 w₀ + ((k : ℝ) + t) • toR2 v := by
        rw [add_smul]; abel
      rw [e]; exact hgmin _
    · rw [hk, toR2_add_smul, toR2_neg]
      have e : -toR2 w₀ + (k : ℝ) • toR2 v + t • toR2 v =
          -(toR2 w₀ + (-((k : ℝ) + t)) • toR2 v) := by
        rw [neg_smul, add_smul]; abel
      rw [e, map_neg_eq_map]; exact hgmin _
  · rw [← hg0]; exact hgmin 0
  · set k := round t₀
    have hk := abs_sub_round t₀
    have h1 : N (toR2 w₀) ≤ N (toR2 (w₀ + k • v)) :=
      hglob _ ((assoc_iff v w₀ _ hv hw₀a).2 ⟨k, Or.inl rfl⟩)
    rw [toR2_add_smul w₀ v k] at h1
    have h2 := seminorm_lip N (toR2 w₀) (toR2 v) (k : ℝ) t₀
    rw [abs_sub_comm, ← hnv_def] at h2
    have h3 : |t₀ - (k : ℝ)| * nv ≤ 1 / 2 * nv := mul_le_mul_of_nonneg_right hk hnv.le
    show N (toR2 w₀) ≤ g t₀ + nv / 2
    simp only [hg]
    linarith

/-! Part 3 -/

theorem markov_a (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y) := by
  refine ⟨?_, by linear_combination h⟩
  set y' := x * z - y with hy'
  have hyy : y * y' = x ^ 2 + z ^ 2 := by rw [hy']; linear_combination (-1 : ℝ) * h
  have hpos : 0 < y' := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg x, sq_nonneg z]
  by_contra hle
  push Not at hle
  have e : y' * (x * z - y') = x ^ 2 + z ^ 2 := by
    have : y = x * z - y' := by rw [hy']; ring
    rw [← hyy, this]; ring
  nlinarith [sq_nonneg (x - z), mul_pos hpos hpos, mul_pos (by linarith : (0:ℝ) < x) (by linarith : (0:ℝ) < z)]

theorem disc (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    4 * (x ^ 2 + y ^ 2) ≤ x ^ 2 * y ^ 2 := by
  nlinarith [sq_nonneg (2 * z - x * y)]

theorem part3 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
    (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) ∧
      1 / x ^ 2 + 1 / y ^ 2 ≤ 1 / 4 ∧
      ∀ l l' : ℝ, 0 < l → 0 < l' →
        x = 2 * Real.cosh (l / 2) → y = 2 * Real.cosh (l' / 2) →
        1 ≤ Real.sinh (l / 2) * Real.sinh (l' / 2) := by
  refine ⟨markov_a x y z hx hy hz h, ?_, ?_, ?_⟩
  · have := markov_a x z y hx hz hy (by linear_combination h)
    exact ⟨this.1, by linear_combination this.2⟩
  · have hd := disc x y z h
    have hx2 : 0 < x ^ 2 := by positivity
    have hy2 : 0 < y ^ 2 := by positivity
    rw [div_add_div _ _ hx2.ne' hy2.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · intro l l' hl hl' hxl hyl
    have hd := disc x y z h
    have s1 : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
    have s2 : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
    have c1 := Real.cosh_sq (l / 2)
    have c2 := Real.cosh_sq (l' / 2)
    have ex : x ^ 2 = 4 * (Real.sinh (l / 2) ^ 2 + 1) := by rw [hxl, mul_pow, c1]; norm_num
    have ey : y ^ 2 = 4 * (Real.sinh (l' / 2) ^ 2 + 1) := by rw [hyl, mul_pow, c2]; norm_num
    rw [ex, ey] at hd
    have hp : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by nlinarith
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos s1 s2]

/-! Part 4 -/

theorem step_prev (x : ℝ) (p : ℝ × ℝ) : vietaStep x (vietaPrev x p) = p := by
  simp [vietaStep, vietaPrev]

theorem prev_step (x : ℝ) (p : ℝ × ℝ) : vietaPrev x (vietaStep x p) = p := by
  simp [vietaStep, vietaPrev]

theorem orbit_succ (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
  rcases n with k | k
  · show vietaOrbit x y z (Int.ofNat (k + 1)) = _
    simp only [vietaOrbit]
    rw [Function.iterate_succ_apply']
  · rcases k with _ | k
    · show vietaOrbit x y z (Int.ofNat 0) = vietaStep x (vietaOrbit x y z (Int.negSucc 0))
      simp only [vietaOrbit, Function.iterate_zero, id, zero_add, Function.iterate_one]
      rw [step_prev]
    · show vietaOrbit x y z (Int.negSucc k) = vietaStep x (vietaOrbit x y z (Int.negSucc (k + 1)))
      simp only [vietaOrbit]
      rw [Function.iterate_succ_apply' (vietaPrev x) (k + 1), step_prev]

theorem orbit_pred (x y z : ℝ) (n : ℤ) :
    vietaOrbit x y z (n - 1) = vietaPrev x (vietaOrbit x y z n) := by
  have := orbit_succ x y z (n - 1)
  rw [sub_add_cancel] at this
  rw [this, prev_step]

def Inv (x : ℝ) (p : ℝ × ℝ) : Prop :=
  2 < p.1 ∧ 2 < p.2 ∧ x ^ 2 + p.1 ^ 2 + p.2 ^ 2 = x * p.1 * p.2

theorem inv_step (x : ℝ) (hx : 2 < x) (p : ℝ × ℝ) (h : Inv x p) : Inv x (vietaStep x p) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := (part3 x p.1 p.2 hx h1 h2 h3).1
  exact ⟨h2, this.1, this.2⟩

theorem inv_prev (x : ℝ) (hx : 2 < x) (p : ℝ × ℝ) (h : Inv x p) : Inv x (vietaPrev x p) := by
  obtain ⟨h1, h2, h3⟩ := h
  have := (part3 x p.1 p.2 hx h1 h2 h3).2.1
  exact ⟨this.1, h1, this.2⟩

theorem inv_all (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) (n : ℤ) : Inv x (vietaOrbit x y z n) := by
  induction n using Int.induction_on with
  | zero => exact ⟨hy, hz, h⟩
  | succ k ih => rw [orbit_succ]; exact inv_step x hx _ ih
  | pred k ih => rw [orbit_pred]; exact inv_prev x hx _ ih

theorem part4 (x y z : ℝ) (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z) :
      (∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2) ∧
      (∃ n₀ : ℤ, ∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1) ∧
      (∀ n₀ : ℤ,
        ((vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ + 1)).1 ∧
         (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z (n₀ - 1)).1) ↔
        (∀ n : ℤ, (vietaOrbit x y z n₀).1 ≤ (vietaOrbit x y z n).1)) := by
  set a : ℤ → ℝ := fun n => (vietaOrbit x y z n).1 with ha
  have hinv := inv_all x y z hx hy hz h
  have hrec : ∀ n, a (n + 2) = x * a (n + 1) - a n := by
    intro n
    simp only [ha]
    rw [show n + 2 = n + 1 + 1 by ring, orbit_succ, orbit_succ]
    simp [vietaStep]
  have hpos : ∀ n, 2 < a n := fun n => (hinv n).1
  set d : ℤ → ℝ := fun n => a (n + 1) - a n with hd
  set c := 2 * (x - 2) with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hdstep : ∀ n, d n + c ≤ d (n + 1) := by
    intro n
    simp only [hd]
    rw [show n + 1 + 1 = n + 2 by ring, hrec]
    have := hpos (n + 1)
    nlinarith
  have hdmono : Monotone d := monotone_int_of_le_succ fun n => by linarith [hdstep n]
  have hdup : ∀ k : ℕ, d 0 + c * k ≤ d k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hdstep k
      push_cast
      linarith
  have hddown : ∀ k : ℕ, d (-(k : ℤ)) ≤ d 0 - c * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hdstep (-((k + 1 : ℕ) : ℤ))
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at this
      push_cast at this ⊢
      linarith
  have hlocal : ∀ n₀ : ℤ, (a n₀ ≤ a (n₀ + 1) ∧ a n₀ ≤ a (n₀ - 1)) → ∀ n, a n₀ ≤ a n := by
    rintro n₀ ⟨h1, h2⟩
    have hd0 : 0 ≤ d n₀ := by simp only [hd]; linarith
    have hd1 : d (n₀ - 1) ≤ 0 := by simp only [hd]; rw [sub_add_cancel]; linarith
    have up : ∀ k : ℕ, a n₀ ≤ a (n₀ + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hdmono (show n₀ ≤ n₀ + k by omega)
        have e : a (n₀ + ((k + 1 : ℕ) : ℤ)) = a (n₀ + k) + d (n₀ + k) := by
          simp only [hd]; push_cast; rw [add_assoc]; ring
        rw [e]; linarith
    have down : ∀ k : ℕ, a n₀ ≤ a (n₀ - k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hdmono (show n₀ - k - 1 ≤ n₀ - 1 by omega)
        have e : a (n₀ - ((k + 1 : ℕ) : ℤ)) = a (n₀ - k) - d (n₀ - k - 1) := by
          simp only [hd]; push_cast; rw [sub_add_cancel]; ring_nf
        rw [e]; linarith
    intro n
    rcases le_total n₀ n with hn | hn
    · have := up (n - n₀).toNat
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    · have := down (n₀ - n).toNat
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this
  refine ⟨fun n => hinv n, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_ge (-d 0 / c)
    obtain ⟨K', hK'⟩ := exists_nat_gt (d 0 / c)
    have hex : ∃ n : ℤ, 0 ≤ d n := by
      refine ⟨K, ?_⟩
      have := hdup K
      rw [div_le_iff₀ hc0] at hK
      linarith
    have hbdd : ∃ b : ℤ, ∀ n : ℤ, 0 ≤ d n → b ≤ n := by
      refine ⟨-(K' : ℤ), fun n hn => ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 := hdmono hlt.le
      have h2 := hddown K'
      rw [div_lt_iff₀ hc0] at hK'
      linarith [mul_comm c (K' : ℝ)]
    obtain ⟨n₀, hn₀, hleast⟩ := Int.exists_least_of_bdd hbdd hex
    refine ⟨n₀, hlocal n₀ ⟨?_, ?_⟩⟩
    · simp only [hd] at hn₀; linarith
    · have : ¬ 0 ≤ d (n₀ - 1) := fun hh => by have := hleast _ hh; omega
      simp only [hd, sub_add_cancel] at this
      linarith
  · intro n₀
    exact ⟨hlocal n₀, fun hh => ⟨hh _, hh _⟩⟩

end OMA.X464

open OMA.S_mo_464723 OMA.X464 in
theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨exists_assoc v hv, assoc_prim v, fun w₀ w h₀ => assoc_iff v w₀ w hv h₀⟩
  · intro N hN v hv
    exact part2 N hN v hv
  · intro x y z hx hy hz h
    exact part3 x y z hx hy hz h
  · intro x y z hx hy hz h
    exact part4 x y z hx hy hz h
