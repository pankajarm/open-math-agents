import OMAStatements.S_mo_384599_c2
import Mathlib

namespace P384599
open OMA.S_mo_384599_c2 Set intervalIntegral

section
variable {N : ℕ} {x : ℕ → ℝ}

lemma mono (h : IsMesh N x) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2.2 j (by omega)).le

lemma node_mem (h : IsMesh N x) {i : ℕ} (hi : i ≤ N) : x i ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1 ▸ mono h (Nat.zero_le i) hi, h.2.1 ▸ mono h hi le_rfl⟩

lemma cell (h : IsMesh N x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k < N, t ∈ Icc (x k) (x (k + 1)) := by
  have key : ∀ m ≤ N, t ≤ x m → 0 < m → ∃ k < m, t ∈ Icc (x k) (x (k + 1)) := by
    intro m
    induction m with
    | zero => intro _ _ h0; omega
    | succ m ih =>
      intro hm htm _
      rcases le_total (x m) t with h1 | h1
      · exact ⟨m, by omega, h1, htm⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; exact ⟨0, by omega, by rw [h.1]; exact ht.1, htm⟩
        · obtain ⟨k, hk, hk'⟩ := ih (by omega) h1 h0
          exact ⟨k, by omega, hk'⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have := h.1; have := h.2.1; subst h0; linarith
    · exact h0
  exact key N le_rfl (h.2.1 ▸ ht.2) hN

/-- increment over a cell -/
def D (x : ℕ → ℝ) (u : ℝ → ℝ) (i : ℕ) : ℝ := u (x (i + 1)) - u (x i)

lemma aff {u : ℝ → ℝ} (h : IsMesh N x) (hu : IsTrial N x u) {i : ℕ} (hi : i < N) :
    ∃ a b : ℝ, (∀ t ∈ Icc (x i) (x (i + 1)), u t = a * t + b) ∧
      D x u i = a * (x (i + 1) - x i) := by
  obtain ⟨a, b, hab⟩ := hu.2 i hi
  have := h.2.2 i hi
  exact ⟨a, b, hab, by rw [D, hab _ ⟨this.le, le_rfl⟩, hab _ ⟨le_rfl, this.le⟩]; ring⟩

lemma deriv_cell {u : ℝ → ℝ} {p q a b : ℝ} (h : ∀ t ∈ Icc p q, u t = a * t + b) :
    ∀ t ∈ Ioo p q, deriv u t = a := by
  intro t ht
  have e : u =ᶠ[nhds t] fun t => a * t + b := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using h s ⟨hs.1.le, hs.2.le⟩
  rw [e.deriv_eq]
  simpa using (((hasDerivAt_id t).const_mul a).add_const b).deriv

lemma energy {u v : ℝ → ℝ} (h : IsMesh N x) (hu : IsTrial N x u) (hv : IsTrial N x v) :
    ∫ t in (0 : ℝ)..1, deriv u t * deriv v t =
      ∑ i ∈ Finset.range N, D x u i * D x v i / (x (i + 1) - x i) := by
  have c : ∀ i < N, IntervalIntegrable (fun t => deriv u t * deriv v t) MeasureTheory.volume
      (x i) (x (i + 1)) ∧ ∫ t in (x i)..(x (i + 1)), deriv u t * deriv v t =
        D x u i * D x v i / (x (i + 1) - x i) := by
    intro i hi
    obtain ⟨a, b, h1, h2⟩ := aff h hu hi
    obtain ⟨c, d, h3, h4⟩ := aff h hv hi
    have hl := h.2.2 i hi
    have e : EqOn (fun t => deriv u t * deriv v t) (fun _ => a * c) (Ioo (x i) (x (i + 1))) :=
      fun t ht => by simp only [deriv_cell h1 t ht, deriv_cell h3 t ht]
    constructor
    · refine (intervalIntegrable_const (c := a * c)).congr_uIoo ?_
      rw [uIoo_of_le hl.le]; exact e.symm
    · rw [integral_congr_Ioo_of_le hl.le e, h2, h4, integral_const, smul_eq_mul]
      have : x (i + 1) - x i ≠ 0 := by linarith
      field_simp
  rw [← h.1, ← h.2.1, ← sum_integral_adjacent_intervals fun i hi => (c i hi).1]
  exact Finset.sum_congr rfl fun i hi => (c i (Finset.mem_range.1 hi)).2

end

section
variable (f : ℝ → ℝ) (g : ℝ)

noncomputable def q (s : ℝ) : ℝ := g + ∫ r in s..1, f r
noncomputable def w (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, q f g s

variable {f}
lemma q_deriv (hf : Continuous f) (t : ℝ) : HasDerivAt (q f g) (-f t) t :=
  (integral_hasDerivAt_left (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add g

lemma q_cont (hf : Continuous f) : Continuous (q f g) :=
  continuous_iff_continuousAt.2 fun t => (q_deriv g hf t).continuousAt

lemma w_deriv (hf : Continuous f) (t : ℝ) : HasDerivAt (w f g) (q f g t) t :=
  integral_hasDerivAt_right ((q_cont g hf).intervalIntegrable _ _)
    ((q_cont g hf).stronglyMeasurableAtFilter _ _) (q_cont g hf).continuousAt

lemma load (hf : Continuous f) {N : ℕ} {x : ℕ → ℝ} {v : ℝ → ℝ} (h : IsMesh N x)
    (hv : IsTrial N x v) : (∫ t in (0 : ℝ)..1, f t * v t) + g * v 1 =
      ∑ i ∈ Finset.range N, D x (w f g) i * D x v i / (x (i + 1) - x i) := by
  have c : ∀ i < N, IntervalIntegrable (fun t => f t * v t) MeasureTheory.volume
      (x i) (x (i + 1)) ∧ ∫ t in (x i)..(x (i + 1)), f t * v t =
        D x (w f g) i * D x v i / (x (i + 1) - x i) -
          (q f g (x (i + 1)) * v (x (i + 1)) - q f g (x i) * v (x i)) := by
    intro i hi
    obtain ⟨c, d, h3, h4⟩ := aff h hv hi
    have hl := h.2.2 i hi
    have e : EqOn (fun t => f t * v t) (fun t => f t * (c * t + d)) (Ioo (x i) (x (i + 1))) :=
      fun t ht => by simp only [h3 t ⟨ht.1.le, ht.2.le⟩]
    constructor
    · refine ((show Continuous fun t => f t * (c * t + d) by fun_prop).intervalIntegrable _ _).congr_uIoo ?_
      rw [uIoo_of_le hl.le]; exact e.symm
    · rw [integral_congr_Ioo_of_le hl.le e, h4, h3 _ ⟨hl.le, le_rfl⟩, h3 _ ⟨le_rfl, hl.le⟩]
      have p := integral_mul_deriv_eq_deriv_mul (a := x i) (b := x (i + 1))
        (u := q f g) (v := fun t => c * t + d) (u' := fun t => -f t) (v' := fun _ => c)
        (fun t _ => q_deriv g hf t)
        (fun t _ => by simpa using ((hasDerivAt_id t).const_mul c).add_const d)
        (hf.neg.intervalIntegrable _ _) (by simp)
      have p2 : ∫ t in (x i)..(x (i + 1)), q f g t = D x (w f g) i :=
        integral_eq_sub_of_hasDerivAt (fun t _ => w_deriv g hf t)
          ((q_cont g hf).intervalIntegrable _ _)
      rw [integral_mul_const, p2] at p
      simp only [neg_mul, intervalIntegral.integral_neg] at p
      have : x (i + 1) - x i ≠ 0 := by linarith
      rw [show D x (w f g) i * (c * (x (i + 1) - x i)) / (x (i + 1) - x i) = D x (w f g) i * c by
        field_simp]
      linarith
  have s := sum_integral_adjacent_intervals fun i hi => (c i hi).1
  rw [h.1, h.2.1] at s
  rw [← s, Finset.sum_congr rfl fun i hi => (c i (Finset.mem_range.1 hi)).2,
    Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => q f g (x i) * v (x i)), h.1, h.2.1, hv.1]
  simp [q]

end

section
variable {N : ℕ} {x : ℕ → ℝ}

/-- the piecewise affine interpolant of `w` -/
noncomputable def J (N : ℕ) (x : ℕ → ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, D x w i / (x (i + 1) - x i) * min (max (t - x i) 0) (x (i + 1) - x i)

lemma J_cell (h : IsMesh N x) (w : ℝ → ℝ) {k : ℕ} (hk : k < N) {t : ℝ}
    (ht : t ∈ Icc (x k) (x (k + 1))) :
    J N x w t = w (x k) - w (x 0) + D x w k / (x (k + 1) - x k) * (t - x k) := by
  have e : ∀ i ∈ Finset.range N, D x w i / (x (i + 1) - x i) *
      min (max (t - x i) 0) (x (i + 1) - x i) =
      (if i < k then w (x (i + 1)) - w (x i) else 0) +
      if i = k then D x w k / (x (k + 1) - x k) * (t - x k) else 0 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have hl := h.2.2 i hi
    rcases lt_trichotomy i k with h1 | h1 | h1
    · have := mono h (show i + 1 ≤ k from h1) hk.le
      have := ht.1
      rw [if_pos h1, if_neg h1.ne, max_eq_left (by linarith), min_eq_right (by linarith), D]
      have : x (i + 1) - x i ≠ 0 := by linarith
      field_simp; ring
    · subst h1
      rw [if_neg (lt_irrefl _), if_pos rfl, max_eq_left (by linarith [ht.1]),
        min_eq_left (by linarith [ht.2]), zero_add]
    · have := mono h (show k + 1 ≤ i from h1) hi.le
      have := ht.2
      rw [if_neg (by omega), if_neg (by omega), max_eq_right (by linarith),
        min_eq_left (by linarith)]
      simp
  rw [J, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range N),
    if_pos (Finset.mem_range.2 hk), ← Finset.sum_filter]
  have : (Finset.range N).filter (· < k) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_range_sub (fun i => w (x i))]

lemma J_trial (h : IsMesh N x) (w : ℝ → ℝ) : IsTrial N x (J N x w) := by
  constructor
  · obtain ⟨k, hk, hk'⟩ := cell h (t := 0) (by simp)
    apply Finset.sum_eq_zero
    intro i hi
    have hi := Finset.mem_range.1 hi
    have := (node_mem h hi.le).1
    rw [max_eq_right (by linarith), min_eq_left (by linarith [h.2.2 i hi]), mul_zero]
  · intro i hi
    refine ⟨D x w i / (x (i + 1) - x i),
      w (x i) - w (x 0) - D x w i / (x (i + 1) - x i) * x i, fun t ht => ?_⟩
    rw [J_cell h w hi ht]; ring

lemma J_D (h : IsMesh N x) (w : ℝ → ℝ) {i : ℕ} (hi : i < N) : D x (J N x w) i = D x w i := by
  have hl := h.2.2 i hi
  rw [D, J_cell h w hi ⟨hl.le, le_rfl⟩, J_cell h w hi ⟨le_rfl, hl.le⟩]
  have : x (i + 1) - x i ≠ 0 := by linarith
  field_simp; ring

lemma J_sol {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) (h : IsMesh N x) :
    IsWeakSol N x f g (J N x (w f g)) := by
  refine ⟨J_trial h _, fun v hv => ?_⟩
  rw [energy h (J_trial h _) hv, load g hf h hv]
  exact Finset.sum_congr rfl fun i hi => by rw [J_D h _ (Finset.mem_range.1 hi)]

lemma sol_D {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) (h : IsMesh N x) {u : ℝ → ℝ}
    (hu : IsWeakSol N x f g u) : ∀ i < N, D x u i = D x (w f g) i := by
  have ht : IsTrial N x (fun t => u t - J N x (w f g) t) := by
    refine ⟨by simp [hu.1.1, (J_trial h _).1], fun i hi => ?_⟩
    obtain ⟨a, b, h1⟩ := hu.1.2 i hi
    obtain ⟨c, d, h2⟩ := (J_trial h (w f g)).2 i hi
    exact ⟨a - c, b - d, fun t ht => by simp only [h1 t ht, h2 t ht]; ring⟩
  have e := hu.2 _ ht
  rw [energy h hu.1 ht, load g hf h ht, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  have e' : ∑ i ∈ Finset.range N, (D x u i - D x (w f g) i) ^ 2 / (x (i + 1) - x i) = 0 := by
    rw [← e]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := J_D h (w f g) (Finset.mem_range.1 hi)
    have e3 : D x (fun t => u t - J N x (w f g) t) i = D x u i - D x (w f g) i := by
      rw [← this]; simp only [D]; ring
    rw [e3]; ring
  intro i hi
  have hl : ∀ j ∈ Finset.range N, 0 < x (j + 1) - x j := fun j hj => by
    linarith [h.2.2 j (Finset.mem_range.1 hj)]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    div_nonneg (sq_nonneg _) (hl j hj).le).1 e' i (Finset.mem_range.2 hi)
  rcases div_eq_zero_iff.1 this with h0 | h0
  · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h0)
  · exact absurd h0 (hl i (Finset.mem_range.2 hi)).ne'

lemma sol_node {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) (h : IsMesh N x) {u : ℝ → ℝ}
    (hu : IsWeakSol N x f g u) : ∀ i ≤ N, u (x i) = w f g (x i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.1, hu.1.1]; simp [w]
  | succ i ih =>
    intro hi
    have h1 := sol_D g hf h hu i hi
    have h2 := ih (by omega)
    simp only [D] at h1; linarith

lemma sol_cell {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) (h : IsMesh N x) {u : ℝ → ℝ}
    (hu : IsWeakSol N x f g u) {k : ℕ} (hk : k < N) {t : ℝ} (ht : t ∈ Icc (x k) (x (k + 1))) :
    u t = J N x (w f g) t := by
  obtain ⟨a, b, h1, h2⟩ := aff h hu.1 hk
  have hl := h.2.2 k hk
  rw [J_cell h _ hk ht, ← sol_D g hf h hu k hk, h2, ← sol_node g hf h hu k hk.le,
    ← sol_node g hf h hu 0 (Nat.zero_le _), h1 t ht, h1 _ ⟨le_rfl, hl.le⟩, h.1, hu.1.1]
  have : x (k + 1) - x k ≠ 0 := by linarith
  field_simp; ring

noncomputable def K (f : ℝ → ℝ) (g : ℝ) : ℝ := |g| + ∫ s in (0 : ℝ)..1, |f s|

lemma w_lip {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : |w f g s - w f g t| ≤ K f g * |s - t| := by
  have hq : ∀ r ∈ Icc (0 : ℝ) 1, ‖q f g r‖ ≤ K f g := by
    intro r hr
    have i := hf.abs.intervalIntegrable (μ := MeasureTheory.volume)
    have h1 : |∫ z in r..1, f z| ≤ ∫ z in r..1, |f z| := abs_integral_le_integral_abs hr.2
    have h2 := integral_add_adjacent_intervals (i 0 r) (i r 1)
    have h3 : 0 ≤ ∫ z in (0 : ℝ)..r, |f z| := integral_nonneg hr.1 fun _ _ => abs_nonneg _
    have h4 := abs_add_le g (∫ z in r..1, f z)
    simp only [Real.norm_eq_abs, q, K]; linarith
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (w_deriv g hf r).hasDerivWithinAt) hq ht hs
  simpa using this

lemma u_lip {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) (h : IsMesh N x) {u : ℝ → ℝ}
    (hu : IsWeakSol N x f g u) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {j : ℕ} (hj : j ≤ N) :
    |u s - u (x j)| ≤ K f g * |s - x j| := by
  obtain ⟨k, hk, hk'⟩ := cell h hs
  obtain ⟨a, b, h1, h2⟩ := aff h hu.1 hk
  have hl := h.2.2 k hk
  have m1 := node_mem h hk.le
  have m2 := node_mem h (show k + 1 ≤ N from hk)
  have mj := node_mem h hj
  have ha : |a| ≤ K f g := by
    have := w_lip g hf m2 m1
    rw [← sol_node g hf h hu _ hk, ← sol_node g hf h hu _ hk.le] at this
    change |D x u k| ≤ _ at this
    rw [h2, abs_mul] at this
    exact le_of_mul_le_mul_right this (abs_pos.2 (by linarith))
  rcases Nat.lt_or_ge k j with c | c
  · have h3 := w_lip g hf m2 mj
    have h4 := mono h (show k + 1 ≤ j from c) hj
    rw [← sol_node g hf h hu _ hk, ← sol_node g hf h hu _ hj, abs_of_nonpos (a := x (k + 1) - x j) (by linarith)] at h3
    have h5 : |u s - u (x (k + 1))| ≤ K f g * (x (k + 1) - s) := by
      rw [h1 s hk', h1 _ ⟨hl.le, le_rfl⟩, show a * s + b - (a * x (k + 1) + b) = a * (s - x (k + 1)) by ring,
        abs_mul, abs_of_nonpos (a := s - x (k + 1)) (by linarith [hk'.2])]
      nlinarith [hk'.2]
    have h6 := abs_sub_le (u s) (u (x (k + 1))) (u (x j))
    rw [abs_of_nonpos (a := s - x j) (by linarith [hk'.2])]
    linarith
  · have h3 := w_lip g hf m1 mj
    have h4 := mono h c hk.le
    rw [← sol_node g hf h hu _ hk.le, ← sol_node g hf h hu _ hj, abs_of_nonneg (a := x k - x j) (by linarith)] at h3
    have h5 : |u s - u (x k)| ≤ K f g * (s - x k) := by
      rw [h1 s hk', h1 _ ⟨le_rfl, hl.le⟩, show a * s + b - (a * x k + b) = a * (s - x k) by ring,
        abs_mul, abs_of_nonneg (a := s - x k) (by linarith [hk'.1])]
      nlinarith [hk'.1]
    have h6 := abs_sub_le (u s) (u (x k)) (u (x j))
    rw [abs_of_nonneg (a := s - x j) (by linarith [hk'.1])]
    linarith

lemma near {f : ℝ → ℝ} (g : ℝ) (hf : Continuous f) {y : ℕ → ℝ} (h : IsMesh N x) (h' : IsMesh N y)
    {u v : ℝ → ℝ} (hu : IsWeakSol N x f g u) (hv : IsWeakSol N y f g v) {δ : ℝ}
    (hd : ∀ i ≤ N, |x i - y i| ≤ δ) {i : ℕ} (hi : i ≤ N) :
    |u (y i) - v (y i)| ≤ 2 * K f g * δ := by
  have h1 := u_lip g hf h hu (node_mem h' hi) hi
  have h2 := w_lip g hf (node_mem h hi) (node_mem h' hi)
  rw [← sol_node g hf h hu i hi, ← sol_node g hf h' hv i hi] at h2
  have h3 := abs_sub_le (u (y i)) (u (x i)) (v (y i))
  have hK : 0 ≤ K f g := add_nonneg (abs_nonneg _) (integral_nonneg zero_le_one fun _ _ => abs_nonneg _)
  rw [abs_sub_comm (y i)] at h1
  nlinarith [hd i hi]

end

lemma conv {A B a b t C : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) (ha : |A * a + B| ≤ C)
    (hb : |A * b + B| ≤ C) : |A * t + B| ≤ C := by
  rw [abs_le] at *
  rcases le_total 0 A with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

end P384599

open P384599 OMA.S_mo_384599_c2 Set in
theorem OMA.solution : type_of% @OMA.S_mo_384599_c2.main := by
  intro f g hf
  refine ⟨fun N x h => ⟨_, J_sol g hf h, fun v hv t ht => ?_⟩,
    ⟨w f g, ⟨by simp [w], ?_, ?_⟩, fun N x u h hu => sol_node g hf h hu⟩, ?_⟩
  · obtain ⟨k, hk, hk'⟩ := cell h ht
    exact (sol_cell g hf h hv hk hk').symm
  · rw [(w_deriv g hf 1).deriv]; simp [q]
  · intro t
    have : deriv (w f g) = q f g := funext fun t => (w_deriv g hf t).deriv
    rw [this]; exact q_deriv g hf t
  · intro N x y u v δ h h' hu hv hd t ht
    change |u t - v t| ≤ 2 * K f g * δ
    obtain ⟨k, hk, hk'⟩ := cell h ht
    obtain ⟨j, hj, hj'⟩ := cell h' ht
    obtain ⟨a, b, h1⟩ := hu.1.2 k hk
    obtain ⟨c, d, h2⟩ := hv.1.2 j hj
    have hy : ∀ i ≤ N, |u (y i) - v (y i)| ≤ 2 * K f g * δ := fun i hi => near g hf h h' hu hv hd hi
    have hx : ∀ i ≤ N, |u (x i) - v (x i)| ≤ 2 * K f g * δ := fun i hi => by
      rw [abs_sub_comm]
      exact near g hf h' h hv hu (fun i hi => by rw [abs_sub_comm]; exact hd i hi) hi
    have e : ∀ s, s ∈ Icc (x k) (x (k + 1)) → s ∈ Icc (y j) (y (j + 1)) →
        u s - v s = (a - c) * s + (b - d) := fun s p q => by rw [h1 s p, h2 s q]; ring
    rw [e t hk' hj']
    refine conv (a := max (x k) (y j)) (b := min (x (k + 1)) (y (j + 1)))
      (max_le hk'.1 hj'.1) (le_min hk'.2 hj'.2) ?_ ?_
    · rw [← e _ ⟨le_max_left _ _, max_le (hk'.1.trans hk'.2) (hj'.1.trans hk'.2)⟩
        ⟨le_max_right _ _, max_le (hk'.1.trans hj'.2) (hj'.1.trans hj'.2)⟩]
      rcases max_choice (x k) (y j) with m | m <;> rw [m]
      exacts [hx k hk.le, hy j hj.le]
    · rw [← e _ ⟨le_min (hk'.1.trans hk'.2) (hk'.1.trans hj'.2), min_le_left _ _⟩
        ⟨le_min (hj'.1.trans hk'.2) (hj'.1.trans hj'.2), min_le_right _ _⟩]
      rcases min_choice (x (k + 1)) (y (j + 1)) with m | m <;> rw [m]
      exacts [hx _ hk, hy _ hj]
