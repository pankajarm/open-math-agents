import OMAStatements.S_arxiv_2611_05527_c2
import Mathlib

open OMA.S_arxiv_2611_05527_c2 Real

namespace NestB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- quadratic form of the chain on coordinates `w 0, ..., w m` -/
def form (q : ℝ) (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  w 0 ^ 2 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) ^ 2 + (1 - q) * w m ^ 2

/-- its bilinear version -/
def bil (q : ℝ) (m : ℕ) (w u : ℕ → ℝ) : ℝ :=
  w 0 * u 0 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) * (u i - u (i + 1)) + (1 - q) * (w m * u m)

/-- its operator on vectors -/
def op (q : ℝ) (m : ℕ) (v : ℕ → V) (w : ℕ → ℝ) : V :=
  w 0 • v 0 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) • (v i - v (i + 1)) + ((1 - q) * w m) • v m

lemma inner_op (q : ℝ) (m : ℕ) (v : ℕ → V) (w : ℕ → ℝ) (y : V) :
    (inner ℝ (op q m v w) (y)) = bil q m w (fun i => (inner ℝ (v i) (y))) := by
  simp only [op, bil, inner_add_left, sum_inner, inner_smul_left, inner_sub_left]
  simp; ring

lemma form_add (q : ℝ) (m : ℕ) (w u : ℕ → ℝ) :
    form q m (fun i => w i + u i) = form q m w + 2 * bil q m w u + form q m u := by
  simp only [form, bil]
  have : ∑ i ∈ Finset.range m, (w i + u i - (w (i + 1) + u (i + 1))) ^ 2 =
      ∑ i ∈ Finset.range m, (w i - w (i + 1)) ^ 2 +
      2 * ∑ i ∈ Finset.range m, (w i - w (i + 1)) * (u i - u (i + 1)) +
      ∑ i ∈ Finset.range m, (u i - u (i + 1)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [this]; ring

lemma form_nonneg {q : ℝ} (hq : q ≤ 1) (m : ℕ) (w : ℕ → ℝ) : 0 ≤ form q m w := by
  unfold form
  have := Finset.sum_nonneg (s := Finset.range m) fun i _ => sq_nonneg (w i - w (i + 1))
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

lemma form_le {q : ℝ} (hq : 0 ≤ q) (m : ℕ) (w : ℕ → ℝ) :
    form q m w ≤ 4 * ∑ i ∈ Finset.range (m + 1), w i ^ 2 := by
  have key : ∀ m : ℕ, w 0 ^ 2 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) ^ 2 + 2 * w m ^ 2 ≤
      4 * ∑ i ∈ Finset.range (m + 1), w i ^ 2 := by
    intro m
    induction m with
    | zero => simp; nlinarith [sq_nonneg (w 0)]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m + 1)]
      nlinarith [sq_nonneg (w m + w (m + 1))]
  have := key m
  unfold form
  nlinarith [sq_nonneg (w m), mul_nonneg hq (sq_nonneg (w m))]

/-- Cauchy-Schwarz for the chain form -/
lemma bil_le {q : ℝ} (hq : q ≤ 1) (m : ℕ) (w u : ℕ → ℝ) :
    bil q m w u ^ 2 ≤ form q m w * form q m u := by
  have h : ∀ s : ℝ, 0 ≤ form q m u * (s * s) + 2 * bil q m w u * s + form q m w := by
    intro s
    have h1 := form_nonneg hq m (fun i => w i + s * u i)
    have h2 := form_add q m w (fun i => s * u i)
    have h3 : bil q m w (fun i => s * u i) = s * bil q m w u := by
      simp only [bil, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · apply Finset.sum_congr rfl; intro i _; ring
      · ring
    have h4 : form q m (fun i => s * u i) = s ^ 2 * form q m u := by
      simp only [form, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · apply Finset.sum_congr rfl; intro i _; ring
      · ring
    rw [h2, h3, h4] at h1
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

def ON (v : ℕ → V) (m : ℕ) : Prop := ∀ i ≤ m, ∀ j ≤ m, (inner ℝ (v i) (v j)) = if i = j then (1:ℝ) else 0

lemma bessel {v : ℕ → V} {m : ℕ} (h : ON v m) (x : V) :
    ∑ i ∈ Finset.range (m + 1), (inner ℝ (v i) (x)) ^ 2 ≤ ‖x‖ ^ 2 := by
  have ho : Orthonormal ℝ (fun i : Fin (m + 1) => v i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [h i (by omega) j (by omega)]
    simp [Fin.ext_iff]
  have := ho.sum_inner_products_le (x := x) (s := Finset.univ)
  rw [Finset.sum_range]
  simpa using this

/-- the hard function and its gradient -/
noncomputable def F (a σ q R : ℝ) (x0 : V) (v : ℕ → V) (m : ℕ) (x : V) : ℝ :=
  a / 2 * form q m (fun i => (inner ℝ (v i) (x - x0))) - a * R * (inner ℝ (v 0) (x - x0)) + σ / 2 * ‖x - x0‖ ^ 2

noncomputable def G (a σ q R : ℝ) (x0 : V) (v : ℕ → V) (m : ℕ) (x : V) : V :=
  a • op q m v (fun i => (inner ℝ (v i) (x - x0))) - (a * R) • v 0 + σ • (x - x0)

noncomputable def quad (a σ q : ℝ) (v : ℕ → V) (m : ℕ) (h : V) : ℝ :=
  a / 2 * form q m (fun i => (inner ℝ (v i) (h))) + σ / 2 * ‖h‖ ^ 2

lemma expand (a σ q R : ℝ) (x0 : V) (v : ℕ → V) (m : ℕ) (x y : V) :
    F a σ q R x0 v m y = F a σ q R x0 v m x + (inner ℝ (G a σ q R x0 v m x) (y - x)) + quad a σ q v m (y - x) := by
  have e : y - x0 = (x - x0) + (y - x) := by abel
  have h1 : form q m (fun i => (inner ℝ (v i) (y - x0))) = form q m (fun i => (inner ℝ (v i) (x - x0))) +
      2 * bil q m (fun i => (inner ℝ (v i) (x - x0))) (fun i => (inner ℝ (v i) (y - x))) + form q m (fun i => (inner ℝ (v i) (y - x))) := by
    rw [← form_add]; congr 1; funext i; rw [e, inner_add_right]
  have h2 : ‖y - x0‖ ^ 2 = ‖x - x0‖ ^ 2 + 2 * (inner ℝ (x - x0) (y - x)) + ‖y - x‖ ^ 2 := by
    rw [e, norm_add_sq_real]
  have h3 : (inner ℝ (v 0) (y - x0)) = (inner ℝ (v 0) (x - x0)) + (inner ℝ (v 0) (y - x)) := by rw [e, inner_add_right]
  unfold F G quad
  rw [h1, h2, h3]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_op]
  simp; ring

lemma quad_le {a σ q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) {v : ℕ → V} {m : ℕ} (h : ON v m) (x : V) :
    quad a σ q v m x ≤ (4 * a + σ) / 2 * ‖x‖ ^ 2 := by
  have h1 := form_le hq m (fun i => (inner ℝ (v i) (x)))
  have h2 := bessel h x
  unfold quad
  nlinarith

lemma quad_ge {a σ q : ℝ} (ha : 0 ≤ a) (hq : q ≤ 1) (v : ℕ → V) (m : ℕ) (x : V) :
    σ / 2 * ‖x‖ ^ 2 ≤ quad a σ q v m x := by
  have h1 := form_nonneg hq m (fun i => (inner ℝ (v i) (x)))
  unfold quad
  nlinarith

lemma grad [CompleteSpace V] {a σ q R : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (x0 : V)
    {v : ℕ → V} {m : ℕ} (h : ON v m) (x : V) :
    HasGradientAt (F a σ q R x0 v m) (G a σ q R x0 v m x) x := by
  rw [hasGradientAt_iff_isLittleO]
  have h1 : (fun y => F a σ q R x0 v m y - F a σ q R x0 v m x - (inner ℝ (G a σ q R x0 v m x) (y - x))) =
      fun y => quad a σ q v m (y - x) := by
    funext y; rw [expand a σ q R x0 v m x y]; ring
  rw [h1]
  have h2 : (fun y => quad a σ q v m (y - x)) =O[nhds x] fun y => ‖y - x‖ ^ 2 := by
    apply Asymptotics.IsBigO.of_bound ((4 * a + σ) / 2)
    apply Filter.Eventually.of_forall
    intro y
    have h3 := quad_ge (σ := σ) ha hq1 v m (y - x)
    have h4 := quad_le (σ := σ) ha hq h (y - x)
    have h5 : 0 ≤ σ / 2 * ‖y - x‖ ^ 2 := by positivity
    rw [norm_eq_abs, abs_of_nonneg (h5.trans h3), norm_pow, norm_norm]
    exact h4
  refine h2.trans_isLittleO ?_
  have h6 : (fun y : V => ‖y - x‖ ^ 2) =o[nhds x] fun y => ‖y - x‖ ^ 1 := by
    have := (Asymptotics.isLittleO_norm_pow_norm_pow (E' := V) (by norm_num : 1 < 2)).comp_tendsto
      (show Filter.Tendsto (fun y => y - x) (nhds x) (nhds 0) by
        have : Continuous fun y : V => y - x := by fun_prop
        simpa using this.tendsto x)
    exact this
  have h7 := h6.congr_right (fun y => pow_one _)
  exact h7.of_norm_right

lemma lip {a σ q R : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (x0 : V)
    {v : ℕ → V} {m : ℕ} (h : ON v m) (x y : V) :
    ‖G a σ q R x0 v m y - G a σ q R x0 v m x‖ ≤ (4 * a + σ) * ‖y - x‖ := by
  set B := op q m v (fun i => (inner ℝ (v i) (y - x))) with hB
  have e : G a σ q R x0 v m y - G a σ q R x0 v m x = a • B + σ • (y - x) := by
    have hb : op q m v (fun i => (inner ℝ (v i) (y - x0))) - op q m v (fun i => (inner ℝ (v i) (x - x0))) = B := by
      have hi : ∀ i, (inner ℝ (v i) (y - x)) = (inner ℝ (v i) (y - x0)) - (inner ℝ (v i) (x - x0)) := by
        intro i; rw [← inner_sub_right]; congr 1; abel
      apply ext_inner_right ℝ
      intro z
      rw [inner_sub_left, inner_op, inner_op, hB, inner_op]
      simp only [bil, hi]
      have : ∑ i ∈ Finset.range m, ((inner ℝ (v i) (y - x0)) - (inner ℝ (v i) (x - x0)) -
          ((inner ℝ (v (i + 1)) (y - x0)) - (inner ℝ (v (i + 1)) (x - x0)))) * ((inner ℝ (v i) (z)) - (inner ℝ (v (i + 1)) (z))) =
          ∑ i ∈ Finset.range m, ((inner ℝ (v i) (y - x0)) - (inner ℝ (v (i + 1)) (y - x0))) * ((inner ℝ (v i) (z)) - (inner ℝ (v (i + 1)) (z))) -
          ∑ i ∈ Finset.range m, ((inner ℝ (v i) (x - x0)) - (inner ℝ (v (i + 1)) (x - x0))) * ((inner ℝ (v i) (z)) - (inner ℝ (v (i + 1)) (z))) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this]; ring
    unfold G
    rw [← hb]
    generalize op q m v (fun i => (inner ℝ (v i) (y - x0))) = P1
    generalize op q m v (fun i => (inner ℝ (v i) (x - x0))) = P2
    module
  have hBn : ‖B‖ ≤ 4 * ‖y - x‖ := by
    have h1 : ‖B‖ ^ 2 = bil q m (fun i => (inner ℝ (v i) (y - x))) (fun i => (inner ℝ (v i) (B))) := by
      rw [← inner_op, ← hB, real_inner_self_eq_norm_sq]
    have h2 := bil_le hq1 m (fun i => (inner ℝ (v i) (y - x))) (fun i => (inner ℝ (v i) (B)))
    rw [← h1] at h2
    have h3 := (form_le hq m (fun i => (inner ℝ (v i) (y - x)))).trans
      (mul_le_mul_of_nonneg_left (bessel h (y - x)) (by norm_num))
    have h4 := (form_le hq m (fun i => (inner ℝ (v i) (B)))).trans
      (mul_le_mul_of_nonneg_left (bessel h B) (by norm_num))
    have h5 := mul_le_mul h3 h4 (form_nonneg hq1 m _) (by positivity)
    have h6 : (‖B‖ ^ 2) ^ 2 ≤ (4 * ‖y - x‖ * ‖B‖) ^ 2 := by nlinarith
    have h7 : ‖B‖ ^ 2 ≤ 4 * ‖y - x‖ * ‖B‖ := le_of_sq_le_sq h6 (by positivity)
    rcases (norm_nonneg B).eq_or_lt with h8 | h8
    · rw [← h8]; positivity
    · rw [sq] at h7; exact le_of_mul_le_mul_right h7 h8
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg ha, norm_of_nonneg hσ]
  nlinarith

/-- the minimiser -/
noncomputable def xs (q R : ℝ) (x0 : V) (v : ℕ → V) (m : ℕ) : V :=
  x0 + ∑ i ∈ Finset.range (m + 1), (R * q ^ (i + 1)) • v i

lemma xs_coord {q R : ℝ} {x0 : V} {v : ℕ → V} {m : ℕ} (h : ON v m) {i : ℕ} (hi : i ≤ m) :
    (inner ℝ (v i) (xs q R x0 v m - x0)) = R * q ^ (i + 1) := by
  unfold xs
  rw [add_sub_cancel_left, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, h i hi i hi]; simp
  · intro j hj hji
    rw [Finset.mem_range] at hj
    rw [inner_smul_right, h i hi j (by omega), if_neg (Ne.symm hji), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

lemma telescope (q : ℝ) (v : ℕ → V) (m : ℕ) :
    -v 0 + ∑ i ∈ Finset.range m, q ^ (i + 1) • (v i - v (i + 1)) + q ^ (m + 1) • v m =
      -((1 - q) • ∑ i ∈ Finset.range (m + 1), q ^ i • v i) := by
  induction m with
  | zero => simp [sub_smul]; abel
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ, smul_add, neg_add, ← ih]
    module

lemma G_xs {a σ q R : ℝ} (hrel : a * (1 - q) ^ 2 = σ * q) {x0 : V} {v : ℕ → V} {m : ℕ} (h : ON v m) :
    G a σ q R x0 v m (xs q R x0 v m) = 0 := by
  have h1 : op q m v (fun i => (inner ℝ (v i) (xs q R x0 v m - x0))) = (R * q) • v 0 +
      ∑ i ∈ Finset.range m, (R * (1 - q) * q ^ (i + 1)) • (v i - v (i + 1)) +
      (R * (1 - q) * q ^ (m + 1)) • v m := by
    unfold op
    beta_reduce
    rw [xs_coord h (Nat.zero_le m), xs_coord h le_rfl]
    congr 1
    · congr 1
      · rw [zero_add, pow_one]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [xs_coord h hi.le, xs_coord h (Nat.succ_le_of_lt hi), Nat.succ_eq_add_one]
        congr 1; ring
    · congr 1; ring
  have h2 := telescope q v m
  have h3 : xs q R x0 v m - x0 = (R * q) • ∑ i ∈ Finset.range (m + 1), q ^ i • v i := by
    unfold xs
    rw [add_sub_cancel_left, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [smul_smul]; congr 1; ring
  unfold G
  rw [h1, h3]
  have h4 : (R * q) • v 0 + ∑ i ∈ Finset.range m, (R * (1 - q) * q ^ (i + 1)) • (v i - v (i + 1)) +
      (R * (1 - q) * q ^ (m + 1)) • v m = (R * (1 - q)) • (-v 0 +
      ∑ i ∈ Finset.range m, q ^ (i + 1) • (v i - v (i + 1)) + q ^ (m + 1) • v m) + R • v 0 := by
    have : ∑ i ∈ Finset.range m, (R * (1 - q) * q ^ (i + 1)) • (v i - v (i + 1)) =
        (R * (1 - q)) • ∑ i ∈ Finset.range m, q ^ (i + 1) • (v i - v (i + 1)) := by
      rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
    rw [this]; module
  rw [h4, h2]
  set S := ∑ i ∈ Finset.range (m + 1), q ^ i • v i
  have h5 : a • ((R * (1 - q)) • -((1 - q) • S) + R • v 0) - (a * R) • v 0 + σ • (R * q) • S =
      (R * (σ * q - a * (1 - q) ^ 2)) • S := by module
  rw [h5, hrel, sub_self, mul_zero, zero_smul]

/-- two consecutive chains give the same oracle answer where the last two coordinates vanish -/
lemma same {a σ q R : ℝ} {x0 : V} {v v' : ℕ → V} {m : ℕ} (hv : ∀ i ≤ m, v' i = v i) {x : V}
    (h1 : (inner ℝ (v m) (x - x0)) = 0) (h2 : (inner ℝ (v' (m + 1)) (x - x0)) = 0) :
    F a σ q R x0 v' (m + 1) x = F a σ q R x0 v m x ∧ G a σ q R x0 v' (m + 1) x = G a σ q R x0 v m x := by
  have h1' : (inner ℝ (v' m) (x - x0)) = 0 := by rw [hv m le_rfl, h1]
  have hv0 := hv 0 (Nat.zero_le m)
  constructor
  · unfold F form
    have : ∑ i ∈ Finset.range m, ((inner ℝ (v' i) (x - x0)) - (inner ℝ (v' (i + 1)) (x - x0))) ^ 2 =
        ∑ i ∈ Finset.range m, ((inner ℝ (v i) (x - x0)) - (inner ℝ (v (i + 1)) (x - x0))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hv i hi.le, hv (i + 1) hi]
    simp only
    rw [Finset.sum_range_succ, this, hv0, h1, h1', h2]; ring
  · unfold G op
    have : ∑ i ∈ Finset.range m, ((inner ℝ (v' i) (x - x0)) - (inner ℝ (v' (i + 1)) (x - x0))) • (v' i - v' (i + 1)) =
        ∑ i ∈ Finset.range m, ((inner ℝ (v i) (x - x0)) - (inner ℝ (v (i + 1)) (x - x0))) • (v i - v (i + 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hv i hi.le, hv (i + 1) hi]
    simp only
    rw [Finset.sum_range_succ, this, hv0, h1, h1', h2]; simp

/-- a unit vector orthogonal to few given ones -/
lemma fresh {d : ℕ} (s : Finset (E d)) (hs : s.card < d) :
    ∃ u : E d, ‖u‖ = 1 ∧ ∀ x ∈ s, (inner ℝ (u) (x)) = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ (s : Set (E d))) < d :=
    (finrank_span_finset_le_card s).trans_lt hs
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (s : Set (E d)))
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : 0 < Module.finrank ℝ (Submodule.span ℝ (s : Set (E d)))ᗮ := by omega
  have : Nontrivial (Submodule.span ℝ (s : Set (E d)))ᗮ := Module.finrank_pos_iff.mp h3
  obtain ⟨w, hw⟩ := exists_ne (0 : (Submodule.span ℝ (s : Set (E d)))ᗮ)
  have hw0 : ‖(w : E d)‖ ≠ 0 := by simpa using hw
  refine ⟨‖(w : E d)‖⁻¹ • (w : E d), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
  · intro x hx
    rw [inner_smul_left]
    have : (inner ℝ (x) ((w : E d))) = 0 := w.2 x (Submodule.subset_span hx)
    rw [real_inner_comm, this, mul_zero]

/-- the resisting oracle -/
lemma resist {d : ℕ} (A : Algorithm d) {a σ q : ℝ} (R : ℝ) (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (hn : 2 * n + 1 ≤ d) : ∃ v : ℕ → E d, ON v n ∧
      ∀ i j, i ≤ j → j ≤ n → (inner ℝ (v j) (query A (F a σ q R (A []) v n) i - A [])) = 0 := by
  induction n with
  | zero =>
    obtain ⟨u, hu, _⟩ := fresh (d := d) ∅ (by simp; omega)
    refine ⟨fun _ => u, ?_, ?_⟩
    · intro i hi j hj
      have : i = j := by omega
      rw [if_pos this, real_inner_self_eq_norm_sq, hu, one_pow]
    · intro i j h1 h2
      have : i = 0 := by omega
      subst this
      simp [query, answers]
  | succ n ih =>
    obtain ⟨v, hv, hperp⟩ := ih (by omega)
    classical
    set x0 := A [] with hx0
    set f := F a σ q R x0 v n with hf
    let s : Finset (E d) := (Finset.range (n + 1)).image v ∪
      (Finset.range (n + 1)).image fun i => query A f (i + 1) - x0
    have hs : s.card < d := by
      have h1 := Finset.card_union_le ((Finset.range (n + 1)).image v)
        ((Finset.range (n + 1)).image fun i => query A f (i + 1) - x0)
      have h2 := Finset.card_image_le (s := Finset.range (n + 1)) (f := v)
      have h3 := Finset.card_image_le (s := Finset.range (n + 1)) (f := fun i => query A f (i + 1) - x0)
      rw [Finset.card_range] at h2 h3
      show (_ ∪ _ : Finset _).card < d
      omega
    obtain ⟨u, hu, hus⟩ := fresh s hs
    have hu1 : ∀ i ≤ n, (inner ℝ (u) (v i)) = 0 := fun i hi => hus _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    have hu2 : ∀ i ≤ n + 1, (inner ℝ (u) (query A f i - x0)) = 0 := by
      intro i hi
      rcases i with _ | i
      · simp [query, answers, hx0]
      · exact hus _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
    set v' : ℕ → E d := fun i => if i = n + 1 then u else v i with hv'
    have e1 : ∀ i ≤ n, v' i = v i := fun i hi => if_neg (by omega)
    have e2 : v' (n + 1) = u := if_pos rfl
    have hON : ON v' (n + 1) := by
      intro i hi j hj
      rcases Nat.lt_or_ge i (n + 1) with h1 | h1 <;> rcases Nat.lt_or_ge j (n + 1) with h2 | h2
      · rw [e1 i (by omega), e1 j (by omega)]; exact hv i (by omega) j (by omega)
      · have : j = n + 1 := by omega
        subst this
        rw [e1 i (by omega), e2, real_inner_comm, hu1 i (by omega), if_neg (by omega)]
      · have : i = n + 1 := by omega
        subst this
        rw [e1 j (by omega), e2, hu1 j (by omega), if_neg (by omega)]
      · have h3 : i = n + 1 := by omega
        have h4 : j = n + 1 := by omega
        rw [h3, h4, e2, if_pos rfl, real_inner_self_eq_norm_sq, hu, one_pow]
    have hans : ∀ t ≤ n + 1, answers A (F a σ q R x0 v' (n + 1)) t = answers A f t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro ht
        have h1 := iht (by omega)
        simp only [answers]
        rw [h1]
        have h2 := same (a := a) (σ := σ) (q := q) (R := R) (x0 := x0) e1
          (x := A (answers A f t)) (hperp t n (by omega) le_rfl) (by rw [e2]; exact hu2 t (by omega))
        rw [(grad ha hσ hq hq1 x0 hON _).gradient, h2.1, h2.2, ← (grad ha hσ hq hq1 x0 hv _).gradient]
    refine ⟨v', hON, ?_⟩
    intro i j hij hj
    have hqi : query A (F a σ q R x0 v' (n + 1)) i = query A f i := by
      unfold query; rw [hans i (by omega)]
    rw [hqi]
    rcases Nat.lt_or_ge j (n + 1) with h1 | h1
    · rw [e1 j (by omega)]; exact hperp i j hij (by omega)
    · have : j = n + 1 := by omega
      subst this
      rw [e2]; exact hu2 i hij

end NestB

open NestB in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527_c2.main := by
  intro H σ Δ₀ hσ hH hΔ T d hd A
  set s := √(H / σ) with hs
  have hκ : 1 < H / σ := by rw [lt_div_iff₀ hσ]; linarith
  have hs2 : s ^ 2 = H / σ := sq_sqrt (by linarith)
  have hs1 : 1 < s := by rw [hs, lt_sqrt (by norm_num)]; simpa using hκ
  have hHs : H = σ * s ^ 2 := by rw [hs2]; field_simp
  set q := (s - 1) / (s + 1) with hq
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
  have h1q : 1 - q = 2 / (s + 1) := by rw [hq]; field_simp; ring
  set a := (H - σ) / 4 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hrel : a * (1 - q) ^ 2 = σ * q := by
    rw [h1q, ha, hHs, hq]; field_simp; ring
  have h4a : 4 * a + σ = H := by rw [ha]; ring
  set R := √(2 * Δ₀ / (a * q)) with hR
  have hR2 : R ^ 2 = 2 * Δ₀ / (a * q) := sq_sqrt (by positivity)
  obtain ⟨v, hv, hperp⟩ := resist A R ha0.le hσ.le hq0.le hq1.le T hd
  set x0 := A [] with hx0
  set f := F a σ q R x0 v T with hf
  set z := xs q R x0 v T with hz
  have hgrad : ∀ x, gradient f x = G a σ q R x0 v T x := fun x =>
    (grad ha0.le hσ.le hq0.le hq1.le x0 hv x).gradient
  have hGz : G a σ q R x0 v T z = 0 := G_xs hrel hv
  have hup : ∀ y, f y = f z + quad a σ q v T (y - z) := by
    intro y
    have := expand a σ q R x0 v T z y
    rw [hGz, inner_zero_left, add_zero] at this
    exact this
  have hgap : ∀ t ≤ T, 4 / (s + 1) ^ 2 * q ^ (2 * T) * Δ₀ ≤ f (query A f t) - f z := by
    intro t ht
    set x := query A f t with hx
    have h1 := quad_ge (σ := σ) ha0.le hq1.le v T (x - z)
    have h2 : inner ℝ (v T) (x - z) = -(R * q ^ (T + 1)) := by
      have e : x - z = (x - x0) - (z - x0) := by abel
      rw [e, inner_sub_right, hperp t T ht le_rfl, xs_coord hv le_rfl, zero_sub]
    have h3 : (R * q ^ (T + 1)) ^ 2 ≤ ‖x - z‖ ^ 2 := by
      have h4 := abs_real_inner_le_norm (v T) (x - z)
      have h5 : ‖v T‖ = 1 := by
        have := hv T le_rfl T le_rfl
        rw [if_pos rfl, real_inner_self_eq_norm_sq] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
      rw [h2, h5, one_mul, abs_neg] at h4
      rw [← sq_abs (R * q ^ (T + 1))]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    have h6 : σ / 2 * (R * q ^ (T + 1)) ^ 2 = 4 / (s + 1) ^ 2 * q ^ (2 * T) * Δ₀ := by
      have h7 : 4 / (s + 1) ^ 2 = σ * q / a := by
        rw [← hrel, h1q]; field_simp; norm_num
      rw [h7, mul_pow, hR2]
      field_simp
      ring
    rw [hup x, add_sub_cancel_left, ← h6]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h1
  refine ⟨f, z, ⟨?_, ?_, ?_⟩, ?_, ?_, hgap, ?_⟩
  · exact fun x => (grad ha0.le hσ.le hq0.le hq1.le x0 hv x).differentiableAt
  · intro x y
    rw [hgrad, hgrad, ← h4a]
    exact lip ha0.le hσ.le hq0.le hq1.le x0 hv x y
  · intro x y
    rw [hgrad]
    have h1 := expand a σ q R x0 v T x y
    have h2 := quad_ge (σ := σ) ha0.le hq1.le v T (y - x)
    change f y = f x + _ + _ at h1
    linarith
  · intro y
    have h1 := quad_ge (σ := σ) ha0.le hq1.le v T (y - z)
    have h2 : 0 ≤ σ / 2 * ‖y - z‖ ^ 2 := by positivity
    rw [hup y]; linarith
  · have h1 := expand a σ q R x0 v T x0 z
    have h2 := expand a σ q R x0 v T z x0
    rw [hGz, inner_zero_left, add_zero] at h2
    have h3 : quad a σ q v T (x0 - z) = quad a σ q v T (z - x0) := by
      have e : ∀ i, inner ℝ (v i) (x0 - z) = -inner ℝ (v i) (z - x0) := fun i => by
        rw [← inner_neg_right, neg_sub]
      have hsq : ∀ p r : ℝ, (-p - -r) ^ 2 = (p - r) ^ 2 := fun p r => by ring
      unfold quad form
      simp only [e, hsq, neg_sq, norm_sub_rev x0 z]
    have h4 : inner ℝ (G a σ q R x0 v T x0) (z - x0) = -(a * R * (R * q)) := by
      have h5 : G a σ q R x0 v T x0 = -((a * R) • v 0) := by
        unfold G op; simp
      rw [h5, inner_neg_left, inner_smul_left, xs_coord hv (Nat.zero_le T)]
      simp
    rw [h4] at h1
    rw [h3] at h2
    have h6 : a * R * (R * q) = 2 * Δ₀ := by
      have : a * R * (R * q) = a * q * R ^ 2 := by ring
      rw [this, hR2]; field_simp
    have h7 : query A f 0 = x0 := rfl
    rw [h7]
    change f z = f x0 + _ + _ at h1
    change f x0 = f z + _ at h2
    linarith
  · rintro ε hε ⟨t, ht, hle⟩
    have h1 := (hgap t ht).trans hle
    have h2 : 0 < 4 / (s + 1) ^ 2 := by positivity
    have h3 := log_le_log (by positivity) h1
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow] at h3
    have h4 : log (4 / (s + 1) ^ 2) = -(2 * log ((s + 1) / 2)) := by
      have : 4 / (s + 1) ^ 2 = (((s + 1) / 2) ^ 2)⁻¹ := by field_simp; norm_num
      rw [this, log_inv, log_pow]; norm_num
    have h5 : -(2 / (s - 1)) ≤ log q := by
      have h6 : log q⁻¹ ≤ q⁻¹ - 1 := log_le_sub_one_of_pos (by positivity)
      have h7 : q⁻¹ - 1 = 2 / (s - 1) := by
        have : s - 1 ≠ 0 := by linarith
        rw [hq, inv_div]; field_simp; ring
      rw [log_inv, h7] at h6; linarith
    rw [log_div hΔ.ne' hε.ne']
    push_cast at h3
    have hT : (0:ℝ) ≤ T := Nat.cast_nonneg T
    have h8 : log Δ₀ - log ε - 2 * log ((s + 1) / 2) ≤ 2 * T * (2 / (s - 1)) := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2 * T)
      linarith
    have hs0 : 0 < s - 1 := by linarith
    calc (s - 1) / 4 * (log Δ₀ - log ε - 2 * log ((s + 1) / 2))
        ≤ (s - 1) / 4 * (2 * T * (2 / (s - 1))) := by gcongr
      _ = T := by field_simp; ring
