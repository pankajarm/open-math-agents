import OMAStatements.S_mo_122963_c2
import Mathlib

namespace PCRate
open OMA.S_mo_122963_c2 MeasureTheory ProbabilityTheory

variable {d : ℕ}

/-- bilinear form of a matrix -/
def bil (A : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) : ℝ := ∑ a, ∑ b, A a b * x a * y b

lemma bil_sq (D : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    bil D x y ^ 2 ≤ (∑ a, ∑ b, D a b ^ 2) * ((∑ a, x a ^ 2) * ∑ b, y b ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => D p.1 p.2) (fun p => x p.1 * y p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [mul_pow] at h
  rw [← Finset.sum_mul_sum] at h
  simpa only [bil, mul_assoc] using h

lemma quad_sub (A B : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    quad (fun a b => A a b - B a b) v = quad A v - quad B v := by
  simp only [quad, ← Finset.sum_sub_distrib, sub_mul]

lemma polar (D : Fin d → Fin d → ℝ) (hD : ∀ a b, D a b = D b a) (u v : Fin d → ℝ) :
    quad D v - quad D u = bil D (fun a => v a - u a) (fun a => v a + u a) := by
  have h1 : ∑ a, ∑ b, D a b * v a * u b = ∑ a, ∑ b, D a b * u a * v b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hD b a]; ring
  have h2 : bil D (fun a => v a - u a) (fun a => v a + u a) =
      quad D v + ∑ a, ∑ b, D a b * v a * u b - ∑ a, ∑ b, D a b * u a * v b - quad D u := by
    simp only [bil, quad, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h2, h1]; ring

/-- value of the population form at a unit vector, in terms of the overlap with `u` -/
lemma pop {S : Fin d → Fin d → ℝ} (hS : ∀ a b, S a b = S b a) {u : Fin d → ℝ} {lam δ : ℝ}
    (hu : ∑ a, u a ^ 2 = 1) (he : ∀ a, ∑ b, S a b * u b = lam * u a)
    (hg : ∀ w : Fin d → ℝ, ∑ a, u a * w a = 0 → quad S w ≤ (lam - δ) * ∑ a, w a ^ 2)
    {v : Fin d → ℝ} (hv : ∑ a, v a ^ 2 = 1) :
    quad S v ≤ lam - δ * (1 - (∑ a, u a * v a) ^ 2) := by
  set c := ∑ a, u a * v a with hc
  have hx : ∀ x : Fin d → ℝ, ∑ a, ∑ b, S a b * x a * u b = lam * ∑ a, u a * x a := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := he a
    calc ∑ b, S a b * x a * u b = (∑ b, S a b * u b) * x a := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by rw [this]; ring
  have hx' : ∀ x : Fin d → ℝ, ∑ a, ∑ b, S a b * u a * x b = lam * ∑ a, u a * x a := by
    intro x
    rw [← hx x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hS b a]; ring
  have huu : ∑ a, u a * u a = 1 := by rw [← hu]; exact Finset.sum_congr rfl fun a _ => by ring
  have hw := hg (fun a => v a - c * u a) (by
    have : ∑ a, u a * (v a - c * u a) = c - c * ∑ a, u a * u a := by
      rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, huu]; ring)
  have hn : ∑ a, (v a - c * u a) ^ 2 = 1 - c ^ 2 := by
    have : ∀ e : ℝ, ∑ a, (v a - e * u a) ^ 2 =
        ∑ a, v a ^ 2 - 2 * e * ∑ a, u a * v a + e ^ 2 * ∑ a, u a ^ 2 := by
      intro e
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hv, hu, ← hc]; ring
  have hq : quad S (fun a => v a - c * u a) = quad S v - lam * c ^ 2 := by
    have : quad S (fun a => v a - c * u a) = quad S v - c * ∑ a, ∑ b, S a b * v a * u b
        - c * ∑ a, ∑ b, S a b * u a * v b + c ^ 2 * ∑ a, ∑ b, S a b * u a * u b := by
      simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this, hx v, hx' v, hx u, huu, ← hc]; ring
  rw [hn, hq] at hw
  linarith

lemma quad_eig {S : Fin d → Fin d → ℝ} {u : Fin d → ℝ} {lam : ℝ}
    (hu : ∑ a, u a ^ 2 = 1) (he : ∀ a, ∑ b, S a b * u b = lam * u a) : quad S u = lam := by
  have : ∀ a, ∑ b, S a b * u a * u b = lam * u a ^ 2 := fun a => by
    calc ∑ b, S a b * u a * u b = (∑ b, S a b * u b) * u a := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = _ := by rw [he a]; ring
  rw [quad, Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, hu, mul_one]

/-- perturbation bound of Davis-Kahan type -/
lemma davis {S B : Fin d → Fin d → ℝ} (hS : ∀ a b, S a b = S b a) (hB : ∀ a b, B a b = B b a)
    {u : Fin d → ℝ} {lam δ : ℝ} (hδ : 0 < δ)
    (hu : ∑ a, u a ^ 2 = 1) (he : ∀ a, ∑ b, S a b * u b = lam * u a)
    (hg : ∀ w : Fin d → ℝ, ∑ a, u a * w a = 0 → quad S w ≤ (lam - δ) * ∑ a, w a ^ 2)
    {v : Fin d → ℝ} (hv : IsFirst B v) :
    δ ^ 2 * (1 - (∑ a, u a * v a) ^ 2) ≤ 4 * ∑ a, ∑ b, (B a b - S a b) ^ 2 := by
  have h1 := pop hS hu he hg hv.1
  have h2 := hv.2 u hu
  have h3 := quad_eig hu he
  have h4 := polar (fun a b => B a b - S a b) (fun a b => by rw [hS a b, hB a b]) u v
  have h5 := bil_sq (fun a b => B a b - S a b) (fun a => v a - u a) (fun a => v a + u a)
  rw [← h4, quad_sub, quad_sub] at h5
  have h6 : ∑ a, (v a - u a) ^ 2 = 2 - 2 * ∑ a, u a * v a := by
    have : ∑ a, (v a - u a) ^ 2 = ∑ a, v a ^ 2 + ∑ a, u a ^ 2 - 2 * ∑ a, u a * v a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hv.1, hu]; ring
  have h7 : ∑ a, (v a + u a) ^ 2 = 2 + 2 * ∑ a, u a * v a := by
    have : ∑ a, (v a + u a) ^ 2 = ∑ a, v a ^ 2 + ∑ a, u a ^ 2 + 2 * ∑ a, u a * v a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hv.1, hu]; ring
  rw [h6, h7] at h5
  set c := ∑ a, u a * v a
  set F := ∑ a, ∑ b, (B a b - S a b) ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  set s := 1 - c ^ 2 with hs
  rcases le_or_gt s 0 with h0 | h0
  · nlinarith [mul_nonneg (sq_nonneg δ) (neg_nonneg.2 h0)]
  · have h8 : δ * s ≤ quad B v - quad S v - (quad B u - quad S u) := by rw [h3]; linarith
    have h9 : (δ * s) ^ 2 ≤ (quad B v - quad S v - (quad B u - quad S u)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h8 2
    have h10 : (δ ^ 2 * s) * s ≤ (4 * F) * s := by
      calc (δ ^ 2 * s) * s = (δ * s) ^ 2 := by ring
        _ ≤ _ := h9.trans h5
        _ = _ := by rw [hs]; ring
    exact le_of_mul_le_mul_right h10 h0

lemma davis_last {S B : Fin d → Fin d → ℝ} (hS : ∀ a b, S a b = S b a)
    (hB : ∀ a b, B a b = B b a) {u : Fin d → ℝ} {lam δ : ℝ} (hδ : 0 < δ)
    (hu : ∑ a, u a ^ 2 = 1) (he : ∀ a, ∑ b, S a b * u b = lam * u a)
    (hg : ∀ w : Fin d → ℝ, ∑ a, u a * w a = 0 → (lam + δ) * ∑ a, w a ^ 2 ≤ quad S w)
    {v : Fin d → ℝ} (hv : IsLast B v) :
    δ ^ 2 * (1 - (∑ a, u a * v a) ^ 2) ≤ 4 * ∑ a, ∑ b, (B a b - S a b) ^ 2 := by
  have hq : ∀ (A : Fin d → Fin d → ℝ) w, quad (fun a b => - A a b) w = - quad A w := by
    intro A w; simp only [quad, neg_mul, Finset.sum_neg_distrib]
  have := davis (S := fun a b => - S a b) (B := fun a b => - B a b) (lam := -lam) (v := v)
    (fun a b => by rw [hS a b]) (fun a b => by rw [hB a b]) hδ hu
    (fun a => by simp only [neg_mul, Finset.sum_neg_distrib, he a])
    (fun w hw => by rw [hq]; linarith [hg w hw])
    ⟨hv.1, fun w hw => by rw [hq, hq]; exact neg_le_neg (hv.2 w hw)⟩
  convert this using 4 with a _ b _
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Fin d → ℝ}

lemma entry (hi : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hm : ∀ a, MemLp (fun ω => X 0 ω a) 4 P) {n : ℕ} (hn : 1 ≤ n) (a b : Fin d) :
    Integrable (fun ω => (sample X n ω a b - ∫ ω, X 0 ω a * X 0 ω b ∂P) ^ 2) P ∧
    ∫ ω, (sample X n ω a b - ∫ ω, X 0 ω a * X 0 ω b ∂P) ^ 2 ∂P =
      Var[fun ω => X 0 ω a * X 0 ω b; P] / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let g : (Fin d → ℝ) → ℝ := fun x => x a * x b
  have hgm : Measurable g := by fun_prop
  let Y : ℕ → Ω → ℝ := fun k ω => g (X k ω)
  have hYid : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k => (hid k).comp hgm
  have hH : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hY0 : MemLp (Y 0) 2 P := (hm b).mul' (hm a)
  have hY : ∀ k, MemLp (Y k) 2 P := fun k => (hYid k).memLp_iff.2 hY0
  have hE : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, Y 0 ω ∂P := fun k => (hYid k).integral_eq
  have hs : (fun ω => sample X n ω a b) =
      fun ω => (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, Y k) ω := by
    funext ω
    rw [Finset.sum_apply, sample, div_eq_inv_mul]
  have hL : MemLp (fun ω => sample X n ω a b) 2 P := by
    rw [hs]
    exact (memLp_finsetSum' _ fun k _ => hY k).const_mul _
  have hmean : ∫ ω, sample X n ω a b ∂P = ∫ ω, X 0 ω a * X 0 ω b ∂P := by
    rw [hs, integral_const_mul]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hY k).integrable (by norm_num)]
    rw [Finset.sum_congr rfl fun k _ => hE k]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  constructor
  · exact (hL.sub (memLp_const _)).integrable_sq
  · rw [← hmean, ← variance_eq_integral hL.aemeasurable, hs, variance_const_mul,
      IndepFun.variance_sum (fun k _ => hY k)
        (fun i _ j _ hij => (hi.indepFun hij).comp hgm hgm),
      Finset.sum_congr rfl fun k _ => (hYid k).variance_eq]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change _ * (_ * Var[fun ω => X 0 ω a * X 0 ω b; P]) = _
    field_simp

lemma prob (hi : iIndepFun X P) (hid : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hm : ∀ a, MemLp (fun ω => X 0 ω a) 4 P) {S : Fin d → Fin d → ℝ}
    (hS : ∀ a b, S a b = ∫ ω, X 0 ω a * X 0 ω b ∂P) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (E : Set Ω)
    (hE : ∀ ω ∈ E, δ ^ 2 * t ≤ 4 * ∑ a, ∑ b, (sample X n ω a b - S a b) ^ 2) :
    P.real E ≤ 4 * (∑ a, ∑ b, Var[fun ω => X 0 ω a * X 0 ω b; P]) / (n * δ ^ 2 * t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : ∀ a b, Integrable (fun ω => (sample X n ω a b - S a b) ^ 2) P := fun a b => by
    rw [hS a b]; exact (entry hi hid hm hn a b).1
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => 4 * ∑ a, ∑ b, (sample X n ω a b - S a b) ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      change (0 : ℝ) ≤ _
      positivity)
    ((integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b).const_mul 4)
    (δ ^ 2 * t)
  have h2 : ∫ ω, 4 * ∑ a, ∑ b, (sample X n ω a b - S a b) ^ 2 ∂P =
      4 * (∑ a, ∑ b, Var[fun ω => X 0 ω a * X 0 ω b; P]) / n := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b,
      mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hS a b]; exact (entry hi hid hm hn a b).2
  rw [h2] at h1
  have h3 : P.real E ≤
      P.real {ω | δ ^ 2 * t ≤ 4 * ∑ a, ∑ b, (sample X n ω a b - S a b) ^ 2} :=
    measureReal_mono hE
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hn0] at h1
  have h4 : 0 < n * δ ^ 2 * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h4.le]

end PCRate

theorem OMA.solution : type_of% @OMA.S_mo_122963_c2.main := by
  intro Ω _ P _ d X hi hid hm S hS u lam δ hu he hδ n t hn ht
  have hSs : ∀ a b, S a b = S b a := fun a b => by
    rw [hS, hS]; exact MeasureTheory.integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have hBs : ∀ ω a b, OMA.S_mo_122963_c2.sample X n ω a b =
      OMA.S_mo_122963_c2.sample X n ω b a := fun ω a b => by
    simp only [OMA.S_mo_122963_c2.sample, mul_comm]
  constructor
  · intro hg
    refine PCRate.prob hi hid hm hS hδ hn ht _ ?_
    rintro ω ⟨v, hv, htv⟩
    exact (mul_le_mul_of_nonneg_left htv (sq_nonneg δ)).trans
      (PCRate.davis hSs (hBs ω) hδ hu he hg hv)
  · intro hg
    refine PCRate.prob hi hid hm hS hδ hn ht _ ?_
    rintro ω ⟨v, hv, htv⟩
    exact (mul_le_mul_of_nonneg_left htv (sq_nonneg δ)).trans
      (PCRate.davis_last hSs (hBs ω) hδ hu he hg hv)
