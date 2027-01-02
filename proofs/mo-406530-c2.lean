import OMAStatements.S_mo_406530_c2
import Mathlib

/-! Diagonalise `h` at each point; then `⟨Rm(h), h⟩ = ∑ μ_a μ_b K_ab` with `K_ab` the sectional curvatures. -/

namespace P406530
open OMA.S_mo_406530_c2 MeasureTheory

lemma sw {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ i, ∑ k, ∑ j, ∑ l, F a i k j l = ∑ i, ∑ k, ∑ j, ∑ l, ∑ a, F a i k j l := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

lemma diag {n : ℕ} (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) :
    ∃ (m : Fin n → ℝ) (U : Fin n → Fin n → ℝ), (∀ i j, h i j = ∑ a, m a * (U a i * U a j)) ∧
      (∀ a b, ∑ i, U a i * U b i = if a = b then 1 else 0) ∧
      (∀ i j, ∑ a, U a i * U a j = if i = j then 1 else 0) := by
  have hA : (Matrix.of h).IsHermitian := by
    ext i j; simp [hs i j]
  have hU1 : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self _
  have hU2 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self _
  have hsp := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  generalize (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = V at hU1 hU2 hsp
  refine ⟨hA.eigenvalues, fun a i => V i a, fun i j => ?_, fun a b => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun hsp i) j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.star_apply, star_trivial, Function.comp] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp; ring
  · have := congrFun (congrFun hU1 a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have := congrFun (congrFun hU2 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

variable {n : ℕ} {R : Fin n → Fin n → Fin n → Fin n → ℝ} {h : Fin n → Fin n → ℝ} {m : Fin n → ℝ}
  {U : Fin n → Fin n → ℝ}

lemma act_inn (hd : ∀ i j, h i j = ∑ a, m a * (U a i * U a j)) :
    inn (act R h) h = ∑ a, ∑ b, m a * m b * sec R (U a) (U b) := by
  have e : ∀ a b, m a * m b * sec R (U a) (U b)
      = ∑ i, ∑ k, ∑ j, ∑ l, m a * m b * (R i k j l * (U a i * U b k * U a j * U b l)) := by
    intro a b; simp only [sec, Finset.mul_sum]
  simp only [e]
  have e2 : ∀ a, ∑ b, ∑ i, ∑ k, ∑ j, ∑ l, m a * m b * (R i k j l * (U a i * U b k * U a j * U b l))
      = ∑ i, ∑ k, ∑ j, ∑ l, ∑ b, m a * m b * (R i k j l * (U a i * U b k * U a j * U b l)) := fun a => sw _
  simp only [e2]
  rw [sw]
  simp only [inn, act, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd k l, hd i j, mul_assoc, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma row (hR : EinsteinCurv R) (h1 : ∀ a b, ∑ i, U a i * U b i = if a = b then (1 : ℝ) else 0)
    (h2 : ∀ i j, ∑ a, U a i * U a j = if i = j then (1 : ℝ) else 0) (a : Fin n) :
    ∑ b, sec R (U a) (U b) = (n : ℝ) - 1 := by
  simp only [sec]
  rw [sw]
  have e : ∀ i k j l, ∑ b, R i k j l * (U a i * U b k * U a j * U b l)
      = if k = l then R i k j l * (U a i * U a j) else 0 := by
    intro i k j l
    have : ∑ b, R i k j l * (U a i * U b k * U a j * U b l)
        = R i k j l * (U a i * U a j) * ∑ b, U b k * U b l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [this, h2]; split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e3 : ∀ i, ∑ k, ∑ j, R i k j k * (U a i * U a j) = ((n : ℝ) - 1) * (U a i * U a i) := by
    intro i
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hR.2.2.2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [e3, ← Finset.mul_sum, h1]
  simp

lemma pair (hR : EinsteinCurv R) (i k j l : Fin n) : R i k j l = R k i l j := by
  rw [hR.1 i k j l, hR.2.1 k i j l]; ring

lemma sec_symm (hR : EinsteinCurv R) (x y : Fin n → ℝ) : sec R x y = sec R y x := by
  simp only [sec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pair hR i k j l]; ring

lemma inn_self (hd : ∀ i j, h i j = ∑ a, m a * (U a i * U a j))
    (h1 : ∀ a b, ∑ i, U a i * U b i = if a = b then (1 : ℝ) else 0) : inn h h = ∑ a, m a ^ 2 := by
  have e : ∀ i j, h i j * h i j = ∑ a, ∑ b, m a * m b * ((U a i * U b i) * (U a j * U b j)) := by
    intro i j
    conv_lhs => rw [hd i j]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [inn, e]
  have e2 : ∑ i, ∑ j, ∑ a, ∑ b, m a * m b * ((U a i * U b i) * (U a j * U b j))
      = ∑ a, ∑ b, m a * m b * ((∑ i, U a i * U b i) * (∑ j, U a j * U b j)) := by
    have : ∀ a b, m a * m b * ((∑ i, U a i * U b i) * (∑ j, U a j * U b j))
        = ∑ i, ∑ j, m a * m b * ((U a i * U b i) * (U a j * U b j)) := by
      intro a b; rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
    simp only [this]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, m a * m b * ((U a i * U b i) * (U a j * U b j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, m a * m b * ((U a i * U b i) * (U a j * U b j)) := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, m a * m b * ((U a i * U b i) * (U a j * U b j)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [e2]
  simp only [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [pow_two]

lemma trace_eq (hd : ∀ i j, h i j = ∑ a, m a * (U a i * U a j))
    (h1 : ∀ a b, ∑ i, U a i * U b i = if a = b then (1 : ℝ) else 0) (ht : ∑ i, h i i = 0) : ∑ a, m a = 0 := by
  rw [← ht]
  simp only [hd]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h1]; simp

/-- the bounds on the curvature term -/
lemma bounds (hR : EinsteinCurv R) (hs : ∀ i j, h i j = h j i) (ht : ∑ i, h i i = 0) :
    (∀ κ : ℝ, (∀ x y, κ * area x y ≤ sec R x y) → inn (act R h) h ≤ ((n : ℝ) - 1 - n * κ) * inn h h) ∧
    (∀ K : ℝ, (∀ x y, sec R x y ≤ K * area x y) → inn (act R h) h ≤ (((n : ℝ) - 2) * K - (n - 1)) * inn h h) := by
  obtain ⟨m, U, hd, h1, h2⟩ := diag h hs
  have t := trace_eq hd h1 ht
  rw [act_inn hd, inn_self hd h1]
  have ar : ∀ a b, area (U a) (U b) = if a = b then 0 else 1 := by
    intro a b
    have e : ∀ c, ∑ i, U c i ^ 2 = 1 := by intro c; simpa [pow_two] using h1 c c
    rw [area, e, e, h1]; split_ifs <;> simp
  set K' : Fin n → Fin n → ℝ := fun a b => sec R (U a) (U b) with hK'
  have r1 : ∀ a, ∑ b, K' a b = (n : ℝ) - 1 := row hR h1 h2
  have sy : ∀ a b, K' a b = K' b a := fun a b => sec_symm hR _ _
  have s1 : ∑ a, ∑ b, m a ^ 2 * K' a b = ((n : ℝ) - 1) * ∑ a, m a ^ 2 := by
    simp only [← Finset.mul_sum, r1]; rw [← Finset.sum_mul]; ring
  have s2 : ∑ a, ∑ b, m b ^ 2 * K' a b = ((n : ℝ) - 1) * ∑ a, m a ^ 2 := by
    rw [Finset.sum_comm, ← s1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sy]
  have q0 : ∑ a, ∑ b, m a * m b = 0 := by rw [← Finset.sum_mul_sum, t, zero_mul]
  have q1 : ∑ a : Fin n, ∑ _b : Fin n, m a ^ 2 = n * ∑ a, m a ^ 2 := by
    simp [Finset.mul_sum]
  have q2 : ∑ _a : Fin n, ∑ b : Fin n, m b ^ 2 = n * ∑ a, m a ^ 2 := by simp
  constructor
  · intro κ hk
    have hk' : ∀ a b, κ * (m a - m b) ^ 2 ≤ K' a b * (m a - m b) ^ 2 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have := hk (U a) (U b)
        rw [ar, if_neg hab, mul_one] at this
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have S := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hk' a b
    have l : ∑ a, ∑ b, κ * (m a - m b) ^ 2 = κ * (2 * n * ∑ a, m a ^ 2) := by
      have : ∀ a b, κ * (m a - m b) ^ 2 = κ * m a ^ 2 + κ * m b ^ 2 - 2 * κ * (m a * m b) := by intros; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := κ), ← Finset.mul_sum (a := 2 * κ), q0, q1, q2]
      ring
    have r : ∑ a, ∑ b, K' a b * (m a - m b) ^ 2
        = 2 * (((n : ℝ) - 1) * ∑ a, m a ^ 2) - 2 * ∑ a, ∑ b, m a * m b * K' a b := by
      have : ∀ a b, K' a b * (m a - m b) ^ 2 = m a ^ 2 * K' a b + m b ^ 2 * K' a b - 2 * (m a * m b * K' a b) := by
        intros; ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), s1, s2]
      ring
    rw [l, r] at S
    linarith
  · intro K hk
    have hk' : ∀ a b, K' a b * (m a + m b) ^ 2 ≤ K * (m a + m b) ^ 2 - if a = b then K * (4 * m a ^ 2) else 0 := by
      intro a b
      have := hk (U a) (U b)
      rw [ar] at this
      by_cases hab : a = b
      · subst hab
        simp only [if_true, mul_zero] at this ⊢
        have h3 := mul_le_mul_of_nonneg_right this (sq_nonneg (m a + m a))
        change K' a a * _ ≤ _ at h3
        nlinarith
      · rw [if_neg hab, mul_one] at this
        rw [if_neg hab, sub_zero]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have S := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hk' a b
    have l : ∑ a, ∑ b, (K * (m a + m b) ^ 2 - if a = b then K * (4 * m a ^ 2) else 0)
        = K * (2 * n * ∑ a, m a ^ 2) - 4 * K * ∑ a, m a ^ 2 := by
      have : ∀ a b, (K * (m a + m b) ^ 2 - if a = b then K * (4 * m a ^ 2) else 0)
          = K * m a ^ 2 + K * m b ^ 2 + 2 * K * (m a * m b) - if a = b then 4 * K * m a ^ 2 else 0 := by
        intro a b; split_ifs <;> ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum (a := K), ← Finset.mul_sum (a := 2 * K), ← Finset.mul_sum (a := 4 * K), q0, q1, q2]
      ring
    have r : ∑ a, ∑ b, K' a b * (m a + m b) ^ 2
        = 2 * (((n : ℝ) - 1) * ∑ a, m a ^ 2) + 2 * ∑ a, ∑ b, m a * m b * K' a b := by
      have : ∀ a b, K' a b * (m a + m b) ^ 2 = m a ^ 2 * K' a b + m b ^ 2 * K' a b + 2 * (m a * m b * K' a b) := by
        intros; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), s1, s2]
      ring
    rw [l, r] at S
    linarith

lemma inn_eq (D : Fin n → Fin n → ℝ) (c lam : ℝ)
    (e : ∀ i j, D i j - 2 * act R h i j + c * h i j = lam * h i j) :
    inn D h = 2 * inn (act R h) h + (lam - c) * inn h h := by
  simp only [inn, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination h i j * e i j

lemma final {M : Type} [MeasurableSpace M] (μ : Measure M) {R : M → Fin n → Fin n → Fin n → Fin n → ℝ}
    {D h : M → Fin n → Fin n → ℝ} {lam : ℝ} (hE : Eigen μ R D h lam) (B c : ℝ)
    (hB : ∀ x, inn (act (R x) (h x)) (h x) ≤ B * inn (h x) (h x)) (hc : c = 2 * ((n : ℝ) - 1) - 2 * B) : c ≤ lam := by
  obtain ⟨_, _, i1, p1, i2, p2, e⟩ := hE
  have key : ∀ x, inn (D x) (h x) ≤ (lam - c) * inn (h x) (h x) := by
    intro x
    rw [inn_eq (D x) _ lam (e x)]
    have := hB x
    rw [hc]; linarith
  have := integral_mono i2 (i1.const_mul (lam - c)) key
  rw [integral_const_mul] at this
  by_contra hcon
  push Not at hcon
  have : (lam - c) * ∫ x, inn (h x) (h x) ∂μ < 0 := mul_neg_of_neg_of_pos (by linarith) p1
  linarith

lemma dsum (f : Fin n → ℝ) (i : Fin n) : ∑ k, (if i = k then (1 : ℝ) else 0) * f k = f i := by simp

lemma sphere_act (h : Fin n → Fin n → ℝ) (i j : Fin n) :
    act (sphere n) h i j = (if i = j then ∑ k, h k k else 0) - h j i := by
  simp only [act, sphere, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · split_ifs <;> simp
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma sphere_sec (x y : Fin n → ℝ) : sec (sphere n) x y = area x y := by
  have e : sec (sphere n) x y = ∑ i, ∑ k, ∑ j, ∑ l,
      ((if i = j then (if k = l then x i * y k * x j * y l else 0) else 0)
        - (if i = l then (if k = j then x i * y k * x j * y l else 0) else 0)) := by
    simp only [sec, sphere]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  rw [e, area, Finset.sum_mul_sum, pow_two, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
    simp; ring
  · rw [Finset.sum_eq_single k (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
    simp; ring

/-- curvature of the product of two 2-spheres of curvature 3 -/
def prodR (i k j l : Fin 4) : ℝ :=
  if i.1 / 2 = k.1 / 2 ∧ i.1 / 2 = j.1 / 2 ∧ i.1 / 2 = l.1 / 2 then 3 * sphere 4 i k j l else 0

def prodh (i j : Fin 4) : ℝ := if i = j then (if i.1 / 2 = 0 then 1 else -1) else 0

end P406530

open P406530 OMA.S_mo_406530_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406530_c2.main := by
  refine ⟨?_, ?_, prodR, prodh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ μ n R D h lam hR hE
    refine ⟨fun κ hk => ?_, fun K hk => ?_⟩
    · exact final μ hE _ _ (fun x => (bounds (hR x) (hE.1 x) (hE.2.1 x)).1 κ (hk x)) (by ring)
    · exact final μ hE _ _ (fun x => (bounds (hR x) (hE.1 x) (hE.2.1 x)).2 K (hk x)) (by ring)
  · intro n
    refine ⟨⟨?_, ?_, ?_, ?_⟩, sphere_sec, ?_⟩
    · intro i k j l; simp only [sphere]; ring
    · intro i k j l; simp only [sphere]; ring
    · intro i k j l; simp only [sphere, eq_comm (a := k) (b := i), eq_comm (a := j) (b := i), eq_comm (a := k) (b := j)]; ring
    · intro i j
      have := sphere_act (n := n) (fun k l => if k = l then 1 else 0) i j
      simp only [act, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      rw [this]; by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro h hs ht i j
      rw [sphere_act, ht, hs j i]; simp; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i k j l; fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [prodR, sphere]
    · intro i k j l; fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [prodR, sphere]
    · intro i k j l; fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [prodR, sphere]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [prodR, sphere, Fin.sum_univ_four] <;> norm_num
  · intro x y
    have : sec prodR x y = 3 * (x 0 * y 1 - x 1 * y 0) ^ 2 + 3 * (x 2 * y 3 - x 3 * y 2) ^ 2 := by
      simp [sec, prodR, sphere, Fin.sum_univ_four]; ring
    rw [this]; positivity
  · intro i j; fin_cases i <;> fin_cases j <;> simp [prodh]
  · simp [prodh, Fin.sum_univ_four]
  · intro h0
    have := congrFun (congrFun h0 0) 0
    simp [prodh] at this
  · intro i j; fin_cases i <;> fin_cases j <;> simp [act, prodR, prodh, sphere, Fin.sum_univ_four] <;> norm_num
