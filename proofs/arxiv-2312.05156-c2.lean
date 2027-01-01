import OMAStatements.S_arxiv_2312_05156_c2
import Mathlib

namespace LTI2312
open OMA.S_arxiv_2312_05156_c2 Filter Topology Polynomial

/-- Every state-space controller at rest satisfies one polynomial relation `P U = Q Y`. -/
theorem io_relation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B C : Fin d → ℝ) (D : ℝ) :
    ∃ P Q : ℝ[X], P ≠ 0 ∧ ∀ (y : ℕ → ℝ) (z : ℕ → Fin d → ℝ), z 0 = 0 →
      (∀ t, z (t + 1) = A.mulVec (z t) + y t • B) →
      (P : PowerSeries ℝ) * PowerSeries.mk (fun t => dotProduct C (z t) + D * y t) =
        (Q : PowerSeries ℝ) * PowerSeries.mk y := by
  let φ : ℝ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  let M : Matrix (Fin d) (Fin d) ℝ[X] := 1 - (X : ℝ[X]) • A.map Polynomial.C
  let v : Fin d → ℝ[X] := M.adjugate.mulVec fun j => Polynomial.C (B j)
  refine ⟨M.det, X * (∑ i, Polynomial.C (C i) * v i) + Polynomial.C D * M.det, ?_, ?_⟩
  · intro h
    have h1 : (Polynomial.evalRingHom (0 : ℝ)) M.det = 1 := by
      rw [RingHom.map_det]
      have : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix M = 1 := by
        ext i j
        simp [M, Matrix.one_apply, apply_ite (Polynomial.eval (0 : ℝ))]
      rw [this, Matrix.det_one]
    rw [h] at h1
    simp at h1
  · intro y z hz0 hz
    let Z : Fin d → PowerSeries ℝ := fun i => PowerSeries.mk fun t => z t i
    let Y : PowerSeries ℝ := PowerSeries.mk y
    have e1 : (φ.mapMatrix M).mulVec Z = fun j => (PowerSeries.X * Y) * φ (Polynomial.C (B j)) := by
      have hM : φ.mapMatrix M = 1 - (PowerSeries.X : PowerSeries ℝ) • A.map (PowerSeries.C (R := ℝ)) := by
        ext1 i j
        simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, map_sub,
          Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply]
        congr 1
        · split_ifs <;> simp
        · simp [φ]
      rw [hM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      funext i
      ext t
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, φ,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, PowerSeries.coeff_mul_C]
      cases t with
      | zero => simp [Z, hz0]
      | succ t =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        simp only [Z, Y, PowerSeries.coeff_mk, hz, Matrix.mulVec, dotProduct, Matrix.map_apply,
          map_sum, PowerSeries.coeff_C_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have e2 : ∀ i, φ M.det * Z i = (PowerSeries.X * Y) * φ (v i) := by
      intro i
      have h := congrArg (fun u => (φ.mapMatrix M).adjugate.mulVec u) e1
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h
      have h := congrFun h i
      rw [Pi.smul_apply, smul_eq_mul, ← RingHom.map_det] at h
      rw [h, ← RingHom.map_adjugate]
      simp only [v, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e3 : PowerSeries.mk (fun t => dotProduct C (z t) + D * y t) =
        ∑ i, φ (Polynomial.C (C i)) * Z i + φ (Polynomial.C D) * Y := by
      ext t
      simp [φ, Z, Y, dotProduct, PowerSeries.coeff_C_mul]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
    change φ _ * _ = φ _ * Y
    rw [e3, mul_add, Finset.mul_sum]
    simp only [map_add, map_mul, map_sum, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hX : φ X = PowerSeries.X := by simp [φ]
      rw [hX]
      linear_combination φ (Polynomial.C (C i)) * e2 i
    · ring

theorem summable_bdd {s : ℕ → ℝ} {K : ℝ} (hs : ∀ t, |s t| ≤ K) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun t => ‖s t * r ^ t‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
    ((summable_geometric_of_lt_one h0.le h1).mul_left K)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos h0 t)]
  exact mul_le_mul_of_nonneg_right (hs t) (pow_pos h0 t).le

theorem eval_mul_tsum (P : ℝ[X]) {s : ℕ → ℝ} {K : ℝ} (hs : ∀ t, |s t| ≤ K) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) :
    P.eval r * ∑' t, s t * r ^ t =
      ∑' t, PowerSeries.coeff t ((P : PowerSeries ℝ) * PowerSeries.mk s) * r ^ t := by
  have hz : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n * r ^ n = 0 := by
    intro n hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
  have hP : P.eval r = ∑' n, P.coeff n * r ^ n := by
    rw [tsum_eq_sum hz, Polynomial.eval_eq_sum_range]
  have hPs : Summable fun n => ‖P.coeff n * r ^ n‖ :=
    summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1))
      fun n hn => by rw [hz n hn, norm_zero]
  rw [hP, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hPs (summable_bdd hs h0 h1)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, Polynomial.coeff_coe, PowerSeries.coeff_mk]
  ring

/-- If the undisturbed loop from `a ≠ 0` tends to `0`, then near `1` the relation `P U = Q Y` holds with `Y > 0`
and `U` close to `-a`. -/
theorem key {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B C : Fin d → ℝ) (D : ℝ) (P Q : ℝ[X])
    (h : ∀ (y : ℕ → ℝ) (z : ℕ → Fin d → ℝ), z 0 = 0 →
      (∀ t, z (t + 1) = A.mulVec (z t) + y t • B) →
      (P : PowerSeries ℝ) * PowerSeries.mk (fun t => dotProduct C (z t) + D * y t) =
        (Q : PowerSeries ℝ) * PowerSeries.mk y)
    (a : ℝ) (ha : a ≠ 0)
    (hx : Tendsto (fun t => (loop A B C D a 0 t).1) atTop (𝓝 0)) :
    ∃ U Y : ℝ → ℝ, Tendsto U (𝓝[<] 1) (𝓝 (-a)) ∧
      ∀ r, 0 < r → r < 1 → 0 < Y r ∧ P.eval r * U r = Q.eval r * Y r := by
  set x : ℕ → ℝ := fun t => (loop A B C D a 0 t).1 with hxdef
  set u : ℕ → ℝ := fun t => control C D (loop A B C D a 0 t) with hu
  have hstep : ∀ t, u t = x (t + 1) - x t := by
    intro t
    simp [hxdef, hu, loop]
  have hx0 : x 0 = a := rfl
  obtain ⟨K, hK⟩ : ∃ K, ∀ t, |x t| ≤ K := by
    obtain ⟨K, hK⟩ := hx.abs.bddAbove_range
    exact ⟨K, fun t => hK ⟨t, rfl⟩⟩
  have hKu : ∀ t, |u t| ≤ K + K := fun t => by
    rw [hstep]; exact (abs_sub _ _).trans (add_le_add (hK _) (hK _))
  have hKy : ∀ t, |(|x t|)| ≤ K := fun t => by rw [abs_abs]; exact hK t
  refine ⟨fun r => ∑' t, u t * r ^ t, fun r => ∑' t, |x t| * r ^ t, ?_, fun r h0 h1 => ⟨?_, ?_⟩⟩
  · apply Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    have : (fun n => ∑ i ∈ Finset.range n, u i) = fun n => x n - a := by
      funext n
      rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_range_sub, hx0]
    rw [this]
    simpa using hx.sub_const a
  · have hs : Summable fun t => |x t| * r ^ t := (summable_bdd hKy h0 h1).of_norm
    have := hs.le_tsum 0 fun t _ => by positivity
    have h2 : 0 < |x 0| * r ^ 0 := by rw [hx0]; simpa using ha
    exact h2.trans_le this
  · show P.eval r * ∑' t, u t * r ^ t = Q.eval r * ∑' t, |x t| * r ^ t
    rw [eval_mul_tsum P hKu h0 h1, eval_mul_tsum Q hKy h0 h1]
    have := h (fun t => |x t|) (fun t => (loop A B C D a 0 t).2) rfl (fun t => rfl)
    rw [show PowerSeries.mk u = PowerSeries.mk (fun t => dotProduct C (loop A B C D a 0 t).2 +
      D * |x t|) from rfl, this]

theorem part1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B C : Fin d → ℝ) (D : ℝ)
    (h1 : Tendsto (fun t => (loop A B C D 1 0 t).1) atTop (𝓝 0))
    (h2 : Tendsto (fun t => (loop A B C D (-1) 0 t).1) atTop (𝓝 0)) : False := by
  obtain ⟨P, Q, hP, h⟩ := io_relation A B C D
  obtain ⟨U, Y, hU, hY⟩ := key A B C D P Q h 1 one_ne_zero h1
  obtain ⟨U', Y', hU', hY'⟩ := key A B C D P Q h (-1) (by norm_num) h2
  have e1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), U r < 0 := hU.eventually_lt_const (by norm_num)
  have e2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < U' r := hU'.eventually_const_lt (by norm_num)
  have e3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  have e4 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have e5 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∉ (P.roots.toFinset.erase 1 : Finset ℝ) :=
    nhdsWithin_le_nhds ((P.roots.toFinset.erase 1).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp))
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  have hPr : P.eval r ≠ 0 := by
    intro h0
    apply h5
    rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact ⟨h4.ne, h0⟩
  obtain ⟨y1, k1⟩ := hY r h3 h4
  obtain ⟨y2, k2⟩ := hY' r h3 h4
  have : P.eval r * (U r * Y' r - U' r * Y r) = 0 := by linear_combination Y' r * k1 - Y r * k2
  have := (mul_eq_zero.1 this).resolve_left hPr
  have i1 : U r * Y' r < 0 := mul_neg_of_neg_of_pos h1 y2
  have i2 : 0 < U' r * Y r := mul_pos h2 y1
  linarith

theorem tendsto_of_gain {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B C : Fin d → ℝ) (D γ : ℝ)
    (β : ℝ → ℝ) (h : ∀ (x₀ : ℝ) (w : ℕ → ℝ) (N : ℕ),
      ∑ t ∈ Finset.range N,
          ((loop A B C D x₀ w t).1 ^ 2 + control C D (loop A B C D x₀ w t) ^ 2) ≤
        γ ^ 2 * ∑ t ∈ Finset.range N, w t ^ 2 + β x₀) (a : ℝ) :
    Tendsto (fun t => (loop A B C D a 0 t).1) atTop (𝓝 0) := by
  have hs : Summable fun t => (loop A B C D a 0 t).1 ^ 2 := by
    refine summable_of_sum_range_le (c := β a) (fun _ => sq_nonneg _) fun N => ?_
    refine (Finset.sum_le_sum fun t _ => ?_).trans ((h a 0 N).trans (by simp))
    exact le_add_of_nonneg_right (sq_nonneg _)
  have := (hs.tendsto_atTop_zero).sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 this

end LTI2312

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05156_c2.main := by
  intro d A B C D
  refine ⟨fun h => LTI2312.part1 A B C D h.1 h.2, ?_⟩
  rintro ⟨γ, β, h⟩
  exact LTI2312.part1 A B C D (LTI2312.tendsto_of_gain A B C D γ β h 1)
    (LTI2312.tendsto_of_gain A B C D γ β h (-1))
