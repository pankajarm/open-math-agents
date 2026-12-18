import OMAStatements.S_mo_241744

open scoped BigOperators
open Polynomial

namespace OMA.P_mo_241744

open OMA.S_mo_241744

private lemma natDegree_quadratic_le (a b c : ℂ) :
    (quadratic a b c).natDegree ≤ 2 := by
  unfold quadratic
  refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  · exact le_trans (natDegree_C_mul_le _ _) (by simp)

private lemma natDegree_productVariation_le {k : ℕ} (p : Fin k → Polynomial ℂ)
    (hp : ∀ i, (p i).natDegree ≤ 2) (a b c da db dc : ℂ) :
    (productVariation p (quadratic a b c) (quadratic da db dc)).natDegree ≤ 2 * k := by
  unfold productVariation
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine le_trans (natDegree_prod_le _ _) ?_
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      (if j = i then quadratic da db dc else quadratic a b c - p j).natDegree ≤ 2 := by
    intro j _
    split_ifs
    · exact natDegree_quadratic_le da db dc
    · exact le_trans (natDegree_sub_le _ _) (max_le (natDegree_quadratic_le a b c) (hp j))
  calc
    ∑ j : Fin k, (if j = i then quadratic da db dc else quadratic a b c - p j).natDegree
        ≤ ∑ _j : Fin k, 2 := Finset.sum_le_sum hle
    _ = 2 * k := by simp [mul_comm]

private lemma part1 (k : ℕ) (hk : 0 < k) (p : Fin k → Polynomial ℂ)
    (a b c : ℂ) (x y : Polynomial ℂ)
    (hp : ∀ i, (p i).natDegree ≤ 2)
    (hxdeg : x.natDegree = k) (hydeg : y.natDegree = k) (hcop : IsCoprime x y)
    (_hxy : x * y = ∏ i : Fin k, (quadratic a b c - p i))
    (da db dc dA : ℂ) :
    ∃! dxy : Polynomial ℂ × Polynomial ℂ,
      dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧
      dxy.1.coeff k = dA ∧
      y * dxy.1 + x * dxy.2 =
        productVariation p (quadratic a b c) (quadratic da db dc) := by
  let R := productVariation p (quadratic a b c) (quadratic da db dc)
  have hRdeg : R.natDegree ≤ 2 * k := natDegree_productVariation_le p hp a b c da db dc
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hxdeg
    omega
  have hxlc : x.coeff k ≠ 0 := by
    rw [← hxdeg]
    exact leadingCoeff_ne_zero.mpr hxne
  rcases hcop with ⟨u, v, huv⟩
  let q := (v * R) / x
  let r := (v * R) % x
  have hdiv : r + x * q = v * R := by
    simpa [mul_comm] using EuclideanDomain.mod_add_div' (v * R) x
  have hrdeg : r = 0 ∨ r.natDegree < k := by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      rw [← hxdeg]
      exact Polynomial.natDegree_mod_lt (v * R) (by omega)
  have hrcoeff : r.coeff k = 0 := by
    rcases hrdeg with hr0 | hrlt
    · simp [hr0]
    · exact coeff_eq_zero_of_natDegree_lt hrlt
  let lam : ℂ := dA / x.coeff k
  let dx : Polynomial ℂ := r + C lam * x
  let dy : Polynomial ℂ := u * R + (q - C lam) * y
  have hdxdeg : dx.natDegree ≤ k := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · rcases hrdeg with hr0 | hrlt
      · simp [hr0]
      · exact hrlt.le
    · exact le_trans (natDegree_C_mul_le _ _) hxdeg.le
  have hdxcoeff : dx.coeff k = dA := by
    simp only [dx, coeff_add, hrcoeff, zero_add, coeff_C_mul, lam]
    exact div_mul_cancel₀ dA hxlc
  have heq : y * dx + x * dy = R := by
    have h1 : y * dx + x * dy = y * (r + x * q) + x * (u * R) := by
      dsimp [dx, dy]; ring
    rw [h1, hdiv]
    calc
      y * (v * R) + x * (u * R) = (u * x + v * y) * R := by ring
      _ = 1 * R := by rw [huv]
      _ = R := one_mul R
  have hdydeg : dy.natDegree ≤ k := by
    by_cases hdy0 : dy = 0
    · simp [hdy0]
    · have hprod : x * dy = R - y * dx := eq_sub_of_add_eq' heq
      have hprod_deg : (x * dy).natDegree ≤ 2 * k := by
        rw [hprod]
        refine le_trans (natDegree_sub_le _ _) (max_le hRdeg ?_)
        exact le_trans (natDegree_mul_le) (by omega)
      rw [natDegree_mul hxne hdy0, hxdeg] at hprod_deg
      omega
  refine ⟨(dx, dy), ⟨hdxdeg, hdydeg, hdxcoeff, heq⟩, ?_⟩
  rintro ⟨dx', dy'⟩ ⟨hdx'deg, _, hdx'coeff, heq'⟩
  have hdiff : y * (dx' - dx) + x * (dy' - dy) = 0 := by
    linear_combination heq' - heq
  have hdvd : x ∣ y * (dx' - dx) := by
    refine ⟨-(dy' - dy), ?_⟩
    linear_combination hdiff
  have hdvd_dx : x ∣ (dx' - dx) := by
    rcases hdvd with ⟨w0, hw0⟩
    refine ⟨u * (dx' - dx) + v * w0, ?_⟩
    calc
      dx' - dx = (u * x + v * y) * (dx' - dx) := by rw [huv, one_mul]
      _ = u * x * (dx' - dx) + v * (y * (dx' - dx)) := by ring
      _ = u * x * (dx' - dx) + v * (x * w0) := by rw [hw0]
      _ = x * (u * (dx' - dx) + v * w0) := by ring
  rcases hdvd_dx with ⟨w, hw⟩
  have hw0 : w = 0 := by
    by_contra hwn
    have hdeg_eq : (dx' - dx).natDegree = k + w.natDegree := by
      rw [hw, natDegree_mul hxne hwn, hxdeg]
    have hdeg_le : (dx' - dx).natDegree ≤ k :=
      le_trans (natDegree_sub_le _ _) (max_le hdx'deg hdxdeg)
    have hcoeff0 : (dx' - dx).coeff k = 0 := by
      rw [coeff_sub, hdx'coeff, hdxcoeff, sub_self]
    have hdx_ne : dx' - dx ≠ 0 := by
      rw [hw]; exact mul_ne_zero hxne hwn
    have hlc : (dx' - dx).coeff (dx' - dx).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr hdx_ne
    have hdeg_k : (dx' - dx).natDegree = k := by omega
    rw [hdeg_k] at hlc
    exact hlc hcoeff0
  have hdx_eq : dx' = dx := by
    rw [hw0, mul_zero] at hw
    exact sub_eq_zero.mp hw
  have hdy_eq : dy' = dy := by
    rw [hdx_eq, sub_self, mul_zero, zero_add] at hdiff
    have := (mul_eq_zero.mp hdiff).resolve_left hxne
    exact sub_eq_zero.mp this
  exact Prod.ext hdx_eq hdy_eq

private lemma hasDerivAt_normSq_sub (a : ℝ → ℂ) (a₀ : ℂ) (t : ℝ) (da : ℂ)
    (ha : HasDerivAt a da t) :
    HasDerivAt (fun s => Complex.normSq (a s - a₀))
      (2 * ((a t - a₀).re * da.re + (a t - a₀).im * da.im)) t := by
  have hsub : HasDerivAt (fun s => a s - a₀) da t := ha.sub_const a₀
  have hre : HasDerivAt (fun s => (a s - a₀).re) da.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsub
  have him : HasDerivAt (fun s => (a s - a₀).im) da.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hsub
  have hsq : HasDerivAt (fun s => (a s - a₀).re * (a s - a₀).re + (a s - a₀).im * (a s - a₀).im)
      ((da.re * (a t - a₀).re + (a t - a₀).re * da.re) +
        (da.im * (a t - a₀).im + (a t - a₀).im * da.im)) t :=
    (hre.mul hre).add (him.mul him)
  convert hsq using 1
  · ext s; simp [Complex.normSq_apply]
  · ring

private lemma delta_pos_and_add_pos (a a₀ : ℂ) (b b₀ : ℝ) (hne : a ≠ a₀) :
    0 < delta a a₀ b b₀ ∧ 0 < b - b₀ + delta a a₀ b b₀ := by
  have hns : 0 < Complex.normSq (a - a₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hrad : 0 < (b - b₀) ^ 2 + Complex.normSq (a - a₀) := by positivity
  have hdel : 0 < delta a a₀ b b₀ := Real.sqrt_pos.mpr hrad
  refine ⟨hdel, ?_⟩
  have hlt : |b - b₀| < delta a a₀ b b₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have habs : -(b - b₀) ≤ |b - b₀| := neg_le_abs _
  linarith

private lemma hasDerivAt_delta (a : ℝ → ℂ) (a₀ : ℂ) (b : ℝ → ℝ) (b₀ t : ℝ)
    (da : ℂ) (db : ℝ) (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (hne : a t ≠ a₀) :
    HasDerivAt (fun s => delta (a s) a₀ (b s) b₀)
      (((b t - b₀) * db + (a t - a₀).re * da.re + (a t - a₀).im * da.im) /
        delta (a t) a₀ (b t) b₀) t := by
  have hns : 0 < Complex.normSq (a t - a₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hrad : (b t - b₀) ^ 2 + Complex.normSq (a t - a₀) ≠ 0 := by positivity
  have hbsub : HasDerivAt (fun s => b s - b₀) db t := hb.sub_const b₀
  have hbsq : HasDerivAt (fun s => (b s - b₀) ^ 2) (2 * (b t - b₀) * db) t := by
    have h1 := (hbsub.mul hbsub).congr_deriv
      (by ring : db * (b t - b₀) + (b t - b₀) * db = 2 * (b t - b₀) * db)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [sq])
  have hinner : HasDerivAt (fun s => (b s - b₀) ^ 2 + Complex.normSq (a s - a₀))
      (2 * (b t - b₀) * db + 2 * ((a t - a₀).re * da.re + (a t - a₀).im * da.im)) t :=
    hbsq.add (hasDerivAt_normSq_sub a a₀ t da ha)
  have hsqrt := hinner.sqrt hrad
  refine hsqrt.congr_deriv ?_
  have hdel_ne : Real.sqrt ((b t - b₀) ^ 2 + Complex.normSq (a t - a₀)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  change (2 * (b t - b₀) * db + 2 * ((a t - a₀).re * da.re + (a t - a₀).im * da.im)) /
      (2 * Real.sqrt ((b t - b₀) ^ 2 + Complex.normSq (a t - a₀))) =
    ((b t - b₀) * db + (a t - a₀).re * da.re + (a t - a₀).im * da.im) /
      Real.sqrt ((b t - b₀) ^ 2 + Complex.normSq (a t - a₀))
  field_simp [hdel_ne]
  ring

private lemma part2 (k : ℕ) (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a A : ℝ → ℂ) (b : ℝ → ℝ) (t : ℝ) (da dA : ℂ) (db : ℝ)
    (ha : HasDerivAt a da t) (hA : HasDerivAt A dA t) (hb : HasDerivAt b db t)
    (hne : ∀ i, a t ≠ a₀ i)
    (hloc : ∀ᶠ s in nhds t, Complex.normSq (A s) =
      ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) :
    let sum := ∑ i : Fin k,
      (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) /
        (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i))
    (2 * dA / A t).re = sum ∧
      sum = gamma a₀ b₀ (a t) (b t) * db + (deltaCoefficient a₀ b₀ (a t) (b t) * da).re := by
  intro sum
  have hpos : ∀ i, 0 < delta (a t) (a₀ i) (b t) (b₀ i) ∧
      0 < b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i) :=
    fun i => delta_pos_and_add_pos (a t) (a₀ i) (b t) (b₀ i) (hne i)
  have hdel_deriv : ∀ i, HasDerivAt (fun s => delta (a s) (a₀ i) (b s) (b₀ i))
      (((b t - b₀ i) * db + (a t - a₀ i).re * da.re + (a t - a₀ i).im * da.im) /
        delta (a t) (a₀ i) (b t) (b₀ i)) t :=
    fun i => hasDerivAt_delta a (a₀ i) b (b₀ i) t da db ha hb (hne i)
  have hfactor : ∀ i, HasDerivAt (fun s => b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))
      (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) t := by
    intro i
    rw [(hdel_deriv i).deriv]
    exact (hb.sub_const (b₀ i)).add (hdel_deriv i)
  have hprod : HasDerivAt (fun s => ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i)))
      (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j))) *
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t)) t := by
    have hp := HasDerivAt.finsetProd (u := Finset.univ)
      (f := fun i s => b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))
      (fun i _ => hfactor i)
    exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)).congr_deriv
      (by simp [smul_eq_mul])
  have hA_normSq : HasDerivAt (fun s => Complex.normSq (A s))
      (2 * ((A t).re * dA.re + (A t).im * dA.im)) t := by
    simpa using hasDerivAt_normSq_sub A 0 t dA hA
  have hA_eq_t : Complex.normSq (A t) =
      ∏ i : Fin k, (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i)) :=
    hloc.self_of_nhds
  have hA_pos : 0 < Complex.normSq (A t) := by
    rw [hA_eq_t]
    exact Finset.prod_pos (fun i _ => (hpos i).2)
  have hderiv_eq : 2 * ((A t).re * dA.re + (A t).im * dA.im) =
      ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j))) *
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) := by
    have hsame : HasDerivAt (fun s => Complex.normSq (A s))
        (∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j))) *
          (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t)) t :=
      hprod.congr_of_eventuallyEq hloc
    exact hA_normSq.unique hsame
  constructor
  · have hre : (2 * dA / A t).re =
        (2 * ((A t).re * dA.re + (A t).im * dA.im)) / Complex.normSq (A t) := by
      simp [Complex.div_re]
      ring
    rw [hre, hderiv_eq, hA_eq_t, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hsplit : ∏ j : Fin k, (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j)) =
        (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i)) *
          ∏ j ∈ Finset.univ.erase i, (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hprod_ne : (∏ j ∈ Finset.univ.erase i,
        (b t - b₀ j + delta (a t) (a₀ j) (b t) (b₀ j))) ≠ 0 :=
      (Finset.prod_pos (fun j _ => (hpos j).2)).ne'
    have hf_ne : (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i)) ≠ 0 := (hpos i).2.ne'
    rw [hsplit]
    field_simp
  · dsimp [sum, gamma, deltaCoefficient]
    rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hdel_deriv i).deriv]
    set Δ := delta (a t) (a₀ i) (b t) (b₀ i)
    set β := b t - b₀ i
    have hΔ_pos : 0 < Δ := (hpos i).1
    have hβΔ_pos : 0 < β + Δ := (hpos i).2
    have hns_pos : 0 < Complex.normSq (a t - a₀ i) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr (hne i))
    have hΔ_sq : Δ ^ 2 = β ^ 2 + Complex.normSq (a t - a₀ i) :=
      Real.sq_sqrt (by positivity)
    have hdiff_sq : (β + Δ) * (Δ - β) = Complex.normSq (a t - a₀ i) := by
      nlinarith
    have hre_term : (((↑((Δ - β) / Δ) : ℂ) / (a t - a₀ i)) * da).re =
        ((Δ - β) / Δ) * ((da.re * (a t - a₀ i).re + da.im * (a t - a₀ i).im) /
          Complex.normSq (a t - a₀ i)) := by
      have h1 : (((↑((Δ - β) / Δ) : ℂ) / (a t - a₀ i)) * da) =
          (↑((Δ - β) / Δ) : ℂ) * (da / (a t - a₀ i)) := by ring
      rw [h1, Complex.re_ofReal_mul, Complex.div_re]
      ring
    rw [hre_term]
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    have hβΔ_ne : β + Δ ≠ 0 := hβΔ_pos.ne'
    have hns_ne : Complex.normSq (a t - a₀ i) ≠ 0 := hns_pos.ne'
    field_simp
    rw [← hdiff_sq]
    ring

end OMA.P_mo_241744

theorem OMA.solution : type_of% @OMA.S_mo_241744.main :=
  ⟨OMA.P_mo_241744.part1, OMA.P_mo_241744.part2⟩
