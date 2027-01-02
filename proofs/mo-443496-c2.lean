import OMAStatements.S_mo_443496_c2
import Mathlib

namespace K443496
open OMA.S_mo_443496_c2

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma memO (x : K) : x ∈ O K ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff]; exact Iff.rfl

lemma red_of (x : K) (h : ‖x‖ ≤ 1) : red x = IsLocalRing.residue (O K) ⟨x, (memO x).2 h⟩ := by
  unfold red; rw [dif_pos ((memO x).2 h)]

lemma nadd {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma nsub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact nadd hx (by rwa [norm_neg])

lemma nmul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma red_add {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x + y) = red x + red y := by
  rw [red_of x hx, red_of y hy, red_of _ (nadd hx hy), ← map_add]; rfl

lemma red_sub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x - y) = red x - red y := by
  rw [red_of x hx, red_of y hy, red_of _ (nsub hx hy), ← map_sub]; rfl

lemma red_mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : red (x * y) = red x * red y := by
  rw [red_of x hx, red_of y hy, red_of _ (nmul hx hy), ← map_mul]; rfl

lemma red_one : red (1 : K) = 1 := by
  rw [red_of 1 (by simp), ← map_one (IsLocalRing.residue (O K))]; rfl

lemma red_zero_iff {x : K} (hx : ‖x‖ ≤ 1) : red x = 0 ↔ ‖x‖ < 1 := by
  rw [red_of x hx, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h1
    have h2 : ‖x‖ = 1 := le_antisymm hx (not_lt.mp h1)
    have h0 : x ≠ 0 := by rintro rfl; simp at h2
    apply h
    refine IsUnit.of_mul_eq_one ⟨x⁻¹, (memO _).2 (by simp [h2])⟩ ?_
    exact Subtype.ext (mul_inv_cancel₀ h0)
  · intro h hu
    obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.1 hu
    have h3 : x * y = 1 := congrArg Subtype.val hxy
    have h4 := (memO y).1 hy
    have h5 : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg x, norm_nonneg y]

lemma red_inv {x : K} (hx : ‖x‖ = 1) : red x⁻¹ = (red x)⁻¹ := by
  have h : red x * red x⁻¹ = 1 := by
    rw [← red_mul hx.le (by simp [hx]), mul_inv_cancel₀ (by rintro rfl; simp at hx), red_one]
  exact (inv_eq_of_mul_eq_one_right h).symm

lemma one_sub {w : K} (h : ‖w‖ < 1) : ‖1 - w‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1:K)) (y := -w)
    (by rw [norm_one, norm_neg]; exact h.ne')
  rw [sub_eq_add_neg, this, norm_one, norm_neg, max_eq_left h.le]

lemma one_sub' {w : K} (h : 1 < ‖w‖) : ‖1 - w‖ = ‖w‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1:K)) (y := -w)
    (by rw [norm_one, norm_neg]; exact h.ne)
  rw [sub_eq_add_neg, this, norm_one, norm_neg, max_eq_right h.le]

lemma coef_bd (q : K) (h1 : ‖q‖ < 1) (c n : ℕ) :
    ‖(c : K) * q ^ (n + 1) / (1 - q ^ (n + 1))‖ ≤ ‖q‖ ^ (n + 1) := by
  have h : ‖q ^ (n + 1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (by omega)
  rw [norm_div, one_sub h, div_one, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one K c)

lemma coef_sum [CompleteSpace K] (q : K) (h1 : ‖q‖ < 1) (c : ℕ → ℕ) :
    Summable (fun n => (c n : K) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  refine Summable.of_norm_bounded (g := fun n => ‖q‖ ^ (n + 1)) ?_ fun n => coef_bd q h1 _ n
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) h1)

lemma coef_tsum (q : K) (h1 : ‖q‖ < 1) (c : ℕ → ℕ) :
    ‖∑' n, (c n : K) * q ^ (n + 1) / (1 - q ^ (n + 1))‖ < 1 := by
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg q)
    fun n => (coef_bd q h1 _ n).trans ?_) h1
  exact pow_le_of_le_one (norm_nonneg _) h1.le (by omega)

lemma term_bd (q u : K) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) (hu : ‖q‖ < ‖u‖) (hu1 : ‖u‖ ≤ 1)
    (hu2 : ‖1 - u‖ = 1) (j : ℕ) (n : ℤ) :
    ‖(q ^ n * u) ^ (j + 1) / (1 - q ^ n * u) ^ (j + 2)‖ ≤ ‖q‖ ^ n.natAbs / ‖u‖ := by
  have hup : 0 < ‖u‖ := h0.trans hu
  have hinv : 1 ≤ 1 / ‖u‖ := by rw [le_div_iff₀ hup]; linarith
  have small : ∀ w : K, ‖w‖ ≤ 1 → ‖1 - w‖ = 1 → ‖w ^ (j + 1) / (1 - w) ^ (j + 2)‖ ≤ ‖w‖ := by
    intro w hw hw1
    rw [norm_div, norm_pow, norm_pow, hw1, one_pow, div_one]
    exact pow_le_of_le_one (norm_nonneg _) hw (by omega)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have hw : ‖q ^ (m : ℤ) * u‖ = ‖q‖ ^ m * ‖u‖ := by simp
    have hqm : ‖q‖ ^ m ≤ 1 := pow_le_one₀ h0.le h1.le
    have hle : ‖q ^ (m : ℤ) * u‖ ≤ 1 := by rw [hw]; exact mul_le_one₀ hqm hup.le hu1
    have h2 : ‖1 - q ^ (m : ℤ) * u‖ = 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hu2
      · apply one_sub; rw [hw]
        have : ‖q‖ ^ m < 1 := pow_lt_one₀ h0.le h1 (by omega)
        nlinarith
    refine (small _ hle h2).trans ?_
    rw [hw, Int.natAbs_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := small u hu1 hu2
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, Int.natAbs_zero, pow_zero]
      linarith
    · have hw : ‖q ^ (-(m : ℤ)) * u‖ = ‖u‖ / ‖q‖ ^ m := by
        rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast]; field_simp
      have hqm : ‖q‖ ^ m ≤ ‖q‖ := pow_le_of_le_one h0.le h1.le (by omega)
      have hgt : 1 < ‖q ^ (-(m : ℤ)) * u‖ := by
        rw [hw, lt_div_iff₀ (by positivity)]; linarith
      rw [norm_div, norm_pow, norm_pow, one_sub' hgt, Int.natAbs_neg, Int.natAbs_natCast]
      have hpos : 0 < ‖q ^ (-(m : ℤ)) * u‖ := by linarith
      have : ‖q ^ (-(m : ℤ)) * u‖ ^ (j + 1) / ‖q ^ (-(m : ℤ)) * u‖ ^ (j + 2)
          = 1 / ‖q ^ (-(m : ℤ)) * u‖ := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
      rw [this, hw]; apply le_of_eq; field_simp

lemma sumg (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable (fun n : ℤ => r ^ n.natAbs) := by
  apply Summable.of_nat_of_neg <;> simpa using summable_geometric_of_lt_one h0 h1

lemma term_sum [CompleteSpace K] (q u : K) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) (hu : ‖q‖ < ‖u‖) (hu1 : ‖u‖ ≤ 1)
    (hu2 : ‖1 - u‖ = 1) (j : ℕ) :
    Summable (fun n : ℤ => (q ^ n * u) ^ (j + 1) / (1 - q ^ n * u) ^ (j + 2)) :=
  Summable.of_norm_bounded ((sumg _ h0.le h1).div_const ‖u‖) fun n => term_bd q u h0 h1 hu hu1 hu2 j n

lemma term_tsum [CompleteSpace K] (q u : K) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) (hu : ‖q‖ < ‖u‖) (hu1 : ‖u‖ ≤ 1)
    (hu2 : ‖1 - u‖ = 1) (j : ℕ) :
    ∃ e : K, ‖e‖ < 1 ∧ ∑' n : ℤ, (q ^ n * u) ^ (j + 1) / (1 - q ^ n * u) ^ (j + 2)
      = u ^ (j + 1) / (1 - u) ^ (j + 2) + e := by
  have hup : 0 < ‖u‖ := h0.trans hu
  refine ⟨∑' n : ℤ, if n = 0 then 0 else (q ^ n * u) ^ (j + 1) / (1 - q ^ n * u) ^ (j + 2), ?_, by
    rw [(term_sum q u h0 h1 hu hu1 hu2 j).tsum_eq_add_tsum_ite 0]
    simp only [zpow_zero, one_mul]⟩
  have hlt : ‖q‖ / ‖u‖ < 1 := by rwa [div_lt_one hup]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (by positivity : 0 ≤ ‖q‖ / ‖u‖) fun n => ?_) hlt
  split_ifs with h
  · rw [norm_zero]; positivity
  · refine (term_bd q u h0 h1 hu hu1 hu2 j n).trans ?_
    gcongr
    exact pow_le_of_le_one h0.le h1.le (by omega)

lemma red_frac (u e : K) (hu1 : ‖u‖ ≤ 1) (hu2 : ‖1 - u‖ = 1) (he : ‖e‖ < 1) (a b : ℕ) :
    ‖u ^ a / (1 - u) ^ b + e‖ ≤ 1 ∧
    red (u ^ a / (1 - u) ^ b + e) = red u ^ a / (1 - red u) ^ b := by
  have rp : ∀ (x : K), ‖x‖ ≤ 1 → ∀ n : ℕ, ‖x ^ n‖ ≤ 1 ∧ red (x ^ n) = red x ^ n := by
    intro x hx n
    induction n with
    | zero => simp [red_one]
    | succ n ih => exact ⟨by rw [pow_succ]; exact nmul ih.1 hx, by rw [pow_succ, red_mul ih.1 hx, ih.2, pow_succ]⟩
  have hi : ‖(1 - u)⁻¹‖ ≤ 1 := by simp [hu2]
  have h3 : ‖u ^ a / (1 - u) ^ b‖ ≤ 1 := by
    rw [div_eq_mul_inv, ← inv_pow]; exact nmul (rp u hu1 a).1 (rp _ hi b).1
  refine ⟨nadd h3 he.le, ?_⟩
  rw [red_add h3 he.le, (red_zero_iff he.le).2 he, add_zero, div_eq_mul_inv, ← inv_pow,
    red_mul (rp u hu1 a).1 (rp _ hi b).1, (rp u hu1 a).2, (rp _ hi b).2, red_inv hu2,
    red_sub (by simp) hu1, red_one, inv_pow, div_eq_mul_inv]

lemma node {F : Type} [Field F] (x y : F) :
    (WeierstrassCurve.Affine.Equation (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve F) x y ∧
      ¬ WeierstrassCurve.Affine.Nonsingular (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve F) x y) ↔ (x = 0 ∧ y = 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  constructor
  · rintro ⟨h, h2⟩
    have h3 : ¬ (1 * y ≠ 3 * x ^ 2 + 2 * 0 * x + 0 ∨ y ≠ -y - 1 * x - 0) := fun h' => h2 ⟨h, h'⟩
    push Not at h3
    obtain ⟨h4, h5⟩ := h3
    have h : y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 0 := h
    have hx : x = 0 := by
      by_contra hx
      have e1 : 6 * x + 1 = 0 := mul_left_cancel₀ hx (by linear_combination h5 - 2 * h4)
      have e2 : 9 * x + 1 = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero 3 hx)
        linear_combination (-1 : F) * h + y * h5 - (y + 3 * x ^ 2) * h4
      have : (1 : F) = 0 := by linear_combination 3 * e1 - 2 * e2
      exact one_ne_zero this
    subst hx
    exact ⟨rfl, by linear_combination h4⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by simp, fun h => ?_⟩
    rcases h.2 with h | h <;> simp at h

lemma oneA [CompleteSpace K] (q : K) (h1 : ‖q‖ < 1) :
    (∀ j, Summable (sTerm j q)) ∧ Summable (a6Term q) ∧ ‖a4 q‖ < 1 ∧ ‖a6 q‖ < 1 ∧
        redCurve q = (⟨1, 0, 0, 0, 0⟩ : WeierstrassCurve (k K)) := by
  have h4 : ‖a4 q‖ < 1 := by
    have h := coef_tsum q h1 (fun n => (n + 1) ^ 3)
    have h5 : ‖(-5 : K)‖ ≤ 1 := by
      rw [norm_neg]; exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 5
    unfold a4; rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h5) h
  have h6 : ‖a6 q‖ < 1 := by
    unfold a6; rw [norm_neg]
    exact coef_tsum q h1 (fun n => (5 * (n + 1) ^ 3 + 7 * (n + 1) ^ 5) / 12)
  refine ⟨fun j => coef_sum q h1 (fun n => (n + 1) ^ j), coef_sum q h1 _, h4, h6, ?_⟩
  unfold redCurve
  rw [(red_zero_iff h4.le).2 h4, (red_zero_iff h6.le).2 h6]

lemma twoA [CompleteSpace K] (q u : K) (h0 : 0 < ‖q‖) (h1 : ‖q‖ < 1) (hu : ‖q‖ < ‖u‖) (hu1 : ‖u‖ ≤ 1)
    (hu2 : ‖1 - u‖ = 1) :
    Summable (xTerm q u) ∧ Summable (yTerm q u) ∧ ‖tateX q u‖ ≤ 1 ∧ ‖tateY q u‖ ≤ 1 ∧
        red (tateX q u) = red u / (1 - red u) ^ 2 ∧ red (tateY q u) = red u ^ 2 / (1 - red u) ^ 3 := by
  have hs := coef_tsum q h1 (fun n => (n + 1) ^ 1)
  change ‖∑' n, sTerm 1 q n‖ < 1 at hs
  obtain ⟨e, he, hX⟩ := term_tsum q u h0 h1 hu hu1 hu2 0
  obtain ⟨f, hf, hY⟩ := term_tsum q u h0 h1 hu hu1 hu2 1
  have h2 : ‖(2 : K) * ∑' n, sTerm 1 q n‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 2)) hs
  have eX : tateX q u = u ^ 1 / (1 - u) ^ 2 + (e + -(2 * ∑' n, sTerm 1 q n)) := by
    unfold tateX xTerm
    simp only [zero_add, pow_one] at hX ⊢
    rw [hX]; ring
  have eY : tateY q u = u ^ 2 / (1 - u) ^ 3 + (f + ∑' n, sTerm 1 q n) := by
    unfold tateY yTerm
    rw [hY]; ring
  have a := red_frac u _ hu1 hu2 (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max e _)
    (max_lt he (by rwa [norm_neg]))) 1 2
  have b := red_frac u _ hu1 hu2 (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max f _)
    (max_lt hf hs)) 2 3
  rw [← eX] at a
  rw [← eY] at b
  refine ⟨?_, term_sum q u h0 h1 hu hu1 hu2 1, a.1, b.1, by simpa using a.2, b.2⟩
  have := term_sum q u h0 h1 hu hu1 hu2 0
  simp only [zero_add, pow_one] at this
  exact this

end K443496

open K443496 in
theorem OMA.solution : type_of% @OMA.S_mo_443496_c2.main := by
  intro K _ _ _ q h0 h1
  have hc := (oneA q h1).2.2.2.2
  refine ⟨oneA q h1, fun u hu hu1 hu2 => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, c, d, e, f⟩ := twoA q u h0 h1 hu hu1 hu2
    have hne : 1 - OMA.S_mo_443496_c2.red u ≠ 0 := by
      rw [← red_one, ← red_sub (by simp) hu1, Ne, red_zero_iff hu2.le, hu2]; exact lt_irrefl _
    have heq : (OMA.S_mo_443496_c2.redCurve q).Equation (OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateX q u))
        (OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateY q u)) := by
      rw [hc, e, f, WeierstrassCurve.Affine.equation_iff]
      dsimp only
      field_simp
      ring
    refine ⟨a, b, c, d, e, f, heq, ?_⟩
    rw [← red_zero_iff hu1]
    have hn := node (OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateX q u))
      (OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateY q u))
    rw [hc] at heq ⊢
    constructor
    · intro h
      have := (hn.1 ⟨heq, h⟩).1
      rw [e, div_eq_zero_iff] at this
      exact this.resolve_right (pow_ne_zero _ hne)
    · intro h
      exact (hn.2 ⟨by rw [e, h]; simp, by rw [f, h]; simp⟩).2
  · have hn : ‖u‖ ^ 3 = ‖q‖ := by rw [← hu, norm_pow]
    have hlt : ‖u‖ < 1 := by
      by_contra h
      have := one_le_pow₀ (not_lt.mp h) (n := 3)
      linarith
    have hpos : 0 < ‖u‖ := by
      rcases (norm_nonneg u).eq_or_lt with h | h
      · rw [← h] at hn; norm_num at hn; exact absurd hn.symm h0.ne'
      · exact h
    have hgt : ‖q‖ < ‖u‖ := by
      rw [← hn]; exact pow_lt_self_of_lt_one₀ hpos hlt (by norm_num)
    obtain ⟨a, b, c, d, e, f⟩ := twoA q u h0 h1 hgt hlt.le (one_sub hlt)
    have hr := (red_zero_iff hlt.le).2 hlt
    rw [hr] at e f
    have e' : OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateX q u) = 0 := by rw [e]; simp
    have f' : OMA.S_mo_443496_c2.red (OMA.S_mo_443496_c2.tateY q u) = 0 := by rw [f]; simp
    refine ⟨(red_zero_iff c).1 e', (red_zero_iff d).1 f', e', f', fun x y => ?_⟩
    rw [hc]; exact node x y
