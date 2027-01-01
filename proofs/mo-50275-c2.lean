import OMAStatements.S_mo_50275_c2
import Mathlib

namespace Y1_50275
open OMA.S_mo_50275_c2 PowerSeries

/-! ### The coefficient series -/

noncomputable def A (g₂ g₃ : ℂ) : ℂ⟦X⟧ := mk (coef g₂ g₃)
noncomputable def D (g₂ g₃ : ℂ) : ℂ⟦X⟧ := 1 - C (g₂ / 4) * X ^ 2 + C (g₃ / 4) * X ^ 3

lemma c0 (g₂ g₃ : ℂ) : coef g₂ g₃ 0 = 1 := by rw [coef]
lemma c1 (g₂ g₃ : ℂ) : coef g₂ g₃ 1 = 0 := by rw [coef]
lemma c2 (g₂ g₃ : ℂ) : coef g₂ g₃ 2 = g₂ / 8 := by rw [coef]
lemma c3 (g₂ g₃ : ℂ) (n : ℕ) : ((n : ℂ) + 3) * coef g₂ g₃ (n + 3) =
    (n + 2) * (g₂ / 4) * coef g₂ g₃ (n + 1) - (n + 3 / 2) * (g₃ / 4) * coef g₂ g₃ n := by
  have h : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (by omega : n + 3 ≠ 0)
  rw [coef]; field_simp

lemma xd (f : ℂ⟦X⟧) (n : ℕ) : coeff n (X * derivative ℂ f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma ode (g₂ g₃ : ℂ) : 2 * (D g₂ g₃ * derivative ℂ (A g₂ g₃)) =
    (C (g₂ / 2) * X - C (3 * g₃ / 4) * X ^ 2) * A g₂ g₃ := by
  have e1 : 2 * (D g₂ g₃ * derivative ℂ (A g₂ g₃)) = C 2 * derivative ℂ (A g₂ g₃) -
      C (g₂ / 2) * (X ^ 1 * (X * derivative ℂ (A g₂ g₃))) + C (g₃ / 2) * (X ^ 2 * (X * derivative ℂ (A g₂ g₃))) := by
    have h1 : C (g₂ / 2) = 2 * C (g₂ / 4) := by
      rw [show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; congr 1; ring
    have h2 : C (g₃ / 2) = 2 * C (g₃ / 4) := by
      rw [show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]; congr 1; ring
    rw [h1, h2, D, show (C 2 : ℂ⟦X⟧) = 2 from map_ofNat C 2]; ring
  have e2 : (C (g₂ / 2) * X - C (3 * g₃ / 4) * X ^ 2) * A g₂ g₃ =
      C (g₂ / 2) * (X ^ 1 * A g₂ g₃) - C (3 * g₃ / 4) * (X ^ 2 * A g₂ g₃) := by ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_derivative]
  match n with
  | 0 => simp [coeff_X_pow_mul', A, c1]
  | 1 => simp [coeff_X_pow_mul', A, c0, c2]; ring
  | m + 2 =>
    rw [show coeff (m + 2) (X ^ 1 * (X * derivative ℂ (A g₂ g₃))) = ((m + 1 : ℕ) : ℂ) * coeff (m + 1) (A g₂ g₃) by
      rw [← xd]; exact coeff_X_pow_mul _ 1 (m + 1)]
    rw [show coeff (m + 2) (X ^ 1 * A g₂ g₃) = coeff (m + 1) (A g₂ g₃) from coeff_X_pow_mul _ 1 (m + 1)]
    rw [coeff_X_pow_mul, coeff_X_pow_mul, xd]
    simp only [A, coeff_mk]
    have := c3 g₂ g₃ m
    push_cast
    linear_combination 2 * this

lemma sq (g₂ g₃ : ℂ) : A g₂ g₃ ^ 2 * D g₂ g₃ = 1 := by
  have hD : derivative ℂ (D g₂ g₃) = -(C (g₂ / 2) * X - C (3 * g₃ / 4) * X ^ 2) := by
    ext n
    rw [coeff_derivative]
    simp only [D, map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    match n with
    | 0 => simp
    | 1 => simp; ring
    | 2 => simp; ring
    | m + 3 => simp
  apply derivative.ext
  · rw [Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_one_eq_zero]
    have := ode g₂ g₃
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination A g₂ g₃ * this
  · simp [A, D, c0]

/-! ### Integrality -/
abbrev Z := MvPolynomial (Fin 2) ℤ

noncomputable def y : Z⟦X⟧ := C (MvPolynomial.X 0) * X ^ 2 - C (4 * MvPolynomial.X 1) * X ^ 3

lemma exB : ∃ B : Z⟦X⟧, constantCoeff B = 1 ∧ B ^ 2 * (1 - 4 * y) = 1 := by
  have hy0 : constantCoeff y = 0 := by simp [y]
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy0
  let c₀ : Z⟦X⟧ := PowerSeries.map (Nat.castRingHom Z) catalanSeries
  have h0 : c₀ ^ 2 * X + 1 = c₀ := by
    have := congrArg (PowerSeries.map (Nat.castRingHom Z)) catalanSeries_sq_mul_X_add_one
    simpa using this
  let c : Z⟦X⟧ := substAlgHom (R := Z) hy c₀
  have h1 : c ^ 2 * y + 1 = c := by
    have := congrArg (substAlgHom (R := Z) hy) h0
    rw [map_add, map_mul, map_pow, map_one, substAlgHom_X] at this
    exact this
  let E : Z⟦X⟧ := 1 - 2 * y * c
  have hE : E ^ 2 = 1 - 4 * y := by
    show (1 - 2 * y * c) ^ 2 = _
    linear_combination 4 * y * h1
  have hE0 : constantCoeff E = ((1 : Zˣ) : Z) := by
    show constantCoeff (1 - 2 * y * c) = _
    simp [hy0]
  refine ⟨invOfUnit E 1, by simp, ?_⟩
  have h2 := mul_invOfUnit E 1 hE0
  rw [← hE, ← mul_pow, mul_comm, h2, one_pow]

lemma uniq {P Q E : ℂ⟦X⟧} (hP : P ^ 2 * E = 1) (hQ : Q ^ 2 * E = 1) (p0 : constantCoeff P = 1)
    (q0 : constantCoeff Q = 1) : P = Q := by
  have h : (P - Q) * ((P + Q) * E) = 0 := by linear_combination hP - hQ
  have h1 : (P + Q) * E ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h2 | h2
    · have := congrArg constantCoeff h2
      rw [map_add, p0, q0, map_zero] at this; norm_num at this
    · rw [h2, mul_zero] at hP; exact zero_ne_one hP
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h1)

lemma integral : ∃ B : ℕ → MvPolynomial (Fin 2) ℤ, ∀ (g₂ g₃ : ℂ) (n : ℕ),
      4 ^ n * coef g₂ g₃ n = MvPolynomial.aeval ![g₂, g₃] (B n) := by
  obtain ⟨B, B0, hB⟩ := exB
  refine ⟨fun n => coeff n B, fun g₂ g₃ n => ?_⟩
  let φ : Z →+* ℂ := (MvPolynomial.aeval ![g₂, g₃] : Z →ₐ[ℤ] ℂ).toRingHom
  have hφ0 : φ (MvPolynomial.X 0) = g₂ := by simp [φ]
  have hφ1 : φ (MvPolynomial.X 1) = g₃ := by simp [φ]
  have h1 : PowerSeries.map φ B ^ 2 * rescale 4 (D g₂ g₃) = 1 := by
    have h := congrArg (PowerSeries.map φ) hB
    rw [map_mul, map_pow, map_one] at h
    rw [← h]
    congr 1
    have h4 : (4 : ℂ⟦X⟧) = C 4 := (map_ofNat C 4).symm
    have e1 : rescale (4 : ℂ) (C (g₂ / 4)) = C (g₂ / 4) := by
      ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
    have e2 : rescale (4 : ℂ) (C (g₃ / 4)) = C (g₃ / 4) := by
      ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
    simp only [D, y, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C, PowerSeries.map_X, hφ0,
      hφ1, rescale_X, e1, e2]
    have e3 : (C (g₂ / 4) : ℂ⟦X⟧) * 4 = C g₂ := by rw [h4, ← map_mul]; congr 1; ring
    have e4 : (C (g₃ / 4) : ℂ⟦X⟧) * 4 = C g₃ := by rw [h4, ← map_mul]; congr 1; ring
    rw [← e3, ← e4]; ring
  have h2 : rescale 4 (A g₂ g₃) ^ 2 * rescale 4 (D g₂ g₃) = 1 := by
    rw [← map_pow, ← map_mul, sq, map_one]
  have h3 := uniq h2 h1 (by simp [A, c0, ← coeff_zero_eq_constantCoeff_apply])
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, B0, map_one])
  have h4 := congrArg (coeff n) h3
  rw [coeff_rescale, coeff_map, A, coeff_mk] at h4
  exact h4

/-! ### The Weierstrass function -/
variable (L : PeriodPair)

lemma Uo : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl

lemma an1 : AnalyticOnNhd ℂ L.derivWeierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_derivWeierstrassP
lemma an0 : AnalyticOnNhd ℂ L.weierstrassP (L.lattice : Set ℂ)ᶜ := L.analyticOnNhd_weierstrassP

lemma notconst : ¬ ∀ x ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP x = 0 := by
  intro h
  have hconn : IsConnected ((L.lattice : Set ℂ)ᶜ) :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (countable_of_Lindelof_of_discrete (X := L.lattice))
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have h1 : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, L.weierstrassP x = L.weierstrassP x₀ := by
    intro x hx
    exact (Uo L).is_const_of_deriv_eq_zero hconn.isPreconnected (an0 L).differentiableOn
      (fun z hz => by rw [L.deriv_weierstrassP]; exact h z hz) hx hx₀
  have h2 : L.weierstrassP =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => L.weierstrassP x₀ := by
    have h3 : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ nhds (0 : ℂ) := L.isOpen_compl_lattice_sdiff.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x h4 h5
    exact h1 x fun h6 => h4 ⟨h6, h5⟩
  have h4 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr h2] at h4
  have h5 := (analyticAt_const (𝕜 := ℂ) (v := L.weierstrassP x₀) (x := 0)).meromorphicOrderAt_nonneg
  rw [h4] at h5
  exact absurd h5 (by decide)

lemma second (x : ℂ) (hx : x ∈ (L.lattice : Set ℂ)ᶜ) :
    deriv L.derivWeierstrassP x = 6 * L.weierstrassP x ^ 2 - L.g₂ / 2 := by
  have hconn : IsConnected ((L.lattice : Set ℂ)ᶜ) :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) (countable_of_Lindelof_of_discrete (X := L.lattice))
  have hh : AnalyticOnNhd ℂ (fun x => deriv L.derivWeierstrassP x - (6 * L.weierstrassP x ^ 2 - L.g₂ / 2))
      (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    have h1 := an0 L z hz
    have h2 := (an1 L).deriv z hz
    fun_prop
  have hprod : ∀ z ∈ (L.lattice : Set ℂ)ᶜ,
      L.derivWeierstrassP z * (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
    intro z hz
    have d1 : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z := (an1 L z hz).differentiableAt.hasDerivAt
    have d0 : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
      have := (an0 L z hz).differentiableAt.hasDerivAt
      rwa [L.deriv_weierstrassP] at this
    have l := d1.pow 2
    have r := (((d0.pow 3).const_mul 4).sub (d0.const_mul L.g₂)).sub_const L.g₃
    have heq : (fun x => L.derivWeierstrassP x ^ 2) =ᶠ[nhds z]
        fun x => 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃ := by
      filter_upwards [(Uo L).mem_nhds hz] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := l.unique (r.congr_of_eventuallyEq heq)
    norm_num at this
    linear_combination (1 / 2) * this
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an1 L) hh hprod hconn.isPreconnected with h | h
  · exact absurd h (notconst L)
  · exact sub_eq_zero.mp (h x hx)

/-- `a_{n-1}`, with `a_{-1} = 0`. -/
noncomputable def prev (L : PeriodPair) : ℕ → ℂ
  | 0 => 0
  | n + 1 => coef L.g₂ L.g₃ n

lemma exp_eq (n : ℕ) : expansion L n = fun x => coef L.g₂ L.g₃ n + prev L n * L.weierstrassP x := by
  funext x
  cases n with
  | zero => simp [expansion, prev, c0]
  | succ n => simp [expansion, prev]

lemma d1 (n : ℕ) (x : ℂ) (hx : x ∈ (L.lattice : Set ℂ)ᶜ) :
    deriv (expansion L n) x = prev L n * L.derivWeierstrassP x := by
  rw [exp_eq]
  have := (an0 L x hx).differentiableAt
  rw [deriv_const_add, deriv_const_mul _ this, L.deriv_weierstrassP]

lemma d2 (n : ℕ) (x : ℂ) (hx : x ∈ (L.lattice : Set ℂ)ᶜ) :
    deriv (deriv (expansion L n)) x = prev L n * (6 * L.weierstrassP x ^ 2 - L.g₂ / 2) := by
  have h : Set.EqOn (deriv (expansion L n)) (fun x => prev L n * L.derivWeierstrassP x) (L.lattice : Set ℂ)ᶜ := d1 L n
  rw [h.deriv (Uo L) hx, deriv_const_mul _ (an1 L x hx).differentiableAt, second L x hx]

lemma d3 (n : ℕ) (x : ℂ) (hx : x ∈ (L.lattice : Set ℂ)ᶜ) :
    deriv (deriv (deriv (expansion L n))) x = prev L n * (12 * L.weierstrassP x * L.derivWeierstrassP x) := by
  have h : Set.EqOn (deriv (deriv (expansion L n))) (fun x => prev L n * (6 * L.weierstrassP x ^ 2 - L.g₂ / 2))
    (L.lattice : Set ℂ)ᶜ := d2 L n
  rw [h.deriv (Uo L) hx]
  have d0 : HasDerivAt L.weierstrassP (L.derivWeierstrassP x) x := by
    have := (an0 L x hx).differentiableAt.hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have := ((((d0.pow 2).const_mul 6).sub_const (L.g₂ / 2)).const_mul (prev L n)).deriv
  refine this.trans ?_
  norm_num
  left; ring

lemma kdv (n : ℕ) (x : ℂ) (hx : x ∈ (L.lattice : Set ℂ)ᶜ) :
    4 * deriv (expansion L (n + 1)) x = -deriv (deriv (deriv (expansion L n))) x +
        4 * (2 * L.weierstrassP x) * deriv (expansion L n) x +
          2 * deriv (fun x => 2 * L.weierstrassP x) x * expansion L n x := by
  rw [d1 L _ x hx, d1 L _ x hx, d3 L _ x hx, deriv_const_mul _ (an0 L x hx).differentiableAt, L.deriv_weierstrassP,
    exp_eq L n]
  simp only [prev]
  ring

lemma prevS : mk (prev L) = X * A L.g₂ L.g₃ := by
  ext n
  cases n with
  | zero => simp [prev]
  | succ n => rw [coeff_succ_X_mul, coeff_mk, A, coeff_mk, prev]

lemma quad : IsResolventExpansion (fun x => 2 * L.weierstrassP x) (L.lattice : Set ℂ)ᶜ (expansion L) := by
  refine ⟨fun x _ => rfl, fun n x hx => ?_⟩
  set p := L.weierstrassP x with hp
  set p' := L.derivWeierstrassP x with hp'
  have hw : p' ^ 2 = 4 * p ^ 3 - L.g₂ * p - L.g₃ := L.derivWeierstrassP_sq x hx
  let G : ℂ⟦X⟧ := mk fun n => expansion L n x
  let G1 : ℂ⟦X⟧ := mk fun n => deriv (expansion L n) x
  let G2 : ℂ⟦X⟧ := mk fun n => deriv (deriv (expansion L n)) x
  have g0 : G = (1 + C p * X) * A L.g₂ L.g₃ := by
    rw [add_mul, one_mul, mul_assoc, ← prevS]
    ext n; simp only [G, coeff_mk, map_add, coeff_C_mul, A, exp_eq]; ring
  have g1 : G1 = C p' * (X * A L.g₂ L.g₃) := by
    rw [← prevS]; ext n; simp only [G1, coeff_mk, coeff_C_mul, d1 L n x hx]; ring
  have g2 : G2 = C (6 * p ^ 2 - L.g₂ / 2) * (X * A L.g₂ L.g₃) := by
    rw [← prevS]; ext n; simp only [G2, coeff_mk, coeff_C_mul, d2 L n x hx]; ring
  have key : C 4 * (G * G) = C 4 + X * (C (4 * (2 * p)) * (G * G) + G1 * G1 - C 2 * (G * G2)) := by
    have hs := sq L.g₂ L.g₃
    have hw' : (C p' : ℂ⟦X⟧) ^ 2 = 4 * C p ^ 3 - 4 * C (L.g₂ / 4) * C p - 4 * C (L.g₃ / 4) := by
      rw [show (4 : ℂ⟦X⟧) = C 4 from (map_ofNat C 4).symm]
      simp only [← map_mul, ← map_pow, ← map_sub]
      congr 1; rw [hw]; ring
    have e6 : (C (6 * p ^ 2 - L.g₂ / 2) : ℂ⟦X⟧) = 6 * C p ^ 2 - 2 * C (L.g₂ / 4) := by
      rw [show (6 : ℂ⟦X⟧) = C 6 from (map_ofNat C 6).symm, show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
      simp only [← map_mul, ← map_pow, ← map_sub]
      congr 1; ring
    have e8 : (C (4 * (2 * p)) : ℂ⟦X⟧) = 8 * C p := by
      rw [show (8 : ℂ⟦X⟧) = C 8 from (map_ofNat C 8).symm, ← map_mul]; congr 1; ring
    rw [g0, g1, g2, e6, e8, show (C 4 : ℂ⟦X⟧) = 4 from map_ofNat C 4, show (C 2 : ℂ⟦X⟧) = 2 from map_ofNat C 2]
    rw [D] at hs
    linear_combination 4 * hs - X ^ 3 * A L.g₂ L.g₃ ^ 2 * hw'
  have := congrArg (coeff (n + 1)) key
  rw [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_C, if_neg (by omega), zero_add, map_sub, map_add, coeff_C_mul,
    coeff_C_mul, coeff_mul, coeff_mul, coeff_mul, coeff_mul] at this
  simp only [G, G1, G2, coeff_mk] at this
  rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma unique (u : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (H K : ℕ → ℂ → ℂ) (hH : IsResolventExpansion u U H)
    (hK : IsResolventExpansion u U K) : ∀ n, ∀ x ∈ U, H n x = K n x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro x hx; rw [hH.1 x hx, hK.1 x hx]
    | succ n =>
      intro x hx
      have e0 : ∀ i, i ≤ n → Set.EqOn (H i) (K i) U := fun i hi => ih i (by omega)
      have h1 := hH.2 n x hx
      have h2 := hK.2 n x hx
      have h3 : 4 * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), H ij.1 x * H ij.2 x =
          4 * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), K ij.1 x * K ij.2 x := by
        rw [h1, h2]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have a := e0 ij.1 (by omega)
        have b := e0 ij.2 (by omega)
        rw [a hx, b hx, a.deriv hU hx, b.deriv hU hx, (b.deriv hU).deriv hU hx]
      have h4 := mul_left_cancel₀ (by norm_num) h3
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h4
      rw [Finset.sum_eq_add (0, n + 1) (n + 1, 0) (by simp) ?_ (by simp) (by simp)] at h4
      · simp only [hH.1 x hx, hK.1 x hx] at h4
        linear_combination h4 / 2
      · rintro ⟨i, j⟩ hij ⟨n1, n2⟩
        have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        simp only at hs
        have hi : i ≤ n := by
          by_contra h
          exact n2 (by ext <;> simp <;> omega)
        have hj : j ≤ n := by
          by_contra h
          exact n1 (by ext <;> simp <;> omega)
        simp only
        rw [e0 i hi hx, e0 j hj hx, sub_self]

end Y1_50275

theorem OMA.solution : type_of% @OMA.S_mo_50275_c2.main := by
  refine ⟨fun L => ⟨Y1_50275.quad L, fun H hH => ?_, fun n x hx => Y1_50275.kdv L n x hx⟩, Y1_50275.integral⟩
  exact Y1_50275.unique _ _ (Y1_50275.Uo L) H _ hH (Y1_50275.quad L)
