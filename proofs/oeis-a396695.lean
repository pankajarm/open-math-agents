import OMAStatements.S_oeis_a396695
import Mathlib

namespace OMA.W270

open Matrix Finset Filter

theorem rayleigh {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (u : ι → ℝ) (hu : u ≠ 0) : (u ⬝ᵥ A *ᵥ u) / (u ⬝ᵥ u) ≤ sSup (spectrum ℝ A) := by
  set T := Matrix.toEuclideanLin A
  have hT : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.1 hA
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hx : x ≠ 0 := by
    intro h; apply hu; have := congrArg WithLp.ofLp h; simpa [x] using this
  have : Nontrivial (EuclideanSpace ℝ ι) := ⟨⟨x, 0, hx⟩⟩
  have h := hT.hasEigenvalue_iSup_of_finiteDimensional
  have hmem := Module.End.hasEigenvalue_iff_mem_spectrum.1 h
  rw [Matrix.spectrum_toEuclideanLin] at hmem
  have hbdd : BddAbove (spectrum ℝ A) := (Matrix.finite_real_spectrum (A := A)).bddAbove
  refine le_trans ?_ (le_csSup hbdd hmem)
  let T' := LinearMap.toContinuousLinearMap T
  have hB : BddAbove (Set.range fun y : {y : EuclideanSpace ℝ ι // y ≠ 0} =>
      RCLike.re (inner ℝ (T y) (y : EuclideanSpace ℝ ι)) / ‖(y : EuclideanSpace ℝ ι)‖ ^ 2) := by
    refine ⟨‖T'‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := T'.rayleighQuotient_le_norm y
    exact le_trans (le_abs_self _) this
  have key : RCLike.re (inner ℝ (T x) x) / ‖x‖ ^ 2 = (u ⬝ᵥ A *ᵥ u) / (u ⬝ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, T, Matrix.toEuclideanLin_apply, x, star_trivial]
    simp
  rw [← key]
  exact le_ciSup (f := fun y : {y : EuclideanSpace ℝ ι // y ≠ 0} =>
      RCLike.re (inner ℝ (T y) (y : EuclideanSpace ℝ ι)) / ‖(y : EuclideanSpace ℝ ι)‖ ^ 2) hB ⟨x, hx⟩

theorem eigvec {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (μ : ℝ)
    (h : μ ∈ spectrum ℝ A) : ∃ u : ι → ℝ, u ≠ 0 ∧ A *ᵥ u = μ • u := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have := hv.1
  rw [Module.End.mem_eigenspace_iff] at this
  simpa using this

theorem quad_eq (K : ℕ) (f : ℕ → ℝ) (M : Matrix (Fin K) (Fin K) ℝ) (F : ℕ → ℕ → ℝ)
    (hM : ∀ a b : Fin K, M a b = F a b) :
    (fun a : Fin K => f a) ⬝ᵥ M *ᵥ (fun a : Fin K => f a) =
      ∑ i ∈ range K, ∑ j ∈ range K, f i * f j * F i j := by
  simp only [dotProduct, mulVec, hM]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range K, f i * f j * F i j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => f a * f j * F a j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dot_eq (K : ℕ) (f : ℕ → ℝ) :
    (fun a : Fin K => f a) ⬝ᵥ (fun a : Fin K => f a) = ∑ i ∈ range K, f i ^ 2 := by
  simp only [dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end OMA.W270
namespace OMA.W270

open Matrix Finset Filter OMA.S_oeis_a396695

theorem p_prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

theorem p_inj {i j : ℕ} (h : p i = p j) : i = j := Nat.nth_injective Nat.infinite_setOf_prime h

noncomputable def Lf (i j : ℕ) : ℝ := 1 / (Nat.lcm (p i) (p j) : ℝ)
noncomputable def vv (i : ℕ) : ℝ := 1 / (p i : ℝ)
noncomputable def dd (i : ℕ) : ℝ := ((p i : ℝ) - 1) / (p i : ℝ) ^ 2
noncomputable def Wf (N i j : ℕ) : ℝ := ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ)

theorem p_pos (i : ℕ) : (0 : ℝ) < p i := by
  exact_mod_cast (p_prime i).pos

theorem p_two (i : ℕ) : (2 : ℝ) ≤ p i := by
  exact_mod_cast (p_prime i).two_le

theorem Lf_eq (i j : ℕ) : Lf i j = (if i = j then dd i else 0) + vv i * vv j := by
  have hi := p_pos i
  have hj := p_pos j
  by_cases h : i = j
  · subst h
    simp only [Lf, Nat.lcm_self, if_true, dd, vv]
    field_simp
    ring
  · have hne : p i ≠ p j := fun h' => h (p_inj h')
    have hc : Nat.Coprime (p i) (p j) := (Nat.coprime_primes (p_prime i) (p_prime j)).2 hne
    simp only [Lf, hc.lcm_eq_mul, if_neg h, vv]
    push_cast
    field_simp
    ring

theorem quadL (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i * f j * Lf i j =
      ∑ i ∈ s, dd i * f i ^ 2 + (∑ i ∈ s, vv i * f i) ^ 2 := by
  simp only [Lf_eq, mul_add, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hi, if_true]
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem Wf_le (N i j : ℕ) : Wf N i j ≤ N * Lf i j := by
  unfold Wf Lf
  rw [mul_one_div]
  exact Nat.cast_div_le

theorem Wf_ge (N i j : ℕ) : N * Lf i j - 1 ≤ Wf N i j := by
  unfold Wf Lf
  have hl : 0 < Nat.lcm (p i) (p j) := Nat.lcm_pos (p_prime i).pos (p_prime j).pos
  have h1 := Nat.lt_div_mul_add (a := N) hl
  have hlr : (0 : ℝ) < Nat.lcm (p i) (p j) := by exact_mod_cast hl
  have h2 : (N : ℝ) < ((N / Nat.lcm (p i) (p j) : ℕ) : ℝ) * Nat.lcm (p i) (p j) + Nat.lcm (p i) (p j) := by
    exact_mod_cast h1
  rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hlr]
  linarith

theorem err_bound (N : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) :
    |∑ i ∈ s, ∑ j ∈ s, f i * f j * Wf N i j - N * ∑ i ∈ s, ∑ j ∈ s, f i * f j * Lf i j|
      ≤ (∑ i ∈ s, |f i|) ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  have h1 := Wf_le N i j
  have h2 := Wf_ge N i j
  have : f i * f j * Wf N i j - N * (f i * f j * Lf i j) = (f i * f j) * (Wf N i j - N * Lf i j) := by
    ring
  rw [this, abs_mul, abs_mul]
  have h3 : |Wf N i j - N * Lf i j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h4 : 0 ≤ |f i| * |f j| := by positivity
  nlinarith

section
variable (x : ℝ) (hx : 1 / 4 < x)
include hx

theorem den_pos (i : ℕ) : 0 < x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1 := by
  have := p_two i
  nlinarith [sq_nonneg ((p i : ℝ) / 2 - 1)]

theorem dd_lt (i : ℕ) : dd i < x := by
  have h2 := p_two i
  have hp := p_pos i
  unfold dd
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((p i : ℝ) - 2)]

theorem vv_eq (i : ℕ) : vv i = Real.sqrt (1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) *
    Real.sqrt (x - dd i) := by
  have hd := den_pos x hx i
  have hp := p_pos i
  rw [← Real.sqrt_mul (by positivity)]
  have : 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) * (x - dd i) = vv i ^ 2 := by
    have key : x - dd i = (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) / (p i : ℝ) ^ 2 := by
      unfold dd; field_simp; ring
    rw [key]; unfold vv
    rw [one_div_mul_eq_div, div_div_cancel_left' hd.ne', _root_.one_div_pow, one_div]
  rw [this, Real.sqrt_sq (by unfold vv; positivity)]

theorem quadL_le (s : Finset ℕ) (f : ℕ → ℝ)
    (hT : ∑ i ∈ s, 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ s, f i * f j * Lf i j ≤ x * ∑ i ∈ s, f i ^ 2 := by
  rw [quadL]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)))
    (fun i => Real.sqrt (x - dd i) * f i)
  have e1 : ∑ i ∈ s, vv i * f i = ∑ i ∈ s, Real.sqrt (1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) *
      (Real.sqrt (x - dd i) * f i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vv_eq x hx i]; ring
  have e2 : ∑ i ∈ s, Real.sqrt (1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) ^ 2 =
      ∑ i ∈ s, 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (by have := den_pos x hx i; positivity)]
  have e3 : ∑ i ∈ s, (Real.sqrt (x - dd i) * f i) ^ 2 = ∑ i ∈ s, (x - dd i) * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (by have := dd_lt x hx i; linarith)]
  rw [e1]
  rw [e2, e3] at hcs
  have hnn : 0 ≤ ∑ i ∈ s, (x - dd i) * f i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by have := dd_lt x hx i; linarith) (sq_nonneg _)
  have : ∑ i ∈ s, dd i * f i ^ 2 + ∑ i ∈ s, (x - dd i) * f i ^ 2 = x * ∑ i ∈ s, f i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  nlinarith

end

end OMA.W270
namespace OMA.W270

open Matrix Finset Filter OMA.S_oeis_a396695

theorem W_eq (N : ℕ) (a b : Fin (Nat.primeCounting N)) : W N a b = Wf N a b := rfl

theorem dot_pos {ι : Type} [Fintype ι] (u : ι → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne ?_ (fun h => hu (dotProduct_self_eq_zero.1 h.symm))
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem t_pos (x : ℝ) (hx : 1 / 4 < x) (i : ℕ) : 0 < 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) := by
  have := den_pos x hx i; positivity

theorem lam_upper (x : ℝ) (hx : 1 / 4 < x)
    (hs : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1) (N : ℕ) :
    lamMax N ≤ N * x + Nat.primeCounting N := by
  have hx0 : 0 < x := by linarith
  apply Real.sSup_le
  · intro μ hμ
    obtain ⟨u, hu0, hu⟩ := eigvec _ μ hμ
    have hq : u ⬝ᵥ W N *ᵥ u = μ * (u ⬝ᵥ u) := by rw [hu, dotProduct_smul, smul_eq_mul]
    have hpos := dot_pos u hu0
    let f : ℕ → ℝ := fun i => if h : i < Nat.primeCounting N then u ⟨i, h⟩ else 0
    have hu' : u = fun a : Fin (Nat.primeCounting N) => f a := funext fun a => by simp [f, a.isLt]
    rw [hu', quad_eq (Nat.primeCounting N) f (W N) (Wf N) (W_eq N), dot_eq] at hq
    rw [hu', dot_eq] at hpos
    have hT : ∑ i ∈ range (Nat.primeCounting N), 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) ≤ 1 :=
      sum_le_hasSum (range (Nat.primeCounting N)) (fun i _ => (t_pos x hx i).le) hs
    have hL := quadL_le x hx (range (Nat.primeCounting N)) f hT
    have he := err_bound N (range (Nat.primeCounting N)) f
    have hc : (∑ i ∈ range (Nat.primeCounting N), |f i|) ^ 2 ≤ (Nat.primeCounting N) * ∑ i ∈ range (Nat.primeCounting N), f i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := range (Nat.primeCounting N)) (f := fun i => |f i|)
      simpa [sq_abs] using this
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 := (abs_le.1 he).2
    have h2 : μ * ∑ i ∈ range (Nat.primeCounting N), f i ^ 2 ≤ (N * x + (Nat.primeCounting N)) * ∑ i ∈ range (Nat.primeCounting N), f i ^ 2 := by
      rw [← hq]; nlinarith
    exact le_of_mul_le_mul_right h2 hpos
  · positivity

theorem pi_div : Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) / N) atTop (nhds 0) := by
  have h := (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  have hlog : Tendsto (fun N : ℕ => (Real.log 4 + 1) / Real.log N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [h', eventually_gt_atTop 0] with N hN hN0
    simp only [Function.comp, Nat.floor_natCast] at hN
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_le_iff₀ hN0']
    calc (Nat.primeCounting N : ℝ) ≤ (Real.log 4 + 1) * N / Real.log N := hN
      _ = (Real.log 4 + 1) / Real.log N * N := by ring

end OMA.W270
namespace OMA.W270

open Matrix Finset Filter OMA.S_oeis_a396695

theorem W_herm (N : ℕ) : (W N).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp [W, Nat.lcm_comm]

theorem trunc_sum (M K : ℕ) (hMK : M ≤ K) (g G : ℕ → ℝ) (hg : ∀ i, i < M → G i = g i)
    (h0 : ∀ i, M ≤ i → G i = 0) : ∑ i ∈ range K, G i = ∑ i ∈ range M, g i := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hMK)]
  · exact Finset.sum_congr rfl fun i hi => hg i (Finset.mem_range.1 hi)
  · intro i _ hi
    exact h0 i (by simpa using hi)

theorem lam_lower (x : ℝ) (hx : 1 / 4 < x)
    (hs : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, x - ε < lamMax N / N := by
  set t : ℕ → ℝ := fun i => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) with ht_def
  set u : ℕ → ℝ := fun i => (p i : ℝ) * t i with hu_def
  have htp : ∀ i, 0 < t i := fun i => t_pos x hx i
  have hup : ∀ i, 0 < u i := fun i => mul_pos (p_pos i) (htp i)
  set c0 := u 0 ^ 2 with hc0
  have hc0p : 0 < c0 := by have := hup 0; positivity
  have hT := hs.tendsto_sum_nat
  obtain ⟨M, hM1, hMT⟩ := ((eventually_ge_atTop 1).and
    (hT.eventually (lt_mem_nhds (by nlinarith : 1 - ε * c0 / 2 < 1)))).exists
  set TM := ∑ i ∈ range M, t i with hTM
  have hTM1 : TM ≤ 1 := sum_le_hasSum (range M) (fun i _ => (htp i).le) hs
  have hTM0 : 0 ≤ TM := Finset.sum_nonneg fun i _ => (htp i).le
  set S := ∑ i ∈ range M, u i ^ 2 with hS
  have hSc : c0 ≤ S := Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega : 0 < M))
  set C := (∑ i ∈ range M, |u i|) ^ 2 with hC
  have hQL : ∑ i ∈ range M, ∑ j ∈ range M, u i * u j * Lf i j = x * S - TM + TM ^ 2 := by
    rw [quadL]
    have h1 : ∑ i ∈ range M, dd i * u i ^ 2 = x * S - TM := by
      rw [hS, hTM, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hD := den_pos x hx i
      have hp := p_pos i
      have ht : t i * (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1) = 1 := by
        simp only [ht_def]; exact one_div_mul_cancel hD.ne'
      have e : dd i * u i ^ 2 = ((p i : ℝ) - 1) * t i ^ 2 := by
        simp only [dd, hu_def]; field_simp
      rw [e]; simp only [hu_def]
      linear_combination (-(t i)) * ht
    have h2 : ∑ i ∈ range M, vv i * u i = TM := by
      rw [hTM]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp := p_pos i
      simp only [vv, hu_def]; field_simp
    rw [h1, h2]
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * C / (ε * c0))
  filter_upwards [eventually_ge_atTop 1, Nat.tendsto_primeCounting.eventually_ge_atTop M, hev]
    with N hN1 hNM hNC
  have hMK : M ≤ Nat.primeCounting N := hNM
  let f : ℕ → ℝ := fun i => if i < M then u i else 0
  have hw : (fun a : Fin (Nat.primeCounting N) => f a) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [f, Pi.zero_apply] at this
    rw [if_pos (by omega)] at this
    exact (hup 0).ne' this
  have R := rayleigh (W N) (W_herm N) _ hw
  rw [quad_eq (Nat.primeCounting N) f (W N) (Wf N) (W_eq N), dot_eq] at R
  have e1 : ∑ i ∈ range (Nat.primeCounting N), f i ^ 2 = S :=
    trunc_sum M _ hMK (fun i => u i ^ 2) _ (fun i hi => by simp [f, hi])
      (fun i hi => by simp [f, show ¬ i < M by omega])
  have e2 : ∑ i ∈ range (Nat.primeCounting N), ∑ j ∈ range (Nat.primeCounting N),
      f i * f j * Wf N i j = ∑ i ∈ range M, ∑ j ∈ range M, u i * u j * Wf N i j := by
    refine trunc_sum M _ hMK _ _ (fun i hi => ?_) (fun i hi => ?_)
    · exact trunc_sum M _ hMK _ _ (fun j hj => by simp [f, hi, hj])
        (fun j hj => by simp [f, show ¬ j < M by omega])
    · exact Finset.sum_eq_zero fun j _ => by simp [f, show ¬ i < M by omega]
  rw [e1, e2] at R
  have he := (abs_le.1 (err_bound N (range M) u)).1
  rw [hQL] at he
  have hSp : 0 < S := lt_of_lt_of_le hc0p hSc
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlam : lamMax N = sSup (spectrum ℝ (W N)) := rfl
  rw [lt_div_iff₀ hNp, hlam]
  refine lt_of_lt_of_le ?_ R
  rw [lt_div_iff₀ hSp]
  have hk1 : TM - TM ^ 2 ≤ 1 - TM := by nlinarith
  have hk2 : 1 - TM < ε * c0 / 2 := by linarith
  have hk3 : C ≤ N * (ε * c0 / 2) := by
    rw [div_le_iff₀ (by positivity)] at hNC
    linarith
  have hk4 : ε * c0 ≤ ε * S := by nlinarith
  nlinarith

theorem main_aux : ∀ x : ℝ, 1 / 4 < x →
      HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1 →
      Filter.Tendsto (fun N : ℕ => lamMax N / (N : ℝ)) Filter.atTop (nhds x) := by
  intro x hx hs
  rw [tendsto_order]
  refine ⟨fun a ha => (lam_lower x hx hs (x - a) (by linarith)).mono fun N h => by linarith,
    fun b hb => ?_⟩
  filter_upwards [pi_div.eventually (gt_mem_nhds (sub_pos.2 hb)), eventually_gt_atTop 0]
    with N h1 hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have := lam_upper x hx hs N
  rw [div_lt_iff₀ hNp] at h1 ⊢
  nlinarith

end OMA.W270

theorem OMA.solution : type_of% @OMA.S_oeis_a396695.main := OMA.W270.main_aux
