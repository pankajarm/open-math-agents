import OMAStatements.S_mo_123720
import Mathlib

namespace W284_123720

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem t_mul (x : K) (a b : ℕ) :
    ((a.factorial : K)⁻¹ * x ^ a) * ((b.factorial : K)⁻¹ * x ^ b)
      = ((a + b).choose b : K) * (((a + b).factorial : K)⁻¹ * x ^ (a + b)) := by
  have h : ((a + b).factorial : K) = ((a + b).choose b : K) * a.factorial * b.factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial a b
    exact_mod_cast this.symm
  have ha : (a.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  have hc : ((a + b).choose b : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left b a)).ne'
  rw [h, pow_add]
  field_simp

theorem norm_t_mul (x : K) (a b : ℕ) :
    ‖(a.factorial : K)⁻¹ * x ^ a‖ * ‖(b.factorial : K)⁻¹ * x ^ b‖
      ≤ ‖((a + b).factorial : K)⁻¹ * x ^ (a + b)‖ := by
  rw [← norm_mul, t_mul, norm_mul]
  have := IsUltrametricDist.norm_natCast_le_one K ((a + b).choose b)
  have h0 := norm_nonneg (((a + b).factorial : K)⁻¹ * x ^ (a + b))
  nlinarith

theorem norm_t_pow (x : K) (k : ℕ) : ∀ m : ℕ,
    ‖(k.factorial : K)⁻¹ * x ^ k‖ ^ m ≤ ‖((m * k).factorial : K)⁻¹ * x ^ (m * k)‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    refine le_trans ?_ (norm_t_mul x (m * k) k)
    exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)

theorem key (x a : K) (h : HasSum (fun k : ℕ => (k.factorial : K)⁻¹ * x ^ k) a) :
    ‖a - 1‖ < 1 := by
  set t : ℕ → K := fun k => (k.factorial : K)⁻¹ * x ^ k with ht
  have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := h.summable.tendsto_atTop_zero
  have hnorm : Filter.Tendsto (fun k => ‖t k‖) Filter.atTop (nhds 0) := by
    simpa using ht0.norm
  have hlt : ∀ k, 1 ≤ k → ‖t k‖ < 1 := by
    intro k hk
    by_contra hge
    replace hge := not_lt.mp hge
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hnorm.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)))
    have h1 := hN (N * k) (Nat.le_mul_of_pos_right N hk)
    have h2 := norm_t_pow x k N
    have h3 : 1 ≤ ‖t k‖ ^ N := one_le_pow₀ hge
    have h4 : ‖t (N * k)‖ = ‖((N * k).factorial : K)⁻¹ * x ^ (N * k)‖ := rfl
    have h5 : ‖t k‖ = ‖(k.factorial : K)⁻¹ * x ^ k‖ := rfl
    rw [h5] at h3
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨k0, hk0, hmax⟩ := (Finset.Icc 1 (N + 1)).exists_max_image (fun k => ‖t k‖)
    ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
  have hc : max (1 / 2 : ℝ) ‖t k0‖ < 1 :=
    max_lt (by norm_num) (hlt k0 (Finset.mem_Icc.mp hk0).1)
  have hbound : ∀ k, ‖t (k + 1)‖ ≤ max (1 / 2 : ℝ) ‖t k0‖ := by
    intro k
    by_cases hk : k + 1 ≤ N + 1
    · exact le_trans (hmax (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)) (le_max_right _ _)
    · exact le_trans (hN (k + 1) (by omega)).le (le_max_left _ _)
  have hs : HasSum (fun k => t (k + 1)) (a - 1) := by
    have := (hasSum_nat_add_iff' 1).mpr h
    have e : a - ∑ i ∈ Finset.range 1, t i = a - 1 := by simp [ht]
    rw [e] at this
    exact this
  rw [← hs.tsum_eq]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (le_trans (by norm_num) (le_max_left _ _)) hbound) hc

end W284_123720

theorem OMA.solution : type_of% @OMA.S_mo_123720.main := by
  intro p hp h
  have hpK : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨X, hX⟩ := h 1 one_pos
    (Units.map (Matrix.scalar (Fin 1) : ℂ_[p] →+* Matrix (Fin 1) (Fin 1) ℂ_[p]).toMonoidHom
      (Units.mk0 _ hpK))
  have h00 := Pi.hasSum.mp (Pi.hasSum.mp hX 0) 0
  have hpow : ∀ k : ℕ, (X ^ k) 0 0 = (X 0 0) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  simp only [Matrix.smul_apply, smul_eq_mul, hpow] at h00
  have hk := W284_123720.key _ _ h00
  simp [Matrix.natCast_apply] at hk
  have hpn : ‖(p : ℂ_[p])‖ < 1 := by
    have e : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by simp
    rw [← e, PadicComplex.norm_extends', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h1 : ‖(1 : ℂ_[p])‖ ≤ max ‖(p : ℂ_[p])‖ ‖1 - (p : ℂ_[p])‖ := by
    have := IsUltrametricDist.norm_add_le_max (p : ℂ_[p]) (1 - (p : ℂ_[p]))
    simpa using this
  rw [norm_sub_rev] at h1
  simp at h1
  rcases h1 with h1 | h1 <;> linarith
