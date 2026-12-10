import OMAStatements.S_mo_389110
import Mathlib

namespace OMA.MO389110Aux

noncomputable def q (i : ℕ) : Seminorm ℝ (ℕ → ℝ) :=
  (normSeminorm ℝ ℝ).comp (LinearMap.proj i)

theorem q_apply (i : ℕ) (x : ℕ → ℝ) : q i x = |x i| := by
  simp [q, Real.norm_eq_abs]

noncomputable def p (k : ℕ) : Seminorm ℝ (ℕ → ℝ) := (Finset.range k).sup q

theorem q_ws : WithSeminorms q := by
  have h1 := withSeminorms_pi (𝕜 := ℝ) (E := fun _ : ℕ => ℝ) (κ := fun _ => Fin 1)
    (p := fun _ => fun _ => normSeminorm ℝ ℝ) (fun _ => norm_withSeminorms ℝ ℝ)
  refine h1.congr ?_ ?_
  · intro i
    refine ⟨{⟨i, 0⟩}, 1, ?_⟩
    intro x
    simp [q, SeminormFamily.sigma, SeminormFamily.comp]
  · intro ⟨i, j⟩
    refine ⟨{i}, 1, ?_⟩
    intro x
    simp [q, SeminormFamily.sigma, SeminormFamily.comp]

theorem p_ws : WithSeminorms p := by
  refine q_ws.congr ?_ ?_
  · intro k
    refine ⟨Finset.range k, 1, ?_⟩
    rw [one_smul]; rfl
  · intro i
    refine ⟨{i + 1}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self i)) : q i ≤ (Finset.range (i+1)).sup q)

theorem p_mono : Monotone p := by
  intro a b hab
  exact Finset.sup_mono (Finset.range_mono hab)

open OMA.S_mo_389110 in
theorem std_univ : standardOn p Set.univ := by
  intro x _
  refine ⟨fun n i => if i < n then x i else 0, 1, fun n => 1 + ∑ i ∈ Finset.range n, |x i|,
    fun _ => Set.mem_univ _, ?_, one_pos, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [hn]
  · intro n
    positivity
  · intro k n
    have hu : ∀ i, |(fun i => if i < n then x i else 0 : ℕ → ℝ) i| ≤ |x i| := by
      intro i; dsimp only; split_ifs <;> simp
    have hu2 : ∀ i, |(fun i => if i < n then x i else 0 : ℕ → ℝ) i| ≤
        1 + ∑ i ∈ Finset.range n, |x i| := by
      intro i; dsimp only; split_ifs with h
      · have := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
          (Finset.mem_range.mpr h)
        linarith
      · simp only [abs_zero]
        have : 0 ≤ ∑ i ∈ Finset.range n, |x i| := Finset.sum_nonneg (fun j _ => abs_nonneg (x j))
        linarith
    constructor
    · rw [one_mul]
      apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
      intro i hi
      rw [q_apply]
      exact (hu i).trans ((q_apply i x).symm ▸ Seminorm.le_finset_sup_apply hi)
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp [p]
      · have h0 : 0 ≤ ∑ i ∈ Finset.range n, |x i| := Finset.sum_nonneg (fun j _ => abs_nonneg (x j))
        apply Seminorm.finset_sup_apply_le (by positivity)
        intro i _
        rw [q_apply]
        exact (hu2 i).trans (le_self_pow₀ (by linarith) (by omega))

noncomputable def x0 : ℕ → ℝ := fun i => (2 : ℝ) ^ (i * i)

theorem grow (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ k : ℕ, c ^ (k + 1) < a * (2 : ℝ) ^ (k * k) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max c (1 / a)) 1)
  have hcm : c ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have ham : 1 / a ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨2 * m + 2, ?_⟩
  set k := 2 * m + 2
  have hnat : m ^ (k + 2) < 2 ^ (k * k) := by
    have h1 : m ^ (k + 2) < (2 ^ m) ^ (k + 2) :=
      Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
    have h2 : (2 ^ m) ^ (k + 2) ≤ 2 ^ (k * k) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      simp only [k]; nlinarith
    omega
  have hreal : (m : ℝ) ^ (k + 2) < (2 : ℝ) ^ (k * k) := by exact_mod_cast hnat
  have hma : (m : ℝ) * a ≥ 1 := by
    rw [div_le_iff₀ ha] at ham; linarith
  have hck : c ^ (k + 1) ≤ (m : ℝ) ^ (k + 1) := pow_le_pow_left₀ hc.le hcm _
  have : (m : ℝ) ^ (k + 1) * 1 ≤ (m : ℝ) ^ (k + 1) * ((m : ℝ) * a) :=
    mul_le_mul_of_nonneg_left hma (by positivity)
  have e : (m : ℝ) ^ (k + 1) * ((m : ℝ) * a) = (m : ℝ) ^ (k + 2) * a := by ring
  have : (m : ℝ) ^ (k + 2) * a < (2 : ℝ) ^ (k * k) * a := mul_lt_mul_of_pos_right hreal ha
  nlinarith

open OMA.S_mo_389110 in
theorem not_std : ¬ standardOn p ((Submodule.span ℝ {x0} : Submodule ℝ (ℕ → ℝ)) : Set (ℕ → ℝ)) := by
  intro h
  obtain ⟨u, C, c, hu, ht, hC, hc, hb⟩ := h x0 (Submodule.mem_span_singleton_self x0)
  have hx00 : x0 0 = 1 := by simp [x0]
  choose t ht' using fun n => Submodule.mem_span_singleton.mp (hu n)
  have hex : ∃ n, t n ≠ 0 := by
    by_contra hall
    push Not at hall
    have hu0 : u = fun _ => 0 := by
      funext n; rw [← ht' n, hall n, zero_smul]
    rw [hu0] at ht
    have := tendsto_nhds_unique tendsto_const_nhds ht
    have := congrFun this 0
    rw [hx00] at this
    simp at this
  obtain ⟨n, hn⟩ := hex
  obtain ⟨k, hk⟩ := grow |t n| (c n) (abs_pos.mpr hn) (hc n)
  have h1 := (hb (k + 1) n).2
  rw [← ht' n, map_smul_eq_mul, Real.norm_eq_abs] at h1
  have h2 : q k x0 ≤ p (k + 1) x0 :=
    Seminorm.le_finset_sup_apply (Finset.mem_range.mpr (Nat.lt_succ_self k))
  rw [q_apply] at h2
  have h3 : |x0 k| = (2 : ℝ) ^ (k * k) := by simp [x0]
  rw [h3] at h2
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (t n))
  linarith

end OMA.MO389110Aux

theorem OMA.solution : type_of% @OMA.S_mo_389110.main := by
  intro h
  exact OMA.MO389110Aux.not_std (h ℝ (ℕ → ℝ) OMA.MO389110Aux.p OMA.MO389110Aux.p_mono
    OMA.MO389110Aux.p_ws OMA.MO389110Aux.std_univ _
    (Submodule.closed_of_finiteDimensional _))
