import OMAStatements.S_mo_173600
import Mathlib

open Polynomial Finset Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ a b
    simp only [OMA.S_mo_173600.qf1Diff, OMA.S_mo_173600.qf1Mul]
    ext1 <;> simp <;> ring
  · intro k _ q h
    simp only [OMA.S_mo_173600.qf1Diff] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ X_ne_zero)
    · exact h
  · intro k _ p
    simp only [OMA.S_mo_173600.qf1Diff]
    have : (∃ q : Polynomial k, X ^ 2 * q = p) ↔ X ^ 2 ∣ p := ⟨fun ⟨q, hq⟩ => ⟨q, hq.symm⟩,
      fun ⟨q, hq⟩ => ⟨q, hq.symm⟩⟩
    rw [this, X_pow_dvd_iff, ← coeff_zero_eq_eval_zero]
    constructor
    · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
    · rintro ⟨h0, h1⟩ d hd
      interval_cases d
      · exact h0
      · exact h1
  · intro k _ s hs a b c
    by_contra H
    push_neg at H
    let L : (Fin s → k) →ₗ[k] (k × k × k) :=
      { toFun := fun lam => (∑ i, lam i * a i, ∑ i, lam i * b i, ∑ i, lam i * c i)
        map_add' := fun x y => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Prod.mk_add_mk]
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply,
            Prod.smul_mk] }
    have hsurj : Function.Surjective L := fun t => by
      obtain ⟨lam, h1, h2, h3⟩ := H t.1 t.2.1 t.2.2
      exact ⟨lam, by simp [L, h1, h2, h3]⟩
    have hle := LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at hle
    simp at hle
    omega
  · intro k _ s hs a b c
    by_contra H
    push_neg at H
    let L : (Fin s → k × k) →ₗ[k] (Fin 4 → k) :=
      { toFun := fun α => OMA.S_mo_173600.syzygyMap a b c α
        map_add' := fun x y => by
          funext i
          fin_cases i <;>
            simp [OMA.S_mo_173600.syzygyMap, add_mul, Finset.sum_add_distrib] <;> ring
        map_smul' := fun r x => by
          funext i
          fin_cases i <;>
            simp [OMA.S_mo_173600.syzygyMap, Finset.mul_sum, mul_add] <;> ring_nf }
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact H x hx0 hx
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at hle
    simp at hle
    omega
  · intro C d
    have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ) < 2)
    have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d / 2 ^ (n + 1)) atTop (𝓝 0) :=
      h.comp (tendsto_add_atTop_nat 1)
    have hpos : (0:ℝ) < 1 / (2 * ((C:ℝ) + 1)) := by positivity
    obtain ⟨N, hN⟩ := (h2.eventually (gt_mem_nhds hpos)).exists
    refine ⟨N, ?_⟩
    have h2N : (0:ℝ) < 2 ^ (N + 1) := by positivity
    rw [div_lt_div_iff₀ h2N (by positivity)] at hN
    push_cast at hN
    rw [pow_succ] at hN
    have hp : (0:ℝ) ≤ ((N:ℝ) + 1) ^ d := by positivity
    have : (C:ℝ) * ((N:ℝ) + 1) ^ d < 2 ^ N := by nlinarith
    exact_mod_cast this
  · intro R _ f g hfg
    obtain ⟨h1, h2⟩ := hfg
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [OMA.S_mo_173600.koszulD2, Prod.mk_eq_zero] at hz
      exact h1 z hz.2
    · intro p
      constructor
      · intro hp
        simp only [OMA.S_mo_173600.koszulD1] at hp
        obtain ⟨z, hz1, hz2⟩ := h2 p.1 (-p.2) (by linear_combination hp)
        refine ⟨-z, ?_⟩
        simp only [OMA.S_mo_173600.koszulD2]
        ext
        · simp [hz1]
        · simp only
          linear_combination hz2
      · rintro ⟨z, rfl⟩
        simp only [OMA.S_mo_173600.koszulD1, OMA.S_mo_173600.koszulD2]
        ring
