import OMAStatements.S_mo_10783_c2
import Mathlib

namespace IW1_mo_10783

open Polynomial OMA.S_mo_10783_c2

theorem ev_nonneg (p : ℚ[X]) (hp : ∀ i, 0 ≤ p.coeff i) : 0 ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg (fun i _ => by simpa using hp i)

theorem ev_pos (p : ℚ[X]) (hp : ∀ i, 0 ≤ p.coeff i) (h0 : p ≠ 0) : 0 < p.eval 1 := by
  rw [eval_eq_sum_range]
  have hl : 0 < p.coeff p.natDegree :=
    lt_of_le_of_ne (hp _) (fun h => h0 (leadingCoeff_eq_zero.mp h.symm))
  calc (0:ℚ) < p.coeff p.natDegree * 1 ^ p.natDegree := by simpa using hl
    _ ≤ _ := Finset.single_le_sum (f := fun i => p.coeff i * 1 ^ i)
        (fun i _ => by simpa using hp i) (Finset.self_mem_range_succ _)

theorem ev_zero (p : ℚ[X]) (hp : ∀ i, 0 ≤ p.coeff i) (h : p.eval 1 = 0) : p = 0 := by
  by_contra h0
  exact (ev_pos p hp h0).ne' h

theorem inj : Function.Injective (algebraMap ℚ[X] K) := IsFractionRing.injective ℚ[X] K

theorem am_ne (g : ℚ[X]) (hg : g ≠ 0) : algebraMap ℚ[X] K g ≠ 0 := by
  intro h; exact hg (inj (by rw [h, map_zero]))

theorem SP_one : SP 1 := ⟨1, 1, fun i => by rw [coeff_one]; split_ifs <;> norm_num,
  fun i => by rw [coeff_one]; split_ifs <;> norm_num, one_ne_zero, by simp⟩

theorem SP_zero : SP 0 := ⟨0, 1, fun i => by simp,
  fun i => by rw [coeff_one]; split_ifs <;> norm_num, one_ne_zero, by simp⟩

theorem xm1_ne : xm1 ≠ 0 := by
  apply am_ne
  intro h
  have := congrArg (eval 0) h
  simp at this

theorem lemZ (a b : K) (ha : SP a) (hb : SP b) (h : a + b * xm1 = 0) : a = 0 := by
  obtain ⟨f, g, hf, hg, hg0, rfl⟩ := ha
  obtain ⟨f', g', hf', hg', hg0', rfl⟩ := hb
  have h1 := am_ne g hg0
  have h2 := am_ne g' hg0'
  have key : algebraMap ℚ[X] K (f * g' + f' * (X - 1) * g) = 0 := by
    unfold xm1 at h
    field_simp at h
    simp only [map_add, map_mul]
    linear_combination h
  have key2 : f * g' + f' * (X - 1) * g = 0 := inj (by rw [key, map_zero])
  have e := congrArg (eval 1) key2
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, sub_self, mul_zero, zero_mul,
    add_zero, eval_zero] at e
  have hpos := ev_pos g' hg' hg0'
  have hf0 : f.eval 1 = 0 := by
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [ev_zero f hf hf0, map_zero, zero_div]

theorem lemN (a b : K) (ha : SP a) (hb : SP b) (h : a + b = 0) : a = 0 := by
  obtain ⟨f, g, hf, hg, hg0, rfl⟩ := ha
  obtain ⟨f', g', hf', hg', hg0', rfl⟩ := hb
  have h1 := am_ne g hg0
  have h2 := am_ne g' hg0'
  have key : algebraMap ℚ[X] K (f * g' + f' * g) = 0 := by
    field_simp at h
    simp only [map_add, map_mul]
    linear_combination h
  have key2 : f * g' + f' * g = 0 := inj (by rw [key, map_zero])
  have e := congrArg (eval 1) key2
  simp only [eval_add, eval_mul, eval_zero] at e
  have hpos := ev_pos g' hg' hg0'
  have t1 := mul_nonneg (ev_nonneg f hf) (ev_nonneg g' hg')
  have t2 := mul_nonneg (ev_nonneg f' hf') (ev_nonneg g hg)
  have hf0 : f.eval 1 = 0 := by
    have : f.eval 1 * g'.eval 1 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [ev_zero f hf hf0, map_zero, zero_div]

theorem lemM (a c : K) (ha : SP a) (hc : SP c) (h : c = a * xm1) : a = 0 := by
  have hc0 : c = 0 := by
    obtain ⟨f, g, hf, hg, hg0, rfl⟩ := ha
    obtain ⟨f', g', hf', hg', hg0', rfl⟩ := hc
    have h1 := am_ne g hg0
    have h2 := am_ne g' hg0'
    have key : algebraMap ℚ[X] K (f' * g - f * (X - 1) * g') = 0 := by
      unfold xm1 at h
      field_simp at h
      rw [map_sub, map_mul, map_mul, map_mul]
      linear_combination h
    have key2 : f' * g - f * (X - 1) * g' = 0 := inj (by rw [key, map_zero])
    have e := congrArg (eval 1) key2
    simp only [eval_sub, eval_mul, eval_X, eval_one, sub_self, mul_zero, zero_mul,
      sub_zero, eval_zero] at e
    have hpos := ev_pos g hg hg0
    have hf0 : f'.eval 1 = 0 := by
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd h hpos.ne'
    rw [ev_zero f' hf' hf0, map_zero, zero_div]
  rw [hc0] at h
  rcases mul_eq_zero.mp h.symm with h | h
  · exact h
  · exact absurd h xm1_ne

theorem cmul (p q : ℚ[X]) (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) :
    ∀ i, 0 ≤ (p * q).coeff i := fun i => by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem SP_add (a b : K) (ha : SP a) (hb : SP b) : SP (a + b) := by
  obtain ⟨f, g, hf, hg, hg0, rfl⟩ := ha
  obtain ⟨f', g', hf', hg', hg0', rfl⟩ := hb
  have h1 := am_ne g hg0
  have h2 := am_ne g' hg0'
  refine ⟨f * g' + f' * g, g * g', fun i => ?_, cmul g g' hg hg', mul_ne_zero hg0 hg0', ?_⟩
  · rw [coeff_add]; exact add_nonneg (cmul f g' hf hg' i) (cmul f' g hf' hg i)
  · simp only [map_add, map_mul]
    field_simp

theorem main_pf :
    (∀ v : K, v ∈ C → -v ∈ C → v = 0) ∧
    (∀ φ : K →ₗ[K] K, (∀ c ∈ C, SP (φ c)) → φ = 0) ∧
    (-1 : K) ∉ C ∧
    C ≠ {v : K | ∀ φ : K →ₗ[K] K, (∀ c ∈ C, SP (φ c)) → SP (φ v)} := by
  have dual : ∀ φ : K →ₗ[K] K, (∀ c ∈ C, SP (φ c)) → φ = 0 := by
    intro φ hφ
    have hlin : ∀ c, φ c = c * φ 1 := fun c => by
      rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]
    have h1 : SP (φ 1) := hφ 1 ⟨1, 0, SP_one, SP_zero, by ring⟩
    have h2 : SP (φ xm1) := hφ xm1 ⟨0, 1, SP_zero, SP_one, by ring⟩
    have h0 : φ 1 = 0 := lemM (φ 1) (φ xm1) h1 h2 (by rw [hlin xm1, mul_comm])
    ext
    simp [h0]
  have notin : (-1 : K) ∉ C := by
    rintro ⟨r₁, r₂, h1, h2, h⟩
    have hz := lemZ (1 + r₁) r₂ (SP_add _ _ SP_one h1) h2 (by linear_combination -h)
    have := lemN 1 r₁ SP_one h1 hz
    exact one_ne_zero this
  refine ⟨?_, dual, notin, ?_⟩
  · rintro v ⟨r₁, r₂, h1, h2, hv⟩ ⟨s₁, s₂, k1, k2, hw⟩
    have hz := lemZ (r₁ + s₁) (r₂ + s₂) (SP_add _ _ h1 k1) (SP_add _ _ h2 k2)
      (by linear_combination -hv - hw)
    have hr1 := lemN r₁ s₁ h1 k1 hz
    have hs1 : s₁ = 0 := by rw [hr1, zero_add] at hz; exact hz
    have h22 : (r₂ + s₂) * xm1 = 0 := by linear_combination -hv - hw - (1 : K) * hz
    have h23 : r₂ + s₂ = 0 := (mul_eq_zero.mp h22).resolve_right xm1_ne
    have hr2 := lemN r₂ s₂ h2 k2 h23
    rw [hv, hr1, hr2]; ring
  · intro h
    apply notin
    rw [h]
    intro φ hφ
    rw [dual φ hφ]
    exact SP_zero

end IW1_mo_10783

theorem OMA.solution : type_of% @OMA.S_mo_10783_c2.main := IW1_mo_10783.main_pf
