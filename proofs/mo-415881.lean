import OMAStatements.S_mo_415881
import Mathlib
-- Credit: @pankajarm

namespace OMA.X278w3C

open ValuativeRel

section
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

lemma val_one_of_res_ne {s : 𝒪[K]} (h : IsLocalRing.residue 𝒪[K] s ≠ 0) :
    valuation K (s : K) = 1 :=
  (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.1
    ((IsLocalRing.residue_ne_zero_iff_isUnit s).1 h)

lemma res_eq_zero_iff (s : 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] s = 0 ↔ valuation K (s : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one]
  have := s.2
  constructor
  · intro h; exact lt_of_le_of_ne s.2 h
  · intro h; exact ne_of_lt h

lemma int_mem {x : K} (h : valuation K x ≤ 1) : x ∈ 𝒪[K] := h

variable (ε : 𝒪[K]) (hε : ¬ IsSquare (IsLocalRing.residue 𝒪[K] ε))
include hε

lemma res_eps_ne : IsLocalRing.residue 𝒪[K] ε ≠ 0 := by
  intro h; exact hε ⟨0, by rw [h]; ring⟩

lemma val_eps : valuation K (ε : K) = 1 := val_one_of_res_ne (res_eps_ne ε hε)

lemma val_one_sub (t : K) (ht : valuation K t ≤ 1) :
    valuation K (1 - (ε : K) * t ^ 2) = 1 := by
  let s : 𝒪[K] := ⟨t, ht⟩
  have : (1 - (ε : K) * t ^ 2) = ((1 - ε * s ^ 2 : 𝒪[K]) : K) := by simp [s]
  rw [this]
  apply val_one_of_res_ne
  intro h
  rw [map_sub, map_one, map_mul, map_pow, sub_eq_zero] at h
  apply hε
  have hs : IsLocalRing.residue 𝒪[K] s ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  refine ⟨(IsLocalRing.residue 𝒪[K] s)⁻¹, ?_⟩
  field_simp
  rw [h]

lemma val_sq_sub (t : K) (ht : valuation K t ≤ 1) :
    valuation K (t ^ 2 - (ε : K)) = 1 := by
  let s : 𝒪[K] := ⟨t, ht⟩
  have : (t ^ 2 - (ε : K)) = ((s ^ 2 - ε : 𝒪[K]) : K) := by simp [s]
  rw [this]
  apply val_one_of_res_ne
  intro h
  rw [map_sub, map_pow, sub_eq_zero] at h
  exact hε ⟨IsLocalRing.residue 𝒪[K] s, by rw [← h]; ring⟩

lemma val_norm (x y : K) :
    valuation K (x ^ 2 - (ε : K) * y ^ 2) = (max (valuation K x) (valuation K y)) ^ 2 := by
  rcases le_total (valuation K y) (valuation K x) with hxy | hxy
  · rw [max_eq_left hxy]
    by_cases hx : x = 0
    · have : valuation K y = 0 := le_antisymm (by simpa [hx] using hxy) zero_le
      rw [(valuation K).zero_iff] at this
      simp [hx, this]
    · have e : x ^ 2 - (ε : K) * y ^ 2 = x ^ 2 * (1 - (ε : K) * (y / x) ^ 2) := by
        field_simp
      rw [e, map_mul, val_one_sub ε hε, mul_one, map_pow]
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((valuation K).ne_zero_iff.2 hx))]; exact hxy
  · rw [max_eq_right hxy]
    by_cases hy : y = 0
    · have : valuation K x = 0 := le_antisymm (by simpa [hy] using hxy) zero_le
      rw [(valuation K).zero_iff] at this
      simp [hy, this]
    · have e : x ^ 2 - (ε : K) * y ^ 2 = y ^ 2 * ((x / y) ^ 2 - (ε : K)) := by
        field_simp
      rw [e, map_mul, val_sq_sub ε hε, mul_one, map_pow]
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((valuation K).ne_zero_iff.2 hy))]; exact hxy

end

section VG
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

lemma sq_le_sq_iff (γ δ : ValueGroupWithZero K) : γ ^ 2 ≤ δ ^ 2 ↔ γ ≤ δ :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

lemma sq_lt_sq_iff (γ δ : ValueGroupWithZero K) : γ ^ 2 < δ ^ 2 ↔ γ < δ :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

lemma unif_pos : (0 : ValueGroupWithZero K) < uniformizer K := uniformizer_pos

lemma lt_mul_unif_iff (γ : ValueGroupWithZero K) (n : ℕ) :
    γ < uniformizer K ^ n ↔ γ ≤ uniformizer K ^ (n + 1) := by
  have hp : (0 : ValueGroupWithZero K) < uniformizer K ^ n := pow_pos unif_pos n
  rw [pow_succ', ← div_le_iff₀ hp, le_uniformizer_iff, div_lt_one₀ hp]

lemma lemB (γ : ValueGroupWithZero K) (n : ℕ) (h : γ ^ 2 ≤ uniformizer K ^ (2 * n + 1)) :
    γ ≤ uniformizer K ^ (n + 1) := by
  rw [← lt_mul_unif_iff, ← sq_lt_sq_iff, ← pow_mul, mul_comm n 2]
  refine lt_of_le_of_lt h ?_
  exact pow_lt_pow_right_of_lt_one₀ unif_pos uniformizer_lt_one (by omega)

lemma lemB' (γ : ValueGroupWithZero K) (n : ℕ) :
    γ ^ 2 ≤ uniformizer K ^ (2 * n + 1) ↔ γ ^ 2 ≤ uniformizer K ^ (2 * n + 2) := by
  constructor
  · intro h
    have := lemB γ n h
    rw [← sq_le_sq_iff, ← pow_mul] at this
    convert this using 2; ring
  · intro h
    exact h.trans (pow_le_pow_of_le_one zero_le uniformizer_lt_one.le (by omega))

lemma sq_le_even_iff (γ : ValueGroupWithZero K) (n : ℕ) :
    γ ^ 2 ≤ uniformizer K ^ (2 * n) ↔ γ ≤ uniformizer K ^ n := by
  rw [pow_mul', sq_le_sq_iff]

lemma lemC (γ : ValueGroupWithZero K) : uniformizer K * γ ^ 2 ≠ 1 := by
  intro h
  rcases lt_or_ge γ 1 with h1 | h1
  · have : uniformizer K * γ ^ 2 < 1 := by
      calc uniformizer K * γ ^ 2 ≤ uniformizer K * 1 := by
            gcongr; exact pow_le_one₀ zero_le h1.le
        _ < 1 := by rw [mul_one]; exact uniformizer_lt_one
    rw [h] at this; exact lt_irrefl _ this
  · have hγ : (0 : ValueGroupWithZero K) < γ := lt_of_lt_of_le zero_lt_one h1
    have h3 : 1 ≤ uniformizer K * γ := by
      rcases eq_or_lt_of_le h1 with h4 | h4
      · rw [← h4] at h; simp at h; exact absurd h (ne_of_lt uniformizer_lt_one)
      · have : γ⁻¹ ≤ uniformizer K := le_uniformizer_iff.2 (inv_lt_one_of_one_lt₀ h4)
        rw [inv_le_iff_one_le_mul₀ hγ] at this
        exact this
    have : 1 ≤ (uniformizer K * γ) ^ 2 := one_le_pow₀ h3
    have e : (uniformizer K * γ) ^ 2 = uniformizer K * (uniformizer K * γ ^ 2) := by
      rw [mul_pow, sq (uniformizer K), mul_assoc]
    rw [e, h, mul_one] at this
    exact absurd this (not_le.2 uniformizer_lt_one)

lemma sq_eq_one (γ : ValueGroupWithZero K) (h : γ ^ 2 = 1) : γ = 1 := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num : (2:ℕ) ≠ 0)).1 (by rw [h, one_pow])

end VG

section Q
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
open OMA.S_mo_415881

structure Hyp (ϖ a c : K) (ε : 𝒪[K]) : Prop where
  h2 : ringChar 𝓀[K] ≠ 2
  hϖ : valuation K ϖ = uniformizer K
  hc : c ≠ 0
  ha : a = c ^ 2 * ε
  hε : ¬ IsSquare (IsLocalRing.residue 𝒪[K] ε)

variable {ϖ a c : K} {ε : 𝒪[K]}

lemma Hyp.val_two (H : Hyp ϖ a c ε) : valuation K (2 : K) = 1 := by
  have h : IsLocalRing.residue 𝒪[K] (1 + 1 : 𝒪[K]) ≠ 0 := by
    rw [map_add, map_one, one_add_one_eq_two]; exact Ring.two_ne_zero H.h2
  have := val_one_of_res_ne h
  rw [← one_add_one_eq_two]
  exact this

lemma Hyp.two_ne (H : Hyp ϖ a c ε) : (2 : K) ≠ 0 := by
  intro h; have := H.val_two; rw [h, map_zero] at this; exact zero_ne_one this

lemma Hyp.ϖ_ne (H : Hyp ϖ a c ε) : ϖ ≠ 0 := by
  intro h; have := H.hϖ; rw [h, map_zero] at this; exact uniformizer_ne_zero this.symm

lemma Hyp.norm_eq (H : Hyp ϖ a c ε) (x y : K) :
    valuation K (x ^ 2 - a * y ^ 2) = (max (valuation K x) (valuation K (c * y))) ^ 2 := by
  rw [← val_norm ε H.hε, H.ha]; ring_nf

/-- the level of an element. -/
noncomputable def lam (c : K) (x : QuaternionAlgebra K a 0 ϖ) : ValueGroupWithZero K :=
  max (valuation K (x.re - 1)) (valuation K (c * x.imI))

/-- the filtration predicate. -/
def PL (c : K) (m : ℕ) (x : QuaternionAlgebra K a 0 ϖ) : Prop :=
  x.imJ = 0 ∧ x.imK = 0 ∧ x.re ^ 2 - a * x.imI ^ 2 = 1 ∧ lam c x ^ 2 ≤ uniformizer K ^ m

lemma sig_iff (H : Hyp ϖ a c ε) (x : QuaternionAlgebra K a 0 ϖ) :
    sigma a ϖ x * x = 1 ↔ x.imJ = 0 ∧ x.imK = 0 ∧ x.re ^ 2 - a * x.imI ^ 2 = 1 := by
  rw [QuaternionAlgebra.ext_iff]
  simp only [sigma, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one]
  constructor
  · rintro ⟨hre, -, hJ, hK⟩
    have hNJ : 2 * ((x.re ^ 2 - a * x.imI ^ 2) * x.imJ) = 0 := by
      linear_combination x.re * hJ + a * x.imI * hK
    have hNK : 2 * ((x.re ^ 2 - a * x.imI ^ 2) * x.imK) = 0 := by
      linear_combination x.re * hK + x.imI * hJ
    rw [mul_eq_zero, or_iff_right H.two_ne] at hNJ hNK
    by_cases hN : x.re ^ 2 - a * x.imI ^ 2 = 0
    · exfalso
      have e : ϖ * (x.imJ ^ 2 - a * x.imK ^ 2) = 1 := by linear_combination hre - hN
      have := congrArg (valuation K) e
      rw [map_mul, H.norm_eq, map_one, H.hϖ] at this
      exact lemC _ this
    · rw [mul_eq_zero, or_iff_right hN] at hNJ hNK
      refine ⟨hNJ, hNK, ?_⟩
      rw [hNJ, hNK] at hre
      linear_combination hre
  · rintro ⟨hJ, hK, hN⟩
    rw [hJ, hK]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf
    · linear_combination hN

lemma filt_iff (H : Hyp ϖ a c ε) (d : (QuaternionAlgebra K a 0 ϖ)ˣ) (m : ℕ) :
    d ∈ filtSet K a ϖ m ↔ PL c m (d : QuaternionAlgebra K a 0 ϖ) := by
  unfold filtSet PL
  simp only [Set.mem_ofPred_eq]
  rw [sig_iff H]
  constructor
  · rintro ⟨⟨hJ, hK, hN⟩, -, hl⟩
    refine ⟨hJ, hK, hN, ?_⟩
    unfold nrd at hl
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_sub,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
      QuaternionAlgebra.imK_one, hJ, hK] at hl
    convert hl using 1
    unfold lam
    rw [← H.norm_eq]; congr 1; ring
  · rintro ⟨hJ, hK, hN, hl⟩
    refine ⟨⟨hJ, hK, hN⟩, ?_, ?_⟩
    · unfold nrd
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, hJ, hK]
      convert map_one (valuation K) using 2
      linear_combination hN
    · unfold nrd
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.re_sub,
        QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
        QuaternionAlgebra.imK_one, hJ, hK]
      convert hl using 1
      unfold lam
      rw [← H.norm_eq]; congr 1; ring

lemma mulL (x y : QuaternionAlgebra K a 0 ϖ) (hxJ : x.imJ = 0) (hxK : x.imK = 0)
    (hyJ : y.imJ = 0) (hyK : y.imK = 0) :
    (x * y).re = x.re * y.re + a * x.imI * y.imI ∧
    (x * y).imI = x.re * y.imI + x.imI * y.re ∧ (x * y).imJ = 0 ∧ (x * y).imK = 0 := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, hxJ, hxK, hyJ, hyK]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma Hyp.bnd (H : Hyp ϖ a c ε) (x y : K) (h : x ^ 2 - a * y ^ 2 = 1) :
    valuation K x ≤ 1 ∧ valuation K (c * y) ≤ 1 := by
  have := H.norm_eq x y
  rw [h, map_one] at this
  have h1 := sq_eq_one _ this.symm
  exact ⟨h1 ▸ le_max_left _ _, h1 ▸ le_max_right _ _⟩

lemma Hyp.lam_mul (H : Hyp ϖ a c ε) {m n : ℕ} (x y : QuaternionAlgebra K a 0 ϖ) (hx : PL c m x)
    (hy : PL c n y) : lam c (x * y) ≤ max (lam c x) (lam c y) := by
  obtain ⟨hxJ, hxK, hxN, -⟩ := hx
  obtain ⟨hyJ, hyK, hyN, -⟩ := hy
  obtain ⟨hre, hI, -, -⟩ := mulL x y hxJ hxK hyJ hyK
  obtain ⟨bx1, bx2⟩ := H.bnd _ _ hxN
  obtain ⟨by1, by2⟩ := H.bnd _ _ hyN
  have lx1 : valuation K (x.re - 1) ≤ lam c x := le_max_left _ _
  have lx2 : valuation K (c * x.imI) ≤ lam c x := le_max_right _ _
  have ly1 : valuation K (y.re - 1) ≤ lam c y := le_max_left _ _
  have ly2 : valuation K (c * y.imI) ≤ lam c y := le_max_right _ _
  set M := max (lam c x) (lam c y)
  have hxM : lam c x ≤ M := le_max_left _ _
  have hyM : lam c y ≤ M := le_max_right _ _
  have ve := val_eps ε H.hε
  unfold lam
  apply max_le
  · have e : (x * y).re - 1 = x.re * (y.re - 1) + (x.re - 1) +
        (ε : K) * ((c * x.imI) * (c * y.imI)) := by
      rw [hre]; linear_combination (x.imI * y.imI) * H.ha
    rw [e]
    refine (valuation K).map_add_le ((valuation K).map_add_le ?_ ?_) ?_
    · rw [map_mul]; exact mul_le_of_le_one_of_le bx1 (ly1.trans hyM)
    · exact lx1.trans hxM
    · rw [map_mul, ve, one_mul, map_mul]
      exact mul_le_of_le_of_le_one (lx2.trans hxM) by2
  · have e : c * (x * y).imI = x.re * (c * y.imI) + (c * x.imI) * (y.re - 1) +
        c * x.imI := by rw [hI]; ring
    rw [e]
    refine (valuation K).map_add_le ((valuation K).map_add_le ?_ ?_) ?_
    · rw [map_mul]; exact mul_le_of_le_one_of_le bx1 (ly2.trans hyM)
    · rw [map_mul]
      have hl : valuation K (y.re - 1) ≤ 1 := by
        have : y.re - 1 = y.re + (-1) := by ring
        rw [this]; exact (valuation K).map_add_le by1 (by rw [Valuation.map_neg, map_one])
      exact mul_le_of_le_of_le_one (lx2.trans hxM) hl
    · exact lx2.trans hxM

lemma Hyp.PL_mul (H : Hyp ϖ a c ε) {m : ℕ} (x y : QuaternionAlgebra K a 0 ϖ) (hx : PL c m x)
    (hy : PL c m y) : PL c m (x * y) := by
  have hl := H.lam_mul x y hx hy
  obtain ⟨hxJ, hxK, hxN, hxl⟩ := hx
  obtain ⟨hyJ, hyK, hyN, hyl⟩ := hy
  obtain ⟨hre, hI, hJ, hK⟩ := mulL x y hxJ hxK hyJ hyK
  refine ⟨hJ, hK, ?_, ?_⟩
  · rw [hre, hI]
    linear_combination (y.re ^ 2 - a * y.imI ^ 2) * hxN + hyN
  · refine le_trans (pow_le_pow_left₀ zero_le hl 2) ?_
    rcases le_total (lam c x) (lam c y) with h | h
    · rw [max_eq_right h]; exact hyl
    · rw [max_eq_left h]; exact hxl

lemma PL_star {m : ℕ} (x : QuaternionAlgebra K a 0 ϖ) (hx : PL c m x) : PL c m (star x) := by
  obtain ⟨hxJ, hxK, hxN, hxl⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hxJ]
  · simp [hxK]
  · simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star]; linear_combination hxN
  · unfold lam at *
    simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, mul_neg,
      Valuation.map_neg]
    simpa using hxl

lemma PL_mul_star {m : ℕ} (x : QuaternionAlgebra K a 0 ϖ) (hx : PL c m x) : x * star x = 1 := by
  obtain ⟨hxJ, hxK, hxN, -⟩ := hx
  ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, hxJ, hxK] <;> first | linear_combination hxN | ring

lemma PL_star_mul {m : ℕ} (x : QuaternionAlgebra K a 0 ϖ) (hx : PL c m x) : star x * x = 1 := by
  obtain ⟨hxJ, hxK, hxN, -⟩ := hx
  ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, hxJ, hxK] <;> first | linear_combination hxN | ring

lemma PL_one (m : ℕ) : PL c m (1 : QuaternionAlgebra K a 0 ϖ) := by
  refine ⟨rfl, rfl, by simp, ?_⟩
  unfold lam
  simp

/-- The filtration subgroups. -/
def Tf (H : Hyp ϖ a c ε) (m : ℕ) : Subgroup (QuaternionAlgebra K a 0 ϖ)ˣ where
  carrier := filtSet K a ϖ m
  mul_mem' := by
    intro x y hx hy
    rw [filt_iff H] at hx hy ⊢
    exact H.PL_mul _ _ hx hy
  one_mem' := by
    rw [filt_iff H]; exact PL_one m
  inv_mem' := by
    intro x hx
    rw [filt_iff H] at hx ⊢
    rw [Units.inv_eq_of_mul_eq_one_right (PL_mul_star _ hx)]
    exact PL_star _ hx

lemma mem_Tf (H : Hyp ϖ a c ε) (m : ℕ) (d : (QuaternionAlgebra K a 0 ϖ)ˣ) :
    d ∈ Tf H m ↔ PL c m (d : QuaternionAlgebra K a 0 ϖ) := filt_iff H d m

lemma Tf_eq (H : Hyp ϖ a c ε) (n : ℕ) : Tf H (2 * n + 2) = Tf H (2 * n + 1) := by
  ext d
  rw [mem_Tf, mem_Tf]
  unfold PL
  rw [lemB']

end Q

section R
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
open OMA.S_mo_415881

/-- residue of an integral element. -/
noncomputable def rs (x : K) (h : valuation K x ≤ 1) : 𝓀[K] :=
  IsLocalRing.residue 𝒪[K] ⟨x, h⟩

lemma rs_eq_iff (x y : K) (hx : valuation K x ≤ 1) (hy : valuation K y ≤ 1) :
    rs x hx = rs y hy ↔ valuation K (x - y) < 1 := by
  unfold rs
  rw [← sub_eq_zero, ← map_sub, res_eq_zero_iff]
  rfl

lemma rs_zero_iff (x : K) (hx : valuation K x ≤ 1) : rs x hx = 0 ↔ valuation K x < 1 := by
  unfold rs; rw [res_eq_zero_iff]

lemma rs_add (x y : K) (hx : valuation K x ≤ 1) (hy : valuation K y ≤ 1)
    (h : valuation K (x + y) ≤ 1) : rs x hx + rs y hy = rs (x + y) h := by
  unfold rs; rw [← map_add]; rfl

lemma rs_mul (x y : K) (hx : valuation K x ≤ 1) (hy : valuation K y ≤ 1)
    (h : valuation K (x * y) ≤ 1) : rs x hx * rs y hy = rs (x * y) h := by
  unfold rs; rw [← map_mul]; rfl

lemma rs_one (h : valuation K (1 : K) ≤ 1) : rs 1 h = 1 := by
  unfold rs; rw [← map_one (IsLocalRing.residue 𝒪[K])]; rfl

lemma unif_pow_lt_one {n : ℕ} (hn : 1 ≤ n) : uniformizer K ^ n < 1 :=
  pow_lt_one₀ zero_le uniformizer_lt_one (by omega)

variable {ϖ a c : K} {ε : 𝒪[K]}

lemma val_sub_one_le (x : K) (hx : valuation K x ≤ 1) : valuation K (x - 1) ≤ 1 := by
  have : x - 1 = x + (-1) := by ring
  rw [this]; exact (valuation K).map_add_le hx (by rw [Valuation.map_neg, map_one])

lemma lev {n : ℕ} {x : QuaternionAlgebra K a 0 ϖ} (hx : PL c (2 * n) x) :
    valuation K (x.re - 1) ≤ uniformizer K ^ n ∧ valuation K (c * x.imI) ≤ uniformizer K ^ n := by
  have := (sq_le_even_iff _ n).1 hx.2.2.2
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

lemma Hyp.qbound (H : Hyp ϖ a c ε) {n : ℕ} {x : QuaternionAlgebra K a 0 ϖ}
    (hx : PL c (2 * n) x) : valuation K (c * x.imI / ϖ ^ n) ≤ 1 := by
  rw [map_div₀, map_pow, H.hϖ, div_le_one₀ (pow_pos unif_pos n)]
  exact (lev hx).2

lemma Hyp.lemD (H : Hyp ϖ a c ε) {x : QuaternionAlgebra K a 0 ϖ} (hN : x.re ^ 2 - a * x.imI ^ 2 = 1)
    (h1 : valuation K (x.re - 1) < 1) :
    valuation K (x.re - 1) = valuation K (c * x.imI) ^ 2 := by
  have e : (x.re - 1) * (2 + (x.re - 1)) = (ε : K) * (c * x.imI) ^ 2 := by
    linear_combination hN + x.imI ^ 2 * H.ha
  have h2 : valuation K (2 + (x.re - 1)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [H.val_two]; exact h1), H.val_two]
  have := congrArg (valuation K) e
  rwa [map_mul, map_mul, h2, mul_one, val_eps ε H.hε, one_mul, map_pow] at this

/-- the map on the level `2n` piece. -/
noncomputable def Hyp.psi (H : Hyp ϖ a c ε) (n : ℕ) (hn : 1 ≤ n) :
    Tf H (2 * n) →* Multiplicative 𝓀[K] where
  toFun d := Multiplicative.ofAdd
    (rs (c * ((d : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI / ϖ ^ n)
      (H.qbound ((mem_Tf H _ _).1 d.2)))
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    rw [rs_zero_iff]
    simp
  map_mul' := by
    intro x y
    rw [← ofAdd_add]
    congr 1
    have hx := (mem_Tf H _ _).1 x.2
    have hy := (mem_Tf H _ _).1 y.2
    rw [rs_add _ _ _ _ ((valuation K).map_add_le (H.qbound hx) (H.qbound hy)), rs_eq_iff]
    obtain ⟨-, hI, -, -⟩ := mulL _ _ hx.1 hx.2.1 hy.1 hy.2.1
    have e : c * ((↑(x * y) : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI /
        ϖ ^ n - (c * ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI / ϖ ^ n +
        c * ((y : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI / ϖ ^ n) =
        (((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).re - 1) *
          (c * ((y : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI / ϖ ^ n) +
        (c * ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI / ϖ ^ n) *
          (((y : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).re - 1) := by
      simp only [Subgroup.coe_mul, Units.val_mul]
      rw [hI]
      have := pow_ne_zero n H.ϖ_ne
      field_simp
      ring
    rw [e]
    have l1 := (lev hx).1
    have l2 := (lev hy).1
    have hp := unif_pow_lt_one (K := K) hn
    apply (valuation K).map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_of_le_one le_rfl (H.qbound hy)).trans_lt (l1.trans_lt hp)
    · rw [map_mul]
      exact (mul_le_of_le_one_of_le (H.qbound hx) le_rfl).trans_lt (l2.trans_lt hp)

lemma Hyp.psi_ker (H : Hyp ϖ a c ε) (n : ℕ) (hn : 1 ≤ n) :
    (H.psi n hn).ker = (Tf H (2 * n + 1)).subgroupOf (Tf H (2 * n)) := by
  ext d
  have hx := (mem_Tf H _ _).1 d.2
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_Tf]
  show Multiplicative.ofAdd _ = 1 ↔ _
  rw [ofAdd_eq_one, rs_zero_iff, map_div₀, map_pow, H.hϖ, div_lt_one₀ (pow_pos unif_pos n),
    lt_mul_unif_iff]
  obtain ⟨hJ, hK, hN, -⟩ := hx
  unfold PL
  rw [lemB', show 2 * n + 2 = 2 * (n + 1) by ring, sq_le_even_iff]
  constructor
  · intro h
    refine ⟨hJ, hK, hN, max_le ?_ h⟩
    have h1 : valuation K (((d : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).re
        - 1) < 1 := (lev ((mem_Tf H _ _).1 d.2)).1.trans_lt (unif_pow_lt_one hn)
    rw [H.lemD hN h1]
    exact (pow_le_of_le_one zero_le (h.trans (pow_le_one₀ zero_le uniformizer_lt_one.le))
      (by norm_num)).trans h
  · rintro ⟨-, -, -, h⟩
    exact (le_max_right _ _).trans h

/-- Cayley parametrisation. -/
noncomputable def cay (ϖ a c : K) (ε : 𝒪[K]) (s : K) : QuaternionAlgebra K a 0 ϖ :=
  ⟨(1 + (ε : K) * s ^ 2) / (1 - (ε : K) * s ^ 2), 2 * s / ((1 - (ε : K) * s ^ 2) * c), 0, 0⟩

lemma Hyp.cay_N (H : Hyp ϖ a c ε) (s : K) (hs : valuation K s ≤ 1) :
    (cay ϖ a c ε s).re ^ 2 - a * (cay ϖ a c ε s).imI ^ 2 = 1 := by
  have h1 : (1 - (ε : K) * s ^ 2) ≠ 0 := by
    intro h; have := val_one_sub ε H.hε s hs; rw [h, map_zero] at this; exact zero_ne_one this
  have := H.hc
  simp only [cay]
  rw [H.ha]
  field_simp
  ring

lemma Hyp.cay_cI (H : Hyp ϖ a c ε) (s : K) :
    c * (cay ϖ a c ε s).imI = 2 * s / (1 - (ε : K) * s ^ 2) := by
  have := H.hc
  simp only [cay]
  field_simp

lemma Hyp.cay_lam (H : Hyp ϖ a c ε) (s : K) (hs : valuation K s ≤ 1) :
    lam c (cay ϖ a c ε s) ≤ valuation K s := by
  have h1 : (1 - (ε : K) * s ^ 2) ≠ 0 := by
    intro h; have := val_one_sub ε H.hε s hs; rw [h, map_zero] at this; exact zero_ne_one this
  unfold lam
  rw [H.cay_cI]
  apply max_le
  · have e : (cay ϖ a c ε s).re - 1 = (2 * (ε : K) * s) * s / (1 - (ε : K) * s ^ 2) := by
      simp only [cay]; field_simp; ring
    rw [e, map_div₀, val_one_sub ε H.hε s hs, div_one, map_mul, map_mul, map_mul, H.val_two,
      val_eps ε H.hε, one_mul, one_mul]
    exact mul_le_of_le_of_le_one le_rfl hs
  · rw [map_div₀, val_one_sub ε H.hε s hs, div_one, map_mul, H.val_two, one_mul]

lemma Hyp.cay_PL (H : Hyp ϖ a c ε) (s : K) (hs : valuation K s ≤ 1) (m : ℕ)
    (h : valuation K s ^ 2 ≤ uniformizer K ^ m) : PL c m (cay ϖ a c ε s) :=
  ⟨rfl, rfl, H.cay_N s hs, (pow_le_pow_left₀ zero_le (H.cay_lam s hs) 2).trans h⟩

/-- Cayley unit. -/
noncomputable def Hyp.cayU (H : Hyp ϖ a c ε) (s : K) (hs : valuation K s ≤ 1) :
    (QuaternionAlgebra K a 0 ϖ)ˣ :=
  ⟨cay ϖ a c ε s, star (cay ϖ a c ε s),
    PL_mul_star _ (H.cay_PL s hs 0 (by rw [pow_zero]; exact pow_le_one₀ zero_le hs)),
    PL_star_mul _ (H.cay_PL s hs 0 (by rw [pow_zero]; exact pow_le_one₀ zero_le hs))⟩

lemma Hyp.psi_surj (H : Hyp ϖ a c ε) (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (H.psi n hn) := by
  intro r
  obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) (Multiplicative.toAdd r / 2)
  have hy1 : valuation K (y : K) ≤ 1 := y.2
  have hsn : valuation K (ϖ ^ n * (y : K)) ≤ uniformizer K ^ n := by
    rw [map_mul, map_pow, H.hϖ]; exact mul_le_of_le_of_le_one le_rfl hy1
  have hs : valuation K (ϖ ^ n * (y : K)) ≤ 1 :=
    hsn.trans (pow_le_one₀ zero_le uniformizer_lt_one.le)
  have hmem : H.cayU _ hs ∈ Tf H (2 * n) :=
    (mem_Tf H _ _).2 (H.cay_PL _ hs _ ((sq_le_even_iff _ n).2 hsn))
  refine ⟨⟨H.cayU _ hs, hmem⟩, ?_⟩
  rw [← ofAdd_toAdd r]
  show Multiplicative.ofAdd _ = _
  congr 1
  have h2y : valuation K (2 * (y : K)) ≤ 1 := by rw [map_mul, H.val_two, one_mul]; exact hy1
  have hsl : valuation K (ϖ ^ n * (y : K)) < 1 := hsn.trans_lt (unif_pow_lt_one hn)
  have h1 : (1 - (ε : K) * (ϖ ^ n * (y : K)) ^ 2) ≠ 0 := by
    intro h; have := val_one_sub ε H.hε _ hs; rw [h, map_zero] at this; exact zero_ne_one this
  have hp := pow_ne_zero n H.ϖ_ne
  rw [(rs_eq_iff _ _ _ h2y).2]
  · unfold rs
    have : (⟨2 * (y : K), h2y⟩ : 𝒪[K]) = (1 + 1) * y :=
      Subtype.ext (by show 2 * (y : K) = (1 + 1) * (y : K); ring)
    rw [this, map_mul, map_add, map_one, one_add_one_eq_two, hy]
    exact mul_div_cancel₀ _ (Ring.two_ne_zero H.h2)
  · show valuation K (c * (cay ϖ a c ε (ϖ ^ n * (y : K))).imI / ϖ ^ n - 2 * (y : K)) < 1
    rw [H.cay_cI]
    have e : 2 * (ϖ ^ n * (y : K)) / (1 - (ε : K) * (ϖ ^ n * (y : K)) ^ 2) / ϖ ^ n -
        2 * (y : K) = (2 * (ε : K) * y) * (ϖ ^ n * (y : K)) ^ 2 /
          (1 - (ε : K) * (ϖ ^ n * (y : K)) ^ 2) := by
      generalize hD : (1 - (ε : K) * (ϖ ^ n * (y : K)) ^ 2) = D at h1 ⊢
      field_simp
      linear_combination (2 * (y : K)) * hD
    rw [e, map_div₀, val_one_sub ε H.hε _ hs, div_one, map_mul, map_mul, map_mul, H.val_two,
      val_eps ε H.hε, one_mul, one_mul, map_pow]
    exact (mul_le_of_le_one_of_le hy1 le_rfl).trans_lt
      (pow_lt_one₀ zero_le hsl (by norm_num))

end R

section F
variable {F : Type*} [Field F] (e : F)
open Polynomial

/-- the quadratic extension. -/
abbrev KL := AdjoinRoot (X ^ 2 - C e)

/-- embedding of `u + v √e`. -/
noncomputable def emb (u v : F) : KL e := AdjoinRoot.mk (X ^ 2 - C e) (C u + C v * X)

lemma emb_mul (u v u' v' : F) :
    emb e u v * emb e u' v' = emb e (u * u' + e * v * v') (u * v' + v * u') := by
  unfold emb
  rw [← map_mul, AdjoinRoot.mk_eq_mk]
  refine ⟨C (v * v'), ?_⟩
  simp only [map_add, map_mul]
  ring

lemma emb_one : emb e 1 0 = 1 := by
  unfold emb; simp

lemma emb_inj {u v u' v' : F} (h : emb e u v = emb e u' v') : u = u' ∧ v = v' := by
  unfold emb at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have h0 : C u + C v * X - (C u' + C v' * X) = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_degree_lt h
    rw [degree_X_pow_sub_C (by norm_num)]
    have : C u + C v * X - (C u' + C v' * X) = C (v - v') * X + C (u - u') := by
      simp only [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt degree_linear_le (by exact_mod_cast (by norm_num : (1 : ℕ) < 2))
  have h1 := congrArg (fun p => Polynomial.coeff p 0) h0
  have h2 := congrArg (fun p => Polynomial.coeff p 1) h0
  simp at h1 h2
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

variable {e}
lemma irr (he : ¬ IsSquare e) : Irreducible (X ^ 2 - C e : F[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]; simp
  · intro x hx
    apply he
    refine ⟨x, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    rw [← hx]; ring

lemma den_ne (he : ¬ IsSquare e) (t : F) : 1 - e * t ^ 2 ≠ 0 := by
  intro h
  apply he
  have ht : t ≠ 0 := by rintro rfl; simp at h
  refine ⟨t⁻¹, ?_⟩
  field_simp
  linear_combination -h

/-- Cayley first coordinate. -/
noncomputable def pa (e t : F) : F := (1 + e * t ^ 2) / (1 - e * t ^ 2)
/-- Cayley second coordinate. -/
noncomputable def pb (e t : F) : F := 2 * t / (1 - e * t ^ 2)

lemma pa_add_one (he : ¬ IsSquare e) (t : F) : pa e t + 1 = 2 / (1 - e * t ^ 2) := by
  have := den_ne he t
  unfold pa; field_simp; ring

lemma pa_ne (he : ¬ IsSquare e) (h2 : (2 : F) ≠ 0) (t : F) : pa e t ≠ -1 := by
  intro h
  have := pa_add_one he t
  rw [h, neg_add_cancel] at this
  have h3 := den_ne he t
  field_simp at this
  rw [zero_mul] at this
  exact h2 this.symm

lemma pa_pb_inj (he : ¬ IsSquare e) (h2 : (2 : F) ≠ 0) (t : F) :
    pb e t / (pa e t + 1) = t := by
  rw [pa_add_one he]
  have := den_ne he t
  have h' : 1 - t ^ 2 * e ≠ 0 := by intro h; apply this; linear_combination h
  unfold pb
  field_simp

lemma pa_pb_surj (he : ¬ IsSquare e) (h2 : (2 : F) ≠ 0) (u v : F) (h : u ^ 2 - e * v ^ 2 = 1)
    (hu : u ≠ -1) : pa e (v / (u + 1)) = u ∧ pb e (v / (u + 1)) = v := by
  have hu1 : u + 1 ≠ 0 := by intro h'; apply hu; linear_combination h'
  have hd : 1 - e * (v / (u + 1)) ^ 2 = 2 / (u + 1) := by
    field_simp
    linear_combination h
  unfold pa pb
  rw [hd]
  constructor
  · field_simp
    linear_combination -h
  · field_simp

lemma v_zero (he : ¬ IsSquare e) (u v : F) (h : u ^ 2 - e * v ^ 2 = 1) (hu : u = -1) : v = 0 := by
  have h0 : e ≠ 0 := by rintro rfl; exact he ⟨0, by ring⟩
  subst hu
  have : e * v ^ 2 = 0 := by linear_combination -h
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' h0
  · exact pow_eq_zero_iff (by norm_num) |>.1 h'

lemma pa_pb_norm (he : ¬ IsSquare e) (t : F) : pa e t ^ 2 - e * pb e t ^ 2 = 1 := by
  have := den_ne he t
  unfold pa pb
  field_simp
  ring

end F

section Phi
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
open OMA.S_mo_415881
variable {ϖ a c : K} {ε : 𝒪[K]}

lemma Hyp.memPL (H : Hyp ϖ a c ε) {m : ℕ} (x : Tf H m) :
    PL c m ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ) :=
  (mem_Tf H _ _).1 x.2

/-- integral first coordinate. -/
def Hyp.oA (H : Hyp ϖ a c ε) {m : ℕ} (x : Tf H m) : 𝒪[K] :=
  ⟨((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).re,
    (H.bnd _ _ (H.memPL x).2.2.1).1⟩

/-- integral second coordinate. -/
def Hyp.oB (H : Hyp ϖ a c ε) {m : ℕ} (x : Tf H m) : 𝒪[K] :=
  ⟨c * ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI,
    (H.bnd _ _ (H.memPL x).2.2.1).2⟩

lemma Hyp.o_norm (H : Hyp ϖ a c ε) {m : ℕ} (x : Tf H m) :
    H.oA x ^ 2 - ε * H.oB x ^ 2 = 1 := by
  apply Subtype.ext
  have hN := (H.memPL x).2.2.1
  simp only [Hyp.oA, Hyp.oB]
  push_cast
  linear_combination hN + ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI ^ 2 * H.ha

lemma Hyp.oA_mul (H : Hyp ϖ a c ε) {m : ℕ} (x y : Tf H m) :
    H.oA (x * y) = H.oA x * H.oA y + ε * H.oB x * H.oB y := by
  apply Subtype.ext
  have hx := H.memPL x
  have hy := H.memPL y
  obtain ⟨hre, -, -, -⟩ := mulL _ _ hx.1 hx.2.1 hy.1 hy.2.1
  simp only [Hyp.oA, Hyp.oB, Subgroup.coe_mul, Units.val_mul]
  push_cast
  rw [hre]
  linear_combination (((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI *
    ((y : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI) * H.ha

lemma Hyp.oB_mul (H : Hyp ϖ a c ε) {m : ℕ} (x y : Tf H m) :
    H.oB (x * y) = H.oA x * H.oB y + H.oB x * H.oA y := by
  apply Subtype.ext
  have hx := H.memPL x
  have hy := H.memPL y
  obtain ⟨-, hI, -, -⟩ := mulL _ _ hx.1 hx.2.1 hy.1 hy.2.1
  simp only [Hyp.oA, Hyp.oB, Subgroup.coe_mul, Units.val_mul]
  push_cast
  rw [hI]
  ring

lemma Hyp.oA_one (H : Hyp ϖ a c ε) {m : ℕ} : H.oA (1 : Tf H m) = 1 := by
  apply Subtype.ext
  simp [Hyp.oA, QuaternionAlgebra.re_one]

lemma Hyp.oB_one (H : Hyp ϖ a c ε) {m : ℕ} : H.oB (1 : Tf H m) = 0 := by
  apply Subtype.ext
  simp [Hyp.oB, QuaternionAlgebra.imI_one]

lemma Hyp.emb_norm (H : Hyp ϖ a c ε) {m : ℕ} (x : Tf H m) :
    emb (IsLocalRing.residue 𝒪[K] ε) (IsLocalRing.residue 𝒪[K] (H.oA x))
      (IsLocalRing.residue 𝒪[K] (H.oB x)) *
    emb (IsLocalRing.residue 𝒪[K] ε) (IsLocalRing.residue 𝒪[K] (H.oA x))
      (-IsLocalRing.residue 𝒪[K] (H.oB x)) = 1 := by
  rw [emb_mul, ← emb_one (IsLocalRing.residue 𝒪[K] ε)]
  have := congrArg (IsLocalRing.residue 𝒪[K]) (H.o_norm x)
  simp only [map_sub, map_pow, map_mul, map_one] at this
  congr 1
  · linear_combination this
  · ring

/-- the reduction map on `T_0`. -/
noncomputable def Hyp.phi (H : Hyp ϖ a c ε) :
    Tf H 0 →* (KL (IsLocalRing.residue 𝒪[K] ε))ˣ where
  toFun x := ⟨emb _ (IsLocalRing.residue 𝒪[K] (H.oA x)) (IsLocalRing.residue 𝒪[K] (H.oB x)),
    emb _ (IsLocalRing.residue 𝒪[K] (H.oA x)) (-IsLocalRing.residue 𝒪[K] (H.oB x)),
    H.emb_norm x, by rw [mul_comm]; exact H.emb_norm x⟩
  map_one' := by
    apply Units.ext
    simp only [Units.val_one]
    rw [H.oA_one, H.oB_one, map_one, map_zero, emb_one]
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [emb_mul, H.oA_mul, H.oB_mul]
    simp only [map_add, map_mul]

lemma Hyp.phi_val (H : Hyp ϖ a c ε) (x : Tf H 0) :
    ((H.phi x : (KL (IsLocalRing.residue 𝒪[K] ε))ˣ) : KL (IsLocalRing.residue 𝒪[K] ε)) =
    emb _ (IsLocalRing.residue 𝒪[K] (H.oA x)) (IsLocalRing.residue 𝒪[K] (H.oB x)) := rfl

lemma Hyp.lam_lt_iff (H : Hyp ϖ a c ε) (x : QuaternionAlgebra K a 0 ϖ) :
    lam c x ^ 2 ≤ uniformizer K ^ 1 ↔ lam c x < 1 := by
  constructor
  · intro h
    have := lemB _ 0 (by simpa using h)
    simp only [zero_add, pow_one] at this
    exact this.trans_lt uniformizer_lt_one
  · intro h
    rw [pow_one]
    exact (pow_le_of_le_one zero_le h.le (by norm_num)).trans (le_uniformizer_iff.2 h)

lemma Hyp.phi_ker (H : Hyp ϖ a c ε) : H.phi.ker = (Tf H 1).subgroupOf (Tf H 0) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_Tf, Units.ext_iff, H.phi_val, Units.val_one,
    ← emb_one (IsLocalRing.residue 𝒪[K] ε)]
  obtain ⟨hJ, hK, hN, -⟩ := H.memPL x
  have eA : IsLocalRing.residue 𝒪[K] (H.oA x) = 1 ↔
      valuation K (((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).re - 1) < 1 := by
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[K]), ← map_sub, res_eq_zero_iff]
    rfl
  have eB : IsLocalRing.residue 𝒪[K] (H.oB x) = 0 ↔
      valuation K (c * ((x : (QuaternionAlgebra K a 0 ϖ)ˣ) : QuaternionAlgebra K a 0 ϖ).imI) < 1 := by
    rw [res_eq_zero_iff]; rfl
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := emb_inj _ h
    refine ⟨hJ, hK, hN, (H.lam_lt_iff _).2 (max_lt (eA.1 h1) (eB.1 h2))⟩
  · rintro ⟨-, -, -, h⟩
    have h' := (H.lam_lt_iff _).1 h
    rw [eA.2 (lt_of_le_of_lt (le_max_left _ _) h'), eB.2 (lt_of_le_of_lt (le_max_right _ _) h')]

lemma negOne_PL (H : Hyp ϖ a c ε) : PL c 0 (-1 : QuaternionAlgebra K a 0 ϖ) := by
  refine ⟨by simp [QuaternionAlgebra.imJ_one], by simp [QuaternionAlgebra.imK_one],
    by simp [QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one], ?_⟩
  unfold lam
  simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.re_one,
    QuaternionAlgebra.imI_one, neg_zero, mul_zero, map_zero, pow_zero]
  rw [show (-1 : K) - 1 = -2 by ring, Valuation.map_neg, H.val_two]
  simp

lemma negOne_mem (H : Hyp ϖ a c ε) : (-1 : (QuaternionAlgebra K a 0 ϖ)ˣ) ∈ Tf H 0 := by
  rw [mem_Tf]
  simpa using negOne_PL H

lemma cay_mem (H : Hyp ϖ a c ε) (s : K) (hs : valuation K s ≤ 1) : H.cayU s hs ∈ Tf H 0 := by
  rw [mem_Tf]
  exact H.cay_PL s hs 0 (by rw [pow_zero]; exact pow_le_one₀ zero_le hs)

/-- lifts of residue points. -/
noncomputable def Hyp.liftO (H : Hyp ϖ a c ε) : Option 𝓀[K] → Tf H 0
  | none => ⟨-1, negOne_mem H⟩
  | some t => ⟨H.cayU _ (Function.surjInv IsLocalRing.residue_surjective t).2,
      cay_mem H _ (Function.surjInv IsLocalRing.residue_surjective t).2⟩

lemma Hyp.phi_none (H : Hyp ϖ a c ε) :
    ((H.phi (H.liftO none) : (KL (IsLocalRing.residue 𝒪[K] ε))ˣ) : KL (IsLocalRing.residue 𝒪[K] ε))
      = emb _ (-1) 0 := by
  rw [H.phi_val]
  have h1 : H.oA (H.liftO none) = -1 := by
    apply Subtype.ext; simp [Hyp.oA, Hyp.liftO, QuaternionAlgebra.re_one]
  have h2 : H.oB (H.liftO none) = 0 := by
    apply Subtype.ext; simp [Hyp.oB, Hyp.liftO, QuaternionAlgebra.imI_one]
  rw [h1, h2, map_neg, map_one, map_zero]

lemma Hyp.phi_some (H : Hyp ϖ a c ε) (t : 𝓀[K]) :
    ((H.phi (H.liftO (some t)) : (KL (IsLocalRing.residue 𝒪[K] ε))ˣ) :
      KL (IsLocalRing.residue 𝒪[K] ε))
      = emb _ (pa (IsLocalRing.residue 𝒪[K] ε) t) (pb (IsLocalRing.residue 𝒪[K] ε) t) := by
  rw [H.phi_val]
  set T := Function.surjInv (IsLocalRing.residue_surjective (R := 𝒪[K])) t with hTdef
  have hT : IsLocalRing.residue 𝒪[K] T = t := Function.surjInv_eq _ t
  have hd : (1 - (ε : K) * (T : K) ^ 2) ≠ 0 := by
    intro h; have := val_one_sub ε H.hε _ T.2; rw [h, map_zero] at this; exact zero_ne_one this
  have hc := H.hc
  have h1 : H.oA (H.liftO (some t)) * (1 - ε * T ^ 2) = 1 + ε * T ^ 2 := by
    apply Subtype.ext
    simp only [Hyp.oA, Hyp.liftO, Hyp.cayU, cay]
    push_cast
    rw [← hTdef]
    field_simp
  have hd' : (1 - (T : K) ^ 2 * (ε : K)) ≠ 0 := by
    intro h; apply hd; linear_combination h
  have h2 : H.oB (H.liftO (some t)) * (1 - ε * T ^ 2) = (1 + 1) * T := by
    apply Subtype.ext
    simp only [Hyp.oB, Hyp.liftO, Hyp.cayU, cay]
    push_cast
    rw [← hTdef]
    field_simp
    ring
  have hden := den_ne (H.hε) t
  have r1 := congrArg (IsLocalRing.residue 𝒪[K]) h1
  have r2 := congrArg (IsLocalRing.residue 𝒪[K]) h2
  simp only [map_mul, map_sub, map_add, map_one, map_pow, hT] at r1 r2
  congr 1
  · unfold pa; rw [eq_div_iff hden]; exact r1
  · unfold pb; rw [eq_div_iff hden]; rw [one_add_one_eq_two] at r2; exact r2

lemma Hyp.card_range (H : Hyp ϖ a c ε) : Nat.card H.phi.range = Nat.card 𝓀[K] + 1 := by
  have h2k : (2 : 𝓀[K]) ≠ 0 := Ring.two_ne_zero H.h2
  have he := H.hε
  rw [← Finite.card_option]
  symm
  apply Nat.card_eq_of_bijective (fun o => (⟨H.phi (H.liftO o), H.liftO o, rfl⟩ : H.phi.range))
  constructor
  · intro o o' h
    have hv := congrArg (fun z : H.phi.range =>
      ((z : (KL (IsLocalRing.residue 𝒪[K] ε))ˣ) : KL (IsLocalRing.residue 𝒪[K] ε))) h
    simp only at hv
    rcases o with _ | t <;> rcases o' with _ | t'
    · rfl
    · rw [H.phi_none, H.phi_some] at hv
      exact absurd (emb_inj _ hv).1.symm (pa_ne he h2k t')
    · rw [H.phi_none, H.phi_some] at hv
      exact absurd (emb_inj _ hv).1 (pa_ne he h2k t)
    · rw [H.phi_some, H.phi_some] at hv
      obtain ⟨h1, h2⟩ := emb_inj _ hv
      rw [← pa_pb_inj he h2k t, ← pa_pb_inj he h2k t', h1, h2]
  · rintro ⟨z, x, rfl⟩
    have hN := congrArg (IsLocalRing.residue 𝒪[K]) (H.o_norm x)
    simp only [map_sub, map_pow, map_mul, map_one] at hN
    by_cases hu : IsLocalRing.residue 𝒪[K] (H.oA x) = -1
    · refine ⟨none, ?_⟩
      apply Subtype.ext; apply Units.ext
      simp only
      rw [H.phi_none, H.phi_val, hu, v_zero he _ _ hN hu]
    · refine ⟨some (IsLocalRing.residue 𝒪[K] (H.oB x) / (IsLocalRing.residue 𝒪[K] (H.oA x) + 1)), ?_⟩
      apply Subtype.ext; apply Units.ext
      simp only
      obtain ⟨e1, e2⟩ := pa_pb_surj he h2k _ _ hN hu
      rw [H.phi_some, H.phi_val, e1, e2]

end Phi

end OMA.X278w3C

theorem OMA.solution : type_of% @OMA.S_mo_415881.main := by
  intro K _ _ _ _ h2 ϖ hϖ a c ε hc ha hε
  have H : OMA.X278w3C.Hyp ϖ a c ε := ⟨h2, hϖ, hc, ha, hε⟩
  refine ⟨OMA.X278w3C.Tf H, fun m => rfl, ?_, ?_, fun n => OMA.X278w3C.Tf_eq H n⟩
  · rw [← H.phi_ker]
    refine ⟨inferInstance, ?_⟩
    have : Fact (Irreducible (Polynomial.X ^ 2 -
        Polynomial.C (IsLocalRing.residue (Valuation.integer (ValuativeRel.valuation K)) ε))) :=
      ⟨OMA.X278w3C.irr hε⟩
    have hcard := H.card_range
    have : Finite H.phi.range := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    have e2 := zmodCyclicMulEquiv (isCyclic_subgroup_units H.phi.range)
    rw [hcard] at e2
    exact ⟨(QuotientGroup.quotientKerEquivRange H.phi).trans e2.symm⟩
  · intro n hn
    rw [← H.psi_ker n hn]
    exact ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ (H.psi_surj n hn)⟩⟩
