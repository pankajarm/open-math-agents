import OMAStatements.S_mo_93059
import Mathlib

namespace OMA_H_S
open UpperHalfPlane ModularForm EisensteinSeries OMA.S_mo_93059
open scoped ModularForm MatrixGroups ArithmeticFunction.sigma

noncomputable def A : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 3 n : ℤ)
noncomputable def B : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (σ 5 n : ℤ)
noncomputable def C : PowerSeries ℤ := PowerSeries.mk fun n => ((σ 5 n : ℤ) - (σ 3 n : ℤ)) / 12
noncomputable def P : PowerSeries ℤ := 1 + 240 * A
noncomputable def Q : PowerSeries ℤ := 1 - 504 * B
noncomputable def D : PowerSeries ℤ := B - 5 * C + 100 * A^2 + 8000 * A^3 - 147 * B^2

lemma dvd12 (d : ℕ) : (12:ℤ) ∣ (d:ℤ)^5 - (d:ℤ)^3 := by
  have h : ∀ x : ZMod 12, x^5 - x^3 = 0 := by decide
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d:ℤ)^5 - (d:ℤ)^3) 12).1 (by push_cast; exact h _)
  exact_mod_cast this

lemma hC (n : ℕ) : 12 * (((σ 5 n : ℤ) - (σ 3 n : ℤ)) / 12) = (σ 5 n : ℤ) - (σ 3 n : ℤ) := by
  apply Int.mul_ediv_cancel'
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun d _ => dvd12 d

lemma AB : B - A = 12 * C := by
  ext n
  have : (12 : PowerSeries ℤ) = PowerSeries.C 12 := (map_ofNat _ _).symm
  rw [this, PowerSeries.coeff_C_mul]
  simp only [A, B, C, map_sub, PowerSeries.coeff_mk]
  rw [hC]
  split_ifs with h
  · subst h; simp
  · rfl

lemma key : 1728 * D = P^3 - Q^2 := by
  have h := AB
  unfold D P Q
  linear_combination (720 : PowerSeries ℤ) * h

noncomputable abbrev c : ℤ →+* ℂ := Int.castRingHom ℂ

lemma b4 : bernoulli 4 = -1/30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
lemma b6 : bernoulli 6 = 1/42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose, h5]

lemma q4 : qExpansion 1 E₄ = P.map c := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide)]
  have : (240 : PowerSeries ℤ) = PowerSeries.C 240 := (map_ofNat _ _).symm
  simp only [P, A, this, PowerSeries.coeff_map, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, b4]
  split_ifs <;> simp <;> norm_num

lemma q6 : qExpansion 1 E₆ = Q.map c := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide)]
  have : (504 : PowerSeries ℤ) = PowerSeries.C 504 := (map_ofNat _ _).symm
  simp only [Q, B, this, PowerSeries.coeff_map, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, b6]
  split_ifs <;> simp <;> norm_num

lemma qD : qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12) = D.map c := by
  let g : ModularForm 𝒮ℒ 12 := (1/1728 : ℂ) • (ModularForm.mcast (by norm_num) (E₄.pow 3) - ModularForm.mcast (by norm_num) (E₆.pow 2))
  have hg : (CuspForm.discriminant : ModularForm 𝒮ℒ 12) = g := by
    ext z
    change ModularForm.discriminant z = (1/1728 : ℂ) * ((E₄.pow 3) z - (E₆.pow 2) z)
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, ModularForm.coe_pow, ModularForm.coe_pow]
    simp only [Pi.pow_apply]
    ring
  rw [hg]
  simp only [g]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, q4, q6, ← map_pow, ← map_pow, ← map_sub,
    ← key, map_mul, map_ofNat, PowerSeries.smul_eq_C_mul, ← mul_assoc]
  have : (1728 : PowerSeries ℂ) = PowerSeries.C 1728 := (map_ofNat _ _).symm
  rw [this, ← map_mul]
  norm_num

lemma red (p : ℕ) (f : PowerSeries ℂ) (F : PowerSeries ℤ) (h : f = F.map c) :
    intReducesTo p f (F.map (Int.castRingHom (ZMod p))) := by
  intro n
  exact ⟨F.coeff n, by simp [h], by simp⟩

lemma uniq (p : ℕ) (f : PowerSeries ℂ) (g : PowerSeries (ZMod p)) (F : PowerSeries ℤ) (h : f = F.map c)
    (hg : intReducesTo p f g) : g = F.map (Int.castRingHom (ZMod p)) := by
  ext n
  obtain ⟨z, h1, h2⟩ := hg n
  rw [h] at h1
  simp at h1
  rw [h2, ← h1]; simp

lemma mulR (p : ℕ) (f1 f2 : PowerSeries ℂ) (g1 g2) (h1 : intReducesTo p f1 g1) (h2 : intReducesTo p f2 g2) :
    intReducesTo p (f1 * f2) (g1 * g2) := by
  choose z1 a1 b1 using h1
  choose z2 a2 b2 using h2
  have e1 : f1 = (PowerSeries.mk z1).map c := by ext n; simp [a1]
  have e2 : f2 = (PowerSeries.mk z2).map c := by ext n; simp [a2]
  have d1 : g1 = (PowerSeries.mk z1).map (Int.castRingHom (ZMod p)) := by ext n; simp [b1]
  have d2 : g2 = (PowerSeries.mk z2).map (Int.castRingHom (ZMod p)) := by ext n; simp [b2]
  have := red p (f1 * f2) (PowerSeries.mk z1 * PowerSeries.mk z2) (by rw [map_mul, ← e1, ← e2])
  rwa [map_mul, ← d1, ← d2] at this

lemma mulM (p : ℕ) (g1 g2) (h1 : inModP p g1) (h2 : inModP p g2) : inModP p (g1 * g2) := by
  obtain ⟨k1, j1, _, f1, r1⟩ := h1
  obtain ⟨k2, j2, _, f2, r2⟩ := h2
  refine ⟨j1+j2, j1+j2, le_rfl, ModularForm.mcast (by push_cast; rfl) (f1.mul f2), ?_⟩
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  exact mulR p _ _ _ _ r1 r2

lemma unit (p : ℕ) (h4 : P.map (Int.castRingHom (ZMod p)) = 1) (h6 : Q.map (Int.castRingHom (ZMod p)) = 1)
    (j : ℕ) (f : ModularForm 𝒮ℒ (j:ℤ)) (g) (r : intReducesTo p (qExpansion 1 f) g) :
    g = 0 ∨ ∃ e : ModularForm 𝒮ℒ (j:ℤ), intReducesTo p (qExpansion 1 e) 1 := by
  have zero : f = 0 → g = 0 := by
    intro hf
    have : qExpansion 1 f = (0 : PowerSeries ℤ).map c := by
      rw [map_zero, hf]; exact UpperHalfPlane.qExpansion_zero 1
    simpa using uniq p _ _ _ this r
  rcases Nat.even_or_odd j with he | ho
  swap
  · exact Or.inl (zero (ModularForm.levelOne_odd_weight_eq_zero (by exact_mod_cast ho) f))
  by_cases h2 : j = 2
  · subst h2
    left; apply zero
    exact (rank_zero_iff_forall_zero.1 ModularForm.levelOne_weight_two_rank_zero) f
  right
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4*a + 6*b = j := by
    obtain ⟨m, hm⟩ := he
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, 0, by omega⟩
    · exact ⟨t-1, 1, by omega⟩
  refine ⟨ModularForm.mcast (by push_cast [← hab]; ring) ((E₄.pow a).mul (E₆.pow b)), ?_⟩
  have : qExpansion 1 ((E₄.pow a).mul (E₆.pow b)) = (P^a * Q^b).map c := by
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, q4, q6, map_mul, map_pow, map_pow]
  rw [ModularForm.qExpansion_mcast]
  have := red p _ _ this
  rwa [map_mul, map_pow, map_pow, h4, h6, one_pow, one_pow, one_mul] at this

lemma addM (p : ℕ) (h4 : P.map (Int.castRingHom (ZMod p)) = 1) (h6 : Q.map (Int.castRingHom (ZMod p)) = 1)
    (g1 g2) (h1 : inModP p g1) (h2 : inModP p g2) : inModP p (g1 + g2) := by
  have H1 := h1
  have H2 := h2
  obtain ⟨k1, j1, _, f1, r1⟩ := h1
  obtain ⟨k2, j2, _, f2, r2⟩ := h2
  rcases unit p h4 h6 j1 f1 g1 r1 with z | ⟨e1, s1⟩
  · rwa [z, zero_add]
  rcases unit p h4 h6 j2 f2 g2 r2 with z | ⟨e2, s2⟩
  · rwa [z, add_zero]
  have a := mulR p _ _ _ _ r1 s2
  have b := mulR p _ _ _ _ s1 r2
  rw [mul_one] at a
  rw [one_mul] at b
  rw [← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL] at a b
  refine ⟨j1+j2, j1+j2, le_rfl, ModularForm.mcast (by push_cast; rfl) (f1.mul e2) +
    ModularForm.mcast (by push_cast; rfl) (e1.mul f2), ?_⟩
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast]
  intro n
  obtain ⟨z1, x1, y1⟩ := a n
  obtain ⟨z2, x2, y2⟩ := b n
  exact ⟨z1+z2, by rw [map_add, x1, x2]; push_cast; rfl, by rw [map_add, y1, y2]; push_cast; rfl⟩

lemma P1 (p : ℕ) (h : (240 : ZMod p) = 0) : P.map (Int.castRingHom (ZMod p)) = 1 := by
  have : (240 : PowerSeries (ZMod p)) = 0 := by
    rw [← map_ofNat (PowerSeries.C) 240, h, map_zero]
  simp [P, map_ofNat, this]
lemma Q1 (p : ℕ) (h : (504 : ZMod p) = 0) : Q.map (Int.castRingHom (ZMod p)) = 1 := by
  have : (504 : PowerSeries (ZMod p)) = 0 := by
    rw [← map_ofNat (PowerSeries.C) 504, h, map_zero]
  simp [Q, map_ofNat, this]

end OMA_H_S

open scoped ModularForm MatrixGroups
open OMA_H_S OMA.S_mo_93059 UpperHalfPlane ModularForm in
theorem OMA.solution : type_of% @OMA.S_mo_93059.main := by
  have p2 := P1 2 (by decide)
  have p3 := P1 3 (by decide)
  have r2 := Q1 2 (by decide)
  have r3 := Q1 3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, addM 2 p2 r2, addM 3 p3 r3, ⟨_, red 2 _ _ q4, p2⟩, ⟨_, red 3 _ _ q6, r3⟩⟩
  · intro n; exact ⟨P.coeff n, by rw [q4]; simp⟩
  · intro n; exact ⟨Q.coeff n, by rw [q6]; simp⟩
  · intro n; exact ⟨D.coeff n, by rw [qD]; simp⟩
  · rintro p k1 k2 g h ⟨j, hj, f⟩; exact ⟨j, hj.trans h, f⟩
  · intro p
    refine ⟨_, _, _, red p _ _ q4, red p _ _ q6, red p _ _ qD, ⟨4, le_rfl, E₄, red p _ _ q4⟩,
      ⟨6, le_rfl, E₆, red p _ _ q6⟩, ⟨12, le_rfl, CuspForm.discriminant, red p _ _ qD⟩, ?_, ?_⟩
    · have := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) key
      simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
    · intro hp h
      haveI := Fact.mk hp
      have h1 : D.coeff 1 = 1 := by
        have := ModularForm.discriminant_qExpansion_coeff_one
        have e : qExpansion 1 ModularForm.discriminant = D.map c := qD
        rw [e] at this
        simpa using this
      have := congrArg (PowerSeries.coeff 1) h
      simp [h1] at this
  · intro p
    refine ⟨⟨0, 0, le_rfl, 0, ?_⟩, ⟨0, 0, le_rfl, (1 : ModularForm 𝒮ℒ 0), ?_⟩, ?_, ?_, mulM p⟩
    · have : qExpansion 1 (0 : ModularForm 𝒮ℒ ((0:ℕ):ℤ)) = (0 : PowerSeries ℤ).map c := by
        rw [map_zero]; exact UpperHalfPlane.qExpansion_zero 1
      simpa using red p _ _ this
    · have : qExpansion 1 (1 : ModularForm 𝒮ℒ 0) = (1 : PowerSeries ℤ).map c := by
        rw [map_one]; exact ModularForm.qExpansion_one
      simpa using red p _ _ this
    · rintro g ⟨k, j, hj, f, r⟩
      refine ⟨k, j, hj, -f, fun n => ?_⟩
      obtain ⟨z, a, b⟩ := r n
      refine ⟨-z, ?_, by simp [b]⟩
      rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_SL, map_neg, a]; simp
    · rintro s g ⟨k, j, hj, f, r⟩
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective s
      refine ⟨k, j, hj, (m:ℂ) • f, fun n => ?_⟩
      obtain ⟨z, a, b⟩ := r n
      refine ⟨m * z, ?_, by simp [b]⟩
      rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul, a]; simp
