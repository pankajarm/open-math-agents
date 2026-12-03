import OMAStatements.S_mo_220137
import Mathlib

namespace OMA.W205

open MeasureTheory Set

noncomputable def a (A : Set ℝ) : ℝ := (volume A).toReal
noncomputable def b (A : Set ℝ) : ℝ := (volume (A ∩ Icc (0:ℝ) (1/2))).toReal
noncomputable def F (A : Set ℝ) : ℝ :=
  if a A < 1/2 then a A / 2 else if a A = 1/2 then (1/2 + 2 * b A) / 2 else (a A + 1) / 2

lemma F_lt {A : Set ℝ} (h : a A < 1/2) : F A = a A / 2 := by unfold F; rw [if_pos h]
lemma F_eq {A : Set ℝ} (h : a A = 1/2) : F A = (1/2 + 2 * b A) / 2 := by
  unfold F; rw [if_neg (by rw [h]; norm_num), if_pos h]
lemma F_gt {A : Set ℝ} (h : 1/2 < a A) : F A = (a A + 1) / 2 := by
  unfold F; rw [if_neg (not_lt.mpr h.le), if_neg h.ne']

lemma a_nonneg (A : Set ℝ) : 0 ≤ a A := ENNReal.toReal_nonneg
lemma b_nonneg (A : Set ℝ) : 0 ≤ b A := ENNReal.toReal_nonneg
lemma b_le (A : Set ℝ) : b A ≤ 1/2 := by
  unfold b
  have h1 : volume (A ∩ Icc (0:ℝ) (1/2)) ≤ volume (Icc (0:ℝ) (1/2)) := measure_mono inter_subset_right
  have h2 : volume (Icc (0:ℝ) (1/2)) = ENNReal.ofReal (1/2) := by simp [Real.volume_Icc]
  rw [h2] at h1
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by norm_num)] at this
  exact this

lemma F_inj {A B : Set ℝ} (h : F A = F B) : a A = a B := by
  have := b_le A; have := b_le B; have := b_nonneg A; have := b_nonneg B
  rcases lt_trichotomy (a A) (1/2) with hA | hA | hA <;>
  rcases lt_trichotomy (a B) (1/2) with hB | hB | hB
  all_goals first
    | rw [F_lt hA] at h | rw [F_eq hA] at h | rw [F_gt hA] at h
  all_goals first
    | rw [F_lt hB] at h | rw [F_eq hB] at h | rw [F_gt hB] at h
  all_goals linarith

lemma F_mono {A B : Set ℝ} (hab : a A ≤ a B) (hb : a A = a B → b A ≤ b B) : F A ≤ F B := by
  have := b_le A; have := b_le B; have := b_nonneg A; have := b_nonneg B
  rcases lt_trichotomy (a A) (1/2) with hA | hA | hA <;>
  rcases lt_trichotomy (a B) (1/2) with hB | hB | hB
  all_goals first
    | rw [F_lt hA] | rw [F_eq hA] | rw [F_gt hA]
  all_goals first
    | rw [F_lt hB] | rw [F_eq hB] | rw [F_gt hB]
  all_goals try linarith
  have := hb (hA.trans hB.symm); linarith

lemma fin_of_sub {A : Set ℝ} (h : A ⊆ Icc 0 1) : volume A ≠ ⊤ :=
  ((measure_mono h).trans_lt (by simp [Real.volume_Icc])).ne

lemma a_Ico (x y : ℝ) (h : x ≤ y) : a (Ico x y) = y - x := by
  simp [a, Real.volume_Ico, h]
lemma a_Ioc (x y : ℝ) (h : x ≤ y) : a (Ioc x y) = y - x := by
  simp [a, Real.volume_Ioc, h]

lemma adm_Ico (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) : OMA.S_mo_220137.Adm (Ico x y) :=
  ⟨measurableSet_Ico, fun t ht => ⟨hx.trans ht.1, ht.2.le.trans hy⟩⟩
lemma adm_Ioc (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) : OMA.S_mo_220137.Adm (Ioc x y) :=
  ⟨measurableSet_Ioc, fun t ht => ⟨hx.trans ht.1.le, ht.2.trans hy⟩⟩

lemma add_of_adm {A B : Set ℝ} (hA : OMA.S_mo_220137.Adm A) (hB : OMA.S_mo_220137.Adm B)
    (h : Disjoint A B) : a (A ∪ B) = a A + a B := by
  unfold a
  rw [measure_union h hB.1, ENNReal.toReal_add (fin_of_sub hA.2) (fin_of_sub hB.2)]

end OMA.W205

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220137.main) := by
  intro H
  have hmono : ∀ A B, OMA.S_mo_220137.Adm A → OMA.S_mo_220137.Adm B → A ⊆ B →
      OMA.W205.F A ≤ OMA.W205.F B := by
    intro A B hA hB hAB
    apply OMA.W205.F_mono
    · exact ENNReal.toReal_mono (OMA.W205.fin_of_sub hB.2) (measure_mono hAB)
    · intro _
      have hfin : volume (B ∩ Icc (0:ℝ) (1/2)) ≠ ⊤ :=
        OMA.W205.fin_of_sub (inter_subset_left.trans hB.2)
      exact ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_left _ hAB))
  have hnull : ∀ A, OMA.S_mo_220137.Adm A → volume A = 0 → OMA.W205.F A = 0 := by
    intro A _ h
    have : OMA.W205.a A = 0 := by simp [OMA.W205.a, h]
    rw [OMA.W205.F_lt (by rw [this]; norm_num), this]; norm_num
  have hone : OMA.W205.F (Icc 0 1) = 1 := by
    have : OMA.W205.a (Icc 0 1) = 1 := by simp [OMA.W205.a, Real.volume_Icc]
    rw [OMA.W205.F_gt (by rw [this]; norm_num), this]; norm_num
  have h0 : ∀ A, OMA.S_mo_220137.Adm A → OMA.W205.F A = 0 → OMA.W205.a A = 0 := by
    intro A _ h
    have := OMA.W205.a_nonneg A
    rcases lt_trichotomy (OMA.W205.a A) (1/2) with h1 | h1 | h1
    · rw [OMA.W205.F_lt h1] at h; linarith
    · rw [OMA.W205.F_eq h1] at h; linarith [OMA.W205.b_nonneg A]
    · rw [OMA.W205.F_gt h1] at h; linarith
  have h1 : ∀ A, OMA.S_mo_220137.Adm A → OMA.W205.F A = 1 → OMA.W205.a A = 1 := by
    intro A _ h
    rcases lt_trichotomy (OMA.W205.a A) (1/2) with h1 | h1 | h1
    · rw [OMA.W205.F_lt h1] at h; linarith
    · rw [OMA.W205.F_eq h1] at h; linarith [OMA.W205.b_le A]
    · rw [OMA.W205.F_gt h1] at h; linarith
  have hmid : ∀ A B C, OMA.S_mo_220137.Adm A → OMA.S_mo_220137.Adm B →
      OMA.S_mo_220137.Adm C → A ⊆ B → B ⊆ C → OMA.W205.F (C \ B) = OMA.W205.F (B \ A) →
      OMA.W205.a B = (OMA.W205.a C + OMA.W205.a A) / 2 := by
    intro A B C hA hB hC hAB hBC h
    have h' := OMA.W205.F_inj h
    have d1 : OMA.W205.a C = OMA.W205.a B + OMA.W205.a (C \ B) := by
      have := OMA.W205.add_of_adm hB ⟨hC.1.diff hB.1, diff_subset.trans hC.2⟩ disjoint_sdiff_right
      rwa [union_diff_cancel hBC] at this
    have d2 : OMA.W205.a B = OMA.W205.a A + OMA.W205.a (B \ A) := by
      have := OMA.W205.add_of_adm hA ⟨hB.1.diff hA.1, diff_subset.trans hB.2⟩ disjoint_sdiff_right
      rwa [union_diff_cancel hAB] at this
    linarith
  obtain ⟨ν, hν, φ, hφ, hf⟩ := H OMA.W205.F hnull hmono hone
    ⟨OMA.W205.a, fun A B hA hB h => OMA.W205.add_of_adm hA hB h, h0, h1, hmid⟩
  have a1 := OMA.W205.adm_Ico 0 (1/4) le_rfl (by norm_num)
  have a2 := OMA.W205.adm_Ico (1/4) (1/2) (by norm_num) (by norm_num)
  have a3 := OMA.W205.adm_Ioc (1/2) (3/4) (by norm_num) (by norm_num)
  have a4 := OMA.W205.adm_Ioc (3/4) 1 (by norm_num) le_rfl
  have e1 : ν (Ico 0 (1/4)) = ν (Ioc (1/2) (3/4)) := by
    apply hφ.injective
    rw [← hf _ a1, ← hf _ a3, OMA.W205.F_lt (by rw [OMA.W205.a_Ico _ _ (by norm_num)]; norm_num),
      OMA.W205.F_lt (by rw [OMA.W205.a_Ioc _ _ (by norm_num)]; norm_num),
      OMA.W205.a_Ico _ _ (by norm_num), OMA.W205.a_Ioc _ _ (by norm_num)]
    norm_num
  have e2 : ν (Ico (1/4) (1/2)) = ν (Ioc (3/4) 1) := by
    apply hφ.injective
    rw [← hf _ a2, ← hf _ a4, OMA.W205.F_lt (by rw [OMA.W205.a_Ico _ _ (by norm_num)]; norm_num),
      OMA.W205.F_lt (by rw [OMA.W205.a_Ioc _ _ (by norm_num)]; norm_num),
      OMA.W205.a_Ico _ _ (by norm_num), OMA.W205.a_Ioc _ _ (by norm_num)]
    norm_num
  have u1 := hν _ _ a1 a2 Ico_disjoint_Ico_same
  have u2 := hν _ _ a3 a4 (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1])
  rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)] at u1
  rw [Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)] at u2
  have k1 := hf _ (OMA.W205.adm_Ico 0 (1/2) le_rfl (by norm_num))
  have k2 := hf _ (OMA.W205.adm_Ioc (1/2) 1 (by norm_num) le_rfl)
  rw [u1] at k1; rw [u2, ← e1, ← e2, ← k1] at k2
  have ha1 : OMA.W205.a (Ico 0 (1/2)) = 1/2 := by rw [OMA.W205.a_Ico _ _ (by norm_num)]; norm_num
  have ha2 : OMA.W205.a (Ioc (1/2) 1) = 1/2 := by rw [OMA.W205.a_Ioc _ _ (by norm_num)]; norm_num
  have hb1 : OMA.W205.b (Ico 0 (1/2)) = 1/2 := by
    have : Ico (0:ℝ) (1/2) ∩ Icc 0 (1/2) = Ico 0 (1/2) :=
      inter_eq_left.mpr Ico_subset_Icc_self
    rw [OMA.W205.b, this]; simp [Real.volume_Ico]
  have hb2 : OMA.W205.b (Ioc (1/2) 1) = 0 := by
    have : Ioc (1/2 : ℝ) 1 ∩ Icc 0 (1/2) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.1, h.2.2]
    rw [OMA.W205.b, this]; simp
  rw [OMA.W205.F_eq ha1, OMA.W205.F_eq ha2, hb1, hb2] at k2
  norm_num at k2
