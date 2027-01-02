import OMAStatements.S_mo_120319_c2
import Mathlib

namespace W1N

open OMA.S_mo_120319_c2

lemma rk_le {n q : ℕ} (H : Fin q → Fin (n + 1) → ℂ) (R : Finset (Fin q)) : rk H R ≤ n + 1 := by
  unfold rk
  have := Submodule.finrank_le (Submodule.span ℂ (H '' (R : Set (Fin q))))
  simpa using this

lemma rk_ge {n q k : ℕ} (H : Fin q → Fin (n + 1) → ℂ) (R : Finset (Fin q))
    (b : Fin k → Fin (n + 1) → ℂ) (hb : LinearIndependent ℂ b) (hsub : ∀ i, b i ∈ H '' (R : Set (Fin q))) :
    k ≤ rk H R := by
  have h1 := finrank_span_eq_card hb
  have h2 : Submodule.span ℂ (Set.range b) ≤ Submodule.span ℂ (H '' (R : Set (Fin q))) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact hsub i)
  have h3 := Submodule.finrank_mono h2
  simp only [Fintype.card_fin] at h1
  unfold rk; omega

lemma conic_ne (t : ℂ) : conicForm t ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [conicForm] at this

lemma li_three (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℂ ![conicForm a, conicForm b, conicForm c] := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![conicForm a, conicForm b, conicForm c]
  have hA : A.det = (b - a) * (c - a) * (c - b) := by
    simp [A, Matrix.det_fin_three, conicForm]; ring
  have hne : A.det ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (Ne.symm hab)) (sub_ne_zero.2 (Ne.symm hac)))
      (sub_ne_zero.2 (Ne.symm hbc))
  have := Matrix.linearIndependent_rows_of_det_ne_zero hne
  have e : (fun i => A i) = ![conicForm a, conicForm b, conicForm c] := by
    ext i j; fin_cases i <;> rfl
  rw [e] at this
  exact this

lemma li_two (a b : ℂ) (hab : a ≠ b) : LinearIndependent ℂ ![conicForm a, conicForm b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  simp [conicForm] at h0 h1
  have : s * (a - b) = 0 := by linear_combination h1 - b * h0
  rcases mul_eq_zero.1 this with h | h
  · subst h; simp at h0; exact ⟨rfl, h0⟩
  · exact absurd (sub_eq_zero.1 h) hab

lemma li_one (a : ℂ) : LinearIndependent ℂ ![conicForm a] := by
  rw [linearIndependent_unique_iff]
  exact conic_ne a

lemma param_inj : ∀ a b : Fin 6, a ≠ 0 → b ≠ 0 → a ≠ b → exampleParam a ≠ exampleParam b := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [exampleParam]

lemma param_zero : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → exampleParam 0 ≠ exampleParam x := by
  intro x; fin_cases x <;> simp [exampleParam]

lemma three_of_card (R : Finset (Fin 6)) (h : 4 ≤ R.card) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, exampleParam a ≠ exampleParam b ∧ exampleParam a ≠ exampleParam c ∧
      exampleParam b ≠ exampleParam c := by
  have h1 : 2 < (R.erase 0).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 0); omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 h1
  exact ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase hc,
    param_inj _ _ (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab,
    param_inj _ _ (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hc) hac,
    param_inj _ _ (Finset.ne_of_mem_erase hb) (Finset.ne_of_mem_erase hc) hbc⟩

lemma two_of_card (R : Finset (Fin 6)) (h : 2 ≤ R.card) (hR : R ≠ {0, 1}) :
    ∃ a ∈ R, ∃ b ∈ R, exampleParam a ≠ exampleParam b := by
  by_cases h1 : 1 < (R.erase 0).card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
    exact ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb,
      param_inj _ _ (Finset.ne_of_mem_erase ha) (Finset.ne_of_mem_erase hb) hab⟩
  · have h0 : (0 : Fin 6) ∈ R := by
      by_contra h0
      rw [Finset.erase_eq_of_notMem h0] at h1; omega
    have hc : (R.erase 0).card = 1 := by
      have := Finset.card_erase_of_mem h0; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc
    have hxm : x ∈ R.erase 0 := hx ▸ Finset.mem_singleton_self x
    have hxR : x ∈ R := Finset.mem_of_mem_erase hxm
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hxm
    have hx1 : x ≠ 1 := by
      rintro rfl
      apply hR
      ext y
      constructor
      · intro hy
        by_cases hy0 : y = 0
        · simp [hy0]
        · have : y ∈ R.erase 0 := Finset.mem_erase.2 ⟨hy0, hy⟩
          rw [hx] at this
          simp at this
          simp [this]
      · intro hy
        simp at hy
        rcases hy with rfl | rfl
        · exact h0
        · exact hxR
    exact ⟨0, h0, x, hxR, param_zero x hx0 hx1⟩

lemma mem_img {R : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ R) :
    conicForm (exampleParam a) ∈ exampleForms '' (R : Set (Fin 6)) :=
  ⟨a, by simpa using ha, rfl⟩

lemma rk3 (R : Finset (Fin 6)) (h : 4 ≤ R.card) : 3 ≤ rk exampleForms R := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := three_of_card R h
  apply rk_ge exampleForms R _ (li_three _ _ _ hab hac hbc)
  intro i; fin_cases i
  · exact mem_img ha
  · exact mem_img hb
  · exact mem_img hc

lemma rk2 (R : Finset (Fin 6)) (h : 2 ≤ R.card) (hR : R ≠ {0, 1}) : 2 ≤ rk exampleForms R := by
  obtain ⟨a, ha, b, hb, hab⟩ := two_of_card R h hR
  apply rk_ge exampleForms R _ (li_two _ _ hab)
  intro i; fin_cases i
  · exact mem_img ha
  · exact mem_img hb

lemma rk1 (R : Finset (Fin 6)) (h : R.Nonempty) : 1 ≤ rk exampleForms R := by
  obtain ⟨a, ha⟩ := h
  apply rk_ge exampleForms R _ (li_one (exampleParam a))
  intro i; fin_cases i
  exact mem_img ha

lemma rk01 : rk exampleForms {0, 1} ≤ 1 := by
  unfold rk
  have : exampleForms '' (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) = {conicForm 0} := by
    rw [Finset.coe_pair, Set.image_pair]
    simp [exampleForms, exampleParam]
  rw [this, finrank_span_singleton (conic_ne 0)]

theorem main_proof : (∀ (n N q : ℕ) (H : Fin q → Fin (n + 1) → ℂ),
      n ≤ N → 2 * N + 1 < q + n → SubgeneralPosition n N q H →
      ((∃ c θ : ℝ, IsNochkaSystem n N q H (fun _ => c) θ) ↔
        ∀ R : Finset (Fin q), R.Nonempty → R.card ≤ N + 1 →
          ((n : ℝ) + 1) * R.card ≤ (2 * (N : ℝ) - n + 1) * rk H R)) ∧
    SubgeneralPosition 2 3 6 exampleForms ∧
    IsNochkaSystem 2 3 6 exampleForms exampleWeights (3 / 2) ∧
    ¬ ∃ c θ : ℝ, IsNochkaSystem 2 3 6 exampleForms (fun _ => c) θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n N q H hnN hq _
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hq' : (2 * (N : ℝ) + 1) < q + n := by exact_mod_cast hq
    have hD : (0 : ℝ) < 2 * N - n + 1 := by linarith
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    constructor
    · rintro ⟨c, θ, h1, h2, h3, h4, h5⟩ R hR hRc
      have hc := (h1 ⟨0, by omega⟩).1
      have hcθ := (h1 ⟨0, by omega⟩).2
      have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h4
      have hs : ∑ _j : Fin q, c = q * c := by simp
      rw [hs] at h2
      have hR3 := h3 R hR hRc
      have hsR : ∑ _j ∈ R, c = R.card * c := by simp
      rw [hsR] at hR3
      -- c (2N - n + 1) ≥ n + 1
      have key : ((n : ℝ) + 1) ≤ c * (2 * N - n + 1) := by
        have hx : c * θ ≤ 1 := hcθ
        have : θ * ((n : ℝ) + 1) ≤ θ * (c * (2 * N - n + 1)) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0:ℝ) ≤ q + n - 2 * N - 1)]
        exact le_of_mul_le_mul_left this hθ
      have hRc0 : (0 : ℝ) ≤ R.card := by positivity
      nlinarith
    · intro hR
      refine ⟨((n : ℝ) + 1) / (2 * N - n + 1), (2 * (N : ℝ) - n + 1) / (n + 1), ?_, ?_, ?_, ?_, le_rfl⟩
      · intro j
        refine ⟨by positivity, ?_⟩
        rw [div_mul_div_comm, mul_comm, div_self (by positivity)]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      · intro R hne hc
        simp only [Finset.sum_const, nsmul_eq_mul]
        have := hR R hne hc
        rw [mul_div_assoc', div_le_iff₀ hD]
        linarith
      · apply div_le_div_of_nonneg_right _ hn1.le
        linarith
  · refine ⟨fun j => conic_ne _, fun R hR => ?_⟩
    exact le_antisymm (rk_le _ R) (rk3 R (by omega))
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [exampleWeights] <;> norm_num
    · simp [exampleWeights, Fin.sum_univ_succ]; norm_num
    · intro R hne hc
      have hw : ∀ j, exampleWeights j ≤ 2 / 3 := by
        intro j; fin_cases j <;> simp [exampleWeights] <;> norm_num
      have hsum : ∑ j ∈ R, exampleWeights j ≤ R.card * (2 / 3) := by
        have := Finset.sum_le_card_nsmul R exampleWeights (2 / 3) (fun j _ => hw j)
        simpa using this
      have h1 := rk1 R hne
      by_cases h01 : R = {0, 1}
      · subst h01
        have : ∑ j ∈ ({0, 1} : Finset (Fin 6)), exampleWeights j = 1 := by
          rw [Finset.sum_pair (by decide)]; simp [exampleWeights]; norm_num
        rw [this]; exact_mod_cast h1
      · have hcard : 1 ≤ R.card := Finset.card_pos.2 hne
        have key : (R.card : ℝ) * (2 / 3) ≤ rk exampleForms R := by
          rcases (by omega : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4) with h | h | h | h
          · rw [h]; have : (1 : ℝ) ≤ rk exampleForms R := by exact_mod_cast h1
            linarith
          · rw [h]; have : (2 : ℝ) ≤ rk exampleForms R := by exact_mod_cast rk2 R (by omega) h01
            linarith
          · rw [h]; have : (2 : ℝ) ≤ rk exampleForms R := by exact_mod_cast rk2 R (by omega) h01
            linarith
          · rw [h]; have : (3 : ℝ) ≤ rk exampleForms R := by exact_mod_cast rk3 R (by omega)
            linarith
        linarith
    · norm_num
    · norm_num
  · rintro ⟨c, θ, h1, h2, h3, h4, h5⟩
    have hθ : (4 : ℝ) / 3 ≤ θ := by norm_num at h4; linarith
    have hs : ∑ _j : Fin 6, c = 6 * c := by simp
    rw [hs] at h2
    have hR := h3 {0, 1} (by simp) (by decide)
    rw [Finset.sum_pair (by decide)] at hR
    have : (rk exampleForms {0, 1} : ℝ) ≤ 1 := by exact_mod_cast rk01
    norm_num at h2
    nlinarith

end W1N

theorem OMA.solution : type_of% @OMA.S_mo_120319_c2.main := W1N.main_proof
