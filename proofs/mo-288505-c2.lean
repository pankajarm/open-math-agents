import OMAStatements.S_mo_288505_c2
import Mathlib

namespace DZ288505
open MvPolynomial

variable {K : Type} [Field K]

/-- a linear polynomial vanishing at two points -/
lemma lin_two (s t : Fin 2 → K) (hs : s ≠ 0) (hst : s = t ∨ s 0 * t 1 - s 1 * t 0 ≠ 0) :
    ∃ L : MvPolynomial (Fin 2) K, L.totalDegree ≤ 1 ∧ eval 0 L = 1 ∧ eval s L = 0 ∧
      eval t L = 0 := by
  have key : ∃ α β : K, α * s 0 + β * s 1 = 1 ∧ α * t 0 + β * t 1 = 1 := by
    rcases hst with rfl | hD
    · by_cases h0 : s 0 = 0
      · have h1 : s 1 ≠ 0 := by
          intro h1; apply hs; funext i; fin_cases i <;> simp [h0, h1]
        exact ⟨0, (s 1)⁻¹, by simp [h1], by simp [h1]⟩
      · exact ⟨(s 0)⁻¹, 0, by simp [h0], by simp [h0]⟩
    · refine ⟨(t 1 - s 1) / (s 0 * t 1 - s 1 * t 0), (s 0 - t 0) / (s 0 * t 1 - s 1 * t 0),
        ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD] <;> ring
  obtain ⟨α, β, h1, h2⟩ := key
  refine ⟨1 - (C α * X 0 + C β * X 1), ?_, by simp, by simp [h1], by simp [h2]⟩
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

lemma pairing (n : ℕ) : ∀ S : Finset (Fin 2 → K), S.card ≤ 2 * n → (∀ s ∈ S, s ≠ 0) →
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → s 0 * t 1 - s 1 * t 0 ≠ 0) →
    ∃ Q : MvPolynomial (Fin 2) K, Q.totalDegree ≤ n ∧ eval 0 Q = 1 ∧ ∀ s ∈ S, eval s Q = 0 := by
  classical
  induction n with
  | zero =>
    intro S hS _ _
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨1, by simp, by simp, by simp⟩
  | succ n ih =>
    intro S hS hnz hpair
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact ⟨1, by simp, by simp, by simp⟩
    obtain ⟨t, ht, hsub⟩ : ∃ t ∈ S, ((S.erase s).erase t).card ≤ 2 * n ∧ (s = t ∨ s ≠ t) := by
      rcases (S.erase s).eq_empty_or_nonempty with he | ⟨t, ht⟩
      · refine ⟨s, hs, by simp [he], Or.inl rfl⟩
      · refine ⟨t, Finset.mem_of_mem_erase ht, ?_, Or.inr (Finset.ne_of_mem_erase ht).symm⟩
        rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hs]; omega
    obtain ⟨hcard, -⟩ := hsub
    obtain ⟨Q, hQd, hQ0, hQ⟩ := ih ((S.erase s).erase t) hcard
      (fun x hx => hnz x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (fun x hx y hy => hpair x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
    have hst : s = t ∨ s 0 * t 1 - s 1 * t 0 ≠ 0 := by
      by_cases h : s = t
      · exact Or.inl h
      · exact Or.inr (hpair s hs t ht h)
    obtain ⟨L, hLd, hL0, hLs, hLt⟩ := lin_two s t (hnz s hs) hst
    refine ⟨L * Q, (totalDegree_mul _ _).trans (by omega), by rw [eval_mul, hL0, hQ0, one_mul], ?_⟩
    intro x hx
    rw [eval_mul]
    by_cases h1 : x = s
    · subst h1; simp [hLs]
    by_cases h2 : x = t
    · subst h2; simp [hLt]
    simp [hQ x (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩)]


lemma factor_deg (α β : K) : (C α * X 0 + C β * X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

lemma unblocked [DecidableEq K] (B : Finset (K × K)) (p : K × K) (hp : p ∈ B) (u : Fin 2 → K) (c : K) (hc : c ≠ 0)
    (h : ∀ b ∈ B.erase p, (b.1 - p.1) * u 0 + (b.2 - p.2) * u 1 ≠ c) :
    ¬ OMA.S_mo_288505_c2.Meets B (u 0) (u 1) (c + u 0 * p.1 + u 1 * p.2) := by
  classical
  rintro ⟨z, hz, hzeq⟩
  by_cases hzp : z = p
  · subst hzp
    exact hc (by linear_combination -hzeq)
  · exact h z (Finset.mem_erase.mpr ⟨hzp, hz⟩) (by linear_combination hzeq)

end DZ288505

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_288505_c2.main := by
  intro K _ _ hodd B hB
  classical
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨p, hp⟩ : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with rfl | h
    · exact absurd (hB 1 0 (Or.inl one_ne_zero) 0 1 (by simp [OMA.S_mo_288505_c2.Meets])
        (by simp [OMA.S_mo_288505_c2.Meets])) zero_ne_one
    · exact h
  set P : MvPolynomial (Fin 2) K :=
    ∏ b ∈ B.erase p, (C (b.1 - p.1) * X 0 + C (b.2 - p.2) * X 1 - 1) with hPdef
  have hPeval : ∀ v : Fin 2 → K,
      eval v P = ∏ b ∈ B.erase p, ((b.1 - p.1) * v 0 + (b.2 - p.2) * v 1 - 1) := by
    intro v
    simp [hPdef, map_prod]
  have hPdeg : P.totalDegree ≤ (B.erase p).card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum (fun b _ => DZ288505.factor_deg (b.1 - p.1) (b.2 - p.2))).trans ?_
    simp
  have hne : ∀ v : Fin 2 → K, eval v P ≠ 0 →
      ∀ b ∈ B.erase p, (b.1 - p.1) * v 0 + (b.2 - p.2) * v 1 ≠ 1 := by
    intro v hv b hb heq
    rw [hPeval] at hv
    exact (Finset.prod_ne_zero_iff.mp hv) b hb (by rw [heq, sub_self])
  set U : Finset (Fin 2 → K) := Finset.univ.filter (fun v => v ≠ 0 ∧ eval v P ≠ 0) with hUdef
  have hUnz : ∀ v ∈ U, v ≠ 0 := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hUP : ∀ v ∈ U, eval v P ≠ 0 := fun v hv => (Finset.mem_filter.mp hv).2.2
  have hUpair : ∀ u ∈ U, ∀ w ∈ U, u ≠ w → u 0 * w 1 - u 1 * w 0 ≠ 0 := by
    intro u hu w hw huw hD
    have hu0 := hUnz u hu
    have hw0 := hUnz w hw
    have hdir : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hu0; funext i; fin_cases i <;> simp [hc.1, hc.2]
    obtain ⟨μ, hμ, h0, h1⟩ : ∃ μ : K, μ ≠ 0 ∧ w 0 = μ * u 0 ∧ w 1 = μ * u 1 := by
      have key : ∃ μ : K, w 0 = μ * u 0 ∧ w 1 = μ * u 1 := by
        rcases hdir with h | h
        · refine ⟨w 0 / u 0, by field_simp, ?_⟩
          field_simp
          linear_combination hD
        · refine ⟨w 1 / u 1, ?_, by field_simp⟩
          field_simp
          linear_combination -hD
      obtain ⟨μ, h0, h1⟩ := key
      refine ⟨μ, ?_, h0, h1⟩
      rintro rfl
      apply hw0; funext i; fin_cases i <;> simp [h0, h1]
    have hc1 := DZ288505.unblocked B p hp u 1 one_ne_zero (hne u (hUP u hu))
    have hc2 := DZ288505.unblocked B p hp u μ⁻¹ (inv_ne_zero hμ) (by
      intro b hb heq
      apply hne w (hUP w hw) b hb
      rw [h0, h1]
      calc (b.1 - p.1) * (μ * u 0) + (b.2 - p.2) * (μ * u 1)
          = μ * ((b.1 - p.1) * u 0 + (b.2 - p.2) * u 1) := by ring
        _ = 1 := by rw [heq, mul_inv_cancel₀ hμ])
    have hcc := hB (u 0) (u 1) hdir _ _ hc1 hc2
    have hμ1 : μ = 1 := by
      have : (1 : K) = μ⁻¹ := by linear_combination hcc
      rw [eq_comm, inv_eq_one] at this
      exact this
    apply huw
    funext i; fin_cases i <;> simp [h0, h1, hμ1]
  have hUcard : U.card ≤ 2 * (k + 1) := by
    let f : (Fin 2 → K) → Option K := fun v => if v 0 = 0 then none else some (v 1 / v 0)
    have hinj : Set.InjOn f U := by
      intro u hu w hw hf
      by_contra huw
      have hD := hUpair u hu w hw huw
      simp only [f] at hf
      by_cases hu0 : u 0 = 0 <;> by_cases hw0 : w 0 = 0 <;> simp [hu0, hw0] at hf hD
      field_simp at hf
      apply hD
      linear_combination -hf
    have := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_option] at this
    omega
  obtain ⟨Q, hQd, hQ0, hQ⟩ := DZ288505.pairing (k + 1) U hUcard hUnz hUpair
  have hF : ∀ v : Fin 2 → K, v ≠ 0 → eval v (P * Q) = 0 := by
    intro v hv
    rw [eval_mul]
    by_cases hP : eval v P = 0
    · rw [hP, zero_mul]
    · rw [hQ v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hP⟩), mul_zero]
  have hF0 : eval 0 (P * Q) ≠ 0 := by
    rw [eval_mul, hQ0, mul_one, hPeval]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => by simp)
  have hsum : ∑ v, eval v (P * Q) = eval 0 (P * Q) :=
    Finset.sum_eq_single 0 (fun v _ hv => hF v hv) (by simp)
  have hdeg : ¬ (P * Q).totalDegree < (Fintype.card K - 1) * Fintype.card (Fin 2) := by
    intro h
    exact hF0 (hsum ▸ MvPolynomial.sum_eval_eq_zero (P * Q) h)
  have hmul := totalDegree_mul P Q
  have hcardB := Finset.card_erase_of_mem hp
  have hBpos := Finset.card_pos.mpr ⟨p, hp⟩
  simp only [Fintype.card_fin] at hdeg
  omega
