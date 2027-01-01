import OMAStatements.S_mo_239546_c2
import Mathlib

namespace EffPNT
open OMA.S_mo_239546_c2

lemma primesIn_bounds (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (Nat.primeCounting ⌊b⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊ ≤ primesIn a b ∧
    (primesIn a b : ℝ) ≤ (Nat.primeCounting ⌊b⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊ + 1 := by
  classical
  have hb : 0 ≤ b := ha.trans hab
  let A := (Finset.range (⌊a⌋₊ + 1)).filter Nat.Prime
  let B := (Finset.range (⌊b⌋₊ + 1)).filter Nat.Prime
  let N : Finset ℕ := B.filter (fun p : ℕ => a ≤ (p : ℝ))
  have hN : primesIn a b = N.card := by
    unfold primesIn
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [N, B, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff, Nat.le_floor_iff hb]
    tauto
  have hA : Nat.primeCounting ⌊a⌋₊ = A.card := by
    simp [A, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hB : Nat.primeCounting ⌊b⌋₊ = B.card := by
    simp [B, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hAB : A ⊆ B := by
    intro p
    simp only [A, B, Finset.mem_filter, Finset.mem_range]
    have := Nat.floor_le_floor hab
    rintro ⟨h, h'⟩
    exact ⟨by omega, h'⟩
  have h1 : B ⊆ N ∪ A := by
    intro p hp
    by_cases h : a ≤ (p : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨?_, (Finset.mem_filter.1 hp).2⟩)
      have := (Nat.le_floor_iff ha).2 (le_of_not_ge h)
      exact Finset.mem_range.2 (by omega)
  have h2 : N ⊆ insert ⌊a⌋₊ (B \ A) := by
    intro p hp
    obtain ⟨hp, h⟩ := Finset.mem_filter.1 hp
    by_cases h' : p = ⌊a⌋₊
    · exact Finset.mem_insert.2 (Or.inl h')
    · refine Finset.mem_insert.2 (Or.inr (Finset.mem_sdiff.2 ⟨hp, fun hA => ?_⟩))
      have h3 := Finset.mem_range.1 (Finset.mem_filter.1 hA).1
      have h4 : ⌊a⌋₊ ≤ p := by
        have := Nat.floor_le_floor h
        simpa using this
      omega
  have c1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
  have c3 := Finset.card_sdiff_add_card_eq_card hAB
  rw [hN, hA, hB]
  have c1' : (B.card : ℝ) ≤ N.card + A.card := by exact_mod_cast c1
  have c2' : (N.card : ℝ) ≤ (B \ A).card + 1 := by exact_mod_cast c2
  have c3' : ((B \ A).card : ℝ) + A.card = B.card := by exact_mod_cast c3
  constructor <;> linarith

lemma sq_le_exp (y : ℝ) (hy : 0 ≤ y) : y ^ 2 ≤ Real.exp y := by
  have h := Real.quadratic_le_exp_of_nonneg (x := y / 2) (by linarith)
  have h2 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : y ≤ Real.exp (y / 2) := by nlinarith [sq_nonneg (y - 2)]
  rw [h2]; nlinarith

/-- normalised bounds: everything divided by `x / L`. -/
lemma key (h : DusartBounds) (x d : ℝ) (hx : 599 ≤ x) (hd : 1 < d) :
    let L := Real.log x
    let l := Real.log d
    1 < L ∧ 0 < l ∧
    x / L * (d * L / (L + l) * (1 + 1 / (L + l)) - 1 - 1.2762 / L) ≤ (primesIn x (d * x) : ℝ) ∧
    (primesIn x (d * x) : ℝ) ≤ x / L * (d * L / (L + l) * (1 + 1.2762 / (L + l)) - 1) := by
  intro L l
  have hx0 : 0 < x := by linarith
  have hL : 1 < L := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_d9]
  have hl : 0 < l := Real.log_pos hd
  have hxd : x ≤ d * x := by nlinarith
  have hlog : Real.log (d * x) = L + l := by
    rw [Real.log_mul (by linarith) hx0.ne']; exact add_comm _ _
  obtain ⟨a1, a2⟩ := h x hx
  obtain ⟨b1, b2⟩ := h (d * x) (hx.trans hxd)
  rw [hlog] at b1 b2
  obtain ⟨c1, c2⟩ := primesIn_bounds x (d * x) hx0.le hxd
  have hsq : L ^ 2 ≤ x := by
    have := sq_le_exp L (by linarith)
    rwa [Real.exp_log hx0] at this
  have hone : 1 ≤ x / L * (1 / L) := by
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    nlinarith
  have hLl : 0 < L + l := by linarith
  have e : ∀ t : ℝ, x / L * (d * L / (L + l) * t) = d * x / (L + l) * t := by
    intro t; field_simp
  change x / L * (1 + 1 / L) ≤ _ at a1
  change _ ≤ x / L * (1 + 1.2762 / L) at a2
  refine ⟨hL, hl, ?_, ?_⟩
  · have := e (1 + 1 / (L + l))
    nlinarith
  · have := e (1 + 1.2762 / (L + l))
    nlinarith

end EffPNT

open EffPNT in
theorem OMA.solution : type_of% @OMA.S_mo_239546_c2.main := by
  intro h
  constructor
  · intro c ε hc hε x hx d hd hdc
    have hx1 := (le_max_left _ _).trans hx
    have hx2 := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨hL, hl, k1, k2⟩ := key h x d hx1 hd
    have hT := (Real.le_log_iff_exp_le hx0).2 hx2
    rw [div_le_iff₀ hε] at hT
    have hlc : Real.log d ≤ Real.log c := Real.log_le_log (by linarith) hdc
    set L := Real.log x
    set l := Real.log d
    have hL0 : 0 < L := by linarith
    have hT' : d * (l + 1.2762) ≤ L * ε := by
      refine le_trans ?_ hT
      gcongr
    have hq : 0 ≤ x / L := by positivity
    have hr : L / (L + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hr0 : 0 < L / (L + l) := by positivity
    constructor
    · refine le_trans ?_ k1
      have : (d - 1 - ε) * x / L = x / L * (d - 1 - ε) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hq
      have g1 : d - d * l / L ≤ d * L / (L + l) := by
        rw [le_div_iff₀ (by linarith)]
        have : (d - d * l / L) * (L + l) = d * L - d * l ^ 2 / L := by field_simp; ring
        rw [this]
        have : 0 ≤ d * l ^ 2 / L := by positivity
        linarith
      have g2 : d * L / (L + l) ≤ d * L / (L + l) * (1 + 1 / (L + l)) := by
        have : 0 ≤ d * L / (L + l) * (1 / (L + l)) := by positivity
        linarith
      have g3 : d * l / L + 1.2762 / L ≤ ε := by
        rw [← add_div, div_le_iff₀ hL0]
        nlinarith
      linarith
    · refine k2.trans ?_
      have : (d - 1 + ε) * x / L = x / L * (d - 1 + ε) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hq
      have g1 : d * L / (L + l) ≤ d := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have g2 : 1.2762 / (L + l) ≤ 1.2762 / L := by
        gcongr; linarith
      have g3 : d * L / (L + l) * (1 + 1.2762 / (L + l)) ≤ d * (1 + 1.2762 / L) := by
        gcongr
      have g4 : d * (1.2762 / L) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ hL0]
        nlinarith
      linarith
  · intro c ε hc hε x hx hx3
    have hx1 := (le_max_left _ _).trans hx
    have hx2 := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    obtain ⟨hL, hl, k1, k2⟩ := key h x c hx1 hc
    have hT := (Real.log_lt_iff_lt_exp hx0).2 hx3
    rw [lt_div_iff₀ hε] at hT
    have hlL : Real.log c ≤ Real.log x := Real.log_le_log (by linarith) hx2
    set L := Real.log x
    set l := Real.log c
    have hL0 : 0 < L := by linarith
    refine k2.trans_lt ?_
    have : (c - 1 - ε) * x / L = x / L * (c - 1 - ε) := by ring
    rw [this]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have g1 : c * L / (L + l) ≤ c - c * (l / 2) / L := by
      rw [div_le_iff₀ (by linarith)]
      have : (c - c * (l / 2) / L) * (L + l) = c * L + c * l * (L - l) / (2 * L) := by
        field_simp; ring
      rw [this]
      have : 0 ≤ c * l * (L - l) / (2 * L) := by
        have : 0 ≤ L - l := by linarith
        positivity
      linarith
    have g1' : c * L / (L + l) ≤ c := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have g2 : 1.2762 / (L + l) ≤ 1.2762 / L := by
      gcongr; linarith
    have g3 : c * L / (L + l) * (1.2762 / (L + l)) ≤ c * (1.2762 / L) := by
      gcongr
    have g4 : ε < c * (l / 2) / L - c * (1.2762 / L) := by
      rw [← mul_div_assoc c 1.2762 L, ← sub_div, lt_div_iff₀ hL0]
      nlinarith
    linarith
