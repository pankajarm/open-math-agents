import OMAStatements.S_mo_214827

open OMA.S_mo_214827

theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v t s r
    constructor
    · constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linear_combination h2, by linear_combination h3 + s * h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, by ring, by ring⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by linear_combination -h3, by linear_combination -h2 - r * h3⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, by ring, by ring⟩
  · intro R _ u v t h hh huv
    refine ⟨by linear_combination hh, ?_, ?_, ?_⟩
    · intro k hk
      exact ⟨huv, by linear_combination u * hk, by linear_combination k * huv + (t-2) * hk⟩
    · intro k hk
      exact ⟨huv, by linear_combination (-k) * huv + (-t) * hk, by linear_combination (-v) * hk⟩
    · rintro a b c d ⟨-, A1, A2⟩ ⟨-, C1, C2⟩
      linear_combination (h*d) * A1 + (-h*b) * C1 + (-h*c) * A2 + (h*a) * C2 + (-(a*d - b*c)) * hh
  · intro R _ u v t s r hinc hsr c
    obtain ⟨h1, h2, h3⟩ := hinc
    have hu : u = (v * r + 2) * r := by
      linear_combination (-r^2) * h3 + (-(t-2)*r - u) * hsr + (-r) * h2
    have hu' : u ∈ Subring.closure ({u, s} : Set R) := Subring.subset_closure (by simp)
    have hs' : s ∈ Subring.closure ({u, s} : Set R) := Subring.subset_closure (by simp)
    have hv' : v ∈ Subring.closure ({v, r} : Set R) := Subring.subset_closure (by simp)
    have hr' : r ∈ Subring.closure ({v, r} : Set R) := Subring.subset_closure (by simp)
    have h2' : (2 : R) ∈ Subring.closure ({v, r} : Set R) := by
      rw [show (2 : R) = 1 + 1 by norm_num]
      exact add_mem (one_mem _) (one_mem _)
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp [chart]⟩
    | add f g ihf ihg =>
      obtain ⟨x1, hx1, y1, hy1, e1⟩ := ihf
      obtain ⟨x2, hx2, y2, hy2, e2⟩ := ihg
      refine ⟨x1 + x2, add_mem hx1 hx2, y1 + y2, add_mem hy1 hy2, ?_⟩
      have : chart u s r (f + g) = chart u s r f + chart u s r g := by
        unfold chart
        rw [Finsupp.sum_add_index' (by intro; simp) (by intros; push_cast; ring)]
      rw [this, e1, e2]; ring
    | single n z =>
      have hc : chart u s r (Finsupp.single n z) = (z : R) * u^n.1 * s^n.2.1 * r^n.2.2 := by
        unfold chart
        rw [Finsupp.sum_single_index (by simp)]
      rw [hc]
      rcases le_or_gt n.2.2 n.2.1 with hle | hlt
      · obtain ⟨k, hk⟩ : ∃ k, n.2.1 = n.2.2 + k := ⟨n.2.1 - n.2.2, by omega⟩
        refine ⟨(z : R) * u^n.1 * s^k, mul_mem (mul_mem (intCast_mem _ _)
          (pow_mem hu' _)) (pow_mem hs' _), 0, zero_mem _, ?_⟩
        rw [hk, show (z : R) * u^n.1 * s^(n.2.2 + k) * r^n.2.2 = z * u^n.1 * s^k * (s*r)^n.2.2 by ring,
          hsr, one_pow, mul_one, sub_zero]
      · obtain ⟨k, hk⟩ : ∃ k, n.2.2 = n.2.1 + k := ⟨n.2.2 - n.2.1, by omega⟩
        refine ⟨0, zero_mem _, -((z : R) * ((v * r + 2) * r)^n.1 * r^k), neg_mem (mul_mem (mul_mem
          (intCast_mem _ _) (pow_mem (mul_mem (add_mem (mul_mem hv' hr') h2') hr') _))
          (pow_mem hr' _)), ?_⟩
        rw [hk, show (z : R) * u^n.1 * s^n.2.1 * r^(n.2.1 + k) = z * u^n.1 * r^k * (s*r)^n.2.1 by ring,
          hsr, one_pow, mul_one, ← hu]
        ring
  · intro R _ _ a b
    refine ⟨by ring, by ring, ?_⟩
    simp [CharTwo.two_eq_zero]
  · refine ⟨Finsupp.single 0 1, ?_, ?_⟩
    · intro i hi
      simp [Finsupp.single_apply, hi.ne]
    · simp
  · intro f
    refine ⟨f.filter (fun i => 0 ≤ i), -(f.filter (fun i => i < 0)), ?_, ?_, ?_⟩
    · intro i hi
      simp [Finsupp.filter_apply, not_le.mpr hi]
    · intro i hi
      simp [Finsupp.filter_apply, not_lt.mpr hi]
    · ext i
      simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, Finsupp.filter_apply]
      by_cases h : 0 ≤ i
      · simp [h, not_lt.mpr h]
      · simp [h, not_le.mp h]
  · intro x y hx hy hxy
    have hxy' : x = y := sub_eq_zero.mp hxy
    subst hxy'
    have : x = 0 := by
      ext i
      by_cases h : i < 0
      · exact hx i h
      · exact hy i (not_lt.mp h)
    exact ⟨this, this⟩
