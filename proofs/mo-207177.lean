import OMAStatements.S_mo_207177
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_207177

theorem x2_cone_iff (i : Nat) (m1 m2 p1 p2 : Int) :
    InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2 := by
  constructor
  · rintro ⟨l1, l2, hi, h1, h2⟩
    subst hi
    refine ⟨by omega, ?_, ?_, ?_⟩ <;> push_cast [show l1 + l2 + 1 - 1 = l1 + l2 by omega] <;> omega
  · rintro ⟨hi, h1, h2, h3⟩
    have hk : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
    rw [hk] at h1 h2 h3
    refine ⟨(max 0 (m1 - p1)).toNat, (i - 1) - (max 0 (m1 - p1)).toNat, by omega, ?_, ?_⟩
    · have := Int.self_le_toNat (max 0 (m1 - p1)); omega
    · have h4 : ((max 0 (m1 - p1)).toNat : Int) = max 0 (m1 - p1) :=
        Int.toNat_of_nonneg (le_max_left _ _)
      have h5 : (((i - 1) - (max 0 (m1 - p1)).toNat : Nat) : Int) =
          ((i : Int) - 1) - max 0 (m1 - p1) := by
        have : (max 0 (m1 - p1)).toNat ≤ i - 1 := by omega
        omega
      rw [h5]
      rcases le_total 0 (m1 - p1) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega

theorem x2_upward (vanishes : LocalCohomVanishing) (m1 m2 n1 n2 : Int)
    (h1 : m1 ≤ n1) (h2 : m2 ≤ n2) (h : IsBigradedRegular vanishes m1 m2) :
    IsBigradedRegular vanishes n1 n2 := by
  refine ⟨fun p1 p2 hp => h.1 p1 p2 (by omega), fun i p1 p2 hi hc => h.2 i p1 p2 hi ?_⟩
  obtain ⟨l1, l2, hl, hl1, hl2⟩ := hc
  exact ⟨l1, l2, hl, by omega, by omega⟩

theorem x2_total (vanishes : LocalCohomVanishing) (r m1 m2 : Int)
    (hr : TotalDegRegLe vanishes r) (hm : r ≤ m1 + m2) : IsBigradedRegular vanishes m1 m2 := by
  refine ⟨fun p1 p2 hp => hr 0 p1 p2 (by push_cast; omega), fun i p1 p2 hi hc => hr i p1 p2 ?_⟩
  obtain ⟨l1, l2, hl, hl1, hl2⟩ := hc
  subst hl
  push_cast
  omega

theorem x2_p1p1 (a b m1 m2 : Int) :
    IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2) := by
  constructor
  · intro h
    by_contra hne
    rcases not_and_or.1 hne with ha | hb
    · have := h.2 2 (m1 - 1) (max m2 b) (by norm_num) ⟨1, 0, rfl, by push_cast; omega,
        by push_cast; omega⟩
      simp only [p1p1ShiftVanishes] at this
      exact this (Or.inl ⟨by omega, le_max_right _ _⟩)
    · have := h.2 2 (max m1 a) (m2 - 1) (by norm_num) ⟨0, 1, rfl, by push_cast; omega,
        by push_cast; omega⟩
      simp only [p1p1ShiftVanishes] at this
      exact this (Or.inr ⟨le_max_right _ _, by omega⟩)
  · rintro ⟨ha, hb⟩
    refine ⟨fun p1 p2 _ => ?_, fun i p1 p2 hi hc => ?_⟩
    · simp [p1p1ShiftVanishes]
    · obtain ⟨l1, l2, hl, hl1, hl2⟩ := hc
      unfold p1p1ShiftVanishes
      split_ifs with h2 h3
      · rintro (⟨x, y⟩ | ⟨x, y⟩) <;> omega
      · rintro ⟨x, y⟩; omega

theorem x2_all :
    (∀ (i : Nat) (m1 m2 p1 p2 : Int),
      InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2) ∧
    (∀ (vanishes : LocalCohomVanishing) (m1 m2 n1 n2 : Int),
      m1 ≤ n1 → m2 ≤ n2 →
      IsBigradedRegular vanishes m1 m2 → IsBigradedRegular vanishes n1 n2) ∧
    (∀ (vanishes : LocalCohomVanishing) (r m1 m2 : Int),
      TotalDegRegLe vanishes r → r ≤ m1 + m2 → IsBigradedRegular vanishes m1 m2) ∧
    (∀ (a b m1 m2 : Int),
      IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2)) :=
  ⟨x2_cone_iff, x2_upward, x2_total, x2_p1p1⟩

end OMA.S_mo_207177

theorem OMA.solution : type_of% @OMA.S_mo_207177.main := OMA.S_mo_207177.x2_all
