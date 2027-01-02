import OMAStatements.S_mo_122039_c2

theorem OMA.solution : type_of% @OMA.S_mo_122039_c2.main := by
  intro G _ fab a
  have step (H : Subgroup G) (fact : ∀ x : G, ∃ (m : ℤ) (h : G), h ∈ H ∧ x = a^m * h)
      (K : Subgroup G) (le : H ≤ K) (hn : (H.subgroupOf K).Normal) :
      commutator K ≤ H.subgroupOf K ∧ H.relIndex K ∣ (commutator K).index ∧
      (K.FiniteIndex → H.FiniteIndex) := by
    let q := QuotientGroup.mk' (H.subgroupOf K)
    have rep (x : K) : ∃ b : K, (∃ m : ℤ, b.val = a^m) ∧ q x = q b := by
      obtain ⟨m,h,hh,hx⟩ := fact x
      let y : K := ⟨h, le hh⟩
      have hy : q y = 1 := (QuotientGroup.eq_one_iff y).mpr hh
      refine ⟨x * y⁻¹, ⟨m, ?_⟩, ?_⟩
      · change x.val * h⁻¹ = a^m
        rw [hx, mul_inv_cancel_right]
      · rw [map_mul, map_inv, hy, inv_one, mul_one]
    have inc : commutator K ≤ H.subgroupOf K := by
      apply Subgroup.commutator_le.mpr
      intro x _ y _
      obtain ⟨b, ⟨m, hb⟩, hxb⟩ := rep x
      obtain ⟨c, ⟨n, hc⟩, hyc⟩ := rep y
      have comm : b * c = c * b := by
        apply Subtype.ext
        change b.val * c.val = c.val * b.val
        rw [hb, hc, zpow_mul_comm]
      apply (QuotientGroup.eq_one_iff _).mp
      change q _ = 1
      rw [map_commutatorElement, hxb, hyc]
      exact Commute.commutator_eq (by
        show q b * q c = q c * q b
        rw [← map_mul, ← map_mul, comm])
    refine ⟨inc, Subgroup.index_dvd_of_le inc, ?_⟩
    intro finite
    haveI := fab K finite
    have nr : H.relIndex K ≠ 0 := (Subgroup.finiteIndex_of_le inc).index_ne_zero
    exact ⟨by rw [← Subgroup.relIndex_mul_index le]; exact mul_ne_zero nr finite.index_ne_zero⟩
  intro H hf
  refine ⟨step H hf, ?_⟩
  intro sn
  induction sn with
  | top => exact ⟨by rw [Subgroup.index_top]; exact one_ne_zero⟩
  | step H K le _ hn ih =>
    apply (step H hf K le hn).2.2
    apply ih
    intro x
    obtain ⟨n,y,hy,hx⟩ := hf x
    exact ⟨n,y,le hy,hx⟩
