import OMAStatements.S_mo_47819_c2
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_47819_c2.main := by
  intro N _ _ G _ _ π σ Φ hπ hΦ f hmult hf he
  have hconv := ZMod.LSeriesSummable_of_one_lt_re Φ (s := 2) (by norm_num)
  have hcoeff : ∀ n : ℕ, n ≠ 0 → Φ n = f n := by
    intro n hn
    refine LSeries.eq_of_LSeries_eventually_eq
      (f := fun k : ℕ => Φ k) (g := f)
      (hconv.abscissaOfAbsConv_le.trans_lt (by simp)) hf ?_ hn
    filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with x hx h
    rw [ZMod.LFunction_eq_LSeries Φ (by simpa using h)] at hx
    exact hx
  obtain ⟨τ, ht⟩ := exists_ne σ
  obtain ⟨u, hu⟩ := hπ τ
  let a := (u : ZMod N).val
  have ha : (a : ZMod N) = u := ZMod.natCast_zmod_val _
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder (ZMod.val_coe_unit_coprime u)
    1 ((↑(u⁻¹) : ZMod N).val)
  have hc : b.Coprime a := Nat.coprime_of_mul_modEq_one 1 (by simpa using hb1)
  have hb : (b : ZMod N) = ↑(u⁻¹) := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at hb2
    exact hb2
  have hba : ((b * a : ℕ) : ZMod N) = 1 := by
    rw [Nat.cast_mul, hb, ha, Units.inv_mul]
  have hne : b * a ≠ 0 := fun h => zero_ne_one (α := ZMod N) (by simpa [h] using hba)
  have fa : f a = 0 := by
    rw [← hcoeff a (right_ne_zero_of_mul hne), ha]
    exact (hΦ u).mpr (hu ▸ ht)
  have hf1 := hcoeff 1 one_ne_zero
  rw [Nat.cast_one, hmult.1] at hf1
  have heq := hcoeff (b*a) hne
  rw [hba, hf1, hmult.2 hc, fa, mul_zero] at heq
  exact one_ne_zero heq
