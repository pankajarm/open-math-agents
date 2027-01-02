import OMAStatements.S_mo_160588_c2

open OMA.S_mo_160588_c2 Filter Topology

namespace DiscKummer

variable {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
  {m : ℕ} (hm : 0 < m)

include hm in
lemma localDiv (P : L → L) (h0 : P 0 = 0) (hd : HasStrictDerivAt P (m : L) 0) :
    ∀ᶠ a in 𝓝 (0 : L), ∃ t : Disc L, P t.val = a := by
  have hu : {t : L | ‖t‖ < 1} ∈ 𝓝 (0 : L) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hn := hd.map_nhds_eq (Nat.cast_ne_zero.mpr hm.ne')
  rw [h0] at hn
  have he : P '' {t : L | ‖t‖ < 1} ∈ 𝓝 (0 : L) :=
    hn ▸ (image_mem_map (m := P) hu)
  filter_upwards [he] with a ha
  obtain ⟨t, ht, e⟩ := ha
  exact ⟨⟨t, ht⟩, e⟩

include hm in
lemma localPowers (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] :
    ∀ᶠ a in 𝓝 (1 : L), ∃ t : L, t ^ m = a := by
  have hd : HasStrictDerivAt (fun t : L => t ^ m) (m : L) 1 := by
    simpa using hasStrictDerivAt_pow m (1 : L)
  have hn := hd.map_nhds_eq (Nat.cast_ne_zero.mpr hm.ne')
  simp only [one_pow] at hn
  rw [← hn, eventually_map]
  exact Eventually.of_forall fun t => ⟨t, rfl⟩

omit [CharZero L] [CompleteSpace L] in
lemma plus_ne (x : Disc L) : 1 + x.val ≠ 0 := by
  intro h
  have hx : x.val = -1 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  have := x.property
  rw [hx, norm_neg, norm_one] at this
  exact lt_irrefl _ this

end DiscKummer

open DiscKummer

theorem OMA.solution : type_of% @OMA.S_mo_160588_c2.main := by
  intro L _ _ _ m hm
  constructor
  · intro G _ j D P hc hzero hsub h0 hd hmul hroot
    choose z hz using hroot
    let κ : Disc L → Acts j m → G := fun x σ => σ.val (z x) - z x
    have well (x : Disc L) (σ : Acts j m) (w : G) (hw : m • w = j x) :
        κ x σ = σ.val w - w := by
      have hf := σ.property.2 (z x - w) (by rw [smul_sub, hz, hw, sub_self])
      rw [map_sub] at hf
      exact sub_eq_sub_iff_sub_eq_sub.mp hf
    refine ⟨κ, (IsLocallyConstant.iff_eventually_eq κ).mpr ?_, ?_, well⟩
    · intro x
      have hc' : Tendsto (fun y => (D y x).val) (𝓝 x) (𝓝 0) := by
        rw [← hzero x]
        exact hc x
      filter_upwards [hc'.eventually (localDiv hm P h0 hd)] with y hy
      obtain ⟨t, ht⟩ := hy
      obtain ⟨u, hu, hju⟩ := hmul t
      have eq : u = D y x := Subtype.ext (hu.symm.trans ht)
      have hw : m • (z x + j t) = j y := by
        rw [smul_add, hz, ← hju, eq, hsub, add_sub_cancel]
      funext σ
      rw [well y σ _ hw, map_add, σ.property.1, add_sub_add_right_eq_sub]
    · intro x σ
      dsimp [κ]
      rw [smul_sub, ← map_nsmul, hz, σ.property.1, sub_self]
  · intro E _ _ _ htors
    let i := algebraMap L E
    choose z hz using fun x : Disc L => IsAlgClosed.exists_pow_nat_eq (i (1 + x.val)) hm
    have hunit (x : Disc L) : i (1 + x.val) ≠ 0 := (map_ne_zero i).mpr (plus_ne x)
    have nz (x : Disc L) (w : E) (hw : w ^ m = i (1 + x.val)) : w ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at hw
      exact hunit x hw.symm
    let κ : Disc L → (E ≃ₐ[L] E) → E := fun x σ => σ (z x) / z x
    have well (x : Disc L) (σ : E ≃ₐ[L] E) (w : E) (hw : w ^ m = i (1 + x.val)) :
        κ x σ = σ w / w := by
      have hf := htors σ (z x / w) (by rw [div_pow, hz, hw, div_self (hunit x)])
      rw [map_div₀, div_eq_div_iff ((map_ne_zero σ).mpr (nz x w hw)) (nz x w hw)] at hf
      dsimp [κ]
      rw [div_eq_div_iff (nz x _ (hz x)) (nz x _ hw)]
      exact hf.trans (mul_comm _ _)
    refine ⟨κ, (IsLocallyConstant.iff_eventually_eq κ).mpr ?_, ?_, well, ?_⟩
    · intro x
      have hc : Tendsto (fun y : Disc L => (1 + y.val) / (1 + x.val)) (𝓝 x) (𝓝 1) := by
        have h : Continuous (fun y : Disc L => (1 + y.val) / (1 + x.val)) :=
          (continuous_const.add continuous_subtype_val).div_const (1 + x.val)
        simpa only [div_self (plus_ne x)] using (h.tendsto x)
      filter_upwards [hc.eventually (localPowers hm L)] with y hy
      obtain ⟨t, ht⟩ := hy
      have hw : (z x * i t) ^ m = i (1 + y.val) := by
        rw [mul_pow, hz, ← map_pow, ht, ← map_mul, mul_div_cancel₀ _ (plus_ne x)]
      have hn : i t ≠ 0 := right_ne_zero_of_mul (nz y _ hw)
      funext σ
      rw [well y σ _ hw, map_mul, show σ (i t) = i t from σ.commutes t, mul_div_mul_right _ _ hn]
    · intro x σ
      dsimp [κ]
      rw [div_pow, ← map_pow, hz, show σ (i (1 + x.val)) = i (1 + x.val) from σ.commutes _, div_self (hunit x)]
    · intro x y t ht σ
      have hw : (z x * z y) ^ m = i (1 + t.val) := by rw [mul_pow, hz, hz, ht, map_mul]
      rw [well t σ _ hw, map_mul, mul_div_mul_comm]
