import OMAStatements.S_mo_375573_c2
import Mathlib

namespace P375573
open OMA.S_mo_375573_c2

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

lemma mem_Lat {c : ℚ} {d : ℕ} {v : Fin 3 → ℚ} :
    v ∈ Lat c d ↔ ∃ x y z : ℤ, v 0 = c * x ∧ v 1 = c * y ∧ v 2 = c * (d * z) := Iff.rfl

lemma ofInt {N : ℕ} (a b c d e f g h i : ℤ) (hd : (!![a, b, c; d, e, f; g, h, i] : Matrix (Fin 3) (Fin 3) ℤ).det = 1)
    (h0 : (N : ℤ) ∣ g) (h1 : (N : ℤ) ∣ h) :
    (!![(a : ℚ), b, c; d, e, f; g, h, i] : Mat) ∈ G0 N :=
  ⟨!![a, b, c; d, e, f; g, h, i], hd, h0, h1, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

lemma part1 (N : ℕ) (A : Mat) : A ∈ G0 N ↔
      A.det = 1 ∧ (∀ v ∈ Lat 1 1, A.mulVec v ∈ Lat 1 1) ∧ ∀ v ∈ Lat 1 N, A.mulVec v ∈ Lat 1 N := by
  constructor
  · rintro ⟨B, hB, ⟨p, hp⟩, ⟨q, hq⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (Int.castRingHom ℚ).map_det B
      rw [hB] at this
      simpa using this.symm
    · rintro v ⟨x, y, z, h0, h1, h2⟩
      refine ⟨B 0 0 * x + B 0 1 * y + B 0 2 * z, B 1 0 * x + B 1 1 * y + B 1 2 * z, B 2 0 * x + B 2 1 * y + B 2 2 * z, ?_, ?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
    · rintro v ⟨x, y, z, h0, h1, h2⟩
      refine ⟨B 0 0 * x + B 0 1 * y + B 0 2 * (N * z), B 1 0 * x + B 1 1 * y + B 1 2 * (N * z), p * x + q * y + B 2 2 * z, ?_, ?_, ?_⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, hp, hq]
      ring
  · rintro ⟨hd, h1, h2⟩
    have c0 := h1 ![1, 0, 0] ⟨1, 0, 0, by simp, by simp, by simp⟩
    have c1 := h1 ![0, 1, 0] ⟨0, 1, 0, by simp, by simp, by simp⟩
    have c2 := h1 ![0, 0, 1] ⟨0, 0, 1, by simp, by simp, by simp⟩
    have d0 := h2 ![1, 0, 0] ⟨1, 0, 0, by simp, by simp, by simp⟩
    have d1 := h2 ![0, 1, 0] ⟨0, 1, 0, by simp, by simp, by simp⟩
    obtain ⟨a, d, -, a0, a1, -⟩ := c0
    obtain ⟨b, e, -, b0, b1, -⟩ := c1
    obtain ⟨c, f, i, e0, e1, e2⟩ := c2
    obtain ⟨-, -, g, -, -, g2⟩ := d0
    obtain ⟨-, -, h, -, -, h2'⟩ := d1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a0 a1 b0 b1 e0 e1 e2 g2 h2'
    have hA : A = (!![a, b, c; d, e, f; N * g, N * h, i] : Matrix (Fin 3) (Fin 3) ℤ).map (Int.cast : ℤ → ℚ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a0, a1, b0, b1, e0, e1, e2, g2, h2']
    refine ⟨_, ?_, ⟨g, rfl⟩, ⟨h, rfl⟩, hA⟩
    have := (Int.castRingHom ℚ).map_det (!![a, b, c; d, e, f; N * g, N * h, i] : Matrix (Fin 3) (Fin 3) ℤ)
    have h3 : ((!![a, b, c; d, e, f; N * g, N * h, i] : Matrix (Fin 3) (Fin 3) ℤ).det : ℚ) = A.det := by
      rw [hA]; exact this
    rw [hd] at h3
    exact_mod_cast h3

lemma cyclic (J : Submodule ℤ ℚ) (hJ : J.FG) : ∃ c : ℚ, ∀ t, t ∈ J ↔ ∃ m : ℤ, t = m * c := by
  have hf : IsFractional (nonZeroDivisors ℤ) J := FractionalIdeal.isFractional_of_fg hJ
  have := FractionalIdeal.isPrincipal (K := ℚ) (⟨J, hf⟩ : FractionalIdeal (nonZeroDivisors ℤ) ℚ)
  obtain ⟨c, hc⟩ := this
  refine ⟨c, fun t => ?_⟩
  have hc' : J = Submodule.span ℤ {c} := hc
  rw [hc', Submodule.mem_span_singleton]
  simp [eq_comm]

lemma stable_Lat {N d : ℕ} (c : ℚ) (hd : d ∣ N) : ∀ A ∈ G0 N, ∀ v ∈ Lat c d, A.mulVec v ∈ Lat c d := by
  obtain ⟨r, rfl⟩ := hd
  rintro A ⟨B, hB, ⟨p, hp⟩, ⟨q, hq⟩, rfl⟩ v ⟨x, y, z, h0, h1, h2⟩
  refine ⟨B 0 0 * x + B 0 1 * y + B 0 2 * (d * z), B 1 0 * x + B 1 1 * y + B 1 2 * (d * z), r * p * x + r * q * y + B 2 2 * z, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2, hp, hq] <;> ring

lemma fg_Lat (c : ℚ) (d : ℕ) : (Lat c d).FG := by
  refine ⟨{![c, 0, 0], ![0, c, 0], ![0, 0, c * d]}, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp, by simp, by simp⟩
    · exact ⟨0, 1, 0, by simp, by simp, by simp⟩
    · exact ⟨0, 0, 1, by simp, by simp, by simp⟩
  · rintro v ⟨x, y, z, h0, h1, h2⟩
    have : v = x • ![c, 0, 0] + y • ![0, c, 0] + z • ![0, 0, c * d] := by
      ext i; fin_cases i
      · simp [h0]; ring
      · simp [h1]; ring
      · simp [h2]; ring
    rw [this]
    refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

lemma part2 (N : ℕ) (hN : 1 ≤ N) (M : Submodule ℤ (Fin 3 → ℚ)) : (M.FG ∧ M ≠ ⊥ ∧ ∀ A ∈ G0 N, ∀ v ∈ M, A.mulVec v ∈ M) ↔
      ∃ (c : ℚ) (d : ℕ), c ≠ 0 ∧ d ∣ N ∧ M = Lat c d := by
  constructor
  swap
  · rintro ⟨c, d, hc, hd, rfl⟩
    refine ⟨fg_Lat c d, fun h => ?_, stable_Lat c hd⟩
    have : ![c, 0, 0] ∈ Lat c d := ⟨1, 0, 0, by simp, by simp, by simp⟩
    rw [h, Submodule.mem_bot] at this
    exact hc (by simpa using congrFun this 0)
  rintro ⟨hfg, hne, hst⟩
  have u01 : ∀ v ∈ M, ![v 1, 0, 0] ∈ M := fun v hv => by
    have := M.sub_mem (hst _ (ofInt (N := N) 1 1 0 0 1 0 0 0 1 (by simp [Matrix.det_fin_three]) (by simp) (by simp)) v hv) hv
    convert this using 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have u02 : ∀ v ∈ M, ![v 2, 0, 0] ∈ M := fun v hv => by
    have := M.sub_mem (hst _ (ofInt (N := N) 1 0 1 0 1 0 0 0 1 (by simp [Matrix.det_fin_three]) (by simp) (by simp)) v hv) hv
    convert this using 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have u10 : ∀ v ∈ M, ![0, v 0, 0] ∈ M := fun v hv => by
    have := M.sub_mem (hst _ (ofInt (N := N) 1 0 0 1 1 0 0 0 1 (by simp [Matrix.det_fin_three]) (by simp) (by simp)) v hv) hv
    convert this using 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have u20 : ∀ v ∈ M, ![0, 0, N * v 0] ∈ M := fun v hv => by
    have := M.sub_mem (hst _ (ofInt (N := N) 1 0 0 0 1 0 N 0 1 (by simp [Matrix.det_fin_three]) (by simp) (by simp)) v hv) hv
    convert this using 1
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨c, hc⟩ := cyclic (M.map (LinearMap.proj 0)) (hfg.map _)
  obtain ⟨k, hk⟩ := cyclic (M.map (LinearMap.proj 2)) (hfg.map _)
  have i0 : ∀ v ∈ M, ∃ m : ℤ, v 0 = m * c := fun v hv => (hc _).1 ⟨v, hv, rfl⟩
  have k2 : ∀ v ∈ M, ∃ m : ℤ, v 2 = m * k := fun v hv => (hk _).1 ⟨v, hv, rfl⟩
  -- multiples of c occur on both axes
  have j1 : ∀ m : ℤ, ![0, m * c, 0] ∈ M := fun m => by
    obtain ⟨v, hv, hv0⟩ := (hc (m * c)).2 ⟨m, rfl⟩
    have hv0' : v 0 = m * c := hv0
    have := u10 v hv
    rwa [hv0'] at this
  have j0 : ∀ m : ℤ, ![m * c, 0, 0] ∈ M := fun m => by
    have := u01 _ (j1 m)
    simpa using this
  have i1 : ∀ v ∈ M, ∃ m : ℤ, v 1 = m * c := fun v hv => by simpa using i0 _ (u01 v hv)
  have i2 : ∀ v ∈ M, ∃ m : ℤ, v 2 = m * c := fun v hv => by simpa using i0 _ (u02 v hv)
  have split : ∀ v ∈ M, ![0, 0, v 2] ∈ M := fun v hv => by
    obtain ⟨a, ha⟩ := i0 v hv
    obtain ⟨b, hb⟩ := i1 v hv
    have := M.sub_mem (M.sub_mem hv (j0 a)) (j1 b)
    convert this using 1
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, ha, hb]
  have l2 : ∀ m : ℤ, ![0, 0, m * k] ∈ M := fun m => by
    obtain ⟨v, hv, hv0⟩ := (hk (m * k)).2 ⟨m, rfl⟩
    have hv0' : v 2 = m * k := hv0
    have := split v hv
    rwa [hv0'] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hne ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    obtain ⟨a, ha⟩ := i0 v hv
    obtain ⟨b, hb⟩ := i1 v hv
    obtain ⟨d, hd⟩ := i2 v hv
    ext i; fin_cases i <;> simp [ha, hb, hd]
  obtain ⟨m, hm⟩ := i2 _ (l2 1)
  obtain ⟨r, hr⟩ := k2 _ (u20 _ (j0 1))
  simp at hm hr
  have hNm : (N : ℤ) = r * m := by
    have : (N : ℚ) * c = (r * m : ℤ) * c := by rw [hr, hm]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hc0 this
  have hkd : ∃ s : ℤ, s * s = 1 ∧ k = s * ((m.natAbs : ℕ) * c) := by
    rcases Int.natAbs_eq m with h | h
    · exact ⟨1, by norm_num, by
        have h' := congrArg (Int.cast : ℤ → ℚ) h
        rw [Int.cast_natCast] at h'
        rw [hm, ← h']; simp⟩
    · exact ⟨-1, by norm_num, by
        have h' := congrArg (Int.cast : ℤ → ℚ) h
        rw [Int.cast_neg, Int.cast_natCast] at h'
        have h'' : ((m.natAbs : ℕ) : ℚ) = -m := by linarith
        rw [hm, h'']; simp⟩
  obtain ⟨s, hs, hks⟩ := hkd
  have hsq : (s : ℚ) * s = 1 := by exact_mod_cast hs
  refine ⟨c, m.natAbs, hc0, ?_, ?_⟩
  · have : m ∣ (N : ℤ) := ⟨r, by rw [hNm]; ring⟩
    exact Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 this)
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := i0 v hv
    obtain ⟨b, hb⟩ := i1 v hv
    obtain ⟨t, ht⟩ := k2 v hv
    refine ⟨a, b, t * s, by rw [ha]; ring, by rw [hb]; ring, by rw [ht, hks]; push_cast; ring⟩
  · rintro ⟨x, y, z, h0, h1, h2⟩
    have := M.add_mem (M.add_mem (j0 x) (j1 y)) (l2 (z * s))
    convert this using 1
    obtain ⟨D, hD⟩ : ∃ D : ℚ, D = ((m.natAbs : ℕ) : ℚ) := ⟨_, rfl⟩
    rw [← hD] at h2 hks
    ext i; fin_cases i
    · simp [h0]; ring
    · simp [h1]; ring
    · simp [h2, hks]; linear_combination (-(c * D * z) : ℚ) * hsq

lemma G0_mul {N : ℕ} {A B : Mat} (hA : A ∈ G0 N) (hB : B ∈ G0 N) : A * B ∈ G0 N := by
  rw [part1] at hA hB ⊢
  refine ⟨by rw [Matrix.det_mul, hA.1, hB.1, one_mul], fun v hv => ?_, fun v hv => ?_⟩
  · rw [← Matrix.mulVec_mulVec]; exact hA.2.1 _ (hB.2.1 v hv)
  · rw [← Matrix.mulVec_mulVec]; exact hA.2.2 _ (hB.2.2 v hv)

lemma G0_inv {N : ℕ} {A : Mat} (hA : A ∈ G0 N) : A⁻¹ ∈ G0 N := by
  obtain ⟨B, hB, ⟨p, hp⟩, ⟨q, hq⟩, rfl⟩ := hA
  refine ⟨B.adjugate, by rw [Matrix.det_adjugate, hB, one_pow], ?_, ?_, ?_⟩
  · rw [Matrix.adjugate_fin_three]; simp [hp, hq]; exact ⟨B 1 0 * q - B 1 1 * p, by ring⟩
  · rw [Matrix.adjugate_fin_three]; simp [hp, hq]; exact ⟨-(B 0 0 * q) + B 0 1 * p, by ring⟩
  · refine Matrix.inv_eq_right_inv ?_
    have h1 : B * B.adjugate = 1 := by rw [Matrix.mul_adjugate, hB, one_smul]
    have := congrArg (Int.castRingHom ℚ).mapMatrix h1
    rw [map_mul, map_one] at this
    exact this

lemma Lat_scale {c : ℚ} (hc : c ≠ 0) (d : ℕ) (w : Fin 3 → ℚ) : c⁻¹ • w ∈ Lat 1 d ↔ w ∈ Lat c d := by
  constructor
  · rintro ⟨x, y, z, h0, h1, h2⟩
    simp only [Pi.smul_apply, smul_eq_mul, one_mul] at h0 h1 h2
    exact ⟨x, y, z, by rw [← h0]; field_simp, by rw [← h1]; field_simp, by rw [← h2]; field_simp⟩
  · rintro ⟨x, y, z, h0, h1, h2⟩
    exact ⟨x, y, z, by simp [h0, hc], by simp [h1, hc], by simp [h2, hc]⟩

lemma int_det (A : Mat) (h1 : ∀ v ∈ Lat 1 1, A.mulVec v ∈ Lat 1 1) : ∃ n : ℤ, A.det = n := by
  obtain ⟨a, d, g, a0, a1, a2⟩ := h1 ![1, 0, 0] ⟨1, 0, 0, by simp, by simp, by simp⟩
  obtain ⟨b, e, h, b0, b1, b2⟩ := h1 ![0, 1, 0] ⟨0, 1, 0, by simp, by simp, by simp⟩
  obtain ⟨c, f, i, e0, e1, e2⟩ := h1 ![0, 0, 1] ⟨0, 0, 1, by simp, by simp, by simp⟩
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a0 a1 a2 b0 b1 b2 e0 e1 e2
  rw [Matrix.det_fin_three, a0, a1, a2, b0, b1, b2, e0, e1, e2]
  exact ⟨a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g, by push_cast; ring⟩

lemma image {N : ℕ} (hN : 1 ≤ N) {g : Mat} (hg : IsUnit g.det) (hn : ∀ A, A ∈ G0 N ↔ g * A * g⁻¹ ∈ G0 N) {e : ℕ} (he : e ∣ N) :
    ∃ (c : ℚ) (d : ℕ), c ≠ 0 ∧ d ∣ N ∧ ∀ v, g.mulVec v ∈ Lat c d ↔ v ∈ Lat 1 e := by
  have hinj : Function.Injective g.mulVec := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hg)
  let φ : (Fin 3 → ℚ) →ₗ[ℤ] (Fin 3 → ℚ) := (Matrix.mulVecLin g).restrictScalars ℤ
  have hφ : ∀ v, φ v = g.mulVec v := fun v => rfl
  have hA1 : (Lat 1 e).map φ ≠ ⊥ := by
    intro h
    have h1 : φ ![1, 0, 0] ∈ (Lat 1 e).map φ := ⟨_, ⟨1, 0, 0, by simp, by simp, by simp⟩, rfl⟩
    rw [h, Submodule.mem_bot, hφ] at h1
    have h2 := hinj (h1.trans (Matrix.mulVec_zero g).symm)
    simpa using congrFun h2 0
  have hA2 : ∀ A ∈ G0 N, ∀ v ∈ (Lat 1 e).map φ, A.mulVec v ∈ (Lat 1 e).map φ := by
    rintro A hA _ ⟨v, hv, rfl⟩
    have h1 : g⁻¹ * A * g ∈ G0 N := by
      rw [hn]
      convert hA using 1
      rw [show g * (g⁻¹ * A * g) * g⁻¹ = (g * g⁻¹) * A * (g * g⁻¹) by simp only [mul_assoc], Matrix.mul_nonsing_inv g hg]
      simp
    refine ⟨_, stable_Lat 1 he _ h1 v hv, ?_⟩
    rw [hφ, hφ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [show g * (g⁻¹ * A * g) = (g * g⁻¹) * (A * g) by simp only [mul_assoc], Matrix.mul_nonsing_inv g hg, one_mul]
  obtain ⟨c, d, hc, hd, hM⟩ := (part2 N hN ((Lat 1 e).map φ)).1 ⟨(fg_Lat 1 e).map _, hA1, hA2⟩
  refine ⟨c, d, hc, hd, fun v => ?_⟩
  rw [← hM]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rwa [← hinj hwv]
  · intro hv; exact ⟨v, hv, rfl⟩

lemma cop (N : ℕ) (v w : Fin 3 → ℚ) (hv : v ∈ Lat 1 1) (hw : w ∈ Lat 1 1) :
    ∃ a b : ℤ, IsCoprime a b ∧ a • v + b • w ∈ Lat 1 N := by
  obtain ⟨x, y, z, h0, h1, h2⟩ := hv
  obtain ⟨x', y', z', h0', h1', h2'⟩ := hw
  have : ∃ a b : ℤ, IsCoprime a b ∧ a * z + b * z' = 0 := by
    by_cases hz : z = 0 ∧ z' = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [hz.1]⟩
    · have hg : 0 < Int.gcd z z' := Int.gcd_pos_iff.2 (by tauto)
      obtain ⟨g, a, b, -, hab, ha, hb⟩ := Int.exists_gcd_one' hg
      refine ⟨b, -a, (Int.isCoprime_iff_gcd_eq_one.2 hab).symm.neg_right, ?_⟩
      rw [ha, hb]; ring
  obtain ⟨a, b, hab, h⟩ := this
  refine ⟨a, b, hab, a * x + b * x', a * y + b * y', 0, by simp [h0, h0'], by simp [h1, h1'], ?_⟩
  have h' : (a : ℚ) * z + b * z' = 0 := by exact_mod_cast h
  simp [h2, h2']; linarith

lemma part3 (N : ℕ) (hN : 1 ≤ N) (g : Mat) (hg0 : g.det ≠ 0) :
    (∀ A, A ∈ G0 N ↔ g * A * g⁻¹ ∈ G0 N) ↔ ∃ c : ℚ, c ≠ 0 ∧ ∃ γ ∈ G0 N, g = c • γ := by
  have hg : IsUnit g.det := isUnit_iff_ne_zero.2 hg0
  constructor
  swap
  · rintro ⟨c, hc, γ, hγ, rfl⟩ A
    have hγd : IsUnit γ.det := by rw [((part1 N γ).1 hγ).1]; exact isUnit_one
    have hinv : (c • γ)⁻¹ = c⁻¹ • γ⁻¹ := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv γ hγd])
    have hcon : c • γ * A * (c • γ)⁻¹ = γ * A * γ⁻¹ := by
      rw [hinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hcon]
    refine ⟨fun hA => G0_mul (G0_mul hγ hA) (G0_inv hγ), fun h => ?_⟩
    have := G0_mul (G0_mul (G0_inv hγ) h) hγ
    convert this using 1
    rw [show γ⁻¹ * (γ * A * γ⁻¹) * γ = (γ⁻¹ * γ) * A * (γ⁻¹ * γ) by simp only [mul_assoc], Matrix.nonsing_inv_mul γ hγd]
    simp
  intro hn
  obtain ⟨c, d, hc, hd, H1⟩ := image hN hg hn (one_dvd N)
  obtain ⟨c', d', hc', hd', H2⟩ := image hN hg hn (dvd_refl N)
  have hsurj : ∀ w, ∃ v, g.mulVec v = w := fun w =>
    ⟨g⁻¹.mulVec w, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g hg, Matrix.one_mulVec]⟩
  have hsub : ∀ v ∈ Lat 1 N, v ∈ Lat 1 1 := by
    rintro v ⟨x, y, z, h0, h1, h2⟩
    exact ⟨x, y, N * z, h0, h1, by rw [h2]; push_cast; ring⟩
  have hsub' : ∀ w ∈ Lat c' d', w ∈ Lat c d := by
    intro w hw
    obtain ⟨v, rfl⟩ := hsurj w
    exact (H1 v).2 (hsub v ((H2 v).1 hw))
  obtain ⟨r, -, -, hr, -, -⟩ := hsub' ![c', 0, 0] ⟨1, 0, 0, by simp, by simp, by simp⟩
  simp at hr
  -- the quotient of the two lattices is cyclic, so r is a unit
  have hr1 : IsUnit r := by
    obtain ⟨v, hv⟩ := hsurj ![c, 0, 0]
    obtain ⟨w, hw⟩ := hsurj ![0, c, 0]
    have hv1 := (H1 v).1 (by rw [hv]; exact ⟨1, 0, 0, by simp, by simp, by simp⟩)
    have hw1 := (H1 w).1 (by rw [hw]; exact ⟨0, 1, 0, by simp, by simp, by simp⟩)
    obtain ⟨a, b, hab, h⟩ := cop N v w hv1 hw1
    have h3 := (H2 _).2 h
    have h4 : g.mulVec (a • v + b • w) = ![a * c, b * c, 0] := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hw]
      ext i; fin_cases i <;> simp
    rw [h4] at h3
    obtain ⟨x, y, -, h5, h6, -⟩ := h3
    simp [hr] at h5 h6
    have h7 : a = r * x := by
      have : (a : ℚ) * c = ((r * x : ℤ) : ℚ) * c := by rw [h5]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ hc this
    have h8 : b = r * y := by
      have : (b : ℚ) * c = ((r * y : ℤ) : ℚ) * c := by rw [h6]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ hc this
    exact hab.isUnit_of_dvd' ⟨x, h7⟩ ⟨y, h8⟩
  have hrr : r * r = 1 := Int.isUnit_mul_self hr1
  have hrq : (r : ℚ) * r = 1 := by exact_mod_cast hrr
  have hLat : ∀ w, w ∈ Lat c' d' ↔ w ∈ Lat c d' := by
    intro w
    constructor
    · rintro ⟨x, y, z, h0, h1, h2⟩
      exact ⟨r * x, r * y, r * z, by rw [h0, hr]; push_cast; ring, by rw [h1, hr]; push_cast; ring, by rw [h2, hr]; push_cast; ring⟩
    · rintro ⟨x, y, z, h0, h1, h2⟩
      refine ⟨r * x, r * y, r * z, ?_, ?_, ?_⟩
      · rw [h0, hr]; push_cast; linear_combination (-(c * x)) * hrq
      · rw [h1, hr]; push_cast; linear_combination (-(c * y)) * hrq
      · rw [h2, hr]; push_cast; linear_combination (-(c * d' * z)) * hrq
  have hdd : d ∣ d' := by
    obtain ⟨-, -, z, -, -, hz⟩ := hsub' ![0, 0, c * d'] ((hLat _).2 ⟨0, 0, 1, by simp, by simp, by simp⟩)
    simp [hc] at hz
    have : (d' : ℤ) = d * z := by exact_mod_cast hz
    exact Int.natCast_dvd_natCast.1 ⟨z, this⟩
  obtain ⟨q, hq⟩ := hdd
  have hNq : N ∣ q := by
    have he2 : (![0, 0, 1] : Fin 3 → ℚ) ∈ Lat 1 1 := ⟨0, 0, 1, by simp, by simp, by simp⟩
    obtain ⟨x, y, z, h0, h1, h2⟩ := (H1 _).2 he2
    have h3 : g.mulVec ((q : ℤ) • ![0, 0, 1]) ∈ Lat c' d' := by
      rw [hLat, Matrix.mulVec_smul]
      refine ⟨q * x, q * y, z, ?_, ?_, ?_⟩
      · rw [Pi.smul_apply, h0]; simp; ring
      · rw [Pi.smul_apply, h1]; simp; ring
      · rw [Pi.smul_apply, h2, hq]; simp; ring
    obtain ⟨-, -, t, -, -, ht⟩ := (H2 _).1 h3
    simp at ht
    have : (q : ℤ) = N * t := by exact_mod_cast ht
    exact Int.natCast_dvd_natCast.1 ⟨t, this⟩
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · rw [hq, mul_zero, zero_dvd_iff] at hd'; omega
    · exact h
  have hd1 : d = 1 := by
    have h1 : d * q ∣ 1 * q := by rw [one_mul, ← hq]; exact hd'.trans hNq
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right hq0 h1)
  have hdN : d' = N := by
    have : d' = q := by rw [hq, hd1, one_mul]
    exact Nat.dvd_antisymm hd' (this ▸ hNq)
  subst hd1
  subst hdN
  set h : Mat := c⁻¹ • g with hh
  have K1 : ∀ v, h.mulVec v ∈ Lat 1 1 ↔ v ∈ Lat 1 1 := fun v => by
    rw [hh, Matrix.smul_mulVec, Lat_scale hc, H1]
  have K2 : ∀ v, h.mulVec v ∈ Lat 1 d' ↔ v ∈ Lat 1 d' := fun v => by
    rw [hh, Matrix.smul_mulVec, Lat_scale hc, ← hLat, H2]
  have hhd : h.det ≠ 0 := by
    rw [hh, Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc)) hg0
  have hhu : IsUnit h.det := isUnit_iff_ne_zero.2 hhd
  obtain ⟨n, hn1⟩ := int_det h fun v hv => (K1 v).2 hv
  obtain ⟨n', hn2⟩ := int_det h⁻¹ fun v hv => (K1 _).1 (by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv h hhu, Matrix.one_mulVec]; exact hv)
  have hnn : n * n' = 1 := by
    have : h.det * h⁻¹.det = 1 := by rw [← Matrix.det_mul, Matrix.mul_nonsing_inv h hhu, Matrix.det_one]
    rw [hn1, hn2] at this
    exact_mod_cast this
  have hn3 : n * n = 1 := Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ hnn)
  have hn4 : (n : ℚ) * n = 1 := by exact_mod_cast hn3
  refine ⟨c * n, mul_ne_zero hc (left_ne_zero_of_mul_eq_one hn4), (n : ℚ) • h, (part1 d' _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, hn1]; simp
    linear_combination ((n : ℚ) * n + 1) * hn4
  · intro v hv
    rw [Matrix.smul_mulVec, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ ((K1 v).2 hv)
  · intro v hv
    rw [Matrix.smul_mulVec, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ ((K2 v).2 hv)
  · rw [hh, smul_smul, smul_smul, show c * n * n * c⁻¹ = (c * c⁻¹) * (n * n) by ring, hn4, mul_inv_cancel₀ hc]
    simp

end P375573

open P375573 in
theorem OMA.solution : type_of% @OMA.S_mo_375573_c2.main :=
  fun N hN => ⟨part1 N, part2 N hN, part3 N hN⟩
