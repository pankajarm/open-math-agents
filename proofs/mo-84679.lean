import OMAStatements.S_mo_84679
import Mathlib

open Matrix OMA.S_mo_84679

namespace OMA_H_S

lemma pc (k : ℕ) (y : Fin (k+1) → ZMod 2) (r : Fin k) :
    (parityCheck1 k).mulVec y r = y r.castSucc + y (Fin.last k) := by
  have h : r.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last r).ne
  unfold parityCheck1 Matrix.mulVec dotProduct
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun j => j = r.castSucc ∨ j = Fin.last k) = {r.castSucc, Fin.last k} := by
    ext j; simp
  rw [this, Finset.sum_pair h]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_84679.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro P Q N hP hQ hN
    have h1 : ∀ α, detUS P Q α = P * Q := fun α => by unfold detUS; ring
    have h2 : ∀ α, detUY P Q N α = P * Q * (1 - α) ^ 2 + N * (P + α ^ 2 * Q) := fun α => by
      unfold detUY; ring
    have hPN : 0 < P + N := by positivity
    have h3 : ∀ α, detUY P Q N α =
        Q * (P + N) * (α - P / (P + N)) ^ 2 + P * N * (P + Q + N) / (P + N) := fun α => by
      rw [h2]; field_simp; ring
    set D0 := P * N * (P + Q + N) / (P + N) with hD0
    have hD0pos : 0 < D0 := by positivity
    have hge : ∀ α, D0 ≤ detUY P Q N α := fun α => by
      rw [h3]
      have : 0 ≤ Q * (P + N) * (α - P / (P + N)) ^ 2 := by positivity
      linarith
    have hD : ∀ α, 0 < detUY P Q N α := fun α => lt_of_lt_of_le hD0pos (hge α)
    have h4 : ∀ α, costaRate P Q N α =
        (1 / 2 : ℝ) * Real.log (P * (P + Q + N) / detUY P Q N α) := fun α => by
      have hA : 0 < P + α ^ 2 * Q := by positivity
      have hT : 0 < P + Q + N := by positivity
      have hd := hD α
      unfold costaRate mutualInfoUY mutualInfoUS
      rw [h1, ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
      congr 2
      field_simp
    have hC : awgnCapacity P N = (1/2 : ℝ) * Real.log (P * (P + Q + N) / D0) := by
      unfold awgnCapacity
      congr 2
      rw [hD0]; field_simp; ring
    have hstar : detUY P Q N (P / (P + N)) = D0 := by
      rw [h3]; simp
    have h5 : costaRate P Q N (P / (P + N)) = awgnCapacity P N := by
      rw [h4, hstar, hC]
    have h6 : ∀ α, costaRate P Q N α ≤ awgnCapacity P N := fun α => by
      rw [h4, hC]
      have hd := hD α
      have hT : 0 < P + Q + N := by positivity
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hD0pos (hge α)
    have h7 : ∀ α, costaRate P Q N α = awgnCapacity P N ↔ α = P / (P + N) := fun α => by
      constructor
      · intro h
        rw [h4, hC] at h
        have hd := hD α
        have hT : 0 < P + Q + N := by positivity
        have hl := mul_left_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0) h
        have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) hl
        rw [div_eq_div_iff hd.ne' hD0pos.ne'] at this
        have e : D0 = detUY P Q N α := mul_left_cancel₀ (by positivity : P * (P+Q+N) ≠ 0) this
        rw [h3 α] at e
        have : Q * (P + N) * (α - P / (P + N)) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (by positivity)
        · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h)
      · rintro rfl; exact h5
    have hlt : ∀ α, α ≠ P / (P + N) → costaRate P Q N α < awgnCapacity P N := fun α h =>
      lt_of_le_of_ne (h6 α) (fun e => h ((h7 α).1 e))
    refine ⟨fun α => ⟨h1 α, h2 α, h3 α, h4 α⟩, h5, h6, h7, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h4, h2]
      have : 0 < Q + N := by positivity
      congr 2
      have e : P * Q * (1 - 0) ^ 2 + N * (P + 0 ^ 2 * Q) = P * (Q + N) := by ring
      rw [e]; field_simp; ring
    · apply hlt
      have : 0 < P / (P + N) := by positivity
      exact this.ne
    · rw [h4, h2]
      congr 3
      ring
    · apply hlt
      have : P / (P + N) < 1 := by rw [div_lt_one hPN]; linarith
      exact this.ne'
    · intro hPltN hQlt
      have hNP : 0 < N - P := by linarith
      rw [div_lt_iff₀ hNP] at hQlt
      rw [h4, h2]
      have e : P * Q * (1 - 1) ^ 2 + N * (P + 1 ^ 2 * Q) = N * (P + Q) := by ring
      rw [e]
      have hT : 0 < P + Q + N := by positivity
      have : Real.log (P * (P + Q + N) / (N * (P + Q))) < 0 := by
        apply Real.log_neg (by positivity)
        rw [div_lt_one (by positivity)]
        nlinarith
      linarith
  · intro k n M D
    constructor
    · intro h v hv
      apply dotProduct_eq_zero
      intro m
      obtain ⟨y, hy, hm⟩ := h 0 m
      rw [← hm, dotProduct_mulVec]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ D
      · rw [hy i hi]; simp
      · rw [hv i hi, zero_mul]
    · intro h s m
      let M' : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun r i => if i ∈ D then 0 else M r i
      have surj : LinearMap.range M'.mulVecLin = ⊤ := by
        by_contra hne
        obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
        obtain ⟨v, hv⟩ := (dotProductEquiv (ZMod 2) (Fin k)).surjective f
        have hv0 : v = 0 := by
          apply h
          intro i hi
          have := hf (LinearMap.mem_range_self M'.mulVecLin (Pi.single i 1))
          rw [LinearMap.mem_ker, ← hv] at this
          change v ⬝ᵥ (M' *ᵥ Pi.single i 1) = 0 at this
          rw [dotProduct_mulVec, dotProduct_single, mul_one] at this
          rw [← this]
          unfold vecMul dotProduct
          simp [M', hi]
        apply hf0
        rw [← hv, hv0, map_zero]
      let t : Fin n → ZMod 2 := fun i => if i ∈ D then s i else 0
      have : m - M *ᵥ t ∈ LinearMap.range M'.mulVecLin := by rw [surj]; trivial
      obtain ⟨z, hz⟩ := this
      let z' : Fin n → ZMod 2 := fun i => if i ∈ D then 0 else z i
      have hz' : M *ᵥ z' = M' *ᵥ z := by
        ext r
        unfold mulVec dotProduct
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ D <;> simp [z', M', hi]
      refine ⟨t + z', fun i hi => by simp [t, z', hi], ?_⟩
      rw [mulVec_add, hz']
      change _ + M'.mulVecLin z = _
      rw [hz]; abel
  · intro k i₀ b m
    have key : ∀ y : Fin (k+1) → ZMod 2, (parityCheck1 k).mulVec y = m ↔
        ∀ r : Fin k, y r.castSucc = m r - y (Fin.last k) := fun y => by
      rw [funext_iff]
      apply forall_congr'
      intro r
      rw [OMA_H_S.pc, eq_sub_iff_add_eq]
    obtain ⟨c, hc⟩ : ∃ c : ZMod 2, ∀ y : Fin (k+1) → ZMod 2,
        (∀ r : Fin k, y r.castSucc = m r - y (Fin.last k)) → (y i₀ = b ↔ y (Fin.last k) = c) := by
      induction i₀ using Fin.lastCases with
      | last => exact ⟨b, fun y _ => Iff.rfl⟩
      | cast j =>
        refine ⟨m j - b, fun y hy => ?_⟩
        rw [hy j]
        constructor
        · intro h; rw [← h]; abel
        · intro h; rw [h]; abel
    let y0 : Fin (k+1) → ZMod 2 := Fin.snoc (fun r => m r - c) c
    have hy0 : ∀ r : Fin k, y0 r.castSucc = m r - y0 (Fin.last k) := fun r => by simp [y0]
    have hl : y0 (Fin.last k) = c := by simp [y0]
    refine ⟨y0, ⟨(hc y0 hy0).2 hl, (key y0).2 hy0⟩, ?_⟩
    rintro y ⟨hb, hm⟩
    have hy := (key y).1 hm
    have hyl := (hc y hy).1 hb
    funext i
    induction i using Fin.lastCases with
    | last => rw [hyl, hl]
    | cast r => rw [hy r, hy0 r, hyl, hl]
  · intro Δ hΔ m s hm1 hm2
    intro x
    have hx : x = Δ * (Int.fract ((m - s) / Δ + 1/2) - 1/2) := by
      simp only [x, centeredMod, Int.fract]
      field_simp
      ring
    have a := Int.fract_nonneg ((m - s) / Δ + 1/2)
    have b := Int.fract_lt_one ((m - s) / Δ + 1/2)
    have l : -(Δ / 2) ≤ x := by rw [hx]; nlinarith
    have u : x < Δ / 2 := by rw [hx]; nlinarith
    refine ⟨l, u, abs_le.2 ⟨l, u.le⟩, ?_⟩
    set n := ⌊(m - s) / Δ + 1/2⌋ with hn
    have e : x + s = m - Δ * n := by simp only [x, centeredMod, ← hn]; ring
    have f : ⌊(x + s) / Δ + 1/2⌋ = -n := by
      rw [e, Int.floor_eq_iff]
      have e2 : (m - Δ * n) / Δ + 1/2 = m / Δ + 1/2 - n := by field_simp; ring
      have p : -(1/2) ≤ m / Δ := by rw [le_div_iff₀ hΔ]; linarith
      have q : m / Δ < 1/2 := by rw [div_lt_iff₀ hΔ]; linarith
      rw [e2]; push_cast
      constructor <;> linarith
    unfold centeredMod
    rw [f, e]; push_cast; ring
