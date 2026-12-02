import OMAStatements.S_mo_501755
import Mathlib

open OMA.S_mo_501755 MeasureTheory

namespace W296

def S (B m w : ℕ) : Finset ℕ :=
  (Finset.range (B ^ m)).filter (fun M => ∀ i < m, M / B ^ i % B ≠ w)

lemma card_S (B w : ℕ) (hB : 0 < B) (hw : w < B) : ∀ m, (S B m w).card ≤ (B - 1) ^ m := by
  intro m
  induction m with
  | zero =>
    simp only [pow_zero]
    calc (S B 0 w).card ≤ (Finset.range (B ^ 0)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
  | succ m ih =>
    have hsub : S B (m+1) w ⊆ ((S B m w) ×ˢ ((Finset.range B).erase w)).image
        (fun p : ℕ × ℕ => p.2 + B * p.1) := by
      intro M hM
      simp only [S, Finset.mem_filter, Finset.mem_range] at hM
      obtain ⟨hMlt, hMd⟩ := hM
      rw [Finset.mem_image]
      refine ⟨(M / B, M % B), ?_, ?_⟩
      · simp only [Finset.mem_product, S, Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        refine ⟨⟨?_, ?_⟩, ?_, Nat.mod_lt _ hB⟩
        · rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact hMlt
        · intro i hi
          have := hMd (i+1) (by omega)
          rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
        · have := hMd 0 (by omega)
          simpa using this
      · simp [Nat.mod_add_div]
    calc (S B (m+1) w).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = (S B m w).card * (B - 1) := by
          rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.2 hw), Finset.card_range]
      _ ≤ (B-1)^m * (B-1) := Nat.mul_le_mul_right _ ih
      _ = (B-1)^(m+1) := (pow_succ _ _).symm

noncomputable def Bad (b n w : ℕ) : Set ℝ :=
  ⋃ M ∈ S (b ^ n) ((b ^ n) ^ 3) w,
    Set.Ico ((M : ℝ) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3)) (((M : ℝ) + 1) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3))

lemma vol_Bad (b n w : ℕ) (hb : 2 ≤ b) (hw : w < b ^ n) :
    volume (Bad b n w) ≤ ENNReal.ofReal ((1 - 1 / ((b:ℝ)^n)) ^ ((b ^ n) ^ 3)) := by
  have hBpos : 0 < b ^ n := pow_pos (by omega) n
  have hBr : (((b ^ n : ℕ)) : ℝ) = (b:ℝ)^n := by push_cast; ring
  have hbr : (0:ℝ) < (b:ℝ)^n := by positivity
  unfold Bad
  calc volume (⋃ M ∈ S (b ^ n) ((b ^ n) ^ 3) w,
    Set.Ico ((M : ℝ) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3)) (((M : ℝ) + 1) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3)))
      ≤ ∑ M ∈ S (b ^ n) ((b ^ n) ^ 3) w, volume (Set.Ico ((M : ℝ) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3))
          (((M : ℝ) + 1) / ((b:ℝ) ^ n) ^ ((b ^ n) ^ 3))) := measure_biUnion_finset_le _ _
    _ = ∑ M ∈ S (b ^ n) ((b ^ n) ^ 3) w, ENNReal.ofReal (1 / ((b:ℝ)^n)^((b ^ n) ^ 3)) := by
        apply Finset.sum_congr rfl; intro M _
        rw [Real.volume_Ico]; congr 1; field_simp; ring
    _ = ENNReal.ofReal ((S (b ^ n) ((b ^ n) ^ 3) w).card * (1 / ((b:ℝ)^n)^((b ^ n) ^ 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 - 1 / ((b:ℝ)^n)) ^ ((b ^ n) ^ 3)) := by
        apply ENNReal.ofReal_le_ofReal
        have hc := card_S (b ^ n) w hBpos hw ((b ^ n) ^ 3)
        have hc' : ((S (b ^ n) ((b ^ n) ^ 3) w).card : ℝ) ≤ ((b:ℝ)^n - 1)^((b ^ n) ^ 3) := by
          have : ((S (b ^ n) ((b ^ n) ^ 3) w).card : ℝ) ≤ (((b ^ n - 1 : ℕ)) : ℝ)^((b ^ n) ^ 3) := by
            exact_mod_cast hc
          rwa [Nat.cast_sub (by omega), Nat.cast_one, hBr] at this
        calc ((S (b ^ n) ((b ^ n) ^ 3) w).card : ℝ) * (1 / ((b:ℝ)^n)^((b ^ n) ^ 3))
            ≤ ((b:ℝ)^n - 1)^((b ^ n) ^ 3) * (1 / ((b:ℝ)^n)^((b ^ n) ^ 3)) :=
              mul_le_mul_of_nonneg_right hc' (by positivity)
          _ = (1 - 1/((b:ℝ)^n))^((b ^ n) ^ 3) := by
              rw [one_sub_div hbr.ne', div_pow]; ring

lemma key_real (b n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    ((b:ℝ)^n) * (1 - 1/((b:ℝ)^n))^((b^n)^3) ≤ (1/2:ℝ)^(b+n+3) := by
  have hB4 : 4 ≤ b^n := by
    calc 4 = 2^2 := by norm_num
      _ ≤ b^2 := Nat.pow_le_pow_left hb 2
      _ ≤ b^n := Nat.pow_le_pow_right (by omega) hn
  have hbB : b ≤ b^n := Nat.le_self_pow (by omega) b
  have hnB : n ≤ b^n := le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb n))
  have hBlt : b^n < 2^(b^n) := Nat.lt_two_pow_self
  have hBr : ((b:ℝ)^n) = ((b^n : ℕ) : ℝ) := by push_cast; ring
  rw [hBr]
  generalize b^n = B at hB4 hbB hnB hBlt
  have hBpos : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hx : 0 ≤ 1 - 1/(B:ℝ) := by
    rw [sub_nonneg, div_le_one hBpos]; exact_mod_cast (by omega : 1 ≤ B)
  have h1 : (1 - 1/(B:ℝ))^B ≤ 1/2 := by
    calc (1 - 1/(B:ℝ))^B ≤ (Real.exp (-(1/(B:ℝ))))^B := by
          apply pow_le_pow_left₀ hx
          have := Real.add_one_le_exp (-(1/(B:ℝ))); linarith
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 1/2 := by
          have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [Real.exp_neg]
          calc (Real.exp 1)⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
            _ = 1/2 := by norm_num
  have h2 : (1 - 1/(B:ℝ))^(B^3) ≤ (1/2)^(B^2) := by
    rw [show B^3 = B * B^2 by ring, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hx _) h1 _
  have h3 : B * 2^(b+n+3) ≤ 2^(B^2) := by
    calc B * 2^(b+n+3) ≤ 2^B * 2^(b+n+3) := Nat.mul_le_mul_right _ hBlt.le
      _ = 2^(B + (b+n+3)) := (pow_add _ _ _).symm
      _ ≤ 2^(B^2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h3' : (B:ℝ) * 2^(b+n+3) ≤ 2^(B^2) := by exact_mod_cast h3
  calc (B:ℝ) * (1 - 1/(B:ℝ))^(B^3) ≤ (B:ℝ) * (1/2)^(B^2) :=
        mul_le_mul_of_nonneg_left h2 hBpos.le
    _ ≤ (1/2:ℝ)^(b+n+3) := by
        rw [one_div_pow, one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul]
        exact h3'


lemma floor_bound (b n : ℕ) (hb : 2 ≤ b) :
    n * (b ^ n) ^ 3 ≤ ⌊(b : ℝ) ^ ((4:ℝ) * n)⌋₊ := by
  have h : (b : ℝ) ^ ((4:ℝ) * n) = ((b ^ (4 * n) : ℕ) : ℝ) := by
    rw [show ((4:ℝ) * n) = ((4 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast; ring
  rw [h, Nat.floor_natCast]
  have hnB : n ≤ b^n := le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb n))
  calc n * (b ^ n) ^ 3 ≤ b ^ n * (b ^ n) ^ 3 := Nat.mul_le_mul_right _ hnB
    _ = b ^ (4 * n) := by ring

lemma mem_Bad (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (b n w : ℕ) (hb : 2 ≤ b)
    (h : ∀ j : ℕ, j + n ≤ ⌊(b : ℝ) ^ ((4:ℝ) * n)⌋₊ → block b n j x ≠ w) :
    x ∈ Bad b n w := by
  have hbr : (0:ℝ) < (b:ℝ)^n := by positivity
  set m := (b ^ n) ^ 3 with hm
  set P : ℝ := ((b:ℝ)^n)^m with hP
  have hPpos : 0 < P := by positivity
  set M := ⌊P * x⌋₊ with hM
  unfold Bad
  rw [← hm]
  simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop]
  refine ⟨M, ?_, ?_, ?_⟩
  · simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : M < ((b ^ n) ^ m : ℕ) := by
        rw [hM, Nat.floor_lt (by positivity)]
        push_cast
        rw [← hP]
        nlinarith
      exact this
    · intro i hi
      have hj := h (n * (m - 1 - i)) (by
        have := floor_bound b n hb
        calc n * (m - 1 - i) + n = n * (m - i) := by
              rw [← Nat.mul_succ]; congr 1; omega
          _ ≤ n * m := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := this)
      unfold block at hj
      rw [Int.fract_eq_self.2 ⟨hx0, hx1⟩] at hj
      have he : (b:ℝ) ^ (n * (m - 1 - i) + n) * x = P * x / ((b ^ n) ^ i : ℕ) := by
        have hmi : m = (m - 1 - i + 1) + i := by omega
        rw [hP]; push_cast
        rw [eq_div_iff (by positivity)]
        conv_rhs => rw [hmi]
        generalize m - 1 - i = k
        ring
      rw [he, Nat.floor_div_natCast, ← hM] at hj
      exact hj
  · rw [div_le_iff₀ hPpos, mul_comm]
    exact Nat.floor_le (by positivity)
  · rw [lt_div_iff₀ hPpos, mul_comm]
    exact Nat.lt_floor_add_one _


lemma exists_cover : ∃ x : ℝ, covers x 4 := by
  by_contra hcon
  push_neg at hcon
  let T : ℕ → ℕ → Set ℝ := fun b n =>
    if 2 ≤ b ∧ 2 ≤ n then ⋃ w ∈ Finset.range (b ^ n), Bad b n w else ∅
  have hsub : Set.Ico (0:ℝ) 1 ⊆ ⋃ b, ⋃ n, T b n := by
    intro x hx
    have hc := hcon x
    unfold covers at hc
    push_neg at hc
    obtain ⟨b, hb, n, hn, w, hw, hj⟩ := hc
    simp only [Set.mem_iUnion]
    refine ⟨b, n, ?_⟩
    simp only [T, if_pos (And.intro hb hn), Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨w, hw, mem_Bad x hx.1 hx.2 b n w hb hj⟩
  have hT : ∀ b n, volume (T b n) ≤ (2⁻¹ : ENNReal) ^ (b + n + 3) := by
    intro b n
    by_cases h : 2 ≤ b ∧ 2 ≤ n
    · simp only [T, if_pos h]
      calc volume (⋃ w ∈ Finset.range (b ^ n), Bad b n w)
          ≤ ∑ w ∈ Finset.range (b ^ n), volume (Bad b n w) := measure_biUnion_finset_le _ _
        _ ≤ ∑ w ∈ Finset.range (b ^ n), ENNReal.ofReal ((1 - 1 / ((b:ℝ)^n)) ^ ((b ^ n) ^ 3)) :=
            Finset.sum_le_sum (fun w hw => vol_Bad b n w h.1 (Finset.mem_range.1 hw))
        _ = ENNReal.ofReal ((b:ℝ)^n * (1 - 1 / ((b:ℝ)^n)) ^ ((b ^ n) ^ 3)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [← ENNReal.ofReal_natCast]
            push_cast
            rfl
        _ ≤ ENNReal.ofReal ((1/2:ℝ) ^ (b + n + 3)) := ENNReal.ofReal_le_ofReal (key_real b n h.1 h.2)
        _ = (2⁻¹ : ENNReal) ^ (b + n + 3) := by
            rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
    · simp only [T, if_neg h, measure_empty]
      exact bot_le
  have hsum : ∑' b : ℕ, ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (b + n + 3) = 2⁻¹ := by
    have : ∀ b n : ℕ, (2⁻¹ : ENNReal) ^ (b + n + 3) = (2⁻¹ ^ 3 * 2⁻¹ ^ b) * 2⁻¹ ^ n := by
      intro b n; ring
    simp only [this, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv]
    have h2 : (2⁻¹ : ENNReal) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc (2⁻¹ : ENNReal) ^ 3 * 2 * 2 = 2⁻¹ * (2⁻¹ * 2) * (2⁻¹ * 2) := by ring
      _ = 2⁻¹ := by rw [h2]; ring
  have h1 : volume (Set.Ico (0:ℝ) 1) ≤ 2⁻¹ := calc
    _ ≤ volume (⋃ b, ⋃ n, T b n) := measure_mono hsub
    _ ≤ ∑' b, volume (⋃ n, T b n) := measure_iUnion_le _
    _ ≤ ∑' b, ∑' n, volume (T b n) := ENNReal.tsum_le_tsum (fun b => measure_iUnion_le _)
    _ ≤ ∑' b : ℕ, ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (b + n + 3) :=
        ENNReal.tsum_le_tsum (fun b => ENNReal.tsum_le_tsum (fun n => hT b n))
    _ = 2⁻¹ := hsum
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h1
  have : (2⁻¹ : ENNReal) < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  exact absurd (lt_of_le_of_lt h1 this) (lt_irrefl _)

lemma covers_mono {x a a' : ℝ} (h : covers x a) (haa : a ≤ a') : covers x a' := by
  intro b hb n hn w hw
  obtain ⟨j, hj, hbl⟩ := h b hb n hn w hw
  refine ⟨j, hj.trans (Nat.floor_mono ?_), hbl⟩
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (by omega : 1 ≤ b)
  · exact mul_le_mul_of_nonneg_right haa (Nat.cast_nonneg n)

lemma one_le_of_covers {x a : ℝ} (h : covers x a) : 1 ≤ a := by
  by_contra hlt
  push_neg at hlt
  have hL : ⌊((2:ℕ) : ℝ) ^ (a * ((2:ℕ):ℝ))⌋₊ < 4 := by
    rw [Nat.floor_lt (by positivity)]
    have : ((2:ℕ) : ℝ) ^ (a * ((2:ℕ):ℝ)) < ((2:ℕ) : ℝ) ^ ((2:ℝ)) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      push_cast; linarith
    have h4 : ((2:ℕ) : ℝ) ^ ((2:ℝ)) = 4 := by norm_num
    rw [h4] at this
    exact_mod_cast this
  obtain ⟨j0, h0, e0⟩ := h 2 le_rfl 2 le_rfl 0 (by norm_num)
  obtain ⟨j1, h1, e1⟩ := h 2 le_rfl 2 le_rfl 1 (by norm_num)
  obtain ⟨j2, h2, e2⟩ := h 2 le_rfl 2 le_rfl 2 (by norm_num)
  have : j0 ≤ 1 := by omega
  have : j1 ≤ 1 := by omega
  have : j2 ≤ 1 := by omega
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> omega

end W296

theorem OMA.solution : type_of% @OMA.S_mo_501755.main := by
  obtain ⟨x4, hx4⟩ := W296.exists_cover
  set A := {a : ℝ | ∃ x, covers x a} with hAdef
  have hA4 : (4:ℝ) ∈ A := ⟨x4, hx4⟩
  have hAlb : ∀ a ∈ A, 1 ≤ a := fun a ⟨x, hx⟩ => W296.one_le_of_covers hx
  have hbdd : BddBelow A := ⟨1, hAlb⟩
  have hne : ∀ d : ℕ, 0 < d →
      (4 * d) ∈ {k : ℕ | 0 < k ∧ ∃ x : ℝ, covers x ((k : ℝ) / d)} := by
    intro d hd
    refine ⟨by omega, x4, ?_⟩
    have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have : (((4 * d : ℕ)) : ℝ) / d = 4 := by push_cast; field_simp
    rw [this]; exact hx4
  have hmem : ∀ d : ℕ, 0 < d →
      minimumIndex d ∈ {k : ℕ | 0 < k ∧ ∃ x : ℝ, covers x ((k : ℝ) / d)} :=
    fun d hd => Nat.sInf_mem ⟨_, hne d hd⟩
  have hlo : ∀ d : ℕ, 0 < d → sInf A ≤ (minimumIndex d : ℝ) / d :=
    fun d hd => csInf_le hbdd (hmem d hd).2
  have hup : ∀ d : ℕ, 0 < d → (minimumIndex d : ℝ) / d ≤ sInf A + 1 / d := by
    intro d hd
    have hdr : (0:ℝ) < d := by exact_mod_cast hd
    have hk := (hmem d hd).1
    by_contra hc
    push_neg at hc
    have hlt' : sInf A < ((minimumIndex d - 1 : ℕ) : ℝ) / d := by
      rw [Nat.cast_sub (by omega), sub_div]
      push_cast
      linarith
    obtain ⟨a, haA, hlt⟩ := exists_lt_of_csInf_lt ⟨4, hA4⟩ hlt'
    obtain ⟨x, hx⟩ := haA
    have ha1 := hAlb a ⟨x, hx⟩
    have hpos : (0:ℝ) < ((minimumIndex d - 1 : ℕ) : ℝ) := by
      by_contra h0
      push_neg at h0
      have := div_nonpos_of_nonpos_of_nonneg h0 hdr.le
      linarith
    have hm1 : minimumIndex d - 1 ∈ {k : ℕ | 0 < k ∧ ∃ x : ℝ, covers x ((k : ℝ) / d)} :=
      ⟨by exact_mod_cast hpos, x, W296.covers_mono hx hlt.le⟩
    have := Nat.sInf_le hm1
    change minimumIndex d ≤ _ at this
    omega
  refine ⟨fun d hd => (hmem d hd).1, sInf A, le_csInf ⟨4, hA4⟩ hAlb, csInf_le hbdd hA4, ?_⟩
  have hlim : Filter.Tendsto (fun d : ℕ => sInf A + 1 / (d : ℝ)) Filter.atTop (nhds (sInf A)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (sInf A)
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd using hlo d hd
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd using hup d hd

