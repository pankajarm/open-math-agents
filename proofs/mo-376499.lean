import OMAStatements.S_mo_376499

namespace OMA.S_mo_376499_Proof

open OMA.S_mo_376499 Real

section Helpers

private def bitSign (s k : Nat) : Real :=
  if (s / 2 ^ k) % 2 = 0 then 1 else -1

private lemma bitSign_sq (s k : Nat) : (bitSign s k) ^ 2 = 1 := by
  unfold bitSign
  split_ifs <;> norm_num

private lemma bitSign_mul_self (s k : Nat) : bitSign s k * bitSign s k = 1 := by
  unfold bitSign
  split_ifs <;> norm_num

private lemma bitSign_eq_of_mul_pos {s₁ s₂ k : Nat} {a b : Real}
    (ha : 0 < a) (hb : 0 < b) (h : bitSign s₁ k * a = bitSign s₂ k * b) :
    (s₁ / 2 ^ k) % 2 = (s₂ / 2 ^ k) % 2 := by
  unfold bitSign at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exfalso; linarith
  · exfalso; linarith
  · have h1' : (s₁ / 2 ^ k) % 2 = 1 := by omega
    have h2' : (s₂ / 2 ^ k) % 2 = 1 := by omega
    rw [h1', h2']

private lemma eq_of_bit_eq {d : Nat} {s₁ s₂ : Fin (2 ^ d)}
    (h : ∀ k < d, (s₁.1 / 2 ^ k) % 2 = (s₂.1 / 2 ^ k) % 2) : s₁ = s₂ := by
  apply Fin.ext
  have hgen : ∀ (d a b : Nat), a < 2 ^ d → b < 2 ^ d →
      (∀ k < d, (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2) → a = b := by
    intro d
    induction d with
    | zero => intro a b ha hb _; omega
    | succ d ih =>
      intro a b ha hb hbit
      have h0 := hbit 0 (Nat.zero_lt_succ d)
      simp only [pow_zero, Nat.div_one] at h0
      have hdiv : a / 2 = b / 2 := by
        apply ih
        · have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        · have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        · intro k hk
          have hk' := hbit (k + 1) (Nat.succ_lt_succ hk)
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk'
          exact hk'
      omega
  exact hgen d s₁.1 s₂.1 s₁.2 s₂.2 h

private lemma exists_sign_code (d : Nat) (f : Fin d → Bool) :
    ∃ s : Fin (2 ^ d), ∀ k (hk : k < d), ((s.1 / 2 ^ k) % 2 = 0) ↔ f ⟨k, hk⟩ = false := by
  induction d with
  | zero =>
    exact ⟨⟨0, by simp⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ d ih =>
    obtain ⟨s₀, hs₀⟩ := ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    let b0 : Nat := if f 0 = false then 0 else 1
    have hb : b0 ≤ 1 := by dsimp [b0]; cases f 0 <;> simp
    have hlt : 2 * s₀.1 + b0 < 2 ^ (d + 1) := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    refine ⟨⟨2 * s₀.1 + b0, hlt⟩, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      change (2 * s₀.1 + b0) % 2 = 0 ↔ f 0 = false
      dsimp [b0]
      cases f 0 <;> simp
    | succ k' =>
      have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
      have hdiv : (2 * s₀.1 + b0) / 2 = s₀.1 := by omega
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      exact hs₀ k' (Nat.lt_of_succ_lt_succ hk)

/-- Rotate coordinates `(0, 1)` by angle `θ` and flip signs of coordinates `i ≥ 2` according to `s`. -/
private noncomputable def rotFlipVec {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : Fin (n + 1) → Real) : Fin (n + 1) → Real :=
  fun i =>
    if i.1 = 0 then Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩
    else if i.1 = 1 then Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩
    else bitSign s (i.1 - 2) * x i

private lemma rotFlipVec_dot {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x y : Fin (n + 1) → Real) :
    (Finset.univ.sum fun i => rotFlipVec hn θ s x i * rotFlipVec hn θ s y i) =
      Finset.univ.sum fun i => x i * y i := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hsplit : ∀ f : Fin (n + 1) → Real,
      (Finset.univ.sum f) = f i0 + f i1 +
        ((Finset.univ.erase i0).erase i1).sum f := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase _ _ h1mem, add_assoc]
  rw [hsplit, hsplit]
  have h01_eq : rotFlipVec hn θ s x i0 * rotFlipVec hn θ s y i0 +
      rotFlipVec hn θ s x i1 * rotFlipVec hn θ s y i1 = x i0 * y i0 + x i1 * y i1 := by
    simp only [rotFlipVec, i0, i1, ↓reduceIte, Nat.one_ne_zero]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination (x ⟨0, by omega⟩ * y ⟨0, by omega⟩ + x ⟨1, by omega⟩ * y ⟨1, by omega⟩) * hcs
  have hrest : ((Finset.univ.erase i0).erase i1).sum
        (fun i => rotFlipVec hn θ s x i * rotFlipVec hn θ s y i) =
      ((Finset.univ.erase i0).erase i1).sum (fun i => x i * y i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hne1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
    simp only [rotFlipVec, hne0, hne1, ↓reduceIte]
    calc
      bitSign s (i.1 - 2) * x i * (bitSign s (i.1 - 2) * y i)
          = (bitSign s (i.1 - 2) * bitSign s (i.1 - 2)) * (x i * y i) := by ring
      _ = x i * y i := by rw [bitSign_mul_self, one_mul]
  rw [h01_eq, hrest]

private noncomputable def rotFlip {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat)
    (x : SpherePoint n) : SpherePoint n :=
  ⟨rotFlipVec hn θ s x.1, by
    have hdot := rotFlipVec_dot hn θ s x.1 x.1
    simp only [sq]
    rw [hdot]
    simpa [sq] using x.2⟩

private lemma rotFlip_comp_neg {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat) (x : SpherePoint n) :
    rotFlip hn (-θ) s (rotFlip hn θ s x) = x := by
  apply Subtype.ext
  ext i
  change rotFlipVec hn (-θ) s (rotFlipVec hn θ s x.1) i = x.1 i
  by_cases h0 : i.1 = 0
  · simp only [rotFlipVec, h0, ↓reduceIte, Nat.one_ne_zero, Real.cos_neg, Real.sin_neg]
    have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination x.1 ⟨0, by omega⟩ * hcs
  · by_cases h1 : i.1 = 1
    · simp only [rotFlipVec, h0, h1, ↓reduceIte, Nat.one_ne_zero, Real.cos_neg, Real.sin_neg]
      have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi]
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination x.1 ⟨1, by omega⟩ * hcs
    · simp only [rotFlipVec, h0, h1, ↓reduceIte]
      rw [← mul_assoc, bitSign_mul_self, one_mul]

private lemma isSphereIsometry_rotFlip {n : Nat} (hn : 1 ≤ n) (θ : Real) (s : Nat) :
    IsSphereIsometry n (rotFlip hn θ s) := by
  refine ⟨?_, fun x y => rotFlipVec_dot hn θ s x.1 y.1⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨rotFlip hn (-θ) s, ?_, ?_⟩
  · intro x; exact rotFlip_comp_neg hn θ s x
  · intro x; simpa using rotFlip_comp_neg hn (-θ) s x

/-- Angle of a nonzero 2D point `(a, b)` in `[0, 2π)` satisfying `a = r cos φ` and `b = r sin φ`. -/
private lemma exists_polar_angle (a b : Real) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ r φ : Real, 0 < r ∧ 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      a = r * Real.cos φ ∧ b = r * Real.sin φ := by
  let r : Real := Real.sqrt (a ^ 2 + b ^ 2)
  have hr2 : 0 < a ^ 2 + b ^ 2 := by
    rcases h with ha | hb
    · positivity
    · positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hr2
  have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (le_of_lt hr2), div_self (ne_of_gt hr2)]
  have ha_le : -1 ≤ a / r ∧ a / r ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (b / r)]
  have hivt : a / r ∈ Set.Icc (Real.cos Real.pi) (Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero]
    exact ha_le
  obtain ⟨ψ, ⟨hψ0, hψπ⟩, hcosψ⟩ :=
    intermediate_value_Icc' (le_of_lt Real.pi_pos) Real.continuous_cos.continuousOn hivt
  have hsinψ_sq : Real.sin ψ ^ 2 = (b / r) ^ 2 := by
    have := Real.cos_sq_add_sin_sq ψ
    rw [hcosψ] at this
    linarith
  have hsinψ_nn : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi hψ0 hψπ
  by_cases hb : 0 ≤ b
  · refine ⟨r, ψ, hr, hψ0, by linarith [Real.pi_pos], ?_, ?_⟩
    · rw [hcosψ]; field_simp [ne_of_gt hr]
    · have hbr : 0 ≤ b / r := div_nonneg hb (le_of_lt hr)
      have hsinψ : Real.sin ψ = b / r := by
        nlinarith [sq_nonneg (Real.sin ψ - b / r)]
      rw [hsinψ]; field_simp [ne_of_gt hr]
  · push_neg at hb
    have hψ_pos : 0 < ψ := by
      by_contra hle
      have hψ0' : ψ = 0 := le_antisymm (not_lt.mp hle) hψ0
      rw [hψ0', Real.sin_zero] at hsinψ_sq
      have hbr : b / r < 0 := div_neg_of_neg_of_pos hb hr
      nlinarith
    refine ⟨r, 2 * Real.pi - ψ, hr, by linarith, by linarith, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcosψ]; field_simp [ne_of_gt hr]
    · rw [Real.sin_two_pi_sub]
      have hbr : b / r < 0 := div_neg_of_neg_of_pos hb hr
      have hsinψ : Real.sin ψ = -(b / r) := by
        nlinarith [sq_nonneg (Real.sin ψ + b / r)]
      rw [hsinψ]; field_simp [ne_of_gt hr]

set_option maxHeartbeats 800000 in
private lemma part1 (n m : Nat) (hn : 1 ≤ n) (hm : 5 ≤ m) :
    HasIsometricTiling n (2 ^ (n - 1) * m) := by
  let α : Real := 2 * Real.pi / (m : Real)
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast (show 0 < m by omega)
  have hα_pos : 0 < α := div_pos (by linarith [Real.pi_pos]) hm_pos
  have hα_lt : α < Real.pi / 2 := by
    have hm5 : (5 : Real) ≤ (m : Real) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : Real) < 2)]
    nlinarith
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let T : SpherePoint n → Prop := fun x =>
    RightAngledSimplex n x ∧ x.1 i1 * Real.cos α ≤ x.1 i0 * Real.sin α
  let T_int : SpherePoint n → Prop := fun x =>
    (∀ i : Fin (n + 1), 0 < x.1 i) ∧ x.1 i1 * Real.cos α < x.1 i0 * Real.sin α
  let e : Fin (2 ^ (n - 1) * m) ≃ Fin (2 ^ (n - 1)) × Fin m := finProdFinEquiv.symm
  let g : Fin (2 ^ (n - 1) * m) → SpherePoint n → SpherePoint n := fun k =>
    rotFlip hn ((e k).2.1 * α) (e k).1.1
  refine ⟨T, T_int, g, ?_, ?_, ?_, ?_⟩
  · -- IsStrictSubSimplexTile
    refine ⟨?_, ?_, fun x hx => hx.1, ?_⟩
    · intro x hx
      exact ⟨fun i => le_of_lt (hx.1 i), le_of_lt hx.2⟩
    · -- Nonempty T_int
      let v : Fin (n + 1) → Real := fun i =>
        if i.1 = 0 then Real.cos (α / 2)
        else if i.1 = 1 then Real.sin (α / 2)
        else 1
      have hcos2 : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsin2 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hv_pos : ∀ i : Fin (n + 1), 0 < v i := fun i => by
        dsimp [v]; split_ifs <;> linarith
      have hsum_pos : 0 < Finset.univ.sum (fun i : Fin (n + 1) => (v i) ^ 2) := by
        apply Finset.sum_pos
        · intro i _; exact sq_pos_of_pos (hv_pos i)
        · exact ⟨i0, Finset.mem_univ i0⟩
      let r : Real := Real.sqrt (Finset.univ.sum (fun i : Fin (n + 1) => (v i) ^ 2))
      have hr : 0 < r := Real.sqrt_pos.mpr hsum_pos
      let x₀ : SpherePoint n := ⟨fun i => v i / r, by
        have h1 : (Finset.univ.sum fun i : Fin (n + 1) => (v i / r) ^ 2) =
            (Finset.univ.sum fun i : Fin (n + 1) => v i ^ 2) * (r ^ 2)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_pow, div_eq_mul_inv]
        rw [h1, Real.sq_sqrt (le_of_lt hsum_pos), mul_inv_cancel₀ (ne_of_gt hsum_pos)]⟩
      refine ⟨x₀, fun i => div_pos (hv_pos i) hr, ?_⟩
      change v i1 / r * Real.cos α < v i0 / r * Real.sin α
      simp only [v, i0, i1, ↓reduceIte, Nat.one_ne_zero]
      have hdiff : Real.sin (α / 2) * Real.cos α - Real.cos (α / 2) * Real.sin α =
          -Real.sin (α / 2) := by
        have := Real.sin_sub (α / 2) α
        have h1 : α / 2 - α = -(α / 2) := by ring
        rw [h1, Real.sin_neg] at this
        linarith
      have hlt : Real.sin (α / 2) * Real.cos α < Real.cos (α / 2) * Real.sin α := by linarith
      have hdiv := div_lt_div_of_pos_right hlt hr
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact hdiv
    · -- Strictly inside RightAngledSimplex: e_1 ∈ RightAngledSimplex ∧ ¬ T e_1
      let e1 : SpherePoint n := ⟨fun i => if i = i1 then 1 else 0, by
        rw [Finset.sum_eq_single i1]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i1) h⟩
      refine ⟨e1, fun i => by dsimp [e1]; split_ifs <;> norm_num, ?_⟩
      intro hT
      have h1 := hT.2
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      simp only [e1, ↓reduceIte, h01, one_mul, zero_mul] at h1
      linarith
  · -- IsSphereIsometry
    intro k
    exact isSphereIsometry_rotFlip hn _ _
  · -- Covering
    intro x
    obtain ⟨s, hs⟩ := exists_sign_code (n - 1) (fun j => decide (x.1 ⟨j.1 + 2, by omega⟩ < 0))
    by_cases h01 : x.1 i0 = 0 ∧ x.1 i1 = 0
    · let k : Fin (2 ^ (n - 1) * m) := e.symm (s, ⟨0, by omega⟩)
      let y : SpherePoint n := rotFlip hn (-((e k).2.1 * α)) (e k).1.1 x
      refine ⟨k, y, ?_, ?_⟩
      · have hy : T y := by
          have hk : e k = (s, ⟨0, by omega⟩) := e.apply_symm_apply _
          refine ⟨fun i => ?_, ?_⟩
          · change rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i ≥ 0
            rw [hk]
            dsimp only [rotFlipVec]
            have hx0' : x.1 ⟨0, by omega⟩ = 0 := h01.1
            have hx1' : x.1 ⟨1, by omega⟩ = 0 := h01.2
            by_cases hi0 : i.1 = 0
            · simp only [hi0, ↓reduceIte, hx0', hx1']; norm_num
            · by_cases hi1 : i.1 = 1
              · simp only [hi0, hi1, ↓reduceIte, hx0', hx1']; norm_num
              · simp only [hi0, hi1, ↓reduceIte]
                have hlt : i.1 - 2 < n - 1 := by omega
                have hidx : (⟨i.1 - 2 + 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
                have hbit := hs (i.1 - 2) hlt
                rw [hidx] at hbit
                unfold bitSign
                split_ifs with h0
                · have hge : ¬ x.1 i < 0 := by
                    have := hbit.mp h0
                    simpa using this
                  linarith
                · have hneg : x.1 i < 0 := by
                    have : decide (x.1 i < 0) ≠ false := fun hf => h0 (hbit.mpr hf)
                    simpa using this
                  linarith
          · change rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i1 * Real.cos α ≤
              rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i0 * Real.sin α
            have hx0' : x.1 0 = 0 := h01.1
            have hx1' : x.1 ⟨1, by omega⟩ = 0 := h01.2
            simp [rotFlipVec, i0, i1, hx0', hx1']
        exact hy
      · dsimp only [g, y]
        simpa using rotFlip_comp_neg hn (-((e k).2.1 * α)) (e k).1.1 x
    · have hne : x.1 i0 ≠ 0 ∨ x.1 i1 ≠ 0 := by tauto
      obtain ⟨r, φ, hr, hφ0, hφ2π, hx0, hx1⟩ := exists_polar_angle (x.1 i0) (x.1 i1) hne
      let jNat : Nat := Nat.floor (φ / α)
      have hj_lt : jNat < m := by
        have h1 : φ / α < (m : Real) := by
          rw [div_lt_iff₀ hα_pos]
          have hma : (m : Real) * α = 2 * Real.pi := by
            dsimp [α]; field_simp [ne_of_gt hm_pos]
          linarith
        exact (Nat.floor_lt (div_nonneg hφ0 (le_of_lt hα_pos))).mpr h1
      let j : Fin m := ⟨jNat, hj_lt⟩
      let k : Fin (2 ^ (n - 1) * m) := e.symm (s, j)
      let y : SpherePoint n := rotFlip hn (-((e k).2.1 * α)) (e k).1.1 x
      have hk : e k = (s, j) := e.apply_symm_apply _
      have hδ0 : 0 ≤ φ - (j.1 : Real) * α := by
        have hle : (jNat : Real) ≤ φ / α := Nat.floor_le (div_nonneg hφ0 (le_of_lt hα_pos))
        have := (le_div_iff₀ hα_pos).mp hle
        linarith
      have hδ1 : φ - (j.1 : Real) * α ≤ α := by
        have hlt : φ / α < (jNat : Real) + 1 := Nat.lt_floor_add_one (φ / α)
        have := (div_lt_iff₀ hα_pos).mp hlt
        linarith
      have hy0 : y.1 i0 = r * Real.cos (φ - (j.1 : Real) * α) := by
        change rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i0 = _
        rw [hk]
        simp only [rotFlipVec, i0, ↓reduceIte, Real.cos_neg, Real.sin_neg]
        change Real.cos ((j.1 : Real) * α) * x.1 i0 - -(Real.sin ((j.1 : Real) * α)) * x.1 i1 = _
        rw [hx0, hx1, Real.cos_sub]
        ring
      have hy1 : y.1 i1 = r * Real.sin (φ - (j.1 : Real) * α) := by
        change rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i1 = _
        rw [hk]
        simp only [rotFlipVec, i1, ↓reduceIte, Nat.one_ne_zero, Real.cos_neg, Real.sin_neg]
        change -(Real.sin ((j.1 : Real) * α)) * x.1 i0 + Real.cos ((j.1 : Real) * α) * x.1 i1 = _
        rw [hx0, hx1, Real.sin_sub]
        ring
      refine ⟨k, y, ?_, ?_⟩
      · refine ⟨fun i => ?_, ?_⟩
        · by_cases hi0 : i.1 = 0
          · have hi : i = i0 := Fin.ext hi0
            rw [hi, hy0]
            exact mul_nonneg (le_of_lt hr)
              (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
          · by_cases hi1 : i.1 = 1
            · have hi : i = i1 := Fin.ext hi1
              rw [hi, hy1]
              exact mul_nonneg (le_of_lt hr)
                (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]))
            · change rotFlipVec hn (-((e k).2.1 * α)) (e k).1.1 x.1 i ≥ 0
              rw [hk]
              simp only [rotFlipVec, hi0, hi1, ↓reduceIte]
              have hlt : i.1 - 2 < n - 1 := by omega
              have hidx : (⟨i.1 - 2 + 2, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
              have hbit := hs (i.1 - 2) hlt
              rw [hidx] at hbit
              unfold bitSign
              split_ifs with h0
              · have hge : ¬ x.1 i < 0 := by
                  have := hbit.mp h0
                  simpa using this
                linarith
              · have hneg : x.1 i < 0 := by
                  have : decide (x.1 i < 0) ≠ false := fun hf => h0 (hbit.mpr hf)
                  simpa using this
                linarith
        · rw [hy0, hy1]
          have hsub : Real.sin (φ - (j.1 : Real) * α) * Real.cos α -
              Real.cos (φ - (j.1 : Real) * α) * Real.sin α =
              Real.sin (φ - (j.1 : Real) * α - α) :=
            (Real.sin_sub (φ - (j.1 : Real) * α) α).symm
          have hsin_le : Real.sin (φ - (j.1 : Real) * α - α) ≤ 0 := by
            have h1 : Real.sin (α - (φ - (j.1 : Real) * α)) ≥ 0 :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
            have h2 : φ - (j.1 : Real) * α - α = -(α - (φ - (j.1 : Real) * α)) := by ring
            rw [h2, Real.sin_neg]
            linarith
          nlinarith
      · dsimp only [g, y]
        simpa using rotFlip_comp_neg hn (-((e k).2.1 * α)) (e k).1.1 x
  · -- Pairwise disjoint interiors
    intro k₁ k₂ hk y₁ y₂ hy₁ hy₂ hgy
    apply hk
    apply e.injective
    apply Prod.ext
    · apply eq_of_bit_eq
      intro b hb
      let idx : Fin (n + 1) := ⟨b + 2, by omega⟩
      have hidx := congrFun (congrArg Subtype.val hgy) idx
      have hne0 : idx.1 ≠ 0 := by dsimp [idx]; omega
      have hne1 : idx.1 ≠ 1 := by dsimp [idx]; omega
      simp only [g, rotFlip, rotFlipVec, hne0, hne1, ↓reduceIte] at hidx
      have hb' : idx.1 - 2 = b := by dsimp [idx]; omega
      rw [hb'] at hidx
      exact bitSign_eq_of_mul_pos (hy₁.1 idx) (hy₂.1 idx) hidx
    · -- Show (e k₁).2 = (e k₂).2
      -- Look at y₂ = rotFlip (θ₁ - θ₂) y₁ on coordinates (0, 1)
      let θ₁ : Real := (e k₁).2.1 * α
      let θ₂ : Real := (e k₂).2.1 * α
      have h0 := congrFun (congrArg Subtype.val hgy) i0
      have h1 := congrFun (congrArg Subtype.val hgy) i1
      simp only [g, rotFlip, rotFlipVec, i0, i1, ↓reduceIte, Nat.one_ne_zero] at h0 h1
      change Real.cos θ₁ * y₁.1 i0 - Real.sin θ₁ * y₁.1 i1 =
          Real.cos θ₂ * y₂.1 i0 - Real.sin θ₂ * y₂.1 i1 at h0
      change Real.sin θ₁ * y₁.1 i0 + Real.cos θ₁ * y₁.1 i1 =
          Real.sin θ₂ * y₂.1 i0 + Real.cos θ₂ * y₂.1 i1 at h1
      have hy2_0 : y₂.1 i0 = Real.cos (θ₁ - θ₂) * y₁.1 i0 - Real.sin (θ₁ - θ₂) * y₁.1 i1 := by
        have hc := Real.cos_sub θ₁ θ₂
        have hs := Real.sin_sub θ₁ θ₂
        have hcs2 := Real.cos_sq_add_sin_sq θ₂
        linear_combination -Real.cos θ₂ * h0 - Real.sin θ₂ * h1 - y₂.1 i0 * hcs2 -
          y₁.1 i0 * hc + y₁.1 i1 * hs
      have hy2_1 : y₂.1 i1 = Real.sin (θ₁ - θ₂) * y₁.1 i0 + Real.cos (θ₁ - θ₂) * y₁.1 i1 := by
        have hc := Real.cos_sub θ₁ θ₂
        have hs := Real.sin_sub θ₁ θ₂
        have hcs2 := Real.cos_sq_add_sin_sq θ₂
        linear_combination Real.sin θ₂ * h0 - Real.cos θ₂ * h1 - y₂.1 i1 * hcs2 -
          y₁.1 i0 * hs - y₁.1 i1 * hc
      -- If j₁ ≠ j₂, then |θ₁ - θ₂| ∈ [α, 2π - α], so either sin(θ₁ - θ₂) < 0 or
      -- sin(θ₁ - θ₂) ≥ sin α > 0 and cos(θ₁ - θ₂) ≤ cos α.
      -- Actually, even simpler: compute y₂.1 i1 * cos α - y₂.1 i0 * sin α!
      -- If α ≤ Δ ≤ π, then y₂.1 i1 * cos α - y₂.1 i0 * sin α = sin(Δ - α) * y₁.1 i0 + cos(Δ - α) * y₁.1 i1 > 0
      -- (wait: for Δ ∈ [α, π], Δ - α ∈ [0, π - α], so sin(Δ - α) ≥ 0, cos(Δ - α) could be negative if Δ - α > π/2;
      --  instead for Δ ∈ [α, 2π - α]:
      --  Case 1: Δ ∈ [α, π/2 + α]? Even simpler: use `exists_polar_angle` on y₁ and y₂!)
      obtain ⟨r₁, φ₁, hr₁, hφ1_0, hφ1_2π, hy1_0, hy1_1⟩ :=
        exists_polar_angle (y₁.1 i0) (y₁.1 i1) (Or.inl (ne_of_gt (hy₁.1 i0)))
      obtain ⟨r₂, φ₂, hr₂, hφ2_0, hφ2_2π, hy2_0', hy2_1'⟩ :=
        exists_polar_angle (y₂.1 i0) (y₂.1 i1) (Or.inl (ne_of_gt (hy₂.1 i0)))
      have hφ_bounds : ∀ (y : SpherePoint n) (r φ : Real),
          T_int y → 0 < r → 0 ≤ φ → φ < 2 * Real.pi →
          y.1 i0 = r * Real.cos φ → y.1 i1 = r * Real.sin φ →
          0 < φ ∧ φ < α := by
        intro y r φ hy hr h0 h2π hcos hsin
        have hcpos : 0 < Real.cos φ := by nlinarith [hy.1 i0]
        have hspos : 0 < Real.sin φ := by nlinarith [hy.1 i1]
        have hφ_pos : 0 < φ := by
          by_contra hle
          have : φ = 0 := le_antisymm (not_lt.mp hle) h0
          rw [this, Real.sin_zero] at hspos; linarith
        have hφ_lt_pi2 : φ < Real.pi / 2 := by
          by_contra hge
          push_neg at hge
          by_cases hle : φ ≤ Real.pi
          · have : Real.cos φ ≤ 0 :=
              Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
            linarith
          · push_neg at hle
            have h1 : 0 ≤ Real.sin (2 * Real.pi - φ) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
            rw [Real.sin_two_pi_sub] at h1
            linarith
        have hsin_neg : Real.sin (φ - α) < 0 := by
          have h2 := hy.2
          rw [hcos, hsin] at h2
          have hsub : Real.sin (φ - α) = Real.sin φ * Real.cos α - Real.cos φ * Real.sin α :=
            Real.sin_sub φ α
          nlinarith
        have hφ_lt_α : φ < α := by
          by_contra hge
          push_neg at hge
          have : 0 ≤ Real.sin (φ - α) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          linarith
        exact ⟨hφ_pos, hφ_lt_α⟩
      have h1b := hφ_bounds y₁ r₁ φ₁ hy₁ hr₁ hφ1_0 hφ1_2π hy1_0 hy1_1
      have h2b := hφ_bounds y₂ r₂ φ₂ hy₂ hr₂ hφ2_0 hφ2_2π hy2_0' hy2_1'
      -- Now r₁ = r₂ and cos(φ₁ + θ₁ - θ₂) = cos φ₂, sin(φ₁ + θ₁ - θ₂) = sin φ₂
      have hr_eq : r₁ = r₂ := by
        have hsq : r₁ ^ 2 = r₂ ^ 2 := by
          calc
            r₁ ^ 2 = y₁.1 i0 ^ 2 + y₁.1 i1 ^ 2 := by
              rw [hy1_0, hy1_1]
              linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq φ₁
            _ = y₂.1 i0 ^ 2 + y₂.1 i1 ^ 2 := by
              rw [hy2_0, hy2_1]
              linear_combination -(y₁.1 i0 ^ 2 + y₁.1 i1 ^ 2) * Real.cos_sq_add_sin_sq (θ₁ - θ₂)
            _ = r₂ ^ 2 := by
              rw [hy2_0', hy2_1']
              linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq φ₂
        nlinarith
      have hcos_eq : Real.cos (φ₁ + (θ₁ - θ₂)) = Real.cos φ₂ := by
        apply mul_left_cancel₀ (ne_of_gt hr₂)
        rw [Real.cos_add]
        have h := hy2_0.symm.trans hy2_0'
        rw [hy1_0, hy1_1, hr_eq] at h
        linear_combination h
      have hsin_eq : Real.sin (φ₁ + (θ₁ - θ₂)) = Real.sin φ₂ := by
        apply mul_left_cancel₀ (ne_of_gt hr₂)
        rw [Real.sin_add]
        have h := hy2_1.symm.trans hy2_1'
        rw [hy1_0, hy1_1, hr_eq] at h
        linear_combination h
      -- Therefore cos((φ₁ - φ₂) + (θ₁ - θ₂)) = 1
      have hcos1 : Real.cos ((φ₁ - φ₂) + (θ₁ - θ₂)) = 1 := by
        have h1 : (φ₁ - φ₂) + (θ₁ - θ₂) = (φ₁ + (θ₁ - θ₂)) - φ₂ := by ring
        rw [h1, Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      -- If j₁ ≠ j₂, then |(φ₁ - φ₂) + (θ₁ - θ₂)| ∈ (0, 2π), contradiction with cos = 1!
      by_contra hj_ne
      have hj_val : (e k₁).2.1 ≠ (e k₂).2.1 := fun h => hj_ne (Fin.ext h)
      have hma : (m : Real) * α = 2 * Real.pi := by
        dsimp [α]; field_simp [ne_of_gt hm_pos]
      have hdiff_ne : ∀ z : Real, (0 < z ∧ z < 2 * Real.pi) → Real.cos z ≠ 1 := by
        intro z ⟨hz0, hz2π⟩ hcz
        by_cases hle : z ≤ Real.pi
        · have h1 : Real.cos z < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hz0, hle⟩ hz0
          rw [Real.cos_zero] at h1; linarith
        · push_neg at hle
          have h1 : Real.cos (2 * Real.pi - z) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
              ⟨by linarith, by linarith⟩ (by linarith)
          rw [Real.cos_two_pi_sub, Real.cos_zero] at h1; linarith
      rcases Nat.lt_or_gt_of_ne hj_val with hlt | hgt
      · -- (e k₁).2.1 < (e k₂).2.1, so θ₂ - θ₁ ∈ [α, (m - 1) * α]
        have hge1 : (1 : Real) ≤ ((e k₂).2.1 : Real) - ((e k₁).2.1 : Real) := by
          have : (e k₁).2.1 + 1 ≤ (e k₂).2.1 := hlt
          have h' : ((e k₁).2.1 : Real) + 1 ≤ ((e k₂).2.1 : Real) := by exact_mod_cast this
          linarith
        have hle_m : ((e k₂).2.1 : Real) - ((e k₁).2.1 : Real) ≤ (m : Real) - 1 := by
          have h2 : (e k₂).2.1 + 1 ≤ m := (e k₂).2.2
          have h2' : ((e k₂).2.1 : Real) + 1 ≤ (m : Real) := by exact_mod_cast h2
          have h1' : (0 : Real) ≤ ((e k₁).2.1 : Real) := Nat.cast_nonneg _
          linarith
        have hz_pos : 0 < -((φ₁ - φ₂) + (θ₁ - θ₂)) := by
          dsimp [θ₁, θ₂]; nlinarith
        have hz_lt : -((φ₁ - φ₂) + (θ₁ - θ₂)) < 2 * Real.pi := by
          dsimp [θ₁, θ₂]; nlinarith
        have hcz : Real.cos (-((φ₁ - φ₂) + (θ₁ - θ₂))) = 1 := by
          rw [Real.cos_neg]; exact hcos1
        exact hdiff_ne _ ⟨hz_pos, hz_lt⟩ hcz
      · -- (e k₂).2.1 < (e k₁).2.1, so θ₁ - θ₂ ∈ [α, (m - 1) * α]
        have hge1 : (1 : Real) ≤ ((e k₁).2.1 : Real) - ((e k₂).2.1 : Real) := by
          have : (e k₂).2.1 + 1 ≤ (e k₁).2.1 := hgt
          have h' : ((e k₂).2.1 : Real) + 1 ≤ ((e k₁).2.1 : Real) := by exact_mod_cast this
          linarith
        have hle_m : ((e k₁).2.1 : Real) - ((e k₂).2.1 : Real) ≤ (m : Real) - 1 := by
          have h1 : (e k₁).2.1 + 1 ≤ m := (e k₁).2.2
          have h1' : ((e k₁).2.1 : Real) + 1 ≤ (m : Real) := by exact_mod_cast h1
          have h2' : (0 : Real) ≤ ((e k₂).2.1 : Real) := Nat.cast_nonneg _
          linarith
        have hz_pos : 0 < (φ₁ - φ₂) + (θ₁ - θ₂) := by
          dsimp [θ₁, θ₂]; nlinarith
        have hz_lt : (φ₁ - φ₂) + (θ₁ - θ₂) < 2 * Real.pi := by
          dsimp [θ₁, θ₂]; nlinarith
        exact hdiff_ne _ ⟨hz_pos, hz_lt⟩ hcos1

end Helpers

theorem main_proof : type_of% @OMA.S_mo_376499.main := by
  refine ⟨part1, fun m hm => part1 4 m (by omega) hm, ?_⟩
  intro n B hn
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (B + 1) 5)
  refine ⟨p, 2 ^ (n - 1) * p, hp_prime, ?_, dvd_mul_left p (2 ^ (n - 1)), ?_⟩
  · have : B + 1 ≤ p := le_trans (le_max_left _ _) hp_ge
    omega
  · exact part1 n p hn (le_trans (le_max_right _ _) hp_ge)

end OMA.S_mo_376499_Proof

theorem OMA.solution : type_of% @OMA.S_mo_376499.main :=
  OMA.S_mo_376499_Proof.main_proof
