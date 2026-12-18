import OMAStatements.S_mo_94090

namespace OMA.S_mo_94090

private theorem part1 :
    ∀ (g : ℕ), 2 ≤ g → ∀ (P : TrigonalProfile g),
      branchCount P = 2 * g + 4 - P.t ∧
      hurwitzDim P = 2 * g + 1 - P.t ∧
      P.t ≤ g + 2 := by
  intro g hg P
  have h := P.riemann_hurwitz
  simp only [hurwitzDim, branchCount]
  omega

private theorem part2 :
    moduliDim 4 = 9 ∧
      (∀ t : ℕ, t ≤ 6 →
        ∃ P : TrigonalProfile 4, P.t = t ∧ hurwitzDim P = 9 - t) ∧
      (∀ P : TrigonalProfile 4, 1 ≤ P.t →
        hurwitzDim P ≤ 8 ∧
        (hurwitzDim P = 8 ↔ P.s = 10 ∧ P.t = 1) ∧
        (P.s = 10 ∧ P.t = 1 → moduliDim 4 - hurwitzDim P = 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨12 - 2 * t, t, by omega⟩, rfl, ?_⟩
    simp only [hurwitzDim, branchCount]
    omega
  · intro P ht
    have h := P.riemann_hurwitz
    simp only [moduliDim, hurwitzDim, branchCount]
    omega

private lemma mem_eq_of_lt8 (S T : NumSemigroup8)
    (h1 : S.mem 1 = T.mem 1) (h2 : S.mem 2 = T.mem 2) (h3 : S.mem 3 = T.mem 3)
    (h4 : S.mem 4 = T.mem 4) (h5 : S.mem 5 = T.mem 5) (h6 : S.mem 6 = T.mem 6)
    (h7 : S.mem 7 = T.mem 7) : ∀ n, S.mem n = T.mem n := by
  intro n
  match n with
  | 0 => rw [S.zero_mem, T.zero_mem]
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | n + 8 => rw [S.conductor (n + 8) (by omega), T.conductor (n + 8) (by omega)]

private theorem part3 :
    (∀ S : NumSemigroup8, gapCount8 S = 4 →
      (h0ThreeP S = 2 ↔
        (∀ n, S.mem n = semigroup378.mem n) ∨
        (∀ n, S.mem n = semigroup35.mem n) ∨
        (∀ n, S.mem n = semigroup29.mem n))) ∧
      weierstrassWeight4 semigroup378 = 2 ∧
      weierstrassWeight4 semigroup35 = 4 ∧
      weierstrassWeight4 semigroup29 = 6 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro S hgap
  constructor
  · intro hh0
    have h0 : S.mem 0 = true := S.zero_mem
    have h1 : S.mem 1 = false := by
      cases hb1 : S.mem 1 with
      | false => rfl
      | true =>
        have h2 := S.add_mem 1 1 hb1 hb1
        have h3 := S.add_mem 2 1 h2 hb1
        simp [h0ThreeP, List.range_succ, h0, hb1, h2, h3] at hh0
    cases hb2 : S.mem 2 <;> cases hb3 : S.mem 3
    · simp [h0ThreeP, List.range_succ, h0, h1, hb2, hb3] at hh0
    · have h6 : S.mem 6 = true := S.add_mem 3 3 hb3 hb3
      cases hb4 : S.mem 4 <;> cases hb5 : S.mem 5 <;> cases hb7 : S.mem 7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, hb4, hb5, h6, hb7] at hgap
      · left; exact mem_eq_of_lt8 S semigroup378 h1 hb2 hb3 hb4 hb5 h6 hb7
      · right; left; exact mem_eq_of_lt8 S semigroup35 h1 hb2 hb3 hb4 hb5 h6 hb7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, hb4, hb5, h6, hb7] at hgap
      · have h7 := S.add_mem 4 3 hb4 hb3; rw [hb7] at h7; cases h7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, hb4, hb5, h6, hb7] at hgap
      · have h7 := S.add_mem 4 3 hb4 hb3; rw [hb7] at h7; cases h7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, hb4, hb5, h6, hb7] at hgap
    · have h4 : S.mem 4 = true := S.add_mem 2 2 hb2 hb2
      have h6 : S.mem 6 = true := S.add_mem 4 2 h4 hb2
      cases hb5 : S.mem 5 <;> cases hb7 : S.mem 7
      · right; right; exact mem_eq_of_lt8 S semigroup29 h1 hb2 hb3 h4 hb5 h6 hb7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, h4, hb5, h6, hb7] at hgap
      · have h7 := S.add_mem 5 2 hb5 hb2; rw [hb7] at h7; cases h7
      · simp [gapCount8, List.range_succ, h0, h1, hb2, hb3, h4, hb5, h6, hb7] at hgap
    · simp [h0ThreeP, List.range_succ, h0, h1, hb2, hb3] at hh0
  · intro h
    rcases h with h | h | h
    · have : h0ThreeP S = h0ThreeP semigroup378 := by
        unfold h0ThreeP; congr 1; funext n; exact h n
      rw [this]; rfl
    · have : h0ThreeP S = h0ThreeP semigroup35 := by
        unfold h0ThreeP; congr 1; funext n; exact h n
      rw [this]; rfl
    · have : h0ThreeP S = h0ThreeP semigroup29 := by
        unfold h0ThreeP; congr 1; funext n; exact h n
      rw [this]; rfl

private lemma two_eq_one_add_one {R : Type} [CommRing R] : (2 : R) = 1 + 1 := by
  rw [← Nat.cast_two, Nat.cast_succ, Nat.cast_one]

private lemma three_eq_one_add_one_add_one {R : Type} [CommRing R] : (3 : R) = 1 + 1 + 1 := by
  have h : (3 : ℕ) = 2 + 1 := rfl
  rw [← Nat.cast_ofNat (n := 3), h, Nat.cast_add, Nat.cast_two, Nat.cast_one, two_eq_one_add_one]

private lemma natCast_mul_ring {R : Type} [CommRing R] (m n : ℕ) :
    ((m * n : ℕ) : R) = (m : R) * (n : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_add, ih, Nat.cast_succ, mul_add, mul_one]

private lemma twentySeven_eq {R : Type} [CommRing R] : (27 : R) = (3 : R) * (3 : R) * (3 : R) := by
  have h : (27 : ℕ) = 3 * 3 * 3 := rfl
  rw [← Nat.cast_ofNat (n := 27), h, natCast_mul_ring, natCast_mul_ring, Nat.cast_ofNat]

private lemma add_lcomm {R : Type} [CommRing R] (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma mul_lcomm {R : Type} [CommRing R] (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma neg_add_ring {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel, add_assoc, add_lcomm b (-a), ← add_assoc, add_neg_cancel, zero_add,
      add_neg_cancel]

private lemma cube_sub {R : Type} [CommRing R] (x r : R) :
    (x - r) * (x - r) * (x - r) =
      x * x * x + (-(3 : R) * r) * (x * x) + ((3 : R) * (r * r)) * x + (-(r * r * r)) := by
  have h3 : ∀ a : R, (3 : R) * a = a + a + a := fun a => by
    rw [three_eq_one_add_one_add_one, add_mul, add_mul, one_mul]
  have h1 : x * r * x = r * (x * x) := by rw [mul_comm x r, mul_assoc]
  have h2 : x * x * r = r * (x * x) := by rw [mul_comm]
  have h4 : r * x * x = r * (x * x) := by rw [mul_assoc]
  have h5 : x * r * r = r * r * x := by rw [mul_assoc, mul_comm x (r * r)]
  have h6 : r * x * r = r * r * x := by rw [mul_comm r x, mul_assoc, mul_comm x (r * r)]
  simp only [sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_neg, h3]
  simp only [neg_add_ring, neg_neg, h1, h2, h4, h5, h6, add_assoc]
  congr 1
  rw [add_lcomm (r * r * x) (-(r * (x * x)))]

private lemma cancel_of_inv {R : Type} [CommRing R] {k invk a b : R}
    (hk : k * invk = 1) (h : k * a = k * b) : a = b := by
  have := congrArg (fun z => invk * z) h
  simpa only [← mul_assoc, mul_comm invk k, hk, one_mul] using this

private lemma sum_cancel {R : Type} [CommRing R] (a b c d : R) :
    (a + b + c + d) + (-a + b + -c + d) = (b + b) + (d + d) := by
  calc (a + b + c + d) + (-a + b + -c + d)
      = ((a + -a) + (c + -c)) + ((b + b) + (d + d)) := by
        simp only [add_assoc]
        rw [add_lcomm b c, add_lcomm b d, add_lcomm b (-a),
            add_lcomm c d, add_lcomm c (-a),
            add_lcomm d (-a), add_lcomm d c, add_lcomm d b, add_lcomm d b,
            add_lcomm d (-c), add_lcomm b (-c), add_lcomm b (-c)]
    _ = (b + b) + (d + d) := by simp

private theorem part4 :
    ∀ (R : Type) [CommRing R],
      (∃ inv2 : R, (2 : R) * inv2 = 1) →
      (∃ inv3 : R, (3 : R) * inv3 = 1) →
      ∀ (c₂ c₁ c₀ : R),
        (∃ r : R, ∀ x : R,
          x * x * x + c₂ * (x * x) + c₁ * x + c₀ = (x - r) * (x - r) * (x - r)) ↔
        (c₂ * c₂ = (3 : R) * c₁ ∧ c₂ * c₂ * c₂ = (27 : R) * c₀) := by
  intro R _ ⟨inv2, hinv2⟩ ⟨inv3, hinv3⟩ c₂ c₁ c₀
  have h2_eq : ∀ a : R, (2 : R) * a = a + a := fun a => by
    rw [two_eq_one_add_one, add_mul, one_mul]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := hr 0
    have h1 := hr 1
    have hm1 := hr (-1)
    rw [cube_sub] at h0 h1 hm1
    simp only [mul_zero, zero_add, add_zero, mul_one, neg_mul, mul_neg, neg_neg] at h0 h1 hm1
    have hsum : (1 + c₂ + c₁ + c₀) + (-1 + c₂ + -c₁ + c₀) =
        (1 + -(3 * r) + 3 * (r * r) + -(r * r * r)) +
        (-1 + -(3 * r) + -(3 * (r * r)) + -(r * r * r)) := by
      rw [h1, hm1]
    have h2c2 : (2 : R) * c₂ = (2 : R) * (-(3 * r)) := by
      rw [h0, sum_cancel, sum_cancel] at hsum
      rw [h2_eq, h2_eq]
      exact add_right_cancel hsum
    have hc2 : c₂ = -(3 * r) := cancel_of_inv hinv2 h2c2
    have hc1 : c₁ = 3 * (r * r) := by
      rw [h0, hc2] at h1
      exact add_left_cancel (add_right_cancel h1)
    refine ⟨?_, ?_⟩
    · rw [hc2, hc1, neg_mul, mul_neg, neg_neg, mul_assoc, mul_lcomm r 3 r, ← mul_assoc]
    · rw [hc2, h0, twentySeven_eq]
      simp only [neg_mul, mul_neg, neg_neg]
      congr 1
      calc (3 : R) * r * (3 * r) * (3 * r)
          = 3 * (r * (3 * (r * (3 * r)))) := by simp only [mul_assoc]
        _ = 3 * (3 * (r * (3 * (r * r)))) := by rw [mul_lcomm r 3, mul_lcomm r 3]
        _ = 3 * (3 * (3 * (r * (r * r)))) := by rw [mul_lcomm r 3]
        _ = 3 * 3 * 3 * (r * r * r) := by simp only [mul_assoc]
  · rintro ⟨hc1, hc0⟩
    refine ⟨-(inv3 * c₂), fun x => ?_⟩
    rw [cube_sub]
    have h3r : (3 : R) * (-(inv3 * c₂)) = -c₂ := by
      rw [mul_neg, ← mul_assoc, hinv3, one_mul]
    have hc2' : -(3 : R) * (-(inv3 * c₂)) = c₂ := by
      rw [neg_mul, h3r, neg_neg]
    have hc1' : (3 : R) * (-(inv3 * c₂) * -(inv3 * c₂)) = c₁ := by
      apply cancel_of_inv hinv3
      rw [← hc1]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [mul_lcomm 3 (inv3 * c₂), ← mul_assoc 3 (inv3 * c₂),
          ← mul_assoc 3 inv3 c₂, hinv3, one_mul]
    have hc0' : -(-(inv3 * c₂) * -(inv3 * c₂) * -(inv3 * c₂)) = c₀ := by
      apply cancel_of_inv hinv3
      apply cancel_of_inv hinv3
      apply cancel_of_inv hinv3
      have h27c0 : (3 : R) * ((3 : R) * ((3 : R) * c₀)) = c₂ * c₂ * c₂ := by
        rw [← mul_assoc, ← mul_assoc, ← twentySeven_eq, ← hc0]
      rw [h27c0]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [← mul_assoc 3 ((inv3 * c₂) * (inv3 * c₂)),
          ← mul_assoc 3 (inv3 * c₂), ← mul_assoc 3 inv3 c₂, hinv3, one_mul,
          mul_assoc c₂, mul_lcomm 3 c₂, ← mul_assoc 3 (inv3 * c₂), ← mul_assoc 3 inv3 c₂,
          hinv3, one_mul, mul_lcomm 3 c₂, mul_lcomm 3 c₂, ← mul_assoc 3 inv3 c₂, hinv3, one_mul,
          ← mul_assoc]
    rw [hc2', hc1', hc0']

end OMA.S_mo_94090

theorem OMA.solution : type_of% @OMA.S_mo_94090.main :=
  ⟨OMA.S_mo_94090.part1, OMA.S_mo_94090.part2, OMA.S_mo_94090.part3, OMA.S_mo_94090.part4⟩
