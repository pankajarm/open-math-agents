import OMAStatements.S_oeis_a227202_c2
import Mathlib

namespace A227202C2Proof

open OMA.S_oeis_a227202_c2

/-- `p` is a primitive root modulo `q`, in arithmetic on natural numbers. -/
def PRb (p q : ℕ) : Prop := p ^ (q - 1) % q = 1 ∧ ∀ l < q - 1, 0 < l → p ^ l % q ≠ 1

instance (p q : ℕ) : Decidable (PRb p q) := by unfold PRb; infer_instance

lemma pow_cast (p q l : ℕ) (hq : q.Prime) : (p : ZMod q) ^ l = 1 ↔ p ^ l % q = 1 := by
  have h1 : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := Nat.cast_one.symm
  rw [h1, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq.one_lt]

lemma pr_iff (p q : ℕ) (hq : q.Prime) : IsPrimitiveRoot (p : ZMod q) (q - 1) ↔ PRb p q := by
  constructor
  · intro h
    refine ⟨(pow_cast p q _ hq).mp h.pow_eq_one, fun l hl hl0 hmod => ?_⟩
    have hd := (h.pow_eq_one_iff_dvd l).mp ((pow_cast p q l hq).mpr hmod)
    have := Nat.le_of_dvd hl0 hd
    omega
  · rintro ⟨h1, h2⟩
    have hq2 := hq.two_le
    refine IsPrimitiveRoot.mk_of_lt _ (by omega) ((pow_cast p q _ hq).mpr h1) ?_
    intro l hl0 hl hpow
    exact h2 l hl hl0 ((pow_cast p q l hq).mp hpow)

lemma next_eq (p q : ℕ) (hpq : p < q) (hq : q.Prime) (hpr : PRb p q)
    (hmin : ∀ q' < q, p < q' → q'.Prime → ¬ PRb p q') : next p = q := by
  unfold next
  have hmem : q ∈ {q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)} :=
    ⟨hpq, hq, (pr_iff p q hq).mpr hpr⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨q, hmem⟩
  rintro b ⟨hb1, hb2, hb3⟩
  by_contra hlt
  push_neg at hlt
  exact hmin b hlt hb1 hb2 ((pr_iff p b hb2).mp hb3)

lemma step {x y z : ℕ} (n : ℕ) (h : next^[n] x = y) (h' : next y = z) : next^[n + 1] x = z := by
  rw [Function.iterate_succ_apply', h, h']

lemma nx2 : next 2 = 3 :=
  next_eq 2 3 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx3 : next 3 = 5 :=
  next_eq 3 5 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx5 : next 5 = 7 :=
  next_eq 5 7 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx7 : next 7 = 11 :=
  next_eq 7 11 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx11 : next 11 = 13 :=
  next_eq 11 13 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx13 : next 13 = 19 :=
  next_eq 13 19 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx17 : next 17 = 23 :=
  next_eq 17 23 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx19 : next 19 = 23 :=
  next_eq 19 23 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx23 : next 23 = 47 :=
  next_eq 23 47 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx29 : next 29 = 41 :=
  next_eq 29 41 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx31 : next 31 = 47 :=
  next_eq 31 47 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx37 : next 37 = 59 :=
  next_eq 37 59 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx41 : next 41 = 47 :=
  next_eq 41 47 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx43 : next 43 = 47 :=
  next_eq 43 47 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx47 : next 47 = 59 :=
  next_eq 47 59 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx53 : next 53 = 71 :=
  next_eq 53 71 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx59 : next 59 = 61 :=
  next_eq 59 61 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx61 : next 61 = 67 :=
  next_eq 61 67 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx67 : next 67 = 71 :=
  next_eq 67 71 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx71 : next 71 = 83 :=
  next_eq 71 83 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx73 : next 73 = 83 :=
  next_eq 73 83 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx79 : next 79 = 83 :=
  next_eq 79 83 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx83 : next 83 = 89 :=
  next_eq 83 89 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx89 : next 89 = 101 :=
  next_eq 89 101 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx97 : next 97 = 107 :=
  next_eq 97 107 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx101 : next 101 = 103 :=
  next_eq 101 103 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma nx103 : next 103 = 107 :=
  next_eq 103 107 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
lemma a0 : next^[0] 2 = 2 := rfl
lemma a1 : next^[1] 2 = 3 := step 0 a0 nx2
lemma a2 : next^[2] 2 = 5 := step 1 a1 nx3
lemma a3 : next^[3] 2 = 7 := step 2 a2 nx5
lemma a4 : next^[4] 2 = 11 := step 3 a3 nx7
lemma a5 : next^[5] 2 = 13 := step 4 a4 nx11
lemma a6 : next^[6] 2 = 19 := step 5 a5 nx13
lemma a7 : next^[7] 2 = 23 := step 6 a6 nx19
lemma a8 : next^[8] 2 = 47 := step 7 a7 nx23
lemma a9 : next^[9] 2 = 59 := step 8 a8 nx47
lemma a10 : next^[10] 2 = 61 := step 9 a9 nx59
lemma a11 : next^[11] 2 = 67 := step 10 a10 nx61
lemma a12 : next^[12] 2 = 71 := step 11 a11 nx67
lemma a13 : next^[13] 2 = 83 := step 12 a12 nx71
lemma a14 : next^[14] 2 = 89 := step 13 a13 nx83
lemma a15 : next^[15] 2 = 101 := step 14 a14 nx89
lemma a16 : next^[16] 2 = 103 := step 15 a15 nx101
lemma a17 : next^[17] 2 = 107 := step 16 a16 nx103
lemma c2_0 : next^[0] 2 = 2 := rfl
lemma w2 : ∃ m n : ℕ, (next^[m] 2).Prime ∧ next^[m] 2 = next^[n] 2 :=
  ⟨0, 0, by rw [c2_0]; norm_num, c2_0.trans a0.symm⟩
lemma c3_0 : next^[0] 3 = 3 := rfl
lemma w3 : ∃ m n : ℕ, (next^[m] 3).Prime ∧ next^[m] 3 = next^[n] 2 :=
  ⟨0, 1, by rw [c3_0]; norm_num, c3_0.trans a1.symm⟩
lemma c5_0 : next^[0] 5 = 5 := rfl
lemma w5 : ∃ m n : ℕ, (next^[m] 5).Prime ∧ next^[m] 5 = next^[n] 2 :=
  ⟨0, 2, by rw [c5_0]; norm_num, c5_0.trans a2.symm⟩
lemma c7_0 : next^[0] 7 = 7 := rfl
lemma w7 : ∃ m n : ℕ, (next^[m] 7).Prime ∧ next^[m] 7 = next^[n] 2 :=
  ⟨0, 3, by rw [c7_0]; norm_num, c7_0.trans a3.symm⟩
lemma c11_0 : next^[0] 11 = 11 := rfl
lemma w11 : ∃ m n : ℕ, (next^[m] 11).Prime ∧ next^[m] 11 = next^[n] 2 :=
  ⟨0, 4, by rw [c11_0]; norm_num, c11_0.trans a4.symm⟩
lemma c13_0 : next^[0] 13 = 13 := rfl
lemma w13 : ∃ m n : ℕ, (next^[m] 13).Prime ∧ next^[m] 13 = next^[n] 2 :=
  ⟨0, 5, by rw [c13_0]; norm_num, c13_0.trans a5.symm⟩
lemma c17_0 : next^[0] 17 = 17 := rfl
lemma c17_1 : next^[1] 17 = 23 := step 0 c17_0 nx17
lemma w17 : ∃ m n : ℕ, (next^[m] 17).Prime ∧ next^[m] 17 = next^[n] 2 :=
  ⟨1, 7, by rw [c17_1]; norm_num, c17_1.trans a7.symm⟩
lemma c19_0 : next^[0] 19 = 19 := rfl
lemma w19 : ∃ m n : ℕ, (next^[m] 19).Prime ∧ next^[m] 19 = next^[n] 2 :=
  ⟨0, 6, by rw [c19_0]; norm_num, c19_0.trans a6.symm⟩
lemma c23_0 : next^[0] 23 = 23 := rfl
lemma w23 : ∃ m n : ℕ, (next^[m] 23).Prime ∧ next^[m] 23 = next^[n] 2 :=
  ⟨0, 7, by rw [c23_0]; norm_num, c23_0.trans a7.symm⟩
lemma c29_0 : next^[0] 29 = 29 := rfl
lemma c29_1 : next^[1] 29 = 41 := step 0 c29_0 nx29
lemma c29_2 : next^[2] 29 = 47 := step 1 c29_1 nx41
lemma w29 : ∃ m n : ℕ, (next^[m] 29).Prime ∧ next^[m] 29 = next^[n] 2 :=
  ⟨2, 8, by rw [c29_2]; norm_num, c29_2.trans a8.symm⟩
lemma c31_0 : next^[0] 31 = 31 := rfl
lemma c31_1 : next^[1] 31 = 47 := step 0 c31_0 nx31
lemma w31 : ∃ m n : ℕ, (next^[m] 31).Prime ∧ next^[m] 31 = next^[n] 2 :=
  ⟨1, 8, by rw [c31_1]; norm_num, c31_1.trans a8.symm⟩
lemma c37_0 : next^[0] 37 = 37 := rfl
lemma c37_1 : next^[1] 37 = 59 := step 0 c37_0 nx37
lemma w37 : ∃ m n : ℕ, (next^[m] 37).Prime ∧ next^[m] 37 = next^[n] 2 :=
  ⟨1, 9, by rw [c37_1]; norm_num, c37_1.trans a9.symm⟩
lemma c41_0 : next^[0] 41 = 41 := rfl
lemma c41_1 : next^[1] 41 = 47 := step 0 c41_0 nx41
lemma w41 : ∃ m n : ℕ, (next^[m] 41).Prime ∧ next^[m] 41 = next^[n] 2 :=
  ⟨1, 8, by rw [c41_1]; norm_num, c41_1.trans a8.symm⟩
lemma c43_0 : next^[0] 43 = 43 := rfl
lemma c43_1 : next^[1] 43 = 47 := step 0 c43_0 nx43
lemma w43 : ∃ m n : ℕ, (next^[m] 43).Prime ∧ next^[m] 43 = next^[n] 2 :=
  ⟨1, 8, by rw [c43_1]; norm_num, c43_1.trans a8.symm⟩
lemma c47_0 : next^[0] 47 = 47 := rfl
lemma w47 : ∃ m n : ℕ, (next^[m] 47).Prime ∧ next^[m] 47 = next^[n] 2 :=
  ⟨0, 8, by rw [c47_0]; norm_num, c47_0.trans a8.symm⟩
lemma c53_0 : next^[0] 53 = 53 := rfl
lemma c53_1 : next^[1] 53 = 71 := step 0 c53_0 nx53
lemma w53 : ∃ m n : ℕ, (next^[m] 53).Prime ∧ next^[m] 53 = next^[n] 2 :=
  ⟨1, 12, by rw [c53_1]; norm_num, c53_1.trans a12.symm⟩
lemma c59_0 : next^[0] 59 = 59 := rfl
lemma w59 : ∃ m n : ℕ, (next^[m] 59).Prime ∧ next^[m] 59 = next^[n] 2 :=
  ⟨0, 9, by rw [c59_0]; norm_num, c59_0.trans a9.symm⟩
lemma c61_0 : next^[0] 61 = 61 := rfl
lemma w61 : ∃ m n : ℕ, (next^[m] 61).Prime ∧ next^[m] 61 = next^[n] 2 :=
  ⟨0, 10, by rw [c61_0]; norm_num, c61_0.trans a10.symm⟩
lemma c67_0 : next^[0] 67 = 67 := rfl
lemma w67 : ∃ m n : ℕ, (next^[m] 67).Prime ∧ next^[m] 67 = next^[n] 2 :=
  ⟨0, 11, by rw [c67_0]; norm_num, c67_0.trans a11.symm⟩
lemma c71_0 : next^[0] 71 = 71 := rfl
lemma w71 : ∃ m n : ℕ, (next^[m] 71).Prime ∧ next^[m] 71 = next^[n] 2 :=
  ⟨0, 12, by rw [c71_0]; norm_num, c71_0.trans a12.symm⟩
lemma c73_0 : next^[0] 73 = 73 := rfl
lemma c73_1 : next^[1] 73 = 83 := step 0 c73_0 nx73
lemma w73 : ∃ m n : ℕ, (next^[m] 73).Prime ∧ next^[m] 73 = next^[n] 2 :=
  ⟨1, 13, by rw [c73_1]; norm_num, c73_1.trans a13.symm⟩
lemma c79_0 : next^[0] 79 = 79 := rfl
lemma c79_1 : next^[1] 79 = 83 := step 0 c79_0 nx79
lemma w79 : ∃ m n : ℕ, (next^[m] 79).Prime ∧ next^[m] 79 = next^[n] 2 :=
  ⟨1, 13, by rw [c79_1]; norm_num, c79_1.trans a13.symm⟩
lemma c83_0 : next^[0] 83 = 83 := rfl
lemma w83 : ∃ m n : ℕ, (next^[m] 83).Prime ∧ next^[m] 83 = next^[n] 2 :=
  ⟨0, 13, by rw [c83_0]; norm_num, c83_0.trans a13.symm⟩
lemma c89_0 : next^[0] 89 = 89 := rfl
lemma w89 : ∃ m n : ℕ, (next^[m] 89).Prime ∧ next^[m] 89 = next^[n] 2 :=
  ⟨0, 14, by rw [c89_0]; norm_num, c89_0.trans a14.symm⟩
lemma c97_0 : next^[0] 97 = 97 := rfl
lemma c97_1 : next^[1] 97 = 107 := step 0 c97_0 nx97
lemma w97 : ∃ m n : ℕ, (next^[m] 97).Prime ∧ next^[m] 97 = next^[n] 2 :=
  ⟨1, 17, by rw [c97_1]; norm_num, c97_1.trans a17.symm⟩

end A227202C2Proof

open A227202C2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a227202_c2.main := by
  intro r hr h100
  interval_cases r
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w2
  · exact w3
  · exact absurd hr (by norm_num)
  · exact w5
  · exact absurd hr (by norm_num)
  · exact w7
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w11
  · exact absurd hr (by norm_num)
  · exact w13
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w17
  · exact absurd hr (by norm_num)
  · exact w19
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w23
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w29
  · exact absurd hr (by norm_num)
  · exact w31
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w37
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w41
  · exact absurd hr (by norm_num)
  · exact w43
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w47
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w53
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w59
  · exact absurd hr (by norm_num)
  · exact w61
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w67
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w71
  · exact absurd hr (by norm_num)
  · exact w73
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w79
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w83
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w89
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · exact w97
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
