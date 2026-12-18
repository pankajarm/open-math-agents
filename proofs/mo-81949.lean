import OMAStatements.S_mo_81949
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_81949

theorem x2_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem x2_neg_unique (R : CommRing) (a b : R.Carrier) (h : R.add b a = R.zero) : b = R.neg a := by
  have e1 : R.add a (R.neg a) = R.zero := by rw [R.add_comm, R.add_left_neg]
  calc b = R.add b R.zero := (x2_add_zero R b).symm
    _ = R.add b (R.add a (R.neg a)) := by rw [e1]
    _ = R.add (R.add b a) (R.neg a) := by rw [R.add_assoc]
    _ = R.neg a := by rw [h, R.zero_add]

theorem x2_neg_zero (R : CommRing) : R.neg R.zero = R.zero :=
  (x2_neg_unique R R.zero R.zero (R.zero_add _)).symm

theorem x2_symm (R : CommRing) (x y : R.Carrier) :
    R.neg (R.add x (R.neg y)) = R.add y (R.neg x) := by
  symm; apply x2_neg_unique
  rw [R.add_assoc, ← R.add_assoc (R.neg x), R.add_left_neg, R.zero_add, R.add_comm,
    R.add_left_neg]

theorem x2_trans (R : CommRing) (x y z : R.Carrier) :
    R.add (R.add x (R.neg y)) (R.add y (R.neg z)) = R.add x (R.neg z) := by
  rw [R.add_assoc, ← R.add_assoc (R.neg y), R.add_left_neg, R.zero_add]

theorem x2_quot_iff {R : CommRing} (I : Ideal R) (x y : R.Carrier) :
    quotMk I x = quotMk I y ↔ I.mem (R.add x (R.neg y)) := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel a b hab => exact hab
    | refl a => rw [R.add_comm, R.add_left_neg]; exact I.zero_mem
    | symm a b _ ih => rw [← x2_symm]; exact I.neg_mem ih
    | trans a b c _ _ ih1 ih2 => rw [← x2_trans R a b c]; exact I.add_mem ih1 ih2
  · intro h; exact Quot.sound h

theorem x2_quot_zero {R : CommRing} (I : Ideal R) (x : R.Carrier) :
    quotMk I x = quotMk I R.zero ↔ I.mem x := by
  rw [x2_quot_iff, x2_neg_zero, x2_add_zero]

theorem x2_min (a : Nat) : Nat.min a 1 = min a 1 := rfl

theorem x2_pow_prime {R : CommRing} (sys : DivisorSystem R) (i : sys.Index) (x : R.Carrier) :
    ∀ k, sys.valGe i (R.pow x k) 1 → sys.valGe i x 1 := by
  intro k
  induction k with
  | zero => intro h; exact absurd (sys.valGe_one i 1 h) (by decide)
  | succ k ih =>
    intro h
    rcases sys.valGe_prime i _ _ h with h1 | h1
    · exact ih h1
    · exact h1

theorem x2_pow_ge {R : CommRing} (sys : DivisorSystem R) (i : sys.Index) (x : R.Carrier)
    (hx : sys.valGe i x 1) : ∀ k, sys.valGe i (R.pow x k) k := by
  intro k
  induction k with
  | zero => exact sys.valGe_zero_exp i _
  | succ k ih => exact sys.valGe_mul_ge i _ _ k 1 ih hx

theorem x2_red_mem {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index)
    (x : R.Carrier) :
    (divisorialIdeal sys (EffDivisor.red D)).mem x ↔ ∀ i, 0 < D.coeff i → sys.valGe i x 1 := by
  constructor
  · intro h i hi
    have := h i
    have e : (EffDivisor.red D).coeff i = 1 := by
      show Nat.min (D.coeff i) 1 = 1
      rw [x2_min, Nat.min_def]; split_ifs <;> omega
    rw [e] at this; exact this
  · intro h i
    show sys.valGe i x (Nat.min (D.coeff i) 1)
    rcases Nat.eq_zero_or_pos (D.coeff i) with h0 | h0
    · rw [h0]; exact sys.valGe_zero_exp i x
    · have e : Nat.min (D.coeff i) 1 = 1 := by rw [x2_min, Nat.min_def]; split_ifs <;> omega
      rw [e]; exact h i h0

theorem x2_radical {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index)
    (x : R.Carrier) :
    radical (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  rw [x2_red_mem]
  constructor
  · rintro ⟨k, _, hk⟩ i hi
    exact x2_pow_prime sys i x k (sys.valGe_mono i _ hi (hk i))
  · intro h
    refine ⟨1 + (D.support.map D.coeff).sum, by omega, ?_⟩
    intro i
    rcases Nat.eq_zero_or_pos (D.coeff i) with h0 | h0
    · rw [h0]; exact sys.valGe_zero_exp i _
    · apply sys.valGe_mono i _ _ (x2_pow_ge sys i x (h i h0) _)
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := D.coeff) (D.mem_support i h0))
      omega

theorem x2_nil {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index)
    (x : R.Carrier) :
    IsNilpotentMod (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  rw [← x2_radical]
  unfold IsNilpotentMod radical
  simp only [x2_quot_zero]

theorem x2_redred {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index)
    (x : R.Carrier) :
    (divisorialIdeal sys (EffDivisor.red (EffDivisor.red D))).mem x ↔
      (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  rw [x2_red_mem, x2_red_mem]
  have e : ∀ i, 0 < (EffDivisor.red D).coeff i ↔ 0 < D.coeff i := by
    intro i; show 0 < Nat.min (D.coeff i) 1 ↔ _
    rw [x2_min, Nat.min_def]; split_ifs <;> omega
  simp only [e]

theorem x2_reduced {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index) :
    IsReducedQuot R (divisorialIdeal sys (EffDivisor.red D)) := by
  intro x hx
  rw [x2_quot_zero]
  rw [x2_nil, x2_redred] at hx
  exact hx

theorem x2_all :
    (∀ (R : CommRing) (sys : DivisorSystem R) (D₁ D₂ : EffDivisor sys.Index),
      EffDivisor.le D₁ D₂ → Ideal.le (divisorialIdeal sys D₂) (divisorialIdeal sys D₁)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D₁ D₂ : EffDivisor sys.Index) (x y : R.Carrier),
      (divisorialIdeal sys D₁).mem x → (divisorialIdeal sys D₂).mem y →
        (divisorialIdeal sys (EffDivisor.add D₁ D₂)).mem (R.mul x y)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (f : R.Carrier) (D : EffDivisor sys.Index),
      CartierWitness sys f D →
        ∀ x : R.Carrier, (divisorialIdeal sys D).mem x ↔ ∃ q : R.Carrier, x = R.mul q f) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (i : sys.Index),
      IsPrimeIdeal (primeDivisorIdeal sys i)) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier),
      radical (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index),
      IsReducedQuot R (divisorialIdeal sys (EffDivisor.red D))) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier),
      IsNilpotentMod (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x) ∧
    (∀ (R : CommRing) (sys : DivisorSystem R) (D : EffDivisor sys.Index),
      EffDivisor.le (EffDivisor.red D) D ∧
      (∀ x : R.Carrier,
        (divisorialIdeal sys (EffDivisor.red (EffDivisor.red D))).mem x ↔
        (divisorialIdeal sys (EffDivisor.red D)).mem x)) ∧
    (¬ IsReducedQuot intRing (divisorialIdeal intTwoSystem doublePointDivisor) ∧
      IsReducedQuot intRing (divisorialIdeal intTwoSystem (EffDivisor.red doublePointDivisor))) := by
  refine ⟨?_, ?_, ?_, ?_, fun R sys D x => x2_radical sys D x, fun R sys D => x2_reduced sys D,
    fun R sys D x => x2_nil sys D x, ?_, ?_⟩
  · intro R sys D₁ D₂ hle x hx i
    exact sys.valGe_mono i x (hle i) (hx i)
  · intro R sys D₁ D₂ x y hx hy i
    exact sys.valGe_mul_ge i x y _ _ (hx i) (hy i)
  · intro R sys f D hc x
    constructor
    · intro hx; exact hc.2 x hx
    · rintro ⟨q, rfl⟩ i
      have := sys.valGe_mul_ge i q f 0 (D.coeff i) (sys.valGe_zero_exp i q) (hc.1 i)
      rw [Nat.zero_add] at this; exact this
  · intro R sys i
    refine ⟨fun h => absurd (sys.valGe_one i 1 h) (by decide), fun x y h => sys.valGe_prime i x y h⟩
  · intro R sys D
    refine ⟨fun i => ?_, fun x => x2_redred sys D x⟩
    show Nat.min (D.coeff i) 1 ≤ D.coeff i
    rw [x2_min, Nat.min_def]; split_ifs <;> omega
  · refine ⟨?_, x2_reduced intTwoSystem doublePointDivisor⟩
    intro h
    have hn : IsNilpotentMod (divisorialIdeal intTwoSystem doublePointDivisor)
        (show intRing.Carrier from (2 : Int)) := by
      refine ⟨2, by decide, ?_⟩
      rw [x2_quot_zero]
      intro i
      exact ⟨1, rfl⟩
    have := h _ hn
    rw [x2_quot_zero] at this
    obtain ⟨q, hq⟩ := this ()
    have hq' : (2 : Int) = 4 * q := hq
    omega

end OMA.S_mo_81949

theorem OMA.solution : type_of% @OMA.S_mo_81949.main := OMA.S_mo_81949.x2_all
