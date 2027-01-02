import OMAStatements.S_oeis_a274332_c2
import Mathlib.Tactic.NormNum.Prime

/-!
Proof of `OMA.S_oeis_a274332_c2.main`.

Clause 1 is the parent's disproof by @vubui (pull request 169139), copied with the namespace
renamed. Clauses 2 and 3 use the quadratic character of the field with `2n + 1` elements for a
prime `2n + 1`, and a collision of partial sums for a composite `2n + 1`.
-/

namespace OMA.A274332C2Proof

open OMA.S_oeis_a274332_c2 Finset

/-! ### Clause 1: the disproof of the parent (copied from pull request 169139) -/

/-- Players are cells of a 3x3 grid; in match m, player m rests, players sharing
a row or column with m form team 1, the rest form team 2. -/
def role (m p : Fin 9) : Option Bool :=
  if p = m then none
  else if (p.val / 3 + 3 - m.val / 3) % 3 = 0 ∨ (p.val % 3 + 3 - m.val % 3) % 3 = 0
    then some true else some false

set_option maxRecDepth 100000 in
theorem balanced4 : HasBalancedTournament 4 :=
  ⟨role, by decide, by decide⟩

/-! ### The Jacobsthal sum -/

lemma jacobsthal {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {e : F} (he : e ≠ 0) :
    ∑ u : F, quadraticChar F u * quadraticChar F (u + e) = -1 := by
  have h1 : ∀ u : F, quadraticChar F u * quadraticChar F (u + e) =
      quadraticChar F (1 + e * u⁻¹) - if u = 0 then 1 else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · rw [if_neg hu, sub_zero, ← map_mul]
      have : u * (u + e) = u ^ 2 * (1 + e * u⁻¹) := by field_simp
      rw [this, map_mul, quadraticChar_sq_one' hu, one_mul]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ u : F, quadraticChar F (1 + e * u⁻¹) = ∑ v : F, quadraticChar F v := by
    have hb : Function.Bijective (fun u : F => 1 + e * u⁻¹) := by
      constructor
      · intro a b hab
        simp only [add_right_inj, mul_right_inj' he, inv_inj] at hab
        exact hab
      · intro v
        refine ⟨e * (v - 1)⁻¹, ?_⟩
        simp only [mul_inv, inv_inv]
        by_cases hv : v - 1 = 0
        · rw [hv]; simp; linear_combination -hv
        · field_simp; ring
    exact Fintype.sum_bijective _ hb _ _ (fun _ => rfl)
  rw [h2, quadraticChar_sum_zero hF]
  simp

/-! ### Arithmetic of the partial sums `j(j+1)/2` -/

lemma tri_two (j : ℕ) : j * (j + 1) / 2 * 2 = j * (j + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd

lemma tri8 (j : ℕ) : 8 * (j * (j + 1) / 2) + 1 = (2 * j + 1) ^ 2 := by
  have h := tri_two j
  generalize j * (j + 1) / 2 = t at h ⊢
  nlinarith [h]

/-- Sign code of a role: resting `0`, Team 1 `1`, Team 2 `-1`. -/
def enc : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

lemma enc_none (r : Option Bool) : r = none ↔ enc r = 0 := by rcases r with _ | ⟨_ | _⟩ <;> decide
lemma enc_true (r : Option Bool) : r = some true ↔ enc r = 1 := by
  rcases r with _ | ⟨_ | _⟩ <;> decide
lemma enc_false (r : Option Bool) : r = some false ↔ enc r = -1 := by
  rcases r with _ | ⟨_ | _⟩ <;> decide

lemma enc_same (r s : Option Bool) :
    ((r = some true ∧ s = some true) ∨ (r = some false ∧ s = some false)) ↔ enc r * enc s = 1 := by
  rcases r with _ | ⟨_ | _⟩ <;> rcases s with _ | ⟨_ | _⟩ <;> decide

lemma enc_opp (r s : Option Bool) :
    ((r = some true ∧ s = some false) ∨ (r = some false ∧ s = some true)) ↔ enc r * enc s = -1 := by
  rcases r with _ | ⟨_ | _⟩ <;> rcases s with _ | ⟨_ | _⟩ <;> decide

lemma three_vals {v : ℤ} (h : v = 0 ∨ v = 1 ∨ v = -1) :
    v = (if v = 1 then 1 else 0) - (if v = -1 then 1 else 0) ∧
    v ^ 2 = (if v = 1 then 1 else 0) + (if v = -1 then 1 else 0) := by
  rcases h with h | h | h <;> subst h <;> norm_num

/-! ### The prime case -/

section prime

variable {n : ℕ} [hF : Fact (2 * n + 1).Prime]

lemma hpF : (2 * n + 1).Prime := hF.out

lemma eight_ne : (8 : (ZMod (2 * n + 1))) ≠ 0 := by
  intro h
  have h' : ((8 : ℕ) : (ZMod (2 * n + 1))) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have h2 : 2 * n + 1 ∣ 2 := hpF.dvd_of_dvd_pow (n := 3) (by norm_num; exact h')
  have := Nat.le_of_dvd (by norm_num) h2
  have := (hpF (n := n)).two_le
  omega

lemma ringChar_ne : ringChar (ZMod (2 * n + 1)) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

lemma cast8 (j : ℕ) : (8 : (ZMod (2 * n + 1))) * ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) + 1 = ((2 * j + 1 : ℕ) : (ZMod (2 * n + 1))) ^ 2 := by
  have := congrArg (Nat.cast : ℕ → (ZMod (2 * n + 1))) (tri8 j)
  push_cast at this ⊢
  linear_combination this

lemma castT_n : (8 : (ZMod (2 * n + 1))) * ((n * (n + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) + 1 = 0 := by
  rw [cast8, ZMod.natCast_self]; ring

lemma castT_ne {j : ℕ} (hj : j < n) : (8 : (ZMod (2 * n + 1))) * ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) + 1 ≠ 0 := by
  rw [cast8]
  intro h
  have h0 : ((2 * j + 1 : ℕ) : (ZMod (2 * n + 1))) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.le_of_dvd (by omega) h0
  omega

lemma rest_iff (d : (ZMod (2 * n + 1))) : (8 : (ZMod (2 * n + 1))) * d + 1 = 0 ↔ d = ((n * (n + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
  have h8 := (eight_ne (n := n))
  have hT := castT_n (n := n)
  constructor
  · intro h
    have : (8 : (ZMod (2 * n + 1))) * d = 8 * ((n * (n + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by linear_combination h - hT
    exact mul_left_cancel₀ h8 this
  · intro h; rw [h]; exact hT

lemma T_inj {j k : ℕ} (hj : j < n) (hk : k < n)
    (h : ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) = ((k * (k + 1) / 2 : ℕ) : (ZMod (2 * n + 1)))) : j = k := by
  have hsq : ((2 * j + 1 : ℕ) : (ZMod (2 * n + 1))) ^ 2 = ((2 * k + 1 : ℕ) : (ZMod (2 * n + 1))) ^ 2 := by
    rw [← cast8, ← cast8, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h1
  · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · have h2 : ((2 * j + 1 + (2 * k + 1) : ℕ) : (ZMod (2 * n + 1))) = 0 := by
      push_cast at h1 ⊢; linear_combination h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    obtain ⟨c, hc⟩ := h2
    have hc2 : c < 2 := by nlinarith
    interval_cases c <;> omega

lemma sq_to_T (d : (ZMod (2 * n + 1))) (hd : (8 : (ZMod (2 * n + 1))) * d + 1 ≠ 0) (hs : IsSquare ((8 : (ZMod (2 * n + 1))) * d + 1)) :
    ∃ j < n, d = ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
  have h8 := (eight_ne (n := n))
  obtain ⟨y, hy⟩ := hs
  have hy0 : y ≠ 0 := by rintro rfl; apply hd; rw [hy]; ring
  have hv : y.val < 2 * n + 1 := ZMod.val_lt y
  have hv0 : y.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hyv : ((y.val : ℕ) : (ZMod (2 * n + 1))) = y := ZMod.natCast_zmod_val y
  have key : ∀ j : ℕ, ((2 * j + 1 : ℕ) : (ZMod (2 * n + 1))) ^ 2 = y * y → d = ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
    intro j hj
    have : (8 : (ZMod (2 * n + 1))) * d = 8 * ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
      have := cast8 (n := n) j
      linear_combination hy - hj - this
    exact mul_left_cancel₀ h8 this
  rcases Nat.even_or_odd y.val with ⟨i, hi⟩ | ⟨j, hj⟩
  · refine ⟨n - i, by omega, key _ ?_⟩
    have hsum : 2 * (n - i) + 1 + y.val = 2 * n + 1 := by omega
    have : ((2 * (n - i) + 1 : ℕ) : (ZMod (2 * n + 1))) + y = 0 := by
      rw [← hyv, ← Nat.cast_add, hsum, ZMod.natCast_self]
    have : ((2 * (n - i) + 1 : ℕ) : (ZMod (2 * n + 1))) = -y := by linear_combination this
    rw [this]; ring
  · refine ⟨j, by omega, key _ ?_⟩
    rw [← hj, hyv]; ring

/-- The quadratic character of `8 t + 1`. -/
noncomputable def g (d : (ZMod (2 * n + 1))) : ℤ := quadraticChar (ZMod (2 * n + 1)) (8 * d + 1)

lemma g_vals (d : (ZMod (2 * n + 1))) : g d = 0 ∨ g d = 1 ∨ g d = -1 := by
  unfold g
  by_cases h : (8 : (ZMod (2 * n + 1))) * d + 1 = 0
  · left; rw [h]; simp
  · right; exact quadraticChar_dichotomy h

lemma g_one_iff (d : (ZMod (2 * n + 1))) : g d = 1 ↔ ∃ j < n, d = ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
  unfold g
  constructor
  · intro h
    have hd : (8 : (ZMod (2 * n + 1))) * d + 1 ≠ 0 := by intro h0; rw [h0] at h; simp at h
    exact sq_to_T d hd ((quadraticChar_one_iff_isSquare hd).mp h)
  · rintro ⟨j, hj, rfl⟩
    rw [quadraticChar_one_iff_isSquare (castT_ne hj), cast8]
    exact ⟨_, sq _⟩

lemma g_zero_iff (d : (ZMod (2 * n + 1))) : g d = 0 ↔ d = ((n * (n + 1) / 2 : ℕ) : (ZMod (2 * n + 1))) := by
  unfold g; rw [quadraticChar_eq_zero_iff]; exact rest_iff d

/-- The player `x` as an element of `ZMod (2n+1)`. -/
def ι (x : Fin (2 * n + 1)) : ZMod (2 * n + 1) := ((x : ℕ) : ZMod (2 * n + 1))

lemma ι_inj : Function.Injective (ι (n := n)) := by
  intro x y h
  unfold ι at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  exact Fin.ext h

lemma ι_bij : Function.Bijective (ι (n := n)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨ι_inj, by simp [ZMod.card]⟩

lemma cond_iff (m x : Fin (2 * n + 1)) (t : ℕ) :
    (x : ℕ) = ((m : ℕ) + t) % (2 * n + 1) ↔ ι x - ι m = (t : (ZMod (2 * n + 1))) := by
  rw [sub_eq_iff_eq_add]
  unfold ι
  rw [show (t : (ZMod (2 * n + 1))) + ((m : ℕ) : (ZMod (2 * n + 1))) = (((m : ℕ) + t : ℕ) : (ZMod (2 * n + 1))) by push_cast; ring,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.isLt]

lemma enc_scheme (m x : Fin (2 * n + 1)) : enc (schemeRole n m x) = g (ι x - ι m) := by
  unfold schemeRole
  simp only [cond_iff]
  split_ifs with h1 h2
  · rw [eq_comm, enc, g_zero_iff]; exact h1
  · rw [eq_comm, enc, g_one_iff]; exact h2
  · rcases g_vals (ι x - ι m) with h | h | h
    · exact absurd ((g_zero_iff _).mp h) h1
    · exact absurd ((g_one_iff _).mp h) h2
    · rw [h]; rfl

lemma card_reindex (c : (ZMod (2 * n + 1))) (Q : (ZMod (2 * n + 1)) → Prop) [DecidablePred Q] :
    (univ.filter fun x : Fin (2 * n + 1) => Q (ι x - c)).card = (univ.filter Q).card := by
  rw [card_filter, card_filter]
  have hb : Function.Bijective (fun x : Fin (2 * n + 1) => ι x - c) :=
    (Equiv.subRight c).bijective.comp ι_bij
  exact Fintype.sum_bijective _ hb _ _ (fun _ => rfl)

lemma sum_g : ∑ d : (ZMod (2 * n + 1)), g d = 0 := by
  unfold g
  have hb : Function.Bijective (fun d : (ZMod (2 * n + 1)) => 8 * d + 1) := by
    constructor
    · intro a b h
      exact mul_left_cancel₀ ((eight_ne (n := n))) (by simpa using h)
    · intro v
      exact ⟨(v - 1) / 8, by field_simp [(eight_ne (n := n))]; ring⟩
  rw [Fintype.sum_bijective _ hb _ (fun u => (quadraticChar (ZMod (2 * n + 1)) u : ℤ)) (fun _ => rfl),
    quadraticChar_sum_zero (ringChar_ne (n := n))]

lemma match_counts (m : Fin (2 * n + 1)) :
    (univ.filter fun p => schemeRole n m p = none).card = 1 ∧
    (univ.filter fun p => schemeRole n m p = some true).card = n ∧
    (univ.filter fun p => schemeRole n m p = some false).card = n := by
  simp only [enc_none, enc_true, enc_false, enc_scheme]
  rw [card_reindex (ι m) (fun d => g d = 0), card_reindex (ι m) (fun d => g d = 1),
    card_reindex (ι m) (fun d => g d = -1)]
  have h1 : (univ.filter fun d : (ZMod (2 * n + 1)) => g d = 1) =
      (range n).image (fun j => ((j * (j + 1) / 2 : ℕ) : (ZMod (2 * n + 1)))) := by
    ext d
    rw [mem_filter, mem_image, g_one_iff]
    simp only [mem_univ, true_and, mem_range]
    constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, h.symm⟩
  have hc1 : (univ.filter fun d : (ZMod (2 * n + 1)) => g d = 1).card = n := by
    rw [h1, card_image_of_injOn, card_range]
    intro j hj k hk h
    exact T_inj (by simpa using hj) (by simpa using hk) h
  refine ⟨?_, hc1, ?_⟩
  · rw [card_eq_one]
    refine ⟨((n * (n + 1) / 2 : ℕ) : (ZMod (2 * n + 1))), ?_⟩
    ext d; simp [g_zero_iff]
  · have hs := sum_g (n := n)
    have : ∑ d : (ZMod (2 * n + 1)), g d = ((univ.filter fun d : (ZMod (2 * n + 1)) => g d = 1).card : ℤ) -
        (univ.filter fun d : (ZMod (2 * n + 1)) => g d = -1).card := by
      rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
      exact sum_congr rfl (fun d _ => (three_vals (g_vals d)).1)
    rw [hc1] at this
    omega

lemma pair_sums (a b : (ZMod (2 * n + 1))) (hab : a ≠ b) :
    ∑ d : (ZMod (2 * n + 1)), g (a - d) * g (b - d) = -1 ∧ ∑ d : (ZMod (2 * n + 1)), (g (a - d) * g (b - d)) ^ 2 = 2 * n - 1 := by
  have h8 := (eight_ne (n := n))
  have hb : Function.Bijective (fun d : (ZMod (2 * n + 1)) => 8 * (a - d) + 1) := by
    constructor
    · intro x y h
      have : (8 : (ZMod (2 * n + 1))) * (a - x) = 8 * (a - y) := by simpa using h
      have := mul_left_cancel₀ h8 this
      linear_combination -this
    · intro v
      exact ⟨a - (v - 1) / 8, by field_simp; ring⟩
  have he : (8 : (ZMod (2 * n + 1))) * (b - a) ≠ 0 := mul_ne_zero h8 (sub_ne_zero.mpr (Ne.symm hab))
  have hgb : ∀ d : (ZMod (2 * n + 1)), g (b - d) = quadraticChar (ZMod (2 * n + 1)) ((8 * (a - d) + 1) + 8 * (b - a)) := by
    intro d; unfold g; congr 1; ring
  constructor
  · rw [Fintype.sum_bijective _ hb _
      (fun u => (quadraticChar (ZMod (2 * n + 1)) u : ℤ) * quadraticChar (ZMod (2 * n + 1)) (u + 8 * (b - a)))
      (fun d => by rw [hgb]; rfl)]
    exact jacobsthal (ringChar_ne (n := n)) he
  · rw [Fintype.sum_bijective _ hb _
      (fun u => ((quadraticChar (ZMod (2 * n + 1)) u : ℤ) * quadraticChar (ZMod (2 * n + 1)) (u + 8 * (b - a))) ^ 2)
      (fun d => by rw [hgb]; rfl)]
    have hsq : ∀ u : (ZMod (2 * n + 1)), ((quadraticChar (ZMod (2 * n + 1)) u : ℤ) * quadraticChar (ZMod (2 * n + 1)) (u + 8 * (b - a))) ^ 2 =
        1 - (if u = 0 then 1 else 0) - (if u = -(8 * (b - a)) then 1 else 0) := by
      intro u
      have hq : ∀ w : (ZMod (2 * n + 1)), (quadraticChar (ZMod (2 * n + 1)) w : ℤ) ^ 2 = if w = 0 then 0 else 1 := by
        intro w
        split_ifs with hw
        · rw [hw]; simp
        · exact quadraticChar_sq_one hw
      rw [mul_pow, hq, hq]
      by_cases h0 : u = 0
      · subst h0
        simp [he, eq_comm (a := (0 : (ZMod (2 * n + 1)))), neg_eq_zero]
      · by_cases h1 : u = -(8 * (b - a))
        · subst h1; simp [he]
        · have : u + 8 * (b - a) ≠ 0 := by
            intro h; apply h1; linear_combination h
          simp [h0, h1, this]
    simp_rw [hsq]
    rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp [ZMod.card]

lemma pair_counts (p q : Fin (2 * n + 1)) (hpq : p ≠ q) :
    (univ.filter fun m =>
      (schemeRole n m p = some true ∧ schemeRole n m q = some true) ∨
      (schemeRole n m p = some false ∧ schemeRole n m q = some false)).card = n - 1 ∧
    (univ.filter fun m =>
      (schemeRole n m p = some true ∧ schemeRole n m q = some false) ∨
      (schemeRole n m p = some false ∧ schemeRole n m q = some true)).card = n := by
  simp only [enc_same, enc_opp, enc_scheme]
  set v : Fin (2 * n + 1) → ℤ := fun m => g (ι p - ι m) * g (ι q - ι m) with hvdef
  have hvals : ∀ m, v m = 0 ∨ v m = 1 ∨ v m = -1 := by
    intro m
    rcases g_vals (ι p - ι m) with h | h | h <;> rcases g_vals (ι q - ι m) with h' | h' | h' <;>
      simp [hvdef, h, h']
  have hre : ∀ f : (ZMod (2 * n + 1)) → ℤ, ∑ m : Fin (2 * n + 1), f (ι m) = ∑ d : (ZMod (2 * n + 1)), f d :=
    fun f => Fintype.sum_bijective _ ι_bij _ _ (fun _ => rfl)
  obtain ⟨hs1, hs2⟩ := pair_sums (ι p) (ι q) (fun h => hpq (ι_inj h))
  have e1 : ∑ m, v m = -1 := by
    rw [← hs1, ← hre (fun d => g (ι p - d) * g (ι q - d))]
  have e2 : ∑ m, v m ^ 2 = 2 * n - 1 := by
    rw [← hs2, ← hre (fun d => (g (ι p - d) * g (ι q - d)) ^ 2)]
  have c1 : ∑ m, v m = ((univ.filter fun m => v m = 1).card : ℤ) -
      (univ.filter fun m => v m = -1).card := by
    rw [natCast_card_filter, natCast_card_filter, ← sum_sub_distrib]
    exact sum_congr rfl (fun m _ => (three_vals (hvals m)).1)
  have c2 : ∑ m, v m ^ 2 = ((univ.filter fun m => v m = 1).card : ℤ) +
      (univ.filter fun m => v m = -1).card := by
    rw [natCast_card_filter, natCast_card_filter, ← sum_add_distrib]
    exact sum_congr rfl (fun m _ => (three_vals (hvals m)).2)
  have k1 := e1.symm.trans c1
  have k2 := e2.symm.trans c2
  simp only [hvdef] at k1 k2
  constructor <;> omega

theorem scheme_of_prime : IsBalanced n (schemeRole n) :=
  ⟨match_counts, pair_counts⟩

end prime

/-! ### The composite case -/

theorem not_scheme_of_composite {n : ℕ} (hn : 1 ≤ n) (hc : ¬ (2 * n + 1).Prime) :
    ¬ IsBalanced n (schemeRole n) := by
  intro hB
  set N := 2 * n + 1 with hN
  -- a collision of two partial sums
  have hN1 : N ≠ 1 := by omega
  set a := N.minFac with ha
  have hapr : a.Prime := Nat.minFac_prime hN1
  have hadvd : a ∣ N := Nat.minFac_dvd N
  have ha2 : a ≠ 2 := by
    intro h; rw [h] at hadvd; omega
  have ha3 : 3 ≤ a := by have := hapr.two_le; omega
  obtain ⟨r, hr⟩ := hapr.odd_of_ne_two ha2
  obtain ⟨b, hb⟩ := hadvd
  have hsq : a ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hc
  have hab : a ≤ b := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, b = k + r + 1 := ⟨b - r - 1, by omega⟩
  set j := k + 2 * r + 1 with hj
  have hjn : j ≤ n := by
    have : N = (2 * r + 1) * (k + r + 1) := by rw [hb, hr, hk]
    nlinarith
  have hkj : k < j := by omega
  have hT : j * (j + 1) / 2 = k * (k + 1) / 2 + N := by
    have h1 : j * (j + 1) = k * (k + 1) + 2 * N := by
      rw [hN, show 2 * n + 1 = a * b from hb, hr, hk, hj]; ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
  have hcol : j * (j + 1) / 2 % N = k * (k + 1) / 2 % N := by
    rw [hT, Nat.add_mod_right]
  -- Team 1 of match 0 is too small
  let m0 : Fin N := ⟨0, by omega⟩
  let f : ℕ → Fin N := fun i => ⟨(i * (i + 1) / 2) % N, Nat.mod_lt _ (by omega)⟩
  have hsub : (univ.filter fun p => schemeRole n m0 p = some true) ⊆
      ((range (n + 1)).image f).erase (f n) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, schemeRole, m0, zero_add] at hx
    rw [mem_erase, mem_image]
    by_cases h1 : (x : ℕ) = n * (n + 1) / 2 % (2 * n + 1)
    · rw [if_pos h1] at hx; exact absurd hx (by simp)
    · rw [if_neg h1] at hx
      by_cases h2 : ∃ j < n, (x : ℕ) = j * (j + 1) / 2 % (2 * n + 1)
      · obtain ⟨i, hi, hx'⟩ := h2
        exact ⟨fun h => h1 (by rw [h]), i, by simp; omega, Fin.ext hx'.symm⟩
      · rw [if_neg h2] at hx; exact absurd hx (by simp)
  have himg : ((range (n + 1)).image f).card < n + 1 := by
    have hle := card_image_le (s := range (n + 1)) (f := f)
    rw [card_range] at hle
    refine lt_of_le_of_ne hle (fun h => ?_)
    have h' : ((range (n + 1)).image f).card = (range (n + 1)).card := by rw [h, card_range]
    rw [card_image_iff] at h'
    have := h' (by simp; omega : j ∈ (range (n + 1) : Set ℕ))
      (by simp; omega : k ∈ (range (n + 1) : Set ℕ)) (Fin.ext hcol)
    omega
  have hmem : f n ∈ (range (n + 1)).image f := mem_image_of_mem f (by simp)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hmem, (hB.1 m0).2.1] at hcard
  omega

/-! ### Assembly -/

theorem main_proof : type_of% @OMA.S_oeis_a274332_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h9 := h 4 (by decide)
    exact (by norm_num : ¬ Nat.Prime 9) (h9.mp balanced4)
  · intro n hn hp
    haveI := Fact.mk hp
    exact ⟨schemeRole n, scheme_of_prime⟩
  · intro n hn
    constructor
    · intro hB
      by_contra hc
      exact not_scheme_of_composite hn hc hB
    · intro hp
      haveI := Fact.mk hp
      exact scheme_of_prime

end OMA.A274332C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a274332_c2.main := OMA.A274332C2Proof.main_proof
