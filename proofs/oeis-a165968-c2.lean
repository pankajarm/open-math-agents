import OMAStatements.S_oeis_a165968_c2
import Mathlib

/-!
# A165968, completing edition: proof

Part (i) is the proof on upstream main (proofs/oeis-a165968.lean, PR #31127 by @ivillar),
copied with the namespace of the definition renamed. Parts (ii) and (iii) are new here:
pairings of a finite set of naturals avoiding the pairs {2i, 2i+1} are counted by the
partner of one point, which gives Detlefs' recurrence for the count.
-/

open Finset
/-! Put d(k) = (2k+1)!!, S(m) = Sum_{k ≤ m} (-1)^(m+k) C(m,k) d(k) and
U(m) = Sum_{k ≤ m} (-1)^(m+k) C(m,k) d(k+1), so that a(m+2) = S(m). Pascal's rule gives
S(m+1) = U(m) - S(m). From d(k+1) = (2k+3) d(k) and (k+1) C(m+1,k+1) = (m+1) C(m,k) one gets
U(m+1) = 2(m+1) U(m) + 3 S(m+1). Eliminating U gives S(m+2) = (2m+4) S(m+1) + (2m+2) S(m). -/

namespace A165968Aux

open OMA.S_oeis_a165968_c2

/-- d(k) = (2k+1)!!. -/
def d (k : ℕ) : ℤ := (Nat.doubleFactorial (2 * k + 1) : ℤ)

def S (m : ℕ) : ℤ := ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose k : ℤ) * d k

def U (m : ℕ) : ℤ := ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose k : ℤ) * d (k + 1)

theorem hd (k : ℕ) : d (k + 1) = (2 * (k : ℤ) + 3) * d k := by rfl

theorem claim1 (m : ℕ) : S (m + 1) = U m - S m := by
  have hS1 : S (m + 1) = ∑ k ∈ range (m + 1),
      (-1 : ℤ) ^ (m + 1 + (k + 1)) * ((m + 1).choose (k + 1) : ℤ) * d (k + 1) +
      (-1 : ℤ) ^ (m + 1 + 0) * ((m + 1).choose 0 : ℤ) * d 0 := by
    unfold S
    exact sum_range_succ' _ _
  have hS : S m = ∑ k ∈ range m,
      (-1 : ℤ) ^ (m + (k + 1)) * (m.choose (k + 1) : ℤ) * d (k + 1) +
      (-1 : ℤ) ^ (m + 0) * (m.choose 0 : ℤ) * d 0 := by
    unfold S
    exact sum_range_succ' _ _
  have hU : U m = ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose k : ℤ) * d (k + 1) := rfl
  have h1 : ∑ k ∈ range (m + 1),
      (-1 : ℤ) ^ (m + 1 + (k + 1)) * ((m + 1).choose (k + 1) : ℤ) * d (k + 1) =
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose k : ℤ) * d (k + 1) +
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose (k + 1) : ℤ) * d (k + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hp : (-1 : ℤ) ^ (m + 1 + (k + 1)) = (-1) ^ (m + k) := by grind
    rw [hp, Nat.choose_succ_succ']
    push_cast
    ring
  have h2 : ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m + k) * (m.choose (k + 1) : ℤ) * d (k + 1) =
      -∑ k ∈ range m, (-1 : ℤ) ^ (m + (k + 1)) * (m.choose (k + 1) : ℤ) * d (k + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self, ← sum_neg_distrib]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro k _
    have hp : (-1 : ℤ) ^ (m + (k + 1)) = -(-1) ^ (m + k) := by grind
    rw [hp]
    ring
  have hp0 : (-1 : ℤ) ^ (m + 1 + 0) = -(-1) ^ (m + 0) := by grind
  rw [hS1, hS, hU, h1, h2, hp0]
  simp only [Nat.choose_zero_right, Nat.cast_one]
  ring

theorem claim2 (m : ℕ) : U (m + 1) = 2 * ((m : ℤ) + 1) * U m + 3 * S (m + 1) := by
  have hU1 : U (m + 1) = ∑ k ∈ range (m + 1 + 1),
      (-1 : ℤ) ^ (m + 1 + k) * ((m + 1).choose k : ℤ) * d (k + 1) := rfl
  have e1 : ∑ k ∈ range (m + 1 + 1),
      (-1 : ℤ) ^ (m + 1 + k) * ((m + 1).choose k : ℤ) * d (k + 1) =
      2 * ∑ k ∈ range (m + 1 + 1),
        (-1 : ℤ) ^ (m + 1 + k) * (k : ℤ) * ((m + 1).choose k : ℤ) * d k + 3 * S (m + 1) := by
    unfold S
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [hd k]
    ring
  have k1 : ∑ k ∈ range (m + 1 + 1),
      (-1 : ℤ) ^ (m + 1 + k) * (k : ℤ) * ((m + 1).choose k : ℤ) * d k =
      ∑ k ∈ range (m + 1),
        (-1 : ℤ) ^ (m + 1 + (k + 1)) * ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) * d (k + 1) +
      (-1 : ℤ) ^ (m + 1 + 0) * ((0 : ℕ) : ℤ) * ((m + 1).choose 0 : ℤ) * d 0 :=
    sum_range_succ' _ _
  have k2 : ∑ k ∈ range (m + 1),
      (-1 : ℤ) ^ (m + 1 + (k + 1)) * ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) * d (k + 1) =
      ((m : ℤ) + 1) * U m := by
    unfold U
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have hc : ((k : ℤ) + 1) * ((m + 1).choose (k + 1) : ℤ) = ((m : ℤ) + 1) * (m.choose k : ℤ) := by
      have h : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq m k
      have hz : (((m + 1) * m.choose k : ℕ) : ℤ) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℤ) := by
        rw [h]
      push_cast at hz
      linear_combination -hz
    have hp : (-1 : ℤ) ^ (m + 1 + (k + 1)) = (-1) ^ (m + k) := by grind
    rw [hp]
    push_cast
    linear_combination ((-1 : ℤ) ^ (m + k) * d (k + 1)) * hc
  rw [hU1, e1, k1, k2]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  ring

theorem Srec (m : ℕ) : S (m + 2) = (2 * (m : ℤ) + 4) * S (m + 1) + (2 * (m : ℤ) + 2) * S m := by
  have c1 : S (m + 2) = U (m + 1) - S (m + 1) := claim1 (m + 1)
  have c2 := claim2 m
  have c0 := claim1 m
  grind

theorem aS (j : ℕ) : a (j + 2) = S j := by
  have h : ¬ (j + 2 < 2) := by omega
  have e1 : j + 2 - 1 = j + 1 := rfl
  have e2 : j + 2 - 2 = j := rfl
  unfold a S d
  rw [if_neg h, e1, e2]
  apply sum_congr rfl
  intro k _
  have hp : (-1 : ℤ) ^ (j + 2 + k) = (-1) ^ (j + k) := by grind
  rw [hp]

theorem s0 : S 0 = 1 := by
  simp [S, d]

theorem s1 : S 1 = 2 := by rfl

theorem partI : ∀ n : ℕ, 2 ≤ n →
    a (n + 1) + 2 * (-(n : ℤ) + 1) * a n + 2 * (-(n : ℤ) + 2) * a (n - 1) = 0 := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have e : n = 2 := by omega
    subst e
    have a3 : a (2 + 1) = S 1 := aS 1
    have a2 : a 2 = S 0 := aS 0
    rw [a3, a2, s0, s1]
    norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    have a4 : a (m + 3 + 1) = S (m + 2) := aS (m + 2)
    have a3 : a (m + 3) = S (m + 1) := aS (m + 1)
    have a2 : a (m + 3 - 1) = S m := aS m
    rw [a4, a3, a2]
    push_cast
    linear_combination Srec m

end A165968Aux



namespace A165968Pair

/-- partner in the canonical pairing {2i, 2i+1}. -/
def pt (x : ℕ) : ℕ := if x % 2 = 0 then x + 1 else x - 1

theorem pt_pt (x : ℕ) : pt (pt x) = x := by
  unfold pt; split_ifs <;> omega

theorem pt_ne (x : ℕ) : pt x ≠ x := by
  unfold pt; split_ifs <;> omega

def Forb (e : Finset ℕ) : Prop := ∃ x ∈ e, pt x ∈ e

instance (e : Finset ℕ) : Decidable (Forb e) := by unfold Forb; infer_instance

def Good (V : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) ∧ (∀ x ∈ V, ∃ e ∈ P, x ∈ e) ∧ ∀ e ∈ P, ¬ Forb e

instance (V : Finset ℕ) (P : Finset (Finset ℕ)) : Decidable (Good V P) := by
  unfold Good; infer_instance

def M (V : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  ((V.powerset.filter (fun e => e.card = 2)).powerset.filter (fun P => Good V P))

theorem mem_M {V : Finset ℕ} {P : Finset (Finset ℕ)} :
    P ∈ M V ↔ (∀ e ∈ P, e ⊆ V ∧ e.card = 2) ∧ Good V P := by
  unfold M
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    have := h1 he
    simp only [mem_filter, mem_powerset] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, h2⟩
    simp only [mem_filter, mem_powerset]
    exact h1 e he

/-- fiber: the pairings containing the pair {v, w}. -/
theorem fiber (V : Finset ℕ) (v w : ℕ) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hf : pt v ≠ w) :
    ((M V).filter (fun P => ({v, w} : Finset ℕ) ∈ P)).card = (M ((V.erase v).erase w)).card := by
  have hnf : ¬ Forb ({v, w} : Finset ℕ) := by
    rintro ⟨x, hx, hpx⟩
    simp only [mem_insert, mem_singleton] at hx hpx
    rcases hx with rfl | rfl <;> rcases hpx with h | h
    · exact pt_ne _ h
    · exact hf h
    · exact hf (by rw [← h, pt_pt])
    · exact pt_ne _ h
  apply Finset.card_nbij' (fun P => P.erase {v, w}) (fun Q => insert {v, w} Q)
  · intro P hP
    simp only [coe_filter, Set.mem_ofPred_eq] at hP
    obtain ⟨hP, hvw'⟩ := hP
    simp only [mem_coe]
    rw [mem_M] at hP ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hP
    have key : ∀ e ∈ P.erase {v, w}, v ∉ e ∧ w ∉ e := by
      intro e he
      rw [mem_erase] at he
      have hd := h2 e he.2 {v, w} hvw' he.1
      constructor
      · intro hve; exact Finset.disjoint_left.mp hd hve (by simp)
      · intro hwe; exact Finset.disjoint_left.mp hd hwe (by simp)
    refine ⟨fun e he => ⟨?_, (h1 e (mem_of_mem_erase he)).2⟩, fun e he f hf' hef => h2 e
      (mem_of_mem_erase he) f (mem_of_mem_erase hf') hef, fun x hx => ?_,
      fun e he => h4 e (mem_of_mem_erase he)⟩
    · intro y hy
      have := (h1 e (mem_of_mem_erase he)).1 hy
      obtain ⟨k1, k2⟩ := key e he
      rw [mem_erase, mem_erase]
      exact ⟨fun h => k2 (h ▸ hy), fun h => k1 (h ▸ hy), this⟩
    · rw [mem_erase, mem_erase] at hx
      obtain ⟨e, he, hxe⟩ := h3 x hx.2.2
      refine ⟨e, mem_erase.mpr ⟨?_, he⟩, hxe⟩
      rintro rfl
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with h | h
      · exact hx.2.1 h
      · exact hx.1 h
  · intro Q hQ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_coe] at hQ ⊢
    refine ⟨?_, mem_insert_self _ _⟩
    rw [mem_M] at hQ ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hQ
    have sub : ∀ e ∈ Q, v ∉ e ∧ w ∉ e := by
      intro e he
      constructor
      · intro hve; have := (h1 e he).1 hve; simp at this
      · intro hwe; have := (h1 e he).1 hwe; simp at this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      rw [mem_insert] at he
      rcases he with rfl | he
      · refine ⟨?_, card_pair hvw⟩
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · exact ⟨fun y hy => mem_of_mem_erase (mem_of_mem_erase ((h1 e he).1 hy)), (h1 e he).2⟩
    · intro e he f hf' hef
      rw [mem_insert] at he hf'
      rcases he with rfl | he <;> rcases hf' with rfl | hf'
      · exact absurd rfl hef
      · rw [Finset.disjoint_left]
        intro y hy hyf
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (sub f hf').1 hyf
        · exact (sub f hf').2 hyf
      · rw [Finset.disjoint_left]
        intro y hye hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (sub e he).1 hye
        · exact (sub e he).2 hye
      · exact h2 e he f hf' hef
    · intro x hx
      by_cases hxv : x = v
      · exact ⟨{v, w}, mem_insert_self _ _, by simp [hxv]⟩
      by_cases hxw : x = w
      · exact ⟨{v, w}, mem_insert_self _ _, by simp [hxw]⟩
      obtain ⟨e, he, hxe⟩ := h3 x (by simp [hxv, hxw, hx])
      exact ⟨e, mem_insert_of_mem he, hxe⟩
    · intro e he
      rw [mem_insert] at he
      rcases he with rfl | he
      · exact hnf
      · exact h4 e he
  · intro P hP
    simp only [coe_filter, Set.mem_ofPred_eq] at hP
    exact insert_erase hP.2
  · intro Q hQ
    simp only [mem_coe] at hQ
    apply erase_insert
    intro h
    rw [mem_M] at hQ
    have := (hQ.1 _ h).1 (show v ∈ ({v, w} : Finset ℕ) by simp)
    simp at this


theorem decomp (V : Finset ℕ) (v : ℕ) (hv : v ∈ V) :
    (M V).card = ∑ w ∈ (V.erase v).erase (pt v), (M ((V.erase v).erase w)).card := by
  have hcov : M V = ((V.erase v).erase (pt v)).biUnion
      (fun w => (M V).filter (fun P => ({v, w} : Finset ℕ) ∈ P)) := by
    ext P
    simp only [mem_biUnion, mem_filter, mem_erase]
    constructor
    · intro hP
      have hP' := hP
      rw [mem_M] at hP'
      obtain ⟨h1, h2, h3, h4⟩ := hP'
      obtain ⟨e, he, hve⟩ := h3 v hv
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (h1 e he).2
      have hsub := (h1 _ he).1
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · refine ⟨y, ⟨?_, hxy.symm, hsub (by simp)⟩, hP, he⟩
        intro h; exact h4 _ he ⟨v, by simp, by rw [← h]; simp⟩
      · refine ⟨x, ⟨?_, hxy, hsub (by simp)⟩, hP, ?_⟩
        · intro h; exact h4 _ he ⟨v, by simp, by rw [← h]; simp⟩
        · rwa [Finset.pair_comm]
    · rintro ⟨w, -, hP, -⟩; exact hP
  rw [hcov, card_biUnion]
  · apply sum_congr rfl
    intro w hw
    simp only [mem_erase] at hw
    exact fiber V v w hv hw.2.2 (Ne.symm hw.2.1) (Ne.symm hw.1)
  · intro w hw w' hw' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    simp only [mem_filter] at hP hP'
    have hP0 := hP.1
    rw [mem_M] at hP0
    have hd := hP0.2.1 _ hP.2 _ hP'.2 (by
      intro h
      have : w ∈ ({v, w'} : Finset ℕ) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hw
      rcases this with h' | h'
      · exact hw.1.2 h'
      · exact hne h')
    exact Finset.disjoint_left.mp hd (by simp : v ∈ ({v, w} : Finset ℕ)) (by simp)

def fr (V : Finset ℕ) : Finset ℕ := V.filter (fun x => pt x ∉ V)

theorem mem_fr {V : Finset ℕ} {x : ℕ} : x ∈ fr V ↔ x ∈ V ∧ pt x ∉ V := by
  unfold fr; simp

def H : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (p + 2) => (2 * p + 4) * H (p + 1) + (2 * p + 2) * H p

def G0 : ℕ → ℕ
  | 0 => 1
  | (p + 1) => 2 * p * H (p - 1)

theorem H_rec (p : ℕ) : H p = G0 p + 2 * p * H (p - 1) := by
  rcases p with _ | _ | p
  · rfl
  · rfl
  · simp only [H, G0]
    have : p + 1 + 1 - 1 = p + 1 := rfl
    rw [this]
    have : p + 1 - 1 = p := rfl
    rw [this]
    ring

theorem M_empty : (M ∅).card = 1 := by decide


theorem pt_inj {x y : ℕ} (h : pt x = pt y) : x = y := by
  rw [← pt_pt x, h, pt_pt]

theorem frA (V : Finset ℕ) (hV : ∀ x ∈ V, pt x ∈ V) (v w : ℕ) (hv : v ∈ V)
    (hw : w ∈ (V.erase v).erase (pt v)) :
    fr ((V.erase v).erase w) = {pt v, pt w} := by
  simp only [mem_erase] at hw
  have e1 := pt_pt v
  have e2 := pt_pt w
  have n1 := pt_ne v
  have n2 := pt_ne w
  have hpv := hV v hv
  have hpw := hV w hw.2.2
  ext x
  simp only [mem_fr, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have := hV x h3
    by_contra hc
    apply h4
    refine ⟨?_, ?_, this⟩
    · intro h; apply hc; right; rw [← h, pt_pt]
    · intro h; apply hc; left; rw [← h, pt_pt]
  · rintro (rfl | rfl)
    · refine ⟨⟨?_, n1, hpv⟩, ?_⟩
      · intro h; exact hw.1 h.symm
      · rw [e1]; intro h; exact h.2.1 rfl
    · refine ⟨⟨n2, ?_, hpw⟩, ?_⟩
      · intro h; apply hw.1; rw [← h, e2]
      · rw [e2]; intro h; exact h.1 rfl

theorem frB (V : Finset ℕ) (v u : ℕ) (hfr : fr V = {v, u}) :
    fr ((V.erase v).erase u) = ∅ := by
  have hv : v ∈ fr V := by rw [hfr]; simp
  have hu : u ∈ fr V := by rw [hfr]; simp
  rw [mem_fr] at hv hu
  ext x
  simp only [mem_fr, mem_erase, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨h1, h2, h3⟩ h4
  have hx : x ∈ fr V := by
    rw [mem_fr]; refine ⟨h3, ?_⟩
    apply h4
    · intro h; apply hu.2; rw [← h, pt_pt]; exact h3
    · intro h; apply hv.2; rw [← h, pt_pt]; exact h3
  rw [hfr] at hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with h | h
  · exact h2 h
  · exact h1 h

theorem frC (V : Finset ℕ) (v u w : ℕ) (hfr : fr V = {v, u}) (hvu : v ≠ u)
    (hw : w ∈ (V.erase v).erase u) :
    fr ((V.erase v).erase w) = {u, pt w} := by
  have hv : v ∈ fr V := by rw [hfr]; simp
  have hu : u ∈ fr V := by rw [hfr]; simp
  rw [mem_fr] at hv hu
  simp only [mem_erase] at hw
  have hpw : pt w ∈ V := by
    by_contra hc
    have : w ∈ fr V := mem_fr.mpr ⟨hw.2.2, hc⟩
    rw [hfr] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hw.2.1 h
    · exact hw.1 h
  have e2 := pt_pt w
  have n2 := pt_ne w
  ext x
  simp only [mem_fr, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    by_cases hp : pt x ∈ V
    · by_cases hpx : pt x = w
      · right; rw [← hpx, pt_pt]
      · exfalso; apply h4; refine ⟨hpx, ?_, hp⟩
        intro h; apply hv.2; rw [← h, pt_pt]; exact h3
    · have hx : x ∈ fr V := mem_fr.mpr ⟨h3, hp⟩
      rw [hfr] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h
      · exact absurd h h2
      · left; exact h
  · rintro (rfl | rfl)
    · refine ⟨⟨fun h => hw.1 h.symm, Ne.symm hvu, hu.1⟩, fun h => hu.2 h.2.2⟩
    · refine ⟨⟨n2, ?_, hpw⟩, ?_⟩
      · intro h; apply hv.2; rw [← h, e2]; exact hw.2.2
      · rw [e2]; intro h; exact h.1 rfl


theorem core (N : ℕ) : ∀ V : Finset ℕ, V.card = N → ∀ p : ℕ,
    ((fr V).card = 0 → V.card = 2 * p → (M V).card = G0 p) ∧
    ((fr V).card = 2 → V.card = 2 * p + 2 → (M V).card = H p) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V hVN p
  constructor
  · intro h0 hc
    have hV : ∀ x ∈ V, pt x ∈ V := by
      intro x hx
      by_contra h
      have : x ∈ fr V := mem_fr.mpr ⟨hx, h⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at this
      simp at this
    rcases p with _ | p
    · rw [Finset.card_eq_zero.mp (by omega : V.card = 0), M_empty]; rfl
    · obtain ⟨v, hv⟩ : V.Nonempty := by
        rw [← Finset.card_pos]; omega
      rw [decomp V v hv]
      have hW : ((V.erase v).erase (pt v)).card = 2 * p := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨pt_ne v, hV v hv⟩), card_erase_of_mem hv]
        omega
      have hterm : ∀ w ∈ (V.erase v).erase (pt v),
          (M ((V.erase v).erase w)).card = H (p - 1) := by
        intro w hw
        have hwp : 1 ≤ p := by
          have : 0 < ((V.erase v).erase (pt v)).card := Finset.card_pos.mpr ⟨w, hw⟩
          omega
        have hw' := hw
        simp only [mem_erase] at hw'
        have hcard : ((V.erase v).erase w).card = 2 * (p - 1) + 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hw'.2.1, hw'.2.2⟩), card_erase_of_mem hv]
          omega
        have hfr := frA V hV v w hv hw
        have hne : pt v ≠ pt w := fun h => hw'.2.1 (pt_inj h).symm
        have hfr2 : (fr ((V.erase v).erase w)).card = 2 := by
          rw [hfr, card_pair hne]
        exact (ih _ (by omega) _ rfl (p - 1)).2 hfr2 hcard
      rw [sum_congr rfl hterm, sum_const, hW, smul_eq_mul]
      rfl
  · intro h2 hc
    obtain ⟨v, u, hvu, hfr⟩ := Finset.card_eq_two.mp h2
    have hv : v ∈ fr V := by rw [hfr]; simp
    have hu : u ∈ fr V := by rw [hfr]; simp
    rw [mem_fr] at hv hu
    rw [decomp V v hv.1]
    have hpv : pt v ∉ V.erase v := fun h => hv.2 (mem_of_mem_erase h)
    rw [Finset.erase_eq_of_notMem hpv]
    have huV : u ∈ V.erase v := mem_erase.mpr ⟨Ne.symm hvu, hu.1⟩
    rw [← add_sum_erase _ _ huV]
    have hcu : ((V.erase v).erase u).card = 2 * p := by
      rw [card_erase_of_mem huV, card_erase_of_mem hv.1]; omega
    have t1 : (M ((V.erase v).erase u)).card = G0 p := by
      have := frB V v u hfr
      exact (ih _ (by omega) _ rfl p).1 (by rw [this]; rfl) hcu
    have hterm : ∀ w ∈ (V.erase v).erase u,
        (M ((V.erase v).erase w)).card = H (p - 1) := by
      intro w hw
      have hwp : 1 ≤ p := by
        have : 0 < ((V.erase v).erase u).card := Finset.card_pos.mpr ⟨w, hw⟩
        omega
      have hw' := hw
      simp only [mem_erase] at hw'
      have hcard : ((V.erase v).erase w).card = 2 * (p - 1) + 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hw'.2.1, hw'.2.2⟩), card_erase_of_mem hv.1]
        omega
      have hfr' := frC V v u w hfr hvu hw
      have hne : u ≠ pt w := by
        intro h; apply hu.2; rw [h, pt_pt]; exact hw'.2.2
      have hfr2 : (fr ((V.erase v).erase w)).card = 2 := by
        rw [hfr', card_pair hne]
      exact (ih _ (by omega) _ rfl (p - 1)).2 hfr2 hcard
    rw [sum_congr rfl hterm, sum_const, hcu, smul_eq_mul, t1, H_rec p]


theorem canon_iff (n : ℕ) (e : Finset ℕ) (he : e ⊆ range (2 * n)) (hc : e.card = 2) :
    e ∈ OMA.S_oeis_a165968_c2.canonical n ↔ Forb e := by
  unfold OMA.S_oeis_a165968_c2.canonical Forb
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, -, rfl⟩
    refine ⟨2 * i, by simp, ?_⟩
    have : pt (2 * i) = 2 * i + 1 := by unfold pt; split_ifs <;> omega
    rw [this]; simp
  · rintro ⟨x, hx, hpx⟩
    have hxe : e = {x, pt x} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · rw [hc, card_pair (pt_ne x).symm]
    have hxn : x < 2 * n := mem_range.mp (he hx)
    refine ⟨x / 2, by omega, ?_⟩
    rw [hxe]
    unfold pt
    split_ifs with h
    · have e1 : 2 * (x / 2) = x := by omega
      rw [e1]
    · have e1 : 2 * (x / 2) = x - 1 := by omega
      have e2 : x - 1 + 1 = x := by omega
      rw [e1, e2, Finset.pair_comm]

theorem count_eq (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_oeis_a165968_c2.pairingCount n = (M (((range (2 * n)).erase 0).erase 2)).card := by
  rw [← fiber (range (2 * n)) 0 2 (by simp; omega) (by simp; omega) (by omega)
    (by unfold pt; simp)]
  unfold OMA.S_oeis_a165968_c2.pairingCount
  congr 1
  ext P
  unfold OMA.S_oeis_a165968_c2.pairings
  simp only [mem_filter, mem_powerset]
  rw [mem_M]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    have h1' : ∀ e ∈ P, e ⊆ range (2 * n) ∧ e.card = 2 := by
      intro e he
      have := h1 he
      simp only [mem_filter, mem_powerset] at this
      exact this
    have h3' : ∀ x ∈ range (2 * n), ∃ e ∈ P, x ∈ e := by
      intro x hx; rw [← h3, mem_biUnion] at hx; exact hx
    refine ⟨⟨h1', h2, h3', fun e he hf => ?_⟩, h5⟩
    exact Finset.disjoint_left.mp h4 he ((canon_iff n e (h1' e he).1 (h1' e he).2).mpr hf)
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨⟨fun e he => ?_, h2, ?_⟩, ?_, h5⟩
    · simp only [mem_filter, mem_powerset]; exact h1 e he
    · ext x
      rw [mem_biUnion]
      constructor
      · rintro ⟨e, he, hx⟩; exact (h1 e he).1 hx
      · intro hx; exact h3 x hx
    · rw [Finset.disjoint_left]
      intro e he hc
      exact h4 e he ((canon_iff n e (h1 e he).1 (h1 e he).2).mp hc)

theorem frV (n : ℕ) (hn : 2 ≤ n) : fr (((range (2 * n)).erase 0).erase 2) = {1, 3} := by
  ext x
  simp only [mem_fr, mem_erase, mem_range, mem_insert, mem_singleton]
  unfold pt
  split_ifs <;> omega

theorem cardV (n : ℕ) (hn : 2 ≤ n) :
    (((range (2 * n)).erase 0).erase 2).card = 2 * (n - 2) + 2 := by
  rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (by simp; omega), card_range]
  omega

theorem count_H (n : ℕ) (hn : 2 ≤ n) : OMA.S_oeis_a165968_c2.pairingCount n = H (n - 2) := by
  rw [count_eq n hn]
  exact (core _ _ rfl (n - 2)).2 (by rw [frV n hn]; rfl) (cardV n hn)

theorem count_one : OMA.S_oeis_a165968_c2.pairingCount 1 = 0 := by
  unfold OMA.S_oeis_a165968_c2.pairingCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P hP h
  unfold OMA.S_oeis_a165968_c2.pairings at hP
  simp only [mem_filter, mem_powerset] at hP
  have := hP.1 h.2
  simp only [mem_filter, mem_powerset] at this
  have h2 := this.1 (show 2 ∈ ({0, 2} : Finset ℕ) by simp)
  simp at h2


theorem H_S (p : ℕ) : (H p : ℤ) = A165968Aux.S p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  rcases p with _ | _ | p
  · rw [A165968Aux.s0]; rfl
  · rw [A165968Aux.s1]; rfl
  · rw [A165968Aux.Srec p, ← ih p (by omega), ← ih (p + 1) (by omega)]
    simp only [H]
    push_cast
    ring

theorem partII : ∀ n : ℕ, 1 ≤ n →
    (OMA.S_oeis_a165968_c2.pairingCount n : ℤ) = OMA.S_oeis_a165968_c2.a n := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have e : n = 1 := by omega
    subst e
    rw [count_one]
    simp [OMA.S_oeis_a165968_c2.a]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [count_H _ h, A165968Aux.aS m]
    have : m + 2 - 2 = m := by omega
    rw [this, H_S]

end A165968Pair

theorem OMA.solution : type_of% @OMA.S_oeis_a165968_c2.main := by
  refine ⟨A165968Aux.partI, A165968Pair.partII, ?_⟩
  intro n hn
  rw [A165968Pair.partII (n + 1) (by omega), A165968Pair.partII n (by omega),
    A165968Pair.partII (n - 1) (by omega)]
  exact A165968Aux.partI n hn
