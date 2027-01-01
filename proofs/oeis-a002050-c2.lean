import OMAStatements.S_oeis_a002050_c2
import Mathlib

/-
Route. The eventual periodicity is the parent's proof (@rexmhall09, pull request 10910, as shortened
by @broniu155, pull request 201449), copied into the namespace Parent below with its final theorem as
the private lemma parent_period. The count: a chain C of j faces of the simplex on Fin n is coded by the
function sending a vertex x to the number of faces of C that miss x, a function to Fin (j + 1) that takes
every value below j (the face of rank i of C is the set of vertices with value below i). So the chains
with j faces are as many as such functions, F n (j + 1) j. Splitting on the value at one point and on
whether a required value is missed gives the recursion F (n + 1) b k = b F n b k + k F n (b - 1) (k - 1).
The sum U n b k of binomial(n, m) j! S(m, k) (b - k)^(n - m) satisfies the same recursion by the Stirling
recursion (the parent's weighted_succ), so F = U; at b = j + 1 this is the parent's transformed n j, and
summing over j gives a n.
-/

namespace OMA.P_oeis_a002050_c2.Parent

open Finset OMA.S_oeis_a002050_c2

/-- The count of ordered partitions into a fixed number of blocks. -/
def weighted (n j : ℕ) : ℕ := j.factorial * Nat.stirlingSecond n j

/-- The binomial transform for one fixed number of blocks. -/
def transformed (n j : ℕ) : ℕ := ∑ k ∈ Icc 1 n, n.choose k * weighted k j

/-- The Stirling recursion in ordered-block form. -/
lemma weighted_succ (n j : ℕ) :
    weighted (n + 1) j = j * weighted n j + j * weighted n (j - 1) := by
  cases j with
  | zero => simp [weighted]
  | succ j =>
    simp only [weighted, Nat.stirlingSecond_succ_succ, Nat.add_sub_cancel_right]
    rw [Nat.factorial_succ j]
    ring

/-- Multiplication by x splits according to whether a distinguished position is already chosen. -/
lemma choose_weight (x j : ℕ) (hj : j ≤ x) :
    x * x.choose j = j * x.choose j + (j + 1) * x.choose (j + 1) := by
  rw [mul_comm (j + 1), Nat.choose_succ_right_eq, mul_comm (x.choose j), ← add_mul]
  rw [Nat.add_sub_of_le hj]

/-- Ordinary powers expand in the ordered-block counts. -/
lemma power_expansion (x n : ℕ) :
    x ^ n = ∑ j ∈ range (x + 1), x.choose j * weighted n j := by
  induction n with
  | zero =>
    rw [pow_zero, sum_range_succ']
    simp [weighted]
  | succ n ih =>
    have hshift :
        (∑ j ∈ range (x + 1), (j + 1) * x.choose (j + 1) * weighted n j) =
        ∑ j ∈ range (x + 1), j * x.choose j * weighted n (j - 1) := by
      rw [sum_range_succ, sum_range_succ' (f := fun j => j * x.choose j * weighted n (j - 1))]
      simp
    calc
      x ^ (n + 1) =
          ∑ j ∈ range (x + 1),
            (j * x.choose j * weighted n j + (j + 1) * x.choose (j + 1) * weighted n j) := by
        rw [pow_succ', ih, mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← add_mul, ← choose_weight x j (by simpa using hj), mul_assoc]
      _ = ∑ j ∈ range (x + 1), x.choose j * weighted (n + 1) j := by
        rw [sum_add_distrib, hshift, ← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        rw [weighted_succ]
        ring

/-- Binomial expansion after the transform gives a triangular system with unit diagonal. -/
lemma triangular (n x : ℕ) :
    (∑ j ∈ range (x + 1), x.choose j * transformed n j) + 1 = (x + 1) ^ n := by
  have hbin : (∑ k ∈ Icc 1 n, n.choose k * x ^ k) + 1 = (x + 1) ^ n := by
    have hI : (range (n + 1)).erase 0 = Icc 1 n := by
      ext k
      simp only [mem_erase, mem_range, mem_Icc]
      omega
    have h := sum_erase_add (s := range (n + 1)) (a := 0)
      (f := fun k => n.choose k * x ^ k) (by simp)
    rw [hI] at h
    simpa [add_pow, mul_comm] using h
  convert hbin using 2
  simp only [transformed, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [power_expansion x k, mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

/-- Beyond exponent m, powers have period Euler's totient modulo m. -/
lemma eventual_power (m x n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    x ^ (n + m.totient) ≡ x ^ n [MOD m] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpm
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
  by_cases hpx : p ∣ x
  · have hk : k ≤ n := Nat.lt_two_pow_self.le.trans <|
      (Nat.pow_le_pow_left hp.two_le k).trans <| (Nat.le_of_dvd hm hpm).trans hn
    have hd (r : ℕ) (hr : k ≤ r) : x ^ r ≡ 0 [MOD p ^ k] :=
      Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hpx r))
    exact (hd _ (by omega)).trans (hd _ hk).symm
  · obtain ⟨q, hq⟩ := Nat.totient_dvd_of_dvd hpm
    rw [pow_add, hq, pow_mul]
    have hc := (hp.coprime_iff_not_dvd.mpr hpx).symm.pow_right k
    simpa using (Nat.ModEq.refl (x ^ n)).mul ((Nat.ModEq.pow_totient hc).pow q)

/-- Unit diagonal lets us recover the eventual period of every transformed block count. -/
lemma transform_period (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) (j : ℕ) :
    (transformed (n + m.totient) j : ZMod m) = (transformed n j : ZMod m) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have h₁ := congrArg (fun z : ℕ => (z : ZMod m)) (triangular (n + m.totient) j)
    have h₂ := congrArg (fun z : ℕ => (z : ZMod m)) (triangular n j)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_mul,
      sum_range_succ, Nat.choose_self, one_mul] at h₁ h₂
    have hs : (∑ i ∈ range j, (j.choose i : ZMod m) * transformed (n + m.totient) i) =
        ∑ i ∈ range j, (j.choose i : ZMod m) * transformed n i := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi)]
    have hp := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eventual_power m (j + 1) n hm hn)
    rw [hs, hp, ← h₂] at h₁
    exact add_left_cancel (add_right_cancel h₁)

/-- The factorial cuts the sum off at m fixed block counts. -/
lemma truncate (m n : ℕ) (hm : 0 < m) :
    (orderedBell n : ZMod m) = ∑ j ∈ range m, (weighted n j : ZMod m) := by
  simp only [orderedBell, Nat.cast_sum]
  let f : ℕ → ZMod m := fun j => weighted n j
  change (∑ j ∈ range (n + 1), f j) = ∑ j ∈ range m, f j
  refine (sum_subset (range_mono (le_max_left _ m)) ?_).trans
    (sum_subset (range_mono (le_max_right (n+1) _)) ?_).symm
  · intro j _ hj
    simp [f, weighted, Nat.stirlingSecond_eq_zero_of_lt (by simpa using hj : n < j)]
  · intro j _ hj
    simp [f, weighted, (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.dvd_factorial hm (by simpa using hj))]

/-- After truncation the sequence is the sum of the transformed block counts. -/
lemma cast_sequence (m n : ℕ) (hm : 0 < m) :
    (a n : ZMod m) = ∑ j ∈ range m, (transformed n j : ZMod m) := by
  simp only [a, transformed, Nat.cast_sum, Nat.cast_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [truncate m k hm, mul_sum]


/-- The parent's final theorem (eventual period of a), as a private lemma. -/
private lemma parent_period : ∀ m : ℕ, 0 < m →
    ∃ p N : ℕ, 0 < p ∧ p ∣ m.totient ∧
      ∀ n ≥ N, Nat.ModEq m (a (n + p)) (a n) := by
  intro m hm
  refine ⟨m.totient, m, Nat.totient_pos.mpr hm, dvd_rfl, ?_⟩
  intro n hn
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [cast_sequence m _ hm, cast_sequence m _ hm]
  exact Finset.sum_congr rfl (fun j _ => transform_period m n hm hn j)

end OMA.P_oeis_a002050_c2.Parent

namespace OMA.P_oeis_a002050_c2.Count
open Finset OMA.S_oeis_a002050_c2 OMA.P_oeis_a002050_c2.Parent

/-! Counting functions whose range contains a given set of values. -/


/-- Functions `Fin n → β` whose range contains `R`. -/
def cnt (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (R : Finset β) : ℕ :=
  (univ.filter (fun f : Fin n → β => ∀ r ∈ R, ∃ x, f x = r)).card

lemma cnt_equiv (n : ℕ) {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : β ≃ γ) (R : Finset β) (S : Finset γ) (h : ∀ x, x ∈ R ↔ e x ∈ S) :
    cnt n β R = cnt n γ S := by
  unfold cnt
  apply card_equiv ((Equiv.refl (Fin n)).arrowCongr e)
  intro f
  simp only [mem_filter, mem_univ, true_and, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Function.comp_apply, Equiv.refl_apply]
  constructor
  · intro hf s hs
    obtain ⟨x, hx⟩ := hf (e.symm s) ((h _).mpr (by simpa using hs))
    exact ⟨x, by rw [hx]; simp⟩
  · intro hf r hr
    obtain ⟨x, hx⟩ := hf (e r) ((h r).mp hr)
    exact ⟨x, e.injective hx⟩

lemma cnt_congr (n : ℕ) {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (R : Finset β) (S : Finset γ) (h1 : Fintype.card β = Fintype.card γ) (h2 : R.card = S.card) :
    cnt n β R = cnt n γ S := by
  have e1 : {x // x ∈ R} ≃ {y // y ∈ S} := Fintype.equivOfCardEq (by simp [h2])
  have e2 : {x // ¬ x ∈ R} ≃ {y // ¬ y ∈ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [h1, h2])
  let e : β ≃ γ := (Equiv.sumCompl (· ∈ R)).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  apply cnt_equiv n e
  intro x
  by_cases hx : x ∈ R
  · simp only [hx, true_iff, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).2
  · simp only [hx, false_iff, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (e2 ⟨x, hx⟩).2

lemma cnt_cons (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (R : Finset β) :
    cnt (n + 1) β R = ∑ v : β, cnt n β (R.erase v) := by
  unfold cnt
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (n + 1) → β => f 0) (t := univ)
    (by intro _ _; simp)]
  apply sum_congr rfl
  intro v _
  apply card_nbij' (fun f => Fin.tail f) (fun g => Fin.cons v g)
  · intro f hf
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro r hr
    obtain ⟨x, hx⟩ := hf.1 r (mem_of_mem_erase hr)
    refine Fin.cases (fun h0 => ?_) (fun i hi => ⟨i, hi⟩) x hx
    exact absurd (hf.2 ▸ h0).symm (ne_of_mem_erase hr)
  · intro g hg
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    refine ⟨fun r hr => ?_, by simp⟩
    by_cases hrv : r = v
    · exact ⟨0, by simp [hrv]⟩
    · obtain ⟨x, hx⟩ := hg r (mem_erase.mpr ⟨hrv, hr⟩)
      exact ⟨x.succ, by simp [hx]⟩
  · intro f hf
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only
    rw [← hf.2]; exact Fin.cons_self_tail f
  · intro g _
    simp

lemma cnt_miss (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (R : Finset β) (v : β) (hv : v ∈ R) :
    cnt n β (R.erase v) = cnt n β R + cnt n {y // y ≠ v} ((R.erase v).subtype (· ≠ v)) := by
  unfold cnt
  rw [← card_filter_add_card_filter_not (fun f : Fin n → β => ∃ x, f x = v)]
  congr 1
  · congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ r hr
      by_cases hrv : r = v
      · exact hrv ▸ h2
      · exact h1 r (mem_erase.mpr ⟨hrv, hr⟩)
    · intro h
      exact ⟨fun r hr => h r (mem_of_mem_erase hr), h v hv⟩
  · symm
    apply card_bij (fun (g : Fin n → {y // y ≠ v}) _ => fun x => (g x).1)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      refine ⟨fun r hr => ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hg ⟨r, ne_of_mem_erase hr⟩ (by simpa using hr)
        exact ⟨x, by rw [hx]⟩
      · rintro ⟨x, hx⟩; exact (g x).2 hx
    · intro g1 _ g2 _ h
      funext x
      exact Subtype.ext (congrFun h x)
    · intro f hf
      simp only [mem_filter, mem_univ, true_and, not_exists] at hf
      refine ⟨fun x => ⟨f x, hf.2 x⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      intro r hr
      obtain ⟨x, hx⟩ := hf.1 r.1 (by simpa using hr)
      exact ⟨x, Subtype.ext hx⟩

/-- The first `k` values of `Fin b` are required. -/
def F (n b k : ℕ) : ℕ := cnt n (Fin b) (univ.filter (fun i : Fin b => (i : ℕ) < k))

lemma card_req (b k : ℕ) (hk : k ≤ b) : (univ.filter (fun i : Fin b => (i : ℕ) < k)).card = k := by
  rw [Fin.card_filter_val_lt]; omega

lemma cnt_eq_F (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (R : Finset β) :
    cnt n β R = F n (Fintype.card β) R.card := by
  unfold F
  apply cnt_congr
  · simp
  · rw [card_req _ _ (by simpa using R.card_le_univ)]

lemma F_succ (n b k : ℕ) (hk : k ≤ b) (hk1 : 1 ≤ k) :
    F (n + 1) b k = b * F n b k + k * F n (b - 1) (k - 1) := by
  set R := univ.filter (fun i : Fin b => (i : ℕ) < k) with hR
  have hRc : R.card = k := card_req b k hk
  have hL : F (n + 1) b k = cnt (n + 1) (Fin b) R := rfl
  have hF : F n b k = cnt n (Fin b) R := rfl
  rw [hL, cnt_cons, ← sum_filter_add_sum_filter_not univ (· ∈ R)]
  have hbv : ∀ v : Fin b, Fintype.card {y // y ≠ v} = b - 1 := by intro v; simp
  have h1 : ∀ v ∈ univ.filter (· ∈ R), cnt n (Fin b) (R.erase v) = F n b k + F n (b - 1) (k - 1) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [cnt_miss _ _ _ v hv, cnt_eq_F n (Fin b) R, cnt_eq_F n {y // y ≠ v}, hbv, hRc,
      card_subtype, filter_true_of_mem (fun x hx => ne_of_mem_erase hx), card_erase_of_mem hv, hRc,
      Fintype.card_fin]
  have h2 : ∀ v ∈ univ.filter (fun v => ¬ v ∈ R), cnt n (Fin b) (R.erase v) = F n b k := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    rw [erase_eq_of_notMem hv, cnt_eq_F, hRc, Fintype.card_fin]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have hc1 : (univ.filter (· ∈ R)).card = k := by rw [filter_mem_eq_inter, univ_inter, hRc]
  have hc3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin b))) (· ∈ R)
  rw [card_univ, Fintype.card_fin] at hc3
  have hc2 : (univ.filter (fun v => ¬ v ∈ R)).card = b - k := by omega
  rw [hc1, hc2]
  have e : b = k + (b - k) := by omega
  calc _ = (k + (b - k)) * F n b k + k * F n (b - 1) (k - 1) := by ring
    _ = _ := by rw [← e]

lemma F_k0 (m b : ℕ) : F m b 0 = b ^ m := by
  unfold F cnt
  calc _ = (univ : Finset (Fin m → Fin b)).card := by congr 1; ext f; simp
    _ = b ^ m := by simp

lemma F_succ_zero (n b : ℕ) : F (n + 1) b 0 = b * F n b 0 := by
  rw [F_k0, F_k0, pow_succ, mul_comm]

lemma F_zero (b k : ℕ) (hk : k ≤ b) : F 0 b k = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; rw [F_k0]; simp
  · unfold F cnt
    have h' : ∀ f : Fin 0 → Fin b, ¬ (∀ r ∈ (univ.filter (fun i : Fin b => (i : ℕ) < k)), ∃ x, f x = r) := by
      intro f hf
      obtain ⟨x, _⟩ := hf ⟨0, by omega⟩ (by simp; omega)
      exact x.elim0
    simp only [h', filter_false, card_empty]


lemma binom_shift (φ : ℕ → ℕ) (c n : ℕ) :
    ∑ m ∈ range (n + 2), (n + 1).choose m * φ m * c ^ (n + 1 - m) =
      c * ∑ m ∈ range (n + 1), n.choose m * φ m * c ^ (n - m) +
      ∑ m ∈ range (n + 1), n.choose m * φ (m + 1) * c ^ (n - m) := by
  have h1 : ∑ m ∈ range (n + 2), n.choose m * φ m * c ^ (n + 1 - m) =
      c * ∑ m ∈ range (n + 1), n.choose m * φ m * c ^ (n - m) := by
    rw [sum_range_succ, Nat.choose_succ_self, zero_mul, zero_mul, add_zero, mul_sum]
    apply sum_congr rfl
    intro m hm
    have : n + 1 - m = (n - m) + 1 := by have := mem_range.mp hm; omega
    rw [this, pow_succ]; ring
  rw [← h1, sum_range_succ' (fun m => (n + 1).choose m * φ m * c ^ (n + 1 - m)),
    sum_range_succ' (fun m => n.choose m * φ m * c ^ (n + 1 - m))]
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.add_sub_add_right]
  ring

def U (n b k : ℕ) : ℕ := ∑ m ∈ range (n + 1), n.choose m * weighted m k * (b - k) ^ (n - m)

lemma U_succ (n b k : ℕ) (hk : k ≤ b) (hk1 : 1 ≤ k) :
    U (n + 1) b k = b * U n b k + k * U n (b - 1) (k - 1) := by
  unfold U
  rw [binom_shift (fun m => weighted m k) (b - k) n]
  simp only [weighted_succ, mul_add, add_mul, sum_add_distrib]
  have e : b - 1 - (k - 1) = b - k := by omega
  rw [e]
  have e2 : b = (b - k) + k := by omega
  have hA : ∑ m ∈ range (n + 1), n.choose m * (k * weighted m k) * (b - k) ^ (n - m)
      = k * ∑ m ∈ range (n + 1), n.choose m * weighted m k * (b - k) ^ (n - m) := by
    rw [mul_sum]; apply sum_congr rfl; intro m _; ring
  have hB : ∑ m ∈ range (n + 1), n.choose m * (k * weighted m (k - 1)) * (b - k) ^ (n - m)
      = k * ∑ m ∈ range (n + 1), n.choose m * weighted m (k - 1) * (b - k) ^ (n - m) := by
    rw [mul_sum]; apply sum_congr rfl; intro m _; ring
  rw [hA, hB]
  have e3 : ∀ X : ℕ, b * X = (b - k) * X + k * X := fun X => by rw [← add_mul, ← e2]
  rw [e3]
  ring

lemma U_succ0 (n b : ℕ) : U (n + 1) b 0 = b * U n b 0 := by
  unfold U
  rw [binom_shift (fun m => weighted m 0) (b - 0) n]
  simp [weighted_succ]

lemma U_zero (b k : ℕ) : U 0 b k = if k = 0 then 1 else 0 := by
  unfold U
  cases k with
  | zero => simp [weighted]
  | succ k => simp [weighted]


section
variable {n : ℕ}



abbrev IsCh (C : Finset (Finset (Fin n))) : Prop := ∀ s ∈ C, ∀ t ∈ C, s ⊆ t ∨ t ⊆ s

def rk (C : Finset (Finset (Fin n))) (x : Fin n) : ℕ := (C.filter (fun t => x ∉ t)).card
def rank (C : Finset (Finset (Fin n))) (s : Finset (Fin n)) : ℕ := (C.filter (fun t => t ⊆ s)).card

lemma key {C : Finset (Finset (Fin n))} (hC : IsCh C) {s : Finset (Fin n)} (hs : s ∈ C) (x : Fin n) :
    x ∈ s ↔ rk C x < rank C s := by
  constructor
  · intro hx
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨s, by simp [hs], by simp [hx]⟩
    · intro t ht
      simp only [mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      rcases hC s hs t ht.1 with h | h
      · exact absurd (h hx) ht.2
      · exact h
  · intro h
    by_contra hx
    have : C.filter (fun t => t ⊆ s) ⊆ C.filter (fun t => x ∉ t) := by
      intro t ht
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1, fun hxt => hx (ht.2 hxt)⟩
    exact absurd (card_le_card this) (not_le.mpr h)

lemma rank_mono {C : Finset (Finset (Fin n))} {s s' : Finset (Fin n)} (h : s ⊆ s') :
    rank C s ≤ rank C s' :=
  card_le_card (by intro t ht; simp only [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans h⟩)

lemma rank_inj {C : Finset (Finset (Fin n))} (hC : IsCh C) {s s' : Finset (Fin n)} (hs : s ∈ C)
    (hs' : s' ∈ C) (h : rank C s = rank C s') : s = s' := by
  have aux : ∀ {s s' : Finset (Fin n)}, s ∈ C → s' ∈ C → s ⊆ s' → rank C s = rank C s' → s = s' := by
    intro s s' hs hs' hss h
    by_contra hne
    have : C.filter (fun t => t ⊆ s) ⊂ C.filter (fun t => t ⊆ s') := by
      rw [ssubset_iff_of_subset (by
        intro t ht; simp only [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.trans hss⟩)]
      refine ⟨s', by simp [hs'], ?_⟩
      simp only [mem_filter, not_and]
      intro _ h'
      exact hne (subset_antisymm hss h')
    exact absurd h (ne_of_lt (card_lt_card this))
  rcases hC s hs s' hs' with h1 | h1
  · exact aux hs hs' h1 h
  · exact (aux hs' hs h1 h.symm).symm

lemma rank_pos {C : Finset (Finset (Fin n))} {s : Finset (Fin n)} (hs : s ∈ C) : 1 ≤ rank C s :=
  card_pos.mpr ⟨s, by simp [hs]⟩

lemma rank_le {C : Finset (Finset (Fin n))} {s : Finset (Fin n)} : rank C s ≤ C.card :=
  card_filter_le _ _

lemma rk_le {C : Finset (Finset (Fin n))} (x : Fin n) : rk C x ≤ C.card := card_filter_le _ _

lemma rank_surj {C : Finset (Finset (Fin n))} (hC : IsCh C) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ C.card) :
    ∃ s ∈ C, rank C s = i := by
  have himg : C.image (rank C) = Icc 1 C.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_image] at hi
      obtain ⟨s, hs, rfl⟩ := hi
      simp [mem_Icc, rank_pos hs, rank_le]
    · rw [card_image_of_injOn (fun s hs s' hs' h => rank_inj hC hs hs' h)]
      simp
  have : i ∈ C.image (rank C) := by rw [himg]; simp [hi1, hi2]
  simpa using this

lemma rk_hits {C : Finset (Finset (Fin n))} (hC : IsCh C) (hne : ∀ s ∈ C, s.Nonempty) {i : ℕ}
    (hi : i < C.card) : ∃ x, rk C x = i := by
  obtain ⟨s', hs', hr'⟩ := rank_surj hC (i := i + 1) (by omega) (by omega)
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · obtain ⟨x, hx⟩ := hne s' hs'
    exact ⟨x, by have := (key hC hs' x).mp hx; omega⟩
  · obtain ⟨s, hs, hr⟩ := rank_surj hC (i := i) hpos (by omega)
    have : ¬ s' ⊆ s := fun h => by have := rank_mono (C := C) h; omega
    obtain ⟨x, hx1, hx2⟩ := not_subset.mp this
    refine ⟨x, ?_⟩
    have a1 := (key hC hs' x).mp hx1
    have a2 := mt (key hC hs x).mpr hx2
    omega

def ofF {j : ℕ} (g : Fin n → Fin (j + 1)) : Finset (Finset (Fin n)) :=
  (Icc 1 j).image (fun i => univ.filter (fun y => (g y : ℕ) < i))

def Hit {j : ℕ} (g : Fin n → Fin (j + 1)) : Prop := ∀ i : ℕ, i < j → ∃ x, (g x : ℕ) = i

lemma lev_inj {j : ℕ} {g : Fin n → Fin (j + 1)} (hg : Hit g) :
    Set.InjOn (fun i => univ.filter (fun y => (g y : ℕ) < i)) (Icc 1 j : Set ℕ) := by
  intro i hi i' hi' h
  have h' : univ.filter (fun y => (g y : ℕ) < i) = univ.filter (fun y => (g y : ℕ) < i') := h
  simp only [coe_Icc, Set.mem_Icc] at hi hi'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx⟩ := hg i (by omega)
    have : x ∈ univ.filter (fun y => (g y : ℕ) < i') := by simp; omega
    rw [← h'] at this; simp at this; omega
  · obtain ⟨x, hx⟩ := hg i' (by omega)
    have : x ∈ univ.filter (fun y => (g y : ℕ) < i) := by simp; omega
    rw [h'] at this; simp at this; omega

lemma ofF_card {j : ℕ} {g : Fin n → Fin (j + 1)} (hg : Hit g) : (ofF g).card = j := by
  unfold ofF; rw [card_image_of_injOn (lev_inj hg)]; simp

lemma ofF_chain {j : ℕ} (g : Fin n → Fin (j + 1)) : IsCh (ofF g) := by
  intro s hs t ht
  simp only [ofF, mem_image] at hs ht
  obtain ⟨i, _, rfl⟩ := hs
  obtain ⟨i', _, rfl⟩ := ht
  rcases le_total i i' with h | h
  · left; intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; omega
  · right; intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; omega

lemma ofF_ne {j : ℕ} {g : Fin n → Fin (j + 1)} (hg : Hit g) : ∀ s ∈ ofF g, s.Nonempty := by
  intro s hs
  simp only [ofF, mem_image, mem_Icc] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  obtain ⟨x, hx⟩ := hg 0 (by omega)
  exact ⟨x, by simp; omega⟩

lemma rk_ofF {j : ℕ} {g : Fin n → Fin (j + 1)} (hg : Hit g) (x : Fin n) : rk (ofF g) x = g x := by
  unfold rk ofF
  rw [filter_image, card_image_of_injOn
    ((lev_inj hg).mono (fun a ha => mem_coe.mpr (mem_filter.mp (mem_coe.mp ha)).1))]
  have : (Icc 1 j).filter (fun i => x ∉ univ.filter (fun y => (g y : ℕ) < i)) = Icc 1 (g x : ℕ) := by
    ext i; simp only [mem_filter, mem_Icc, mem_univ, true_and, not_lt]; have := (g x).isLt; omega
  rw [this]; simp

def chainsJ (n j : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter (fun C : Finset (Finset (Fin n)) => (∀ s ∈ C, s.Nonempty) ∧ IsCh C ∧ C.card = j)

def funcsJ (n j : ℕ) : Finset (Fin n → Fin (j + 1)) :=
  univ.filter (fun g : Fin n → Fin (j + 1) =>
    ∀ r ∈ (univ.filter (fun i : Fin (j + 1) => (i : ℕ) < j)), ∃ x, g x = r)

lemma hit_iff {j : ℕ} (g : Fin n → Fin (j + 1)) :
    Hit g ↔ ∀ r ∈ (univ.filter (fun i : Fin (j + 1) => (i : ℕ) < j)), ∃ x, g x = r := by
  constructor
  · intro h r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨x, hx⟩ := h r hr
    exact ⟨x, Fin.ext hx⟩
  · intro h i hi
    obtain ⟨x, hx⟩ := h ⟨i, by omega⟩ (by simp [hi])
    exact ⟨x, by rw [hx]⟩

lemma chains_count (n j : ℕ) : (chainsJ n j).card = (funcsJ n j).card := by
  symm
  apply card_bij (fun g _ => ofF g)
  · intro g hg
    replace hg : Hit g := (hit_iff g).mpr (mem_filter.mp hg).2
    simp only [chainsJ, mem_filter, mem_univ, true_and]
    exact ⟨ofF_ne hg, ofF_chain g, ofF_card hg⟩
  · intro g1 h1 g2 h2 h
    replace h1 : Hit g1 := (hit_iff g1).mpr (mem_filter.mp h1).2
    replace h2 : Hit g2 := (hit_iff g2).mpr (mem_filter.mp h2).2
    funext x
    apply Fin.ext
    rw [← rk_ofF h1 x, ← rk_ofF h2 x, h]
  · intro C hC
    simp only [chainsJ, mem_filter, mem_univ, true_and] at hC
    obtain ⟨hne, hch, hcard⟩ := hC
    let g : Fin n → Fin (j + 1) := fun x => ⟨rk C x, by have := rk_le (C := C) x; omega⟩
    have hg : Hit g := by
      intro i hi
      obtain ⟨x, hx⟩ := rk_hits hch hne (i := i) (by omega)
      exact ⟨x, hx⟩
    refine ⟨g, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, (hit_iff g).mp hg⟩
    · ext s
      simp only [ofF, mem_image, mem_Icc]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        obtain ⟨s0, hs0, hr⟩ := rank_surj hch (i := i) hi1 (by omega)
        have : univ.filter (fun y => (g y : ℕ) < i) = s0 := by
          ext y; simp only [mem_filter, mem_univ, true_and, g]; rw [key hch hs0 y, hr]
        rw [this]; exact hs0
      · intro hs
        refine ⟨rank C s, ⟨rank_pos hs, hcard ▸ rank_le⟩, ?_⟩
        ext y; simp only [mem_filter, mem_univ, true_and, g]; rw [key hch hs y]


end

lemma F_eq_U : ∀ n b k : ℕ, k ≤ b → F n b k = U n b k
  | 0, b, k, hk => by rw [F_zero b k hk, U_zero]
  | n + 1, b, k, hk => by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [F_succ_zero, U_succ0, F_eq_U n b 0 hk]
    · rw [F_succ n b k hk hpos, U_succ n b k hk hpos, F_eq_U n b k hk,
        F_eq_U n (b - 1) (k - 1) (by omega)]

lemma weighted_zero_left (j : ℕ) (hj : 1 ≤ j) : weighted 0 j = 0 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp [weighted]

lemma transformed_zero (n : ℕ) : transformed n 0 = 0 := by
  unfold transformed
  apply sum_eq_zero
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [mem_Icc] at hk; omega⟩
  simp [weighted]

lemma fiber_eq (n j : ℕ) (hj : 1 ≤ j) : (chainsJ n j).card = transformed n j := by
  rw [chains_count]
  have h : (funcsJ n j).card = F n (j + 1) j := by
    unfold funcsJ F cnt; congr 1; ext g; simp only [mem_filter]
  rw [h, F_eq_U _ _ _ (by omega)]
  unfold U transformed
  have hI : (range (n + 1)).erase 0 = Icc 1 n := by
    ext k; simp only [mem_erase, mem_range, mem_Icc]; omega
  rw [← hI, sum_erase (f := fun k => n.choose k * weighted k j) _ (by simp [weighted_zero_left j hj])]
  apply sum_congr rfl
  intro m _
  simp

lemma a_eq (n M : ℕ) (hM : n + 1 ≤ M) : a n = ∑ j ∈ range M, transformed n j := by
  unfold a transformed orderedBell
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp only [mem_Icc] at hk
  rw [← mul_sum]
  congr 1
  simp only [weighted]
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : k < j)]

theorem count (n : ℕ) : (bsdSimplices n).card = a n := by
  unfold bsdSimplices
  rw [card_eq_sum_card_fiberwise (f := fun C : Finset (Finset (Fin n)) => C.card)
    (t := range (2 ^ n + 1)) (by
      intro C _
      have h1 := card_le_univ C
      rw [Fintype.card_finset, Fintype.card_fin] at h1
      simp only [coe_range, Set.mem_Iio]
      omega)]
  rw [a_eq n (2 ^ n + 1) (by have := Nat.lt_two_pow_self (n := n); omega)]
  apply sum_congr rfl
  intro j _
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [transformed_zero, card_eq_zero, filter_eq_empty_iff]
    intro C hC hc
    simp only [mem_filter, mem_univ, true_and] at hC
    exact absurd hc (card_pos.mpr hC.1).ne'
  · rw [← fiber_eq n j hpos]
    congr 1
    ext C
    simp only [chainsJ, IsCh, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, h4⟩
      exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨card_pos.mp (by omega), h2, h3⟩, h4⟩

end OMA.P_oeis_a002050_c2.Count

open OMA.S_oeis_a002050_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002050_c2.main :=
  ⟨OMA.P_oeis_a002050_c2.Parent.parent_period, OMA.P_oeis_a002050_c2.Count.count⟩
