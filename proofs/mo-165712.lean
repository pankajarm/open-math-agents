import OMAStatements.S_mo_165712

namespace OMA.S_mo_165712_Proof

open OMA.S_mo_165712

private lemma add_zero (R : F2Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma mul_zero (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private lemma mul_one (R : F2Ring) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma sumRange_congr (R : F2Ring) (m : Nat) (f g : Nat → R.Carrier)
    (h : ∀ i, i < m → f i = g i) : sumRange R m f = sumRange R m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma sumRange_zero (R : F2Ring) (m : Nat) (f : Nat → R.Carrier)
    (h : ∀ i, i < m → f i = R.zero) : sumRange R m f = R.zero := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), R.zero_add]

private lemma sumRange_add (R : F2Ring) (m n : Nat) (f : Nat → R.Carrier) :
    sumRange R (m + n) f = R.add (sumRange R m f) (sumRange R n (fun j => f (m + j))) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, sumRange, add_zero]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1
    rw [h1, sumRange, ih, sumRange, R.add_assoc]

private lemma sumRange_succ_front (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun j => f (j + 1))) := by
  have h1 : m + 1 = 1 + m := Nat.add_comm m 1
  rw [h1, sumRange_add]
  simp only [sumRange, R.zero_add]
  congr 1
  exact sumRange_congr R m _ _ (fun i _ => by rw [Nat.add_comm])

private lemma sumRange_rev (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R m (fun i => f (m - 1 - i)) = sumRange R m f := by
  induction m generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ_front, sumRange]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, R.add_comm]
    congr 1
    have hsub : ∀ i, i < k → k + 1 - 1 - (i + 1) = k - 1 - i := fun i _ => by omega
    rw [sumRange_congr R k _ (fun i => f (k - 1 - i)) (fun i hi => by rw [hsub i hi])]
    exact ih f

private lemma part1 (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat) :
    M.total k = M.vert k := by
  rw [M.bundle_split, whitneySum, sumRange]
  have h0 : sumRange R k (fun i => R.mul (M.vert i) (trivialLineSW R (k - i))) = R.zero := by
    apply sumRange_zero
    intro i hi
    have hpos : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    rw [hd, trivialLineSW, mul_zero]
  rw [h0, R.zero_add, Nat.sub_self, trivialLineSW, mul_one]

private lemma part3 (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero ∧
    whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  constructor
  · unfold whitneySum
    have hlen : 2 * r + 1 + 1 = (r + 1) + (r + 1) := by omega
    rw [hlen, sumRange_add]
    have hrev : sumRange R (r + 1) (fun j => R.mul (w (r + 1 + j)) (w (2 * r + 1 - (r + 1 + j)))) =
        sumRange R (r + 1) (fun i => R.mul (w i) (w (2 * r + 1 - i))) := by
      have hcongr : sumRange R (r + 1) (fun j => R.mul (w (r + 1 + j)) (w (2 * r + 1 - (r + 1 + j)))) =
          sumRange R (r + 1) (fun j => R.mul (w (r + 1 - 1 - j)) (w (2 * r + 1 - (r + 1 - 1 - j)))) := by
        apply sumRange_congr
        intro j hj
        rw [R.mul_comm]
        have h1 : 2 * r + 1 - (r + 1 + j) = r + 1 - 1 - j := by omega
        have h2 : r + 1 + j = 2 * r + 1 - (r + 1 - 1 - j) := by omega
        rw [h1, ← h2]
      rw [hcongr]
      exact sumRange_rev R (r + 1) (fun i => R.mul (w i) (w (2 * r + 1 - i)))
    rw [hrev, R.add_self]
  · unfold whitneySum
    have hlen : 2 * r + 1 = r + (1 + r) := by omega
    rw [hlen, sumRange_add, sumRange_add]
    simp only [sumRange, R.zero_add]
    have hmid : r + 0 = r := Nat.add_zero r
    have hsub : 2 * r - r = r := by omega
    rw [hmid, hsub]
    have hrev : sumRange R r (fun j => R.mul (w (r + (1 + j))) (w (2 * r - (r + (1 + j))))) =
        sumRange R r (fun i => R.mul (w i) (w (2 * r - i))) := by
      have hcongr : sumRange R r (fun j => R.mul (w (r + (1 + j))) (w (2 * r - (r + (1 + j))))) =
          sumRange R r (fun j => R.mul (w (r - 1 - j)) (w (2 * r - (r - 1 - j)))) := by
        apply sumRange_congr
        intro j hj
        rw [R.mul_comm]
        have h1 : 2 * r - (r + (1 + j)) = r - 1 - j := by omega
        have h2 : r + (1 + j) = 2 * r - (r - 1 - j) := by omega
        rw [h1, ← h2]
      rw [hcongr]
      exact sumRange_rev R r (fun i => R.mul (w i) (w (2 * r - i)))
    rw [hrev, ← R.add_assoc, R.add_comm (sumRange R r _), R.add_assoc, R.add_self, add_zero]

theorem main_proof : type_of% @OMA.S_mo_165712.main := by
  refine ⟨part1, ?_, part3, ?_⟩
  · intro R n M k hk
    rw [part1, M.vert_rank k hk]
  · intro R n M k
    have h4 : 4 * k = 2 * (2 * k) := by omega
    have hp : pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
      rw [pontryaginMod2, h4]
      exact (part3 R M.total (2 * k)).2
    refine ⟨hp, fun hk => ?_⟩
    rw [hp, part1, M.vert_rank (2 * k) hk, R.zero_mul]

end OMA.S_mo_165712_Proof

theorem OMA.solution : type_of% @OMA.S_mo_165712.main :=
  OMA.S_mo_165712_Proof.main_proof
