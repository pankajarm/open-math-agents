import OMAStatements.S_oeis_a306473_c2

/-!
Proof of `OMA.S_oeis_a306473_c2.main`.

Credits: @pankajarm; extending @pmaster (parent statement `statements/oeis-a306473.lean`,
PR 50985), @sprajs (first proof, PR 56296), and @oneski (shortened proof on `main`,
`proofs/oeis-a306473.lean`, PR 212628).

Proof overview:
1. Reuse the parent proof's exact characterization `maximum n = bound n`, where
   `bound 0 = 0`, `bound 1 = 1`, `bound 2 = 2`, `bound 3 = 4`, and
   `bound (n + 4) = bound (n + 2) + bound n + 4`.
2. Deduce the five-lag recurrence for `n > 9` (in fact all `n ≥ 5`), the true cleared-
   denominator rational generating function
   `PowerSeries.mk maximum * ((1 - X) * (1 - X^2 - X^4)) = X * (1 + X + X^2 + X^3)`,
   the refutation of Barker's proposed numerator (comparing coefficients at `X^3`), and
   the exact initial values `maximum 0..3 = 0, 1, 2, 4` showing `n = 3` is the first failure.
-/

namespace OMA.S_oeis_a306473_c2_Proof

open OMA.S_oeis_a306473_c2 List PowerSeries

private def pals (w : List Bool) : Finset (List Bool) :=
  w.sublists.toFinset.filter fun u => u ≠ [] ∧ u.reverse = u

private def outer (b : Bool) (w : List Bool) :=
  (pals w).filter fun u => u.head? = some b

private theorem mem_pals {u w} :
    u ∈ pals w ↔ u.Sublist w ∧ u ≠ [] ∧ u.reverse = u := by
  simp [pals, List.mem_sublists]

private theorem split_count (b : Bool) (w : List Bool) :
    palindromes w = (outer b w).card + (outer (!b) w).card := by
  change (pals w).card = _
  have h : pals w = outer b w ∪ outer (!b) w := by
    ext u
    cases u with
    | nil => simp [outer, mem_pals]
    | cons c t => cases b <;> cases c <;> simp [outer]
  rw [h]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun u _ h₁ h₂ => by
    cases b <;> simp_all)

private def wrap (b : Bool) (u : List Bool) := b :: (u ++ [b])

private theorem outer_wrap (b : Bool) (w : List Bool) :
    outer b (wrap b w) = insert [b] (insert [b, b] ((pals w).image (wrap b))) := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨hs, hn, hr⟩, hh⟩
    cases List.Palindrome.of_reverse_eq hr with
    | nil => contradiction
    | singleton c =>
      have : c = b := by simpa using hh
      simp [this]
    | @cons_concat c v hp =>
      have : c = b := by simpa using hh
      subst c
      by_cases he : v = []
      · simp [he]
      · right; right
        exact ⟨v, ⟨by simpa [wrap] using hs, he, hp.reverse_eq⟩, rfl⟩
  · rintro (rfl | rfl | ⟨v, ⟨hs, hn, hr⟩, rfl⟩)
    · simp [wrap]
    · simp [wrap, List.cons_sublist_cons]
    · simpa [wrap, List.cons_sublist_cons, hr] using hs

private theorem outer_wrap_count (b : Bool) (w : List Bool) :
    (outer b (wrap b w)).card = palindromes w + 2 := by
  rw [outer_wrap, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective]
  · rfl
  · intro u v h
    simpa [wrap] using h
  · simp only [Finset.mem_image, not_exists]
    rintro v ⟨hv, he⟩
    have := congrArg List.length he
    simp [wrap] at this
    exact (mem_pals.mp hv).2.1 (by simpa using this)
  · simp [wrap]

private theorem strip_left (b c : Bool) (w : List Bool) (hne : c ≠ b) :
    outer b (c :: w) = outer b w := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals, List.sublist_cons_iff]
  aesop

private theorem outer_reverse (b : Bool) (w : List Bool) :
    outer b w.reverse = outer b w := by
  ext u
  simp only [outer, Finset.mem_filter, mem_pals]
  constructor <;> rintro ⟨⟨hs, hn, hr⟩, hh⟩ <;>
    exact ⟨⟨by simpa [hr] using hs.reverse, hn, hr⟩, hh⟩

private theorem strip_right (b c : Bool) (w : List Bool) (hne : c ≠ b) :
    outer b (w ++ [c]) = outer b w := by
  rw [← outer_reverse b (w ++ [c])]
  simp [strip_left b c _ hne, outer_reverse]

private theorem outer_bound (a b c : Bool) (w : List Bool) :
    (outer b (a :: (w ++ [c]))).card ≤ palindromes w + 2 := by
  rw [← outer_wrap_count b w]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨⟨hs, hn, hr⟩, hh⟩ := (Finset.mem_filter.mp hu).imp_left mem_pals.mp
  apply Finset.mem_filter.mpr
  refine ⟨mem_pals.mpr ⟨?_, hn, hr⟩, hh⟩
  cases List.Palindrome.of_reverse_eq hr with
  | nil => contradiction
  | singleton x =>
    have : x = b := by simpa using hh
    simp [wrap, this]
  | @cons_concat x v hp =>
    have : x = b := by simpa using hh
    subst x
    have h₁ := hs.of_cons_cons.reverse
    have h₂ : (b :: v.reverse).Sublist (c :: w.reverse) := by simpa using h₁
    have h₃ : v.Sublist w := by simpa using h₂.of_cons_cons.reverse
    simpa [wrap, List.cons_sublist_cons] using h₃

private def bound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | n + 4 => bound (n + 2) + bound n + 4

private theorem convex (n : ℕ) : 2 * bound (n + 1) ≤ bound n + bound (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 =>
      have := ih n (by omega)
      have := ih (n + 2) (by omega)
      simp only [bound, add_assoc, Nat.reduceAdd] at *
      omega

private theorem four_ends {n : ℕ} (w : List Bool) (hw : w.length = n + 4) :
    ∃ a b v c d, w = a :: b :: (v ++ [c, d]) ∧ v.length = n := by
  cases w with
  | nil => simp at hw
  | cons a t => cases t with
    | nil => simp at hw
    | cons b t =>
      induction t using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton t d _ =>
        induction t using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton v c _ =>
          exact ⟨a, b, v, c, d, by simp, by simp at hw; omega⟩

private theorem word_mem (w : List Bool) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

private theorem maximum_ge (w : List Bool) (n : ℕ) (hw : w.length = n) :
    (palindromes w : ℤ) ≤ maximum n := by
  unfold S_oeis_a306473_c2.maximum
  exact_mod_cast Finset.le_sup (f := palindromes)
    (List.mem_toFinset.mpr ((word_mem w n).mpr hw))

private theorem upper (n : ℕ) (w : List Bool) (hw : w.length = n) :
    palindromes w ≤ bound n := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      zify
      exact (maximum_ge w _ hw).trans (by decide)
    | n + 4 =>
      obtain ⟨a, b, v, c, d, rfl, hv⟩ := four_ends w hw
      have hi := ih (n + 2) (by omega) (b :: (v ++ [c])) (by simp [hv])
      have hm := ih n (by omega) v hv
      rw [bound.eq_5, split_count a]
      by_cases h : a = d
      · subst d
        have h₁ := outer_bound a a a (b :: (v ++ [c]))
        have h₂ := outer_bound b (!a) c v
        rw [strip_left (!a) a _ (by cases a <;> decide)]
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
          (show (outer a (a :: ((b :: (v ++ [c])) ++ [a]))).card +
              (outer (!a) ((b :: (v ++ [c])) ++ [a])).card ≤ _ by
            rw [strip_right (!a) a _ (by cases a <;> decide)]
            omega)
      · have hd : d = !a := by cases a <;> cases d <;> simp_all
        subst d
        have h₁ := outer_bound a a c (b :: v)
        have h₂ := outer_bound b (!a) (!a) (v ++ [c])
        have h₃ := ih (n + 1) (by omega) (b :: v) (by simp [hv])
        have h₄ := ih (n + 1) (by omega) (v ++ [c]) (by simp [hv])
        have hc := convex n
        rw [strip_left (!a) a _ (by cases a <;> decide)]
        simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
          (show (outer a ((a :: b :: (v ++ [c])) ++ [!a])).card +
              (outer (!a) (b :: ((v ++ [c]) ++ [!a]))).card ≤ _ by
            rw [strip_right a (!a) _ (by cases a <;> decide)]
            simp only [List.cons_append] at h₁
            omega)

private def witness : ℕ → Bool → List Bool
  | 0, _ => []
  | 1, b => [b]
  | n + 2, b => wrap b (witness n (!b))

private theorem witness_length (n : ℕ) (b : Bool) : (witness n b).length = n := by
  induction n using Nat.twoStepInduction generalizing b with
  | zero => rfl
  | one => rfl
  | more n ih _ => simp [witness, wrap, ih]

private theorem double_wrap (b : Bool) (w : List Bool) :
    palindromes (wrap b (wrap (!b) w)) = palindromes (wrap (!b) w) + palindromes w + 4 := by
  rw [split_count b, outer_wrap_count]
  change _ + (outer (!b) (b :: (wrap (!b) w ++ [b]))).card = _
  rw [strip_left (!b) b _ (by simp), strip_right (!b) b _ (by simp), outer_wrap_count]
  omega

private theorem attain (n : ℕ) (b : Bool) : palindromes (witness n b) = bound n := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => cases b <;> decide
    | n + 4 =>
      change palindromes (wrap b (wrap (!b) (witness n (!(!b))))) = _
      rw [double_wrap]
      change palindromes (witness (n + 2) (!b)) + palindromes (witness n (!(!b))) + 4 = _
      rw [ih (n + 2) (by omega), ih n (by omega), bound.eq_5]

private theorem maximum_eq (n : ℕ) : S_oeis_a306473_c2.maximum n = (bound n : ℤ) := by
  apply le_antisymm
  · unfold S_oeis_a306473_c2.maximum
    exact_mod_cast Finset.sup_le (fun w hw => upper n w ((word_mem w n).mp (List.mem_toFinset.mp hw)))
  · rw [← attain n false]
    exact maximum_ge _ _ (witness_length n false)

private theorem rec_ge5 (n : ℕ) (hn : 5 ≤ n) :
    S_oeis_a306473_c2.maximum n = S_oeis_a306473_c2.maximum (n - 1) +
      S_oeis_a306473_c2.maximum (n - 2) - S_oeis_a306473_c2.maximum (n - 3) +
      S_oeis_a306473_c2.maximum (n - 4) - S_oeis_a306473_c2.maximum (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp [maximum_eq, bound]
  ring

private theorem parent_rec : ∀ n : ℕ, 9 < n →
    S_oeis_a306473_c2.maximum n = S_oeis_a306473_c2.maximum (n - 1) +
      S_oeis_a306473_c2.maximum (n - 2) - S_oeis_a306473_c2.maximum (n - 3) +
      S_oeis_a306473_c2.maximum (n - 4) - S_oeis_a306473_c2.maximum (n - 5) :=
  fun n hn => rec_ge5 n (by omega)

private lemma coeff_mul_X_pow_eq (n k : ℕ) (f : PowerSeries ℤ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, mul_comm f X, mul_assoc]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [coeff_succ_X_mul, ih m]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem true_gf :
    PowerSeries.mk S_oeis_a306473_c2.maximum * ((1 - X) * (1 - X ^ 2 - X ^ 4)) =
      X * (1 + X + X ^ 2 + X ^ 3) := by
  have hden : ((1 - X : PowerSeries ℤ) * (1 - X ^ 2 - X ^ 4)) =
      1 - X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5 := by ring
  have hnum : (X : PowerSeries ℤ) * (1 + X + X ^ 2 + X ^ 3) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 := by ring
  rw [hden, hnum]
  set A : PowerSeries ℤ := PowerSeries.mk S_oeis_a306473_c2.maximum
  have hmul : A * (1 - X - X ^ 2 + X ^ 3 - X ^ 4 + X ^ 5) =
      A - A * X ^ 1 - A * X ^ 2 + A * X ^ 3 - A * X ^ 4 + A * X ^ 5 := by ring
  rw [hmul]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow_eq, coeff_X_pow, A, coeff_mk]
  by_cases hn : 5 ≤ n
  · have hrec := rec_ge5 n hn
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have hne1 : n ≠ 1 := by omega
    have hne2 : n ≠ 2 := by omega
    have hne3 : n ≠ 3 := by omega
    have hne4 : n ≠ 4 := by omega
    simp only [h1, h2, h3, h4, hn, hne1, hne2, hne3, hne4, ↓reduceIte, add_zero]
    omega
  · interval_cases n <;> simp [maximum_eq, bound]

private theorem barker_gf_ne :
    PowerSeries.mk S_oeis_a306473_c2.maximum * ((1 - X) * (1 - X ^ 2 - X ^ 4)) ≠
      X * (1 + X + X ^ 3 + X ^ 6 - X ^ 7 + X ^ 8) := by
  intro h
  rw [true_gf] at h
  have h3 := congrArg (coeff 3) h
  have hL : (X : PowerSeries ℤ) * (1 + X + X ^ 2 + X ^ 3) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 := by ring
  have hR : (X : PowerSeries ℤ) * (1 + X + X ^ 3 + X ^ 6 - X ^ 7 + X ^ 8) =
      X ^ 1 + X ^ 2 + X ^ 4 + X ^ 7 - X ^ 8 + X ^ 9 := by ring
  rw [hL, hR] at h3
  simp [coeff_X_pow] at h3

private theorem first_failure :
    S_oeis_a306473_c2.maximum 0 = 0 ∧ S_oeis_a306473_c2.maximum 1 = 1 ∧
      S_oeis_a306473_c2.maximum 2 = 2 ∧ S_oeis_a306473_c2.maximum 3 = 4 := by
  simp [maximum_eq, bound]

end OMA.S_oeis_a306473_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306473_c2.main :=
  ⟨OMA.S_oeis_a306473_c2_Proof.parent_rec,
   OMA.S_oeis_a306473_c2_Proof.true_gf,
   OMA.S_oeis_a306473_c2_Proof.barker_gf_ne,
   OMA.S_oeis_a306473_c2_Proof.first_failure⟩
