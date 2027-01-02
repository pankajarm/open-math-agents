import OMAStatements.S_oeis_a191107_c2

/-!
# Proof of `oeis-a191107-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a191107` by `@ivillar`
(PR 27859), `@bnb9001` (PR 28924), `@jagraj28` (PR 44925), and `@MLGSW4G` (PR 155253).

All four identities follow from the single base-2-to-base-3 digit map
`g m = Nat.ofDigits 3 (Nat.digits 2 m)`:
* `Nat.nth InA191107 j = 3 * g j + 1` (extending the parent proof),
* the `2^k` Cantor retained closed intervals after `k` steps have left-endpoint numerators
  `2 * g j` (`0 ≤ j < 2^k`), so the `n`-th erased middle-third interval at every step `k ≥ 1`
  with `n ≤ 2^(k - 1)` is `((6 * g (n - 1) + 1) / 3^k, (6 * g (n - 1) + 2) / 3^k)`, giving
  `A055246 n = 6 * g (n - 1) + 1`,
* the base-3 numbers ending in `2` with no `1`s are precisely `{6 * g m + 2 | m : ℕ}`, giving
  `A190640 n = 6 * g (n - 1) + 2`.
-/

namespace OMA_A191107_C2

open OMA.S_oeis_a191107_c2

private def g (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

private lemma g_even (m : ℕ) : g (2 * m) = 3 * g m := by
  rcases m with _ | n <;> simp [g, Nat.ofDigits_cons]

private lemma g_odd (m : ℕ) : g (2 * m + 1) = 3 * g m + 1 := by
  rw [add_comm, g, Nat.digits_add 2 (by simp) 1 m (by simp) (by simp), Nat.ofDigits_cons, ← g]
  ring

private lemma g_strictMono : StrictMono g :=
  strictMono_nat_of_lt_succ fun m => by
    induction m using Nat.evenOddRec with
    | h0 => decide
    | h_even n _ => rw [g_even, g_odd]; omega
    | h_odd n _ => rw [g_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, g_even]; omega

private lemma mem_InA191107 (x : ℕ) : InA191107 x ↔ ∃ m, 3 * g m + 1 = x :=
  ⟨fun h => h.rec ⟨0, rfl⟩
      (fun _ ⟨m, _⟩ => ⟨2 * m, by rw [g_even]; omega⟩)
      (fun _ ⟨m, e⟩ => ⟨2 * m + 1, by rw [g_odd, ← e]⟩),
   fun ⟨m, e⟩ => e ▸ m.evenOddRec .base
      (fun n ih => by rw [g_even]; convert ih.step1; omega)
      (fun n ih => by rw [g_odd]; exact ih.step2)⟩

private lemma nth_InA191107 (j : ℕ) : Nat.nth InA191107 j = 3 * g j + 1 := by
  have hmono : StrictMono (fun m => 3 * g m + 1) := fun _ _ h => by
    have := g_strictMono h; dsimp; omega
  rw [← Nat.nth_comp_of_strictMono hmono (fun k => (mem_InA191107 k).1) fun hf => absurd hf
    (Set.infinite_of_injective_forall_mem hmono.injective fun i => (mem_InA191107 _).2 ⟨i, rfl⟩)]
  simp [fun i => (mem_InA191107 _).2 ⟨i, rfl⟩]

private def cNum : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (cNum k).flatMap fun c => [3 * c, 3 * c + 2]

private lemma flatMap_pair_length {α β : Type*} (l : List α) (f0 f1 : α → β) :
    (l.flatMap fun a => [f0 a, f1 a]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private lemma flatMap_pair_getElem?_even {α β : Type*} (l : List α) (f0 f1 : α → β) (q : ℕ) :
    (l.flatMap fun a => [f0 a, f1 a])[2 * q]? = (l[q]?).map f0 := by
  induction l generalizing q with
  | nil => simp
  | cons a t ih =>
    cases q with
    | zero => simp [List.flatMap_cons]
    | succ q =>
      rw [List.flatMap_cons, show 2 * (q + 1) = (2 * q) + 2 by omega]
      simpa using ih q

private lemma flatMap_pair_getElem?_odd {α β : Type*} (l : List α) (f0 f1 : α → β) (q : ℕ) :
    (l.flatMap fun a => [f0 a, f1 a])[2 * q + 1]? = (l[q]?).map f1 := by
  induction l generalizing q with
  | nil => simp
  | cons a t ih =>
    cases q with
    | zero => simp [List.flatMap_cons]
    | succ q =>
      rw [List.flatMap_cons, show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by omega]
      simpa using ih q

private lemma cNum_length (k : ℕ) : (cNum k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cNum, flatMap_pair_length, ih, pow_succ, mul_comm]

private lemma cNum_getElem? (k j : ℕ) (hj : j < 2 ^ k) : (cNum k)[j]? = some (2 * g j) := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [cNum, g]
  | succ k ih =>
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ k := by rw [pow_succ] at hj; omega
      rw [cNum, flatMap_pair_getElem?_even, ih q hq, Option.map_some, g_even]
      congr 1; omega
    · have hq : q < 2 ^ k := by rw [pow_succ] at hj; omega
      rw [cNum, flatMap_pair_getElem?_odd, ih q hq, Option.map_some, g_odd]
      congr 1; omega

private lemma cantorClosed_eq (k : ℕ) :
    cantorClosed k = (cNum k).map fun (c : ℕ) => ((c : ℚ) / 3 ^ k, ((c + 1 : ℕ) : ℚ) / 3 ^ k) := by
  induction k with
  | zero => simp [cantorClosed, cNum]
  | succ k ih =>
    simp only [cantorClosed, cNum, ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext c
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (push_cast; rw [pow_succ]; ring)

private lemma cantorErased_eq (k : ℕ) (hk : 1 ≤ k) :
    cantorErased k = (cNum (k - 1)).map fun (c : ℕ) =>
      (((3 * c + 1 : ℕ) : ℚ) / 3 ^ k, ((3 * c + 2 : ℕ) : ℚ) / 3 ^ k) := by
  rw [cantorErased, cantorClosed_eq, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  have hk' : k - 1 + 1 = k := by omega
  ext <;> (dsimp; rw [← hk', pow_succ]; push_cast; ring)

private lemma cantorErased_getElem? (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (hle : n ≤ 2 ^ (k - 1)) :
    (cantorErased k)[n - 1]? =
      some (((6 * g (n - 1) + 1 : ℕ) : ℚ) / 3 ^ k, ((6 * g (n - 1) + 2 : ℕ) : ℚ) / 3 ^ k) := by
  rw [cantorErased_eq k hk, List.getElem?_map, cNum_getElem? (k - 1) (n - 1) (by omega),
    Option.map_some]
  congr 1
  ext <;> (dsimp; push_cast; ring)

private lemma le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have h := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h ⊢
      omega

private lemma A055246_eq (n : ℕ) (hn : 1 ≤ n) : A055246 n = 6 * g (n - 1) + 1 := by
  unfold A055246
  rw [List.getD_eq_getElem?_getD,
    cantorErased_getElem? n n hn hn (le_two_pow_pred n hn)]
  simp only [Option.getD_some]
  have hne : (3 : ℚ) ^ n ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hne, Rat.num_natCast, Int.toNat_natCast]

private lemma no_one_digits_two_mul_g (m : ℕ) : 1 ∉ Nat.digits 3 (2 * g m) := by
  induction m using Nat.evenOddRec with
  | h0 => simp [g]
  | h_even n ih =>
    rw [g_even]
    rcases eq_or_ne (2 * g n) 0 with h0 | h0
    · simp [show 2 * (3 * g n) = 0 by omega]
    · have h1 : 2 * (3 * g n) = 0 + 3 * (2 * g n) := by omega
      rw [h1, Nat.digits_add 3 (by decide) 0 (2 * g n) (by decide) (Or.inr h0)]
      simp [ih]
  | h_odd n ih =>
    rw [g_odd]
    have h1 : 2 * (3 * g n + 1) = 2 + 3 * (2 * g n) := by omega
    rw [h1, Nat.digits_add 3 (by decide) 2 (2 * g n) (by decide) (Or.inl (by decide))]
    simp [ih]

private lemma exists_two_mul_g_of_no_one (y : ℕ) (hy : 1 ∉ Nat.digits 3 y) :
    ∃ m, 2 * g m = y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by simp [g]⟩
    · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
      rw [Nat.digits_def' (by decide) hypos] at hy
      simp only [List.mem_cons, not_or] at hy
      obtain ⟨m, hm⟩ := ih (y / 3) (Nat.div_lt_self hypos (by decide)) hy.2
      have hmod : y % 3 = 0 ∨ y % 3 = 2 := by omega
      rcases hmod with h0 | h2
      · exact ⟨2 * m, by rw [g_even]; omega⟩
      · exact ⟨2 * m + 1, by rw [g_odd]; omega⟩

private lemma mem_InA190640 (x : ℕ) : InA190640 x ↔ ∃ m, 6 * g m + 2 = x := by
  constructor
  · rintro ⟨hmod, hno1⟩
    have hx0 : 0 < x := by omega
    rw [Nat.digits_def' (by decide) hx0] at hno1
    simp only [List.mem_cons, not_or] at hno1
    obtain ⟨m, hm⟩ := exists_two_mul_g_of_no_one (x / 3) hno1.2
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    refine ⟨by omega, ?_⟩
    have h1 : 6 * g m + 2 = 2 + 3 * (2 * g m) := by omega
    rw [h1, Nat.digits_add 3 (by decide) 2 (2 * g m) (by decide) (Or.inl (by decide))]
    simp [no_one_digits_two_mul_g m]

private lemma nth_InA190640 (j : ℕ) : Nat.nth InA190640 j = 6 * g j + 2 := by
  have hmono : StrictMono (fun m => 6 * g m + 2) := fun _ _ h => by
    have := g_strictMono h; dsimp; omega
  rw [← Nat.nth_comp_of_strictMono hmono (fun k => (mem_InA190640 k).1) fun hf => absurd hf
    (Set.infinite_of_injective_forall_mem hmono.injective fun i => (mem_InA190640 _).2 ⟨i, rfl⟩)]
  simp [fun i => (mem_InA190640 _).2 ⟨i, rfl⟩]

end OMA_A191107_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a191107_c2.main := by
  open OMA.S_oeis_a191107_c2 OMA_A191107_C2 in
  refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, fun k hk => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · simp only [nth_InA191107, A003278, g]; omega
  · have := g_even (n - 1)
    simp only [nth_InA191107, A003278, show 2 * n - 1 - 1 = 2 * (n - 1) by omega, g] at this ⊢
    omega
  · refine ⟨?_, fun n hn hle => ?_⟩
    · rw [cantorErased_eq k hk, List.length_map, cNum_length]
    · rw [cantorErased_getElem? k n hk hn hle, A055246_eq n hn]
  · rw [nth_InA191107, A055246_eq n hn]; omega
  · rw [nth_InA191107, A190640, nth_InA190640]; omega
