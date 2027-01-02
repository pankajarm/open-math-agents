import OMAStatements.S_oeis_a120160_c2

/-!
# Proof of `oeis-a120160-c2`

- Part 1 (`conj2`): Conjecture 2 (verbatim parent theorem), proved via `digitLength m ≤ k ↔ m < 5 * S(k)`
  following the parent proofs of `oeis-a120160` by `@Squee451` (PR 33910), `@jeanibarz` (PR 116431),
  and `@adamwoodland-personal` (PR 179673).
- Part 2 (`conj1`): Conjecture 1, proved from `4 * q < 5 * S(k) ↔ q < S(k + 1)` for `k ≥ 1`, which
  identifies the positive multiples of `4` with `k` digits in base `5/4` as `(4 * ·) '' [S(k), S(k + 1))`
  of cardinality `S(k + 1) - S(k) = a(k + 1)`.
- Part 3 (`conj3`): Jul 23 2020 Josephus `k = 5` conjecture, proved by equating the circle-elimination
  simulation `josephusSurvivor` to the recurrence `josephusZero (m + 1) = (josephusZero m + 5) % (m + 1)`
  plus `1`, and tracking the exact invariant `josephusZero (a n) = 4 * a n - S(n - 1) < 4` for `n ≥ 11`,
  together with `josephusZero m ≥ 4` for all `a n < m < a (n + 1)`.

Credit: `@pankajarm`; extending `oeis-a120160` by `@Squee451` (statement PR 33671, first proof
PR 33910), `@jeanibarz` (shortening PR 116431), and `@adamwoodland-personal` (shortening PR 179673).
-/

namespace A120160C2

open OMA.S_oeis_a120160_c2

private lemma digitLength_le_iff : ∀ k m, digitLength m ≤ k ↔ m < 5 * (aS k).2
  | 0, m => by rw [digitLength]; split <;> simp [aS]
  | k + 1, m => by
    have := digitLength_le_iff k (4 * (m / 5))
    have h := digitLength_le_iff k m
    cases k <;> simp [aS] at * <;> rw [digitLength] at h ⊢ <;> split_ifs at h ⊢ <;> omega

private lemma digitLength_pos (m : ℕ) : 1 ≤ digitLength m := by
  rw [digitLength]
  split_ifs <;> omega

private lemma aS_snd_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (aS k).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [aS]
    | succ k =>
      have := ih (by omega)
      simp [aS]
      omega

private lemma aS_step (n : ℕ) (hn : 2 ≤ n) :
    a n = ((aS (n - 1)).2 + 3) / 4 ∧ (aS n).2 = (aS (n - 1)).2 + a n := by
  rcases n with _ | _ | k
  · omega
  · omega
  · simp [a, aS]

private lemma mul_four_lt_iff (k q : ℕ) (hk : 1 ≤ k) :
    4 * q < 5 * (aS k).2 ↔ q < (aS (k + 1)).2 := by
  rcases k with _ | k
  · omega
  · simp [aS]; omega

private lemma conj2 : ∀ n : ℕ, 1 ≤ n → {m : ℕ | digitLength m = n}.ncard = 5 * a n := by
  intro k h
  convert Set.ncard_Ico_nat (5 * (aS (k - 1)).2) (5 * (aS k).2) using 2
  · ext m
    have := digitLength_le_iff k m
    have := digitLength_le_iff (k - 1) m
    simp
    omega
  · rcases k with _ | _ | k <;> simp [a, aS] at *
    omega

private lemma conj1_pos :
    ∀ n : ℕ, 2 ≤ n → {m : ℕ | 0 < m ∧ 4 ∣ m ∧ digitLength m = n - 1}.ncard = a n := by
  intro n hn
  set k := n - 1
  have hk : 1 ≤ k := by omega
  have hkn : k + 1 = n := by omega
  have hset :
      {m : ℕ | 0 < m ∧ 4 ∣ m ∧ digitLength m = k} =
        (fun q : ℕ => 4 * q) '' Set.Ico (aS k).2 (aS (k + 1)).2 := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨hmpos, ⟨q, rfl⟩, hdl⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_cases hk1 : k = 1
        · rw [hk1]
          simp [aS]
          omega
        · have hk2 : 1 ≤ k - 1 := by omega
          have hnot : ¬ digitLength (4 * q) ≤ k - 1 := by omega
          rw [digitLength_le_iff] at hnot
          have hlt := mul_four_lt_iff (k - 1) q hk2
          rw [show k - 1 + 1 = k by omega] at hlt
          omega
      · have hle : digitLength (4 * q) ≤ k := by omega
        rw [digitLength_le_iff] at hle
        exact (mul_four_lt_iff k q hk).mp hle
    · rintro ⟨q, ⟨hlo, hhi⟩, rfl⟩
      have hposk : 1 ≤ (aS k).2 := aS_snd_pos k hk
      refine ⟨by omega, dvd_mul_right 4 q, ?_⟩
      have hle : digitLength (4 * q) ≤ k :=
        (digitLength_le_iff k (4 * q)).mpr ((mul_four_lt_iff k q hk).mpr hhi)
      have hge : k ≤ digitLength (4 * q) := by
        by_cases hk1 : k = 1
        · rw [hk1]
          exact digitLength_pos (4 * q)
        · have hk2 : 1 ≤ k - 1 := by omega
          have hnot : ¬ 4 * q < 5 * (aS (k - 1)).2 := by
            have hlt := mul_four_lt_iff (k - 1) q hk2
            rw [show k - 1 + 1 = k by omega] at hlt
            omega
          have hnot' : ¬ digitLength (4 * q) ≤ k - 1 := by
            rwa [digitLength_le_iff]
          omega
      omega
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h => by omega), Set.ncard_Ico_nat, hkn]
  have hs := (aS_step n hn).2
  change (aS n).2 - (aS (n - 1)).2 = a n
  omega

private lemma conj1_ge3 :
    ∀ n : ℕ, 3 ≤ n → {m : ℕ | 4 ∣ m ∧ digitLength m = n - 1}.ncard = a n := by
  intro n hn
  have hset :
      {m : ℕ | 4 ∣ m ∧ digitLength m = n - 1} =
        {m : ℕ | 0 < m ∧ 4 ∣ m ∧ digitLength m = n - 1} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hdl⟩
      refine ⟨?_, hd, hdl⟩
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have hdl0 : digitLength 0 = 1 := by rw [digitLength]; simp
      omega
    · rintro ⟨_, hd, hdl⟩
      exact ⟨hd, hdl⟩
  rw [hset]
  exact conj1_pos n (by omega)

private lemma conj1_zero :
    ∀ n : ℕ, 1 ≤ n → {m : ℕ | 4 ∣ m ∧ digitLengthZero m = n - 1}.ncard = a n := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    have hset : {m : ℕ | 4 ∣ m ∧ digitLengthZero m = 0} = {0} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, digitLengthZero]
      constructor
      · rintro ⟨_, h⟩
        split_ifs at h with hm
        · exact hm
        · have := digitLength_pos m
          omega
      · rintro rfl
        simp
    rw [hset, Set.ncard_singleton]
    rfl
  · have hn2 : 2 ≤ n := by omega
    have hset :
        {m : ℕ | 4 ∣ m ∧ digitLengthZero m = n - 1} =
          {m : ℕ | 0 < m ∧ 4 ∣ m ∧ digitLength m = n - 1} := by
      ext m
      simp only [Set.mem_ofPred_eq, digitLengthZero]
      by_cases hm : m = 0
      · subst hm
        simp
        omega
      · simp [hm]
        omega
    rw [hset]
    exact conj1_pos n hn2

private def josephusZero : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => (josephusZero (m + 1) + 5) % (m + 2)

private lemma josephusZero_succ (m : ℕ) (hm : 1 ≤ m) :
    josephusZero (m + 1) = (josephusZero m + 5) % (m + 1) := by
  rcases m with _ | k
  · omega
  · rfl

private lemma josephusZero_lt (m : ℕ) (hm : 1 ≤ m) : josephusZero m < m := by
  rcases m with _ | _ | k
  · omega
  · decide
  · exact Nat.mod_lt _ (by omega)

private lemma josephusStep_iter_headD (m : ℕ) :
    ∀ l : List ℕ, (hl : l.length = m + 1) →
      ((josephusStep^[m]) l).headD 0 =
        l[josephusZero (m + 1)]'(by rw [hl]; exact josephusZero_lt (m + 1) (by omega)) := by
  induction m with
  | zero =>
    intro l hl
    rcases l with _ | ⟨x, _ | _⟩
    · simp at hl
    · simp [josephusZero]
    · simp at hl
  | succ m ih =>
    intro l hl
    rw [Function.iterate_succ_apply]
    set l' := josephusStep l
    have hl' : l'.length = m + 1 := by
      simp [l', josephusStep, hl]
    rw [ih l' hl']
    have hidx : josephusZero (m + 1) < l'.length := by
      rw [hl']
      exact josephusZero_lt (m + 1) (by omega)
    have hrot_len : (l.rotate 4).length = m + 2 := by
      simp [hl]
    have htail :
        l'[josephusZero (m + 1)]'hidx =
          (l.rotate 4)[josephusZero (m + 1) + 1]'(by rw [hrot_len]; omega) := by
      simp [l', josephusStep, List.getElem_tail]
    rw [htail, List.getElem_rotate]
    congr 1
    simp [hl, josephusZero]

private lemma josephusSurvivor_eq (m : ℕ) (hm : 1 ≤ m) :
    josephusSurvivor m = josephusZero m + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  unfold josephusSurvivor
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  have hlen : ((List.range (k + 1)).map (· + 1)).length = k + 1 := by simp
  rw [josephusStep_iter_headD k ((List.range (k + 1)).map (· + 1)) hlen]
  simp

private lemma josephusZero_add_of_lt (m r : ℕ) (hm : 1 ≤ m) (hj : josephusZero m = r) :
    ∀ s : ℕ, r + 4 * s < m → josephusZero (m + s) = r + 5 * s := by
  intro s
  induction s with
  | zero =>
    intro _
    simpa using hj
  | succ s ih =>
    intro hs
    have hprev : josephusZero (m + s) = r + 5 * s := ih (by omega)
    rw [show m + (s + 1) = (m + s) + 1 by omega, josephusZero_succ (m + s) (by omega), hprev]
    exact Nat.mod_eq_of_lt (by omega)

private lemma josephus_block (m r : ℕ) (hm : 5 ≤ m) (hr : r < 4) (hj : josephusZero m = r) :
    let t := (m - r + 3) / 4
    1 ≤ t ∧
    (∀ s : ℕ, 1 ≤ s → s < t → 4 ≤ josephusZero (m + s)) ∧
    josephusZero (m + t) = r + 4 * t - m := by
  dsimp only
  set t := (m - r + 3) / 4
  have ht1 : 1 ≤ t := by omega
  refine ⟨ht1, ?_, ?_⟩
  · intro s hs1 hst
    have hlt : r + 4 * s < m := by omega
    rw [josephusZero_add_of_lt m r (by omega) hj s hlt]
    omega
  · have hlt : r + 4 * (t - 1) < m := by omega
    have hprev := josephusZero_add_of_lt m r (by omega) hj (t - 1) hlt
    rw [show m + t = (m + (t - 1)) + 1 by omega,
      josephusZero_succ (m + (t - 1)) (by omega), hprev]
    have hsum : r + 5 * (t - 1) + 5 = (m + (t - 1) + 1) + (r + 4 * t - m) := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma a11_base : a 11 = 5 ∧ a 12 = 6 ∧ (aS 10).2 = 19 ∧ josephusZero 5 = 1 := by
  decide

private lemma a_josephus_step :
    ∀ k : ℕ,
      5 ≤ a (k + 11) ∧
      (aS (k + 10)).2 ≤ 4 * a (k + 11) ∧
      josephusZero (a (k + 11)) = 4 * a (k + 11) - (aS (k + 10)).2 ∧
      a (k + 11) < a (k + 12) ∧
      ∀ m : ℕ, a (k + 11) < m → m < a (k + 12) → 4 ≤ josephusZero m := by
  intro k
  induction k with
  | zero =>
    obtain ⟨ha11, ha12, hs10, hj5⟩ := a11_base
    change 5 ≤ a 11 ∧ (aS 10).2 ≤ 4 * a 11 ∧ josephusZero (a 11) = 4 * a 11 - (aS 10).2 ∧
      a 11 < a 12 ∧ ∀ m : ℕ, a 11 < m → m < a 12 → 4 ≤ josephusZero m
    rw [ha11, ha12, hs10, hj5]
    exact ⟨by omega, by omega, rfl, by omega, fun m hm1 hm2 => by omega⟩
  | succ k ih =>
    obtain ⟨hm5, hsle, hj, hlt, _⟩ := ih
    set m := a (k + 11)
    set r := 4 * m - (aS (k + 10)).2
    have ha11 := aS_step (k + 11) (by omega)
    have ha12 := aS_step (k + 12) (by omega)
    have ha13 := aS_step (k + 13) (by omega)
    have hsub11 : k + 11 - 1 = k + 10 := by omega
    have hsub12 : k + 12 - 1 = k + 11 := by omega
    have hsub13 : k + 13 - 1 = k + 12 := by omega
    rw [hsub11] at ha11
    rw [hsub12] at ha12
    rw [hsub13] at ha13
    have hr4 : r < 4 := by
      have : m = ((aS (k + 10)).2 + 3) / 4 := by simpa [m] using ha11.1
      omega
    have hS11 : (aS (k + 11)).2 = 5 * m - r := by
      have : (aS (k + 11)).2 = (aS (k + 10)).2 + m := by simpa [m] using ha11.2
      omega
    have ht_eq : a (k + 12) = m + (m - r + 3) / 4 := by
      have : a (k + 12) = ((aS (k + 11)).2 + 3) / 4 := ha12.1
      omega
    have hblk := josephus_block m r hm5 hr4 hj
    dsimp only at hblk
    have hm'5 : 5 ≤ a (k + 12) := by omega
    have hsle' : (aS (k + 11)).2 ≤ 4 * a (k + 12) := by
      have : a (k + 12) = ((aS (k + 11)).2 + 3) / 4 := ha12.1
      omega
    have hj' : josephusZero (a (k + 12)) = 4 * a (k + 12) - (aS (k + 11)).2 := by
      rw [ht_eq, hblk.2.2]
      omega
    set m' := a (k + 12)
    set r' := 4 * m' - (aS (k + 11)).2
    have hr'4 : r' < 4 := by
      have : m' = ((aS (k + 11)).2 + 3) / 4 := by simpa [m'] using ha12.1
      omega
    have hS12 : (aS (k + 12)).2 = 5 * m' - r' := by
      have : (aS (k + 12)).2 = (aS (k + 11)).2 + m' := by simpa [m'] using ha12.2
      omega
    have ht'_eq : a (k + 13) = m' + (m' - r' + 3) / 4 := by
      have : a (k + 13) = ((aS (k + 12)).2 + 3) / 4 := ha13.1
      omega
    have hblk' := josephus_block m' r' hm'5 hr'4 hj'
    dsimp only at hblk'
    have hnorm2 : k + 1 + 10 = k + 11 := by omega
    have hnorm3 : k + 1 + 12 = k + 13 := by omega
    rw [hnorm2, hnorm3]
    refine ⟨hm'5, hsle', hj', by omega, ?_⟩
    intro x hx1 hx2
    have hxs := hblk'.2.1 (x - m') (by omega) (by omega)
    rw [show m' + (x - m') = x by omega] at hxs
    exact hxs

private lemma exists_bracket (m : ℕ) (hm : 5 ≤ m) :
    ∃ k : ℕ, a (k + 11) ≤ m ∧ m < a (k + 12) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction d with
  | zero =>
    obtain ⟨ha11, ha12, _, _⟩ := a11_base
    refine ⟨0, ?_, ?_⟩ <;> simp only [Nat.zero_add, ha11, ha12] <;> omega
  | succ d ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases hlt : d + 1 + 5 < a (k + 12)
    · exact ⟨k, by omega, hlt⟩
    · refine ⟨k + 1, ?_, ?_⟩
      · rw [show k + 1 + 11 = k + 12 by omega]
        omega
      · have hstep := (a_josephus_step (k + 1)).2.2.2.1
        rw [show k + 1 + 11 = k + 12 by omega] at hstep
        omega

private lemma conj3 :
    (∀ m : ℕ, 5 ≤ m →
      (1 ≤ josephusSurvivor m ∧ josephusSurvivor m ≤ 4 ↔ ∃ n : ℕ, 11 ≤ n ∧ a n = m)) ∧
    (∀ n : ℕ, 11 ≤ n →
      a n < a (n + 1) ∧ josephusSurvivor (a n) = 4 * a n - (aS (n - 1)).2 + 1) := by
  have hpart2 : ∀ n : ℕ, 11 ≤ n →
      a n < a (n + 1) ∧ josephusSurvivor (a n) = 4 * a n - (aS (n - 1)).2 + 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep := a_josephus_step k
    refine ⟨hstep.2.2.2.1, ?_⟩
    rw [josephusSurvivor_eq (a (k + 11)) (by omega), hstep.2.2.1]
    simp [show k + 11 - 1 = k + 10 by omega]
  refine ⟨?_, hpart2⟩
  intro m hm
  obtain ⟨k, hlo, hhi⟩ := exists_bracket m hm
  constructor
  · intro hsurv
    rw [josephusSurvivor_eq m (by omega)] at hsurv
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact ⟨k + 11, by omega, rfl⟩
    · have hge4 := (a_josephus_step k).2.2.2.2 m hgt hhi
      omega
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hstep := a_josephus_step j
    have ha := (aS_step (j + 11) (by omega)).1
    rw [josephusSurvivor_eq (a (j + 11)) (by omega), hstep.2.2.1]
    have : (aS (j + 11 - 1)).2 = (aS (j + 10)).2 := by simp
    omega

end A120160C2

theorem OMA.solution : type_of% @OMA.S_oeis_a120160_c2.main :=
  ⟨A120160C2.conj2,
   ⟨A120160C2.conj1_pos, A120160C2.conj1_ge3, A120160C2.conj1_zero⟩,
   A120160C2.conj3⟩
