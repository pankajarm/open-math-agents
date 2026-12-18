import OMAStatements.S_mo_306756

open OMA.S_mo_306756

/-! ### `sumN` helper for `deltaFromHilbert` -/

private def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

private lemma foldl_range_eq (f : Nat → Nat) :
    ∀ (n acc : Nat), (List.range n).foldl (fun a d => a + f d) acc = acc + sumN f n
  | 0, acc => by simp [sumN]
  | n + 1, acc => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq f n acc]
    simp [sumN, Nat.add_assoc]

private lemma delta_eq_sumN (m : Nat) (h : Nat → Nat) :
    deltaFromHilbert m h = sumN (fun d => m - h d) m := by
  dsimp only [deltaFromHilbert]
  rw [foldl_range_eq, Nat.zero_add]

private lemma sumN_le (f g : Nat → Nat) :
    ∀ n : Nat, (∀ d, d < n → f d ≤ g d) → sumN f n ≤ sumN g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [sumN]
    have h1 := sumN_le f g n (fun d hd => h d (Nat.lt_succ_of_lt hd))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private lemma sumN_lt_of_lt (f g : Nat → Nat) :
    ∀ (n k : Nat), k < n → (∀ d, d < n → f d ≤ g d) → f k < g k → sumN f n < sumN g n
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hle, hlt => by
    simp only [sumN]
    by_cases hkn : k = n
    · subst hkn
      have h1 := sumN_le f g k (fun d hd => hle d (Nat.lt_succ_of_lt hd))
      omega
    · have h1 := sumN_lt_of_lt f g n k (by omega) (fun d hd => hle d (Nat.lt_succ_of_lt hd)) hlt
      have h2 := hle n (Nat.lt_succ_self n)
      omega

private lemma sumN_ge_at (f : Nat → Nat) :
    ∀ (n k : Nat), k < n → f k ≤ sumN f n
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    simp only [sumN]
    by_cases hkn : k = n
    · subst hkn; omega
    · have := sumN_ge_at f n k (by omega); omega

private lemma sumN_zero_tail (f : Nat → Nat) :
    ∀ (n k : Nat), k ≤ n → (∀ d, k ≤ d → d < n → f d = 0) → sumN f n = sumN f k
  | n, k, hkn, h0 => by
    induction n with
    | zero =>
      have : k = 0 := by omega
      subst this; rfl
    | succ n ih =>
      by_cases hk : k = n + 1
      · subst hk; rfl
      · simp only [sumN]
        rw [h0 n (by omega) (Nat.lt_succ_self n), Nat.add_zero]
        exact ih (by omega) (fun d hd1 hd2 => h0 d hd1 (Nat.lt_succ_of_lt hd2))

private lemma sumN_spaceDim : ∀ k : Nat, 6 * sumN spaceDim k = k * (k + 1) * (k + 2)
  | 0 => rfl
  | k + 1 => by
    simp only [sumN, spaceDim]
    have ih := sumN_spaceDim k
    have heven : 2 ∣ (k + 1) * (k + 2) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
    rcases heven with ⟨q, hq⟩
    have hdiv : (k + 1) * (k + 2) / 2 = q := by
      rw [hq, Nat.mul_div_right _ (by decide)]
    rw [hdiv]
    have h1 : 6 * (sumN spaceDim k + q) = 6 * sumN spaceDim k + 3 * (2 * q) := by ring
    rw [h1, ih, ← hq]
    ring

private lemma sumN_sub_spaceDim (m : Nat) :
    ∀ k : Nat, (∀ d, d < k → spaceDim d ≤ m) →
      sumN (fun d => m - spaceDim d) k + sumN spaceDim k = k * m
  | 0, _ => by simp [sumN]
  | k + 1, h => by
    simp only [sumN]
    have ih := sumN_sub_spaceDim m k (fun d hd => h d (Nat.lt_succ_of_lt hd))
    have hk := h k (Nat.lt_succ_self k)
    have h1 : (k + 1) * m = k * m + m := by ring
    omega

/-! ### Part 1-5: Hilbert function & delta-invariant -/

private lemma part1 (m : Nat) (h : Nat → Nat) (hm : 1 ≤ m) (h0 : h 0 = 1) :
    m - 1 ≤ deltaFromHilbert m h := by
  rw [delta_eq_sumN]
  have := sumN_ge_at (fun d => m - h d) m 0 (by omega)
  rwa [h0] at this

private lemma part2 (m : Nat) : 2 * deltaFromHilbert m (planeHilbert m) = m * (m - 1) := by
  rw [delta_eq_sumN]
  have haux : ∀ k : Nat, k ≤ m → 2 * sumN (fun d => m - planeHilbert m d) k = k * (2 * m - k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp [sumN]
    | succ k ih =>
      intro hk
      simp only [sumN, planeHilbert, planeDim]
      have hmin : Nat.min m (k + 1) = k + 1 := Nat.min_eq_right hk
      rw [hmin]
      have hih := ih (by omega)
      dsimp only [planeHilbert, planeDim] at hih
      have h1 : 2 * (sumN (fun d => m - Nat.min m (d + 1)) k + (m - (k + 1))) =
          2 * sumN (fun d => m - Nat.min m (d + 1)) k + 2 * (m - (k + 1)) := by ring
      rw [h1, hih]
      rcases (⟨m - (k + 1), by omega⟩ : ∃ t, m = k + 1 + t) with ⟨t, rfl⟩
      have ha : 2 * (k + 1 + t) - k - 1 = k + 2 * t + 1 := by omega
      have hb : 2 * (k + 1 + t) - (k + 1) - 1 = k + 2 * t := by omega
      have hc : k + 1 + t - (k + 1) = t := by omega
      rw [ha, hb, hc]
      ring
  have hm := haux m (Nat.le_refl m)
  have h1 : 2 * m - m - 1 = m - 1 := by omega
  rwa [h1] at hm

private lemma part3 (m : Nat) (h : Nat → Nat) (hh : ∀ d, h d ≤ spaceDim d) :
    deltaFromHilbert m (spaceGenHilbert m) ≤ deltaFromHilbert m h := by
  rw [delta_eq_sumN, delta_eq_sumN]
  apply sumN_le
  intro d _
  dsimp only [spaceGenHilbert, Nat.min]
  have := hh d
  omega

private lemma part4 (k r : Nat) (hr : r ≤ k + 1) :
    let m := k * (k + 1) / 2 + r
    6 * deltaFromHilbert m (spaceGenHilbert m) = 6 * k * m - k * (k + 1) * (k + 2) := by
  intro m
  rw [delta_eq_sumN]
  have htri : ∀ d : Nat, d < k → spaceDim d ≤ k * (k + 1) / 2 := by
    intro d hd
    dsimp only [spaceDim]
    have hmul : (d + 1) * (d + 2) ≤ k * (k + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.div_le_div_right hmul
  have htri_ge : ∀ d : Nat, k ≤ d → m ≤ spaceDim d := by
    intro d hd
    dsimp only [spaceDim, m]
    have heven : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have hq1 : k * (k + 1) / 2 = q := by rw [hq, Nat.mul_div_right _ (by decide)]
    have hq2 : (k + 1) * (k + 2) / 2 = q + (k + 1) := by
      have : (k + 1) * (k + 2) = 2 * (q + (k + 1)) := by
        have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [h1, hq]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have hmul : (k + 1) * (k + 2) ≤ (d + 1) * (d + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hle := Nat.div_le_div_right (c := 2) hmul
    omega
  by_cases hkm : k ≤ m
  · rw [sumN_zero_tail _ m k hkm (fun d hd1 _ => by
      dsimp only [spaceGenHilbert, Nat.min]
      have := htri_ge d hd1
      omega)]
    have hcongr : sumN (fun d => m - spaceGenHilbert m d) k = sumN (fun d => m - spaceDim d) k := by
      have haux : ∀ n : Nat, n ≤ k →
          sumN (fun d => m - spaceGenHilbert m d) n = sumN (fun d => m - spaceDim d) n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          simp only [sumN]
          rw [ih (by omega)]
          dsimp only [spaceGenHilbert, Nat.min]
          have hle : spaceDim n ≤ m := Nat.le_trans (htri n (by omega)) (Nat.le_add_right _ _)
          omega
      exact haux k (Nat.le_refl k)
    rw [hcongr]
    have hsum := sumN_sub_spaceDim m k (fun d hd => Nat.le_trans (htri d hd) (Nat.le_add_right _ _))
    have hsd := sumN_spaceDim k
    have h6km : 6 * k * m = 6 * (k * m) := by ring
    omega
  · -- Only possible if `k = 1, r = 0`? Wait: `1 * 2 / 2 = 1`, so `k ≤ k * (k + 1) / 2` ALWAYS holds!
    exfalso; apply hkm
    dsimp only [m]
    have : 2 * k ≤ k * (k + 1) := by
      cases k with
      | zero => omega
      | succ k =>
        have : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
          have : 2 ≤ k + 2 := by omega
          exact Nat.mul_le_mul_left (k + 1) this |> fun h => by rw [Nat.mul_comm] at h; exact h
        exact this
    omega

private lemma part5 (m : Nat) (hm : 3 ≤ m) :
    deltaFromHilbert m (spaceGenHilbert m) < deltaFromHilbert m (planeHilbert m) := by
  rw [delta_eq_sumN, delta_eq_sumN]
  apply sumN_lt_of_lt _ _ m 1 (by omega)
  · intro d _
    dsimp only [spaceGenHilbert, planeHilbert, spaceDim, planeDim, Nat.min]
    have hle : d + 1 ≤ (d + 1) * (d + 2) / 2 := by
      have : 2 * (d + 1) ≤ (d + 1) * (d + 2) := by
        have h2 : 2 ≤ d + 2 := by omega
        calc 2 * (d + 1) = (d + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (d + 1) * (d + 2) := Nat.mul_le_mul_left _ h2
      omega
    omega
  · dsimp only [spaceGenHilbert, planeHilbert, spaceDim, planeDim, Nat.min]
    have h1 : (1 + 1) * (1 + 2) / 2 = 3 := rfl
    rw [h1]
    omega

/-! ### Part 6: Explicit separation at `m = 3` in `C^3` -/

private lemma part6 :
    (∀ u : Fin 3 → Int, ∃ L : Fin 3 → Int, evalLinear3 axes3 L = u) ∧
    (¬ ∃ L : Fin 3 → Int, evalLinear3 coplanar3 L = fun i => if i.val = 2 then 1 else 0) ∧
    (∀ u : Fin 3 → Int, ∃ q0 q1 q2 : Int, evalQuadXY3 coplanar3 q0 q1 q2 = u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    refine ⟨u, funext fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => change u 0 * 1 + u 1 * 0 + u 2 * 0 = u 0; ring
    | ⟨1, _⟩ => change u 0 * 0 + u 1 * 1 + u 2 * 0 = u 1; ring
    | ⟨2, _⟩ => change u 0 * 0 + u 1 * 0 + u 2 * 1 = u 2; ring
  · rintro ⟨L, hL⟩
    have h0 : L 0 * 1 + L 1 * 0 + L 2 * 0 = 0 := congrFun hL 0
    have h1 : L 0 * 0 + L 1 * 1 + L 2 * 0 = 0 := congrFun hL 1
    have h2 : L 0 * 1 + L 1 * 1 + L 2 * 0 = 1 := congrFun hL 2
    omega
  · intro u
    refine ⟨u 0, u 2 - u 0 - u 1, u 1, funext fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 0 + u 1 * 0 * 0 = u 0; ring
    | ⟨1, _⟩ => change u 0 * 0 * 0 + (u 2 - u 0 - u 1) * 0 * 1 + u 1 * 1 * 1 = u 1; ring
    | ⟨2, _⟩ => change u 0 * 1 * 1 + (u 2 - u 0 - u 1) * 1 * 1 + u 1 * 1 * 1 = u 2; ring

/-! ### Part 7: Value semigroup `<3, 3k+1, 3k+2>` and `gapCount3` -/

private lemma part7 :
    (∀ k n : Nat, inSemigroup3 k n ↔ n % 3 = 0 ∨ 3 * k ≤ n) ∧
    (∀ k : Nat, gapCount3 k = 2 * k) := by
  refine ⟨?_, ?_⟩
  · intro k n
    constructor
    · rintro ⟨a, b, c, rfl⟩
      by_cases hbc : b = 0 ∧ c = 0
      · left; rcases hbc with ⟨rfl, rfl⟩; omega
      · right
        by_cases hb : 1 ≤ b
        · have := Nat.mul_le_mul_left (3 * k + 1) hb; omega
        · have hc : 1 ≤ c := by omega
          have := Nat.mul_le_mul_left (3 * k + 2) hc; omega
    · intro h
      by_cases h0 : n % 3 = 0
      · exact ⟨n / 3, 0, 0, by omega⟩
      · have hge : 3 * k ≤ n := by rcases h with h | h; exact absurd h h0; exact h
        by_cases h1 : n % 3 = 1
        · exact ⟨(n - (3 * k + 1)) / 3, 1, 0, by omega⟩
        · exact ⟨(n - (3 * k + 2)) / 3, 0, 1, by omega⟩
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [gapCount3] at ih ⊢
      have h3 : 3 * (k + 1) = 3 * k + 3 := by omega
      rw [h3, List.range_succ, List.range_succ, List.range_succ]
      simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      have hm0 : (3 * k % 3 != 0) = false := by
        have : 3 * k % 3 = 0 := by omega
        simp [this]
      have hm1 : ((3 * k + 1) % 3 != 0) = true := by
        have : (3 * k + 1) % 3 = 1 := by omega
        simp [this]
      have hm2 : ((3 * k + 2) % 3 != 0) = true := by
        have : (3 * k + 2) % 3 = 2 := by omega
        simp [this]
      rw [hm0, hm1, hm2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
      omega

/-! ### Part 8: Castelnuovo's bound in `P^3` -/

private lemma part8 :
    (∀ d : Nat, 2 ≤ d →
      4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2) ^ 2 else (d - 1) * (d - 3)) ∧
    (∀ d a b : Nat, a + b = d → 1 ≤ a → 1 ≤ b →
      (a - 1) * (b - 1) ≤ castelnuovoP3 d) ∧
    (∀ d : Nat, 4 ≤ d → castelnuovoP3 d < planeMaxGenus d) := by
  have hcast : ∀ d : Nat, 2 ≤ d →
      4 * castelnuovoP3 d = if d % 2 = 0 then (d - 2) ^ 2 else (d - 1) * (d - 3) := by
    intro d hd
    dsimp only [castelnuovoP3]
    rcases Nat.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hmod : (q + q) % 2 = 0 := by omega
      rw [if_pos hmod]
      have h1 : (q + q) / 2 = q := by omega
      have h2 : (q + q + 1) / 2 = q := by omega
      rw [h1, h2]
      rcases (⟨q - 1, by omega⟩ : ∃ t, q = t + 1) with ⟨t, rfl⟩
      have h3 : t + 1 + (t + 1) - 2 = 2 * t := by omega
      have h4 : t + 1 - 1 = t := by omega
      rw [h3, h4]; ring
    · have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
      rw [if_neg hmod]
      have h1 : (2 * q + 1) / 2 = q := by omega
      have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [h1, h2]
      rcases (⟨q - 1, by omega⟩ : ∃ t, q = t + 1) with ⟨t, rfl⟩
      have h3 : 2 * (t + 1) + 1 - 1 = 2 * t + 2 := by omega
      have h4 : 2 * (t + 1) + 1 - 3 = 2 * t := by omega
      have h5 : t + 1 - 1 = t := by omega
      have h6 : t + 1 + 1 - 1 = t + 1 := by omega
      rw [h3, h4, h5, h6]; ring
  refine ⟨hcast, ?_, ?_⟩
  · intro d a b hab ha hb
    have hd : 2 ≤ d := by omega
    have h4 := hcast d hd
    suffices h : 4 * ((a - 1) * (b - 1)) ≤ 4 * castelnuovoP3 d by omega
    rw [h4]
    rcases (⟨a - 1, by omega⟩ : ∃ a', a = a' + 1) with ⟨a', rfl⟩
    rcases (⟨b - 1, by omega⟩ : ∃ b', b = b' + 1) with ⟨b', rfl⟩
    have ha' : a' + 1 - 1 = a' := by omega
    have hb' : b' + 1 - 1 = b' := by omega
    rw [ha', hb']
    by_cases he : d % 2 = 0
    · rw [if_pos he]
      have hd2 : d - 2 = a' + b' := by omega
      rw [hd2]
      have hsq : 4 * (a' * b') ≤ (a' + b') ^ 2 := by
        rcases Nat.le_total a' b' with hle | hle
        · rcases (⟨b' - a', by omega⟩ : ∃ c, b' = a' + c) with ⟨c, rfl⟩
          have : (a' + (a' + c)) ^ 2 = 4 * (a' * (a' + c)) + c ^ 2 := by ring
          omega
        · rcases (⟨a' - b', by omega⟩ : ∃ c, a' = b' + c) with ⟨c, rfl⟩
          have : (b' + c + b') ^ 2 = 4 * ((b' + c) * b') + c ^ 2 := by ring
          omega
      exact hsq
    · rw [if_neg he]
      have hne : a' ≠ b' := by omega
      rcases Nat.le_total a' b' with hle | hle
      · rcases (⟨b' - a' - 1, by omega⟩ : ∃ c, b' = a' + c + 1) with ⟨c, rfl⟩
        have hd1 : d - 1 = 2 * a' + c + 2 := by omega
        have hd3 : d - 3 = 2 * a' + c := by omega
        rw [hd1, hd3]
        have : (2 * a' + c + 2) * (2 * a' + c) = 4 * (a' * (a' + c + 1)) + c * (c + 2) := by ring
        omega
      · rcases (⟨a' - b' - 1, by omega⟩ : ∃ c, a' = b' + c + 1) with ⟨c, rfl⟩
        have hd1 : d - 1 = 2 * b' + c + 2 := by omega
        have hd3 : d - 3 = 2 * b' + c := by omega
        rw [hd1, hd3]
        have : (2 * b' + c + 2) * (2 * b' + c) = 4 * ((b' + c + 1) * b') + c * (c + 2) := by ring
        omega
  · intro d hd
    have h4 := hcast d (by omega)
    dsimp only [planeMaxGenus]
    have heven : 2 ∣ (d - 1) * (d - 2) := by
      rcases Nat.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(q + q - 1) * (q - 1), by
          rcases (⟨q - 1, by omega⟩ : ∃ t, q = t + 1) with ⟨t, rfl⟩
          have h1 : t + 1 + (t + 1) - 2 = 2 * t := by omega
          have h2 : t + 1 - 1 = t := by omega
          rw [h1, h2]; ring⟩
      · exact ⟨q * (2 * q - 1), by
          rcases (⟨q - 1, by omega⟩ : ∃ t, q = t + 1) with ⟨t, rfl⟩
          have h1 : 2 * (t + 1) + 1 - 1 = 2 * (t + 1) := by omega
          have h2 : 2 * (t + 1) + 1 - 2 = 2 * (t + 1) - 1 := by omega
          rw [h1, h2]; ring⟩
    rcases heven with ⟨g, hg⟩
    have hdiv : (d - 1) * (d - 2) / 2 = g := by rw [hg, Nat.mul_div_right _ (by decide)]
    rw [hdiv]
    suffices h : 4 * castelnuovoP3 d < 4 * g by omega
    rw [h4]
    have h4g : 4 * g = 2 * ((d - 1) * (d - 2)) := by rw [hg]; ring
    rw [h4g]
    rcases (⟨d - 4, by omega⟩ : ∃ t, d = t + 4) with ⟨t, rfl⟩
    have h1 : t + 4 - 1 = t + 3 := by omega
    have h2 : t + 4 - 2 = t + 2 := by omega
    have h3 : t + 4 - 3 = t + 1 := by omega
    rw [h1, h2, h3]
    split
    · have : 2 * ((t + 3) * (t + 2)) = (t + 2) ^ 2 + (t + 2) * (t + 4) := by ring
      have : 0 < (t + 2) * (t + 4) := Nat.mul_pos (by omega) (by omega)
      omega
    · have : 2 * ((t + 3) * (t + 2)) = (t + 3) * (t + 1) + (t + 3) * (t + 3) := by ring
      have : 0 < (t + 3) * (t + 3) := Nat.mul_pos (by omega) (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_mo_306756.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7, part8⟩
