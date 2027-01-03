import OMAStatements.S_oeis_a268447_c2

/-!
# Proof of `oeis-a268447-c2`

Proves:
1. First-return excursion decomposition of NE lattice paths from `(0, 0)` to `(n, n)` into
   primitive upper and lower excursions (each counted by `catalan (m - 1)`).
2. Coupled first-return generating-function system for `F_k` (starting `prevE = false`) and
   `G_k` (starting `prevE = true`), yielding `pathGF = X^8 * C^18` where `C = 1 + X * C^2`.
3. Robert Israel's second-order ODE for `pathGF = X^8 * C^18`, extracting Mathar's recurrence
   for `aPath`, Kotesovec's formula `(aPath n : ℚ) = a n` (`n ≥ 8`), `aPath n = 0` (`n < 8`),
   and the OEIS algebraic generating-function identity with `sqrtOneSubFourX`.

Credit: `@pankajarm`; extending `oeis-a268447` by `@Heart-galaxy` (statement, PR 8095),
`@cclyles4` / `@cclyles` (first proof, PR 12804), `@Mikkopoika` (PR 22290), and
`@jacksundaynature` (PR 38816).
-/

namespace A268447C2

open Classical PowerSeries OMA.S_oeis_a268447_c2

private def height : List Bool → ℤ
  | [] => 0
  | true :: l => height l + 1
  | false :: l => height l - 1

private lemma height_append (p q : List Bool) : height (p ++ q) = height p + height q := by
  induction p with
  | nil => simp [height]
  | cons b p ih =>
    cases b <;> simp [height, ih] <;> ring

private lemma height_eq_count (p : List Bool) :
    height p = 2 * (p.count true : ℤ) - (p.length : ℤ) := by
  induction p with
  | nil => simp [height]
  | cons b p ih =>
    cases b <;> simp [height, ih] <;> omega

private lemma height_map_not (p : List Bool) : height (p.map (!·)) = -height p := by
  induction p with
  | nil => simp [height]
  | cons b p ih =>
    cases b <;> simp [height, ih] <;> ring

private lemma height_take_succ (p : List Bool) (i : ℕ) (hi : i < p.length) :
    height (p.take (i + 1)) = height (p.take i) + if p[i] then 1 else -1 := by
  rw [List.take_succ_eq_append_getElem hi, height_append]
  cases p[i] <;> simp [height]

private lemma height_take_parity (p : List Bool) (i : ℕ) (hi : i ≤ p.length) :
    (height (p.take i) - (i : ℤ)) % 2 = 0 := by
  rw [height_eq_count, List.length_take_of_le hi]
  omega

private def lastIsE (prevE : Bool) : List Bool → Bool
  | [] => prevE
  | b :: bs => lastIsE (!b) bs

private lemma lastIsE_append (prevE : Bool) (p q : List Bool) :
    lastIsE prevE (p ++ q) = lastIsE (lastIsE prevE p) q := by
  induction p generalizing prevE with
  | nil => rfl
  | cons b p ih => exact ih (!b)

private lemma horizCrossAux_append (d : ℤ) (prevE : Bool) (p q : List Bool) :
    horizCrossAux d prevE (p ++ q) =
      horizCrossAux d prevE p + horizCrossAux (d + height p) (lastIsE prevE p) q := by
  induction p generalizing d prevE with
  | nil => simp [horizCrossAux, height, lastIsE]
  | cons b p ih =>
    cases b with
    | true =>
      simp only [List.cons_append, horizCrossAux, height, lastIsE, Bool.not_true]
      rw [ih (d + 1) false]
      congr 2; ring
    | false =>
      simp only [List.cons_append, horizCrossAux, height, lastIsE, Bool.not_false]
      rw [ih (d - 1) true]
      have harg : d - 1 + height p = d + (height p - 1) := by ring
      rw [harg, add_assoc]

private lemma horizCrossAux_pos_of_pos (d : ℤ) (prevE : Bool) (p : List Bool)
    (hd : 0 < d) (hpos : ∀ i ≤ p.length, 0 < d + height (p.take i)) :
    horizCrossAux d prevE p = 0 := by
  induction p generalizing d prevE with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | true =>
      simp only [horizCrossAux]
      apply ih (d + 1) false (by omega)
      intro i hi
      have h := hpos (i + 1) (by simp; omega)
      simp only [List.take_succ_cons, height] at h
      omega
    | false =>
      have hne : ¬ (d = 0 ∧ prevE = true) := by omega
      simp only [horizCrossAux, hne, ↓reduceIte, zero_add]
      have hd1 : 0 < d - 1 := by
        have h := hpos 1 (by simp)
        simp only [List.take_succ_cons, List.take_zero, height] at h
        omega
      apply ih (d - 1) true hd1
      intro i hi
      have h := hpos (i + 1) (by simp; omega)
      simp only [List.take_succ_cons, height] at h
      omega

private lemma horizCrossAux_neg_of_neg (d : ℤ) (prevE : Bool) (p : List Bool)
    (hd : d < 0) (hneg : ∀ i ≤ p.length, d + height (p.take i) < 0) :
    horizCrossAux d prevE p = 0 := by
  induction p generalizing d prevE with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | true =>
      simp only [horizCrossAux]
      have hd1 : d + 1 < 0 := by
        have h := hneg 1 (by simp)
        simp only [List.take_succ_cons, List.take_zero, height] at h
        omega
      apply ih (d + 1) false hd1
      intro i hi
      have h := hneg (i + 1) (by simp; omega)
      simp only [List.take_succ_cons, height] at h
      omega
    | false =>
      have hne : ¬ (d = 0 ∧ prevE = true) := by omega
      simp only [horizCrossAux, hne, ↓reduceIte, zero_add]
      apply ih (d - 1) true (by omega)
      intro i hi
      have h := hneg (i + 1) (by simp; omega)
      simp only [List.take_succ_cons, height] at h
      omega

private def IsBal (n : ℕ) (p : List Bool) : Prop :=
  p.length = 2 * n ∧ p.count true = n

private lemma isBal_iff_height (n : ℕ) (p : List Bool) :
    IsBal n p ↔ p.length = 2 * n ∧ height p = 0 := by
  unfold IsBal
  rw [height_eq_count]
  constructor
  · rintro ⟨hl, hc⟩; exact ⟨hl, by omega⟩
  · rintro ⟨hl, hh⟩; exact ⟨hl, by omega⟩

private def IsDyck (n : ℕ) (p : List Bool) : Prop :=
  IsBal n p ∧ ∀ i ≤ p.length, 0 ≤ height (p.take i)

private def IsPrimU (m : ℕ) (p : List Bool) : Prop :=
  1 ≤ m ∧ IsBal m p ∧ ∀ i, 0 < i → i < p.length → 0 < height (p.take i)

private def IsPrimL (m : ℕ) (p : List Bool) : Prop :=
  1 ≤ m ∧ IsBal m p ∧ ∀ i, 0 < i → i < p.length → height (p.take i) < 0

private lemma isPrimU_head_last {m : ℕ} {e : List Bool} (he : IsPrimU m e) :
    ∃ d : List Bool, IsDyck (m - 1) d ∧ e = true :: (d ++ [false]) := by
  rcases he with ⟨hm, hbal, hpos⟩
  have hlen : e.length = 2 * m := hbal.1
  have hht : height e = 0 := ((isBal_iff_height m e).mp hbal).2
  cases e with
  | nil => simp at hlen; omega
  | cons b rest =>
    have hb : b = true := by
      have h1 := hpos 1 (by omega) (by omega)
      cases b <;> simp [height] at h1 ⊢
    subst hb
    have hrest_ne : rest ≠ [] := by intro h; simp [h] at hlen; omega
    let d := rest.dropLast
    let lastB := rest.getLast hrest_ne
    have hrest : rest = d ++ [lastB] := (List.dropLast_append_getLast hrest_ne).symm
    have hlast : lastB = false := by
      have hprev := hpos (2 * m - 1) (by omega) (by omega)
      have htake : (true :: rest).take (2 * m - 1) = true :: d := by
        rw [hrest]
        have hdlen : d.length = 2 * m - 2 := by
          simp [hrest] at hlen; omega
        rw [show 2 * m - 1 = d.length + 1 by omega, List.take_succ_cons,
          List.take_append_of_le_length le_rfl, List.take_length]
      rw [htake] at hprev
      have hfull : height (true :: (d ++ [lastB])) = 0 := by simpa [hrest] using hht
      rw [show true :: (d ++ [lastB]) = (true :: d) ++ [lastB] by rfl, height_append] at hfull
      cases hlastB : lastB
      · rfl
      · rw [hlastB] at hfull
        simp only [height] at hfull hprev
        omega
    rw [hlast] at hrest
    refine ⟨d, ⟨?_, ?_⟩, by simpa using congrArg (true :: ·) hrest⟩
    · rw [isBal_iff_height]
      have hdlen : d.length = 2 * (m - 1) := by simp [hrest] at hlen; omega
      have hdht : height d = 0 := by
        have hfull : height (true :: (d ++ [false])) = 0 := by simpa [hrest] using hht
        simp only [height, height_append] at hfull
        omega
      exact ⟨hdlen, hdht⟩
    · intro i hi
      have hdlen : d.length = 2 * m - 2 := by simp [hrest] at hlen; omega
      have hdi := hpos (i + 1) (by omega) (by omega)
      have htake : (true :: rest).take (i + 1) = true :: d.take i := by
        rw [hrest, List.take_succ_cons, List.take_append_of_le_length hi]
      rw [htake, height] at hdi
      omega

private lemma isPrimU_of_dyck {r : ℕ} {d : List Bool} (hd : IsDyck r d) :
    IsPrimU (r + 1) (true :: (d ++ [false])) := by
  rcases hd with ⟨hbal, hnn⟩
  have hlen : d.length = 2 * r := hbal.1
  have hht : height d = 0 := ((isBal_iff_height r d).mp hbal).2
  refine ⟨by omega, ?_, ?_⟩
  · rw [isBal_iff_height]
    refine ⟨by simp [hlen]; omega, ?_⟩
    simp [height, height_append, hht]
  · intro i hi0 hilt
    have hilt' : i - 1 ≤ d.length := by simp [hlen] at hilt; omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hjle : j ≤ d.length := by omega
    rw [List.take_succ_cons, List.take_append_of_le_length hjle, height]
    have := hnn j hjle
    omega

private lemma isPrimU_cross {m : ℕ} {e : List Bool} (he : IsPrimU m e) (prevE : Bool) :
    horizCrossAux 0 prevE e = 0 ∧ lastIsE prevE e = true := by
  obtain ⟨d, hd, rfl⟩ := isPrimU_head_last he
  constructor
  · simp only [horizCrossAux, zero_add]
    have h1 : horizCrossAux 1 false (d ++ [false]) =
        horizCrossAux 1 false d + horizCrossAux (1 + height d) (lastIsE false d) [false] :=
      horizCrossAux_append 1 false d [false]
    rw [h1]
    have hd_zero : horizCrossAux 1 false d = 0 := by
      apply horizCrossAux_pos_of_pos 1 false d (by omega)
      intro i hi
      have := hd.2 i hi
      omega
    have hht : height d = 0 := ((isBal_iff_height (m - 1) d).mp hd.1).2
    rw [hd_zero, hht]
    simp [horizCrossAux]
  · rw [show true :: (d ++ [false]) = (true :: d) ++ [false] from rfl, lastIsE_append]
    rfl

private lemma isPrimL_iff_map_not (m : ℕ) (e : List Bool) :
    IsPrimL m e ↔ IsPrimU m (e.map (!·)) := by
  unfold IsPrimL IsPrimU
  rw [isBal_iff_height, isBal_iff_height]
  simp only [List.length_map, height_map_not, neg_eq_zero, ← List.map_take]
  constructor
  · rintro ⟨hm, ⟨hl, hh⟩, hneg⟩
    refine ⟨hm, ⟨hl, hh⟩, fun i hi0 hilt => ?_⟩
    have := hneg i hi0 hilt
    omega
  · rintro ⟨hm, ⟨hl, hh⟩, hpos⟩
    refine ⟨hm, ⟨hl, hh⟩, fun i hi0 hilt => ?_⟩
    have := hpos i hi0 hilt
    omega

private lemma isPrimL_cross {m : ℕ} {e : List Bool} (he : IsPrimL m e) (prevE : Bool) :
    horizCrossAux 0 prevE e = (if prevE = true then 1 else 0) ∧ lastIsE prevE e = false := by
  have he' : IsPrimU m (e.map (!·)) := (isPrimL_iff_map_not m e).mp he
  obtain ⟨d, hd, hmap⟩ := isPrimU_head_last he'
  have hrev : e = (e.map (!·)).map (!·) := by
    rw [List.map_map]; simp [Function.comp_def]
  rw [hmap] at hrev
  have he_eq : e = false :: (d.map (!·) ++ [true]) := by
    simpa [List.map_append] using hrev
  rw [he_eq]
  constructor
  · simp only [horizCrossAux, true_and]
    have h1 : horizCrossAux (-1) true (d.map (!·) ++ [true]) =
        horizCrossAux (-1) true (d.map (!·)) +
          horizCrossAux (-1 + height (d.map (!·))) (lastIsE true (d.map (!·))) [true] :=
      horizCrossAux_append (-1) true (d.map (!·)) [true]
    rw [show (0 : ℤ) - 1 = -1 by ring, h1]
    have hd_zero : horizCrossAux (-1) true (d.map (!·)) = 0 := by
      apply horizCrossAux_neg_of_neg (-1) true (d.map (!·)) (by omega)
      intro i hi
      rw [List.length_map] at hi
      rw [← List.map_take, height_map_not]
      have := hd.2 i hi
      omega
    rw [hd_zero]
    simp [horizCrossAux]
  · rw [show false :: (d.map (!·) ++ [true]) = (false :: d.map (!·)) ++ [true] from rfl,
      lastIsE_append]
    rfl

private lemma exists_first_return {n : ℕ} {p : List Bool} (hn : 1 ≤ n) (hp : IsBal n p) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (IsPrimU m (p.take (2 * m)) ∨ IsPrimL m (p.take (2 * m))) ∧
      IsBal (n - m) (p.drop (2 * m)) := by
  have hlen : p.length = 2 * n := hp.1
  have hht : height p = 0 := ((isBal_iff_height n p).mp hp).2
  have hex : ∃ j : ℕ, 0 < j ∧ j ≤ p.length ∧ height (p.take j) = 0 :=
    ⟨p.length, by omega, le_rfl, by simpa using hht⟩
  classical
  let r := Nat.find hex
  have hr_spec : 0 < r ∧ r ≤ p.length ∧ height (p.take r) = 0 := Nat.find_spec hex
  have hr_min : ∀ j, 0 < j → j < r → height (p.take j) ≠ 0 := by
    intro j hj0 hjr h0
    exact Nat.find_min hex hjr ⟨hj0, by omega, h0⟩
  have hr_even : r % 2 = 0 := by
    have hpar := height_take_parity p r hr_spec.2.1
    rw [hr_spec.2.2] at hpar
    omega
  let m := r / 2
  have hr_eq : r = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hbal_e : IsBal m (p.take (2 * m)) := by
    rw [isBal_iff_height]
    exact ⟨by rw [List.length_take_of_le (by omega)], by rw [← hr_eq]; exact hr_spec.2.2⟩
  have hbal_q : IsBal (n - m) (p.drop (2 * m)) := by
    rw [isBal_iff_height]
    refine ⟨by simp [hlen]; omega, ?_⟩
    have hsplit : p.take (2 * m) ++ p.drop (2 * m) = p := List.take_append_drop _ _
    have hadd := congrArg height hsplit
    have htake0 : height (p.take (2 * m)) = 0 := by rw [← hr_eq]; exact hr_spec.2.2
    rw [height_append, hht, htake0, zero_add] at hadd
    exact hadd
  have hsign : (∀ i, 0 < i → i < 2 * m → 0 < height (p.take i)) ∨
      (∀ i, 0 < i → i < 2 * m → height (p.take i) < 0) := by
    have h1_ne : height (p.take 1) ≠ 0 := hr_min 1 (by omega) (by omega)
    rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos
    · right
      intro i hi0 hilt
      induction i with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; exact h1_neg
        · have hjlt : j < 2 * m := by omega
          have hj_neg := ih (by omega) hjlt
          have hstep := height_take_succ p j (by omega)
          have hne := hr_min (j + 1) (by omega) (by omega)
          cases hpj : p[j] <;> simp [hpj] at hstep <;> omega
    · left
      intro i hi0 hilt
      induction i with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; exact h1_pos
        · have hjlt : j < 2 * m := by omega
          have hj_pos := ih (by omega) hjlt
          have hstep := height_take_succ p j (by omega)
          have hne := hr_min (j + 1) (by omega) (by omega)
          cases hpj : p[j] <;> simp [hpj] at hstep <;> omega
  refine ⟨m, hm1, hmn, ?_, hbal_q⟩
  rcases hsign with hpos | hneg
  · left
    refine ⟨hm1, hbal_e, fun i hi0 hilt => ?_⟩
    rw [List.length_take_of_le (by omega)] at hilt
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact hpos i hi0 hilt
  · right
    refine ⟨hm1, hbal_e, fun i hi0 hilt => ?_⟩
    rw [List.length_take_of_le (by omega)] at hilt
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact hneg i hi0 hilt

private lemma prim_append_unique {m1 m2 : ℕ} {e1 e2 q1 q2 : List Bool}
    (he1 : IsPrimU m1 e1 ∨ IsPrimL m1 e1) (he2 : IsPrimU m2 e2 ∨ IsPrimL m2 e2)
    (heq : e1 ++ q1 = e2 ++ q2) : m1 = m2 ∧ e1 = e2 ∧ q1 = q2 := by
  have hlen1 : e1.length = 2 * m1 := by rcases he1 with h | h <;> exact h.2.1.1
  have hlen2 : e2.length = 2 * m2 := by rcases he2 with h | h <;> exact h.2.1.1
  have hht1 : height e1 = 0 := by
    rcases he1 with h | h <;> exact ((isBal_iff_height m1 e1).mp h.2.1).2
  have hht2 : height e2 = 0 := by
    rcases he2 with h | h <;> exact ((isBal_iff_height m2 e2).mp h.2.1).2
  have hlen_eq : e1.length = e2.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : (e1 ++ q1).take e1.length = e1 := by simp
      have htake2 : (e2 ++ q2).take e1.length = e2.take e1.length :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [heq, htake2] at htake
      have h0 : height (e2.take e1.length) = 0 := by rw [htake, hht1]
      have hm1 : 0 < e1.length := by rcases he1 with h | h <;> have := h.1 <;> omega
      rcases he2 with h2 | h2
      · have := h2.2.2 e1.length hm1 hlt; omega
      · have := h2.2.2 e1.length hm1 hlt; omega
    · have htake : (e2 ++ q2).take e2.length = e2 := by simp
      have htake1 : (e1 ++ q1).take e2.length = e1.take e2.length :=
        List.take_append_of_le_length (le_of_lt hgt)
      rw [← heq, htake1] at htake
      have h0 : height (e1.take e2.length) = 0 := by rw [htake, hht2]
      have hm2 : 0 < e2.length := by rcases he2 with h | h <;> have := h.1 <;> omega
      rcases he1 with h1 | h1
      · have := h1.2.2 e2.length hm2 hgt; omega
      · have := h1.2.2 e2.length hm2 hgt; omega
  have hm_eq : m1 = m2 := by omega
  have he_eq : e1 = e2 := by
    have := congrArg (List.take e1.length) heq
    simpa [hlen_eq] using this
  have hq_eq : q1 = q2 := by
    rw [he_eq] at heq
    exact List.append_cancel_left heq
  exact ⟨hm_eq, he_eq, hq_eq⟩

private def finToList {m : ℕ} (f : Fin m → Bool) : List Bool := List.ofFn f

private lemma finToList_inj {m : ℕ} : Function.Injective (@finToList m) :=
  List.ofFn_injective

private noncomputable def dyckSet (n : ℕ) : Finset (Fin (2 * n) → Bool) :=
  Finset.univ.filter fun f => IsDyck n (List.ofFn f)

private noncomputable def primUSet (m : ℕ) : Finset (Fin (2 * m) → Bool) :=
  Finset.univ.filter fun f => IsPrimU m (List.ofFn f)

private noncomputable def primLSet (m : ℕ) : Finset (Fin (2 * m) → Bool) :=
  Finset.univ.filter fun f => IsPrimL m (List.ofFn f)

private noncomputable def balCrossSet (prevE : Bool) (k n : ℕ) : Finset (Fin (2 * n) → Bool) :=
  Finset.univ.filter fun f =>
    IsBal n (List.ofFn f) ∧ horizCrossAux 0 prevE (List.ofFn f) = k

private lemma aPath_eq_balCrossSet (n : ℕ) :
    aPath n = (balCrossSet false 4 n).card := by
  unfold aPath nePathsWithCrossings balCrossSet IsBal horizCrossings
  congr 1
  ext f
  simp [List.length_ofFn]

private lemma list_ofFn_get {n : ℕ} (l : List Bool) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l.get ⟨j.1, by omega⟩) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro j _ _
    simp only [List.getElem_ofFn, List.get_eq_getElem]

private lemma card_primUSet (r : ℕ) :
    (primUSet (r + 1)).card = (dyckSet r).card := by
  symm
  refine Finset.card_bij
    (fun (f : Fin (2 * r) → Bool) _ =>
      fun i : Fin (2 * (r + 1)) =>
        (true :: (List.ofFn f ++ [false])).get
          ⟨i.1, by simp [List.length_ofFn]; omega⟩)
    ?_ ?_ ?_
  · intro f hf
    simp only [dyckSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [primUSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hof : List.ofFn (fun i : Fin (2 * (r + 1)) =>
        (true :: (List.ofFn f ++ [false])).get
          ⟨i.1, by simp [List.length_ofFn]; omega⟩) =
        true :: (List.ofFn f ++ [false]) := by
      apply List.ext_getElem
      · simp [List.length_ofFn]
      · intro i _ _
        simp only [List.getElem_ofFn, List.get_eq_getElem]
    rw [hof]
    exact isPrimU_of_dyck hf
  · intro f1 _ f2 _ heq
    have hlist : true :: (List.ofFn f1 ++ [false]) = true :: (List.ofFn f2 ++ [false]) := by
      have h1 : List.ofFn (fun i : Fin (2 * (r + 1)) =>
          (true :: (List.ofFn f1 ++ [false])).get ⟨i.1, by simp [List.length_ofFn]; omega⟩) =
          true :: (List.ofFn f1 ++ [false]) := by
        exact list_ofFn_get _ (by simp [List.length_ofFn]; omega)
      have h2 : List.ofFn (fun i : Fin (2 * (r + 1)) =>
          (true :: (List.ofFn f2 ++ [false])).get ⟨i.1, by simp [List.length_ofFn]; omega⟩) =
          true :: (List.ofFn f2 ++ [false]) := by
        exact list_ofFn_get _ (by simp [List.length_ofFn]; omega)
      rw [← h1, ← h2, heq]
    have hcons := List.cons.inj hlist
    have happ := List.append_cancel_right hcons.2
    exact List.ofFn_injective happ
  · intro g hg
    simp only [primUSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨d, hd, hdg⟩ := isPrimU_head_last hg
    have hdlen : d.length = 2 * r := by
      simpa using hd.1.1
    let f : Fin (2 * r) → Bool := fun i => d.get ⟨i.1, by omega⟩
    have hf_ofFn : List.ofFn f = d := by
      apply List.ext_getElem
      · simp [hdlen]
      · intro i _ _
        simp only [List.getElem_ofFn, List.get_eq_getElem, f]
    refine ⟨f, ?_, ?_⟩
    · simp only [dyckSet, Finset.mem_filter, Finset.mem_univ, true_and, hf_ofFn]
      simpa using hd
    · apply List.ofFn_injective
      have h1 : List.ofFn (fun i : Fin (2 * (r + 1)) =>
          (true :: (List.ofFn f ++ [false])).get ⟨i.1, by simp [List.length_ofFn]; omega⟩) =
          true :: (List.ofFn f ++ [false]) := by
        exact list_ofFn_get _ (by simp [List.length_ofFn]; omega)
      rw [h1, hf_ofFn, ← hdg]

private lemma card_primLSet (m : ℕ) :
    (primLSet m).card = (primUSet m).card := by
  refine Finset.card_bij (fun (f : Fin (2 * m) → Bool) _ => fun i => !(f i)) ?_ ?_ ?_
  · intro f hf
    simp only [primLSet, primUSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have hmap : List.ofFn (fun i => !(f i)) = (List.ofFn f).map (!·) := by
      apply List.ext_getElem <;> simp
    rw [hmap]
    exact (isPrimL_iff_map_not m (List.ofFn f)).mp hf
  · intro f1 _ f2 _ heq
    funext i
    have := congrFun heq i
    simpa using this
  · intro g hg
    refine ⟨fun i => !(g i), ?_, by funext i; simp⟩
    simp only [primLSet, primUSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [isPrimL_iff_map_not]
    have hmap : (List.ofFn fun i => !(g i)).map (!·) = List.ofFn g := by
      apply List.ext_getElem <;> simp
    rw [hmap]
    exact hg

private lemma card_dyckSet (n : ℕ) : (dyckSet n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have : dyckSet 0 = Finset.univ := by
        ext f
        rw [dyckSet, Finset.mem_filter]
        simp [IsDyck, IsBal, height]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ r =>
      rw [catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
      have hbij : (dyckSet (r + 1)).card =
          ∑ i ∈ Finset.range (r + 1), (primUSet (i + 1)).card * (dyckSet (r - i)).card := by
        have hsigma :
            ∑ i ∈ Finset.range (r + 1), (primUSet (i + 1)).card * (dyckSet (r - i)).card =
            ((Finset.range (r + 1)).sigma fun i => primUSet (i + 1) ×ˢ dyckSet (r - i)).card := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_product]
        rw [hsigma]
        symm
        refine Finset.card_bij
          (fun (x : Σ i : ℕ, (Fin (2 * (i + 1)) → Bool) × (Fin (2 * (r - i)) → Bool)) hx =>
            fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
                ⟨j.1, by
                  have hx1 : x.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
                  simp [List.length_ofFn]; omega⟩)
          ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
            primUSet, dyckSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨hxr, hpu, hdy⟩
          simp only [dyckSet, Finset.mem_filter, Finset.mem_univ, true_and]
          have hof : List.ofFn (fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
                ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
              List.ofFn x.2.1 ++ List.ofFn x.2.2 := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
          rw [hof]
          refine ⟨?_, ?_⟩
          · rw [isBal_iff_height]
            refine ⟨by simp [List.length_ofFn]; omega, ?_⟩
            rw [height_append, ((isBal_iff_height _ _).mp hpu.2.1).2,
              ((isBal_iff_height _ _).mp hdy.1).2, add_zero]
          · intro j hj
            by_cases hj1 : j ≤ (List.ofFn x.2.1).length
            · rw [List.take_append_of_le_length hj1]
              by_cases hj0 : j = 0
              · subst hj0; simp [height]
              · by_cases hjeq : j = (List.ofFn x.2.1).length
                · rw [hjeq, List.take_length, ((isBal_iff_height _ _).mp hpu.2.1).2]
                · exact le_of_lt (hpu.2.2 j (by omega) (by omega))
            · rw [List.take_append, List.take_of_length_le (by omega), height_append,
                ((isBal_iff_height _ _).mp hpu.2.1).2, zero_add]
              exact hdy.2 (j - (List.ofFn x.2.1).length) (by simp at hj ⊢; omega)
        · intro x1 hx1 x2 hx2 heq
          have hx1r : x1.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx1).1
          have hx2r : x2.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx2).1
          have hpu1 : IsPrimU (x1.1 + 1) (List.ofFn x1.2.1) :=
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx1).2).1).2
          have hpu2 : IsPrimU (x2.1 + 1) (List.ofFn x2.2.1) :=
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx2).2).1).2
          have hlist : List.ofFn x1.2.1 ++ List.ofFn x1.2.2 =
              List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
            have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn x1.2.1 ++ List.ofFn x1.2.2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn x1.2.1 ++ List.ofFn x1.2.2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            have h2 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn x2.2.1 ++ List.ofFn x2.2.2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            rw [← h1, ← h2, heq]
          obtain ⟨hm, he_eq, hq_eq⟩ := prim_append_unique (Or.inl hpu1) (Or.inl hpu2) hlist
          have hidx : x1.1 = x2.1 := by omega
          rcases x1 with ⟨i1, f1, g1⟩
          rcases x2 with ⟨i2, f2, g2⟩
          dsimp only at hidx he_eq hq_eq
          subst hidx
          have hf : f1 = f2 := List.ofFn_injective he_eq
          have hg : g1 = g2 := List.ofFn_injective hq_eq
          subst hf; subst hg; rfl
        · intro g hg
          simp only [dyckSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          obtain ⟨m, hm1, hmn, hprim, hbal_q⟩ := exists_first_return (by omega) hg.1
          have hpu : IsPrimU m ((List.ofFn g).take (2 * m)) := by
            rcases hprim with h | h
            · exact h
            · exfalso
              have h1 := h.2.2 1 (by omega) (by rw [List.length_take_of_le (by simp; omega)]; omega)
              rw [List.take_take, Nat.min_eq_left (by omega)] at h1
              have hnn := hg.2 1 (by simp)
              omega
          have hdy_q : IsDyck (r + 1 - m) ((List.ofFn g).drop (2 * m)) := by
            refine ⟨hbal_q, fun j hj => ?_⟩
            have htake : (List.ofFn g).take (2 * m + j) =
                (List.ofFn g).take (2 * m) ++ ((List.ofFn g).drop (2 * m)).take j := by
              rw [← List.take_append_drop (2 * m) (List.ofFn g)]
              rw [List.take_append, List.take_of_length_le (by simp),
                List.length_take_of_le (by simp; omega), Nat.add_sub_cancel_left]
              simp
            have hnn := hg.2 (2 * m + j) (by simp at hj ⊢; omega)
            rw [htake, height_append, ((isBal_iff_height m _).mp hpu.2.1).2, zero_add] at hnn
            exact hnn
          let i := m - 1
          have hi : i < r + 1 := by omega
          have hm_eq : i + 1 = m := by omega
          have hsub_eq : r - i = r + 1 - m := by omega
          let f1 : Fin (2 * (i + 1)) → Bool := fun j =>
            ((List.ofFn g).take (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
          let f2 : Fin (2 * (r - i)) → Bool := fun j =>
            ((List.ofFn g).drop (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
          have hf1 : List.ofFn f1 = (List.ofFn g).take (2 * m) := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f1]
          have hf2 : List.ofFn f2 = (List.ofFn g).drop (2 * m) := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f2]
          refine ⟨⟨i, f1, f2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              primUSet, dyckSet, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2]
            exact ⟨hi, hm_eq.symm ▸ hpu, hsub_eq.symm ▸ hdy_q⟩
          · apply List.ofFn_injective
            have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn f1 ++ List.ofFn f2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn f1 ++ List.ofFn f2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            rw [h1, hf1, hf2, List.take_append_drop]
      rw [hbij]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i < r + 1 := Finset.mem_range.mp hi
      rw [card_primUSet, ih i (by omega), ih (r - i) (by omega)]

private lemma balCross_split (prevE : Bool) (k r : ℕ) :
    (balCrossSet prevE k (r + 1)).card =
      (∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet true k (r - i)).card) +
      (if prevE = true then
        (if k = 0 then 0 else
          ∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet false (k - 1) (r - i)).card)
      else
        ∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet false k (r - i)).card) := by
  let S_U := (balCrossSet prevE k (r + 1)).filter fun f => f ⟨0, by omega⟩ = true
  let S_L := (balCrossSet prevE k (r + 1)).filter fun f => f ⟨0, by omega⟩ = false
  have hdisj : Disjoint S_U S_L := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [S_U, S_L, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  have hunion : S_U ∪ S_L = balCrossSet prevE k (r + 1) := by
    ext f
    simp only [S_U, S_L, Finset.mem_union, Finset.mem_filter]
    cases f ⟨0, by omega⟩ <;> simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · have hsigma :
        ∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet true k (r - i)).card =
        ((Finset.range (r + 1)).sigma fun i =>
          primUSet (i + 1) ×ˢ balCrossSet true k (r - i)).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_product, card_primUSet, card_dyckSet]
    rw [hsigma]
    symm
    refine Finset.card_bij
      (fun (x : Σ i : ℕ, (Fin (2 * (i + 1)) → Bool) × (Fin (2 * (r - i)) → Bool)) hx =>
        fun j : Fin (2 * (r + 1)) =>
          (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
            ⟨j.1, by
              have hx1 : x.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
              simp [List.length_ofFn]; omega⟩)
      ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
        primUSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨hxr, hpu, hbal_q, hcr_q⟩
      have hof : List.ofFn (fun j : Fin (2 * (r + 1)) =>
          (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
            ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
          List.ofFn x.2.1 ++ List.ofFn x.2.2 := by
        apply List.ext_getElem
        · simp [List.length_ofFn]; omega
        · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
      simp only [S_U, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hof]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [isBal_iff_height]
        refine ⟨by simp [List.length_ofFn]; omega, ?_⟩
        rw [height_append, ((isBal_iff_height _ _).mp hpu.2.1).2,
          ((isBal_iff_height _ _).mp hbal_q).2, add_zero]
      · rw [horizCrossAux_append, ((isBal_iff_height _ _).mp hpu.2.1).2, add_zero,
          (isPrimU_cross hpu prevE).1, (isPrimU_cross hpu prevE).2, zero_add, hcr_q]
      · obtain ⟨d, _, hd_eq⟩ := isPrimU_head_last hpu
        have hhead : (List.ofFn x.2.1)[0]'(by simp [List.length_ofFn]) = true := by
          have h0 := congrArg List.head? hd_eq
          rw [List.head?_eq_getElem?] at h0
          simp only [List.getElem?_eq_getElem (by simp [List.length_ofFn] : 0 < (List.ofFn x.2.1).length),
            List.head?_cons, Option.some.injEq] at h0
          exact h0
        rw [List.get_eq_getElem, List.getElem_append_left (by simp [List.length_ofFn])]
        exact hhead
    · intro x1 hx1 x2 hx2 heq
      have hx1r : x1.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx1).1
      have hx2r : x2.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx2).1
      have hpu1 : IsPrimU (x1.1 + 1) (List.ofFn x1.2.1) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx1).2).1).2
      have hpu2 : IsPrimU (x2.1 + 1) (List.ofFn x2.2.1) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx2).2).1).2
      have hlist : List.ofFn x1.2.1 ++ List.ofFn x1.2.2 =
          List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
        have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
            (List.ofFn x1.2.1 ++ List.ofFn x1.2.2).get
              ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
            List.ofFn x1.2.1 ++ List.ofFn x1.2.2 := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
        have h2 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
            (List.ofFn x2.2.1 ++ List.ofFn x2.2.2).get
              ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
            List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
        rw [← h1, ← h2, heq]
      obtain ⟨hm, he_eq, hq_eq⟩ := prim_append_unique (Or.inl hpu1) (Or.inl hpu2) hlist
      have hidx : x1.1 = x2.1 := by omega
      rcases x1 with ⟨i1, f1, g1⟩
      rcases x2 with ⟨i2, f2, g2⟩
      dsimp only at hidx he_eq hq_eq
      subst hidx
      have hf : f1 = f2 := List.ofFn_injective he_eq
      have hg : g1 = g2 := List.ofFn_injective hq_eq
      subst hf; subst hg; rfl
    · intro g hg
      simp only [S_U, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨⟨hbal_g, hcr_g⟩, hg0⟩
      obtain ⟨m, hm1, hmn, hprim, hbal_q⟩ := exists_first_return (by omega) hbal_g
      have hpu : IsPrimU m ((List.ofFn g).take (2 * m)) := by
        rcases hprim with h | h
        · exact h
        · exfalso
          have h1 := h.2.2 1 (by omega) (by rw [List.length_take_of_le (by simp; omega)]; omega)
          rw [List.take_take, Nat.min_eq_left (by omega)] at h1
          have ht1 : (List.ofFn g).take 1 = [g ⟨0, by omega⟩] := by
            apply List.ext_getElem <;> simp
          rw [ht1, hg0] at h1
          simp [height] at h1
      have hcr_q : horizCrossAux 0 true ((List.ofFn g).drop (2 * m)) = k := by
        rw [← List.take_append_drop (2 * m) (List.ofFn g), horizCrossAux_append,
          ((isBal_iff_height m _).mp hpu.2.1).2, add_zero,
          (isPrimU_cross hpu prevE).1, (isPrimU_cross hpu prevE).2, zero_add] at hcr_g
        exact hcr_g
      let i := m - 1
      have hi : i < r + 1 := by omega
      have hm_eq : i + 1 = m := by omega
      have hsub_eq : r - i = r + 1 - m := by omega
      let f1 : Fin (2 * (i + 1)) → Bool := fun j =>
        ((List.ofFn g).take (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
      let f2 : Fin (2 * (r - i)) → Bool := fun j =>
        ((List.ofFn g).drop (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
      have hf1 : List.ofFn f1 = (List.ofFn g).take (2 * m) := by
        apply List.ext_getElem
        · simp [List.length_ofFn]; omega
        · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f1]
      have hf2 : List.ofFn f2 = (List.ofFn g).drop (2 * m) := by
        apply List.ext_getElem
        · simp [List.length_ofFn]; omega
        · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f2]
      refine ⟨⟨i, f1, f2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          primUSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2]
        exact ⟨hi, hm_eq.symm ▸ hpu, hsub_eq.symm ▸ hbal_q, hcr_q⟩
      · apply List.ofFn_injective
        have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
            (List.ofFn f1 ++ List.ofFn f2).get
              ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
            List.ofFn f1 ++ List.ofFn f2 := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
        rw [h1, hf1, hf2, List.take_append_drop]
  · by_cases hpe : prevE = true
    · subst hpe
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro g hg
        simp only [S_L, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rcases hg with ⟨⟨hbal_g, hcr_g⟩, hg0⟩
        obtain ⟨m, hm1, hmn, hprim, _⟩ := exists_first_return (by omega) hbal_g
        have hpl : IsPrimL m ((List.ofFn g).take (2 * m)) := by
          rcases hprim with h | h
          · exfalso
            have h1 := h.2.2 1 (by omega) (by rw [List.length_take_of_le (by simp; omega)]; omega)
            rw [List.take_take, Nat.min_eq_left (by omega)] at h1
            have ht1 : (List.ofFn g).take 1 = [g ⟨0, by omega⟩] := by
              apply List.ext_getElem <;> simp
            rw [ht1, hg0] at h1
            simp [height] at h1
          · exact h
        rw [← List.take_append_drop (2 * m) (List.ofFn g), horizCrossAux_append,
          (isPrimL_cross hpl true).1] at hcr_g
        simp at hcr_g
      · simp only [hk0, ↓reduceIte]
        have hsigma :
            ∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet false (k - 1) (r - i)).card =
            ((Finset.range (r + 1)).sigma fun i =>
              primLSet (i + 1) ×ˢ balCrossSet false (k - 1) (r - i)).card := by
          rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_product, card_primLSet, card_primUSet, card_dyckSet]
        rw [hsigma]
        symm
        refine Finset.card_bij
          (fun (x : Σ i : ℕ, (Fin (2 * (i + 1)) → Bool) × (Fin (2 * (r - i)) → Bool)) hx =>
            fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
                ⟨j.1, by
                  have hx1 : x.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
                  simp [List.length_ofFn]; omega⟩)
          ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
            primLSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with ⟨hxr, hpl, hbal_q, hcr_q⟩
          have hof : List.ofFn (fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
                ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
              List.ofFn x.2.1 ++ List.ofFn x.2.2 := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
          simp only [S_L, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hof]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [isBal_iff_height]
            refine ⟨by simp [List.length_ofFn]; omega, ?_⟩
            rw [height_append, ((isBal_iff_height _ _).mp hpl.2.1).2,
              ((isBal_iff_height _ _).mp hbal_q).2, add_zero]
          · rw [horizCrossAux_append, ((isBal_iff_height _ _).mp hpl.2.1).2, add_zero,
              (isPrimL_cross hpl true).1, (isPrimL_cross hpl true).2, hcr_q]
            simp; omega
          · have h1 := hpl.2.2 1 (by omega) (by simp [List.length_ofFn])
            have ht1 : (List.ofFn x.2.1).take 1 = [x.2.1 0] := by
              apply List.ext_getElem <;> simp
            rw [ht1] at h1
            have hx0 : x.2.1 0 = false := by
              cases h : x.2.1 0
              · rfl
              · rw [h] at h1; simp [height] at h1
            rw [List.get_eq_getElem, List.getElem_append_left (by simp [List.length_ofFn])]
            simpa using hx0
        · intro x1 hx1 x2 hx2 heq
          have hx1r : x1.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx1).1
          have hx2r : x2.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx2).1
          have hpl1 : IsPrimL (x1.1 + 1) (List.ofFn x1.2.1) :=
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx1).2).1).2
          have hpl2 : IsPrimL (x2.1 + 1) (List.ofFn x2.2.1) :=
            (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx2).2).1).2
          have hlist : List.ofFn x1.2.1 ++ List.ofFn x1.2.2 =
              List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
            have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn x1.2.1 ++ List.ofFn x1.2.2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn x1.2.1 ++ List.ofFn x1.2.2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            have h2 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn x2.2.1 ++ List.ofFn x2.2.2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            rw [← h1, ← h2, heq]
          obtain ⟨hm, he_eq, hq_eq⟩ := prim_append_unique (Or.inr hpl1) (Or.inr hpl2) hlist
          have hidx : x1.1 = x2.1 := by omega
          rcases x1 with ⟨i1, f1, g1⟩
          rcases x2 with ⟨i2, f2, g2⟩
          dsimp only at hidx he_eq hq_eq
          subst hidx
          have hf : f1 = f2 := List.ofFn_injective he_eq
          have hg : g1 = g2 := List.ofFn_injective hq_eq
          subst hf; subst hg; rfl
        · intro g hg
          simp only [S_L, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          rcases hg with ⟨⟨hbal_g, hcr_g⟩, hg0⟩
          obtain ⟨m, hm1, hmn, hprim, hbal_q⟩ := exists_first_return (by omega) hbal_g
          have hpl : IsPrimL m ((List.ofFn g).take (2 * m)) := by
            rcases hprim with h | h
            · exfalso
              have h1 := h.2.2 1 (by omega) (by rw [List.length_take_of_le (by simp; omega)]; omega)
              rw [List.take_take, Nat.min_eq_left (by omega)] at h1
              have ht1 : (List.ofFn g).take 1 = [g ⟨0, by omega⟩] := by
                apply List.ext_getElem <;> simp
              rw [ht1, hg0] at h1
              simp [height] at h1
            · exact h
          have hcr_q : horizCrossAux 0 false ((List.ofFn g).drop (2 * m)) = k - 1 := by
            rw [← List.take_append_drop (2 * m) (List.ofFn g), horizCrossAux_append,
              ((isBal_iff_height m _).mp hpl.2.1).2, add_zero,
              (isPrimL_cross hpl true).1, (isPrimL_cross hpl true).2] at hcr_g
            simp only [↓reduceIte] at hcr_g
            omega
          let i := m - 1
          have hi : i < r + 1 := by omega
          have hm_eq : i + 1 = m := by omega
          have hsub_eq : r - i = r + 1 - m := by omega
          let f1 : Fin (2 * (i + 1)) → Bool := fun j =>
            ((List.ofFn g).take (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
          let f2 : Fin (2 * (r - i)) → Bool := fun j =>
            ((List.ofFn g).drop (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
          have hf1 : List.ofFn f1 = (List.ofFn g).take (2 * m) := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f1]
          have hf2 : List.ofFn f2 = (List.ofFn g).drop (2 * m) := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f2]
          refine ⟨⟨i, f1, f2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              primLSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2]
            exact ⟨hi, hm_eq.symm ▸ hpl, hsub_eq.symm ▸ hbal_q, hcr_q⟩
          · apply List.ofFn_injective
            have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
                (List.ofFn f1 ++ List.ofFn f2).get
                  ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
                List.ofFn f1 ++ List.ofFn f2 := by
              apply List.ext_getElem
              · simp [List.length_ofFn]; omega
              · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
            rw [h1, hf1, hf2, List.take_append_drop]
    · have hpef : prevE = false := by cases prevE <;> simp_all
      subst hpef
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsigma :
          ∑ i ∈ Finset.range (r + 1), catalan i * (balCrossSet false k (r - i)).card =
          ((Finset.range (r + 1)).sigma fun i =>
            primLSet (i + 1) ×ˢ balCrossSet false k (r - i)).card := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_product, card_primLSet, card_primUSet, card_dyckSet]
      rw [hsigma]
      symm
      refine Finset.card_bij
        (fun (x : Σ i : ℕ, (Fin (2 * (i + 1)) → Bool) × (Fin (2 * (r - i)) → Bool)) hx =>
          fun j : Fin (2 * (r + 1)) =>
            (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
              ⟨j.1, by
                have hx1 : x.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
                simp [List.length_ofFn]; omega⟩)
        ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
          primLSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hxr, hpl, hbal_q, hcr_q⟩
        have hof : List.ofFn (fun j : Fin (2 * (r + 1)) =>
            (List.ofFn x.2.1 ++ List.ofFn x.2.2).get
              ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
            List.ofFn x.2.1 ++ List.ofFn x.2.2 := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
        simp only [S_L, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hof]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [isBal_iff_height]
          refine ⟨by simp [List.length_ofFn]; omega, ?_⟩
          rw [height_append, ((isBal_iff_height _ _).mp hpl.2.1).2,
            ((isBal_iff_height _ _).mp hbal_q).2, add_zero]
        · rw [horizCrossAux_append, ((isBal_iff_height _ _).mp hpl.2.1).2, add_zero,
            (isPrimL_cross hpl false).1, (isPrimL_cross hpl false).2, hcr_q]
          simp
        · have h1 := hpl.2.2 1 (by omega) (by simp [List.length_ofFn])
          have ht1 : (List.ofFn x.2.1).take 1 = [x.2.1 0] := by
            apply List.ext_getElem <;> simp
          rw [ht1] at h1
          have hx0 : x.2.1 0 = false := by
            cases h : x.2.1 0
            · rfl
            · rw [h] at h1; simp [height] at h1
          rw [List.get_eq_getElem, List.getElem_append_left (by simp [List.length_ofFn])]
          simpa using hx0
      · intro x1 hx1 x2 hx2 heq
        have hx1r : x1.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx1).1
        have hx2r : x2.1 < r + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp hx2).1
        have hpl1 : IsPrimL (x1.1 + 1) (List.ofFn x1.2.1) :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx1).2).1).2
        have hpl2 : IsPrimL (x2.1 + 1) (List.ofFn x2.2.1) :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx2).2).1).2
        have hlist : List.ofFn x1.2.1 ++ List.ofFn x1.2.2 =
            List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
          have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x1.2.1 ++ List.ofFn x1.2.2).get
                ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
              List.ofFn x1.2.1 ++ List.ofFn x1.2.2 := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
          have h2 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
              (List.ofFn x2.2.1 ++ List.ofFn x2.2.2).get
                ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
              List.ofFn x2.2.1 ++ List.ofFn x2.2.2 := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
          rw [← h1, ← h2, heq]
        obtain ⟨hm, he_eq, hq_eq⟩ := prim_append_unique (Or.inr hpl1) (Or.inr hpl2) hlist
        have hidx : x1.1 = x2.1 := by omega
        rcases x1 with ⟨i1, f1, g1⟩
        rcases x2 with ⟨i2, f2, g2⟩
        dsimp only at hidx he_eq hq_eq
        subst hidx
        have hf : f1 = f2 := List.ofFn_injective he_eq
        have hg : g1 = g2 := List.ofFn_injective hq_eq
        subst hf; subst hg; rfl
      · intro g hg
        simp only [S_L, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rcases hg with ⟨⟨hbal_g, hcr_g⟩, hg0⟩
        obtain ⟨m, hm1, hmn, hprim, hbal_q⟩ := exists_first_return (by omega) hbal_g
        have hpl : IsPrimL m ((List.ofFn g).take (2 * m)) := by
          rcases hprim with h | h
          · exfalso
            have h1 := h.2.2 1 (by omega) (by rw [List.length_take_of_le (by simp; omega)]; omega)
            rw [List.take_take, Nat.min_eq_left (by omega)] at h1
            have ht1 : (List.ofFn g).take 1 = [g ⟨0, by omega⟩] := by
              apply List.ext_getElem <;> simp
            rw [ht1, hg0] at h1
            simp [height] at h1
          · exact h
        have hcr_q : horizCrossAux 0 false ((List.ofFn g).drop (2 * m)) = k := by
          rw [← List.take_append_drop (2 * m) (List.ofFn g), horizCrossAux_append,
            ((isBal_iff_height m _).mp hpl.2.1).2, add_zero,
            (isPrimL_cross hpl false).1, (isPrimL_cross hpl false).2] at hcr_g
          simpa using hcr_g
        let i := m - 1
        have hi : i < r + 1 := by omega
        have hm_eq : i + 1 = m := by omega
        have hsub_eq : r - i = r + 1 - m := by omega
        let f1 : Fin (2 * (i + 1)) → Bool := fun j =>
          ((List.ofFn g).take (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
        let f2 : Fin (2 * (r - i)) → Bool := fun j =>
          ((List.ofFn g).drop (2 * m)).get ⟨j.1, by simp [List.length_ofFn]; omega⟩
        have hf1 : List.ofFn f1 = (List.ofFn g).take (2 * m) := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f1]
        have hf2 : List.ofFn f2 = (List.ofFn g).drop (2 * m) := by
          apply List.ext_getElem
          · simp [List.length_ofFn]; omega
          · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem, f2]
        refine ⟨⟨i, f1, f2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
            primLSet, balCrossSet, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2]
          exact ⟨hi, hm_eq.symm ▸ hpl, hsub_eq.symm ▸ hbal_q, hcr_q⟩
        · apply List.ofFn_injective
          have h1 : List.ofFn (fun j : Fin (2 * (r + 1)) =>
              (List.ofFn f1 ++ List.ofFn f2).get
                ⟨j.1, by simp [List.length_ofFn]; omega⟩) =
              List.ofFn f1 ++ List.ofFn f2 := by
            apply List.ext_getElem
            · simp [List.length_ofFn]; omega
            · intro j _ _; simp only [List.getElem_ofFn, List.get_eq_getElem]
          rw [h1, hf1, hf2, List.take_append_drop]

private noncomputable def catGF : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private noncomputable def Fgf (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((balCrossSet false k n).card : ℚ)

private noncomputable def Ggf (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((balCrossSet true k n).card : ℚ)

private lemma catGF_eq : catGF = 1 + X * catGF ^ 2 := by
  ext n
  cases n with
  | zero => simp [catGF]
  | succ r =>
    simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
    simp only [sq, coeff_mul, catGF, coeff_mk]
    rw [catalan_succ']
    push_cast
    rfl

private lemma one_sub_X_catGF : (1 - X * catGF) * catGF = 1 := by
  linear_combination catGF_eq

private lemma card_balCrossSet_zero (prevE : Bool) (k : ℕ) :
    (balCrossSet prevE k 0).card = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have : balCrossSet prevE 0 0 = Finset.univ := by
      ext f
      rw [balCrossSet, Finset.mem_filter]
      simp [IsBal, horizCrossAux]
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · simp only [hk, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [balCrossSet, Finset.mem_filter] at hf
    have hnil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil] at hf
    simp only [horizCrossAux] at hf
    exact hk hf.2.2.symm

private lemma Fgf_eq_zero : (1 - X * catGF) * Fgf 0 = 1 + X * catGF * Ggf 0 := by
  have h : Fgf 0 = 1 + X * (catGF * Ggf 0) + X * (catGF * Fgf 0) := by
    ext n
    cases n with
    | zero =>
      simp only [Fgf, coeff_mk, map_add, coeff_one, ↓reduceIte, coeff_zero_X_mul, add_zero,
        card_balCrossSet_zero, Nat.cast_one]
    | succ r =>
      have hsp := balCross_split false 0 r
      simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
      simp only [coeff_mul, Fgf, Ggf, catGF, coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet true 0 j).card : ℚ)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet false 0 j).card : ℚ))]
      exact_mod_cast hsp
  linear_combination h

private lemma Ggf_eq_zero : (1 - X * catGF) * Ggf 0 = 1 := by
  have h : Ggf 0 = 1 + X * (catGF * Ggf 0) := by
    ext n
    cases n with
    | zero =>
      simp only [Ggf, coeff_mk, map_add, coeff_one, ↓reduceIte, coeff_zero_X_mul, add_zero,
        card_balCrossSet_zero, Nat.cast_one]
    | succ r =>
      have hsp := balCross_split true 0 r
      simp only [↓reduceIte, add_zero] at hsp
      simp only [map_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_succ_X_mul]
      simp only [coeff_mul, Ggf, catGF, coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (catalan i : ℚ) * ((balCrossSet true 0 j).card : ℚ))]
      exact_mod_cast hsp
  linear_combination h

private lemma Fgf_eq_succ (k : ℕ) : (1 - X * catGF) * Fgf (k + 1) = X * catGF * Ggf (k + 1) := by
  have h : Fgf (k + 1) = X * (catGF * Ggf (k + 1)) + X * (catGF * Fgf (k + 1)) := by
    ext n
    cases n with
    | zero =>
      simp only [Fgf, coeff_mk, map_add, coeff_zero_X_mul, add_zero, card_balCrossSet_zero,
        Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero]
    | succ r =>
      have hsp := balCross_split false (k + 1) r
      simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      simp only [map_add, coeff_succ_X_mul]
      simp only [coeff_mul, Fgf, Ggf, catGF, coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet true (k + 1) j).card : ℚ)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet false (k + 1) j).card : ℚ))]
      exact_mod_cast hsp
  linear_combination h

private lemma Ggf_eq_succ (k : ℕ) : (1 - X * catGF) * Ggf (k + 1) = X * catGF * Fgf k := by
  have h : Ggf (k + 1) = X * (catGF * Ggf (k + 1)) + X * (catGF * Fgf k) := by
    ext n
    cases n with
    | zero =>
      simp only [Ggf, coeff_mk, map_add, coeff_zero_X_mul, add_zero, card_balCrossSet_zero,
        Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero]
    | succ r =>
      have hsp := balCross_split true (k + 1) r
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hsp
      simp only [map_add, coeff_succ_X_mul]
      simp only [coeff_mul, Fgf, Ggf, catGF, coeff_mk]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet true (k + 1) j).card : ℚ)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (catalan i : ℚ) * ((balCrossSet false k j).card : ℚ))]
      exact_mod_cast hsp
  linear_combination h

private lemma Fgf_closed (k : ℕ) : Fgf k = X ^ (2 * k) * catGF ^ (4 * k + 2) := by
  induction k with
  | zero =>
    have hG0 : Ggf 0 = catGF := by
      linear_combination catGF * Ggf_eq_zero - Ggf 0 * one_sub_X_catGF
    have hF0 : Fgf 0 = catGF ^ 2 := by
      have h1 := Fgf_eq_zero
      rw [hG0] at h1
      linear_combination catGF * h1 - Fgf 0 * one_sub_X_catGF - catGF * catGF_eq
    simpa using hF0
  | succ k ih =>
    have hGk : Ggf (k + 1) = X * catGF ^ 2 * Fgf k := by
      linear_combination catGF * Ggf_eq_succ k - Ggf (k + 1) * one_sub_X_catGF
    have hFk : Fgf (k + 1) = X * catGF ^ 2 * Ggf (k + 1) := by
      linear_combination catGF * Fgf_eq_succ k - Fgf (k + 1) * one_sub_X_catGF
    rw [hFk, hGk, ih]
    ring

private lemma pathGF_eq : pathGF = X ^ 8 * catGF ^ 18 := by
  have h : pathGF = Fgf 4 := by
    ext n
    simp [pathGF, Fgf, aPath_eq_balCrossSet]
  rw [h]
  simpa using Fgf_closed 4

private lemma pathGF_ode :
    (6 * X + 80) * pathGF + (14 * X ^ 2 - 3 * X) * (d⁄dX ℚ pathGF) +
      (4 * X ^ 3 - X ^ 2) * (d⁄dX ℚ (d⁄dX ℚ pathGF)) = 0 := by
  rw [pathGF_eq]
  set Y : ℚ⟦X⟧ := X ^ 8 * catGF ^ 18
  set W : ℚ⟦X⟧ := 2 * X * catGF - 1
  have hC : X * catGF ^ 2 - catGF + 1 = 0 := by linear_combination -catGF_eq
  have hW_sq : W ^ 2 = 1 - 4 * X := by
    unfold W
    linear_combination 4 * X * hC
  have hC' : W * d⁄dX ℚ catGF + catGF ^ 2 = 0 := by
    have h := congrArg (d⁄dX ℚ) hC
    simp [Derivation.leibniz_pow, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    unfold W
    linear_combination h
  have hY' : W * d⁄dX ℚ Y = 8 * X ^ 7 * catGF ^ 18 * W - 18 * X ^ 8 * catGF ^ 19 := by
    have hdY : d⁄dX ℚ Y = 8 * X ^ 7 * catGF ^ 18 + 18 * X ^ 8 * catGF ^ 17 * d⁄dX ℚ catGF := by
      unfold Y
      simp [Derivation.leibniz_pow, ← map_ofNat C]
      simp only [map_ofNat]
      ring
    linear_combination W * hdY + 18 * X ^ 8 * catGF ^ 17 * hC'
  have hW' : W * d⁄dX ℚ W = -2 := by
    have h := congrArg (d⁄dX ℚ) hW_sq
    simp [Derivation.leibniz_pow, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    have h2 : (2 : ℚ⟦X⟧) * (W * d⁄dX ℚ W) = (2 : ℚ⟦X⟧) * (-2) := by
      linear_combination h
    exact mul_left_cancel₀ (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) h2
  have hY'' :
      W ^ 2 * d⁄dX ℚ (d⁄dX ℚ Y) =
        2 * d⁄dX ℚ Y +
          W * (56 * X ^ 6 * catGF ^ 18 * W + 144 * X ^ 7 * catGF ^ 17 * d⁄dX ℚ catGF * W +
            8 * X ^ 7 * catGF ^ 18 * d⁄dX ℚ W -
            144 * X ^ 7 * catGF ^ 19 - 342 * X ^ 8 * catGF ^ 18 * d⁄dX ℚ catGF) := by
    have h := congrArg (d⁄dX ℚ) hY'
    simp [Derivation.leibniz_pow, ← map_ofNat C] at h
    simp only [map_ofNat] at h
    linear_combination W * h - d⁄dX ℚ Y * hW'
  have hW3_ne : W ^ 3 ≠ 0 :=
    ne_of_apply_ne constantCoeff (by simp [W])
  refine mul_left_cancel₀ hW3_ne ?_
  rw [mul_zero]
  have hstep :
      W ^ 3 * ((6 * X + 80) * Y + (14 * X ^ 2 - 3 * X) * d⁄dX ℚ Y +
        (4 * X ^ 3 - X ^ 2) * d⁄dX ℚ (d⁄dX ℚ Y)) =
      W ^ 3 * ((6 * X + 80) * Y) +
        (14 * X ^ 2 - 3 * X) * W ^ 2 * (W * d⁄dX ℚ Y) +
        (4 * X ^ 3 - X ^ 2) * W * (W ^ 2 * d⁄dX ℚ (d⁄dX ℚ Y)) := by ring
  rw [hstep, hY'']
  linear_combination
    (4 * X ^ 3 - X ^ 2) * 2 * hY'
    + (4 * X ^ 3 - X ^ 2) * 144 * X ^ 7 * catGF ^ 17 * W ^ 2 * hC'
    + (4 * X ^ 3 - X ^ 2) * 8 * X ^ 7 * catGF ^ 18 * W * hW'
    + (4 * X ^ 3 - X ^ 2) * (-342 * X ^ 8 * catGF ^ 18) * W * hC'
    + (14 * X ^ 2 - 3 * X) * W ^ 2 * hY'
    + (-18 * catGF ^ 18 * X ^ 9 * (8 * catGF * X ^ 2 - 38 * catGF * X + 19)) * hC

private lemma aPath_mathar_rat (n : ℕ) (hn : 9 ≤ n) :
    -((n : ℚ) + 10) * ((n : ℚ) - 8) * (aPath n : ℚ) +
      2 * (n : ℚ) * (2 * (n : ℚ) + 1) * (aPath (n - 1) : ℚ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (k + 9)) pathGF_ode
  simp only [map_zero, map_add, map_sub, ← map_ofNat C, add_mul, sub_mul, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative] at h
  simp only [pathGF, coeff_mk] at h
  push_cast at h ⊢
  linarith

private lemma parent_rec (n : ℕ) (hn : 9 ≤ n) :
    -((n : ℚ) + 10) * ((n : ℚ) - 8) * a n + 2 * (n : ℚ) * (2 * (n : ℚ) + 1) * a (n - 1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have f := Nat.factorial_succ
  simp only [a, mul_add, Nat.add_sub_cancel, Nat.reduceMul, Nat.reduceSubDiff, add_assoc,
    Nat.reduceAdd]
  rw [f k, f (k + 18), f (2 * k + 18), f (2 * k + 17)]
  push_cast
  field_simp
  ring

private lemma aPath_lt_eight (n : ℕ) (hn : n < 8) : aPath n = 0 := by
  have hc := congrArg (coeff n) pathGF_eq
  simp only [pathGF, coeff_mk, coeff_X_pow_mul', show ¬ (8 ≤ n) by omega, ↓reduceIte] at hc
  exact_mod_cast hc

private lemma aPath_eq_a (n : ℕ) (hn : 8 ≤ n) : (aPath n : ℚ) = a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    have hc := congrArg (coeff 8) pathGF_eq
    simp only [pathGF, coeff_mk, coeff_X_pow_mul', le_refl, ↓reduceIte, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow] at hc
    have hcc : constantCoeff catGF = 1 := by simp [catGF]
    rw [hcc, one_pow] at hc
    have ha8 : a 8 = 1 := by
      unfold a
      norm_num [Nat.factorial]
    rw [hc, ha8]
  | succ k ih =>
    have hP := aPath_mathar_rat (k + 1 + 8) (by omega)
    have hA := parent_rec (k + 1 + 8) (by omega)
    have hsub : k + 1 + 8 - 1 = k + 8 := by omega
    rw [hsub, ih (by omega)] at hP
    rw [hsub] at hA
    have hdiff : -(((k + 1 + 8 : ℕ) : ℚ) + 10) * (((k + 1 + 8 : ℕ) : ℚ) - 8) *
        ((aPath (k + 1 + 8) : ℚ) - a (k + 1 + 8)) = 0 := by
      linarith
    have hne : -(((k + 1 + 8 : ℕ) : ℚ) + 10) * (((k + 1 + 8 : ℕ) : ℚ) - 8) ≠ 0 := by
      have h1 : (((k + 1 + 8 : ℕ) : ℚ) + 10) ≠ 0 := by positivity
      have h2 : (((k + 1 + 8 : ℕ) : ℚ) - 8) ≠ 0 := by
        push_cast; linarith
      exact mul_ne_zero (neg_ne_zero.mpr h1) h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

private lemma aPath_mathar_int (n : ℕ) (hn : 9 ≤ n) :
    -((n : ℤ) + 10) * ((n : ℤ) - 8) * (aPath n : ℤ) +
      2 * (n : ℤ) * (2 * (n : ℤ) + 1) * (aPath (n - 1) : ℤ) = 0 := by
  have hQ := aPath_mathar_rat n hn
  exact_mod_cast hQ

private lemma pathGF_alg_eq :
    (1 + sqrtOneSubFourX - 2 * X) ^ 5 * pathGF =
      2 * (-1 + sqrtOneSubFourX + 2 * X) ^ 4 := by
  have hR0 : (-4 * X : ℚ⟦X⟧).constantCoeff = 0 := by simp
  have u : HasSubst (-4 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' hR0
  have hf_sq : sqrtOneSubFourX ^ 2 = 1 - 4 * X := by
    rw [sqrtOneSubFourX, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  have hf_cc : constantCoeff sqrtOneSubFourX = 1 := by
    have hf0 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
      simp [PowerSeries.binomialSeries]
    have h0 := PowerSeries.constantCoeff_subst_eq_zero hR0
      (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf0
    rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← sqrtOneSubFourX] at h0
    simp only [map_sub, map_one] at h0
    change constantCoeff sqrtOneSubFourX - 1 = 0 at h0
    linarith
  have hC : X * catGF ^ 2 - catGF + 1 = 0 := by linear_combination -catGF_eq
  have hW_sq : (1 - 2 * X * catGF) ^ 2 = 1 - 4 * X := by
    linear_combination 4 * X * hC
  have hdiff : (1 - 2 * X * catGF - sqrtOneSubFourX) * (1 - 2 * X * catGF + sqrtOneSubFourX) = 0 := by
    linear_combination hW_sq - hf_sq
  have hsum_ne : (1 - 2 * X * catGF + sqrtOneSubFourX) ≠ 0 :=
    ne_of_apply_ne constantCoeff (by simp [hf_cc])
  have hf_eq : sqrtOneSubFourX = 1 - 2 * X * catGF := by
    have hsub : 1 - 2 * X * catGF - sqrtOneSubFourX = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hsum_ne
    linear_combination -hsub
  rw [pathGF_eq, hf_eq]
  have h1 : (1 + (1 - 2 * X * catGF) - 2 * X : ℚ⟦X⟧) = 2 * (1 - X * catGF - X) := by ring
  have h2 : (-1 + (1 - 2 * X * catGF) + 2 * X : ℚ⟦X⟧) = 2 * X * (1 - catGF) := by ring
  have h3 : (1 - catGF : ℚ⟦X⟧) = -X * catGF ^ 2 := by linear_combination hC
  have h4 : (1 - X * catGF - X : ℚ⟦X⟧) = (1 - X * catGF) ^ 2 := by
    linear_combination -X * hC
  have h5 : (1 - X * catGF) * catGF = 1 := one_sub_X_catGF
  rw [h1, h2, h3, h4]
  calc
    (2 * (1 - X * catGF) ^ 2) ^ 5 * (X ^ 8 * catGF ^ 18)
        = 32 * X ^ 8 * ((1 - X * catGF) * catGF) ^ 10 * catGF ^ 8 := by ring
    _ = 32 * X ^ 8 * 1 ^ 10 * catGF ^ 8 := by rw [h5]
    _ = 2 * (2 * X * (-X * catGF ^ 2)) ^ 4 := by ring

end A268447C2

theorem OMA.solution : type_of% @OMA.S_oeis_a268447_c2.main :=
  ⟨A268447C2.parent_rec, ⟨A268447C2.aPath_lt_eight, A268447C2.aPath_eq_a⟩,
    A268447C2.aPath_mathar_int, A268447C2.pathGF_ode, A268447C2.pathGF_alg_eq⟩
