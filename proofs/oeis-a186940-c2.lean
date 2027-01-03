import OMAStatements.S_oeis_a186940_c2

/-!
# Proof of OEIS A186940-c2

Authored by `@pankajarm`.
Conjunct (1) adapts the parent proof of `oeis-a186940` by `@PrimordialAA` (first proof,
PR 33772), `@jacksundaynature` (PR 132441), and `@mikkolaaks0` (current proof on `main`,
blob `1108e66249a9`), extending `@vivanpoddar`'s parent statement (PR 18270).
Conjuncts (2) and (3) establish the exact first-return decomposition for Schröder paths
and hill-free Schröder paths (`A114709`), deduce the power-series identities
`R_s = 1 + X * R_s + X * R_s^2` and `(1 + X - X^2 - X * R_s) * A_name = 1`, prove
`(aName n : ℚ) = a n` for all `n`, and transfer R. J. Mathar's order-5 recurrence
directly to `aName`.
-/

namespace OMA.S_oeis_a186940_c2

open PowerSeries

private lemma hS_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma parent_part :
    ∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℚ) + 3) * a n + (-17 * (n : ℚ) + 10) * a (n - 1) + (-6 * (n : ℚ) - 6) * a (n - 2)
        + (20 * (n : ℚ) - 10) * a (n - 3) + (-9 * (n : ℚ) + 9) * a (n - 4)
        + ((n : ℚ) - 2) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have hS := hS_sq
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key :
      (12 * X - 68 * X ^ 2 - 24 * X ^ 3 + 80 * X ^ 4 - 36 * X ^ 5 + 4 * X ^ 6) * d⁄dX ℚ G
        + (40 * X - 48 * X ^ 2 + 120 * X ^ 3 - 72 * X ^ 4 + 8 * X ^ 5) * G =
      12 * X - 28 * X ^ 2 + 36 * X ^ 3 - 4 * X ^ 4 := by
    linear_combination -X * ((-2 + 12 * X - 2 * X ^ 2) * h2 - (6 - 2 * X) * hG + (S * h1
      - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m + 6)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h / 4

/-! ## Combinatorial first-return decomposition for Schröder paths and A114709 -/

private def stepLen : SchroderStep → ℕ
  | .U => 1
  | .D => 1
  | .H => 2

private def pathLen (w : List SchroderStep) : ℕ :=
  (w.map stepLen).sum

private lemma pathLen_nil : pathLen [] = 0 := rfl

private lemma pathLen_cons (s : SchroderStep) (w : List SchroderStep) :
    pathLen (s :: w) = stepLen s + pathLen w := rfl

private lemma pathLen_append (u v : List SchroderStep) :
    pathLen (u ++ v) = pathLen u + pathLen v := by
  simp [pathLen]

private lemma mem_pathsOfLen : ∀ L : ℕ, ∀ w : List SchroderStep,
    w ∈ pathsOfLen L ↔ pathLen w = L := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro w
    rcases L with _ | _ | L
    · simp only [pathsOfLen, List.mem_singleton]
      cases w with
      | nil => simp [pathLen]
      | cons s rest =>
        cases s <;> simp [pathLen, stepLen]
    · simp only [pathsOfLen, List.mem_cons, List.not_mem_nil, or_false]
      cases w with
      | nil => simp [pathLen]
      | cons s rest =>
        cases s with
        | U =>
          simp only [List.cons.injEq, true_and, reduceCtorEq, false_and, or_false, pathLen_cons,
            stepLen]
          constructor
          · rintro rfl; rfl
          · intro h
            have h0 : pathLen rest = 0 := by omega
            have hm := (ih 0 (by omega) rest).mpr h0
            simpa [pathsOfLen] using hm
        | D =>
          simp only [List.cons.injEq, reduceCtorEq, false_and, false_or, true_and, pathLen_cons,
            stepLen]
          constructor
          · rintro rfl; rfl
          · intro h
            have h0 : pathLen rest = 0 := by omega
            have hm := (ih 0 (by omega) rest).mpr h0
            simpa [pathsOfLen] using hm
        | H =>
          simp [pathLen_cons, stepLen]
          omega
    · simp only [pathsOfLen, List.mem_append, List.mem_map]
      cases w with
      | nil => simp [pathLen]
      | cons s rest =>
        cases s with
        | U =>
          simp [pathLen_cons, stepLen, ih (L + 1) (by omega)]
          exact ⟨fun h => by omega, fun h => by omega⟩
        | D =>
          simp [pathLen_cons, stepLen, ih (L + 1) (by omega)]
          exact ⟨fun h => by omega, fun h => by omega⟩
        | H =>
          simp [pathLen_cons, stepLen, ih L (by omega)]
          exact ⟨fun h => by omega, fun h => by omega⟩

private lemma nodup_pathsOfLen : ∀ L : ℕ, (pathsOfLen L).Nodup := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    rcases L with _ | _ | L
    · simp [pathsOfLen]
    · simp [pathsOfLen]
    · simp only [pathsOfLen]
      have h1 : ((pathsOfLen (L + 1)).map (SchroderStep.U :: ·)).Nodup :=
        (ih (L + 1) (by omega)).map (fun _ _ h => (List.cons.inj h).2)
      have h2 : ((pathsOfLen (L + 1)).map (SchroderStep.D :: ·)).Nodup :=
        (ih (L + 1) (by omega)).map (fun _ _ h => (List.cons.inj h).2)
      have h3 : ((pathsOfLen L).map (SchroderStep.H :: ·)).Nodup :=
        (ih L (by omega)).map (fun _ _ h => (List.cons.inj h).2)
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
      · intro a ha b hb hab
        simp only [List.mem_map] at ha hb
        rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩
        cases hab
      · intro a ha b hb hab
        simp only [List.mem_append, List.mem_map] at ha hb
        rcases hb with ⟨_, _, rfl⟩
        rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hab

private lemma isSchroderFrom_append : ∀ u : List SchroderStep, ∀ h d v,
    isSchroderFrom d u = true → isSchroderFrom (h + d) (u ++ v) = isSchroderFrom h v := by
  intro u
  induction u with
  | nil =>
    intro h d v hu
    simp only [isSchroderFrom, decide_eq_true_eq] at hu
    subst hu
    simp
  | cons s rest ih =>
    intro h d v hu
    cases s with
    | U =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, isSchroderFrom]
      exact ih h (d + 1) v hu
    | D =>
      cases d with
      | zero => simp [isSchroderFrom] at hu
      | succ d =>
        simp only [isSchroderFrom] at hu
        simp only [List.cons_append, Nat.add_succ, isSchroderFrom]
        exact ih h d v hu
    | H =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, isSchroderFrom]
      exact ih h d v hu

private lemma isHillFreeFrom_append_pos : ∀ u : List SchroderStep, ∀ h d v,
    isSchroderFrom d u = true →
    isHillFreeFrom (h + 1 + d) (u ++ v) = isHillFreeFrom (h + 1) v := by
  intro u
  induction u with
  | nil =>
    intro h d v hu
    simp only [isSchroderFrom, decide_eq_true_eq] at hu
    subst hu
    simp
  | cons s rest ih =>
    intro h d v hu
    cases s with
    | U =>
      simp only [isSchroderFrom] at hu
      have hne : h + 1 + d = (h + d) + 1 := by omega
      simp only [List.cons_append]
      rw [hne]
      cases rest with
      | nil => simp [isSchroderFrom] at hu
      | cons s2 rest2 =>
        simp only [isHillFreeFrom]
        have hidx : h + d + 1 + 1 = h + 1 + (d + 1) := by omega
        rw [hidx]
        exact ih h (d + 1) v hu
    | D =>
      cases d with
      | zero => simp [isSchroderFrom] at hu
      | succ d =>
        simp only [isSchroderFrom] at hu
        simp only [List.cons_append, Nat.add_succ, isHillFreeFrom]
        exact ih h d v hu
    | H =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, isHillFreeFrom]
      exact ih h d v hu

private lemma xAxisHFrom_append_pos : ∀ u : List SchroderStep, ∀ h d v,
    isSchroderFrom d u = true →
    xAxisHFrom (h + 1 + d) (u ++ v) = xAxisHFrom (h + 1) v := by
  intro u
  induction u with
  | nil =>
    intro h d v hu
    simp only [isSchroderFrom, decide_eq_true_eq] at hu
    subst hu
    simp
  | cons s rest ih =>
    intro h d v hu
    cases s with
    | U =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, xAxisHFrom]
      have hidx : h + 1 + d + 1 = h + 1 + (d + 1) := by omega
      rw [hidx]
      exact ih h (d + 1) v hu
    | D =>
      cases d with
      | zero => simp [isSchroderFrom] at hu
      | succ d =>
        simp only [isSchroderFrom] at hu
        simp only [List.cons_append, Nat.add_succ, xAxisHFrom]
        exact ih h d v hu
    | H =>
      simp only [isSchroderFrom] at hu
      have hne : h + 1 + d = (h + d) + 1 := by omega
      simp only [List.cons_append]
      rw [hne, xAxisHFrom, ← hne]
      exact ih h d v hu

private lemma pathLen_even_of_schroder : ∀ w : List SchroderStep, ∀ d,
    isSchroderFrom d w = true → (pathLen w + d) % 2 = 0 := by
  intro w
  induction w with
  | nil =>
    intro d hd
    simp only [isSchroderFrom, decide_eq_true_eq] at hd
    subst hd; simp [pathLen]
  | cons s rest ih =>
    intro d hd
    cases s with
    | U =>
      have := ih (d + 1) hd
      simp only [pathLen_cons, stepLen]; omega
    | D =>
      cases d with
      | zero => simp [isSchroderFrom] at hd
      | succ d =>
        have := ih d hd
        simp only [pathLen_cons, stepLen]; omega
    | H =>
      have := ih d hd
      simp only [pathLen_cons, stepLen]; omega

/-- First-return decomposition scanner starting at height `d + 1`. -/
private def splitFR : ℕ → List SchroderStep → Option (List SchroderStep × List SchroderStep)
  | _, [] => none
  | 0, .D :: rest => some ([], rest)
  | d + 1, .D :: rest =>
    match splitFR d rest with
    | some (u, v) => some (.D :: u, v)
    | none => none
  | d, .U :: rest =>
    match splitFR (d + 1) rest with
    | some (u, v) => some (.U :: u, v)
    | none => none
  | d, .H :: rest =>
    match splitFR d rest with
    | some (u, v) => some (.H :: u, v)
    | none => none

private lemma splitFR_append : ∀ u : List SchroderStep, ∀ d v,
    isSchroderFrom d u = true → splitFR d (u ++ .D :: v) = some (u, v) := by
  intro u
  induction u with
  | nil =>
    intro d v hu
    simp only [isSchroderFrom, decide_eq_true_eq] at hu
    subst hu
    simp [splitFR]
  | cons s rest ih =>
    intro d v hu
    cases s with
    | U =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, splitFR, ih (d + 1) v hu]
    | D =>
      cases d with
      | zero => simp [isSchroderFrom] at hu
      | succ d =>
        simp only [isSchroderFrom] at hu
        simp only [List.cons_append, splitFR, ih d v hu]
    | H =>
      simp only [isSchroderFrom] at hu
      simp only [List.cons_append, splitFR, ih d v hu]

private lemma splitFR_of_schroder : ∀ w : List SchroderStep, ∀ d,
    isSchroderFrom (d + 1) w = true →
    ∃ u v, splitFR d w = some (u, v) ∧ w = u ++ .D :: v ∧
      isSchroderFrom d u = true ∧ isSchroderFrom 0 v = true := by
  intro w
  induction w with
  | nil =>
    intro d hw
    simp [isSchroderFrom] at hw
  | cons s rest ih =>
    intro d hw
    cases s with
    | U =>
      simp only [isSchroderFrom] at hw
      obtain ⟨u, v, hsp, heq, hu, hv⟩ := ih (d + 1) hw
      refine ⟨.U :: u, v, ?_, ?_, hu, hv⟩
      · simp [splitFR, hsp]
      · simp [heq]
    | D =>
      cases d with
      | zero =>
        simp only [isSchroderFrom] at hw
        exact ⟨[], rest, by simp [splitFR], rfl, by simp [isSchroderFrom], hw⟩
      | succ d =>
        simp only [isSchroderFrom] at hw
        obtain ⟨u, v, hsp, heq, hu, hv⟩ := ih d hw
        refine ⟨.D :: u, v, ?_, ?_, hu, hv⟩
        · simp [splitFR, hsp]
        · simp [heq]
    | H =>
      simp only [isSchroderFrom] at hw
      obtain ⟨u, v, hsp, heq, hu, hv⟩ := ih d hw
      refine ⟨.H :: u, v, ?_, ?_, hu, hv⟩
      · simp [splitFR, hsp]
      · simp [heq]

private def schroderFinset (n : ℕ) : Finset (List SchroderStep) :=
  ((pathsOfLen (2 * n)).filter (fun w => isSchroderFrom 0 w)).toFinset

private def schroderNum (n : ℕ) : ℕ := (schroderFinset n).card

private def hillFreeFinset (n k : ℕ) : Finset (List SchroderStep) :=
  ((pathsOfLen (2 * n)).filter (fun w =>
    isSchroderFrom 0 w && isHillFreeFrom 0 w && decide (xAxisHFrom 0 w = k))).toFinset

private lemma mem_schroderFinset {n : ℕ} {w : List SchroderStep} :
    w ∈ schroderFinset n ↔ pathLen w = 2 * n ∧ isSchroderFrom 0 w = true := by
  simp [schroderFinset, mem_pathsOfLen]

private lemma mem_hillFreeFinset {n k : ℕ} {w : List SchroderStep} :
    w ∈ hillFreeFinset n k ↔
      pathLen w = 2 * n ∧ isSchroderFrom 0 w = true ∧ isHillFreeFrom 0 w = true ∧
        xAxisHFrom 0 w = k := by
  simp [hillFreeFinset, mem_pathsOfLen, and_assoc]

private lemma A114709_eq_card (n k : ℕ) : A114709 n k = (hillFreeFinset n k).card := by
  unfold A114709 hillFreeFinset
  rw [List.toFinset_card_of_nodup ((nodup_pathsOfLen (2 * n)).filter _)]

private lemma schroderNum_zero : schroderNum 0 = 1 := by
  have h : schroderFinset 0 = {[]} := by
    ext w
    rw [mem_schroderFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩
      have hm := (mem_pathsOfLen 0 w).mpr hlen
      simpa [pathsOfLen] using hm
    · rintro rfl; simp [pathLen, isSchroderFrom]
  simp [schroderNum, h]

private lemma schroderNum_succ (n : ℕ) :
    schroderNum (n + 1) = schroderNum n +
      ∑ m ∈ Finset.range (n + 1), schroderNum m * schroderNum (n - m) := by
  unfold schroderNum
  let SH := (schroderFinset (n + 1)).filter (fun w => w.head? = some .H)
  let SU := (schroderFinset (n + 1)).filter (fun w => w.head? = some .U)
  have hdisj : Disjoint SH SU := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [SH, SU, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hunion : schroderFinset (n + 1) = SH ∪ SU := by
    ext w
    simp only [SH, SU, Finset.mem_union, Finset.mem_filter, mem_schroderFinset]
    constructor
    · rintro ⟨hlen, hsch⟩
      cases w with
      | nil => simp [pathLen] at hlen
      | cons s rest =>
        cases s with
        | U => exact Or.inr ⟨⟨hlen, hsch⟩, rfl⟩
        | D => simp [isSchroderFrom] at hsch
        | H => exact Or.inl ⟨⟨hlen, hsch⟩, rfl⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun w _ => w.tail) ?_ ?_ ?_
    · intro w hw
      simp only [SH, Finset.mem_filter, mem_schroderFinset] at hw
      cases w with
      | nil => simp at hw
      | cons s rest =>
        simp only [List.head?_cons, Option.some.injEq] at hw
        rcases hw with ⟨⟨hlen, hsch⟩, rfl⟩
        rw [mem_schroderFinset]
        simp only [List.tail_cons, pathLen_cons, stepLen] at hlen ⊢
        exact ⟨by omega, hsch⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [SH, Finset.mem_filter] at hw₁ hw₂
      cases w₁ <;> cases w₂ <;> simp_all
    · intro w hw
      rw [mem_schroderFinset] at hw
      refine ⟨.H :: w, ?_, rfl⟩
      simp only [SH, Finset.mem_filter, mem_schroderFinset, pathLen_cons, stepLen, isSchroderFrom,
        List.head?_cons]
      exact ⟨⟨by omega, hw.2⟩, trivial⟩
  · have hsum_card : ∑ m ∈ Finset.range (n + 1),
        (schroderFinset m).card * (schroderFinset (n - m)).card =
        ((Finset.range (n + 1)).sigma (fun m => schroderFinset m ×ˢ schroderFinset (n - m))).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.card_product]
    rw [hsum_card]
    refine Finset.card_bij
      (fun x _ => .U :: (x.2.1 ++ .D :: x.2.2))
      ?_ ?_ ?_ |>.symm
    · rintro ⟨m, u, v⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset] at hx
      rcases hx with ⟨hm, ⟨hu_len, hu_sch⟩, ⟨hv_len, hv_sch⟩⟩
      simp only [SU, Finset.mem_filter, mem_schroderFinset]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · simp only [pathLen_cons, pathLen_append, stepLen]
        omega
      · simp only [isSchroderFrom]
        have h1 := isSchroderFrom_append u 1 0 (.D :: v) hu_sch
        simp only [Nat.add_zero] at h1
        rw [h1]
        exact hv_sch
    · rintro ⟨m₁, u₁, v₁⟩ hx₁ ⟨m₂, u₂, v₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset] at hx₁ hx₂
      have htail : u₁ ++ .D :: v₁ = u₂ ++ .D :: v₂ := (List.cons.inj heq).2
      have hsp := congrArg (splitFR 0) htail
      rw [splitFR_append u₁ 0 v₁ hx₁.2.1.2, splitFR_append u₂ 0 v₂ hx₂.2.1.2] at hsp
      simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      have hm : m₁ = m₂ := by omega
      subst hm
      rfl
    · intro w hw
      simp only [SU, Finset.mem_filter, mem_schroderFinset] at hw
      cases w with
      | nil => simp at hw
      | cons s rest =>
        simp only [List.head?_cons, Option.some.injEq] at hw
        rcases hw with ⟨⟨hlen, hsch⟩, rfl⟩
        simp only [isSchroderFrom] at hsch
        obtain ⟨u, v, _, rfl, hu, hv⟩ := splitFR_of_schroder rest 0 hsch
        have heven := pathLen_even_of_schroder u 0 hu
        set m := pathLen u / 2
        have hmu : pathLen u = 2 * m := by omega
        simp only [pathLen_cons, pathLen_append, stepLen] at hlen
        have hmv : pathLen v = 2 * (n - m) := by omega
        refine ⟨⟨m, u, v⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset]
        exact ⟨by omega, ⟨hmu, hu⟩, ⟨hmv, hv⟩⟩

private lemma A114709_zero (k : ℕ) : A114709 0 k = if k = 0 then 1 else 0 := by
  rw [A114709_eq_card]
  by_cases hk : k = 0
  · subst hk
    have h : hillFreeFinset 0 0 = {[]} := by
      ext w
      rw [mem_hillFreeFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, _⟩
        have hm := (mem_pathsOfLen 0 w).mpr hlen
        simpa [pathsOfLen] using hm
      · rintro rfl; simp [pathLen, isSchroderFrom, isHillFreeFrom, xAxisHFrom]
    simp [h]
  · have h : hillFreeFinset 0 k = ∅ := by
      ext w
      simp only [mem_hillFreeFinset, Finset.notMem_empty, iff_false]
      rintro ⟨hlen, _, _, hx⟩
      have hm := (mem_pathsOfLen 0 w).mpr hlen
      have hw : w = [] := by simpa [pathsOfLen] using hm
      subst hw
      simp [xAxisHFrom] at hx
      exact hk hx.symm
    simp [h, hk]

private lemma A114709_succ (n k : ℕ) :
    A114709 (n + 1) k = (if 0 < k then A114709 n (k - 1) else 0) +
      ∑ m ∈ Finset.range n, schroderNum (m + 1) * A114709 (n - 1 - m) k := by
  rw [A114709_eq_card]
  let SH := (hillFreeFinset (n + 1) k).filter (fun w => w.head? = some .H)
  let SU := (hillFreeFinset (n + 1) k).filter (fun w => w.head? = some .U)
  have hdisj : Disjoint SH SU := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [SH, SU, Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  have hunion : hillFreeFinset (n + 1) k = SH ∪ SU := by
    ext w
    simp only [SH, SU, Finset.mem_union, Finset.mem_filter, mem_hillFreeFinset]
    constructor
    · rintro ⟨hlen, hsch, hhf, hx⟩
      cases w with
      | nil => simp [pathLen] at hlen
      | cons s rest =>
        cases s with
        | U => exact Or.inr ⟨⟨hlen, hsch, hhf, hx⟩, rfl⟩
        | D => simp [isSchroderFrom] at hsch
        | H => exact Or.inl ⟨⟨hlen, hsch, hhf, hx⟩, rfl⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hk : 0 < k
    · rw [if_pos hk, A114709_eq_card]
      refine Finset.card_bij (fun w _ => w.tail) ?_ ?_ ?_
      · intro w hw
        simp only [SH, Finset.mem_filter, mem_hillFreeFinset] at hw
        cases w with
        | nil => simp at hw
        | cons s rest =>
          simp only [List.head?_cons, Option.some.injEq] at hw
          rcases hw with ⟨⟨hlen, hsch, hhf, hx⟩, rfl⟩
          rw [mem_hillFreeFinset]
          simp only [List.tail_cons, pathLen_cons, stepLen] at hlen ⊢
          simp only [xAxisHFrom] at hx
          exact ⟨by omega, hsch, hhf, by omega⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [SH, Finset.mem_filter] at hw₁ hw₂
        cases w₁ <;> cases w₂ <;> simp_all
      · intro w hw
        rw [mem_hillFreeFinset] at hw
        refine ⟨.H :: w, ?_, rfl⟩
        simp only [SH, Finset.mem_filter, mem_hillFreeFinset, pathLen_cons, stepLen,
          isSchroderFrom, isHillFreeFrom, xAxisHFrom, List.head?_cons]
        exact ⟨⟨by omega, hw.2.1, hw.2.2.1, by omega⟩, trivial⟩
    · rw [if_neg hk]
      have h0 : SH = ∅ := by
        ext w
        simp only [SH, Finset.mem_filter, mem_hillFreeFinset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, _, _, hx⟩, hhd⟩
        cases w with
        | nil => simp at hhd
        | cons s rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp only [xAxisHFrom] at hx
          omega
      simp [h0]
  · have hsum_card : ∑ m ∈ Finset.range n,
        schroderNum (m + 1) * A114709 (n - 1 - m) k =
        ((Finset.range n).sigma (fun m =>
          schroderFinset (m + 1) ×ˢ hillFreeFinset (n - 1 - m) k)).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.card_product, A114709_eq_card, schroderNum]
    rw [hsum_card]
    refine (Finset.card_bij
      (fun x _ => .U :: (x.2.1 ++ .D :: x.2.2))
      ?_ ?_ ?_).symm
    · rintro ⟨m, u, v⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset,
        mem_hillFreeFinset] at hx
      rcases hx with ⟨hm, ⟨hu_len, hu_sch⟩, ⟨hv_len, hv_sch, hv_hf, hv_x⟩⟩
      simp only [SU, Finset.mem_filter, mem_hillFreeFinset]
      have hu_ne : u ≠ [] := by
        intro h0; subst h0; simp [pathLen] at hu_len
      refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · simp only [pathLen_cons, pathLen_append, stepLen]; omega
      · simp only [isSchroderFrom]
        have h1 := isSchroderFrom_append u 1 0 (.D :: v) hu_sch
        simp only [Nat.add_zero] at h1
        rw [h1]
        exact hv_sch
      · cases u with
        | nil => exact absurd rfl hu_ne
        | cons s rest =>
          have hhf_step : isHillFreeFrom 0 (.U :: ((s :: rest) ++ .D :: v)) =
              isHillFreeFrom 1 ((s :: rest) ++ .D :: v) := by
            cases s with
            | U => rfl
            | D => simp [isSchroderFrom] at hu_sch
            | H => rfl
          rw [hhf_step]
          have h1 := isHillFreeFrom_append_pos (s :: rest) 0 0 (.D :: v) hu_sch
          simp only [Nat.zero_add, Nat.add_zero] at h1
          rw [h1]
          exact hv_hf
      · simp only [xAxisHFrom]
        have h1 := xAxisHFrom_append_pos u 0 0 (.D :: v) hu_sch
        simp only [Nat.zero_add, Nat.add_zero] at h1
        rw [h1]
        exact hv_x
    · rintro ⟨m₁, u₁, v₁⟩ hx₁ ⟨m₂, u₂, v₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset,
        mem_hillFreeFinset] at hx₁ hx₂
      have htail : u₁ ++ .D :: v₁ = u₂ ++ .D :: v₂ := (List.cons.inj heq).2
      have hsp := congrArg (splitFR 0) htail
      rw [splitFR_append u₁ 0 v₁ hx₁.2.1.2, splitFR_append u₂ 0 v₂ hx₂.2.1.2] at hsp
      simp only [Option.some.injEq, Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl, rfl⟩
      have hm : m₁ = m₂ := by omega
      subst hm
      rfl
    · intro w hw
      simp only [SU, Finset.mem_filter, mem_hillFreeFinset] at hw
      cases w with
      | nil => simp at hw
      | cons s rest =>
        simp only [List.head?_cons, Option.some.injEq] at hw
        rcases hw with ⟨⟨hlen, hsch, hhf, hx⟩, rfl⟩
        simp only [isSchroderFrom] at hsch
        obtain ⟨u, v, _, rfl, hu, hv⟩ := splitFR_of_schroder rest 0 hsch
        have hu_ne : u ≠ [] := by
          intro h0; subst h0
          simp [isHillFreeFrom] at hhf
        have heven := pathLen_even_of_schroder u 0 hu
        have hu_pos : 0 < pathLen u := by
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons s' _ => cases s' <;> simp [pathLen_cons, stepLen]
        set m := pathLen u / 2 - 1
        have hmu : pathLen u = 2 * (m + 1) := by omega
        simp only [pathLen_cons, pathLen_append, stepLen] at hlen
        have hmv : pathLen v = 2 * (n - 1 - m) := by omega
        have hv_hf : isHillFreeFrom 0 v = true := by
          cases u with
          | nil => exact absurd rfl hu_ne
          | cons s' rest' =>
            have hhf_step : isHillFreeFrom 0 (.U :: ((s' :: rest') ++ .D :: v)) =
                isHillFreeFrom 1 ((s' :: rest') ++ .D :: v) := by
              cases s' with
              | U => rfl
              | D => simp [isSchroderFrom] at hu
              | H => rfl
            rw [hhf_step] at hhf
            have h1 := isHillFreeFrom_append_pos (s' :: rest') 0 0 (.D :: v) hu
            simp only [Nat.zero_add, Nat.add_zero] at h1
            rw [h1] at hhf
            exact hhf
        have hv_x : xAxisHFrom 0 v = k := by
          simp only [xAxisHFrom] at hx
          have h1 := xAxisHFrom_append_pos u 0 0 (.D :: v) hu
          simp only [Nat.zero_add, Nat.add_zero] at h1
          rw [h1] at hx
          exact hx
        refine ⟨⟨m, u, v⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_schroderFinset,
          mem_hillFreeFinset]
        exact ⟨by omega, ⟨hmu, hu⟩, ⟨hmv, hv, hv_hf, hv_x⟩⟩

private lemma A114709_eq_zero_of_lt {n k : ℕ} (h : n < k) : A114709 n k = 0 := by
  rw [A114709_eq_card]
  have hle : ∀ w : List SchroderStep, ∀ d, 2 * xAxisHFrom d w ≤ pathLen w := by
    intro w
    induction w with
    | nil => intro _; simp [xAxisHFrom, pathLen]
    | cons s rest ih =>
      intro d
      cases s with
      | U => have := ih (d + 1); simp only [xAxisHFrom, pathLen_cons, stepLen]; omega
      | D =>
        cases d with
        | zero => simp [xAxisHFrom, pathLen_cons, stepLen]
        | succ d => have := ih d; simp only [xAxisHFrom, pathLen_cons, stepLen]; omega
      | H =>
        cases d with
        | zero => have := ih 0; simp only [xAxisHFrom, pathLen_cons, stepLen]; omega
        | succ d => have := ih (d + 1); simp only [xAxisHFrom, pathLen_cons, stepLen]; omega
  have hempty : hillFreeFinset n k = ∅ := by
    ext w
    simp only [mem_hillFreeFinset, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, _, _, hx⟩
    have := hle w 0
    omega
  simp [hempty]

private lemma aName_eq_sum_range (n : ℕ) :
    aName n = ∑ k ∈ Finset.range (n + 1), A114709 (n - k) k := by
  unfold aName
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [Finset.sum_subset hsub]
  intro k hk hk'
  rw [Finset.mem_range] at hk hk'
  exact A114709_eq_zero_of_lt (by omega)

private lemma aName_zero : aName 0 = 1 := by
  simp [aName, A114709_zero]

private lemma aName_one : aName 1 = 0 := by
  rw [aName_eq_sum_range]
  simp [Finset.sum_range_succ, A114709_zero, A114709_succ]

private lemma aName_rec (n : ℕ) (hn : 2 ≤ n) :
    aName n = aName (n - 2) +
      ∑ m ∈ Finset.range (n - 1), schroderNum (m + 1) * aName (n - 2 - m) := by
  rw [aName_eq_sum_range n]
  have hsplit : ∑ k ∈ Finset.range (n + 1), A114709 (n - k) k =
      ∑ k ∈ Finset.range n, A114709 (n - k) k := by
    rw [Finset.sum_range_succ, Nat.sub_self, A114709_zero, if_neg (by omega), add_zero]
  rw [hsplit]
  have hstep : ∑ k ∈ Finset.range n, A114709 (n - k) k =
      (∑ k ∈ Finset.range n, if 0 < k then A114709 (n - 1 - k) (k - 1) else 0) +
      ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (n - 1 - k),
        schroderNum (m + 1) * A114709 (n - 2 - k - m) k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hnk : n - k = (n - 1 - k) + 1 := by omega
    rw [hnk, A114709_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    congr 2; omega
  rw [hstep]
  congr 1
  · have hrange : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
    rw [hrange, Finset.sum_range_succ']
    simp only [lt_irrefl, ↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.succ_pos]
    rw [aName_eq_sum_range (n - 2)]
    have hrange2 : Finset.range (n - 1) = Finset.range ((n - 2) + 1) :=
      congrArg Finset.range (by omega)
    rw [hrange2]
    apply Finset.sum_congr rfl
    intro k _
    congr 1; omega
  · have hpad : ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (n - 1 - k),
        schroderNum (m + 1) * A114709 (n - 2 - k - m) k =
        ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range (n - 1),
          if m < n - 1 - k then schroderNum (m + 1) * A114709 (n - 2 - k - m) k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hpad, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [aName_eq_sum_range (n - 2 - m), Finset.mul_sum]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hflt : (Finset.range n).filter (fun k => m < n - 1 - k) =
        Finset.range (n - 2 - m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hflt]
    apply Finset.sum_congr rfl
    intro k _
    congr 2; omega

/-! ## Power-series identification `aName n = a n` -/

private noncomputable def R_s : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (schroderNum n : ℚ))

private noncomputable def A_name : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (aName n : ℚ))

private lemma R_s_eq : R_s = 1 + X * R_s + X * R_s ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [R_s, schroderNum_zero]
  | succ n =>
    rw [show X * R_s = R_s * X ^ 1 by ring, show X * R_s ^ 2 = (R_s * R_s) * X ^ 1 by ring]
    simp only [map_add, coeff_one, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add,
      coeff_mul_X_pow', show 1 ≤ n + 1 by omega, show n + 1 - 1 = n by omega]
    rw [coeff_mul]
    simp only [R_s, coeff_mk, schroderNum_succ]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (schroderNum i : ℚ) * schroderNum j)]
    push_cast
    rfl

private lemma A_name_eq : (1 + X - X ^ 2 - X * R_s) * A_name = 1 := by
  have hre : (1 + X - X ^ 2 - X * R_s : PowerSeries ℚ) * A_name =
      A_name - A_name * X ^ 2 - (R_s - 1) * A_name * X ^ 1 := by ring
  rw [hre]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_one]
  rcases n with _ | _ | k
  · simp [A_name, aName_zero]
  · simp [A_name, aName_one, R_s, schroderNum_zero]
  · simp only [show k + 2 ≠ 0 by omega, ↓reduceIte, show 2 ≤ k + 2 by omega,
      show k + 2 - 2 = k by omega, show 1 ≤ k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (R_s - 1) * coeff j A_name)]
    rw [Finset.sum_range_succ']
    simp only [map_sub, coeff_one, ↓reduceIte, R_s, A_name, coeff_mk, schroderNum_zero,
      Nat.cast_one, sub_self, zero_mul, add_zero]
    have hsum : ∑ m ∈ Finset.range (k + 1),
        ((schroderNum (m + 1) : ℚ) - (if m + 1 = 0 then 1 else 0)) * (aName (k + 1 - (m + 1)) : ℚ) =
        ∑ m ∈ Finset.range (k + 1), (schroderNum (m + 1) : ℚ) * (aName (k - m) : ℚ) := by
      apply Finset.sum_congr rfl
      intro m _
      simp [show k + 1 - (m + 1) = k - m by omega]
    rw [hsum]
    have hrec := aName_rec (k + 2) (by omega)
    simp only [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega] at hrec
    have hrecQ : (aName (k + 2) : ℚ) = (aName k : ℚ) +
        ∑ m ∈ Finset.range (k + 1), (schroderNum (m + 1) : ℚ) * (aName (k - m) : ℚ) := by
      exact_mod_cast hrec
    linarith

private lemma two_X_R_s_eq : 2 * X * R_s = 1 - X - S := by
  have hS := hS_sq
  unfold R at hS
  have hprod : ((1 - X - 2 * X * R_s) - S) * ((1 - X - 2 * X * R_s) + S) = 0 := by
    have hquad : X * R_s ^ 2 + (X - 1) * R_s + 1 = 0 := by
      linear_combination -R_s_eq
    linear_combination 4 * X * hquad - hS
  have hne : (1 - X - 2 * X * R_s) + S ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    have hSc : constantCoeff S = 1 := by
      have hhas : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
      have hb : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
          C 1 + X * PowerSeries.mk (fun n => coeff (n + 1) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) := by
        ext n
        cases n with
        | zero => simp [PowerSeries.binomialSeries]
        | succ n =>
          rw [map_add, coeff_C, if_neg (by omega), zero_add, mul_comm,
            show PowerSeries.mk (fun k => coeff (k + 1) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) * X =
              PowerSeries.mk (fun k => coeff (k + 1) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))) * X ^ 1 by ring,
            coeff_mul_X_pow']
          simp
      rw [S, ← coe_substAlgHom hhas, hb, map_add, map_mul, substAlgHom_X]
      simp [R]
    simp [map_add, map_sub, map_mul, hSc] at hc
  have hzero := (mul_eq_zero.mp hprod).resolve_right hne
  linear_combination -hzero

private lemma aName_eq_a : ∀ n : ℕ, (aName n : ℚ) = a n := by
  have hS := hS_sq
  unfold R at hS
  have hfac : (1 + X - X ^ 2 - X * R_s) * (1 + 3 * X - 2 * X ^ 2 - S) =
      X * (6 + 2 * X - 6 * X ^ 2 + 2 * X ^ 3) := by
    have h2 : 2 * (1 + X - X ^ 2 - X * R_s) = 1 + 3 * X - 2 * X ^ 2 + S := by
      linear_combination -two_X_R_s_eq
    have h2fac : 2 * ((1 + X - X ^ 2 - X * R_s) * (1 + 3 * X - 2 * X ^ 2 - S)) =
        2 * (X * (6 + 2 * X - 6 * X ^ 2 + 2 * X ^ 3)) := by
      linear_combination (1 + 3 * X - 2 * X ^ 2 - S) * h2 - hS
    have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp [← map_ofNat C] at this
    exact mul_left_cancel₀ h2ne h2fac
  set D : PowerSeries ℚ := 6 + 2 * X - 6 * X ^ 2 + 2 * X ^ 3
  have hD0 : constantCoeff D ≠ 0 := by
    simp [D, ← map_ofNat C]
  have hG : X * A_name = (1 + 3 * X - 2 * X ^ 2 - S) * D⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hD0]
    calc X * A_name * D
        = (X * D) * A_name := by ring
      _ = ((1 + X - X ^ 2 - X * R_s) * (1 + 3 * X - 2 * X ^ 2 - S)) * A_name := by rw [hfac]
      _ = ((1 + X - X ^ 2 - X * R_s) * A_name) * (1 + 3 * X - 2 * X ^ 2 - S) := by ring
      _ = 1 * (1 + 3 * X - 2 * X ^ 2 - S) := by rw [A_name_eq]
      _ = 1 + 3 * X - 2 * X ^ 2 - S := one_mul _
  intro n
  unfold a
  rw [show (6 + 2 * X - 6 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) = D from rfl, ← hG]
  rw [show X * A_name = A_name * X ^ 1 by ring, coeff_mul_X_pow']
  simp [A_name]

private lemma aName_recurrence :
    ∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℤ) + 3) * aName n + (-17 * (n : ℤ) + 10) * aName (n - 1)
        + (-6 * (n : ℤ) - 6) * aName (n - 2) + (20 * (n : ℤ) - 10) * aName (n - 3)
        + (-9 * (n : ℤ) + 9) * aName (n - 4) + ((n : ℤ) - 2) * aName (n - 5) = 0 := by
  intro n hn
  have hq := parent_part n hn
  simp only [← aName_eq_a] at hq
  exact_mod_cast hq

end OMA.S_oeis_a186940_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a186940_c2.main :=
  ⟨OMA.S_oeis_a186940_c2.parent_part,
   OMA.S_oeis_a186940_c2.aName_eq_a,
   OMA.S_oeis_a186940_c2.aName_recurrence⟩
