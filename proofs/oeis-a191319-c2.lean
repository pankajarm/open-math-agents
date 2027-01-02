import OMAStatements.S_oeis_a191319_c2

/-!
# Proof of `oeis-a191319-c2`

- Part 1 (`S_sq`, `parent_rec`): Mathar's recurrence for the parent algebraic g.f. proxy `a`,
  preserved from `proofs/oeis-a191319.lean` (`@pattie7703` PR 19749, shortened by `@romechenko`
  PR 48387, `@kristianstoyl` PR 57556, `@jacksundaynature` PR 130698, `@Lede-dev` PR 191891,
  and `@Ixionnyu` PR 384425).
- Part 2 (`pyramidWeight_eq_totalPyramidCount`): Proves that the sum of heights of maximal
  pyramids in any word `w` equals the total number of `U^h D^h` (`h ≥ 1`) factor occurrences in
  `w`, by fibering over the central `UD` peak index `i + h - 1`.
- Part 3 (`validDyck`, `splitFirstReturn`, `totalPyramidCount_elevated_append`): First-return
  decompositions for Dyck paths and dispersed Dyck paths, plus additivity of `totalPyramidCount`
  on `H :: v` and `U :: u ++ [D] ++ v` (with the extra `+1` precisely when `u = U^k D^k`).
- Part 4 (`gf_dispersed`, `aComb_eq_a`): Formal power series algebra in `PowerSeries ℚ` deriving
  `((1 - 2*X) * (1 - X^2) * S) * P_D = X^2` and `∀ n, (aComb n : ℚ) = a n`, transferring
  Mathar's recurrence directly to `aComb`.

Credit: `@pankajarm`; extending `oeis-a191319` by `@vivanpoddar` (statement PR 17680),
`@pattie7703` (first proof PR 19749), `@romechenko` (PR 48387), `@kristianstoyl` (PR 57556),
`@jacksundaynature` (PR 130698), `@Lede-dev` (PR 191891), and `@Ixionnyu` (PR 384425).
-/

namespace A191319C2

open PowerSeries OMA.S_oeis_a191319_c2

/-! ### Part 1: Parent algebraic g.f. recurrence -/

private lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← subst_pow u, sq, ← binomialSeries_add,
    show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

private lemma S_constantCoeff : constantCoeff S = 1 := by
  have hR : (R - 1).constantCoeff = 0 := by simp [R]
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' hR
  have hf : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).constantCoeff = 0 := by
    simp [PowerSeries.binomialSeries]
  have h0 := PowerSeries.constantCoeff_subst_eq_zero hR
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) hf
  rw [← coe_substAlgHom u, map_sub, map_one, coe_substAlgHom u, ← S] at h0
  simp only [map_sub, map_one] at h0
  change constantCoeff S - 1 = 0 at h0
  linarith

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    (-(n : ℚ) + 2) * a n + (2) * a (n - 1) + (5 * (n : ℚ) - 10) * a (n - 2) + (-2) * a (n - 3)
      + (-4 * (n : ℚ) + 8) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  rw [← zero_add (X ^ 2 * S)] at g
  have elimRoot {B P V : ℚ⟦X⟧} (eq : B = P + V * S) :
      2 * R * V * d⁄dX ℚ (B - P) = (2 * R * d⁄dX ℚ V + V * d⁄dX ℚ R) * (B - P) := by
    rw [eq, ← S_sq]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have key : (-2 + 10 * X ^ 2 - 8 * X ^ 4) * X * d⁄dX ℚ G
      + (4 + 4 * X - 4 * X ^ 3 - 16 * X ^ 4) * G = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero
      (show (1 - 2 * X - 4 * X ^ 2 + 8 * X ^ 3 : ℚ⟦X⟧) ≠ 0 from
        fun z => by simpa using congrArg constantCoeff z))
    linear_combination -1 * h
  have c := congrArg (coeff (k + 4)) key
  rcases k with _ | k <;>
    simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_derivative, coeff_X_pow_mul',
      add_assoc] at c ⊢ <;>
    linarith

/-! ### Part 2: Maximal pyramid weight equals total pyramid-factor count -/

private def totalPyramidCount (w : List Step) : ℕ :=
  ((Finset.range w.length ×ˢ Finset.Icc 1 (w.length / 2)).filter
    (fun p => isPyramidAt w p.1 p.2)).card

private lemma isPyramidAt_iff (w : List Step) (i h : ℕ) :
    isPyramidAt w i h = true ↔
      1 ≤ h ∧ i + 2 * h ≤ w.length ∧
      (∀ j < h, w[i + j]? = some Step.U) ∧
      (∀ j < h, w[i + h + j]? = some Step.D) := by
  unfold isPyramidAt
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hh, hlen, heq⟩
    refine ⟨hh, hlen, ?_, ?_⟩
    · intro j hj
      have h1 : ((w.drop i).take (2 * h))[j]? = (List.replicate h Step.U ++ List.replicate h Step.D)[j]? :=
        congrArg (·[j]?) heq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at h1
      simpa [hj] using h1
    · intro j hj
      have h1 : ((w.drop i).take (2 * h))[h + j]? =
          (List.replicate h Step.U ++ List.replicate h Step.D)[h + j]? :=
        congrArg (·[h + j]?) heq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        List.getElem?_append_right (by simp), List.length_replicate,
        show h + j - h = j by omega, List.getElem?_replicate] at h1
      simpa [hj, Nat.add_assoc] using h1
  · rintro ⟨hh, hlen, hU, hD⟩
    refine ⟨hh, hlen, ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 2 * h
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
      by_cases hjh : j < h
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simpa [hjh] using hU j hjh
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_replicate]
        have hj' : j - h < h := by omega
        have heq := hD (j - h) hj'
        rw [show i + h + (j - h) = i + j by omega] at heq
        simpa [hj'] using heq
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by simp; omega)]

private lemma isMaximalPyramidAt_iff (w : List Step) (i h : ℕ) :
    isMaximalPyramidAt w i h = true ↔
      isPyramidAt w i h = true ∧ ¬ (0 < i ∧ isPyramidAt w (i - 1) (h + 1) = true) := by
  unfold isMaximalPyramidAt
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    rintro ⟨hi, hp'⟩
    rw [isPyramidAt_iff] at hp'
    rcases hp' with ⟨_, _, hU, hD⟩
    have h1 := hU 0 (by omega)
    have h2 := hD h (by omega)
    simp only [Nat.add_zero] at h1
    rw [show i - 1 + (h + 1) + h = i + 2 * h by omega] at h2
    rcases hnot with (hnot | hnot) | hnot
    · exact hnot hi
    · exact hnot h1
    · exact hnot h2
  · rintro ⟨hp, hnot⟩
    refine ⟨hp, ?_⟩
    by_cases hi : 0 < i
    · by_cases h1 : w[i - 1]? = some Step.U
      · by_cases h2 : w[i + 2 * h]? = some Step.D
        · exfalso
          apply hnot
          refine ⟨hi, ?_⟩
          rw [isPyramidAt_iff] at hp ⊢
          rcases hp with ⟨hh, hlen, hU, hD⟩
          have hlt : i + 2 * h < w.length := by
            by_contra hc
            rw [List.getElem?_eq_none (by omega)] at h2
            simp at h2
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro j hj
            rcases j with _ | j
            · simpa using h1
            · rw [show i - 1 + (j + 1) = i + j by omega]
              exact hU j (by omega)
          · intro j hj
            by_cases hje : j = h
            · rw [hje, show i - 1 + (h + 1) + h = i + 2 * h by omega]
              exact h2
            · rw [show i - 1 + (h + 1) + j = i + h + j by omega]
              exact hD j (by omega)
        · exact Or.inr h2
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl hi)

private lemma sum_filter_succ_not_mem_eq_card (S : Finset ℕ)
    (hpos : ∀ h ∈ S, 1 ≤ h)
    (hdown : ∀ h ∈ S, 1 < h → h - 1 ∈ S) :
    ∑ h ∈ S.filter (fun h => h + 1 ∉ S), h = S.card := by
  by_cases hne : S.Nonempty
  · let k := S.max' hne
    have hk_mem : k ∈ S := Finset.max'_mem S hne
    have hk_ge : 1 ≤ k := hpos k hk_mem
    have hS_eq : S = Finset.Icc 1 k := by
      ext h
      simp only [Finset.mem_Icc]
      constructor
      · intro hh
        exact ⟨hpos h hh, Finset.le_max' S h hh⟩
      · rintro ⟨h1, hle⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        induction d generalizing h with
        | zero =>
          have : h = k := by omega
          simpa [this] using hk_mem
        | succ d ih =>
          have hmem' : h + 1 ∈ S := ih (h + 1) (by omega) (by omega) (by omega)
          have := hdown (h + 1) hmem' (by omega)
          simpa using this
    rw [hS_eq]
    have hfilt : (Finset.Icc 1 k).filter (fun h => h + 1 ∉ Finset.Icc 1 k) = {k} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hfilt, Finset.sum_singleton, Nat.card_Icc]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma pyramidWeight_eq_totalPyramidCount (w : List Step) :
    pyramidWeight w = totalPyramidCount w := by
  unfold pyramidWeight totalPyramidCount
  let P := (Finset.range w.length ×ˢ Finset.Icc 1 (w.length / 2)).filter
    (fun p => isPyramidAt w p.1 p.2)
  let M := (Finset.range w.length ×ˢ Finset.Icc 1 (w.length / 2)).filter
    (fun p => isMaximalPyramidAt w p.1 p.2)
  let mid : ℕ × ℕ → ℕ := fun p => p.1 + p.2 - 1
  have hP_maps : ∀ p ∈ P, mid p ∈ Finset.range w.length := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      isPyramidAt_iff] at hp
    simp only [Finset.mem_range, mid]
    omega
  have hM_maps : ∀ p ∈ M, mid p ∈ Finset.range w.length := by
    intro p hp
    simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      isMaximalPyramidAt_iff, isPyramidAt_iff] at hp
    simp only [Finset.mem_range, mid]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hM_maps,
    Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hP_maps]
  refine Finset.sum_congr rfl fun m hm => ?_
  let Sm : Finset ℕ := (Finset.Icc 1 (w.length / 2)).filter
    (fun h => h ≤ m + 1 ∧ isPyramidAt w (m + 1 - h) h = true)
  have hpos : ∀ h ∈ Sm, 1 ≤ h := by
    intro h hh
    simp only [Sm, Finset.mem_filter, Finset.mem_Icc] at hh
    exact hh.1.1
  have hdown : ∀ h ∈ Sm, 1 < h → h - 1 ∈ Sm := by
    intro h hh hgt
    simp only [Sm, Finset.mem_filter, Finset.mem_Icc, isPyramidAt_iff] at hh ⊢
    rcases hh with ⟨⟨_, hle⟩, hhm, _, hlen, hU, hD⟩
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_, ?_⟩
    · intro j hj
      rw [show m + 1 - (h - 1) + j = m + 1 - h + (j + 1) by omega]
      exact hU (j + 1) (by omega)
    · intro j hj
      rw [show m + 1 - (h - 1) + (h - 1) + j = m + 1 - h + h + j by omega]
      exact hD j (by omega)
  have hP_card : ∑ p ∈ P.filter (fun p => mid p = m), 1 = Sm.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        mid] at hp
      simp only [Sm, Finset.mem_filter, Finset.mem_Icc]
      have hi : p.1 = m + 1 - p.2 := by omega
      exact ⟨hp.1.1.2, by omega, hi ▸ hp.1.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mid] at hp₁ hp₂
      exact Prod.ext (by omega) heq
    · intro h hh
      simp only [Sm, Finset.mem_filter, Finset.mem_Icc] at hh
      refine ⟨(m + 1 - h, h), ?_, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, mid]
      simp only [Finset.mem_range] at hm
      exact ⟨⟨⟨by omega, hh.1⟩, hh.2.2⟩, by omega⟩
  have hM_sum : ∑ p ∈ M.filter (fun p => mid p = m), p.2 =
      ∑ h ∈ Sm.filter (fun h => h + 1 ∉ Sm), h := by
    refine Finset.sum_nbij (fun p => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isMaximalPyramidAt_iff, mid] at hp
      have hi : p.1 = m + 1 - p.2 := by omega
      simp only [Sm, Finset.mem_filter, Finset.mem_Icc, not_and]
      refine ⟨⟨hp.1.1.2, by omega, hi ▸ hp.1.2.1⟩, ?_⟩
      intro _ hh1 hp1
      apply hp.1.2.2
      refine ⟨by omega, ?_⟩
      rw [show p.1 - 1 = m + 1 - (p.2 + 1) by omega]
      exact hp1
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        mid] at hp₁ hp₂
      exact Prod.ext (by omega) heq
    · intro h hh
      simp only [Finset.mem_coe, Finset.mem_filter, Sm, Finset.mem_Icc, not_and] at hh
      refine ⟨(m + 1 - h, h), ?_, rfl⟩
      simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc, isMaximalPyramidAt_iff, mid]
      simp only [Finset.mem_range] at hm
      refine ⟨⟨⟨by omega, hh.1.1⟩, hh.1.2.2, ?_⟩, by omega⟩
      rintro ⟨hpos_i, hp1⟩
      have hlen1 : m + 1 - h - 1 + 2 * (h + 1) ≤ w.length := (isPyramidAt_iff _ _ _).1 hp1 |>.2.1
      have hle_half : h + 1 ≤ w.length / 2 := by omega
      have hsub : m + 1 - h - 1 = m + 1 - (h + 1) := by omega
      exact hh.2 ⟨by omega, hle_half⟩ (by omega) (hsub ▸ hp1)
  rw [hM_sum, hP_card]
  exact sum_filter_succ_not_mem_eq_card Sm hpos hdown

/-! ### Part 3: Dyck paths, dispersed Dyck paths, and first-return decomposition -/

private def validDyck : ℕ → List Step → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | h, Step.U :: rest => validDyck (h + 1) rest
  | 0, Step.D :: _ => false
  | h + 1, Step.D :: rest => validDyck h rest
  | _, Step.H :: _ => false

private def dyckPaths (n : ℕ) : Finset (List Step) :=
  (allWords n).filter (fun w => validDyck 0 w)

private lemma mem_allWords_iff (n : ℕ) (w : List Step) :
    w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWords]
  | succ n ih =>
    simp only [allWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩) <;> simp [hr]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons s r =>
        cases s
        · exact Or.inl (Or.inl ⟨r, by simpa using hlen, rfl⟩)
        · exact Or.inl (Or.inr ⟨r, by simpa using hlen, rfl⟩)
        · exact Or.inr ⟨r, by simpa using hlen, rfl⟩

private lemma mem_dyckPaths_iff (n : ℕ) (w : List Step) :
    w ∈ dyckPaths n ↔ w.length = n ∧ validDyck 0 w = true := by
  simp [dyckPaths, mem_allWords_iff]

private lemma mem_dispersedDyckPaths_iff (n : ℕ) (w : List Step) :
    w ∈ dispersedDyckPaths n ↔ w.length = n ∧ validDispersed 0 w = true := by
  simp [dispersedDyckPaths, mem_allWords_iff]

private def stepDelta : Step → ℤ
  | Step.U => 1
  | Step.D => -1
  | Step.H => 0

private lemma validDyck_netHeight (h : ℕ) (w : List Step) :
    validDyck h w = true → (h : ℤ) + (w.map stepDelta).sum = 0 := by
  induction w generalizing h with
  | nil =>
    cases h <;> simp [validDyck]
  | cons s r ih =>
    cases s with
    | U =>
      intro hv
      simp only [validDyck] at hv
      have := ih (h + 1) hv
      simp only [List.map_cons, List.sum_cons, stepDelta]
      push_cast at this
      linarith
    | D =>
      cases h with
      | zero => simp [validDyck]
      | succ h =>
        intro hv
        have := ih h hv
        simp only [List.map_cons, List.sum_cons, stepDelta]
        push_cast
        linarith
    | H =>
      simp [validDyck]

private lemma validDyck_append_exists (h : ℕ) (u₁ u₂ : List Step) :
    validDyck h (u₁ ++ u₂) = true → ∃ h' : ℕ, validDyck h' u₂ = true := by
  induction u₁ generalizing h with
  | nil =>
    intro hv
    exact ⟨h, hv⟩
  | cons s r ih =>
    cases s with
    | U =>
      intro hv
      simp only [List.cons_append, validDyck] at hv
      exact ih (h + 1) hv
    | D =>
      cases h with
      | zero => simp [validDyck]
      | succ h => exact ih h
    | H => simp [validDyck]

private lemma validDyck_replicate_U (h k : ℕ) (w : List Step) :
    validDyck h (List.replicate k Step.U ++ w) = validDyck (h + k) w := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, validDyck, ih]
    congr 1
    omega

private lemma validDyck_replicate_D (h k : ℕ) (w : List Step) :
    validDyck h (List.replicate k Step.D ++ w) = (decide (k ≤ h) && validDyck (h - k) w) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    cases h with
    | zero => simp [List.replicate_succ, validDyck]
    | succ h =>
      simp only [List.replicate_succ, List.cons_append, validDyck, ih]
      congr 1
      · simp only [decide_eq_decide]; omega
      · congr 1; omega

private lemma validDyck_purePyramid (k : ℕ) :
    validDyck 0 (List.replicate k Step.U ++ List.replicate k Step.D) = true := by
  rw [validDyck_replicate_U, zero_add, ← List.append_nil (List.replicate k Step.D),
    validDyck_replicate_D]
  simp [validDyck]

private def splitFirstReturn : ℕ → List Step → List Step × List Step
  | _, [] => ([], [])
  | h, Step.U :: rest =>
      let p := splitFirstReturn (h + 1) rest
      (Step.U :: p.1, p.2)
  | 0, Step.D :: rest => ([], rest)
  | h + 1, Step.D :: rest =>
      let p := splitFirstReturn h rest
      (Step.D :: p.1, p.2)
  | h, Step.H :: rest =>
      let p := splitFirstReturn h rest
      (Step.H :: p.1, p.2)

private lemma splitFirstReturn_dyck (h : ℕ) (w : List Step) (hv : validDyck (h + 1) w = true) :
    w = (splitFirstReturn h w).1 ++ [Step.D] ++ (splitFirstReturn h w).2 ∧
    validDyck h (splitFirstReturn h w).1 = true ∧
    validDyck 0 (splitFirstReturn h w).2 = true := by
  induction w generalizing h with
  | nil => simp [validDyck] at hv
  | cons s r ih =>
    cases s with
    | U =>
      have ⟨heq, hu, hv'⟩ := ih (h + 1) hv
      refine ⟨?_, ?_, hv'⟩
      · simp only [splitFirstReturn, List.cons_append]
        exact congrArg (Step.U :: ·) heq
      · simp only [splitFirstReturn, validDyck]
        exact hu
    | D =>
      cases h with
      | zero =>
        simp [splitFirstReturn, validDyck] at hv ⊢
        exact hv
      | succ h =>
        have ⟨heq, hu, hv'⟩ := ih h hv
        refine ⟨?_, hu, hv'⟩
        simp only [splitFirstReturn, List.cons_append]
        exact congrArg (Step.D :: ·) heq
    | H => simp [validDyck] at hv

private lemma splitFirstReturn_dispersed (h : ℕ) (w : List Step)
    (hv : validDispersed (h + 1) w = true) :
    w = (splitFirstReturn h w).1 ++ [Step.D] ++ (splitFirstReturn h w).2 ∧
    validDyck h (splitFirstReturn h w).1 = true ∧
    validDispersed 0 (splitFirstReturn h w).2 = true := by
  induction w generalizing h with
  | nil => simp [validDispersed] at hv
  | cons s r ih =>
    cases s with
    | U =>
      have ⟨heq, hu, hv'⟩ := ih (h + 1) hv
      refine ⟨?_, ?_, hv'⟩
      · simp only [splitFirstReturn, List.cons_append]
        exact congrArg (Step.U :: ·) heq
      · simp only [splitFirstReturn, validDyck]
        exact hu
    | D =>
      cases h with
      | zero =>
        simp [splitFirstReturn, validDyck, validDispersed] at hv ⊢
        exact hv
      | succ h =>
        have ⟨heq, hu, hv'⟩ := ih h hv
        refine ⟨?_, hu, hv'⟩
        simp only [splitFirstReturn, List.cons_append]
        exact congrArg (Step.D :: ·) heq
    | H => simp [validDispersed] at hv

private lemma splitFirstReturn_append (h : ℕ) (u v : List Step) (hu : validDyck h u = true) :
    splitFirstReturn h (u ++ [Step.D] ++ v) = (u, v) := by
  induction u generalizing h with
  | nil =>
    cases h with
    | zero => simp [splitFirstReturn]
    | succ h => simp [validDyck] at hu
  | cons s r ih =>
    cases s with
    | U =>
      simp only [validDyck] at hu
      simp only [List.cons_append, splitFirstReturn]
      rw [ih (h + 1) hu]
    | D =>
      cases h with
      | zero => simp [validDyck] at hu
      | succ h =>
        simp only [List.cons_append, splitFirstReturn]
        rw [ih h hu]
    | H => simp [validDyck] at hu

private lemma validDyck_elevated_append (h : ℕ) (u v : List Step)
    (hu : validDyck h u = true) (hv : validDyck 0 v = true) :
    validDyck (h + 1) (u ++ [Step.D] ++ v) = true := by
  induction u generalizing h with
  | nil =>
    cases h with
    | zero => simpa [validDyck] using hv
    | succ h => simp [validDyck] at hu
  | cons s r ih =>
    cases s with
    | U =>
      simp only [validDyck] at hu
      exact ih (h + 1) hu
    | D =>
      cases h with
      | zero => simp [validDyck] at hu
      | succ h => exact ih h hu
    | H => simp [validDyck] at hu

private lemma validDispersed_elevated_append (h : ℕ) (u v : List Step)
    (hu : validDyck h u = true) (hv : validDispersed 0 v = true) :
    validDispersed (h + 1) (u ++ [Step.D] ++ v) = true := by
  induction u generalizing h with
  | nil =>
    cases h with
    | zero => simpa [validDispersed] using hv
    | succ h => simp [validDyck] at hu
  | cons s r ih =>
    cases s with
    | U =>
      simp only [validDyck] at hu
      exact ih (h + 1) hu
    | D =>
      cases h with
      | zero => simp [validDyck] at hu
      | succ h => exact ih h hu
    | H => simp [validDyck] at hu

/-! ### Additivity of `totalPyramidCount` under first-return decomposition -/

private lemma totalPyramidCount_H_cons (v : List Step) :
    totalPyramidCount (Step.H :: v) = totalPyramidCount v := by
  unfold totalPyramidCount
  refine Finset.card_bij (fun p _ => (p.1 - 1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      isPyramidAt_iff, List.length_cons] at hp ⊢
    rcases hp with ⟨⟨_, _⟩, hh, hlen, hU, hD⟩
    have hi : 0 < p.1 := by
      by_contra hc
      have h0 : p.1 = 0 := by omega
      have := hU 0 (by omega)
      simp [h0] at this
    refine ⟨⟨by omega, by omega⟩, hh, by omega, ?_, ?_⟩
    · intro j hj
      have := hU j hj
      rw [show p.1 + j = (p.1 - 1 + j) + 1 by omega] at this
      simpa using this
    · intro j hj
      have := hD j hj
      rw [show p.1 + p.2 + j = (p.1 - 1 + p.2 + j) + 1 by omega] at this
      simpa using this
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, isPyramidAt_iff] at hp₁ hp₂
    have hi1 : 0 < p₁.1 := by
      by_contra hc
      have h0 : p₁.1 = 0 := by omega
      have := hp₁.2.2.2.1 0 (by omega)
      simp [h0] at this
    have hi2 : 0 < p₂.1 := by
      by_contra hc
      have h0 : p₂.1 = 0 := by omega
      have := hp₂.2.2.2.1 0 (by omega)
      simp [h0] at this
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    exact Prod.ext (by omega) h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      isPyramidAt_iff] at hp
    refine ⟨(p.1 + 1, p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      isPyramidAt_iff, List.length_cons]
    refine ⟨⟨by omega, by omega⟩, hp.2.1, by omega, ?_, ?_⟩
    · intro j hj
      rw [show p.1 + 1 + j = (p.1 + j) + 1 by omega]
      simpa using hp.2.2.2.1 j hj
    · intro j hj
      rw [show p.1 + 1 + p.2 + j = (p.1 + p.2 + j) + 1 by omega]
      simpa using hp.2.2.2.2 j hj

private def isPurePyramid (u : List Step) : Bool :=
  decide (u = List.replicate (u.length / 2) Step.U ++ List.replicate (u.length / 2) Step.D)

private lemma totalPyramidCount_elevated_append (u v : List Step)
    (hu : validDyck 0 u = true) (hv0 : v[0]? ≠ some Step.D) :
    totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
      totalPyramidCount u + totalPyramidCount v + if isPurePyramid u then 1 else 0 := by
  let w := Step.U :: u ++ [Step.D] ++ v
  let L := u.length + 2
  have hw_len : w.length = L + v.length := by
    simp only [w, L, List.cons_append, List.length_cons, List.length_append, List.length_nil]
    omega
  have hw_eq : w = (Step.U :: (u ++ [Step.D])) ++ v := by
    simp [w, List.cons_append, List.append_assoc]
  have hw_get_lt (idx : ℕ) (hidx : idx < u.length) : w[idx + 1]? = u[idx]? := by
    rw [hw_eq, List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_left hidx]
  have hw_get_0 : w[0]? = some Step.U := by simp [w]
  have hw_get_D : w[u.length + 1]? = some Step.D := by
    rw [hw_eq, List.getElem?_append_left (by simp)]
    simp
  have hw_get_v (idx : ℕ) : w[L + idx]? = v[idx]? := by
    rw [hw_eq, List.getElem?_append_right (by simp [L])]
    have : L + idx - (Step.U :: (u ++ [Step.D])).length = idx := by simp [L]
    rw [this]
  let S := (Finset.range w.length ×ˢ Finset.Icc 1 (w.length / 2)).filter
    (fun p => isPyramidAt w p.1 p.2)
  let Su := S.filter (fun p => 1 ≤ p.1 ∧ p.1 + 2 * p.2 ≤ u.length + 1)
  let Sv := S.filter (fun p => L ≤ p.1)
  let Stop := S.filter (fun p => p.1 = 0 ∧ 2 * p.2 = L)
  have hdisj_uv : Disjoint Su Sv := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Su, Sv, Finset.mem_filter] at hp1 hp2
    omega
  have hdisj_ut : Disjoint Su Stop := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Su, Stop, Finset.mem_filter] at hp1 hp2
    omega
  have hdisj_vt : Disjoint Sv Stop := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Sv, Stop, Finset.mem_filter] at hp1 hp2
    omega
  have hS_union : S = Su ∪ Sv ∪ Stop := by
    ext p
    simp only [Finset.mem_union, Su, Sv, Stop, Finset.mem_filter]
    constructor
    · intro hp
      have hp' := (Finset.mem_filter.1 hp).2
      rw [isPyramidAt_iff] at hp'
      rcases hp' with ⟨hh, hlen, hU, hD⟩
      by_cases hL : L ≤ p.1
      · exact Or.inl (Or.inr ⟨hp, hL⟩)
      · have hleL : p.1 + 2 * p.2 ≤ L := by
          by_contra hgt
          have h_D_at : u.length + 1 = p.1 + p.2 + (u.length + 1 - (p.1 + p.2)) := by
            by_contra hne
            have hlt : u.length + 1 < p.1 + p.2 := by omega
            have h1 := hU (u.length + 1 - p.1) (by omega)
            rw [show p.1 + (u.length + 1 - p.1) = u.length + 1 by omega, hw_get_D] at h1
            exact Step.noConfusion (Option.some.inj h1)
          have h1 := hD (L - (p.1 + p.2)) (by omega)
          rw [show p.1 + p.2 + (L - (p.1 + p.2)) = L + 0 by omega, hw_get_v] at h1
          exact hv0 h1
        by_cases hi0 : p.1 = 0
        · by_cases htop : 2 * p.2 = L
          · exact Or.inr ⟨hp, hi0, htop⟩
          · exfalso
            have hlt : 2 * p.2 < L := by omega
            have hpref : u = List.replicate (p.2 - 1) Step.U ++
                List.replicate p.2 Step.D ++ u.drop (2 * p.2 - 1) := by
              apply List.ext_getElem?
              intro j
              by_cases hj1 : j < p.2 - 1
              · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
                  List.getElem?_replicate]
                simp only [hj1, ↓reduceIte]
                have := hU (j + 1) (by omega)
                rw [hi0, Nat.zero_add, hw_get_lt j (by omega)] at this
                exact this
              · by_cases hj2 : j < 2 * p.2 - 1
                · rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_right (by simp; omega),
                    List.length_replicate, List.getElem?_replicate]
                  have hj2' : j - (p.2 - 1) < p.2 := by omega
                  simp only [hj2', ↓reduceIte]
                  have := hD (j - (p.2 - 1)) hj2'
                  rw [hi0, Nat.zero_add, show p.2 + (j - (p.2 - 1)) = j + 1 by omega,
                    hw_get_lt j (by omega)] at this
                  exact this
                · rw [List.getElem?_append_right (by simp; omega),
                    List.length_append, List.length_replicate, List.length_replicate,
                    List.getElem?_drop]
                  congr 1
                  omega
            rw [hpref, List.append_assoc, validDyck_replicate_U, zero_add,
              validDyck_replicate_D] at hu
            have hfalse : ¬ (p.2 ≤ p.2 - 1) := by omega
            simp [hfalse] at hu
        · by_cases hend : p.1 + 2 * p.2 = L
          · exfalso
            have hsuf : u = u.take (p.1 - 1) ++
                (List.replicate p.2 Step.U ++ List.replicate (p.2 - 1) Step.D) := by
              apply List.ext_getElem?
              intro j
              by_cases hj1 : j < p.1 - 1
              · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj1]
              · by_cases hj2 : j < u.length
                · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le (by omega)]
                  by_cases hjU : j - (p.1 - 1) < p.2
                  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
                    simp only [hjU, ↓reduceIte]
                    have := hU (j - (p.1 - 1)) hjU
                    rw [show p.1 + (j - (p.1 - 1)) = j + 1 by omega, hw_get_lt j hj2] at this
                    exact this
                  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                      List.getElem?_replicate]
                    have hjD : j - (p.1 - 1) - p.2 < p.2 - 1 := by omega
                    simp only [hjD, ↓reduceIte]
                    have := hD (j - (p.1 - 1) - p.2) (by omega)
                    rw [show p.1 + p.2 + (j - (p.1 - 1) - p.2) = j + 1 by omega,
                      hw_get_lt j hj2] at this
                    exact this
                · rw [List.getElem?_eq_none (by omega),
                    List.getElem?_eq_none (by simp; omega)]
            rw [hsuf] at hu
            obtain ⟨h', hv'⟩ := validDyck_append_exists 0 _ _ hu
            have hnet := validDyck_netHeight h' _ hv'
            simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
              stepDelta, nsmul_eq_mul] at hnet
            omega
          · exact Or.inl (Or.inl ⟨hp, by omega, by omega⟩)
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hSu : Su.card = totalPyramidCount u := by
    unfold totalPyramidCount
    refine Finset.card_bij (fun p _ => (p.1 - 1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Su, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff] at hp ⊢
      rcases hp with ⟨⟨_, hh, _, hU, hD⟩, h1, h2⟩
      refine ⟨⟨by omega, by omega⟩, hh, by omega, ?_, ?_⟩
      · intro j hj
        have := hU j hj
        rw [show p.1 + j = (p.1 - 1 + j) + 1 by omega, hw_get_lt _ (by omega)] at this
        exact this
      · intro j hj
        have := hD j hj
        rw [show p.1 + p.2 + j = (p.1 - 1 + p.2 + j) + 1 by omega, hw_get_lt _ (by omega)] at this
        exact this
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Su, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (by have := (Prod.mk.inj heq).1; omega) (Prod.mk.inj heq).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff] at hp
      refine ⟨(p.1 + 1, p.2), ?_, by simp⟩
      simp only [Su, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff]
      refine ⟨⟨⟨by omega, by omega⟩, hp.2.1, by omega, ?_, ?_⟩, by omega, by omega⟩
      · intro j hj
        rw [show p.1 + 1 + j = (p.1 + j) + 1 by omega, hw_get_lt _ (by omega)]
        exact hp.2.2.2.1 j hj
      · intro j hj
        rw [show p.1 + 1 + p.2 + j = (p.1 + p.2 + j) + 1 by omega, hw_get_lt _ (by omega)]
        exact hp.2.2.2.2 j hj
  have hSv : Sv.card = totalPyramidCount v := by
    unfold totalPyramidCount
    refine Finset.card_bij (fun p _ => (p.1 - L, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Sv, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff] at hp ⊢
      rcases hp with ⟨⟨_, hh, hlen, hU, hD⟩, hL⟩
      refine ⟨⟨by omega, by omega⟩, hh, by omega, ?_, ?_⟩
      · intro j hj
        have := hU j hj
        rw [show p.1 + j = L + (p.1 - L + j) by omega, hw_get_v] at this
        exact this
      · intro j hj
        have := hD j hj
        rw [show p.1 + p.2 + j = L + (p.1 - L + p.2 + j) by omega, hw_get_v] at this
        exact this
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Sv, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (by have := (Prod.mk.inj heq).1; omega) (Prod.mk.inj heq).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff] at hp
      refine ⟨(L + p.1, p.2), ?_, by simp⟩
      simp only [Sv, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        isPyramidAt_iff]
      refine ⟨⟨⟨by omega, by omega⟩, hp.2.1, by omega, ?_, ?_⟩, by omega⟩
      · intro j hj
        rw [show L + p.1 + j = L + (p.1 + j) by omega, hw_get_v]
        exact hp.2.2.2.1 j hj
      · intro j hj
        rw [show L + p.1 + p.2 + j = L + (p.1 + p.2 + j) by omega, hw_get_v]
        exact hp.2.2.2.2 j hj
  have hStop : Stop.card = if isPurePyramid u then 1 else 0 := by
    by_cases hpure : isPurePyramid u = true
    · simp only [hpure, ↓reduceIte]
      set k := u.length / 2 with hk_def
      have hu_eq : u = List.replicate k Step.U ++ List.replicate k Step.D := by
        simpa [isPurePyramid, hk_def] using hpure
      have hu_even : 2 * k = u.length := by
        have := congrArg List.length hu_eq
        simp at this
        omega
      have hset : Stop = {(0, k + 1)} := by
        ext p
        simp only [Stop, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
          Finset.mem_singleton, isPyramidAt_iff]
        constructor
        · rintro ⟨_, h0, h2⟩
          exact Prod.ext h0 (by omega)
        · rintro rfl
          refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega, ?_, ?_⟩, rfl, by omega⟩
          · intro j hj
            rcases j with _ | j
            · simpa using hw_get_0
            · rw [Nat.zero_add, hw_get_lt j (by omega), hu_eq,
                List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
              simp [show j < k by omega]
          · intro j hj
            by_cases hje : j = k
            · subst hje
              rw [show 0 + (k + 1) + k = u.length + 1 by omega]
              exact hw_get_D
            · rw [show 0 + (k + 1) + j = (k + j) + 1 by omega,
                hw_get_lt _ (by omega), hu_eq, List.getElem?_append_right (by simp),
                List.length_replicate, show k + j - k = j by omega,
                List.getElem?_replicate]
              simp [show j < k by omega]
      rw [hset, Finset.card_singleton]
    · simp only [hpure, Bool.false_eq_true, ↓reduceIte]
      have hset : Stop = ∅ := by
        ext p
        simp only [Stop, S, Finset.mem_filter, Finset.notMem_empty, iff_false, isPyramidAt_iff]
        rintro ⟨⟨_, hh, _, hU, hD⟩, h0, h2⟩
        apply hpure
        simp only [isPurePyramid, decide_eq_true_eq]
        have hhalf : u.length / 2 = p.2 - 1 := by omega
        rw [hhalf]
        apply List.ext_getElem?
        intro j
        by_cases hj1 : j < p.2 - 1
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp only [hj1, ↓reduceIte]
          have := hU (j + 1) (by omega)
          rw [h0, Nat.zero_add, hw_get_lt j (by omega)] at this
          exact this
        · by_cases hj2 : j < u.length
          · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
              List.getElem?_replicate]
            have hjD : j - (p.2 - 1) < p.2 - 1 := by omega
            simp only [hjD, ↓reduceIte]
            have := hD (j - (p.2 - 1)) (by omega)
            rw [h0, Nat.zero_add, show p.2 + (j - (p.2 - 1)) = j + 1 by omega,
              hw_get_lt j hj2] at this
            exact this
          · rw [List.getElem?_eq_none (by omega),
              List.getElem?_eq_none (by simp; omega)]
      rw [hset, Finset.card_empty]
  change S.card = _
  rw [hS_union, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_ut, hdisj_vt⟩),
    Finset.card_union_of_disjoint hdisj_uv, hSu, hSv, hStop]

/-! ### Part 4: Decomposition sums and PowerSeries identities -/

private lemma sum_dyckPaths_add_two (n : ℕ) (f : List Step → ℕ) :
    ∑ w ∈ dyckPaths (n + 2), f w =
      ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dyckPaths (n - k), f (Step.U :: u ++ [Step.D] ++ v) := by
  let T := (Finset.range (n + 1)).sigma (fun k => dyckPaths k ×ˢ dyckPaths (n - k))
  have hprod :
      ∑ x ∈ T, f (Step.U :: x.2.1 ++ [Step.D] ++ x.2.2) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dyckPaths (n - k), f (Step.U :: u ++ [Step.D] ++ v) := by
    simp only [T, Finset.sum_sigma, Finset.sum_product]
  rw [← hprod]
  symm
  refine Finset.sum_nbij (fun x => Step.U :: x.2.1 ++ [Step.D] ++ x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_dyckPaths_iff] at hx
    rw [mem_dyckPaths_iff]
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
        hx.2.1.1, hx.2.2.1]
      omega
    · exact validDyck_elevated_append 0 x.2.1 x.2.2 hx.2.1.2 hx.2.2.2
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, mem_dyckPaths_iff] at hx₁ hx₂
    have htail : x₁.2.1 ++ [Step.D] ++ x₁.2.2 = x₂.2.1 ++ [Step.D] ++ x₂.2.2 :=
      List.cons.inj heq |>.2
    have hsp := congrArg (splitFirstReturn 0) htail
    rw [splitFirstReturn_append 0 _ _ hx₁.2.1.2,
      splitFirstReturn_append 0 _ _ hx₂.2.1.2] at hsp
    have hu : x₁.2.1 = x₂.2.1 := (Prod.mk.inj hsp).1
    have hv : x₁.2.2 = x₂.2.2 := (Prod.mk.inj hsp).2
    have hk : x₁.1 = x₂.1 := by rw [← hx₁.2.1.1, ← hx₂.2.1.1, hu]
    cases x₁; cases x₂
    simp only at hk hu hv
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Prod.ext hu hv))
  · intro w hw
    simp only [Finset.mem_coe, mem_dyckPaths_iff] at hw
    cases w with
    | nil => simp at hw
    | cons s r =>
      cases s with
      | U =>
        have ⟨heq, hu, hv⟩ := splitFirstReturn_dyck 0 r hw.2
        set u := (splitFirstReturn 0 r).1
        set v := (splitFirstReturn 0 r).2
        have hlen : u.length + v.length = n := by
          have := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.length_cons] at hw
          omega
        refine ⟨⟨u.length, (u, v)⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
            mem_dyckPaths_iff, true_and]
          exact ⟨by omega, hu, ⟨by omega, hv⟩⟩
        · exact congrArg (Step.U :: ·) heq.symm
      | D => simp [validDyck] at hw
      | H => simp [validDyck] at hw

private lemma sum_dispersedDyckPaths_add_two (n : ℕ) (f : List Step → ℕ) :
    ∑ w ∈ dispersedDyckPaths (n + 2), f w =
      (∑ v ∈ dispersedDyckPaths (n + 1), f (Step.H :: v)) +
      ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dispersedDyckPaths (n - k),
          f (Step.U :: u ++ [Step.D] ++ v) := by
  let S := dispersedDyckPaths (n + 2)
  let SH := S.filter (fun w => w[0]? == some Step.H)
  let SU := S.filter (fun w => w[0]? == some Step.U)
  have hdisj : Disjoint SH SU := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [SH, SU, Finset.mem_filter, beq_iff_eq] at h1 h2
    rw [h1.2] at h2
    exact Step.noConfusion (Option.some.inj h2.2)
  have hunion : S = SH ∪ SU := by
    ext w
    simp only [Finset.mem_union, SH, SU, Finset.mem_filter, beq_iff_eq]
    constructor
    · intro hw
      have hw' := (mem_dispersedDyckPaths_iff _ _).1 hw
      cases w with
      | nil => simp at hw'
      | cons s r =>
        cases s
        · exact Or.inr ⟨hw, rfl⟩
        · simp [validDispersed] at hw'
        · exact Or.inl ⟨hw, rfl⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hSH : ∑ w ∈ SH, f w = ∑ v ∈ dispersedDyckPaths (n + 1), f (Step.H :: v) := by
    symm
    refine Finset.sum_nbij (Step.H :: ·) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      rw [mem_dispersedDyckPaths_iff] at hv
      simp only [SH, S, Finset.mem_filter, mem_dispersedDyckPaths_iff, beq_iff_eq]
      exact ⟨⟨by simp [hv.1], hv.2⟩, rfl⟩
    · intro v₁ _ v₂ _ h
      exact (List.cons.inj h).2
    · intro w hw
      simp only [Finset.mem_coe, SH, S, Finset.mem_filter, mem_dispersedDyckPaths_iff,
        beq_iff_eq] at hw
      cases w with
      | nil => simp at hw
      | cons s r =>
        cases s with
        | H =>
          refine ⟨r, ?_, rfl⟩
          simp only [Finset.mem_coe, mem_dispersedDyckPaths_iff]
          exact ⟨by simpa using hw.1.1, hw.1.2⟩
        | U => simp at hw
        | D => simp at hw
  have hSU : ∑ w ∈ SU, f w =
      ∑ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dispersedDyckPaths (n - k),
          f (Step.U :: u ++ [Step.D] ++ v) := by
    let T := (Finset.range (n + 1)).sigma (fun k => dyckPaths k ×ˢ dispersedDyckPaths (n - k))
    have hprod :
        ∑ x ∈ T, f (Step.U :: x.2.1 ++ [Step.D] ++ x.2.2) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ u ∈ dyckPaths k, ∑ v ∈ dispersedDyckPaths (n - k),
            f (Step.U :: u ++ [Step.D] ++ v) := by
      simp only [T, Finset.sum_sigma, Finset.sum_product]
    rw [← hprod]
    symm
    refine Finset.sum_nbij (fun x => Step.U :: x.2.1 ++ [Step.D] ++ x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_dyckPaths_iff,
        mem_dispersedDyckPaths_iff] at hx
      simp only [SU, S, Finset.mem_filter, mem_dispersedDyckPaths_iff, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
          hx.2.1.1, hx.2.2.1]
        omega
      · exact validDispersed_elevated_append 0 x.2.1 x.2.2 hx.2.1.2 hx.2.2.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_product, mem_dyckPaths_iff] at hx₁ hx₂
      have htail : x₁.2.1 ++ [Step.D] ++ x₁.2.2 = x₂.2.1 ++ [Step.D] ++ x₂.2.2 :=
        List.cons.inj heq |>.2
      have hsp := congrArg (splitFirstReturn 0) htail
      rw [splitFirstReturn_append 0 _ _ hx₁.2.1.2,
        splitFirstReturn_append 0 _ _ hx₂.2.1.2] at hsp
      have hu : x₁.2.1 = x₂.2.1 := (Prod.mk.inj hsp).1
      have hv : x₁.2.2 = x₂.2.2 := (Prod.mk.inj hsp).2
      have hk : x₁.1 = x₂.1 := by rw [← hx₁.2.1.1, ← hx₂.2.1.1, hu]
      cases x₁; cases x₂
      simp only at hk hu hv
      subst hk
      exact Sigma.ext rfl (heq_of_eq (Prod.ext hu hv))
    · intro w hw
      simp only [Finset.mem_coe, SU, S, Finset.mem_filter, mem_dispersedDyckPaths_iff,
        beq_iff_eq] at hw
      cases w with
      | nil => simp at hw
      | cons s r =>
        cases s with
        | U =>
          have ⟨heq, hu, hv⟩ := splitFirstReturn_dispersed 0 r hw.1.2
          set u := (splitFirstReturn 0 r).1
          set v := (splitFirstReturn 0 r).2
          have hlen : u.length + v.length = n := by
            have := congrArg List.length heq
            simp only [List.length_append, List.length_singleton] at this
            simp only [List.length_cons] at hw
            omega
          refine ⟨⟨u.length, (u, v)⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
              mem_dyckPaths_iff, mem_dispersedDyckPaths_iff, true_and]
            exact ⟨by omega, hu, ⟨by omega, hv⟩⟩
          · exact congrArg (Step.U :: ·) heq.symm
        | D => simp at hw
        | H => simp at hw
  change ∑ w ∈ S, f w = _
  rw [hunion, Finset.sum_union hdisj, hSH, hSU]

private lemma sum_isPurePyramid_dyck (k : ℕ) :
    ∑ u ∈ dyckPaths k, (if isPurePyramid u then (1 : ℕ) else 0) = if k % 2 = 0 then 1 else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte]
    let p0 := List.replicate (k / 2) Step.U ++ List.replicate (k / 2) Step.D
    have hset : (dyckPaths k).filter (fun u => isPurePyramid u = true) = {p0} := by
      ext u
      simp only [Finset.mem_filter, mem_dyckPaths_iff, isPurePyramid, decide_eq_true_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlen, _⟩, heq⟩
        rw [hlen] at heq
        exact heq
      · rintro rfl
        have hlen : p0.length = k := by simp [p0]; omega
        refine ⟨⟨hlen, validDyck_purePyramid (k / 2)⟩, ?_⟩
        rw [hlen]
    rw [hset, Finset.card_singleton]
  · simp only [he, ↓reduceIte]
    have hset : (dyckPaths k).filter (fun u => isPurePyramid u = true) = ∅ := by
      ext u
      simp only [Finset.mem_filter, mem_dyckPaths_iff, isPurePyramid, decide_eq_true_eq,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨hlen, _⟩, heq⟩
      have := congrArg List.length heq
      simp at this
      omega
    rw [hset, Finset.card_empty]

private lemma validDispersed_head_ne_D (v : List Step) (hv : validDispersed 0 v = true) :
    v[0]? ≠ some Step.D := by
  cases v with
  | nil => simp
  | cons s r =>
    cases s <;> simp [validDispersed] at hv ⊢

private lemma validDyck_head_ne_D (v : List Step) (hv : validDyck 0 v = true) :
    v[0]? ≠ some Step.D := by
  cases v with
  | nil => simp
  | cons s r =>
    cases s <;> simp [validDyck] at hv ⊢

private noncomputable def gfC : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((dyckPaths n).card : ℚ)

private noncomputable def gfD : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((dispersedDyckPaths n).card : ℚ)

private noncomputable def gfPC : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((∑ w ∈ dyckPaths n, totalPyramidCount w : ℕ) : ℚ)

private noncomputable def gfPD : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aComb n : ℚ)

private noncomputable def gfEven : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (1 : ℚ) else 0

private lemma aComb_eq_sum_totalPyramidCount (n : ℕ) :
    aComb n = ∑ w ∈ dispersedDyckPaths n, totalPyramidCount w := by
  unfold aComb
  exact Finset.sum_congr rfl fun w _ => pyramidWeight_eq_totalPyramidCount w

private lemma gfEven_eq : (1 - X ^ 2 : PowerSeries ℚ) * gfEven = 1 := by
  have h1 : (1 - X ^ 2 : PowerSeries ℚ) * gfEven = gfEven - gfEven * X ^ 2 := by ring
  rw [h1]
  ext n
  rcases n with _ | _ | n
  · simp [gfEven]
  · simp [gfEven, PowerSeries.coeff_mul_X_pow']
  · simp only [map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one, gfEven,
      PowerSeries.coeff_mk]
    have h2 : 2 ≤ n + 2 := by omega
    have hmod : (n + 2) % 2 = n % 2 := by omega
    simp [h2, hmod]

private lemma gfC_eq : gfC = 1 + X ^ 2 * gfC ^ 2 := by
  rw [show X ^ 2 * gfC ^ 2 = (gfC * gfC) * X ^ 2 by ring]
  ext n
  rcases n with _ | _ | n
  · have h0 : (dyckPaths 0).card = 1 := by decide
    simp [gfC, h0]
  · have h1 : (dyckPaths 1).card = 0 := by decide
    simp [gfC, PowerSeries.coeff_mul_X_pow', h1]
  · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_mul_X_pow',
      show n + 2 ≠ 0 by omega, show 2 ≤ n + 2 by omega, ↓reduceIte, zero_add,
      show n + 2 - 2 = n by omega]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfC * coeff j gfC)]
    simp only [gfC, PowerSeries.coeff_mk]
    have hsum := sum_dyckPaths_add_two n (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum

private lemma gfD_eq : gfD = 1 + X * gfD + X ^ 2 * gfC * gfD := by
  rw [show 1 + X * gfD + X ^ 2 * gfC * gfD = 1 + gfD * X + (gfC * gfD) * X ^ 2 by ring]
  ext n
  rcases n with _ | _ | n
  · have h0 : (dispersedDyckPaths 0).card = 1 := by decide
    simp [gfD, h0]
  · have h0 : (dispersedDyckPaths 0).card = 1 := by decide
    have h1 : (dispersedDyckPaths 1).card = 1 := by decide
    simp [gfD, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', h0, h1]
  · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_X_pow', show n + 2 ≠ 0 by omega, show 2 ≤ n + 2 by omega,
      ↓reduceIte, zero_add, show n + 2 - 2 = n by omega]
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfC * coeff j gfD)]
    simp only [gfC, gfD, PowerSeries.coeff_mk]
    have hsum := sum_dispersedDyckPaths_add_two n (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum

private lemma gfPC_eq :
    gfPC = (X ^ 2 * gfPC + X ^ 2 * gfEven) * gfC + X ^ 2 * gfC * gfPC := by
  rw [show (X ^ 2 * gfPC + X ^ 2 * gfEven) * gfC + X ^ 2 * gfC * gfPC =
      (gfPC * gfC) * X ^ 2 + (gfEven * gfC) * X ^ 2 + (gfC * gfPC) * X ^ 2 by ring]
  ext n
  rcases n with _ | _ | n
  · have h0 : ∑ w ∈ dyckPaths 0, totalPyramidCount w = 0 := by decide
    simp only [gfPC, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul_X_pow',
      show ¬ (2 ≤ 0) by omega, ↓reduceIte, add_zero, h0, Nat.cast_zero]
  · have h1 : ∑ w ∈ dyckPaths 1, totalPyramidCount w = 0 := by decide
    simp only [gfPC, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul_X_pow',
      show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero, h1, Nat.cast_zero]
  · simp only [map_add, PowerSeries.coeff_mul_X_pow', show 2 ≤ n + 2 by omega, ↓reduceIte,
      show n + 2 - 2 = n by omega]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfPC * coeff j gfC),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfEven * coeff j gfC),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfC * coeff j gfPC)]
    simp only [gfPC, gfC, gfEven, PowerSeries.coeff_mk]
    have hsum := sum_dyckPaths_add_two n totalPyramidCount
    have hinner : ∀ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dyckPaths (n - k),
          totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
        (∑ u ∈ dyckPaths k, totalPyramidCount u) * (dyckPaths (n - k)).card +
        (if k % 2 = 0 then 1 else 0) * (dyckPaths (n - k)).card +
        (dyckPaths k).card * (∑ v ∈ dyckPaths (n - k), totalPyramidCount v) := by
      intro k _
      have h1 : ∀ u ∈ dyckPaths k,
          ∑ v ∈ dyckPaths (n - k), totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
          (totalPyramidCount u + if isPurePyramid u then 1 else 0) * (dyckPaths (n - k)).card +
          ∑ v ∈ dyckPaths (n - k), totalPyramidCount v := by
        intro u hu
        have hu' := (mem_dyckPaths_iff k u).1 hu |>.2
        have hstep : ∀ v ∈ dyckPaths (n - k),
            totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
              (totalPyramidCount u + if isPurePyramid u then 1 else 0) + totalPyramidCount v := by
          intro v hv
          have hv' := validDyck_head_ne_D v ((mem_dyckPaths_iff (n - k) v).1 hv).2
          rw [totalPyramidCount_elevated_append u v hu' hv']
          omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_add_distrib, sum_isPurePyramid_dyck k, add_mul,
        Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hq : ((∑ w ∈ dyckPaths (n + 2), totalPyramidCount w : ℕ) : ℚ) =
        (∑ k ∈ Finset.range (n + 1),
          ((∑ u ∈ dyckPaths k, totalPyramidCount u : ℕ) : ℚ) * ((dyckPaths (n - k)).card : ℚ)) +
        (∑ k ∈ Finset.range (n + 1),
          ((if k % 2 = 0 then (1 : ℕ) else 0 : ℕ) : ℚ) * ((dyckPaths (n - k)).card : ℚ)) +
        (∑ k ∈ Finset.range (n + 1),
          ((dyckPaths k).card : ℚ) * ((∑ v ∈ dyckPaths (n - k), totalPyramidCount v : ℕ) : ℚ)) := by
      exact_mod_cast hsum
    rw [hq]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

private lemma gfPD_eq :
    gfPD = X * gfPD + X ^ 2 * gfC * gfPD + (X ^ 2 * gfPC + X ^ 2 * gfEven) * gfD := by
  rw [show X * gfPD + X ^ 2 * gfC * gfPD + (X ^ 2 * gfPC + X ^ 2 * gfEven) * gfD =
      gfPD * X + (gfC * gfPD) * X ^ 2 + (gfPC * gfD) * X ^ 2 + (gfEven * gfD) * X ^ 2 by ring]
  ext n
  rcases n with _ | _ | n
  · have h0 : aComb 0 = 0 := by decide
    simp [gfPD, h0]
  · have h0 : aComb 0 = 0 := by decide
    have h1 : aComb 1 = 0 := by decide
    simp [gfPD, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', h0, h1]
  · simp only [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow',
      show 2 ≤ n + 2 by omega, ↓reduceIte, show n + 2 - 2 = n by omega]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfC * coeff j gfPD),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfPC * coeff j gfD),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i gfEven * coeff j gfD)]
    simp only [gfPD, gfPC, gfC, gfD, gfEven, PowerSeries.coeff_mk]
    have hsum := sum_dispersedDyckPaths_add_two n totalPyramidCount
    rw [← aComb_eq_sum_totalPyramidCount (n + 2)] at hsum
    have hH : ∑ v ∈ dispersedDyckPaths (n + 1), totalPyramidCount (Step.H :: v) = aComb (n + 1) := by
      rw [aComb_eq_sum_totalPyramidCount]
      exact Finset.sum_congr rfl fun v _ => totalPyramidCount_H_cons v
    rw [hH] at hsum
    have hinner : ∀ k ∈ Finset.range (n + 1),
        ∑ u ∈ dyckPaths k, ∑ v ∈ dispersedDyckPaths (n - k),
          totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
        (dyckPaths k).card * aComb (n - k) +
        (∑ u ∈ dyckPaths k, totalPyramidCount u) * (dispersedDyckPaths (n - k)).card +
        (if k % 2 = 0 then 1 else 0) * (dispersedDyckPaths (n - k)).card := by
      intro k _
      have h1 : ∀ u ∈ dyckPaths k,
          ∑ v ∈ dispersedDyckPaths (n - k), totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
          aComb (n - k) +
          (totalPyramidCount u + if isPurePyramid u then 1 else 0) *
            (dispersedDyckPaths (n - k)).card := by
        intro u hu
        have hu' := (mem_dyckPaths_iff k u).1 hu |>.2
        have hstep : ∀ v ∈ dispersedDyckPaths (n - k),
            totalPyramidCount (Step.U :: u ++ [Step.D] ++ v) =
              totalPyramidCount v + (totalPyramidCount u + if isPurePyramid u then 1 else 0) := by
          intro v hv
          have hv' := validDispersed_head_ne_D v ((mem_dispersedDyckPaths_iff (n - k) v).1 hv).2
          rw [totalPyramidCount_elevated_append u v hu' hv']
          omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← aComb_eq_sum_totalPyramidCount,
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.sum_mul, Finset.sum_add_distrib, sum_isPurePyramid_dyck k, add_mul, add_assoc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hq : (aComb (n + 2) : ℚ) =
        (aComb (n + 1) : ℚ) +
        (∑ k ∈ Finset.range (n + 1), ((dyckPaths k).card : ℚ) * (aComb (n - k) : ℚ)) +
        (∑ k ∈ Finset.range (n + 1),
          ((∑ u ∈ dyckPaths k, totalPyramidCount u : ℕ) : ℚ) *
            ((dispersedDyckPaths (n - k)).card : ℚ)) +
        (∑ k ∈ Finset.range (n + 1),
          ((if k % 2 = 0 then (1 : ℕ) else 0 : ℕ) : ℚ) *
            ((dispersedDyckPaths (n - k)).card : ℚ)) := by
      have hsum' : aComb (n + 2) = aComb (n + 1) +
          (∑ k ∈ Finset.range (n + 1), (dyckPaths k).card * aComb (n - k)) +
          (∑ k ∈ Finset.range (n + 1),
            (∑ u ∈ dyckPaths k, totalPyramidCount u) * (dispersedDyckPaths (n - k)).card) +
          (∑ k ∈ Finset.range (n + 1),
            (if k % 2 = 0 then 1 else 0) * (dispersedDyckPaths (n - k)).card) := by
        omega
      exact_mod_cast hsum'
    rw [hq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

private lemma gf_dispersed :
    ((1 - 2 * X) * (1 - X ^ 2) * S : PowerSeries ℚ) * gfPD = X ^ 2 := by
  have hCS : 1 - 2 * X ^ 2 * gfC = S := by
    have hsq : (1 - 2 * X ^ 2 * gfC) ^ 2 = S ^ 2 := by
      rw [S_sq, R]
      linear_combination -4 * X ^ 2 * gfC_eq
    have hprod : (1 - 2 * X ^ 2 * gfC - S) * (1 - 2 * X ^ 2 * gfC + S) = 0 := by
      linear_combination hsq
    have hne : (1 - 2 * X ^ 2 * gfC + S : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hcc := congrArg constantCoeff hz
      simp [S_constantCoeff] at hcc
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right hne)
  have hPC_S : (1 - X ^ 2) * S * gfPC = X ^ 2 * gfC := by
    have h1 : (1 - X ^ 2) * (1 - 2 * X ^ 2 * gfC) * gfPC = X ^ 2 * gfC := by
      linear_combination (1 - X ^ 2) * gfPC_eq + X ^ 2 * gfC * gfEven_eq
    rw [hCS] at h1
    exact h1
  let E : PowerSeries ℚ := X ^ 2 * gfPC + X ^ 2 * gfEven
  have hE_PC : gfPC = E * gfC ^ 2 := by
    linear_combination gfC * gfPC_eq - gfPC * gfC_eq
  have hCD : gfC = (1 - 2 * X) * gfD ^ 2 := by
    have h1 : (1 - X - X ^ 2 * gfC) * gfD = 1 := by linear_combination gfD_eq
    have h2 : (1 - X - X ^ 2 * gfC) ^ 2 * gfC = 1 - 2 * X := by
      linear_combination (1 - 2 * X - X ^ 2 * gfC) * gfC_eq
    linear_combination -((1 - X - X ^ 2 * gfC) * gfD + 1) * gfC * h1 + gfD ^ 2 * h2
  have hPD_E : gfPD = E * gfD ^ 2 := by
    have h1 : (1 - X - X ^ 2 * gfC) * gfD = 1 := by linear_combination gfD_eq
    linear_combination gfD * gfPD_eq - gfPD * h1
  have hC_PD : gfC * (1 - 2 * X) * gfPD = gfPC := by
    calc
      gfC * (1 - 2 * X) * gfPD = gfC * (1 - 2 * X) * (E * gfD ^ 2) := by rw [hPD_E]
      _ = E * gfC * ((1 - 2 * X) * gfD ^ 2) := by ring
      _ = E * gfC * gfC := by rw [← hCD]
      _ = E * gfC ^ 2 := by ring
      _ = gfPC := hE_PC.symm
  have hmul : gfC * (((1 - 2 * X) * (1 - X ^ 2) * S) * gfPD) = gfC * X ^ 2 := by
    calc
      gfC * (((1 - 2 * X) * (1 - X ^ 2) * S) * gfPD)
          = (1 - X ^ 2) * S * (gfC * (1 - 2 * X) * gfPD) := by ring
      _ = (1 - X ^ 2) * S * gfPC := by rw [hC_PD]
      _ = X ^ 2 * gfC := hPC_S
      _ = gfC * X ^ 2 := by ring
  have hC_ne : gfC ≠ 0 := by
    intro hz
    have hcc := congrArg constantCoeff hz
    have h0 : (dyckPaths 0).card = 1 := by decide
    simp [gfC, h0] at hcc
  exact mul_left_cancel₀ hC_ne hmul

private lemma aComb_eq_a (n : ℕ) : (aComb n : ℚ) = a n := by
  have hden : (1 - 2 * X - 5 * X ^ 2 + 10 * X ^ 3 + 4 * X ^ 4 - 8 * X ^ 5 : PowerSeries ℚ) * gfPD =
      X ^ 2 * S := by
    have hmul : S * (((1 - 2 * X) * (1 - X ^ 2) * S) * gfPD) = S * X ^ 2 :=
      congrArg (S * ·) gf_dispersed
    have hfac : S * (((1 - 2 * X) * (1 - X ^ 2) * S) * gfPD) =
        (1 - 2 * X) * (1 - X ^ 2) * S ^ 2 * gfPD := by ring
    rw [hfac, S_sq, R] at hmul
    linear_combination hmul
  have hgf : gfPD = (X ^ 2 * S) *
      (1 - 2 * X - 5 * X ^ 2 + 10 * X ^ 3 + 4 * X ^ 4 - 8 * X ^ 5 : PowerSeries ℚ)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])]
    rw [mul_comm]
    exact hden
  have hc := congrArg (coeff n) hgf
  simpa [gfPD, a] using hc

private lemma aComb_rec : ∀ n : ℕ, 4 ≤ n →
    (-(n : ℚ) + 2) * (aComb n : ℚ) + 2 * (aComb (n - 1) : ℚ)
      + (5 * (n : ℚ) - 10) * (aComb (n - 2) : ℚ) + (-2) * (aComb (n - 3) : ℚ)
      + (-4 * (n : ℚ) + 8) * (aComb (n - 4) : ℚ) = 0 := by
  intro n hn
  simp only [aComb_eq_a]
  exact parent_rec n hn

end A191319C2

theorem OMA.solution : type_of% @OMA.S_oeis_a191319_c2.main :=
  ⟨A191319C2.parent_rec, A191319C2.aComb_rec, A191319C2.aComb_eq_a, A191319C2.gf_dispersed⟩
