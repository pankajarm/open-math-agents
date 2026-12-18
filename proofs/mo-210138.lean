import OMAStatements.S_mo_210138

open MeasureTheory ProbabilityTheory OMA.S_mo_210138
open scoped BigOperators ENNReal

-- Part 1: 1-box Burke involution and its algebraic properties.

private def burke1 (i j w : ℕ) : ℕ × ℕ × ℕ :=
  (max i j + w - j, max i j + w - i, min i j)

private lemma burke1_involutive (i j w : ℕ) :
    let r := burke1 i j w
    burke1 r.1 r.2.1 r.2.2 = (i, j, w) := by
  simp only [burke1]
  ext <;> dsimp <;> omega

private lemma burke1_weight (i j w : ℕ) :
    let r := burke1 i j w
    r.1 + r.2.1 + 2 * r.2.2 = i + j + 2 * w := by
  simp only [burke1]
  omega

private instance siteLaw_prob {m n : ℕ} (s : Slot m n) : IsProbabilityMeasure (siteLaw s) := by
  cases s with
  | inl _ => exact inferInstanceAs (IsProbabilityMeasure (geometricMeasure boundaryProb))
  | inr s => cases s with
    | inl _ => exact inferInstanceAs (IsProbabilityMeasure (geometricMeasure boundaryProb))
    | inr _ => exact inferInstanceAs (IsProbabilityMeasure (geometricMeasure bulkProb))

-- Part 2: Measure-preserving bijections on countable discrete spaces.

private lemma map_eq_of_bijective_singleton {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    {μ : Measure α} {f : α → α} (hf_bij : Function.Bijective f)
    (hf_meas : Measurable f) (hf_sing : ∀ x, μ {f x} = μ {x}) :
    μ.map f = μ := by
  ext s hs
  rw [Measure.map_apply hf_meas hs]
  have h1 : μ (f ⁻¹' s) = ∑' x : f ⁻¹' s, μ {x.1} := by
    rw [← MeasureTheory.measure_biUnion (s := f ⁻¹' s) (f := fun x => {x})]
    · congr 1; ext x; simp
    · exact Set.to_countable _
    · intro x _ y _ hxy; change Disjoint _ _; simp [Set.disjoint_singleton, hxy]
    · intro x _; exact measurableSet_singleton x
  have h2 : μ s = ∑' y : s, μ {y.1} := by
    rw [← MeasureTheory.measure_biUnion (s := s) (f := fun y => {y})]
    · congr 1; ext y; simp
    · exact Set.to_countable _
    · intro x _ y _ hxy; change Disjoint _ _; simp [Set.disjoint_singleton, hxy]
    · intro x _; exact measurableSet_singleton x
  rw [h1, h2]
  let e : (f ⁻¹' s) ≃ s :=
    { toFun := fun x => ⟨f x.1, x.2⟩
      invFun := fun y => ⟨Function.surjInv hf_bij.2 y.1, by
        change f (Function.surjInv hf_bij.2 y.1) ∈ s
        rw [Function.surjInv_eq hf_bij.2]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (hf_bij.1 (Function.surjInv_eq hf_bij.2 (f x.1)))
      right_inv := fun y => Subtype.ext (Function.surjInv_eq hf_bij.2 y.1) }
  rw [← e.tsum_eq (fun y : s => μ {y.1})]
  refine tsum_congr (fun x => ?_)
  exact (hf_sing x.1).symm

private lemma burke1_measure_eq (i j w : ℕ) :
    let r := burke1 i j w
    geometricMeasure boundaryProb {r.1} *
      geometricMeasure boundaryProb {r.2.1} *
      geometricMeasure bulkProb {r.2.2} =
    geometricMeasure boundaryProb {i} *
      geometricMeasure boundaryProb {j} *
      geometricMeasure bulkProb {w} := by
  have hb1 : boundaryProb ≠ 0 := by
    intro h; have := congrArg Subtype.val h; norm_num [boundaryProb] at this
  have hb2 : bulkProb ≠ 0 := by
    intro h; have := congrArg Subtype.val h; norm_num [bulkProb] at this
  have h1 : (boundaryProb : ℝ) = 1 / 2 := rfl
  have h2 : (bulkProb : ℝ) = 3 / 4 := rfl
  simp only [ProbabilityTheory.geometricMeasure_singleton hb1,
    ProbabilityTheory.geometricMeasure_singleton hb2, h1, h2]
  have h1' : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  have h2' : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [h1', h2']
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hw := burke1_weight i j w
  calc (1 / 2 : ℝ) ^ (burke1 i j w).1 * (1 / 2) * ((1 / 2) ^ (burke1 i j w).2.1 * (1 / 2)) *
        (((1 / 2) ^ 2) ^ (burke1 i j w).2.2 * (3 / 4))
      = (3 / 16 : ℝ) * (1 / 2) ^ ((burke1 i j w).1 + (burke1 i j w).2.1 + 2 * (burke1 i j w).2.2) := by
        rw [pow_add, pow_add, pow_mul]; ring
    _ = (3 / 16 : ℝ) * (1 / 2) ^ (i + j + 2 * w) := by rw [hw]
    _ = (1 / 2 : ℝ) ^ i * (1 / 2) * ((1 / 2) ^ j * (1 / 2)) * (((1 / 2) ^ 2) ^ w * (3 / 4)) := by
        rw [pow_add, pow_add, pow_mul]; ring

-- Part 3: Updating a single box (a, b) in Weights m n is measure-preserving.

private def updateBox {m n : ℕ} (a : Fin m) (b : Fin n) (w : Weights m n) : Weights m n :=
  let r := burke1 (w (.inl a)) (w (.inr (.inl b))) (w (.inr (.inr (a, b))))
  fun s =>
    if s = .inl a then r.1
    else if s = .inr (.inl b) then r.2.1
    else if s = .inr (.inr (a, b)) then r.2.2
    else w s

private lemma updateBox_involutive {m n : ℕ} (a : Fin m) (b : Fin n) (w : Weights m n) :
    updateBox a b (updateBox a b w) = w := by
  funext s
  have h1 : (Sum.inl a : Slot m n) ≠ .inr (.inl b) := by simp
  have h2 : (Sum.inl a : Slot m n) ≠ .inr (.inr (a, b)) := by simp
  have h3 : (Sum.inr (.inl b) : Slot m n) ≠ .inr (.inr (a, b)) := by simp
  have hinv := burke1_involutive (w (.inl a)) (w (.inr (.inl b))) (w (.inr (.inr (a, b))))
  set u := updateBox a b w
  have hr1 : u (.inl a) =
      (burke1 (w (.inl a)) (w (.inr (.inl b))) (w (.inr (.inr (a, b))))).1 := by
    simp [u, updateBox]
  have hr2 : u (.inr (.inl b)) =
      (burke1 (w (.inl a)) (w (.inr (.inl b))) (w (.inr (.inr (a, b))))).2.1 := by
    simp [u, updateBox, h1.symm]
  have hr3 : u (.inr (.inr (a, b))) =
      (burke1 (w (.inl a)) (w (.inr (.inl b))) (w (.inr (.inr (a, b))))).2.2 := by
    simp [u, updateBox, h2.symm, h3.symm]
  change (if s = .inl a then (burke1 (u (.inl a)) (u (.inr (.inl b))) (u (.inr (.inr (a, b))))).1
    else if s = .inr (.inl b) then (burke1 (u (.inl a)) (u (.inr (.inl b))) (u (.inr (.inr (a, b))))).2.1
    else if s = .inr (.inr (a, b)) then (burke1 (u (.inl a)) (u (.inr (.inl b))) (u (.inr (.inr (a, b))))).2.2
    else u s) = w s
  rw [hr1, hr2, hr3, hinv]
  split_ifs with hs1 hs2 hs3
  · rw [hs1]
  · rw [hs2]
  · rw [hs3]
  · simp [u, updateBox, hs1, hs2, hs3]

private lemma rectangleLaw_singleton {m n : ℕ} (w : Weights m n) :
    rectangleLaw m n {w} = ∏ s : Slot m n, siteLaw s {w s} := by
  have heq : ({w} : Set (Weights m n)) = Set.univ.pi (fun s => {w s}) := by
    ext f; simp [funext_iff]
  rw [heq, rectangleLaw, Measure.pi_pi]

private lemma updateBox_measurePreserving {m n : ℕ} (a : Fin m) (b : Fin n) :
    (rectangleLaw m n).map (updateBox a b) = rectangleLaw m n := by
  apply map_eq_of_bijective_singleton
  · exact Function.Involutive.bijective (updateBox_involutive a b)
  · exact measurable_of_countable _
  · intro w
    rw [rectangleLaw_singleton, rectangleLaw_singleton]
    let s1 : Slot m n := .inl a
    let s2 : Slot m n := .inr (.inl b)
    let s3 : Slot m n := .inr (.inr (a, b))
    have h12 : s1 ≠ s2 := by simp [s1, s2]
    have h13 : s1 ≠ s3 := by simp [s1, s3]
    have h23 : s2 ≠ s3 := by simp [s2, s3]
    let T : Finset (Slot m n) := {s1, s2, s3}
    rw [← Finset.prod_mul_prod_compl T, ← Finset.prod_mul_prod_compl T]
    congr 1
    · rw [Finset.prod_insert (by simp [h12, h13]),
          Finset.prod_insert (by simp [h23]), Finset.prod_singleton,
          Finset.prod_insert (by simp [h12, h13]),
          Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
      have hu1 : updateBox a b w s1 = (burke1 (w s1) (w s2) (w s3)).1 := by simp [updateBox, s1, s2, s3]
      have hu2 : updateBox a b w s2 = (burke1 (w s1) (w s2) (w s3)).2.1 := by simp [updateBox, s1, s2, s3, h12.symm]
      have hu3 : updateBox a b w s3 = (burke1 (w s1) (w s2) (w s3)).2.2 := by simp [updateBox, s1, s2, s3, h13.symm, h23.symm]
      rw [hu1, hu2, hu3]
      simp only [siteLaw, s1, s2, s3, ← mul_assoc]
      exact burke1_measure_eq (w s1) (w s2) (w s3)
    · apply Finset.prod_congr rfl
      intro s hs
      simp only [Finset.mem_compl, T, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp [updateBox, s1, s2, s3, hs.1, hs.2.1, hs.2.2]

-- Part 4: Passage-time monotonicity and increments.

private lemma passage_mono_left (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (a b : ℕ) :
    passage H V W a b ≤ passage H V W (a + 1) b := by
  cases b with
  | zero => simp [passage]
  | succ b => simp [passage]; omega

private lemma passage_mono_right (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (a b : ℕ) :
    passage H V W a b ≤ passage H V W a (b + 1) := by
  cases a with
  | zero => simp [passage]
  | succ a => simp [passage]; omega

private def incH (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (b a : ℕ) : ℕ :=
  passage H V W (a + 1) b - passage H V W a b

private def incV (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  passage H V W a (b + 1) - passage H V W a b

private lemma incH_zero (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (a : ℕ) :
    incH H V W 0 a = H a := by
  simp [incH, passage]

private lemma incV_zero (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (b : ℕ) :
    incV H V W 0 b = V b := by
  simp [incV, passage]

private lemma incH_succ (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (b a : ℕ) :
    incH H V W (b + 1) a =
      (burke1 (incH H V W b a) (incV H V W a b) (W a b)).1 := by
  simp only [incH, incV, burke1, passage]
  have h1 := passage_mono_left H V W a b
  have h2 := passage_mono_right H V W a b
  omega

private lemma incV_succ (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (a b : ℕ) :
    incV H V W (a + 1) b =
      (burke1 (incH H V W b a) (incV H V W a b) (W a b)).2.1 := by
  simp only [incH, incV, burke1, passage]
  have h1 := passage_mono_left H V W a b
  have h2 := passage_mono_right H V W a b
  omega

-- Sweeping a full row b (updating boxes (0, b), (1, b), ..., (m-1, b) in order)
-- transforms (H_b, V_0(b), W(·, b)) into (H_{b+1}, V_m(b), E(·, b)).

private def sweepRowAux {m n : ℕ} (b : Fin n) : ℕ → Weights m n → Weights m n
  | 0, w => w
  | k + 1, w =>
      if h : k < m then updateBox ⟨k, h⟩ b (sweepRowAux b k w)
      else sweepRowAux b k w

private lemma sweepRowAux_measurePreserving {m n : ℕ} (b : Fin n) (k : ℕ) :
    (rectangleLaw m n).map (sweepRowAux b k) = rectangleLaw m n := by
  induction k with
  | zero => simp [sweepRowAux]
  | succ k ih =>
    simp only [sweepRowAux]
    split_ifs with h
    · change (rectangleLaw m n).map (updateBox ⟨k, h⟩ b ∘ sweepRowAux b k) = _
      rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          ih, updateBox_measurePreserving]
    · exact ih

private lemma sweepRowAux_spec {m n : ℕ} (b : Fin n) (k : ℕ) (hk : k ≤ m)
    (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (w : Weights m n)
    (hH : ∀ a : Fin m, w (.inl a) = incH H V W b.val a.val)
    (hV : w (.inr (.inl b)) = incV H V W 0 b.val)
    (hW : ∀ a : Fin m, w (.inr (.inr (a, b))) = W a.val b.val) :
    (∀ a : Fin m, a.val < k → sweepRowAux b k w (.inl a) = incH H V W (b.val + 1) a.val) ∧
    (∀ a : Fin m, k ≤ a.val → sweepRowAux b k w (.inl a) = incH H V W b.val a.val) ∧
    sweepRowAux b k w (.inr (.inl b)) = incV H V W k b.val ∧
    (∀ b' : Fin n, b' ≠ b → sweepRowAux b k w (.inr (.inl b')) = w (.inr (.inl b'))) ∧
    (∀ a : Fin m, ∀ b' : Fin n, b' ≠ b →
      sweepRowAux b k w (.inr (.inr (a, b'))) = w (.inr (.inr (a, b')))) := by
  induction k with
  | zero =>
    refine ⟨fun a ha => absurd ha (Nat.not_lt_zero _), fun a _ => hH a, hV,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    have hkm : k < m := by omega
    obtain ⟨ih1, ih2, ihV, ihVb, ihW⟩ := ih (by omega)
    simp only [sweepRowAux, hkm, dite_true]
    set w' := sweepRowAux b k w
    have hw'_a : w' (.inl ⟨k, hkm⟩) = incH H V W b.val k := ih2 ⟨k, hkm⟩ le_rfl
    have hw'_V : w' (.inr (.inl b)) = incV H V W k b.val := ihV
    have hw'_W : w' (.inr (.inr (⟨k, hkm⟩, b))) = W k b.val := by
      -- interior (k, b) was never touched by steps < k
      have huntouched : ∀ j ≤ k, sweepRowAux b j w (.inr (.inr (⟨k, hkm⟩, b))) =
          w (.inr (.inr (⟨k, hkm⟩, b))) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          have hjm : j < m := by omega
          simp only [sweepRowAux, hjm, dite_true, updateBox]
          have hne : (Sum.inr (.inr (⟨k, hkm⟩, b)) : Slot m n) ≠ .inr (.inr (⟨j, hjm⟩, b)) := by
            intro h; injection h with h; injection h with h; injection h with h1 _
            have : k = j := congrArg Fin.val h1
            omega
          simp [hne, ihj (by omega)]
      change sweepRowAux b k w (.inr (.inr (⟨k, hkm⟩, b))) = W k b.val
      rw [huntouched k le_rfl, hW ⟨k, hkm⟩]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      by_cases hak : a.val = k
      · have hfin : a = ⟨k, hkm⟩ := Fin.ext hak
        rw [hfin]
        simp only [updateBox, ite_true, hw'_a, hw'_V, hw'_W]
        exact (incH_succ H V W b.val k).symm
      · have hlt : a.val < k := by omega
        have hne : (Sum.inl a : Slot m n) ≠ .inl ⟨k, hkm⟩ := by
          intro h; injection h with h; exact hak (congrArg Fin.val h)
        simp only [updateBox, hne, ite_false]
        exact ih1 a hlt
    · intro a ha
      have hne : (Sum.inl a : Slot m n) ≠ .inl ⟨k, hkm⟩ := by
        intro h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [updateBox, hne, ite_false]
      exact ih2 a (by omega)
    · simp only [updateBox, hw'_a, hw'_V, hw'_W]
      have hne : (Sum.inr (.inl b) : Slot m n) ≠ .inl ⟨k, hkm⟩ := by simp
      simp only [hne, ite_false, ite_true]
      exact (incV_succ H V W k b.val).symm
    · intro b' hb'
      simp only [updateBox]
      have hne1 : (Sum.inr (.inl b') : Slot m n) ≠ .inl ⟨k, hkm⟩ := by simp
      have hne2 : (Sum.inr (.inl b') : Slot m n) ≠ .inr (.inl b) := by
        intro h; injection h with h; injection h with h; exact hb' h
      simp [hne1, hne2, ihVb b' hb']
    · intro a b' hb'
      simp only [updateBox]
      have hne1 : (Sum.inr (.inr (a, b')) : Slot m n) ≠ .inl ⟨k, hkm⟩ := by simp
      have hne2 : (Sum.inr (.inr (a, b')) : Slot m n) ≠ .inr (.inl b) := by simp
      have hne3 : (Sum.inr (.inr (a, b')) : Slot m n) ≠ .inr (.inr (⟨k, hkm⟩, b)) := by
        intro h; injection h with h; injection h with h; injection h with _ h2; exact hb' h2
      simp [hne1, hne2, hne3, ihW a b' hb']

-- Sweep rows 0, 1, ..., r-1.
private def sweepRows {m n : ℕ} : ℕ → Weights m n → Weights m n
  | 0, w => w
  | r + 1, w =>
      if h : r < n then sweepRowAux ⟨r, h⟩ m (sweepRows r w)
      else sweepRows r w

private lemma sweepRows_measurePreserving {m n : ℕ} (r : ℕ) :
    (rectangleLaw m n).map (sweepRows r) = rectangleLaw m n := by
  induction r with
  | zero => simp [sweepRows]
  | succ r ih =>
    simp only [sweepRows]
    split_ifs with h
    · change (rectangleLaw m n).map (sweepRowAux ⟨r, h⟩ m ∘ sweepRows r) = _
      rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          ih, sweepRowAux_measurePreserving]
    · exact ih

private lemma sweepRows_spec {m n : ℕ} (r : ℕ) (hr : r ≤ n) (w : Weights m n) :
    (∀ a : Fin m, sweepRows r w (.inl a) = incH (axisH w) (axisV w) (interior w) r a.val) ∧
    (∀ b : Fin n, r ≤ b.val → sweepRows r w (.inr (.inl b)) = w (.inr (.inl b))) ∧
    (∀ a : Fin m, ∀ b : Fin n, r ≤ b.val →
      sweepRows r w (.inr (.inr (a, b))) = w (.inr (.inr (a, b)))) := by
  induction r with
  | zero =>
    refine ⟨fun a => by simp [sweepRows, incH_zero, axisH, a.isLt],
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ r ih =>
    have hrn : r < n := by omega
    obtain ⟨ihH, ihV, ihW⟩ := ih (by omega)
    simp only [sweepRows, hrn, dite_true]
    have hsp := sweepRowAux_spec ⟨r, hrn⟩ m le_rfl (axisH w) (axisV w) (interior w)
      (sweepRows r w) ihH
      (by rw [ihV ⟨r, hrn⟩ le_rfl]; simp [incV_zero, axisV, hrn])
      (fun a => by rw [ihW a ⟨r, hrn⟩ le_rfl]; simp [OMA.S_mo_210138.interior, a.isLt, hrn])
    refine ⟨fun a => hsp.1 a a.isLt, fun b hb => ?_, fun a b hb => ?_⟩
    · have hne : b ≠ ⟨r, hrn⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hsp.2.2.2.1 b hne, ihV b (by omega)]
    · have hne : b ≠ ⟨r, hrn⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hsp.2.2.2.2 a b hne, ihW a b (by omega)]

-- Similarly, sweep a single column a (updating boxes (a, j), (a, j+1), ..., (a, n-1))
-- after rows 0..j-1 have been swept.

private def sweepColFrom {m n : ℕ} (a : Fin m) (j : ℕ) : ℕ → Weights m n → Weights m n
  | 0, w => w
  | k + 1, w =>
      if h : j + k < n then updateBox a ⟨j + k, h⟩ (sweepColFrom a j k w)
      else sweepColFrom a j k w

private lemma sweepColFrom_measurePreserving {m n : ℕ} (a : Fin m) (j k : ℕ) :
    (rectangleLaw m n).map (sweepColFrom a j k) = rectangleLaw m n := by
  induction k with
  | zero => simp [sweepColFrom]
  | succ k ih =>
    simp only [sweepColFrom]
    split_ifs with h
    · change (rectangleLaw m n).map (updateBox a ⟨j + k, h⟩ ∘ sweepColFrom a j k) = _
      rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          ih, updateBox_measurePreserving]
    · exact ih

private lemma sweepColFrom_spec {m n : ℕ} (a : Fin m) (j k : ℕ) (hjk : j + k ≤ n)
    (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (w : Weights m n)
    (hH : w (.inl a) = incH H V W j a.val)
    (hV : ∀ b : Fin n, j ≤ b.val → w (.inr (.inl b)) = incV H V W a.val b.val)
    (hW : ∀ b : Fin n, j ≤ b.val → w (.inr (.inr (a, b))) = W a.val b.val) :
    (∀ b : Fin n, j ≤ b.val → b.val < j + k →
      sweepColFrom a j k w (.inr (.inl b)) = incV H V W (a.val + 1) b.val) ∧
    (∀ b : Fin n, j + k ≤ b.val →
      sweepColFrom a j k w (.inr (.inl b)) = incV H V W a.val b.val) ∧
    sweepColFrom a j k w (.inl a) = incH H V W (j + k) a.val ∧
    (∀ a' : Fin m, a' ≠ a → sweepColFrom a j k w (.inl a') = w (.inl a')) ∧
    (∀ a' : Fin m, ∀ b : Fin n, a' ≠ a →
      sweepColFrom a j k w (.inr (.inr (a', b))) = w (.inr (.inr (a', b)))) := by
  induction k with
  | zero =>
    refine ⟨fun b hb1 hb2 => by omega, fun b hb => hV b (by omega), hH,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    have hjkn : j + k < n := by omega
    obtain ⟨ih1, ih2, ihH, ihHa, ihW⟩ := ih (by omega)
    simp only [sweepColFrom, hjkn, dite_true]
    set w' := sweepColFrom a j k w
    have hw'_H : w' (.inl a) = incH H V W (j + k) a.val := ihH
    have hw'_V : w' (.inr (.inl ⟨j + k, hjkn⟩)) = incV H V W a.val (j + k) :=
      ih2 ⟨j + k, hjkn⟩ le_rfl
    have hw'_W : w' (.inr (.inr (a, ⟨j + k, hjkn⟩))) = W a.val (j + k) := by
      have huntouched : ∀ l ≤ k, sweepColFrom a j l w (.inr (.inr (a, ⟨j + k, hjkn⟩))) =
          w (.inr (.inr (a, ⟨j + k, hjkn⟩))) := by
        intro l hl
        induction l with
        | zero => rfl
        | succ l ihl =>
          have hln : j + l < n := by omega
          simp only [sweepColFrom, hln, dite_true, updateBox]
          have hne : (Sum.inr (.inr (a, ⟨j + k, hjkn⟩)) : Slot m n) ≠
              .inr (.inr (a, ⟨j + l, hln⟩)) := by
            intro h; injection h with h; injection h with h; injection h with _ h2
            have : j + k = j + l := congrArg Fin.val h2
            omega
          simp [hne, ihl (by omega)]
      change sweepColFrom a j k w (.inr (.inr (a, ⟨j + k, hjkn⟩))) = W a.val (j + k)
      rw [huntouched k le_rfl, hW ⟨j + k, hjkn⟩ (Nat.le_add_right j k)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb1 hb2
      by_cases hbk : b.val = j + k
      · have hfin : b = ⟨j + k, hjkn⟩ := Fin.ext hbk
        rw [hfin]
        simp only [updateBox, hw'_H, hw'_V, hw'_W]
        have hne : (Sum.inr (.inl ⟨j + k, hjkn⟩) : Slot m n) ≠ .inl a := by simp
        simp only [hne, ite_false, ite_true]
        exact (incV_succ H V W a.val (j + k)).symm
      · have hne1 : (Sum.inr (.inl b) : Slot m n) ≠ .inl a := by simp
        have hne2 : (Sum.inr (.inl b) : Slot m n) ≠ .inr (.inl ⟨j + k, hjkn⟩) := by
          intro h; injection h with h; injection h with h; exact hbk (congrArg Fin.val h)
        simp only [updateBox, hne1, hne2, ite_false]
        exact ih1 b hb1 (by omega)
    · intro b hb
      have hne1 : (Sum.inr (.inl b) : Slot m n) ≠ .inl a := by simp
      have hne2 : (Sum.inr (.inl b) : Slot m n) ≠ .inr (.inl ⟨j + k, hjkn⟩) := by
        intro h; injection h with h; injection h with h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [updateBox, hne1, hne2, ite_false]
      exact ih2 b (by omega)
    · simp only [updateBox, ite_true, hw'_H, hw'_V, hw'_W]
      simpa [Nat.add_assoc] using (incH_succ H V W (j + k) a.val).symm
    · intro a' ha'
      have hne : (Sum.inl a' : Slot m n) ≠ .inl a := by
        intro h; injection h with h; exact ha' h
      simp [updateBox, hne, ihHa a' ha']
    · intro a' b ha'
      have hne1 : (Sum.inr (.inr (a', b)) : Slot m n) ≠ .inl a := by simp
      have hne2 : (Sum.inr (.inr (a', b)) : Slot m n) ≠ .inr (.inl ⟨j + k, hjkn⟩) := by simp
      have hne3 : (Sum.inr (.inr (a', b)) : Slot m n) ≠ .inr (.inr (a, ⟨j + k, hjkn⟩)) := by
        intro h; injection h with h; injection h with h; injection h with h1 _; exact ha' h1
      simp [updateBox, hne1, hne2, hne3, ihW a' b ha']

-- Sweep columns 0, 1, ..., c-1 from row j upwards.
private def sweepColsFrom {m n : ℕ} (j : ℕ) : ℕ → Weights m n → Weights m n
  | 0, w => w
  | c + 1, w =>
      if h : c < m then sweepColFrom ⟨c, h⟩ j (n - j) (sweepColsFrom j c w)
      else sweepColsFrom j c w

private lemma sweepColsFrom_measurePreserving {m n : ℕ} (j c : ℕ) :
    (rectangleLaw m n).map (sweepColsFrom j c) = rectangleLaw m n := by
  induction c with
  | zero => simp [sweepColsFrom]
  | succ c ih =>
    simp only [sweepColsFrom]
    split_ifs with h
    · change (rectangleLaw m n).map (sweepColFrom ⟨c, h⟩ j (n - j) ∘ sweepColsFrom j c) = _
      rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          ih, sweepColFrom_measurePreserving]
    · exact ih

private lemma sweepColsFrom_spec {m n : ℕ} (j c : ℕ) (hj : j ≤ n) (hc : c ≤ m) (w : Weights m n) :
    (∀ a : Fin m, c ≤ a.val →
      sweepColsFrom j c (sweepRows j w) (.inl a) =
        incH (axisH w) (axisV w) (interior w) j a.val) ∧
    (∀ b : Fin n, j ≤ b.val →
      sweepColsFrom j c (sweepRows j w) (.inr (.inl b)) =
        incV (axisH w) (axisV w) (interior w) c b.val) ∧
    (∀ a : Fin m, ∀ b : Fin n, c ≤ a.val → j ≤ b.val →
      sweepColsFrom j c (sweepRows j w) (.inr (.inr (a, b))) = w (.inr (.inr (a, b)))) := by
  induction c with
  | zero =>
    have hr := sweepRows_spec j hj w
    refine ⟨fun a _ => hr.1 a,
      fun b hb => by simp only [sweepColsFrom]; rw [hr.2.1 b hb]; simp [incV_zero, axisV, b.isLt],
      fun a b _ hb => hr.2.2 a b hb⟩
  | succ c ih =>
    have hcm : c < m := by omega
    obtain ⟨ihH, ihV, ihW⟩ := ih (by omega)
    simp only [sweepColsFrom, hcm, dite_true]
    have hsp := sweepColFrom_spec ⟨c, hcm⟩ j (n - j) (by omega)
      (axisH w) (axisV w) (interior w) (sweepColsFrom j c (sweepRows j w))
      (ihH ⟨c, hcm⟩ le_rfl) ihV
      (fun b hb => by rw [ihW ⟨c, hcm⟩ b le_rfl hb]; simp [OMA.S_mo_210138.interior, hcm, b.isLt])
    refine ⟨fun a ha => ?_, fun b hb => hsp.1 b hb (by omega), fun a b ha hb => ?_⟩
    · have hne : a ≠ ⟨c, hcm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hsp.2.2.2.1 a hne, ihH a (by omega)]
    · have hne : a ≠ ⟨c, hcm⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [hsp.2.2.2.2 a b hne, ihW a b (by omega) hb]

-- Part 5: Telescoping sum of increments and projection to Fin d ⊕ Fin d.

private lemma telescope_H (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (i j d : ℕ) :
    (passage H V W (i + d) j : ℤ) - (passage H V W i j : ℤ) =
      ∑ a : Fin d, (incH H V W j (i + a.val) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have hle := passage_mono_left H V W (i + d) j
    have hinc : (incH H V W j (i + d) : ℤ) =
        (passage H V W (i + d + 1) j : ℤ) - (passage H V W (i + d) j : ℤ) := by
      simp only [incH]; omega
    rw [hinc, ← Nat.add_assoc]
    ring

private lemma telescope_V (H V : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (i j d : ℕ) :
    (passage H V W i (j + d) : ℤ) - (passage H V W i j : ℤ) =
      ∑ b : Fin d, (incV H V W i (j + b.val) : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have hle := passage_mono_right H V W i (j + d)
    have hinc : (incV H V W i (j + d) : ℤ) =
        (passage H V W i (j + d + 1) : ℤ) - (passage H V W i (j + d) : ℤ) := by
      simp only [incV]; omega
    rw [hinc, ← Nat.add_assoc]
    ring

private def projBoundary (i j d : ℕ) (w : Weights (i + d) (j + d)) : Fin d ⊕ Fin d → ℕ
  | .inl a => w (.inl ⟨i + a.val, by omega⟩)
  | .inr b => w (.inr (.inl ⟨j + b.val, by omega⟩))

private lemma rectangleLaw_map_projBoundary (i j d : ℕ) :
    (rectangleLaw (i + d) (j + d)).map (projBoundary i j d) =
      Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) := by
  let emb : Fin d ⊕ Fin d ↪ Slot (i + d) (j + d) :=
    { toFun := fun
        | .inl a => .inl ⟨i + a.val, by omega⟩
        | .inr b => .inr (.inl ⟨j + b.val, by omega⟩)
      inj' := by
        rintro (a1 | b1) (a2 | b2) h <;> simp at h
        · congr 1; exact Fin.ext (by omega)
        · congr 1; exact Fin.ext (by omega) }
  have hproj : projBoundary i j d = fun w x => w (emb x) := by
    funext w x; cases x <;> rfl
  rw [hproj, rectangleLaw]
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  have hpre : (fun w : Weights (i + d) (j + d) => fun x => w (emb x)) ⁻¹' s =
      ⋃ z ∈ s, {w : Weights (i + d) (j + d) | ∀ x, w (emb x) = z x} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨fun x => w (emb x), h, fun _ => rfl⟩
    · rintro ⟨z, hz, h⟩; convert hz; exact h _
  rw [hpre]
  have hmeas_fib : ∀ z : Fin d ⊕ Fin d → ℕ,
      Measure.pi (siteLaw (m := i + d) (n := j + d))
        {w : Weights (i + d) (j + d) | ∀ x, w (emb x) = z x} =
      ∏ x : Fin d ⊕ Fin d, geometricMeasure boundaryProb {z x} := by
    intro z
    have hset : {w : Weights (i + d) (j + d) | ∀ x, w (emb x) = z x} =
        Set.univ.pi (fun t : Slot (i + d) (j + d) =>
          if h : ∃ x, emb x = t then {z (Classical.choose h)} else Set.univ) := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
      constructor
      · intro hw t
        split_ifs with h
        · simp [← hw (Classical.choose h), Classical.choose_spec h]
        · trivial
      · intro hw x
        have h := hw (emb x)
        have hex : ∃ y, emb y = emb x := ⟨x, rfl⟩
        rw [dif_pos hex] at h
        have heq : Classical.choose hex = x := emb.injective (Classical.choose_spec hex)
        simpa [heq] using h
    rw [hset, Measure.pi_pi]
    let img : Finset (Slot (i + d) (j + d)) := Finset.univ.map emb
    rw [← Finset.prod_mul_prod_compl img]
    have hcompl : ∏ t ∈ imgᶜ, siteLaw t
        (if h : ∃ x, emb x = t then {z (Classical.choose h)} else Set.univ) = 1 := by
      apply Finset.prod_eq_one
      intro t ht
      have hnot : ¬ ∃ x, emb x = t := by
        rintro ⟨x, rfl⟩
        simp [img] at ht
      rw [dif_neg hnot]
      cases t with
      | inl _ => exact measure_univ
      | inr t => cases t <;> exact measure_univ
    rw [hcompl, mul_one, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro x _
    have hex : ∃ y, emb y = emb x := ⟨x, rfl⟩
    rw [dif_pos hex]
    have heq : Classical.choose hex = x := emb.injective (Classical.choose_spec hex)
    rw [heq]
    cases x <;> rfl
  have h1 : Measure.pi (siteLaw (m := i + d) (n := j + d))
      (⋃ z ∈ s, {w | ∀ x, w (emb x) = z x}) =
      ∑' z : s, Measure.pi (siteLaw (m := i + d) (n := j + d)) {w | ∀ x, w (emb x) = z.1 x} := by
    rw [MeasureTheory.measure_biUnion]
    · exact Set.to_countable _
    · intro z1 _ z2 _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro w h1 h2
      apply hne; funext x; rw [← h1 x, h2 x]
    · intro z _; exact MeasurableSet.of_discrete
  rw [h1]
  have h2' : Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) s =
      ∑' z : s, Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) {z.1} := by
    rw [← MeasureTheory.measure_biUnion (s := s) (f := fun z => {z})]
    · congr 1; ext z; simp
    · exact Set.to_countable _
    · intro x _ y _ hxy; change Disjoint _ _; simp [Set.disjoint_singleton, hxy]
    · intro x _; exact measurableSet_singleton x
  rw [h2']
  refine tsum_congr (fun z => ?_)
  rw [hmeas_fib z.1]
  have heq : ({z.1} : Set (Fin d ⊕ Fin d → ℕ)) = Set.univ.pi (fun x => {z.1 x}) := by
    ext f; simp [funext_iff]
  rw [heq, Measure.pi_pi]

theorem OMA.solution : type_of% @OMA.S_mo_210138.main := by
  intro i j d
  let sweep : Weights (i + d) (j + d) → Weights (i + d) (j + d) :=
    fun w => sweepColsFrom j i (sweepRows j w)
  have hsweep_mp : (rectangleLaw (i + d) (j + d)).map sweep = rectangleLaw (i + d) (j + d) := by
    change (rectangleLaw (i + d) (j + d)).map (sweepColsFrom j i ∘ sweepRows j) = _
    rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        sweepRows_measurePreserving, sweepColsFrom_measurePreserving]
  have hdiff_eq : (fun w : Weights (i + d) (j + d) =>
      (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ)) =
      signedSum d ∘ projBoundary i j d ∘ sweep := by
    funext w
    have hsp := sweepColsFrom_spec j i (by omega) (by omega) w
    have hH := telescope_H (axisH w) (axisV w) (interior w) i j d
    have hV := telescope_V (axisH w) (axisV w) (interior w) i j d
    have hsub : (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ) =
        ((lastPassage w (i + d) j : ℤ) - (lastPassage w i j : ℤ)) -
        ((lastPassage w i (j + d) : ℤ) - (lastPassage w i j : ℤ)) := by ring
    rw [hsub]
    change ((passage (axisH w) (axisV w) (interior w) (i + d) j : ℤ) -
        (passage (axisH w) (axisV w) (interior w) i j : ℤ)) -
      ((passage (axisH w) (axisV w) (interior w) i (j + d) : ℤ) -
        (passage (axisH w) (axisV w) (interior w) i j : ℤ)) = _
    rw [hH, hV]
    simp only [Function.comp_apply, signedSum, projBoundary, sweep]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hsp.1 ⟨i + a.val, by omega⟩ (Nat.le_add_right i a.val)]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hsp.2.1 ⟨j + b.val, by omega⟩ (Nat.le_add_right j b.val)]
  rw [hdiff_eq,
      ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      hsweep_mp, rectangleLaw_map_projBoundary]
  rfl
