import OMAStatements.S_mo_362799_c2

open OMA.S_mo_362799_c2

namespace OMA.S_mo_362799_c2.Proof

/-! ### Part 1: Parent theorem `mo-362799` -/

private theorem part1 :
    ∀ (P : Type*) [PartialOrder P] [Fintype P],
      (∃ generators : P → (P → ℕ),
        AddSubmonoid.closure (Set.range generators) = ⊤) ∧
      (∀ a b : P → ℕ, a ≤ b ↔ ∃ c : P → ℕ, b = a + c) ∧
      Nonempty (P ↪o (P → ℕ)) := by
  intro P _ _
  classical
  refine ⟨⟨fun p => Pi.single p 1, ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro f _
    have hf : f = ∑ p, f p • (Pi.single p 1 : P → ℕ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    refine AddSubmonoid.sum_mem _ (fun p _ => AddSubmonoid.nsmul_mem _ ?_ _)
    exact AddSubmonoid.subset_closure ⟨p, rfl⟩
  · intro a b
    constructor
    · intro h
      refine ⟨b - a, ?_⟩
      funext q
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (Nat.add_sub_cancel' (h q)).symm
    · rintro ⟨c, rfl⟩
      intro q
      simp
  · refine ⟨OrderEmbedding.ofMapLEIff (fun p : P => fun q : P => if q ≤ p then 1 else 0) ?_⟩
    intro p p'
    constructor
    · intro h
      have := h p
      simp only [le_refl, if_true] at this
      by_contra hn
      simp [hn] at this
    · intro h q
      by_cases hq : q ≤ p
      · simp [hq, hq.trans h]
      · simp [hq]

/-! ### Part 2: Cyclic-shift monoid `CyclicShift n` and its 2-generated submonoid -/

private theorem cyclicShift_ext {n : ℕ} {x y : CyclicShift n}
    (hv : x.vec = y.vec) (hs : x.shift = y.shift) : x = y := by
  cases x; cases y
  simp only [CyclicShift.mk.injEq]
  exact ⟨hv, hs⟩

private theorem cyclicShift_mul_vec {n : ℕ} (x y : CyclicShift n) (i : Fin n) :
    (x * y).vec i = x.vec i + y.vec ⟨(i.1 + x.shift) % n, Nat.mod_lt _ i.pos⟩ := rfl

private theorem cyclicShift_mul_shift {n : ℕ} (x y : CyclicShift n) :
    (x * y).shift = x.shift + y.shift := rfl

private theorem cyclicShift_one_vec {n : ℕ} (i : Fin n) :
    (1 : CyclicShift n).vec i = 0 := rfl

private theorem cyclicShift_one_shift {n : ℕ} :
    (1 : CyclicShift n).shift = 0 := rfl

/-- Cyclic shift permutation `i ↦ (i + m) mod n` on `Fin n`. -/
private def shiftPerm (n m : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + m) % n, Nat.mod_lt _ i.pos⟩
  invFun j := ⟨(j.1 + (n - m % n)) % n, Nat.mod_lt _ j.pos⟩
  left_inv i := by
    ext
    change ((i.1 + m) % n + (n - m % n)) % n = i.1
    have hmlt : m % n < n := Nat.mod_lt m i.pos
    have hdm := Nat.div_add_mod m n
    rw [Nat.mod_add_mod, add_assoc]
    have hdiv : i.1 + (m + (n - m % n)) = i.1 + n * (m / n + 1) := by
      calc i.1 + (m + (n - m % n))
          = i.1 + (n * (m / n) + m % n + (n - m % n)) := by rw [hdm]
        _ = i.1 + (n * (m / n) + n) := by
            rw [add_assoc (n * (m / n)), Nat.add_sub_of_le (le_of_lt hmlt)]
        _ = i.1 + n * (m / n + 1) := by ring
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  right_inv j := by
    ext
    change ((j.1 + (n - m % n)) % n + m) % n = j.1
    have hmlt : m % n < n := Nat.mod_lt m j.pos
    have hdm := Nat.div_add_mod m n
    rw [Nat.mod_add_mod, add_assoc]
    have hdiv : j.1 + ((n - m % n) + m) = j.1 + n * (m / n + 1) := by
      calc j.1 + ((n - m % n) + m)
          = j.1 + (m + (n - m % n)) := by rw [add_comm (n - m % n)]
        _ = j.1 + (n * (m / n) + m % n + (n - m % n)) := by rw [hdm]
        _ = j.1 + (n * (m / n) + n) := by
            rw [add_assoc (n * (m / n)), Nat.add_sub_of_le (le_of_lt hmlt)]
        _ = j.1 + n * (m / n + 1) := by ring
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

private theorem cyclicShift_isLeftCancelMul (n : ℕ) : IsLeftCancelMul (CyclicShift n) where
  mul_left_cancel a b c h := by
    have hs : b.shift = c.shift := by
      have h0 := congrArg CyclicShift.shift h
      simp only [cyclicShift_mul_shift] at h0
      omega
    refine cyclicShift_ext (funext fun j => ?_) hs
    let i := (shiftPerm n a.shift).symm j
    have hv := congrFun (congrArg CyclicShift.vec h) i
    simp only [cyclicShift_mul_vec] at hv
    have hij : (⟨(i.1 + a.shift) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = j :=
      (shiftPerm n a.shift).apply_symm_apply j
    rw [hij] at hv
    exact Nat.add_left_cancel hv

private theorem cyclicShift_isRightCancelMul (n : ℕ) : IsRightCancelMul (CyclicShift n) where
  mul_right_cancel a b c h := by
    have hs : b.shift = c.shift := by
      have h0 := congrArg CyclicShift.shift h
      simp only [cyclicShift_mul_shift] at h0
      omega
    refine cyclicShift_ext (funext fun i => ?_) hs
    have hv := congrFun (congrArg CyclicShift.vec h) i
    simp only [cyclicShift_mul_vec, hs] at hv
    exact Nat.add_right_cancel hv

private theorem cyclicShiftSubmonoid_isCancelMul (n : ℕ) (hn : 0 < n) :
    IsCancelMul (cyclicShiftSubmonoid n hn) := by
  have _ : IsLeftCancelMul (CyclicShift n) := cyclicShift_isLeftCancelMul n
  have _ : IsRightCancelMul (CyclicShift n) := cyclicShift_isRightCancelMul n
  exact
    { mul_left_cancel := fun a b c h =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
      mul_right_cancel := fun a b c h =>
        Subtype.ext (mul_right_cancel (congrArg Subtype.val h)) }

private def wt {n : ℕ} (x : CyclicShift n) : ℕ :=
  x.shift + ∑ i : Fin n, x.vec i

private theorem wt_mul {n : ℕ} (x y : CyclicShift n) : wt (x * y) = wt x + wt y := by
  unfold wt
  simp only [cyclicShift_mul_shift, cyclicShift_mul_vec, Finset.sum_add_distrib]
  have hsum : (∑ i : Fin n, y.vec ⟨(i.1 + x.shift) % n, Nat.mod_lt _ i.pos⟩) =
      ∑ i : Fin n, y.vec i :=
    Equiv.sum_comp (shiftPerm n x.shift) y.vec
  rw [hsum]
  omega

private theorem wt_eq_zero_iff {n : ℕ} (x : CyclicShift n) : wt x = 0 ↔ x = 1 := by
  constructor
  · intro h
    unfold wt at h
    have hs : x.shift = 0 := by omega
    have hsum : ∑ i : Fin n, x.vec i = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hsum
    refine cyclicShift_ext (funext fun i => ?_) hs
    exact hsum i (Finset.mem_univ i)
  · rintro rfl
    simp [wt, cyclicShift_one_shift, cyclicShift_one_vec]

private theorem cyclicShift_leftFact_antisymm {n : ℕ} (x y : CyclicShift n)
    (hxy : LeftFactLE x y) (hyx : LeftFactLE y x) : x = y := by
  rcases hxy with ⟨z, rfl⟩
  rcases hyx with ⟨w, hw⟩
  have hwt := congrArg wt hw
  rw [wt_mul, wt_mul] at hwt
  have hz : wt z = 0 := by omega
  rw [(wt_eq_zero_iff z).1 hz, mul_one]

private theorem cyclicShift_rightFact_antisymm {n : ℕ} (x y : CyclicShift n)
    (hxy : RightFactLE x y) (hyx : RightFactLE y x) : x = y := by
  rcases hxy with ⟨z, rfl⟩
  rcases hyx with ⟨w, hw⟩
  have hwt := congrArg wt hw
  rw [wt_mul, wt_mul] at hwt
  have hz : wt z = 0 := by omega
  rw [(wt_eq_zero_iff z).1 hz, one_mul]

private theorem cyclicShiftSubmonoid_leftFact_antisymm (n : ℕ) (hn : 0 < n)
    (x y : cyclicShiftSubmonoid n hn)
    (hxy : LeftFactLE x y) (hyx : LeftFactLE y x) : x = y := by
  rcases hxy with ⟨z, hz⟩
  rcases hyx with ⟨w, hw⟩
  exact Subtype.ext (cyclicShift_leftFact_antisymm x.1 y.1
    ⟨z.1, congrArg Subtype.val hz⟩ ⟨w.1, congrArg Subtype.val hw⟩)

private theorem cyclicShiftSubmonoid_rightFact_antisymm (n : ℕ) (hn : 0 < n)
    (x y : cyclicShiftSubmonoid n hn)
    (hxy : RightFactLE x y) (hyx : RightFactLE y x) : x = y := by
  rcases hxy with ⟨z, hz⟩
  rcases hyx with ⟨w, hw⟩
  exact Subtype.ext (cyclicShift_rightFact_antisymm x.1 y.1
    ⟨z.1, congrArg Subtype.val hz⟩ ⟨w.1, congrArg Subtype.val hw⟩)

private theorem cyclicShiftSubmonoid_isFinGenerated (n : ℕ) (hn : 0 < n) :
    IsFinGenerated 2 (cyclicShiftSubmonoid n hn) := by
  let a : cyclicShiftSubmonoid n hn :=
    ⟨genA n hn, Submonoid.subset_closure (by simp)⟩
  let b : cyclicShiftSubmonoid n hn :=
    ⟨genB n, Submonoid.subset_closure (by simp)⟩
  refine ⟨fun i => if i.1 = 0 then a else b, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact Submonoid.subset_closure ⟨⟨0, by decide⟩, by rfl⟩
    · exact Submonoid.subset_closure ⟨⟨1, by decide⟩, by rfl⟩
  | one => exact Submonoid.one_mem _
  | mul u v hu hv ihu ihv => exact Submonoid.mul_mem _ ihu ihv

private theorem genA_pow (n : ℕ) (hn : 0 < n) (c : ℕ) :
    (genA n hn) ^ c = ⟨fun i => if i.1 = 0 then c else 0, 0⟩ := by
  induction c with
  | zero =>
    refine cyclicShift_ext (funext fun i => ?_) rfl
    simp [cyclicShift_one_vec]
  | succ c ih =>
    rw [pow_succ, ih]
    refine cyclicShift_ext (funext fun i => ?_) rfl
    simp only [cyclicShift_mul_vec, genA, add_zero, Nat.mod_eq_of_lt i.2]
    split_ifs <;> omega

private theorem genB_pow (n k : ℕ) :
    (genB n) ^ k = ⟨fun _ => 0, k⟩ := by
  induction k with
  | zero =>
    refine cyclicShift_ext (funext fun _ => rfl) rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine cyclicShift_ext (funext fun _ => by simp [cyclicShift_mul_vec, genB]) rfl

private theorem mul_genB_pow {n : ℕ} (x : CyclicShift n) (k : ℕ) :
    x * (genB n) ^ k = ⟨x.vec, x.shift + k⟩ := by
  rw [genB_pow]
  refine cyclicShift_ext (funext fun i => ?_) rfl
  simp [cyclicShift_mul_vec]

private theorem mul_genA_pow {n : ℕ} (hn : 0 < n) (x : CyclicShift n) (c : ℕ) :
    x * (genA n hn) ^ c =
      ⟨fun i => x.vec i + if (i.1 + x.shift) % n = 0 then c else 0, x.shift⟩ := by
  rw [genA_pow]
  refine cyclicShift_ext (funext fun i => ?_) (add_zero _)
  simp [cyclicShift_mul_vec]

private theorem mod_add_eq_zero_iff {n r : ℕ} (hr : r < n) (i : Fin n) :
    (i.1 + r) % n = 0 ↔ (n - i.1) % n = r := by
  by_cases hi : i.1 = 0
  · simp [hi, Nat.mod_eq_of_lt hr, eq_comm]
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi
    have hsub_lt : n - i.1 < n := Nat.sub_lt i.pos hi_pos
    rw [Nat.mod_eq_of_lt hsub_lt]
    by_cases hr0 : r = 0
    · subst hr0
      rw [add_zero, Nat.mod_eq_of_lt i.2]
      constructor <;> intro h <;> omega
    · have hsum_pos : 0 < i.1 + r := by omega
      have hsum_lt : i.1 + r < 2 * n := by omega
      constructor
      · intro h
        have hdvd : n ∣ i.1 + r := Nat.dvd_of_mod_eq_zero h
        rcases hdvd with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        omega
      · intro h
        have hsum : i.1 + r = n := by omega
        rw [hsum, Nat.mod_self]

private theorem mem_cyclicShiftSubmonoid_init (n : ℕ) (hn : 0 < n) (f : Fin n → ℕ) :
    ∀ r : ℕ, r < n →
      (⟨fun i => if (n - i.1) % n ≤ r then f i else 0, r⟩ : CyclicShift n) ∈
        cyclicShiftSubmonoid n hn := by
  intro r
  induction r with
  | zero =>
    intro _
    have heq : (⟨fun i => if (n - i.1) % n ≤ 0 then f i else 0, 0⟩ : CyclicShift n) =
        (genA n hn) ^ (f ⟨0, hn⟩) := by
      rw [genA_pow]
      refine cyclicShift_ext (funext fun i => ?_) rfl
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp
      · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
        have hlt : n - i.1 < n := Nat.sub_lt hn hpos
        have hne : (n - i.1) % n ≠ 0 := by
          rw [Nat.mod_eq_of_lt hlt]
          omega
        simp [hi, hne]
    rw [heq]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _
  | succ r ih =>
    intro hr
    have hprev := ih (Nat.lt_of_succ_lt hr)
    have hidx_lt : n - (r + 1) < n := by omega
    let j : Fin n := ⟨n - (r + 1), hidx_lt⟩
    have hmul :
        (⟨fun i => if (n - i.1) % n ≤ r then f i else 0, r⟩ : CyclicShift n) *
          (genB n) ^ 1 * (genA n hn) ^ (f j) =
        ⟨fun i => if (n - i.1) % n ≤ r + 1 then f i else 0, r + 1⟩ := by
      rw [mul_genB_pow, mul_genA_pow]
      refine cyclicShift_ext (funext fun i => ?_) rfl
      simp only [mod_add_eq_zero_iff hr i]
      by_cases heq : (n - i.1) % n = r + 1
      · have hij : i = j := by
          ext
          change i.1 = n - (r + 1)
          by_cases hi0 : i.1 = 0
          · simp [hi0] at heq
          · have hlt : n - i.1 < n := Nat.sub_lt hn (Nat.pos_of_ne_zero hi0)
            rw [Nat.mod_eq_of_lt hlt] at heq
            omega
        rw [heq]
        simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, zero_add]
        rw [hij]
      · have hiff : (n - i.1) % n ≤ r + 1 ↔ (n - i.1) % n ≤ r := by omega
        simp [heq, hiff]
    rw [← hmul]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ hprev ?_) ?_
    · exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _
    · exact Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _

private theorem mem_cyclicShiftSubmonoid_of_shift_ge (n : ℕ) (hn : 0 < n)
    (f : Fin n → ℕ) (m : ℕ) (hm : n - 1 ≤ m) :
    (⟨f, m⟩ : CyclicShift n) ∈ cyclicShiftSubmonoid n hn := by
  have hbase := mem_cyclicShiftSubmonoid_init n hn f (n - 1) (by omega)
  have hbase_eq :
      (⟨fun i => if (n - i.1) % n ≤ n - 1 then f i else 0, n - 1⟩ : CyclicShift n) =
        ⟨f, n - 1⟩ := by
    refine cyclicShift_ext (funext fun i => ?_) rfl
    have hlt : (n - i.1) % n < n := Nat.mod_lt _ hn
    have hle : (n - i.1) % n ≤ n - 1 := by omega
    simp [hle]
  rw [hbase_eq] at hbase
  have hmul : (⟨f, n - 1⟩ : CyclicShift n) * (genB n) ^ (m - (n - 1)) = ⟨f, m⟩ := by
    rw [mul_genB_pow]
    exact cyclicShift_ext rfl (by dsimp only; omega)
  rw [← hmul]
  exact Submonoid.mul_mem _ hbase
    (Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) _)

private theorem cyclicShift_mul_vec_of_dvd {n : ℕ} (x y : CyclicShift n)
    (hdvd : n ∣ x.shift) (i : Fin n) :
    (x * y).vec i = x.vec i + y.vec i := by
  rw [cyclicShift_mul_vec]
  have hidx : (⟨(i.1 + x.shift) % n, Nat.mod_lt _ i.pos⟩ : Fin n) = i := by
    ext
    change (i.1 + x.shift) % n = i.1
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
  rw [hidx]

private theorem canonicalShiftElem_mem {P : Type*} [PartialOrder P] {n : ℕ} (hn : 0 < n)
    (e : P ≃ Fin n) (p : P) :
    canonicalShiftElem e p ∈ cyclicShiftSubmonoid n hn := by
  apply mem_cyclicShiftSubmonoid_of_shift_ge n hn
  have h1 : 1 ≤ ∑ i : Fin n, downsetVec e p i + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h2 : n ≤ n * (∑ i : Fin n, downsetVec e p i + 1) := by
    simpa using Nat.mul_le_mul_left n h1
  omega

private theorem canonicalShift_embedding {P : Type*} [PartialOrder P] {n : ℕ} (hn : 0 < n)
    (e : P ≃ Fin n) :
    ∃ f : P → cyclicShiftSubmonoid n hn,
      (∀ p : P, (f p : CyclicShift n) = canonicalShiftElem e p) ∧
      (∀ p q : P, p ≤ q ↔ LeftFactLE (f p) (f q)) ∧
      (∀ p q : P, p ≤ q ↔ RightFactLE (f p) (f q)) := by
  let f : P → cyclicShiftSubmonoid n hn :=
    fun p => ⟨canonicalShiftElem e p, canonicalShiftElem_mem hn e p⟩
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · intro p q
    constructor
    · intro hpq
      by_cases heq : p = q
      · subst heq
        exact ⟨1, mul_one _⟩
      · have hle : ∀ i : Fin n, downsetVec e p i ≤ downsetVec e q i := by
          intro i
          unfold downsetVec
          by_cases h : e.symm i ≤ p
          · simp [h, le_trans h hpq]
          · simp [h]
        have hlt_at : downsetVec e p (e q) < downsetVec e q (e q) := by
          unfold downsetVec
          have hnot : ¬ q ≤ p := fun hqp => heq (le_antisymm hpq hqp)
          simp [hnot]
        have hsum_lt : ∑ i : Fin n, downsetVec e p i < ∑ i : Fin n, downsetVec e q i :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨e q, Finset.mem_univ _, hlt_at⟩
        let diffSum := (∑ i : Fin n, downsetVec e q i) - (∑ i : Fin n, downsetVec e p i)
        have hdiff_pos : 1 ≤ diffSum := by omega
        have hk_ge : n - 1 ≤ n * diffSum := by
          have : n ≤ n * diffSum := by simpa using Nat.mul_le_mul_left n hdiff_pos
          omega
        let z : cyclicShiftSubmonoid n hn :=
          ⟨⟨fun i => downsetVec e q i - downsetVec e p i, n * diffSum⟩,
            mem_cyclicShiftSubmonoid_of_shift_ge n hn _ _ hk_ge⟩
        refine ⟨z, Subtype.ext ?_⟩
        refine cyclicShift_ext (funext fun i => ?_) ?_
        · change ((canonicalShiftElem e p) * z.1).vec i = downsetVec e q i
          rw [cyclicShift_mul_vec_of_dvd _ _ (dvd_mul_right n _)]
          exact Nat.add_sub_of_le (hle i)
        · change n * (∑ i : Fin n, downsetVec e p i + 1) + n * diffSum =
            n * (∑ i : Fin n, downsetVec e q i + 1)
          rw [← mul_add]
          congr 1
          omega
    · rintro ⟨z, hz⟩
      have hval := congrArg Subtype.val hz
      have hvec := congrFun (congrArg CyclicShift.vec hval) (e p)
      change ((canonicalShiftElem e p) * z.1).vec (e p) = downsetVec e q (e p) at hvec
      rw [cyclicShift_mul_vec_of_dvd _ _ (dvd_mul_right n _)] at hvec
      have hp1 : downsetVec e p (e p) = 1 := by simp [downsetVec]
      change downsetVec e p (e p) + z.1.vec (e p) = downsetVec e q (e p) at hvec
      rw [hp1] at hvec
      by_contra hnot
      have hq0 : downsetVec e q (e p) = 0 := by simp [downsetVec, hnot]
      omega
  · intro p q
    constructor
    · intro hpq
      by_cases heq : p = q
      · subst heq
        exact ⟨1, one_mul _⟩
      · have hle : ∀ i : Fin n, downsetVec e p i ≤ downsetVec e q i := by
          intro i
          unfold downsetVec
          by_cases h : e.symm i ≤ p
          · simp [h, le_trans h hpq]
          · simp [h]
        have hlt_at : downsetVec e p (e q) < downsetVec e q (e q) := by
          unfold downsetVec
          have hnot : ¬ q ≤ p := fun hqp => heq (le_antisymm hpq hqp)
          simp [hnot]
        have hsum_lt : ∑ i : Fin n, downsetVec e p i < ∑ i : Fin n, downsetVec e q i :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨e q, Finset.mem_univ _, hlt_at⟩
        let diffSum := (∑ i : Fin n, downsetVec e q i) - (∑ i : Fin n, downsetVec e p i)
        have hdiff_pos : 1 ≤ diffSum := by omega
        have hk_ge : n - 1 ≤ n * diffSum := by
          have : n ≤ n * diffSum := by simpa using Nat.mul_le_mul_left n hdiff_pos
          omega
        let z : cyclicShiftSubmonoid n hn :=
          ⟨⟨fun i => downsetVec e q i - downsetVec e p i, n * diffSum⟩,
            mem_cyclicShiftSubmonoid_of_shift_ge n hn _ _ hk_ge⟩
        refine ⟨z, Subtype.ext ?_⟩
        refine cyclicShift_ext (funext fun i => ?_) ?_
        · change (z.1 * (canonicalShiftElem e p)).vec i = downsetVec e q i
          rw [cyclicShift_mul_vec_of_dvd _ _ (dvd_mul_right n _)]
          exact Nat.sub_add_cancel (hle i)
        · change n * diffSum + n * (∑ i : Fin n, downsetVec e p i + 1) =
            n * (∑ i : Fin n, downsetVec e q i + 1)
          rw [← mul_add]
          congr 1
          omega
    · rintro ⟨z, hz⟩
      have hval := congrArg Subtype.val hz
      have hsh := congrArg CyclicShift.shift hval
      change z.1.shift + n * (∑ i : Fin n, downsetVec e p i + 1) =
        n * (∑ i : Fin n, downsetVec e q i + 1) at hsh
      have hdvd : n ∣ z.1.shift := by
        have h1 : n ∣ z.1.shift + n * (∑ i : Fin n, downsetVec e p i + 1) := by
          rw [hsh]
          exact dvd_mul_right n _
        exact (Nat.dvd_add_left (dvd_mul_right n _)).1 h1
      have hvec := congrFun (congrArg CyclicShift.vec hval) (e p)
      change (z.1 * (canonicalShiftElem e p)).vec (e p) = downsetVec e q (e p) at hvec
      rw [cyclicShift_mul_vec_of_dvd _ _ hdvd] at hvec
      have hp1 : downsetVec e p (e p) = 1 := by simp [downsetVec]
      change z.1.vec (e p) + downsetVec e p (e p) = downsetVec e q (e p) at hvec
      rw [hp1] at hvec
      by_contra hnot
      have hq0 : downsetVec e q (e p) = 0 := by simp [downsetVec, hnot]
      omega

private theorem part4.{u} :
    ∀ (n : ℕ) (hn : 0 < n),
      IsCancelMul (cyclicShiftSubmonoid n hn) ∧
      IsFinGenerated 2 (cyclicShiftSubmonoid n hn) ∧
      (∀ x y : cyclicShiftSubmonoid n hn, LeftFactLE x y → LeftFactLE y x → x = y) ∧
      (∀ x y : cyclicShiftSubmonoid n hn, RightFactLE x y → RightFactLE y x → x = y) ∧
      (∀ (P : Type u) [PartialOrder P] (e : P ≃ Fin n),
        ∃ f : P → cyclicShiftSubmonoid n hn,
          (∀ p : P, (f p : CyclicShift n) = canonicalShiftElem e p) ∧
          (∀ p q : P, p ≤ q ↔ LeftFactLE (f p) (f q)) ∧
          (∀ p q : P, p ≤ q ↔ RightFactLE (f p) (f q))) := by
  intro n hn
  exact ⟨cyclicShiftSubmonoid_isCancelMul n hn,
    cyclicShiftSubmonoid_isFinGenerated n hn,
    cyclicShiftSubmonoid_leftFact_antisymm n hn,
    cyclicShiftSubmonoid_rightFact_antisymm n hn,
    fun P _ e => canonicalShift_embedding hn e⟩

/-! ### Part 3: Universe lifting, monotonicity, and `{0, 1, 2}` classification -/

private theorem isFinGenerated_mono {M : Type*} [Monoid M] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsFinGenerated k₁ M) : IsFinGenerated k₂ M := by
  rcases h with ⟨g, hg⟩
  refine ⟨fun i => if hlt : i.1 < k₁ then g ⟨i.1, hlt⟩ else 1, ?_⟩
  rw [eq_top_iff, ← hg]
  refine Submonoid.closure_mono ?_
  rintro x ⟨j, rfl⟩
  refine ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, ?_⟩
  simp [j.2]

private theorem hasCancelBiFactEmbed_mono.{u, v} {P : Type u} [PartialOrder P] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : HasCancelBiFactEmbed.{u, v} k₁ P) :
    HasCancelBiFactEmbed.{u, v} k₂ P := by
  rcases h with ⟨M, instM, hcancel, hgen, hl, hr, f, hfl, hfr⟩
  exact ⟨M, instM, hcancel, isFinGenerated_mono hk hgen, hl, hr, f, hfl, hfr⟩

private theorem hasCancelBiFactEmbed_ulift.{u, v} {P : Type u} [PartialOrder P] {k : ℕ}
    (h : HasCancelBiFactEmbed.{u, 0} k P) :
    HasCancelBiFactEmbed.{u, v} k P := by
  rcases h with ⟨M, instM, hcancel, hgen, hl, hr, f, hfl, hfr⟩
  let _ : Monoid M := instM
  let _ : IsCancelMul M := hcancel
  refine ⟨ULift.{v} M, inferInstance, ?_, ?_, ?_, ?_, fun p => ULift.up (f p), ?_, ?_⟩
  · exact
      { mul_left_cancel := fun a b c hab => by
          cases a; cases b; cases c
          exact congrArg ULift.up (mul_left_cancel (congrArg ULift.down hab))
        mul_right_cancel := fun a b c hab => by
          cases a; cases b; cases c
          exact congrArg ULift.up (mul_right_cancel (congrArg ULift.down hab)) }
  · rcases hgen with ⟨g, hg⟩
    refine ⟨fun i => ULift.up (g i), ?_⟩
    rw [eq_top_iff]
    rintro ⟨x⟩ -
    have hx : x ∈ Submonoid.closure (Set.range g) := by rw [hg]; trivial
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact Submonoid.subset_closure ⟨i, rfl⟩
    | one => exact Submonoid.one_mem _
    | mul u v _ _ ihu ihv => exact Submonoid.mul_mem _ ihu ihv
  · rintro ⟨x⟩ ⟨y⟩ ⟨⟨z⟩, hz⟩ ⟨⟨w⟩, hw⟩
    exact congrArg ULift.up (hl x y ⟨z, congrArg ULift.down hz⟩ ⟨w, congrArg ULift.down hw⟩)
  · rintro ⟨x⟩ ⟨y⟩ ⟨⟨z⟩, hz⟩ ⟨⟨w⟩, hw⟩
    exact congrArg ULift.up (hr x y ⟨z, congrArg ULift.down hz⟩ ⟨w, congrArg ULift.down hw⟩)
  · intro p q
    rw [hfl p q]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨ULift.up z, congrArg ULift.up hz⟩
    · rintro ⟨⟨z⟩, hz⟩
      exact ⟨z, congrArg ULift.down hz⟩
  · intro p q
    rw [hfr p q]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨ULift.up z, congrArg ULift.up hz⟩
    · rintro ⟨⟨z⟩, hz⟩
      exact ⟨z, congrArg ULift.down hz⟩

private theorem hasCancelBiFactEmbed_zero_of_card_le_one.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] (hcard : Fintype.card P ≤ 1) :
    HasCancelBiFactEmbed.{u, v} 0 P := by
  apply hasCancelBiFactEmbed_ulift.{u, v}
  have _ : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 hcard
  refine ⟨Unit, inferInstance, inferInstance, ?_, ?_, ?_, fun _ => (), ?_, ?_⟩
  · refine ⟨Fin.elim0, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 := Subsingleton.elim _ _
    rw [hx]
    exact Submonoid.one_mem _
  · intro x y _ _; exact Subsingleton.elim x y
  · intro x y _ _; exact Subsingleton.elim x y
  · intro p q
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    exact ⟨fun _ => ⟨1, rfl⟩, fun _ => le_rfl⟩
  · intro p q
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    exact ⟨fun _ => ⟨1, rfl⟩, fun _ => le_rfl⟩

private theorem hasCancelBiFactEmbed_one_of_total.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] (htot : ∀ x y : P, x ≤ y ∨ y ≤ x) :
    HasCancelBiFactEmbed.{u, v} 1 P := by
  apply hasCancelBiFactEmbed_ulift.{u, v}
  classical
  refine ⟨Multiplicative ℕ, inferInstance, inferInstance, ?_, ?_, ?_,
    fun p => Multiplicative.ofAdd (Finset.univ.filter (· ≤ p)).card, ?_, ?_⟩
  · refine ⟨fun (_ : Fin 1) => Multiplicative.ofAdd 1, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd x) := by
      rw [← ofAdd_nsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [hx]
    exact Submonoid.pow_mem _
      (Submonoid.subset_closure (Set.mem_range.2 ⟨(⟨0, by decide⟩ : Fin 1), rfl⟩)) _
  · intro x y ⟨z, hz⟩ ⟨w, hw⟩
    have h1 := congrArg Multiplicative.toAdd hz
    have h2 := congrArg Multiplicative.toAdd hw
    simp only [toAdd_mul] at h1 h2
    have hxy : Multiplicative.toAdd x = Multiplicative.toAdd y := by omega
    exact Multiplicative.toAdd.injective hxy
  · intro x y ⟨z, hz⟩ ⟨w, hw⟩
    have h1 := congrArg Multiplicative.toAdd hz
    have h2 := congrArg Multiplicative.toAdd hw
    simp only [toAdd_mul] at h1 h2
    have hxy : Multiplicative.toAdd x = Multiplicative.toAdd y := by omega
    exact Multiplicative.toAdd.injective hxy
  · intro p q
    constructor
    · intro hpq
      have hsub : Finset.univ.filter (· ≤ p) ⊆ Finset.univ.filter (· ≤ q) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact le_trans hr hpq
      have hle : (Finset.univ.filter (· ≤ p)).card ≤ (Finset.univ.filter (· ≤ q)).card :=
        Finset.card_le_card hsub
      refine ⟨Multiplicative.ofAdd
        ((Finset.univ.filter (· ≤ q)).card - (Finset.univ.filter (· ≤ p)).card), ?_⟩
      rw [← ofAdd_add, Nat.add_sub_of_le hle]
    · rintro ⟨z, hz⟩
      have h1 := congrArg Multiplicative.toAdd hz
      simp only [toAdd_mul, toAdd_ofAdd] at h1
      have hle : (Finset.univ.filter (· ≤ p)).card ≤ (Finset.univ.filter (· ≤ q)).card := by
        omega
      by_contra hnot
      have hqp : q ≤ p := (htot p q).resolve_left hnot
      have hssub : Finset.univ.filter (· ≤ q) ⊂ Finset.univ.filter (· ≤ p) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp, by simp [hnot]⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact le_trans hr hqp
      have hlt := Finset.card_lt_card hssub
      omega
  · intro p q
    constructor
    · intro hpq
      have hsub : Finset.univ.filter (· ≤ p) ⊆ Finset.univ.filter (· ≤ q) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact le_trans hr hpq
      have hle : (Finset.univ.filter (· ≤ p)).card ≤ (Finset.univ.filter (· ≤ q)).card :=
        Finset.card_le_card hsub
      refine ⟨Multiplicative.ofAdd
        ((Finset.univ.filter (· ≤ q)).card - (Finset.univ.filter (· ≤ p)).card), ?_⟩
      rw [← ofAdd_add, Nat.sub_add_cancel hle]
    · rintro ⟨z, hz⟩
      have h1 := congrArg Multiplicative.toAdd hz
      simp only [toAdd_mul, toAdd_ofAdd] at h1
      have hle : (Finset.univ.filter (· ≤ p)).card ≤ (Finset.univ.filter (· ≤ q)).card := by
        omega
      by_contra hnot
      have hqp : q ≤ p := (htot p q).resolve_left hnot
      have hssub : Finset.univ.filter (· ≤ q) ⊂ Finset.univ.filter (· ≤ p) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, by simp, by simp [hnot]⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact le_trans hr hqp
      have hlt := Finset.card_lt_card hssub
      omega

private theorem hasCancelBiFactEmbed_two.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] :
    HasCancelBiFactEmbed.{u, v} 2 P := by
  by_cases hcard : Fintype.card P ≤ 1
  · exact hasCancelBiFactEmbed_mono (by omega)
      (hasCancelBiFactEmbed_zero_of_card_le_one.{u, v} P hcard)
  · apply hasCancelBiFactEmbed_ulift.{u, v}
    have hn : 0 < Fintype.card P := by omega
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    obtain ⟨f, _, hfl, hfr⟩ := canonicalShift_embedding hn e
    exact ⟨cyclicShiftSubmonoid (Fintype.card P) hn, inferInstance,
      cyclicShiftSubmonoid_isCancelMul _ hn,
      cyclicShiftSubmonoid_isFinGenerated _ hn,
      cyclicShiftSubmonoid_leftFact_antisymm _ hn,
      cyclicShiftSubmonoid_rightFact_antisymm _ hn,
      f, hfl, hfr⟩

private theorem eq_one_of_isFinGenerated_zero {M : Type*} [Monoid M]
    (hgen : IsFinGenerated 0 M) (x : M) : x = 1 := by
  rcases hgen with ⟨g, hg⟩
  have hmem : x ∈ Submonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨i, _⟩
    exact Fin.elim0 i
  | one => rfl
  | mul u v _ _ ihu ihv => rw [ihu, ihv, mul_one]

private theorem exists_pow_of_isFinGenerated_one {M : Type*} [Monoid M]
    (hgen : IsFinGenerated 1 M) :
    ∃ a : M, ∀ x : M, ∃ m : ℕ, x = a ^ m := by
  rcases hgen with ⟨g, hg⟩
  refine ⟨g ⟨0, by decide⟩, fun x => ?_⟩
  have hmem : x ∈ Submonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem _ hy =>
    rcases hy with ⟨i, rfl⟩
    have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
    subst hi
    exact ⟨1, (pow_one _).symm⟩
  | one => exact ⟨0, (pow_zero _).symm⟩
  | mul u v _ _ ihu ihv =>
    rcases ihu with ⟨m, rfl⟩
    rcases ihv with ⟨k, rfl⟩
    exact ⟨m + k, (pow_add _ m k).symm⟩

private theorem card_le_one_of_hasLeftFactEmbed_zero.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P]
    (h : HasLeftFactEmbed.{u, v} 0 P) : Fintype.card P ≤ 1 := by
  rcases h with ⟨M, instM, hgen, _, f, hf⟩
  let _ : Monoid M := instM
  refine Fintype.card_le_one_iff.2 fun p q => ?_
  have hp : f p = 1 := eq_one_of_isFinGenerated_zero hgen (f p)
  have hq : f q = 1 := eq_one_of_isFinGenerated_zero hgen (f q)
  have hpq : p ≤ q := (hf p q).2 ⟨1, by rw [hp, hq, mul_one]⟩
  have hqp : q ≤ p := (hf q p).2 ⟨1, by rw [hp, hq, mul_one]⟩
  exact le_antisymm hpq hqp

private theorem card_le_one_of_hasRightFactEmbed_zero.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P]
    (h : HasRightFactEmbed.{u, v} 0 P) : Fintype.card P ≤ 1 := by
  rcases h with ⟨M, instM, hgen, _, f, hf⟩
  let _ : Monoid M := instM
  refine Fintype.card_le_one_iff.2 fun p q => ?_
  have hp : f p = 1 := eq_one_of_isFinGenerated_zero hgen (f p)
  have hq : f q = 1 := eq_one_of_isFinGenerated_zero hgen (f q)
  have hpq : p ≤ q := (hf p q).2 ⟨1, by rw [hp, hq, one_mul]⟩
  have hqp : q ≤ p := (hf q p).2 ⟨1, by rw [hp, hq, one_mul]⟩
  exact le_antisymm hpq hqp

private theorem total_of_hasLeftFactEmbed_one.{u, v}
    (P : Type u) [PartialOrder P]
    (h : HasLeftFactEmbed.{u, v} 1 P) : ∀ x y : P, x ≤ y ∨ y ≤ x := by
  rcases h with ⟨M, instM, hgen, _, f, hf⟩
  let _ : Monoid M := instM
  obtain ⟨a, ha⟩ := exists_pow_of_isFinGenerated_one hgen
  intro x y
  obtain ⟨m, hm⟩ := ha (f x)
  obtain ⟨k, hk⟩ := ha (f y)
  rcases le_total m k with hmk | hkm
  · left
    exact (hf x y).2 ⟨a ^ (k - m), by rw [hm, hk, ← pow_add, Nat.add_sub_of_le hmk]⟩
  · right
    exact (hf y x).2 ⟨a ^ (m - k), by rw [hm, hk, ← pow_add, Nat.add_sub_of_le hkm]⟩

private theorem total_of_hasRightFactEmbed_one.{u, v}
    (P : Type u) [PartialOrder P]
    (h : HasRightFactEmbed.{u, v} 1 P) : ∀ x y : P, x ≤ y ∨ y ≤ x := by
  rcases h with ⟨M, instM, hgen, _, f, hf⟩
  let _ : Monoid M := instM
  obtain ⟨a, ha⟩ := exists_pow_of_isFinGenerated_one hgen
  intro x y
  obtain ⟨m, hm⟩ := ha (f x)
  obtain ⟨k, hk⟩ := ha (f y)
  rcases le_total m k with hmk | hkm
  · left
    exact (hf x y).2 ⟨a ^ (k - m), by rw [hm, hk, ← pow_add, Nat.sub_add_cancel hmk]⟩
  · right
    exact (hf y x).2 ⟨a ^ (m - k), by rw [hm, hk, ← pow_add, Nat.sub_add_cancel hkm]⟩

private theorem exactNcdim_le_two (P : Type*) [PartialOrder P] [Fintype P] :
    exactNcdim P ≤ 2 := by
  unfold exactNcdim
  split_ifs <;> omega

private theorem exactNcdim_le_of_hasLeftFactEmbed.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] {k : ℕ}
    (h : HasLeftFactEmbed.{u, v} k P) : exactNcdim P ≤ k := by
  match k with
  | 0 =>
    have hcard := card_le_one_of_hasLeftFactEmbed_zero.{u, v} P h
    unfold exactNcdim
    simp [hcard]
  | 1 =>
    have htot := total_of_hasLeftFactEmbed_one.{u, v} P h
    unfold exactNcdim
    split_ifs <;> simp_all
  | k + 2 =>
    exact le_trans (exactNcdim_le_two P) (by omega)

private theorem exactNcdim_le_of_hasRightFactEmbed.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] {k : ℕ}
    (h : HasRightFactEmbed.{u, v} k P) : exactNcdim P ≤ k := by
  match k with
  | 0 =>
    have hcard := card_le_one_of_hasRightFactEmbed_zero.{u, v} P h
    unfold exactNcdim
    simp [hcard]
  | 1 =>
    have htot := total_of_hasRightFactEmbed_one.{u, v} P h
    unfold exactNcdim
    split_ifs <;> simp_all
  | k + 2 =>
    exact le_trans (exactNcdim_le_two P) (by omega)

private theorem hasCancelBiFactEmbed_of_exactNcdim_le.{u, v}
    (P : Type u) [PartialOrder P] [Fintype P] {k : ℕ}
    (hk : exactNcdim P ≤ k) : HasCancelBiFactEmbed.{u, v} k P := by
  unfold exactNcdim at hk
  split_ifs at hk with hcard htot
  · exact hasCancelBiFactEmbed_mono (Nat.zero_le k)
      (hasCancelBiFactEmbed_zero_of_card_le_one.{u, v} P hcard)
  · exact hasCancelBiFactEmbed_mono hk
      (hasCancelBiFactEmbed_one_of_total.{u, v} P htot)
  · exact hasCancelBiFactEmbed_mono hk
      (hasCancelBiFactEmbed_two.{u, v} P)

private theorem hasLeftFactEmbed_of_hasCancelBiFactEmbed.{u, v}
    {P : Type u} [PartialOrder P] {k : ℕ}
    (h : HasCancelBiFactEmbed.{u, v} k P) : HasLeftFactEmbed.{u, v} k P := by
  rcases h with ⟨M, instM, _, hgen, hl, _, f, hfl, _⟩
  exact ⟨M, instM, hgen, hl, f, hfl⟩

private theorem hasRightFactEmbed_of_hasCancelBiFactEmbed.{u, v}
    {P : Type u} [PartialOrder P] {k : ℕ}
    (h : HasCancelBiFactEmbed.{u, v} k P) : HasRightFactEmbed.{u, v} k P := by
  rcases h with ⟨M, instM, _, hgen, _, hr, f, _, hfr⟩
  exact ⟨M, instM, hgen, hr, f, hfr⟩

private theorem part2.{u, v} :
    ∀ (P : Type u) [PartialOrder P] [Fintype P],
      exactNcdim P ≤ 2 ∧
      (∀ k : ℕ,
        (HasLeftFactEmbed.{u, v} k P ↔ exactNcdim P ≤ k) ∧
        (HasRightFactEmbed.{u, v} k P ↔ exactNcdim P ≤ k) ∧
        (HasCancelBiFactEmbed.{u, v} k P ↔ exactNcdim P ≤ k)) := by
  intro P _ _
  refine ⟨exactNcdim_le_two P, fun k => ?_⟩
  refine ⟨⟨exactNcdim_le_of_hasLeftFactEmbed.{u, v} P,
      fun hk => hasLeftFactEmbed_of_hasCancelBiFactEmbed
        (hasCancelBiFactEmbed_of_exactNcdim_le.{u, v} P hk)⟩,
    ⟨exactNcdim_le_of_hasRightFactEmbed.{u, v} P,
      fun hk => hasRightFactEmbed_of_hasCancelBiFactEmbed
        (hasCancelBiFactEmbed_of_exactNcdim_le.{u, v} P hk)⟩,
    ⟨fun h => exactNcdim_le_of_hasLeftFactEmbed.{u, v} P
        (hasLeftFactEmbed_of_hasCancelBiFactEmbed h),
      hasCancelBiFactEmbed_of_exactNcdim_le.{u, v} P⟩⟩

/-! ### Part 4: Realization of all three values `{0, 1, 2}` -/

private theorem part3 :
    exactNcdim (Fin 1) = 0 ∧ exactNcdim (Fin 2) = 1 ∧ exactNcdim (Fin 2 × Fin 2) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold exactNcdim
    simp
  · unfold exactNcdim
    have htot : ∀ x y : Fin 2, x ≤ y ∨ y ≤ x := fun x y => le_total x y
    simp [htot]
  · unfold exactNcdim
    simp

end OMA.S_mo_362799_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_362799_c2.main :=
  ⟨OMA.S_mo_362799_c2.Proof.part1,
   OMA.S_mo_362799_c2.Proof.part2,
   OMA.S_mo_362799_c2.Proof.part3,
   OMA.S_mo_362799_c2.Proof.part4⟩
