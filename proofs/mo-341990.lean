import OMAStatements.S_mo_341990

namespace OMA.S_mo_341990

/-! ### Part 1a: Uniqueness of KL polynomials -/

private theorem part1a :
    ∀ (d : Nat) (P Q : IntPoly), 1 ≤ d →
      polyDegLe P ((d - 1) / 2) →
      polyDegLe Q ((d - 1) / 2) →
      polySub (polyRev d P) P = polySub (polyRev d Q) Q →
      P = Q := by
  intro d P Q hd hP hQ heq
  funext i
  by_cases hi : (d - 1) / 2 < i
  · rw [hP i hi, hQ i hi]
  · have hdi : (d - 1) / 2 < d - i := by omega
    have hle : i ≤ d := by omega
    have hi_eq := congrFun heq i
    simp only [polySub, polyRev, hle, ite_true, hP (d - i) hdi, hQ (d - i) hdi] at hi_eq
    omega

/-! ### Part 1b: Universal length-`≤ 2` monotonicity -/

private theorem part1b :
    ∀ (W : Type) (len : W → Nat) (ble : W → W → Prop) (P : W → W → IntPoly),
      (∀ x w, ble x w → x ≠ w → len x < len w) →
      (∀ x w, ble x w → P x w 0 = 1) →
      (∀ x w, ble x w → x = w → polyDegLe (P x w) 0) →
      (∀ x w, ble x w → x ≠ w → polyDegLe (P x w) ((len w - len x - 1) / 2)) →
      ∀ x y w, ble x y → ble y w → ble x w → len w - len x ≤ 2 →
        P x w = polyOne ∧ P y w = polyOne ∧ polyCoeffLe (P y w) (P x w) := by
  intro W len ble P hlt h0 hdeg0 hdeg x y w hxy hyw hxw hlen
  have hconst : ∀ a b, ble a b → len b - len a ≤ 2 → P a b = polyOne := by
    intro a b hab hlab
    funext i
    cases i with
    | zero => exact h0 a b hab
    | succ k =>
      simp only [polyOne, show (k + 1 == 0) = false by rfl]
      by_cases hne : a = b
      · exact hdeg0 a b hab hne (k + 1) (Nat.zero_lt_succ k)
      · have h1 := hdeg a b hab hne (k + 1)
        have hzero : (len b - len a - 1) / 2 = 0 := by omega
        rw [hzero] at h1
        exact h1 (Nat.zero_lt_succ k)
  have hlen_yw : len w - len y ≤ 2 := by
    by_cases h : x = y
    · subst h; exact hlen
    · have := hlt x y hxy h; omega
  have hPxw := hconst x w hxw hlen
  have hPyw := hconst y w hyw hlen_yw
  refine ⟨hPxw, hPyw, ?_⟩
  rw [hPxw, hPyw]
  intro i; exact Int.le_refl _

/-! ### Polynomial algebra helpers -/

private lemma polyMul_go_zero_left (Q : IntPoly) (n k : Nat) :
    polyMul.go polyZero Q n k = 0 := by
  induction k with
  | zero => simp [polyMul.go, polyZero]
  | succ m ih => simp [polyMul.go, polyZero, ih]

private lemma polyMul_go_one_right (P : IntPoly) (n k : Nat) (hk : k ≤ n) :
    polyMul.go P polyOne n k = if k = n then P n else 0 := by
  induction k with
  | zero =>
    simp only [polyMul.go, polyOne]
    cases n with
    | zero => simp
    | succ m => simp
  | succ m ih =>
    simp only [polyMul.go, polyOne]
    have hlt : m < n := by omega
    rw [ih (Nat.le_of_lt hlt), if_neg (Nat.ne_of_lt hlt), Int.zero_add]
    by_cases heq : m + 1 = n
    · subst heq; simp
    · have hne : (n - (m + 1) == 0) = false := by
        have : n - (m + 1) ≠ 0 := by omega
        cases h : n - (m + 1) <;> simp_all
      simp [heq, hne]

private lemma polyMul_one_right (P : IntPoly) : polyMul P polyOne = P := by
  funext n
  have := polyMul_go_one_right P n n (Nat.le_refl n)
  simpa [polyMul] using this

private lemma polyMul_go_polyQ (Q : IntPoly) (n k : Nat) :
    polyMul.go polyQ Q n k = if 1 ≤ k then Q (n - 1) else 0 := by
  induction k with
  | zero => simp [polyMul.go, polyQ]
  | succ m ih =>
    simp only [polyMul.go, polyQ]
    cases m with
    | zero => simp [ih]
    | succ m' =>
      have h1 : 1 ≤ m' + 1 := by omega
      have h2 : 1 ≤ m' + 2 := by omega
      have hne : (m' + 2 == 1) = false := rfl
      simp [ih, h1, h2, hne]

private lemma polyMul_polyQ_apply (Q : IntPoly) (n : Nat) :
    polyMul polyQ Q n = if 1 ≤ n then Q (n - 1) else 0 :=
  polyMul_go_polyQ Q n n

private lemma polyMul_polyQ_zero : polyMul polyQ polyZero = polyZero := by
  funext n; simp [polyMul_polyQ_apply, polyZero]

private lemma polyMul_go_one_left (Q : IntPoly) (n k : Nat) :
    polyMul.go polyOne Q n k = Q n := by
  induction k with
  | zero => simp [polyMul.go, polyOne]
  | succ m ih => simp [polyMul.go, polyOne, ih]

private lemma polyMul_one_left (Q : IntPoly) : polyMul polyOne Q = Q := by
  funext n; exact polyMul_go_one_left Q n n

private lemma polyMul_go_sub_left (A B Q : IntPoly) (n k : Nat) :
    polyMul.go (polySub A B) Q n k = polyMul.go A Q n k - polyMul.go B Q n k := by
  induction k with
  | zero => simp [polyMul.go, polySub, Int.sub_mul]
  | succ m ih =>
    simp only [polyMul.go, polySub, ih, Int.sub_mul]
    omega

private lemma polyMul_sub_left (A B Q : IntPoly) :
    polyMul (polySub A B) Q = polySub (polyMul A Q) (polyMul B Q) := by
  funext n; exact polyMul_go_sub_left A B Q n n

private lemma polyMul_qSubOne_apply (Q : IntPoly) (n : Nat) :
    polyMul (polySub polyQ polyOne) Q n = (if 1 ≤ n then Q (n - 1) else 0) - Q n := by
  rw [polyMul_sub_left, polySub, polyMul_polyQ_apply, polyMul_one_left]

/-! ### Part 2: All dihedral Coxeter groups `I_2(m)`, `m ≥ 3` -/

private def dihedralRSeq : Nat → IntPoly
  | 0 => polyOne
  | 1 => polySub polyQ polyOne
  | 2 => polyMul (polySub polyQ polyOne) (polySub polyQ polyOne)
  | d + 3 => polyAdd (polyMul polyQ (dihedralRSeq (d + 1)))
                     (polyMul (polySub polyQ polyOne) (dihedralRSeq (d + 2)))

private noncomputable def dihedralR (m : Nat) (x w : DihedralElem m) : IntPoly :=
  open Classical in
  if x = w then polyOne
  else if x.len < w.len then dihedralRSeq (w.len - x.len)
  else polyZero

private noncomputable def dihedralP (m : Nat) (x w : DihedralElem m) : IntPoly :=
  open Classical in
  if dihedralBruhatLe x w then polyOne else polyZero

private lemma dihedralP_of_le {m : Nat} {x w : DihedralElem m} (h : dihedralBruhatLe x w) :
    dihedralP m x w = polyOne := by
  simp only [dihedralP, h, ite_true]

private def polyQPow (d : Nat) : IntPoly :=
  fun i => if i = d then 1 else 0

private lemma dihedralRSeq_pair (d : Nat) (hd : 1 ≤ d) :
    polyAdd (dihedralRSeq d) (dihedralRSeq (d + 1)) = polySub (polyQPow (d + 1)) (polyQPow d) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      funext i
      simp only [dihedralRSeq, polyAdd, polySub, polyMul_qSubOne_apply, polyQPow, polyQ, polyOne]
      cases i with
      | zero => simp
      | succ i1 =>
        cases i1 with
        | zero => simp
        | succ i2 =>
          cases i2 with
          | zero => simp
          | succ i3 => simp
    | succ k' =>
      have hih := ih (by omega)
      funext i
      have hrec : dihedralRSeq (k' + 3) =
          polyAdd (polyMul polyQ (dihedralRSeq (k' + 1)))
                  (polyMul (polySub polyQ polyOne) (dihedralRSeq (k' + 2))) := rfl
      rw [hrec]
      simp only [polyAdd, polySub, polyMul_polyQ_apply, polyMul_qSubOne_apply, polyQPow]
      cases i with
      | zero => simp [show k' + 1 + 1 = k' + 2 from rfl]; omega
      | succ i' =>
        have h1 : 1 ≤ i' + 1 := by omega
        simp only [h1, ite_true, Nat.add_sub_cancel]
        have heq := congrFun hih i'
        simp only [polyAdd, polySub, polyQPow] at heq
        have hsum : dihedralRSeq (k' + 2) (i' + 1) +
            (dihedralRSeq (k' + 1) i' + (dihedralRSeq (k' + 2) i' - dihedralRSeq (k' + 2) (i' + 1))) =
            dihedralRSeq (k' + 1) i' + dihedralRSeq (k' + 2) i' := by omega
        rw [hsum, heq]
        by_cases h1' : i' = k' + 2 <;> by_cases h2' : i' = k' + 1 <;> simp [h1', h2'] <;> omega

private lemma dihedralRSeq_sum (d : Nat) (hd : 1 ≤ d) :
    polyAdd
      (polyFinSum (d - 1) (fun j => polyAdd (dihedralRSeq (j + 1)) (dihedralRSeq (j + 1))))
      (dihedralRSeq d) =
    polySub (polyQPow d) polyOne := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      funext i
      simp only [Nat.sub_self, polyFinSum, polyZero, polyAdd, dihedralRSeq, polySub, polyQPow, polyQ, polyOne]
      cases i with
      | zero => simp
      | succ i1 =>
        cases i1 with
        | zero => simp
        | succ i2 => simp
    | succ k' =>
      have hih := ih (by omega)
      have hpair := dihedralRSeq_pair (k' + 1) (by omega)
      have hstep : (k' + 1 + 1) - 1 = (k' + 1 - 1) + 1 := by omega
      rw [hstep, polyFinSum]
      funext i
      have hi1 := congrFun hih i
      have hi2 := congrFun hpair i
      simp only [polyAdd, polySub, polyQPow] at hi1 hi2 ⊢
      have hk : k' + 1 - 1 + 1 = k' + 1 := by omega
      rw [hk]
      omega

private lemma dihedralMulGen_lt {m : Nat} (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool)
    (h : (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len = x.len - 1 ∧
    (1 ≤ (dihedralMulGen m hm x g).len → (dihedralMulGen m hm x g).side = !g) := by
  simp only [dihedralMulGen] at h ⊢
  by_cases h0 : x.len = 0
  · rw [dif_pos h0] at h; dsimp at h; omega
  · rw [dif_neg h0] at h ⊢
    by_cases hm' : x.len = m
    · rw [dif_pos hm'] at h ⊢; exact ⟨by rw [hm'], fun _ => rfl⟩
    · rw [dif_neg hm'] at h ⊢
      by_cases hsg : (x.side == g) = true
      · rw [if_pos hsg] at h ⊢
        by_cases h1 : x.len = 1
        · rw [dif_pos h1] at h ⊢; dsimp at h ⊢; exact ⟨by omega, fun hp => by omega⟩
        · rw [dif_neg h1] at h ⊢; exact ⟨rfl, fun _ => rfl⟩
      · rw [if_neg hsg] at h ⊢
        by_cases htop : x.len + 1 = m
        · rw [dif_pos htop] at h; dsimp at h; omega
        · rw [dif_neg htop] at h; dsimp at h; omega

private lemma dihedralMulGen_nlt {m : Nat} (hm : 3 ≤ m) (x : DihedralElem m) (g : Bool)
    (h : ¬ (dihedralMulGen m hm x g).len < x.len) :
    (dihedralMulGen m hm x g).len = x.len + 1 ∧
    ((dihedralMulGen m hm x g).len < m → (dihedralMulGen m hm x g).side = g) ∧
    (1 ≤ x.len → x.len < m → x.side = !g) := by
  have hle := x.len_le
  simp only [dihedralMulGen] at h ⊢
  by_cases h0 : x.len = 0
  · rw [dif_pos h0] at h ⊢; dsimp at h ⊢; exact ⟨by omega, fun _ => rfl, fun hp _ => by omega⟩
  · rw [dif_neg h0] at h ⊢
    by_cases hm' : x.len = m
    · rw [dif_pos hm'] at h; dsimp at h; omega
    · rw [dif_neg hm'] at h ⊢
      by_cases hsg : (x.side == g) = true
      · rw [if_pos hsg] at h
        by_cases h1 : x.len = 1
        · rw [dif_pos h1] at h; dsimp at h; omega
        · rw [dif_neg h1] at h; dsimp at h; omega
      · rw [if_neg hsg] at h ⊢
        have hxs : x.side = !g := by cases hx : x.side <;> cases g <;> simp_all
        by_cases htop : x.len + 1 = m
        · rw [dif_pos htop] at h ⊢; dsimp at h ⊢; exact ⟨by omega, fun hlt => by omega, fun _ _ => hxs⟩
        · rw [dif_neg htop] at h ⊢; exact ⟨rfl, fun _ => rfl, fun _ _ => hxs⟩
private theorem part2 :
    ∀ (m : Nat) (hm : 3 ≤ m),
      ∃ (R P : DihedralElem m → DihedralElem m → IntPoly),
        (∀ x w, ¬ dihedralBruhatLe x w → R x w = polyZero) ∧
        (∀ w, R w w = polyOne) ∧
        (∀ x w g, dihedralBruhatLe x w → x ≠ w →
          (dihedralMulGen m hm w g).len < w.len →
          if (dihedralMulGen m hm x g).len < x.len then
            R x w = R (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)
          else
            R x w = polyAdd
              (polyMul polyQ (R (dihedralMulGen m hm x g) (dihedralMulGen m hm w g)))
              (polyMul (polySub polyQ polyOne) (R x (dihedralMulGen m hm w g)))) ∧
        (∀ w, P w w = polyOne) ∧
        (∀ x w, dihedralBruhatLe x w → x ≠ w →
          polyDegLe (P x w) ((w.len - x.len - 1) / 2) ∧
          polySub (polyRev (w.len - x.len) (P x w)) (P x w) =
            dihedralIntervalSum m x w (fun z => polyMul (R x z) (P z w))) ∧
        (∀ x w, dihedralBruhatLe x w → P x w = polyOne ∧ polyNonneg (P x w)) ∧
        (∀ x y w, dihedralBruhatLe x y → dihedralBruhatLe y w →
          polyCoeffLe (P y w) (P x w)) := by
  intro m hm
  refine ⟨dihedralR m, dihedralP m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x w hnot
    simp only [dihedralBruhatLe, not_or] at hnot
    simp only [dihedralR, hnot.1, hnot.2, ite_false]
  · intro w
    simp [dihedralR]
  · intro x w g hle hne hwg
    have hlt : x.len < w.len := hle.resolve_left hne
    obtain ⟨hwg_len, hwg_side⟩ := dihedralMulGen_lt hm w g hwg
    by_cases hxg : (dihedralMulGen m hm x g).len < x.len
    · simp only [hxg, ite_true]
      obtain ⟨hxg_len, _⟩ := dihedralMulGen_lt hm x g hxg
      have hxpos : 1 ≤ x.len := by omega
      have hlt' : (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
      have hne' : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := fun h => by
        rw [h] at hlt'; exact Nat.lt_irrefl _ hlt'
      simp only [dihedralR, hne, hlt, hne', hlt', ite_false, ite_true]
      congr 1; omega
    · simp only [hxg, ite_false]
      obtain ⟨hxg_len, hxg_side, hx_side⟩ := dihedralMulGen_nlt hm x g hxg
      have hd : 1 ≤ w.len - x.len := by omega
      rcases Nat.lt_trichotomy (w.len - x.len) 2 with hd1 | hd2 | hd3
      · -- d = 1
        have hdeq : w.len - x.len = 1 := by omega
        have hlt1 : ¬ (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
        have hne1 : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := fun h => by
          have := congrArg DihedralElem.len h; omega
        have hxe : x = dihedralMulGen m hm w g := by
          have hlen_eq : x.len = (dihedralMulGen m hm w g).len := by omega
          have hside_eq : x.side = (dihedralMulGen m hm w g).side := by
            by_cases h0 : x.len = 0
            · rw [x.side_zero h0, (dihedralMulGen m hm w g).side_zero (by omega)]
            · have hpos : 1 ≤ (dihedralMulGen m hm w g).len := by omega
              rw [hx_side (by omega) (by have := w.len_le; omega), hwg_side hpos]
          have hext : ∀ {a b : DihedralElem m}, a.len = b.len → a.side = b.side → a = b := by
            intro a b h1 h2; cases a; cases b; dsimp at h1 h2; subst h1; subst h2; rfl
          exact hext hlen_eq hside_eq
        have hR1 : dihedralR m x w = dihedralRSeq 1 := by
          simp only [dihedralR, hne, hlt, ite_false, ite_true, hdeq]
        have hR2 : dihedralR m (dihedralMulGen m hm x g) (dihedralMulGen m hm w g) = polyZero := by
          simp only [dihedralR, hne1, hlt1, ite_false]
        have hR3 : dihedralR m x (dihedralMulGen m hm w g) = polyOne := by
          rw [hxe]; simp [dihedralR]
        rw [hR1, hR2, hR3, polyMul_polyQ_zero, polyMul_one_right]
        funext i; simp [polyAdd, polyZero, dihedralRSeq]
      · -- d = 2
        have hlt1 : ¬ (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
        have hne1 : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := by
          intro h
          have h1 := hxg_side (by have := w.len_le; omega)
          have h2 := hwg_side (by omega)
          rw [h] at h1
          rw [h1] at h2
          cases g <;> simp at h2
        have hlt2 : x.len < (dihedralMulGen m hm w g).len := by omega
        have hne2 : x ≠ dihedralMulGen m hm w g := fun h => by
          rw [h] at hlt2; exact Nat.lt_irrefl _ hlt2
        simp only [dihedralR, hne, hlt, hne1, hlt1, hne2, hlt2, ite_false, ite_true, hd2]
        rw [polyMul_polyQ_zero]
        have hdiff : (dihedralMulGen m hm w g).len - x.len = 1 := by omega
        rw [hdiff]
        funext i; simp [polyAdd, polyZero, dihedralRSeq]
      · -- d ≥ 3
        have hlt1 : (dihedralMulGen m hm x g).len < (dihedralMulGen m hm w g).len := by omega
        have hne1 : dihedralMulGen m hm x g ≠ dihedralMulGen m hm w g := fun h => by
          rw [h] at hlt1; exact Nat.lt_irrefl _ hlt1
        have hlt2 : x.len < (dihedralMulGen m hm w g).len := by omega
        have hne2 : x ≠ dihedralMulGen m hm w g := fun h => by
          rw [h] at hlt2; exact Nat.lt_irrefl _ hlt2
        simp only [dihedralR, hne, hlt, hne1, hlt1, hne2, hlt2, ite_false, ite_true]
        have hd3' : ∃ k, w.len - x.len = k + 3 := ⟨w.len - x.len - 3, by omega⟩
        rcases hd3' with ⟨k, hk⟩
        have hd1' : (dihedralMulGen m hm w g).len - (dihedralMulGen m hm x g).len = k + 1 := by omega
        have hd2' : (dihedralMulGen m hm w g).len - x.len = k + 2 := by omega
        rw [hk, hd1', hd2']
        rfl
  · intro w; simp [dihedralP, dihedralBruhatLe]
  · intro x w hle hne
    have hlt : x.len < w.len := hle.resolve_left hne
    refine ⟨?_, ?_⟩
    · simp only [dihedralP, hle, ite_true]
      intro i hi
      simp only [polyOne]
      have : (i == 0) = false := by cases i <;> simp_all
      simp [this]
    · simp only [dihedralP_of_le hle, dihedralIntervalSum, hlt, dif_pos]
      have hLHS : polySub (polyRev (w.len - x.len) polyOne) polyOne =
          polySub (polyQPow (w.len - x.len)) polyOne := by
        funext i
        simp only [polySub, polyRev, polyQPow, polyOne]
        by_cases h1 : i = w.len - x.len
        · subst h1; simp
        · by_cases h2 : i ≤ w.len - x.len
          · have hne0 : (w.len - x.len - i == 0) = false := by
              have : w.len - x.len - i ≠ 0 := by omega
              cases h : w.len - x.len - i <;> simp_all
            simp [h1, h2, hne0]
          · simp [h1, h2]
      rw [hLHS, ← dihedralRSeq_sum (w.len - x.len) (by omega)]
      congr 1
      · have hfin : ∀ n : Nat, n ≤ w.len - x.len - 1 →
            polyFinSum n (fun j =>
              if hk : x.len + 1 + j < m then
                polyAdd
                  (polyMul (dihedralR m x ⟨x.len + 1 + j, false, by omega, fun h => by omega, fun h => by omega⟩)
                    (dihedralP m ⟨x.len + 1 + j, false, by omega, fun h => by omega, fun h => by omega⟩ w))
                  (polyMul (dihedralR m x ⟨x.len + 1 + j, true, by omega, fun h => by omega, fun h => by omega⟩)
                    (dihedralP m ⟨x.len + 1 + j, true, by omega, fun h => by omega, fun h => by omega⟩ w))
              else polyZero) =
            polyFinSum n (fun j => polyAdd (dihedralRSeq (j + 1)) (dihedralRSeq (j + 1))) := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n' ih =>
            simp only [polyFinSum]
            rw [ih (by omega)]
            congr 1
            have hk : x.len + 1 + n' < m := by have := w.len_le; omega
            simp only [hk, dif_pos]
            have hle1 : dihedralBruhatLe ⟨x.len + 1 + n', false, by omega, fun h => by omega, fun h => by omega⟩ w :=
              Or.inr (by dsimp; omega)
            have hle2 : dihedralBruhatLe ⟨x.len + 1 + n', true, by omega, fun h => by omega, fun h => by omega⟩ w :=
              Or.inr (by dsimp; omega)
            have hne1 : x ≠ ⟨x.len + 1 + n', false, by omega, fun h => by omega, fun h => by omega⟩ := fun h => by
              have := congrArg DihedralElem.len h; dsimp at this; omega
            have hne2 : x ≠ ⟨x.len + 1 + n', true, by omega, fun h => by omega, fun h => by omega⟩ := fun h => by
              have := congrArg DihedralElem.len h; dsimp at this; omega
            have hlt1 : x.len < x.len + 1 + n' := by omega
            rw [dihedralP_of_le hle1, dihedralP_of_le hle2, polyMul_one_right, polyMul_one_right]
            simp only [dihedralR, hne1, hne2, hlt1, ite_false, ite_true]
            have hdiff : x.len + 1 + n' - x.len = n' + 1 := by omega
            rw [hdiff]
        exact (hfin (w.len - x.len - 1) (Nat.le_refl _)).symm
      · have hww : dihedralBruhatLe w w := Or.inl rfl
        rw [dihedralP_of_le hww, polyMul_one_right]
        simp only [dihedralR, hne, hlt, ite_false, ite_true]
  · intro x w hle
    refine ⟨dihedralP_of_le hle, fun i => ?_⟩
    rw [dihedralP_of_le hle]
    simp only [polyOne]
    by_cases h : (i == 0) = true <;> simp [h]
  · intro x y w hxy hyw
    have hxw : dihedralBruhatLe x w := by
      rcases hxy with rfl | h1
      · exact hyw
      · rcases hyw with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (Nat.lt_trans h1 h2)
    simp only [dihedralP, hyw, hxw, ite_true]
    intro i; exact Int.le_refl _

/-! ### Part 3: Exact `S_4 = A_3` Kazhdan-Lusztig polynomials -/

private def s4RightMul (u : Fin 24) (k : Fin 3) : Fin 24 :=
  match u.val, k.val with
  | 0, 0 => ⟨6, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, _ => ⟨1, by decide⟩
  | 1, 0 => ⟨7, by decide⟩ | 1, 1 => ⟨4, by decide⟩ | 1, _ => ⟨0, by decide⟩
  | 2, 0 => ⟨12, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, _ => ⟨3, by decide⟩
  | 3, 0 => ⟨13, by decide⟩ | 3, 1 => ⟨5, by decide⟩ | 3, _ => ⟨2, by decide⟩
  | 4, 0 => ⟨18, by decide⟩ | 4, 1 => ⟨1, by decide⟩ | 4, _ => ⟨5, by decide⟩
  | 5, 0 => ⟨19, by decide⟩ | 5, 1 => ⟨3, by decide⟩ | 5, _ => ⟨4, by decide⟩
  | 6, 0 => ⟨0, by decide⟩ | 6, 1 => ⟨8, by decide⟩ | 6, _ => ⟨7, by decide⟩
  | 7, 0 => ⟨1, by decide⟩ | 7, 1 => ⟨10, by decide⟩ | 7, _ => ⟨6, by decide⟩
  | 8, 0 => ⟨14, by decide⟩ | 8, 1 => ⟨6, by decide⟩ | 8, _ => ⟨9, by decide⟩
  | 9, 0 => ⟨15, by decide⟩ | 9, 1 => ⟨11, by decide⟩ | 9, _ => ⟨8, by decide⟩
  | 10, 0 => ⟨20, by decide⟩ | 10, 1 => ⟨7, by decide⟩ | 10, _ => ⟨11, by decide⟩
  | 11, 0 => ⟨21, by decide⟩ | 11, 1 => ⟨9, by decide⟩ | 11, _ => ⟨10, by decide⟩
  | 12, 0 => ⟨2, by decide⟩ | 12, 1 => ⟨14, by decide⟩ | 12, _ => ⟨13, by decide⟩
  | 13, 0 => ⟨3, by decide⟩ | 13, 1 => ⟨16, by decide⟩ | 13, _ => ⟨12, by decide⟩
  | 14, 0 => ⟨8, by decide⟩ | 14, 1 => ⟨12, by decide⟩ | 14, _ => ⟨15, by decide⟩
  | 15, 0 => ⟨9, by decide⟩ | 15, 1 => ⟨17, by decide⟩ | 15, _ => ⟨14, by decide⟩
  | 16, 0 => ⟨22, by decide⟩ | 16, 1 => ⟨13, by decide⟩ | 16, _ => ⟨17, by decide⟩
  | 17, 0 => ⟨23, by decide⟩ | 17, 1 => ⟨15, by decide⟩ | 17, _ => ⟨16, by decide⟩
  | 18, 0 => ⟨4, by decide⟩ | 18, 1 => ⟨20, by decide⟩ | 18, _ => ⟨19, by decide⟩
  | 19, 0 => ⟨5, by decide⟩ | 19, 1 => ⟨22, by decide⟩ | 19, _ => ⟨18, by decide⟩
  | 20, 0 => ⟨10, by decide⟩ | 20, 1 => ⟨18, by decide⟩ | 20, _ => ⟨21, by decide⟩
  | 21, 0 => ⟨11, by decide⟩ | 21, 1 => ⟨23, by decide⟩ | 21, _ => ⟨20, by decide⟩
  | 22, 0 => ⟨16, by decide⟩ | 22, 1 => ⟨19, by decide⟩ | 22, _ => ⟨23, by decide⟩
  | _, 0 => ⟨17, by decide⟩ | _, 1 => ⟨21, by decide⟩ | _, _ => ⟨22, by decide⟩

private def s4FirstDescent (w : Fin 24) : Fin 3 :=
  if s4Len (s4RightMul w ⟨0, by decide⟩) < s4Len w then ⟨0, by decide⟩
  else if s4Len (s4RightMul w ⟨1, by decide⟩) < s4Len w then ⟨1, by decide⟩
  else ⟨2, by decide⟩

private def s4RGo : Nat → Fin 24 → Fin 24 → List Int
  | 0, x, w => if x == w then [1, 0, 0, 0, 0, 0, 0] else [0, 0, 0, 0, 0, 0, 0]
  | fuel + 1, x, w =>
    if s4BruhatLe x w == false then [0, 0, 0, 0, 0, 0, 0]
    else if x == w then [1, 0, 0, 0, 0, 0, 0]
    else
      let k := s4FirstDescent w
      let xs := s4RightMul x k
      let ws := s4RightMul w k
      if s4Len xs < s4Len x then
        s4RGo fuel xs ws
      else
        let r1 := s4RGo fuel xs ws
        let r2 := s4RGo fuel x ws
        -- q * r1 + (q - 1) * r2 on length-7 lists
        let get (l : List Int) (i : Nat) : Int := l.getD i 0
        (List.range 7).map (fun i =>
          (if 1 ≤ i then get r1 (i - 1) else 0) +
          ((if 1 ≤ i then get r2 (i - 1) else 0) - get r2 i))

private def s4R (x w : Fin 24) : IntPoly :=
  let l := s4RGo (s4Len w) x w
  fun i => l.getD i 0

private def s4P (x w : Fin 24) : IntPoly :=
  if s4BruhatLe x w = true then
    if (w.val = 16 ∧ s4BruhatLe x ⟨2, by decide⟩ = true) ∨
       (w.val = 21 ∧ s4BruhatLe x ⟨7, by decide⟩ = true) then
      polyAdd polyOne polyQ
    else
      polyOne
  else
    polyZero

private lemma s4R_degLe (x w : Fin 24) : polyDegLe (s4R x w) 6 := by
  intro i hi
  simp only [s4R]
  have hlen : (s4RGo (s4Len w) x w).length = 7 := by
    generalize s4Len w = fuel
    induction fuel generalizing x w with
    | zero =>
      simp only [s4RGo]
      by_cases h : (x == w) = true <;> simp [h]
    | succ f ih =>
      simp only [s4RGo]
      by_cases h1 : (s4BruhatLe x w == false) = true
      · simp [h1]
      · simp only [h1]
        by_cases h2 : (x == w) = true
        · simp [h2]
        · simp only [h2]
          by_cases h3 : s4Len (s4RightMul x (s4FirstDescent w)) < s4Len x
          · simp only [h3, ite_true]; exact ih _ _
          · simp [h3]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (s4RGo (s4Len w) x w).length ≤ i), Option.getD_none]

private lemma s4P_degLe1 (x w : Fin 24) : polyDegLe (s4P x w) 1 := by
  intro i hi
  simp only [s4P]
  by_cases h1 : s4BruhatLe x w = true
  · simp only [h1, ite_true]
    by_cases h2 : (w.val = 16 ∧ s4BruhatLe x ⟨2, by decide⟩ = true) ∨
        (w.val = 21 ∧ s4BruhatLe x ⟨7, by decide⟩ = true)
    · simp only [h2, ite_true, polyAdd, polyOne, polyQ]
      have h0 : (i == 0) = false := by cases i <;> simp_all
      have h1' : (i == 1) = false := by cases i with | zero => omega | succ k => cases k <;> simp_all
      simp [h0, h1']
    · simp only [h2, ite_false, polyOne]
      have h0 : (i == 0) = false := by cases i <;> simp_all
      simp [h0]
  · simp [h1, polyZero]

private lemma polyMul_degLe (P Q : IntPoly) (a b : Nat) (hP : polyDegLe P a) (hQ : polyDegLe Q b) :
    polyDegLe (polyMul P Q) (a + b) := by
  intro n hn
  have hgo : ∀ k, polyMul.go P Q n k = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [polyMul.go]
      rw [hQ n (by omega), Int.mul_zero]
    | succ m ih =>
      simp only [polyMul.go, ih, Int.zero_add]
      by_cases hm : a < m + 1
      · rw [hP (m + 1) hm, Int.zero_mul]
      · rw [hQ (n - (m + 1)) (by omega), Int.mul_zero]
  exact hgo n

private lemma polyFinSum_degLe (m : Nat) (f : Nat → IntPoly) (d : Nat)
    (hf : ∀ k, k < m → polyDegLe (f k) d) : polyDegLe (polyFinSum m f) d := by
  induction m with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    simp only [polyFinSum, polyAdd]
    rw [ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hi, hf k (Nat.lt_succ_self k) i hi]
    rfl

private lemma poly_eq_of_degLe (P Q : IntPoly) (d : Nat)
    (hP : polyDegLe P d) (hQ : polyDegLe Q d)
    (h : (List.range (d + 1)).all (fun i => decide (P i = Q i)) = true) : P = Q := by
  funext i
  by_cases hi : i < d + 1
  · rw [List.all_eq_true] at h
    exact of_decide_eq_true (h i (List.mem_range.mpr hi))
  · rw [hP i (by omega), hQ i (by omega)]

private lemma s4IsRightMul_unique (u v : Fin 24) (k : Fin 3) (h : s4IsRightMul u v k) :
    v = s4RightMul u k := by
  have hall : (List.finRange 24).all (fun u => (List.finRange 3).all (fun k =>
      (List.finRange 24).all (fun v =>
        !(match k.val with
          | 0 => s4Entry v 0 == s4Entry u 1 && s4Entry v 1 == s4Entry u 0 &&
                 s4Entry v 2 == s4Entry u 2 && s4Entry v 3 == s4Entry u 3
          | 1 => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 2 &&
                 s4Entry v 2 == s4Entry u 1 && s4Entry v 3 == s4Entry u 3
          | _ => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 1 &&
                 s4Entry v 2 == s4Entry u 3 && s4Entry v 3 == s4Entry u 2) ||
        (v == s4RightMul u k)))) = true := rfl
  rw [List.all_eq_true] at hall
  have hu := hall u (List.mem_finRange u)
  rw [List.all_eq_true] at hu
  have hk := hu k (List.mem_finRange k)
  rw [List.all_eq_true] at hk
  have hv := hk v (List.mem_finRange v)
  have hcond : (match k.val with
      | 0 => s4Entry v 0 == s4Entry u 1 && s4Entry v 1 == s4Entry u 0 &&
             s4Entry v 2 == s4Entry u 2 && s4Entry v 3 == s4Entry u 3
      | 1 => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 2 &&
             s4Entry v 2 == s4Entry u 1 && s4Entry v 3 == s4Entry u 3
      | _ => s4Entry v 0 == s4Entry u 0 && s4Entry v 1 == s4Entry u 1 &&
             s4Entry v 2 == s4Entry u 3 && s4Entry v 3 == s4Entry u 2) = true := by
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [s4IsRightMul] at h; simp [h]
    | 1 => simp [s4IsRightMul] at h; simp [h]
    | 2 => simp [s4IsRightMul] at h; simp [h]
  rw [hcond] at hv
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hv
  exact hv

set_option maxHeartbeats 2000000 in
private theorem part3 :
    ∃ (R P : Fin 24 → Fin 24 → IntPoly),
      (∀ x w, s4BruhatLe x w = false → R x w = polyZero) ∧
      (∀ w, R w w = polyOne) ∧
      (∀ x w k xs ws, s4BruhatLe x w = true → x ≠ w →
        s4IsRightMul x xs k → s4IsRightMul w ws k → s4Len ws < s4Len w →
        if s4Len xs < s4Len x then
          R x w = R xs ws
        else
          R x w = polyAdd
            (polyMul polyQ (R xs ws))
            (polyMul (polySub polyQ polyOne) (R x ws))) ∧
      (∀ w, P w w = polyOne) ∧
      (∀ x w, s4BruhatLe x w = true → x ≠ w →
        polyDegLe (P x w) ((s4Len w - s4Len x - 1) / 2) ∧
        polySub (polyRev (s4Len w - s4Len x) (P x w)) (P x w) =
          s4IntervalSum x w (fun z => polyMul (R x z) (P z w))) ∧
      (∀ x w, s4BruhatLe x w = true → polyNonneg (P x w)) ∧
      (∀ x y w, s4BruhatLe x y = true → s4BruhatLe y w = true →
        polyCoeffLe (P y w) (P x w)) ∧
      P ⟨2, by omega⟩ ⟨16, by omega⟩ = polyAdd polyOne polyQ ∧
      P ⟨7, by omega⟩ ⟨21, by omega⟩ = polyAdd polyOne polyQ ∧
      P ⟨16, by omega⟩ ⟨16, by omega⟩ = polyOne := by
  refine ⟨s4R, s4P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- R x w = 0 when ¬ x ≤ w
    have hall : (List.finRange 24).all (fun x => (List.finRange 24).all (fun w =>
        s4BruhatLe x w || (List.range 7).all (fun i => decide (s4R x w i = 0)))) = true := rfl
    intro x w hfalse
    apply poly_eq_of_degLe (s4R x w) polyZero 6 (s4R_degLe x w) (fun _ _ => rfl)
    rw [List.all_eq_true] at hall
    have hx := hall x (List.mem_finRange x)
    rw [List.all_eq_true] at hx
    have hw := hx w (List.mem_finRange w)
    rw [hfalse, Bool.false_or] at hw
    exact hw
  · -- R w w = polyOne
    have hall : (List.finRange 24).all (fun w =>
        (List.range 7).all (fun i => decide (s4R w w i = polyOne i))) = true := rfl
    intro w
    apply poly_eq_of_degLe (s4R w w) polyOne 6 (s4R_degLe w w)
      (fun i hi => by simp only [polyOne]; cases i <;> simp_all)
    rw [List.all_eq_true] at hall
    exact hall w (List.mem_finRange w)
  · -- R recurrence
    have hall : (List.finRange 24).all (fun x => (List.finRange 24).all (fun w =>
      (List.finRange 3).all (fun k =>
        let xs := s4RightMul x k
        let ws := s4RightMul w k
        if s4BruhatLe x w && !(x == w) && decide (s4Len ws < s4Len w) then
          if decide (s4Len xs < s4Len x) then
            (List.range 8).all (fun i => decide (s4R x w i = s4R xs ws i))
          else
            (List.range 8).all (fun i => decide (s4R x w i =
              polyAdd (polyMul polyQ (s4R xs ws)) (polyMul (polySub polyQ polyOne) (s4R x ws)) i))
        else true))) = true := rfl
    intro x w k xs ws hle hne hxs hws hlen
    have hxs_eq := s4IsRightMul_unique x xs k hxs
    have hws_eq := s4IsRightMul_unique w ws k hws
    subst hxs_eq; subst hws_eq
    rw [List.all_eq_true] at hall
    have hx := hall x (List.mem_finRange x); rw [List.all_eq_true] at hx
    have hw := hx w (List.mem_finRange w); rw [List.all_eq_true] at hw
    have hk := hw k (List.mem_finRange k)
    have hcond : (s4BruhatLe x w && !(x == w) && decide (s4Len (s4RightMul w k) < s4Len w)) = true := by
      simp [hle, hne, hlen]
    dsimp only at hk
    simp only [hcond, ite_true] at hk
    by_cases hlt : s4Len (s4RightMul x k) < s4Len x
    · simp only [hlt, decide_true, ite_true] at hk ⊢
      apply poly_eq_of_degLe _ _ 7
        (fun i hi => s4R_degLe x w i (by omega))
        (fun i hi => s4R_degLe _ _ i (by omega)) hk
    · simp only [hlt, decide_false, ite_false] at hk ⊢
      apply poly_eq_of_degLe _ _ 7
        (fun i hi => s4R_degLe x w i (by omega))
        (fun i hi => by
          simp only [polyAdd, polyMul_polyQ_apply, polyMul_qSubOne_apply]
          have h1 : 1 ≤ i := by omega
          simp only [h1, ite_true]
          rw [s4R_degLe _ _ (i - 1) (by omega), s4R_degLe _ _ (i - 1) (by omega),
              s4R_degLe _ _ i (by omega)]
          rfl) hk
  · -- P w w = polyOne
    have hall : (List.finRange 24).all (fun w =>
        (List.range 2).all (fun i => decide (s4P w w i = polyOne i))) = true := rfl
    intro w
    apply poly_eq_of_degLe (s4P w w) polyOne 1 (s4P_degLe1 w w)
      (fun i hi => by simp only [polyOne]; cases i <;> simp_all)
    rw [List.all_eq_true] at hall
    exact hall w (List.mem_finRange w)
  · -- P degree bound + palindrome equation
    have hall_deg : (List.finRange 24).all (fun x => (List.finRange 24).all (fun w =>
        if s4BruhatLe x w && !(x == w) then
          (List.range 2).all (fun i =>
            if decide ((s4Len w - s4Len x - 1) / 2 < i) then decide (s4P x w i = 0) else true)
        else true)) = true := rfl
    have hall_pal : (List.finRange 24).all (fun x => (List.finRange 24).all (fun w =>
        if s4BruhatLe x w && !(x == w) then
          (List.range 8).all (fun i => decide (
            polySub (polyRev (s4Len w - s4Len x) (s4P x w)) (s4P x w) i =
            s4IntervalSum x w (fun z => polyMul (s4R x z) (s4P z w)) i))
        else true)) = true := rfl
    intro x w hle hne
    have hcond : (s4BruhatLe x w && !(x == w)) = true := by simp [hle, hne]
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hi2 : i < 2
      · rw [List.all_eq_true] at hall_deg
        have hx := hall_deg x (List.mem_finRange x); rw [List.all_eq_true] at hx
        have hw := hx w (List.mem_finRange w)
        simp only [hcond, ite_true, List.all_eq_true] at hw
        have hi' := hw i (List.mem_range.mpr hi2)
        simp only [hi, decide_true, ite_true] at hi'
        exact of_decide_eq_true hi'
      · exact s4P_degLe1 x w i (by omega)
    · rw [List.all_eq_true] at hall_pal
      have hx := hall_pal x (List.mem_finRange x); rw [List.all_eq_true] at hx
      have hw := hx w (List.mem_finRange w)
      simp only [hcond, ite_true] at hw
      have hlen_le : s4Len w - s4Len x ≤ 6 := by
        have : (List.finRange 24).all (fun u => decide (s4Len u ≤ 6)) = true := rfl
        rw [List.all_eq_true] at this
        have := of_decide_eq_true (this w (List.mem_finRange w))
        omega
      apply poly_eq_of_degLe _ _ 7
        (fun i hi => by
          simp only [polySub, polyRev]
          have hnot : ¬ i ≤ s4Len w - s4Len x := by omega
          rw [if_neg hnot, s4P_degLe1 x w i (by omega)]; rfl)
        (polyFinSum_degLe 24 _ 7 (fun n _ => by
          by_cases hn : n < 24
          · simp only [hn, dif_pos]
            by_cases hcond' : (⟨n, hn⟩ : Fin 24) ≠ x ∧ s4BruhatLe x ⟨n, hn⟩ = true ∧ s4BruhatLe ⟨n, hn⟩ w = true
            · rw [if_pos hcond']
              exact polyMul_degLe (s4R x _) (s4P _ w) 6 1 (s4R_degLe x _) (s4P_degLe1 _ w)
            · rw [if_neg hcond']; intro _ _; rfl
          · rw [dif_neg hn]; intro _ _; rfl))
        hw
  · -- Positivity
    intro x w hle i
    simp only [s4P, hle, ite_true]
    by_cases h2 : (w.val = 16 ∧ s4BruhatLe x ⟨2, by decide⟩ = true) ∨
        (w.val = 21 ∧ s4BruhatLe x ⟨7, by decide⟩ = true)
    · simp only [h2, ite_true, polyAdd, polyOne, polyQ]
      by_cases hi0 : (i == 0) = true <;> by_cases hi1 : (i == 1) = true <;> simp [hi0, hi1]
    · simp only [h2, ite_false, polyOne]
      by_cases hi0 : (i == 0) = true <;> simp [hi0]
  · -- Full coefficientwise monotonicity
    have hall_mono : (List.finRange 24).all (fun x => (List.finRange 24).all (fun y =>
      (List.finRange 24).all (fun w =>
        if s4BruhatLe x y && s4BruhatLe y w then
          (List.range 2).all (fun i => decide (s4P y w i ≤ s4P x w i))
        else true))) = true := rfl
    intro x y w hxy hyw i
    by_cases hi : i < 2
    · rw [List.all_eq_true] at hall_mono
      have hx := hall_mono x (List.mem_finRange x); rw [List.all_eq_true] at hx
      have hy := hx y (List.mem_finRange y); rw [List.all_eq_true] at hy
      have hw := hy w (List.mem_finRange w)
      simp only [hxy, hyw, Bool.and_self, ite_true, List.all_eq_true] at hw
      exact of_decide_eq_true (hw i (List.mem_range.mpr hi))
    · rw [s4P_degLe1 y w i (by omega), s4P_degLe1 x w i (by omega)]
      exact Int.le_refl 0
  · -- P ⟨2, _⟩ ⟨16, _⟩ = 1 + q
    have h1 : s4BruhatLe ⟨2, by omega⟩ ⟨16, by omega⟩ = true := rfl
    have h2 : s4BruhatLe ⟨2, by omega⟩ ⟨2, by decide⟩ = true := rfl
    simp only [s4P, h1, h2, ite_true, true_and, true_or]
  · -- P ⟨7, _⟩ ⟨21, _⟩ = 1 + q
    have h1 : s4BruhatLe ⟨7, by omega⟩ ⟨21, by omega⟩ = true := rfl
    have h2 : s4BruhatLe ⟨7, by omega⟩ ⟨7, by decide⟩ = true := rfl
    simp only [s4P, h1, h2, ite_true, true_and, or_true]
  · -- P ⟨16, _⟩ ⟨16, _⟩ = 1
    have h1 : s4BruhatLe ⟨16, by omega⟩ ⟨16, by omega⟩ = true := rfl
    have h2 : s4BruhatLe ⟨16, by omega⟩ ⟨2, by decide⟩ = false := rfl
    simp only [s4P, h1, h2, ite_true]
    rw [if_neg (by decide)]

end OMA.S_mo_341990

theorem OMA.solution : type_of% @OMA.S_mo_341990.main :=
  ⟨OMA.S_mo_341990.part1a, OMA.S_mo_341990.part1b, OMA.S_mo_341990.part2, OMA.S_mo_341990.part3⟩
