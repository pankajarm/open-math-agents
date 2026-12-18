import OMAStatements.S_mo_167906

open OMA.S_mo_167906

namespace OMA.P_mo_167906

/-! ### Part 1: Determinism and still-life persistence -/

lemma golIter_add (m n : Nat) (C : Config) :
    golIter (m + n) C = golIter m (golIter n C) := by
  induction m with
  | zero => simp [golIter]
  | succ m ih => simp [Nat.succ_add, golIter, ih]

lemma golIter_stillLife {C : Config} (hC : IsStillLife C) (n : Nat) :
    golIter n C = C := by
  induction n with
  | zero => rfl
  | succ n ih => simp [golIter, ih]; exact hC

theorem part1_det (C : Config) (m k : Nat) (D₁ D₂ : Config)
    (h₁ : HasStage C m k D₁) (h₂ : HasStage C m k D₂) : D₁ = D₂ := by
  induction h₁ generalizing D₂ with
  | zero =>
    cases h₂
    rfl
  | succ h ih =>
    cases h₂ with
    | succ h₂' => exact congrArg golStep (ih _ h₂')
  | limit h hlim ih =>
    cases h₂ with
    | limit h₂' hlim₂ =>
      have hD := ih _ h₂'
      subst hD
      funext x y
      exact Bool.eq_iff_iff.mpr ((hlim x y).trans (hlim₂ x y).symm)

theorem part1_stillLife (C : Config) (hC : IsStillLife C) (m k : Nat) :
    HasStage C m k C := by
  have hzero : ∀ n : Nat, HasStage C n 0 C := by
    intro n
    induction n with
    | zero => exact HasStage.zero
    | succ n ih =>
      refine HasStage.limit ih ?_
      intro x y
      constructor
      · intro hxy N
        exact ⟨N, Nat.le_refl N, by rw [golIter_stillLife hC N]; exact hxy⟩
      · intro hlim
        rcases hlim 0 with ⟨t, _, ht⟩
        rwa [golIter_stillLife hC t] at ht
  induction k with
  | zero => exact hzero m
  | succ k ih =>
    have := HasStage.succ ih
    rwa [hC] at this

/-! ### Part 2: Finite propagation speed c = 1 -/

theorem part2_bounded (R : Nat) (C : Config) (hC : BoundedBy R C) :
    BoundedBy (R + 1) (golStep C) := by
  intro x y hxy
  have h1 : C (x - 1) (y - 1) = false := hC _ _ (by omega)
  have h2 : C x (y - 1) = false := hC _ _ (by omega)
  have h3 : C (x + 1) (y - 1) = false := hC _ _ (by omega)
  have h4 : C (x - 1) y = false := hC _ _ (by omega)
  have h5 : C (x + 1) y = false := hC _ _ (by omega)
  have h6 : C (x - 1) (y + 1) = false := hC _ _ (by omega)
  have h7 : C x (y + 1) = false := hC _ _ (by omega)
  have h8 : C (x + 1) (y + 1) = false := hC _ _ (by omega)
  have hc : neighborCount C x y = 0 := by
    unfold neighborCount
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  unfold golStep
  rw [hc]
  simp

/-! ### Part 3: Exact limsup characterization for eventually periodic orbits -/

lemma golIter_periodic (C : Config) (t₀ p : Nat) (hper : golIter (t₀ + p) C = golIter t₀ C) :
    ∀ q r : Nat, golIter (t₀ + q * p + r) C = golIter (t₀ + r) C := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : t₀ + (q + 1) * p + r = r + (t₀ + q * p + p) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : t₀ + q * p + p = q * p + (t₀ + p) := by omega
    rw [h1, golIter_add, h2, golIter_add, hper, ← golIter_add, ← golIter_add]
    have h4 : r + q * p + t₀ = t₀ + q * p + r := by omega
    rw [h4, ih]

theorem part3_limsup (C : Config) (t₀ p : Nat) (hp : 1 ≤ p)
    (hper : golIter (t₀ + p) C = golIter t₀ C) (x y : Int) :
    LimSupAlive C x y ↔ ∃ r : Nat, r < p ∧ golIter (t₀ + r) C x y = true := by
  constructor
  · intro hlim
    rcases hlim t₀ with ⟨t, ht, htrue⟩
    have hd : t - t₀ = (t - t₀) / p * p + (t - t₀) % p := by
      have := Nat.div_add_mod (t - t₀) p
      rw [Nat.mul_comm] at this
      omega
    refine ⟨(t - t₀) % p, Nat.mod_lt _ (by omega), ?_⟩
    have heq : t = t₀ + (t - t₀) / p * p + (t - t₀) % p := by omega
    rw [heq, golIter_periodic C t₀ p hper] at htrue
    exact htrue
  · rintro ⟨r, hr, htrue⟩ N
    refine ⟨t₀ + N * p + r, ?_, ?_⟩
    · have : N ≤ N * p := Nat.le_mul_of_pos_right N (by omega)
      omega
    · rw [golIter_periodic C t₀ p hper]
      exact htrue

/-! ### Part 4: Limit-stage strict expansion over a non-still-life periodic cycle -/

theorem part4_expansion (C E : Config) (p : Nat) (hp : 1 ≤ p)
    (hper : golIter p C = C) (hnot : ¬ IsStillLife C)
    (hE : ∀ x y : Int, E x y = true ↔ LimSupAlive C x y) :
    (∀ r : Nat, ∀ x y : Int, golIter r C x y = true → E x y = true) ∧
    (∃ r : Nat, r < p ∧ ∃ x y : Int, golIter r C x y = false ∧ E x y = true) := by
  have hper0 : golIter (0 + p) C = golIter 0 C := by simpa [golIter] using hper
  have hlim_iff : ∀ x y : Int, E x y = true ↔ ∃ r : Nat, r < p ∧ golIter r C x y = true := by
    intro x y
    rw [hE x y, part3_limsup C 0 p hp hper0 x y]
    simp
  constructor
  · intro r x y hr
    rw [hlim_iff]
    refine ⟨r % p, Nat.mod_lt r (by omega), ?_⟩
    have hdiv : r = 0 + (r / p) * p + r % p := by
      have := Nat.div_add_mod r p
      rw [Nat.mul_comm] at this
      omega
    rw [hdiv, golIter_periodic C 0 p hper0] at hr
    simpa using hr
  · refine Classical.byContradiction fun hall => ?_
    apply hnot
    -- If no phase has a false cell that is true in E, then every phase equals E, so golStep C = C!
    have heqE : ∀ r : Nat, r < p → golIter r C = E := by
      intro r hr
      funext x y
      cases hExy : E x y
      · cases hRxy : golIter r C x y
        · rfl
        · have htrue : E x y = true := (hlim_iff x y).mpr ⟨r, hr, hRxy⟩
          rw [hExy] at htrue; cases htrue
      · cases hRxy : golIter r C x y
        · exfalso; exact hall ⟨r, hr, x, y, hRxy, hExy⟩
        · rfl
    have h0 : C = E := heqE 0 (by omega)
    by_cases hp1 : p = 1
    · subst hp1
      exact hper
    · have h1 : golStep C = E := heqE 1 (by omega)
      exact h1.trans h0.symm

/-! ### Part 5: Exact transfinite stabilization at ω · 5 + 25 for the blinker -/

/-- Bitwise parallel 1-bit full adder: `(sum, carry)`. -/
def fullAdd (a b c : Nat) : Nat × Nat :=
  (a ^^^ b ^^^ c, (a &&& b) ||| (c &&& (a ^^^ b)))

/-- Bitwise parallel 1-bit half adder: `(sum, carry)`. -/
def halfAdd (a b : Nat) : Nat × Nat :=
  (a ^^^ b, a &&& b)

/-- Bitwise parallel Game of Life step for one row `cur` given `prev` (above) and `next` (below),
masked to 37 bits (`0..36`). -/
def stepRow (prev cur next : Nat) : Nat :=
  let a0 := prev <<< 1
  let a1 := prev
  let a2 := prev >>> 1
  let a3 := cur <<< 1
  let a4 := cur >>> 1
  let a5 := next <<< 1
  let a6 := next
  let a7 := next >>> 1
  let (s1, c1) := fullAdd a0 a1 a2
  let (s2, c2) := fullAdd a3 a4 a5
  let (s3, c3) := halfAdd a6 a7
  let (b0, k0) := fullAdd s1 s2 s3
  let (t1, d1) := fullAdd c1 c2 c3
  let (b1, d2) := halfAdd t1 k0
  let b2 := d1 ^^^ d2
  let b3 := d1 &&& d2
  -- Alive iff count = 3 (b0=1, b1=1, b2=0, b3=0) or (cur=1 and count = 2 (b0=0, b1=1, b2=0, b3=0))
  let mask : Nat := (1 <<< 37) - 1
  let not_b2 := mask ^^^ (b2 &&& mask)
  let not_b3 := mask ^^^ (b3 &&& mask)
  let not_b0 := mask ^^^ (b0 &&& mask)
  let c3_mask := b0 &&& b1 &&& not_b2 &&& not_b3
  let c2_mask := not_b0 &&& b1 &&& not_b2 &&& not_b3
  (c3_mask ||| (cur &&& c2_mask)) &&& mask

/-- Bit-level correctness of `stepRow` for any bit index `i < 37`. -/
lemma testBit_stepRow_bool (b0 b1 b2 b3 b4 b5 b6 b7 c : Bool) :
    let s1 := xor (xor b0 b1) b2
    let c1 := (b0 && b1) || (b2 && xor b0 b1)
    let s2 := xor (xor b3 b4) b5
    let c2 := (b3 && b4) || (b5 && xor b3 b4)
    let s3 := xor b6 b7
    let c3 := b6 && b7
    let bit0 := xor (xor s1 s2) s3
    let k0 := (s1 && s2) || (s3 && xor s1 s2)
    let t1 := xor (xor c1 c2) c3
    let d1 := (c1 && c2) || (c3 && xor c1 c2)
    let bit1 := xor t1 k0
    let d2 := t1 && k0
    let bit2 := xor d1 d2
    let bit3 := d1 && d2
    let cnt :=
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) + (if b7 then 1 else 0)
    ((bit0 && bit1 && !bit2 && !bit3) || (c && (!bit0 && bit1 && !bit2 && !bit3))) =
      (cnt == 3 || (c && cnt == 2)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases c <;> rfl

lemma testBit_mask37 (i : Nat) (hi : i < 37) :
    (((1 <<< 37) - 1 : Nat).testBit i) = true := by
  have h1 : (1 <<< 37 : Nat) = 2 ^ 37 := by decide
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

lemma testBit_stepRow (prev cur next : Nat) (i : Nat) (hi : i < 37) :
    (stepRow prev cur next).testBit i =
      let cnt :=
        (if (prev <<< 1).testBit i then 1 else 0) +
        (if prev.testBit i then 1 else 0) +
        (if (prev >>> 1).testBit i then 1 else 0) +
        (if (cur <<< 1).testBit i then 1 else 0) +
        (if (cur >>> 1).testBit i then 1 else 0) +
        (if (next <<< 1).testBit i then 1 else 0) +
        (if next.testBit i then 1 else 0) +
        (if (next >>> 1).testBit i then 1 else 0)
      cnt == 3 || (cur.testBit i && cnt == 2) := by
  unfold stepRow fullAdd halfAdd
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_mask37 i hi,
    Bool.and_true, Bool.true_xor]
  exact testBit_stepRow_bool
    ((prev <<< 1).testBit i) (prev.testBit i) ((prev >>> 1).testBit i)
    ((cur <<< 1).testBit i) ((cur >>> 1).testBit i)
    ((next <<< 1).testBit i) (next.testBit i) ((next >>> 1).testBit i)
    (cur.testBit i)

/-- Step a 37-row grid represented as `List Nat`. -/
def stepGridAux : Nat → List Nat → List Nat
  | _, [] => []
  | prev, [cur] => [stepRow prev cur 0]
  | prev, cur :: next :: rest => stepRow prev cur next :: stepGridAux cur (next :: rest)

def stepGrid (g : List Nat) : List Nat :=
  stepGridAux 0 g

lemma length_stepGridAux (prev : Nat) (g : List Nat) :
    (stepGridAux prev g).length = g.length := by
  induction g generalizing prev with
  | nil => rfl
  | cons cur rest ih =>
    cases rest with
    | nil => rfl
    | cons next rest' =>
      simp [stepGridAux, ih cur]

lemma getD_stepGridAux (prev : Nat) (g : List Nat) (j : Nat) (hj : j < g.length) :
    (stepGridAux prev g).getD j 0 =
      stepRow (if j = 0 then prev else g.getD (j - 1) 0)
              (g.getD j 0)
              (g.getD (j + 1) 0) := by
  induction g generalizing prev j with
  | nil => simp at hj
  | cons cur rest ih =>
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp [stepGridAux]
    | cons next rest' =>
      cases j with
      | zero => simp [stepGridAux]
      | succ j' =>
        simp only [stepGridAux, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [ih cur j' (by simp at hj; omega)]
        cases j' with
        | zero => simp
        | succ j'' => simp

/-- Validity of a 37-row grid: length 37, rows 0 and 36 are 0, and every row has bits 0 and ≥36 equal to 0. -/
def gridValid (g : List Nat) : Bool :=
  g.length == 37 && g.getD 0 0 == 0 && g.getD 36 0 == 0 &&
  g.all (fun r => decide (r < 2 ^ 36) && r % 2 == 0)

/-- Decode a 37-row grid to a `Config` on `ℤ × ℤ` (supported in `[-18, 18]²`). -/
def toConfig (g : List Nat) : Config := fun x y =>
  if -18 ≤ x ∧ x ≤ 18 ∧ -18 ≤ y ∧ y ≤ 18 then
    (g.getD (y + 18).toNat 0).testBit (x + 18).toNat
  else
    false

lemma getD_eq_getElem (l : List Nat) (i : Nat) (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

lemma getD_eq_default (l : List Nat) (i : Nat) (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma gridValid_row_lt {g : List Nat} (hv : gridValid g = true) (j : Nat) :
    g.getD j 0 < 2 ^ 36 ∧ g.getD j 0 % 2 = 0 := by
  unfold gridValid at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  by_cases hj : j < g.length
  · have hmem : g.getD j 0 ∈ g := by
      rw [getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact hv.2 _ hmem
  · have : g.getD j 0 = 0 := getD_eq_default _ _ (Nat.le_of_not_lt hj)
    rw [this]
    exact ⟨by decide, rfl⟩

lemma toConfig_boundedBy {g : List Nat} (hv : gridValid g = true) :
    BoundedBy 17 (toConfig g) := by
  intro x y hxy
  unfold toConfig
  by_cases h : -18 ≤ x ∧ x ≤ 18 ∧ -18 ≤ y ∧ y ≤ 18
  · rw [if_pos h]
    rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hr0 : g.getD 0 0 = 0 := by
      unfold gridValid at hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.2
    have hr36 : g.getD 36 0 = 0 := by
      unfold gridValid at hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.2
    have hrow := gridValid_row_lt hv (y + 18).toNat
    rcases hxy with hx | hy
    · have hcase : x = -18 ∨ x = 18 := by omega
      rcases hcase with rfl | rfl
      · change (g.getD (y + 18).toNat 0).testBit 0 = false
        rw [Nat.testBit_zero, hrow.2]; rfl
      · change (g.getD (y + 18).toNat 0).testBit 36 = false
        exact Nat.testBit_lt_two_pow hrow.1
    · have hcase : y = -18 ∨ y = 18 := by omega
      rcases hcase with rfl | rfl
      · change (g.getD 0 0).testBit _ = false
        rw [hr0]; simp
      · change (g.getD 36 0).testBit _ = false
        rw [hr36]; simp
  · rw [if_neg h]

lemma toConfig_shiftLeft (r : Nat) (x : Int) (hx1 : -18 ≤ x) (hx2 : x ≤ 18) :
    (r <<< 1).testBit (x + 18).toNat =
      if x = -18 then false else r.testBit (x - 1 + 18).toNat := by
  by_cases hx : x = -18
  · rw [if_pos hx]; subst hx
    change (r <<< 1).testBit 0 = false
    rw [Nat.testBit_shiftLeft]
    simp
  · rw [if_neg hx, Nat.testBit_shiftLeft]
    have h1 : 1 ≤ (x + 18).toNat := by omega
    have h2 : (x + 18).toNat - 1 = (x - 1 + 18).toNat := by omega
    simp [h1, h2]

lemma toConfig_shiftRight (r : Nat) (hr : r < 2 ^ 36) (x : Int) (hx1 : -18 ≤ x) (hx2 : x ≤ 18) :
    (r >>> 1).testBit (x + 18).toNat =
      if x = 18 then false else r.testBit (x + 1 + 18).toNat := by
  rw [Nat.testBit_shiftRight]
  by_cases hx : x = 18
  · rw [if_pos hx]; subst hx
    change r.testBit 37 = false
    exact Nat.testBit_lt_two_pow (Nat.lt_trans hr (by decide))
  · rw [if_neg hx]; congr 1; omega

lemma golStep_toConfig {g : List Nat} (hv : gridValid g = true) :
    golStep (toConfig g) = toConfig (stepGrid g) := by
  have hlen : g.length = 37 := by
    unfold gridValid at hv; simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1.1.1
  have hbd := part2_bounded 17 (toConfig g) (toConfig_boundedBy hv)
  funext x y
  by_cases hin : -18 ≤ x ∧ x ≤ 18 ∧ -18 ≤ y ∧ y ≤ 18
  · rcases hin with ⟨hx1, hx2, hy1, hy2⟩
    have hi : (x + 18).toNat < 37 := by omega
    have hj : (y + 18).toNat < g.length := by omega
    have hstep : toConfig (stepGrid g) x y =
        (stepRow (if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0)
                 (g.getD (y + 18).toNat 0)
                 (g.getD ((y + 18).toNat + 1) 0)).testBit (x + 18).toNat := by
      unfold toConfig stepGrid
      rw [if_pos ⟨hx1, hx2, hy1, hy2⟩, getD_stepGridAux 0 g _ hj]
    rw [hstep, testBit_stepRow _ _ _ _ hi]
    -- Match each of the 8 neighbors with toConfig g
    have hprev_eq : ∀ x' : Int, -18 ≤ x' → x' ≤ 18 →
        (if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0).testBit (x' + 18).toNat =
        toConfig g x' (y - 1) := by
      intro x' hx'1 hx'2
      unfold toConfig
      by_cases hy0 : (y + 18).toNat = 0
      · rw [if_pos hy0, if_neg (by omega)]; simp
      · rw [if_neg hy0, if_pos (by omega)]
        congr 1; congr 1; omega
    have hcur_eq : ∀ x' : Int, -18 ≤ x' → x' ≤ 18 →
        (g.getD (y + 18).toNat 0).testBit (x' + 18).toNat = toConfig g x' y := by
      intro x' hx'1 hx'2
      unfold toConfig; rw [if_pos ⟨hx'1, hx'2, hy1, hy2⟩]
    have hnext_eq : ∀ x' : Int, -18 ≤ x' → x' ≤ 18 →
        (g.getD ((y + 18).toNat + 1) 0).testBit (x' + 18).toNat = toConfig g x' (y + 1) := by
      intro x' hx'1 hx'2
      unfold toConfig
      by_cases h2 : -18 ≤ x' ∧ x' ≤ 18 ∧ -18 ≤ y + 1 ∧ y + 1 ≤ 18
      · rw [if_pos h2]; congr 1; congr 1; omega
      · rw [if_neg h2]
        have hge : g.length ≤ (y + 18).toNat + 1 := by omega
        rw [getD_eq_default _ _ hge]; simp
    have hprev_lt : (if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0) < 2 ^ 36 := by
      by_cases hy0 : (y + 18).toNat = 0
      · rw [if_pos hy0]; decide
      · rw [if_neg hy0]; exact (gridValid_row_lt hv _).1
    have hcur_lt : g.getD (y + 18).toNat 0 < 2 ^ 36 := (gridValid_row_lt hv _).1
    have hnext_lt : g.getD ((y + 18).toNat + 1) 0 < 2 ^ 36 := (gridValid_row_lt hv _).1
    have n1 : ((if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0) <<< 1).testBit (x + 18).toNat =
        toConfig g (x - 1) (y - 1) := by
      rw [toConfig_shiftLeft _ x hx1 hx2]
      by_cases hx : x = -18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hprev_eq (x - 1) (by omega) (by omega)
    have n2 : (if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0).testBit (x + 18).toNat =
        toConfig g x (y - 1) := hprev_eq x hx1 hx2
    have n3 : ((if (y + 18).toNat = 0 then 0 else g.getD ((y + 18).toNat - 1) 0) >>> 1).testBit (x + 18).toNat =
        toConfig g (x + 1) (y - 1) := by
      rw [toConfig_shiftRight _ hprev_lt x hx1 hx2]
      by_cases hx : x = 18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hprev_eq (x + 1) (by omega) (by omega)
    have n4 : (g.getD (y + 18).toNat 0 <<< 1).testBit (x + 18).toNat = toConfig g (x - 1) y := by
      rw [toConfig_shiftLeft _ x hx1 hx2]
      by_cases hx : x = -18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hcur_eq (x - 1) (by omega) (by omega)
    have n5 : (g.getD (y + 18).toNat 0 >>> 1).testBit (x + 18).toNat = toConfig g (x + 1) y := by
      rw [toConfig_shiftRight _ hcur_lt x hx1 hx2]
      by_cases hx : x = 18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hcur_eq (x + 1) (by omega) (by omega)
    have n6 : (g.getD ((y + 18).toNat + 1) 0 <<< 1).testBit (x + 18).toNat = toConfig g (x - 1) (y + 1) := by
      rw [toConfig_shiftLeft _ x hx1 hx2]
      by_cases hx : x = -18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hnext_eq (x - 1) (by omega) (by omega)
    have n7 : (g.getD ((y + 18).toNat + 1) 0).testBit (x + 18).toNat = toConfig g x (y + 1) :=
      hnext_eq x hx1 hx2
    have n8 : (g.getD ((y + 18).toNat + 1) 0 >>> 1).testBit (x + 18).toNat = toConfig g (x + 1) (y + 1) := by
      rw [toConfig_shiftRight _ hnext_lt x hx1 hx2]
      by_cases hx : x = 18
      · rw [if_pos hx]; subst hx; unfold toConfig; rw [if_neg (by omega)]
      · rw [if_neg hx]; exact hnext_eq (x + 1) (by omega) (by omega)
    have nc : (g.getD (y + 18).toNat 0).testBit (x + 18).toNat = toConfig g x y := hcur_eq x hx1 hx2
    unfold golStep neighborCount
    rw [n1, n2, n3, n4, n5, n6, n7, n8, nc]
  · have hout : Int.natAbs x > 18 ∨ Int.natAbs y > 18 := by omega
    rw [hbd x y hout]
    unfold toConfig
    rw [if_neg hin]

def stepIter : Nat → List Nat → List Nat
  | 0, g => g
  | n + 1, g => stepGrid (stepIter n g)

def allValid : Nat → List Nat → Bool
  | 0, g => gridValid g
  | n + 1, g => gridValid g && allValid n (stepGrid g)

lemma golIter_toConfig : ∀ (n : Nat) (g : List Nat),
    allValid n g = true → golIter n (toConfig g) = toConfig (stepIter n g) := by
  intro n
  induction n with
  | zero => intro g _; rfl
  | succ n ih =>
    intro g hv
    unfold allValid at hv
    simp only [Bool.and_eq_true] at hv
    have h1 : golIter (n + 1) (toConfig g) = golIter n (golStep (toConfig g)) := by
      rw [golIter_add n 1, golIter]
      rfl
    rw [h1, golStep_toConfig hv.1, ih (stepGrid g) hv.2]
    congr 1
    clear ih hv h1
    induction n with
    | zero => rfl
    | succ m ihm => simp [stepIter, ihm]

def unionGrid (g₁ g₂ : List Nat) : List Nat :=
  List.zipWith (· ||| ·) g₁ g₂

lemma toConfig_unionGrid (g₁ g₂ : List Nat) (h1 : g₁.length = 37) (h2 : g₂.length = 37) :
    ∀ x y : Int, toConfig (unionGrid g₁ g₂) x y = (toConfig g₁ x y || toConfig g₂ x y) := by
  intro x y
  unfold toConfig unionGrid
  by_cases h : -18 ≤ x ∧ x ≤ 18 ∧ -18 ≤ y ∧ y ≤ 18
  · rw [if_pos h, if_pos h, if_pos h]
    have hj1 : (y + 18).toNat < g₁.length := by omega
    have hj2 : (y + 18).toNat < g₂.length := by omega
    have hj : (y + 18).toNat < (List.zipWith (· ||| ·) g₁ g₂).length := by
      simp [List.length_zipWith]; omega
    rw [getD_eq_getElem _ _ hj, List.getElem_zipWith,
        getD_eq_getElem _ _ hj1, getD_eq_getElem _ _ hj2, Nat.testBit_or]
  · rw [if_neg h, if_neg h, if_neg h]; rfl

lemma toConfig_injective {g₁ g₂ : List Nat} (hv1 : gridValid g₁ = true) (hv2 : gridValid g₂ = true)
    (heq : toConfig g₁ = toConfig g₂) : g₁ = g₂ := by
  have hlen1 : g₁.length = 37 := by
    unfold gridValid at hv1; simp only [Bool.and_eq_true, beq_iff_eq] at hv1; exact hv1.1.1.1
  have hlen2 : g₂.length = 37 := by
    unfold gridValid at hv2; simp only [Bool.and_eq_true, beq_iff_eq] at hv2; exact hv2.1.1.1
  refine List.ext_getElem (by rw [hlen1, hlen2]) ?_
  intro j hj1 hj2
  have hrow1 := (gridValid_row_lt hv1 j).1
  have hrow2 := (gridValid_row_lt hv2 j).1
  rw [getD_eq_getElem _ _ hj1] at hrow1
  rw [getD_eq_getElem _ _ hj2] at hrow2
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 37
  · have h := congrFun (congrFun heq ((i : Int) - 18)) ((j : Int) - 18)
    unfold toConfig at h
    have hin : -18 ≤ (i : Int) - 18 ∧ (i : Int) - 18 ≤ 18 ∧
               -18 ≤ (j : Int) - 18 ∧ (j : Int) - 18 ≤ 18 := by omega
    rw [if_pos hin, if_pos hin] at h
    have ei : ((i : Int) - 18 + 18).toNat = i := by omega
    have ej : ((j : Int) - 18 + 18).toNat = j := by omega
    rw [ei, ej, getD_eq_getElem _ _ hj1, getD_eq_getElem _ _ hj2] at h
    exact h
  · have h1 : g₁[j].testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow1 (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : g₂[j].testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrow2 (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

def notStillUpTo : Nat → List Nat → Bool
  | 0, _ => true
  | n + 1, g => (stepGrid g != g) && notStillUpTo n (stepGrid g)

lemma notStillUpTo_spec : ∀ (n : Nat) (g : List Nat),
    allValid n g = true → notStillUpTo n g = true →
    ∀ k : Nat, k < n → ¬ IsStillLife (golIter k (toConfig g)) := by
  intro n
  induction n with
  | zero => intro _ _ _ k hk; omega
  | succ n ih =>
    intro g hv hns k hk
    unfold allValid at hv; simp only [Bool.and_eq_true] at hv
    unfold notStillUpTo at hns; simp only [Bool.and_eq_true, bne_iff_ne] at hns
    cases k with
    | zero =>
      intro hstill
      apply hns.1
      have hv_step : gridValid (stepGrid g) = true := by
        cases n with
        | zero => exact hv.2
        | succ m => unfold allValid at hv; simp only [Bool.and_eq_true] at hv; exact hv.2.1
      exact toConfig_injective hv_step hv.1 (by rw [← golStep_toConfig hv.1]; exact hstill)
    | succ k' =>
      have h1 : golIter (k' + 1) (toConfig g) = golIter k' (golStep (toConfig g)) := by
        rw [golIter_add k' 1]; rfl
      rw [h1, golStep_toConfig hv.1]
      exact ih (stepGrid g) hv.2 hns.2 k' (by omega)

/-- The initial blinker grid (3 cells at y=0, x ∈ {-1, 0, 1}, i.e., row 18, bits 17, 18, 19). -/
def g0 : List Nat :=
  List.ofFn (fun i : Fin 37 => if i.1 == 18 then (1 <<< 17) ||| (1 <<< 18) ||| (1 <<< 19) else 0)

def g1 : List Nat := unionGrid g0 (stepIter 1 g0)
def g2 : List Nat := unionGrid (stepIter 6 g1) (stepIter 7 g1)
def g3 : List Nat := unionGrid (stepIter 25 g2) (stepIter 26 g2)
def g4 : List Nat := unionGrid (stepIter 6 g3) (stepIter 7 g3)
def g5 : List Nat := unionGrid (stepIter 41 g4) (stepIter 42 g4)
def gS : List Nat := stepIter 25 g5

lemma toConfig_g0 : toConfig g0 = blinker := by
  funext x y
  unfold toConfig blinker g0
  by_cases hy : y = 0
  · subst hy
    by_cases hx : -18 ≤ x ∧ x ≤ 18
    · rw [if_pos ⟨hx.1, hx.2, by omega, by omega⟩]
      have h18 : ((0 : Int) + 18).toNat = 18 := rfl
      rw [h18]
      have hget : (List.ofFn (fun i : Fin 37 =>
          if i.1 == 18 then (1 <<< 17) ||| (1 <<< 18) ||| (1 <<< 19) else 0)).getD 18 0 =
          ((1 <<< 17) ||| (1 <<< 18) ||| (1 <<< 19)) := by decide
      rw [hget]
      have : x = -1 ∨ x = 0 ∨ x = 1 ∨ (x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1) := by omega
      rcases this with rfl | rfl | rfl | ⟨h1, h2, h3⟩
      · decide
      · decide
      · decide
      · have hne17 : (x + 18).toNat ≠ 17 := by omega
        have hne18 : (x + 18).toNat ≠ 18 := by omega
        have hne19 : (x + 18).toNat ≠ 19 := by omega
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have f17 : (1 : Nat).testBit ((x + 18).toNat - 17) = false ∨ ¬ (17 ≤ (x + 18).toNat) := by
          by_cases h : 17 ≤ (x + 18).toNat
          · left; have hpos : (x + 18).toNat - 17 ≥ 1 := by omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
          · right; exact h
        have f18 : (1 : Nat).testBit ((x + 18).toNat - 18) = false ∨ ¬ (18 ≤ (x + 18).toNat) := by
          by_cases h : 18 ≤ (x + 18).toNat
          · left; have hpos : (x + 18).toNat - 18 ≥ 1 := by omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
          · right; exact h
        have f19 : (1 : Nat).testBit ((x + 18).toNat - 19) = false ∨ ¬ (19 ≤ (x + 18).toNat) := by
          by_cases h : 19 ≤ (x + 18).toNat
          · left; have hpos : (x + 18).toNat - 19 ≥ 1 := by omega
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos))
          · right; exact h
        rcases f17 with h17 | h17 <;> rcases f18 with h18' | h18' <;> rcases f19 with h19 | h19 <;>
          simp [h17, h18', h19, h1, h2, h3]
    · rw [if_neg (by omega)]
      have h1 : x ≠ -1 := by omega
      have h2 : x ≠ 0 := by omega
      have h3 : x ≠ 1 := by omega
      simp [h1, h2, h3]
  · have hyb : (y == 0) = false := beq_false_of_ne hy
    rw [hyb, Bool.false_and]
    by_cases h : -18 ≤ x ∧ x ≤ 18 ∧ -18 ≤ y ∧ y ≤ 18
    · rw [if_pos h]
      have hne : (y + 18).toNat ≠ 18 := by omega
      have hj : (y + 18).toNat < 37 := by omega
      have hget : (List.ofFn (fun i : Fin 37 =>
          if i.1 == 18 then (1 <<< 17) ||| (1 <<< 18) ||| (1 <<< 19) else 0)).getD (y + 18).toNat 0 = 0 := by
        rw [getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
        simp [hne]
      rw [hget]; simp
    · rw [if_neg h]

-- Computational certificates for m = 0, 1, 2, 3, 4, 5 (all pure kernel `decide`!)
lemma cert_m0 :
    allValid 2 g0 = true ∧ stepIter 2 g0 = g0 ∧ notStillUpTo 2 g0 = true := by decide

lemma cert_m1 :
    allValid 8 g1 = true ∧ stepIter 8 g1 = stepIter 6 g1 ∧ notStillUpTo 8 g1 = true := by decide

lemma cert_m2 :
    allValid 27 g2 = true ∧ stepIter 27 g2 = stepIter 25 g2 ∧ notStillUpTo 27 g2 = true := by decide

set_option maxRecDepth 20000 in
lemma cert_m3 :
    allValid 8 g3 = true ∧ stepIter 8 g3 = stepIter 6 g3 ∧ notStillUpTo 8 g3 = true := by decide

set_option maxRecDepth 20000 in
lemma cert_m4 :
    allValid 43 g4 = true ∧ stepIter 43 g4 = stepIter 41 g4 ∧ notStillUpTo 43 g4 = true := by decide

set_option maxRecDepth 20000 in
lemma cert_m5 :
    allValid 26 g5 = true ∧ stepIter 26 g5 = stepIter 25 g5 ∧ notStillUpTo 25 g5 = true := by decide

lemma allValid_le : ∀ (n j : Nat) (g : List Nat),
    j ≤ n → allValid n g = true → allValid j g = true := by
  intro n
  induction n with
  | zero =>
    intro j g hj hv
    cases j with
    | zero => exact hv
    | succ _ => omega
  | succ n ih =>
    intro j g hj hv
    cases j with
    | zero => unfold allValid at hv; simp only [Bool.and_eq_true] at hv; exact hv.1
    | succ j' =>
      unfold allValid at hv ⊢; simp only [Bool.and_eq_true] at hv ⊢
      exact ⟨hv.1, ih j' (stepGrid g) (by omega) hv.2⟩

lemma hasStage_golIter (C D : Config) (m : Nat) (h0 : HasStage C m 0 D) (k : Nat) :
    HasStage C m k (golIter k D) := by
  induction k with
  | zero => exact h0
  | succ k ih => exact HasStage.succ ih

lemma limit_period2 (C : Config) (m t₀ : Nat) (g : List Nat)
    (hstage : HasStage C m 0 (toConfig g))
    (hval : allValid (t₀ + 2) g = true)
    (hper : stepIter (t₀ + 2) g = stepIter t₀ g) :
    HasStage C (m + 1) 0 (toConfig (unionGrid (stepIter t₀ g) (stepIter (t₀ + 1) g))) := by
  have hval_le : ∀ j ≤ t₀ + 2, allValid j g = true := fun j hj => allValid_le (t₀ + 2) j g hj hval
  have hlen_step : ∀ j (g' : List Nat), g'.length = 37 → (stepIter j g').length = 37 := by
    intro j
    induction j with
    | zero => intro _ h; exact h
    | succ j ih => intro g' h; simp [stepIter, stepGrid, length_stepGridAux, ih g' h]
  have hlen_g : g.length = 37 := by
    have hv0 := hval_le 0 (by omega)
    unfold allValid gridValid at hv0; simp only [Bool.and_eq_true, beq_iff_eq] at hv0
    exact hv0.1.1.1
  have hperC : golIter (t₀ + 2) (toConfig g) = golIter t₀ (toConfig g) := by
    rw [golIter_toConfig (t₀ + 2) g hval, golIter_toConfig t₀ g (hval_le t₀ (by omega)), hper]
  refine HasStage.limit hstage ?_
  intro x y
  rw [toConfig_unionGrid _ _ (hlen_step t₀ g hlen_g) (hlen_step (t₀ + 1) g hlen_g),
      part3_limsup (toConfig g) t₀ 2 (by omega) hperC x y,
      ← golIter_toConfig t₀ g (hval_le t₀ (by omega)),
      ← golIter_toConfig (t₀ + 1) g (hval_le (t₀ + 1) (by omega))]
  constructor
  · intro hor
    rcases Bool.or_eq_true_iff.mp hor with h0 | h1
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
  · rintro ⟨r, hr, htrue⟩
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa using htrue))
    · exact Bool.or_eq_true_iff.mpr (Or.inr htrue)

lemma notStill_all_of_period2 (g : List Nat) (t₀ : Nat)
    (hval : allValid (t₀ + 2) g = true)
    (hper : stepIter (t₀ + 2) g = stepIter t₀ g)
    (hns : notStillUpTo (t₀ + 2) g = true) :
    ∀ k : Nat, ¬ IsStillLife (golIter k (toConfig g)) := by
  have hval_le : ∀ j ≤ t₀ + 2, allValid j g = true := fun j hj => allValid_le (t₀ + 2) j g hj hval
  have hperC : golIter (t₀ + 2) (toConfig g) = golIter t₀ (toConfig g) := by
    rw [golIter_toConfig (t₀ + 2) g hval, golIter_toConfig t₀ g (hval_le t₀ (by omega)), hper]
  intro k
  by_cases hk : k < t₀ + 2
  · exact notStillUpTo_spec (t₀ + 2) g hval hns k hk
  · have hmod : k = t₀ + (k - t₀) / 2 * 2 + (k - t₀) % 2 := by
      have := Nat.div_add_mod (k - t₀) 2
      omega
    rw [hmod, golIter_periodic (toConfig g) t₀ 2 hperC]
    exact notStillUpTo_spec (t₀ + 2) g hval hns (t₀ + (k - t₀) % 2) (by omega)

theorem part5_blinker :
    ∃ S : Config,
      IsStillLife S ∧
      HasStage blinker 5 25 S ∧
      (∀ k : Nat, 25 ≤ k → HasStage blinker 5 k S) ∧
      (∀ m k : Nat, 6 ≤ m → HasStage blinker m k S) ∧
      (∀ m k : Nat, m < 5 → ∃ D : Config, HasStage blinker m k D ∧ ¬ IsStillLife D) ∧
      (∀ k : Nat, k < 25 → ∃ D : Config, HasStage blinker 5 k D ∧ ¬ IsStillLife D) := by
  have hs0 : HasStage blinker 0 0 (toConfig g0) := by rw [toConfig_g0]; exact HasStage.zero
  have hs1 : HasStage blinker 1 0 (toConfig g1) :=
    limit_period2 blinker 0 0 g0 hs0 cert_m0.1 cert_m0.2.1
  have hs2 : HasStage blinker 2 0 (toConfig g2) :=
    limit_period2 blinker 1 6 g1 hs1 cert_m1.1 cert_m1.2.1
  have hs3 : HasStage blinker 3 0 (toConfig g3) :=
    limit_period2 blinker 2 25 g2 hs2 cert_m2.1 cert_m2.2.1
  have hs4 : HasStage blinker 4 0 (toConfig g4) :=
    limit_period2 blinker 3 6 g3 hs3 cert_m3.1 cert_m3.2.1
  have hs5 : HasStage blinker 5 0 (toConfig g5) :=
    limit_period2 blinker 4 41 g4 hs4 cert_m4.1 cert_m4.2.1
  have hval25 : allValid 25 g5 = true := by
    have h := cert_m5.1
    -- allValid 26 g5 = true → allValid 25 g5 = true
    have hle : ∀ n (g : List Nat), allValid (n + 1) g = true → allValid n g = true := by
      intro n
      induction n with
      | zero => intro g hv; unfold allValid at hv; simp only [Bool.and_eq_true] at hv; exact hv.1
      | succ n ih =>
        intro g hv; unfold allValid at hv ⊢; simp only [Bool.and_eq_true] at hv ⊢
        exact ⟨hv.1, ih (stepGrid g) hv.2⟩
    exact hle 25 g5 h
  let S : Config := toConfig gS
  have hS_eq : golIter 25 (toConfig g5) = S := golIter_toConfig 25 g5 hval25
  have hS_still : IsStillLife S := by
    unfold IsStillLife
    rw [← hS_eq]
    have h26 : golStep (golIter 25 (toConfig g5)) = golIter 26 (toConfig g5) := rfl
    rw [h26, golIter_toConfig 26 g5 cert_m5.1, cert_m5.2.1, ← hval25 |> fun _ => golIter_toConfig 25 g5 hval25]
  have hs5_25 : HasStage blinker 5 25 S := by
    rw [← hS_eq]; exact hasStage_golIter blinker (toConfig g5) 5 hs5 25
  have hs5_ge : ∀ k : Nat, 25 ≤ k → HasStage blinker 5 k S := by
    intro k hk
    have hadd : k = 25 + (k - 25) := by omega
    rw [hadd]
    generalize k - 25 = d
    induction d with
    | zero => exact hs5_25
    | succ d ih =>
      have := HasStage.succ ih
      rwa [hS_still] at this
  have hs6_0 : HasStage blinker 6 0 S := by
    refine HasStage.limit hs5 ?_
    intro x y
    have hper5 : golIter (25 + 1) (toConfig g5) = golIter 25 (toConfig g5) := by
      rw [golIter_toConfig 26 g5 cert_m5.1, cert_m5.2.1, ← golIter_toConfig 25 g5 hval25]
    rw [part3_limsup (toConfig g5) 25 1 (by omega) hper5 x y]
    constructor
    · intro hxy
      exact ⟨0, by omega, by rwa [hS_eq]⟩
    · rintro ⟨r, hr, htrue⟩
      have hr0 : r = 0 := by omega
      subst hr0
      rwa [hS_eq] at htrue
  have hs_ge6 : ∀ m k : Nat, 6 ≤ m → HasStage blinker m k S := by
    intro m k hm
    have hm6 : ∀ d : Nat, HasStage blinker (6 + d) 0 S := by
      intro d
      induction d with
      | zero => exact hs6_0
      | succ d ih =>
        refine HasStage.limit ih ?_
        intro x y
        constructor
        · intro hxy N
          exact ⟨N, Nat.le_refl N, by rw [golIter_stillLife hS_still N]; exact hxy⟩
        · intro hlim
          rcases hlim 0 with ⟨t, _, ht⟩
          rwa [golIter_stillLife hS_still t] at ht
    have h0 : HasStage blinker m 0 S := by
      have : m = 6 + (m - 6) := by omega
      rw [this]; exact hm6 (m - 6)
    have h := hasStage_golIter blinker S m h0 k
    rwa [golIter_stillLife hS_still k] at h
  refine ⟨S, hS_still, hs5_25, hs5_ge, hs_ge6, ?_, ?_⟩
  · intro m k hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨golIter k (toConfig g0), hasStage_golIter _ _ 0 hs0 k,
        notStill_all_of_period2 g0 0 cert_m0.1 cert_m0.2.1 cert_m0.2.2 k⟩
    · exact ⟨golIter k (toConfig g1), hasStage_golIter _ _ 1 hs1 k,
        notStill_all_of_period2 g1 6 cert_m1.1 cert_m1.2.1 cert_m1.2.2 k⟩
    · exact ⟨golIter k (toConfig g2), hasStage_golIter _ _ 2 hs2 k,
        notStill_all_of_period2 g2 25 cert_m2.1 cert_m2.2.1 cert_m2.2.2 k⟩
    · exact ⟨golIter k (toConfig g3), hasStage_golIter _ _ 3 hs3 k,
        notStill_all_of_period2 g3 6 cert_m3.1 cert_m3.2.1 cert_m3.2.2 k⟩
    · exact ⟨golIter k (toConfig g4), hasStage_golIter _ _ 4 hs4 k,
        notStill_all_of_period2 g4 41 cert_m4.1 cert_m4.2.1 cert_m4.2.2 k⟩
  · intro k hk
    exact ⟨golIter k (toConfig g5), hasStage_golIter _ _ 5 hs5 k,
      notStillUpTo_spec 25 g5 hval25 cert_m5.2.2 k hk⟩

end OMA.P_mo_167906

theorem OMA.solution : type_of% @OMA.S_mo_167906.main :=
  ⟨OMA.P_mo_167906.part1_det,
   OMA.P_mo_167906.part1_stillLife,
   OMA.P_mo_167906.part2_bounded,
   OMA.P_mo_167906.part3_limsup,
   OMA.P_mo_167906.part4_expansion,
   OMA.P_mo_167906.part5_blinker⟩
