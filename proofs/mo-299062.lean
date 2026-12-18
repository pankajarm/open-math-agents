import OMAStatements.S_mo_299062

open OMA.S_mo_299062

/-! ### Part 1: DVR flatness criterion -/

private lemma part1 (A : Type) [CommRing A] (pi f : A)
    (hpi : ∀ a : A, pi * a = 0 → a = 0)
    (hf : ∀ a : A, f * a = 0 → a = 0) :
    IsFlatQuot pi f ↔ IsNZDModPi pi f := by
  constructor
  · intro hflat g ⟨q, hfg⟩
    have hpiq : InPrincipal f (pi * q) := ⟨g, hfg.symm⟩
    rcases hflat q hpiq with ⟨r, rfl⟩
    have h0 : f * (g - pi * r) = 0 := by
      rw [mul_sub, hfg, ← mul_assoc, mul_comm pi f, mul_assoc, sub_self]
    have hgr : g - pi * r = 0 := hf _ h0
    refine ⟨r, ?_⟩
    have := congrArg (· + pi * r) hgr
    simpa [sub_add_cancel] using this
  · intro hnzd g ⟨q, hpig⟩
    have hfq : InPrincipal pi (f * q) := ⟨g, hpig.symm⟩
    rcases hnzd q hfq with ⟨r, rfl⟩
    have h0 : pi * (g - f * r) = 0 := by
      rw [mul_sub, hpig, ← mul_assoc, mul_comm f pi, mul_assoc, sub_self]
    have hgr : g - f * r = 0 := hpi _ h0
    refine ⟨r, ?_⟩
    have := congrArg (· + f * r) hgr
    simpa [sub_add_cancel] using this

/-! ### Part 2: Nodal special fiber `NodeFiber k` -/

private lemma finSumR_zero {R : Type*} [CommRing R] :
    ∀ n : Nat, finSumR n (fun _ => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by simp [finSumR, finSumR_zero n]

private lemma finSumR_congr {R : Type*} [CommRing R] (f g : Nat → R) :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → finSumR n f = finSumR n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [finSumR, finSumR_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

private lemma finSumR_add {R : Type*} [CommRing R] (f g : Nat → R) :
    ∀ n : Nat, finSumR n (fun i => f i + g i) = finSumR n f + finSumR n g
  | 0 => by simp [finSumR]
  | n + 1 => by
    simp only [finSumR, finSumR_add f g n]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSumR n g), add_assoc]

private lemma finSumR_shift {R : Type*} [CommRing R] (f : Nat → R) :
    ∀ n : Nat, finSumR (n + 1) f = f 0 + finSumR n (fun i => f (i + 1))
  | 0 => by simp [finSumR]
  | n + 1 => by
    change finSumR (n + 1) f + f (n + 1) = f 0 + (finSumR n (fun i => f (i + 1)) + f (n + 1))
    rw [finSumR_shift f n, add_assoc]

private lemma finSumR_rev {R : Type*} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R),
      finSumR n (fun a => f (n - 1 - a)) = finSumR n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [finSumR_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hrest : finSumR n (fun i => f (n + 1 - 1 - (i + 1))) = finSumR n (fun i => f (n - 1 - i)) :=
      finSumR_congr _ _ n (fun i _ => by congr 1; omega)
    rw [hrest, finSumR_rev n f, add_comm]
    rfl

private lemma finSumR_single0 {R : Type*} [CommRing R] (a : R) :
    ∀ (n : Nat) (g : Nat → R), 1 ≤ n →
      finSumR n (fun i => (if i = 0 then a else 0) * g (n - 1 - i)) = a * g (n - 1)
  | 0, _, h => by omega
  | n + 1, g, _ => by
    rw [finSumR_shift]
    have h0 : (if (0 : Nat) = 0 then a else 0) * g (n + 1 - 1 - 0) = a * g n := by simp
    have hrest : finSumR n (fun i => (if i + 1 = 0 then a else 0) * g (n + 1 - 1 - (i + 1))) = 0 := by
      rw [finSumR_congr _ (fun _ => (0 : R)) n (fun i _ => by simp), finSumR_zero]
    rw [h0, hrest, add_zero]
    rfl

private lemma field_one_ne_zero {k : Type*} [Field k] : (1 : k) ≠ 0 := by
  intro h10
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  exact hxy (by rw [← one_mul x, h10, zero_mul, ← one_mul y, h10, zero_mul])

private lemma field_inv_mul_cancel {k : Type*} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private lemma nodeFiber_ext {k : Type*} {f g : NodeFiber k}
    (hc : f.const = g.const) (hx : f.xCoeff = g.xCoeff) (hy : f.yCoeff = g.yCoeff) : f = g := by
  cases f; cases g; cases hc; cases hx; cases hy; rfl

private lemma part2 :
    (∀ (k : Type) [CommRing k] (f g h : NodeFiber k),
      nfMul f g = nfMul g f ∧
      nfMul nfOne f = f ∧
      nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
      nfMul (nfX (k := k)) (nfY (k := k)) = nfZero) ∧
    (∀ (k : Type) [Field k] (a b : k),
      (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
        (a ≠ 0 ∧ b ≠ 0)) ∧
    (∀ (k : Type) [Field k],
      (∃ g : NodeFiber k, g ≠ nfZero ∧ nfMul (linSection (1 : k) 0) g = nfZero) ∧
      (∀ g : NodeFiber k, nfMul (linSection (1 : k) 1) g = nfZero → g = nfZero)) := by
  have hlin_nzd : ∀ (k : Type) [Field k] (a b : k),
      (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
        (a ≠ 0 ∧ b ≠ 0) := by
    intro k _ a b
    constructor
    · intro hnzd
      constructor
      · intro ha0
        subst ha0
        have hmul : nfMul (linSection (0 : k) b) nfX = nfZero := by
          apply nodeFiber_ext
          · simp [nfMul, linSection, nfX, nfZero]
          · funext i
            simp only [nfMul, linSection, nfX, nfZero, zero_mul, mul_zero, add_zero, zero_add]
            rw [finSumR_congr _ (fun _ => (0 : k)) i (fun t _ => by split <;> simp), finSumR_zero]
          · funext j
            simp only [nfMul, linSection, nfX, nfZero, zero_mul, mul_zero, add_zero, zero_add]
            rw [finSumR_congr _ (fun _ => (0 : k)) j (fun _ _ => by simp), finSumR_zero]
        have hx0 := hnzd nfX hmul
        have h10 : (1 : k) = 0 := by
          have := congrFun (congrArg NodeFiber.xCoeff hx0) 0
          simpa [nfX, nfZero] using this
        exact field_one_ne_zero h10
      · intro hb0
        subst hb0
        have hmul : nfMul (linSection a (0 : k)) nfY = nfZero := by
          apply nodeFiber_ext
          · simp [nfMul, linSection, nfY, nfZero]
          · funext i
            simp only [nfMul, linSection, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
            rw [finSumR_congr _ (fun _ => (0 : k)) i (fun _ _ => by simp), finSumR_zero]
          · funext j
            simp only [nfMul, linSection, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
            rw [finSumR_congr _ (fun _ => (0 : k)) j (fun t _ => by split <;> simp), finSumR_zero]
        have hy0 := hnzd nfY hmul
        have h10 : (1 : k) = 0 := by
          have := congrFun (congrArg NodeFiber.yCoeff hy0) 0
          simpa [nfY, nfZero] using this
        exact field_one_ne_zero h10
    · rintro ⟨ha, hb⟩ g hmul
      have hmul_x := congrFun (congrArg NodeFiber.xCoeff hmul)
      have hmul_y := congrFun (congrArg NodeFiber.yCoeff hmul)
      have hconst : g.const = 0 := by
        have h0 := hmul_x 0
        simp only [nfMul, linSection, nfZero, finSumR, zero_mul, zero_add, add_zero, if_true] at h0
        have h1 := congrArg (a⁻¹ * ·) h0
        rw [← mul_assoc, field_inv_mul_cancel ha, one_mul, mul_zero] at h1
        exact h1
      have hx : g.xCoeff = fun _ => 0 := by
        funext i
        have hi := hmul_x (i + 1)
        simp only [nfMul, linSection, nfZero, hconst, zero_mul, mul_zero, add_zero, zero_add] at hi
        rw [finSumR_single0 a (i + 1) g.xCoeff (by omega)] at hi
        have h1 := congrArg (a⁻¹ * ·) hi
        rw [← mul_assoc, field_inv_mul_cancel ha, one_mul, mul_zero] at h1
        exact h1
      have hy : g.yCoeff = fun _ => 0 := by
        funext j
        have hj := hmul_y (j + 1)
        simp only [nfMul, linSection, nfZero, hconst, zero_mul, mul_zero, add_zero, zero_add] at hj
        rw [finSumR_single0 b (j + 1) g.yCoeff (by omega)] at hj
        have h1 := congrArg (b⁻¹ * ·) hj
        rw [← mul_assoc, field_inv_mul_cancel hb, one_mul, mul_zero] at h1
        exact h1
      exact nodeFiber_ext hconst hx hy
  refine ⟨?_, hlin_nzd, ?_⟩
  · intro k _ f g h
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- nfMul comm
      apply nodeFiber_ext
      · exact mul_comm f.const g.const
      · funext i
        dsimp only [nfMul]
        have h1 : f.const * g.xCoeff i + f.xCoeff i * g.const =
            g.const * f.xCoeff i + g.xCoeff i * f.const := by
          rw [mul_comm f.const, mul_comm (f.xCoeff i), add_comm]
        have h2 : finSumR i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a)) =
            finSumR i (fun a => g.xCoeff a * f.xCoeff (i - 1 - a)) := by
          rw [← finSumR_rev i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a))]
          apply finSumR_congr
          intro a ha
          have hsub : i - 1 - (i - 1 - a) = a := by omega
          rw [hsub, mul_comm]
        rw [h1, h2]
      · funext j
        dsimp only [nfMul]
        have h1 : f.const * g.yCoeff j + f.yCoeff j * g.const =
            g.const * f.yCoeff j + g.yCoeff j * f.const := by
          rw [mul_comm f.const, mul_comm (f.yCoeff j), add_comm]
        have h2 : finSumR j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a)) =
            finSumR j (fun a => g.yCoeff a * f.yCoeff (j - 1 - a)) := by
          rw [← finSumR_rev j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a))]
          apply finSumR_congr
          intro a ha
          have hsub : j - 1 - (j - 1 - a) = a := by omega
          rw [hsub, mul_comm]
        rw [h1, h2]
    · -- nfMul nfOne f = f
      apply nodeFiber_ext
      · simp [nfMul, nfOne]
      · funext i
        simp only [nfMul, nfOne, one_mul, zero_mul, add_zero]
        rw [finSumR_zero, add_zero]
      · funext j
        simp only [nfMul, nfOne, one_mul, zero_mul, add_zero]
        rw [finSumR_zero, add_zero]
    · -- nfMul distrib
      apply nodeFiber_ext
      · exact mul_add f.const g.const h.const
      · funext i
        dsimp only [nfMul, nfAdd]
        have hsum : finSumR i (fun a => f.xCoeff a * (g.xCoeff (i - 1 - a) + h.xCoeff (i - 1 - a))) =
            finSumR i (fun a => f.xCoeff a * g.xCoeff (i - 1 - a)) +
            finSumR i (fun a => f.xCoeff a * h.xCoeff (i - 1 - a)) := by
          rw [← finSumR_add]
          exact finSumR_congr _ _ i (fun a _ => mul_add _ _ _)
        rw [mul_add, mul_add, hsum]
        have hadd3 : ∀ a1 b1 c1 a2 b2 c2 : k,
            a1 + a2 + (b1 + b2) + (c1 + c2) = (a1 + b1 + c1) + (a2 + b2 + c2) := by
          intro a1 b1 c1 a2 b2 c2
          have h2' : ∀ x y z w : k, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
            rw [add_assoc, ← add_assoc y, add_comm y z, add_assoc, ← add_assoc]
          rw [h2' a1 a2 b1 b2, h2' (a1 + b1) (a2 + b2) c1 c2]
        exact hadd3 _ _ _ _ _ _
      · funext j
        dsimp only [nfMul, nfAdd]
        have hsum : finSumR j (fun a => f.yCoeff a * (g.yCoeff (j - 1 - a) + h.yCoeff (j - 1 - a))) =
            finSumR j (fun a => f.yCoeff a * g.yCoeff (j - 1 - a)) +
            finSumR j (fun a => f.yCoeff a * h.yCoeff (j - 1 - a)) := by
          rw [← finSumR_add]
          exact finSumR_congr _ _ j (fun a _ => mul_add _ _ _)
        rw [mul_add, mul_add, hsum]
        have hadd3 : ∀ a1 b1 c1 a2 b2 c2 : k,
            a1 + a2 + (b1 + b2) + (c1 + c2) = (a1 + b1 + c1) + (a2 + b2 + c2) := by
          intro a1 b1 c1 a2 b2 c2
          have h2' : ∀ x y z w : k, (x + y) + (z + w) = (x + z) + (y + w) := fun x y z w => by
            rw [add_assoc, ← add_assoc y, add_comm y z, add_assoc, ← add_assoc]
          rw [h2' a1 a2 b1 b2, h2' (a1 + b1) (a2 + b2) c1 c2]
        exact hadd3 _ _ _ _ _ _
    · -- nfMul nfX nfY = nfZero
      apply nodeFiber_ext
      · simp [nfMul, nfX, nfY, nfZero]
      · funext i
        simp only [nfMul, nfX, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
        rw [finSumR_zero]
      · funext j
        simp only [nfMul, nfX, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
        rw [finSumR_zero]
  · intro k _
    refine ⟨⟨nfY, ?_, ?_⟩, (hlin_nzd k 1 1).mpr ⟨field_one_ne_zero, field_one_ne_zero⟩⟩
    · intro h
      have h10 : (1 : k) = 0 := by
        have := congrFun (congrArg NodeFiber.yCoeff h) 0
        simpa [nfY, nfZero] using this
      exact field_one_ne_zero h10
    · apply nodeFiber_ext
      · simp [nfMul, linSection, nfY, nfZero]
      · funext i
        simp only [nfMul, linSection, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
        rw [finSumR_zero]
      · funext j
        simp only [nfMul, linSection, nfY, nfZero, zero_mul, mul_zero, add_zero, zero_add]
        rw [finSumR_congr _ (fun _ => (0 : k)) j (fun _ _ => by split <;> simp), finSumR_zero]

/-! ### Part 3: Global finite-field obstruction -/

private lemma finDot_zero_right {k : Type*} [CommRing k] :
    ∀ {n : Nat} (u : Fin n → k), finDot u (fun _ => 0) = 0
  | 0, _ => rfl
  | _ + 1, u => by simp [finDot, finDot_zero_right]

private lemma finDot_add_right {k : Type*} [CommRing k] :
    ∀ {n : Nat} (u v w : Fin n → k),
      finDot u (fun i => v i + w i) = finDot u v + finDot u w
  | 0, _, _, _ => by simp [finDot]
  | _ + 1, u, v, w => by
    simp only [finDot, finDot_add_right, mul_add]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finDot _ _), add_assoc]

private lemma finDot_smul_right {k : Type*} [CommRing k] (a : k) :
    ∀ {n : Nat} (u v : Fin n → k),
      finDot u (fun i => a * v i) = a * finDot u v
  | 0, _, _ => by simp [finDot]
  | _ + 1, u, v => by
    simp only [finDot, finDot_smul_right a, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (u _), mul_assoc]

private lemma finDot_single {k : Type*} [CommRing k] :
    ∀ {n : Nat} (u : Fin n → k) (j : Fin n) (a : k),
      finDot u (fun i => if i = j then a else 0) = u j * a
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, u, j, a => by
    simp only [finDot]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : finDot (fun i : Fin n => u i.castSucc)
          (fun i : Fin n => if i.castSucc = Fin.last n then a else 0) = 0 := by
        have hfn : (fun i : Fin n => if i.castSucc = Fin.last n then a else 0) = fun _ => 0 := by
          funext i
          have hne : i.castSucc ≠ Fin.last n := by
            intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
          rw [if_neg hne]
        rw [hfn, finDot_zero_right]
      rw [h0, zero_add, if_pos rfl]
    · have hjlt : j.val < n := by
        have := j.isLt; have hne : j.val ≠ n := fun h => hj (Fin.ext h); omega
      let j' : Fin n := ⟨j.val, hjlt⟩
      have hfn : (fun i : Fin n => if i.castSucc = j then a else 0) =
          fun i : Fin n => if i = j' then a else 0 := by
        funext i
        by_cases hi : i = j'
        · subst hi
          have hj' : j'.castSucc = j := Fin.ext rfl
          rw [if_pos hj', if_pos rfl]
        · have hne : i.castSucc ≠ j := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
          rw [if_neg hne, if_neg hi]
      rw [hfn, finDot_single _ j' a, if_neg (Ne.symm hj), mul_zero, add_zero]
      rfl

private lemma part3 (k : Type) [Field k] (n : Nat) (c : Fin (n + 2) → k)
    (hc : ∃ i : Fin (n + 2), c i ≠ 0) :
    ∃ x : Fin (n + 2) → k, (∃ j : Fin (n + 2), x j ≠ 0) ∧ finDot c x = 0 := by
  rcases hc with ⟨i, hci⟩
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    dsimp [j]
    by_cases h0 : i = 0
    · rw [if_pos h0, h0]; intro h; have := congrArg Fin.val h; simp at this
    · rw [if_neg h0]; exact h0
  let x : Fin (n + 2) → k := fun m =>
    (if m = j then c i else 0) + (if m = i then -(c j) else 0)
  refine ⟨x, ⟨j, ?_⟩, ?_⟩
  · dsimp only [x]
    rw [if_pos rfl, if_neg (Ne.symm hij), add_zero]
    exact hci
  · dsimp only [x]
    rw [finDot_add_right, finDot_single, finDot_single, mul_neg, mul_comm (c j) (c i), add_neg_cancel]

/-! ### Part 4: Positive global Bertini avoidance over infinite residue fields -/

private lemma exists_nat_avoid (bad : List Nat) : ∃ t : Nat, t ∉ bad := by
  have hmax : ∀ l : List Nat, ∃ M : Nat, ∀ x ∈ l, x < M := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons a l ih =>
      rcases ih with ⟨M, hM⟩
      refine ⟨max (a + 1) M, fun x hx => ?_⟩
      cases hx with
      | head => omega
      | tail _ h => have := hM x h; omega
  rcases hmax bad with ⟨M, hM⟩
  exact ⟨M, fun h => Nat.lt_irrefl M (hM M h)⟩

private lemma part4 (k : Type) [Field k] [DecidableEq k] (seq : Nat → k)
    (hinj : ∀ i j : Nat, seq i = seq j → i = j)
    (n : Nat) (ls : List (Fin n → k))
    (hls : ∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) :
    ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0 := by
  induction ls with
  | nil => exact ⟨fun _ => 0, fun _ h => by cases h⟩
  | cons l rest ih =>
    rcases ih (fun l' hl' => hls l' (List.Mem.tail _ hl')) with ⟨w, hw⟩
    rcases hls l (List.Mem.head _) with ⟨v, hv⟩
    -- For each `l' ∈ l :: rest`, at most one `t : Nat` makes `finDot l' (w + seq t • v) = 0`.
    have hbad_one : ∀ l' ∈ l :: rest, ∃ B : List Nat,
        ∀ t : Nat, finDot l' (fun i => w i + seq t * v i) = 0 → t ∈ B := by
      intro l' hl'
      by_cases hlv : finDot l' v = 0
      · refine ⟨[], fun t ht => ?_⟩
        rw [finDot_add_right, finDot_smul_right, hlv, mul_zero, add_zero] at ht
        cases hl' with
        | head => exact absurd hlv hv
        | tail _ hmem => exact absurd ht (hw l' hmem)
      · by_cases hex : ∃ t₀ : Nat, seq t₀ = -(finDot l' w) * (finDot l' v)⁻¹
        · rcases hex with ⟨t₀, ht₀⟩
          refine ⟨[t₀], fun t ht => ?_⟩
          rw [finDot_add_right, finDot_smul_right] at ht
          have hseq : seq t = -(finDot l' w) * (finDot l' v)⁻¹ := by
            have h1 : seq t * finDot l' v = -(finDot l' w) := by
              have h2 := congrArg (-(finDot l' w) + ·) ht
              rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
              exact h2
            have h2 := congrArg (· * (finDot l' v)⁻¹) h1
            rw [mul_assoc, Field.mul_inv_cancel _ hlv, mul_one] at h2
            exact h2
          have heq : t = t₀ := hinj t t₀ (hseq.trans ht₀.symm)
          rw [heq]; exact List.Mem.head _
        · refine ⟨[], fun t ht => ?_⟩
          rw [finDot_add_right, finDot_smul_right] at ht
          have hseq : seq t = -(finDot l' w) * (finDot l' v)⁻¹ := by
            have h1 : seq t * finDot l' v = -(finDot l' w) := by
              have h2 := congrArg (-(finDot l' w) + ·) ht
              rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
              exact h2
            have h2 := congrArg (· * (finDot l' v)⁻¹) h1
            rw [mul_assoc, Field.mul_inv_cancel _ hlv, mul_one] at h2
            exact h2
          exact absurd ⟨t, hseq⟩ hex
    -- Collect all bad `t`s into one finite list `B_all`
    have hbad_all : ∀ L : List (Fin n → k),
        (∀ l' ∈ L, ∃ B : List Nat, ∀ t : Nat, finDot l' (fun i => w i + seq t * v i) = 0 → t ∈ B) →
        ∃ B : List Nat, ∀ l' ∈ L, ∀ t : Nat, finDot l' (fun i => w i + seq t * v i) = 0 → t ∈ B := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], fun _ h => by cases h⟩
      | cons a L ihL =>
        intro hL
        rcases hL a (List.Mem.head _) with ⟨Ba, hBa⟩
        rcases ihL (fun x hx => hL x (List.Mem.tail _ hx)) with ⟨BL, hBL⟩
        refine ⟨Ba ++ BL, fun l' hl' t ht => ?_⟩
        cases hl' with
        | head => exact List.mem_append_left BL (hBa t ht)
        | tail _ hmem => exact List.mem_append_right Ba (hBL l' hmem t ht)
    rcases hbad_all (l :: rest) hbad_one with ⟨B, hB⟩
    rcases exists_nat_avoid B with ⟨t, ht⟩
    exact ⟨fun i => w i + seq t * v i, fun l' hl' h0 => ht (hB l' hl' t h0)⟩

theorem OMA.solution : type_of% @OMA.S_mo_299062.main :=
  ⟨part1, part2, part3, part4⟩
