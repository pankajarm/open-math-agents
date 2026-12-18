import OMAStatements.S_mo_290977

open OMA.S_mo_290977

/-! ### Basic `finSum` and `altFinSum` helpers -/

private lemma finSum_congr {R : Type*} [Ring R] :
    ∀ {m : Nat} (f g : Fin m → R), (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSum, finSum_congr _ _ (fun i => h i.castSucc), h (Fin.last _)]

private lemma finSum_zero {R : Type*} [Ring R] :
    ∀ {m : Nat}, finSum (fun _ : Fin m => (0 : R)) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSum, finSum_zero]

private lemma finSum_const {R : Type*} [Ring R] (c : R) :
    ∀ (m : Nat), finSum (fun _ : Fin m => c) = (m : R) * c
  | 0 => by simp [finSum]
  | m + 1 => by
    simp only [finSum, finSum_const c m, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma finSum_add {R : Type*} [Ring R] :
    ∀ {m : Nat} (f g : Fin m → R),
      finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => by simp [finSum]
  | _ + 1, f, g => by
    simp only [finSum, finSum_add]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum (fun i => g i.castSucc)), add_assoc]

private lemma finSum_neg {R : Type*} [Ring R] :
    ∀ {m : Nat} (f : Fin m → R),
      finSum (fun i => -(f i)) = -(finSum f)
  | 0, _ => by simp [finSum]
  | _ + 1, f => by
    simp only [finSum, finSum_neg, neg_add_rev, add_comm]

private lemma mul_finSum {R : Type*} [Ring R] (c : R) :
    ∀ {m : Nat} (f : Fin m → R), c * finSum f = finSum (fun i => c * f i)
  | 0, _ => by simp [finSum]
  | _ + 1, f => by simp only [finSum, mul_add, mul_finSum c]

private lemma finSum_smul {n : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (g : Fin n) :
    ∀ {m : Nat} (f : Fin m → R),
      act.smul g (finSum f) = finSum (fun i => act.smul g (f i))
  | 0, _ => act.smul_zero g
  | _ + 1, f => by
    simp only [finSum, act.smul_add, finSum_smul act g]

private lemma finSum_swap {R : Type*} [Ring R] :
    ∀ {m k : Nat} (f : Fin m → Fin k → R),
      finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by simp [finSum, finSum_zero]
  | _ + 1, _, f => by
    change finSum (fun i => finSum (fun j => f i.castSucc j)) + finSum (fun j => f (Fin.last _) j) = _
    rw [finSum_swap, ← finSum_add]
    rfl

private lemma finSum_split_at {R : Type*} [Ring R] :
    ∀ {m : Nat} (f : Fin m → R) (k : Fin m),
      finSum f = f k + finSum (fun i => if i = k then 0 else f i)
  | 0, _, k => Fin.elim0 k
  | m + 1, f, k => by
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hrest : finSum (fun i : Fin m => if i.castSucc = Fin.last m then 0 else f i.castSucc) =
          finSum (fun i : Fin m => f i.castSucc) :=
        finSum_congr _ _ (fun i => by
          have hne : i.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
          rw [if_neg hne])
      rw [hrest, if_pos rfl, add_zero, add_comm]
    · have hklt : k.val < m := by
        have := k.isLt; have hne : k.val ≠ m := fun h => hk (Fin.ext h); omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have h1 : finSum (fun i : Fin m => if i.castSucc = k then 0 else f i.castSucc) =
          finSum (fun i : Fin m => if i = k' then 0 else f i.castSucc) :=
        finSum_congr _ _ (fun i => by
          by_cases hi : i = k'
          · subst hi; rw [if_pos hk_eq, if_pos rfl]
          · have hne : i.castSucc ≠ k := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
            rw [if_neg hne, if_neg hi])
      rw [h1, finSum_split_at (fun i => f i.castSucc) k', if_neg (Ne.symm hk), hk_eq, add_assoc]

private lemma finSum_bij {R : Type*} [Ring R] {n : Nat} (σ τ : Fin n → Fin n) (f : Fin n → R)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) :
    finSum (fun i => f (σ i)) = finSum f := by
  suffices h : ∀ (k : Nat) (P : Fin n → Bool),
      (∀ i : Fin n, P i = true → i.val < k) →
      finSum (fun i => if P (σ i) then f (σ i) else 0) =
      finSum (fun i => if P i then f i else 0) by
    simpa using h n (fun _ => true) (fun i _ => i.isLt)
  intro k
  induction k with
  | zero =>
    intro P hP
    have h1 : finSum (fun i => if P (σ i) then f (σ i) else 0) = finSum (fun _ : Fin n => (0 : R)) :=
      finSum_congr _ _ (fun i => by
        cases hps : P (σ i) with
        | false => rfl
        | true => exact absurd (hP (σ i) hps) (Nat.not_lt_zero _))
    have h2 : finSum (fun i => if P i then f i else 0) = finSum (fun _ : Fin n => (0 : R)) :=
      finSum_congr _ _ (fun i => by
        cases hp : P i with
        | false => rfl
        | true => exact absurd (hP i hp) (Nat.not_lt_zero _))
    rw [h1, h2]
  | succ k ih =>
    intro P hP
    by_cases hkn : k < n
    · let kf : Fin n := ⟨k, hkn⟩
      let P' : Fin n → Bool := fun i => if i = kf then false else P i
      have hP' : ∀ i : Fin n, P' i = true → i.val < k := by
        intro i hpi
        dsimp [P'] at hpi
        by_cases hik : i = kf
        · simp [hik] at hpi
        · simp [hik] at hpi
          have hlt := hP i hpi
          have hne : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
      have hih := ih P' hP'
      have hL : finSum (fun i => if P (σ i) then f (σ i) else 0) =
          (if P kf then f kf else 0) + finSum (fun i => if P' (σ i) then f (σ i) else 0) := by
        rw [finSum_split_at _ (τ kf), hστ kf]
        congr 1
        apply finSum_congr
        intro i
        by_cases hit : i = τ kf
        · subst hit; simp [P', hστ kf]
        · have hne : σ i ≠ kf := fun heq => hit (by rw [← hτσ i, heq])
          simp [hit, P', hne]
      have hR : finSum (fun i => if P i then f i else 0) =
          (if P kf then f kf else 0) + finSum (fun i => if P' i then f i else 0) := by
        rw [finSum_split_at _ kf]
        congr 1
        apply finSum_congr
        intro i
        by_cases hik : i = kf
        · simp [hik, P']
        · simp [hik, P']
      rw [hL, hR, hih]
    · apply ih P
      intro i hpi
      have := i.isLt; omega

private lemma finGroup_mul_right_inv {n : Nat} (G : FinGroup n) (a : Fin n) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) =
      G.mul (G.inv (G.inv a)) (G.inv a) := by
    rw [← G.mul_assoc (G.inv a) a (G.inv a), G.mul_left_inv, G.one_mul]
  rw [← G.mul_assoc (G.inv (G.inv a)) (G.inv a), G.mul_left_inv, G.one_mul] at h1
  exact h1

private lemma finGroup_mul_one {n : Nat} (G : FinGroup n) (a : Fin n) :
    G.mul a G.one = a := by
  rw [← G.mul_left_inv a, ← G.mul_assoc, finGroup_mul_right_inv, G.one_mul]

private lemma altFinSum_succ {R : Type*} [Ring R] {m : Nat} (f : Fin (m + 1) → R) :
    altFinSum f = f ⟨0, Nat.zero_lt_succ m⟩ - altFinSum (fun i : Fin m => f i.succ) := by
  -- Prove by induction on `m`!
  induction m with
  | zero =>
    simp [altFinSum, finSum, sub_eq_add_neg]
  | succ m ih =>
    dsimp only [altFinSum] at ih ⊢
    change finSum (fun j : Fin (m + 1) =>
        if j.castSucc.val % 2 = 0 then f j.castSucc else -(f j.castSucc)) +
      (if (Fin.last (m + 1)).val % 2 = 0 then f (Fin.last (m + 1)) else -(f (Fin.last (m + 1)))) =
      f ⟨0, Nat.zero_lt_succ (m + 1)⟩ -
      (finSum (fun i : Fin m => if i.castSucc.val % 2 = 0 then f i.succ.castSucc else -(f i.succ.castSucc)) +
        (if (Fin.last m).val % 2 = 0 then f (Fin.last m).succ else -(f (Fin.last m).succ)))
    have hshift : finSum (fun j : Fin (m + 1) =>
        if j.castSucc.val % 2 = 0 then f j.castSucc else -(f j.castSucc)) =
        f ⟨0, Nat.zero_lt_succ (m + 1)⟩ -
        finSum (fun i : Fin m => if i.val % 2 = 0 then f i.castSucc.succ else -(f i.castSucc.succ)) :=
      ih (fun j => f j.castSucc)
    rw [hshift]
    have hlast : (if (Fin.last (m + 1)).val % 2 = 0 then f (Fin.last (m + 1)) else -(f (Fin.last (m + 1)))) =
        -(if (Fin.last m).val % 2 = 0 then f (Fin.last m).succ else -(f (Fin.last m).succ)) := by
      have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      rw [hsucc]
      dsimp only [Fin.last]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        rw [if_neg h1, if_pos hm]
      · have h1 : (m + 1) % 2 = 0 := by omega
        rw [if_pos h1, if_neg hm, neg_neg]
    rw [hlast]
    have hcast_succ : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
    have hcongr : finSum (fun i : Fin m => if i.val % 2 = 0 then f i.castSucc.succ else -(f i.castSucc.succ)) =
        finSum (fun i : Fin m => if i.castSucc.val % 2 = 0 then f i.succ.castSucc else -(f i.succ.castSucc)) :=
      finSum_congr _ _ (fun i => by rw [hcast_succ]; rfl)
    rw [hcongr, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_assoc]
    congr 1
    exact add_comm _ _

/-! ### Part 1: Cochain complex, `H^0`, Reynolds -/

private lemma face_smul {n k : Nat} (G : FinGroup n) (g : Fin n) (j : Fin (k + 2))
    (x : Fin (k + 2) → Fin n) :
    face j (fun i => G.mul g (x i)) = fun i => G.mul g (face j x i) := by
  funext i; dsimp [face]

private lemma face_face_lt {n k : Nat} (x : Fin (k + 3) → Fin n)
    (i : Fin (k + 2)) (j : Fin (k + 3)) (hij : i.val < j.val) :
    face i (face j x) = face ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ x) := by
  funext t
  dsimp only [face]
  congr 1
  apply Fin.ext
  by_cases h1 : t.val < i.val
  · have h2 : t.val < j.val - 1 := by omega
    have h3 : t.val < j.val := by omega
    simp [h1, h2, h3]
  · by_cases h2 : t.val < j.val - 1
    · have h3 : t.val + 1 < j.val := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (t.val + 1 < j.val) := by omega
      have h4 : ¬ (t.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

private lemma diff_diff_zero {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) :
    diff (diff f) = fun _ => 0 := by
  funext x
  dsimp only [diff, altFinSum]
  -- Pair `(j, i)` with `i < j` against `(i, j - 1)` which have opposite signs!
  let F : Fin (k + 3) → Fin (k + 2) → R := fun j i =>
    let s := if (j.val + i.val) % 2 = 0 then f (face i (face j x)) else -(f (face i (face j x)))
    s
  have hL : finSum (fun j : Fin (k + 3) =>
      if j.val % 2 = 0 then finSum (fun i : Fin (k + 2) => if i.val % 2 = 0 then f (face i (face j x)) else -(f (face i (face j x))))
      else -(finSum (fun i : Fin (k + 2) => if i.val % 2 = 0 then f (face i (face j x)) else -(f (face i (face j x)))))) =
      finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => F j i)) := by
    apply finSum_congr
    intro j
    by_cases hj : j.val % 2 = 0
    · rw [if_pos hj]
      apply finSum_congr
      intro i
      dsimp only [F]
      by_cases hi : i.val % 2 = 0
      · rw [if_pos hi, if_pos (by omega)]
      · rw [if_neg hi, if_neg (by omega)]
    · rw [if_neg hj, ← finSum_neg]
      apply finSum_congr
      intro i
      dsimp only [F]
      by_cases hi : i.val % 2 = 0
      · rw [if_pos hi, if_neg (by omega)]
      · rw [if_neg hi, neg_neg, if_pos (by omega)]
  rw [hL]
  -- Split `F j i` into `i < j` and `j ≤ i`
  have hsplit : finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => F j i)) =
      finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => if i.val < j.val then F j i else 0)) +
      finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => if i.val < j.val then 0 else F j i)) := by
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rw [← finSum_add]
    apply finSum_congr
    intro i
    split <;> simp
  rw [hsplit]
  -- Show the first double sum is the negative of the second double sum!
  have hneg_eq : finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => if i.val < j.val then F j i else 0)) =
      -(finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => if i.val < j.val then 0 else F j i))) := by
    rw [finSum_swap]
    rw [← finSum_neg]
    -- Outer sum on LHS is over `i : Fin (k + 2)`, inner over `j : Fin (k + 3)`.
    -- On RHS, outer sum is over `j' : Fin (k + 3)`, inner over `i' : Fin (k + 2)`.
    -- For `i : Fin (k + 2)` and `j : Fin (k + 3)`:
    -- `(i, j)` with `i < j` corresponds to `(j' = i.castSucc, i' = j - 1)` with `¬ (i' < j')`!
    -- Even simpler: map `Fin (k + 3)` on RHS: `j' = Fin.last (k + 2)` has `i' < j'` ALWAYS, so term is `0`!
    have hr_last : finSum (fun j' : Fin (k + 3) =>
        -(finSum (fun i' : Fin (k + 2) => if i'.val < j'.val then 0 else F j' i'))) =
        finSum (fun i : Fin (k + 2) =>
        -(finSum (fun i' : Fin (k + 2) => if i'.val < i.val then 0 else F i.castSucc i'))) := by
      change finSum (fun i : Fin (k + 2) =>
          -(finSum (fun i' : Fin (k + 2) => if i'.val < i.castSucc.val then 0 else F i.castSucc i'))) +
        -(finSum (fun i' : Fin (k + 2) => if i'.val < (Fin.last (k + 2)).val then 0 else F (Fin.last (k + 2)) i')) = _
      have h0 : finSum (fun i' : Fin (k + 2) => if i'.val < (Fin.last (k + 2)).val then 0 else F (Fin.last (k + 2)) i') = 0 := by
        rw [finSum_congr _ (fun _ => (0 : R)) (fun i' => if_pos (by dsimp [Fin.last]; exact i'.isLt)), finSum_zero]
      rw [h0, neg_zero, add_zero]
      rfl
    rw [hr_last]
    apply finSum_congr
    intro i
    rw [← finSum_neg]
    have hl_shift : ∀ (m : Nat) (g : Fin (m + 1) → R), g 0 = 0 →
        finSum g = finSum (fun t : Fin m => g t.succ) := by
      intro m g hg0
      induction m with
      | zero => simp [finSum, hg0]
      | succ m ih =>
        change finSum (fun t : Fin (m + 1) => g t.castSucc) + g (Fin.last (m + 1)) =
          finSum (fun t : Fin m => g t.castSucc.succ) + g (Fin.last m).succ
        rw [ih (fun t => g t.castSucc) hg0]
        rfl
    rw [hl_shift (k + 2) (fun j => if i.val < j.val then F j i else 0) (if_neg (Nat.not_lt_zero _))]
    apply finSum_congr
    intro i'
    by_cases hlt : i'.val < i.val
    · rw [if_neg (by dsimp [Fin.succ]; omega), if_pos hlt, neg_zero]
    · rw [if_pos (by dsimp [Fin.succ]; omega), if_neg hlt]
      dsimp only [F]
      have hff : face i (face i'.succ x) = face i' (face i.castSucc x) := by
        have h := face_face_lt x i i'.succ (by dsimp [Fin.succ]; omega)
        have h1 : (⟨i'.succ.val - 1, by dsimp [Fin.succ]; omega⟩ : Fin (k + 2)) = i' := Fin.ext rfl
        have h2 : (⟨i.val, by omega⟩ : Fin (k + 3)) = i.castSucc := Fin.ext rfl
        rw [h1, h2] at h
        exact h
      rw [hff]
      by_cases hp : (i'.succ.val + i.val) % 2 = 0
      · have hp2 : (i.castSucc.val + i'.val) % 2 ≠ 0 := by dsimp [Fin.succ, Fin.castSucc] at hp ⊢; omega
        rw [if_pos hp, if_neg hp2, neg_neg]
      · have hp2 : (i.castSucc.val + i'.val) % 2 = 0 := by dsimp [Fin.succ, Fin.castSucc] at hp ⊢; omega
        rw [if_neg hp, if_pos hp2]
  rw [hneg_eq, neg_add_cancel]

private lemma diff_deg0 {n : Nat} {R : Type*} [Ring R] (b : HomogCochain n 0 R)
    (x : Fin 2 → Fin n) :
    diff b x = b (fun _ => x ⟨1, by omega⟩) - b (fun _ => x ⟨0, by omega⟩) := by
  dsimp only [diff, altFinSum, finSum]
  have h0 : ((Fin.last 0).castSucc).val % 2 = 0 := rfl
  have h1 : (Fin.last 1).val % 2 ≠ 0 := by decide
  rw [if_pos h0, if_neg h1, zero_add, ← sub_eq_add_neg]
  congr 1
  · congr 1; funext i; have : i = 0 := Fin.ext (by omega); subst this; rfl
  · congr 1; funext i; have : i = 0 := Fin.ext (by omega); subst this; rfl

private lemma part1 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R) :
    (∀ (k : Nat) (f : HomogCochain n k R),
      (IsEquiv act f → IsEquiv act (diff f)) ∧
      diff (diff f) = fun _ => 0) ∧
    (∀ f : HomogCochain n 0 R,
      (IsEquiv act f ∧ diff f = fun _ => 0) ↔
        ∃ r : R, (∀ g, act.smul g r = r) ∧ f = fun _ => r) ∧
    (∀ invN : R, invN * (n : R) = 1 → (∀ g, act.smul g invN = invN) →
      ∀ r : R,
        (∀ g, act.smul g (reynolds act invN r) = reynolds act invN r) ∧
        ((∀ g, act.smul g r = r) → reynolds act invN r = r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k f
    refine ⟨?_, diff_diff_zero f⟩
    intro heq g x
    dsimp only [diff, altFinSum]
    rw [finSum_smul]
    apply finSum_congr
    intro j
    rw [face_smul, heq]
    split
    · rfl
    · exact (act.smul_neg g _).symm
  · intro f
    constructor
    · rintro ⟨heq, hdiff⟩
      refine ⟨f (fun _ => G.one), ?_, ?_⟩
      · intro g
        have h0 : diff f (fun i : Fin 2 => if i.val = 0 then G.one else g) = 0 := congrFun hdiff _
        rw [diff_deg0] at h0
        simp only [if_true, (by decide : ¬ (1 = 0)), if_false] at h0
        have hfg : f (fun _ => g) = f (fun _ => G.one) := by
          have := congrArg (· + f (fun _ => G.one)) h0
          simpa [sub_add_cancel] using this
        have hg1 : (fun _ : Fin 1 => G.mul g G.one) = fun _ => g := funext fun _ => finGroup_mul_one G g
        have heq1 := heq g (fun _ => G.one)
        rw [hg1, hfg] at heq1
        exact heq1.symm
      · funext x
        have hx : x = fun _ => x 0 := funext fun i => by
          have : i = 0 := Fin.ext (by omega)
          rw [this]
        rw [hx]
        have h0 : diff f (fun i : Fin 2 => if i.val = 0 then G.one else x 0) = 0 := congrFun hdiff _
        rw [diff_deg0] at h0
        simp only [if_true, (by decide : ¬ (1 = 0)), if_false] at h0
        have := congrArg (· + f (fun _ => G.one)) h0
        simpa [sub_add_cancel] using this
    · rintro ⟨r, hinv, rfl⟩
      refine ⟨fun g _ => (hinv g).symm, ?_⟩
      funext x
      simp [diff, altFinSum, finSum]
  · intro invN hinvN hact_inv r
    refine ⟨?_, ?_⟩
    · intro g
      dsimp only [reynolds]
      rw [act.smul_ring_mul, hact_inv g, finSum_smul]
      congr 1
      have hcongr : finSum (fun h : Fin n => act.smul g (act.smul h r)) =
          finSum (fun h : Fin n => act.smul (G.mul g h) r) :=
        finSum_congr _ _ (fun h => (act.smul_mul g h r).symm)
      rw [hcongr]
      exact finSum_bij (G.mul g) (G.mul (G.inv g)) (fun h => act.smul h r)
        (fun h => by rw [← G.mul_assoc, finGroup_mul_right_inv, G.one_mul])
        (fun h => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    · intro hinv
      dsimp only [reynolds]
      rw [finSum_congr _ (fun _ => r) hinv, finSum_const, ← mul_assoc, hinvN, one_mul]

/-! ### Part 2: Tame vanishing `H^{k+1}(G, R) = 0` -/

private def prependFin {n k : Nat} (g : Fin n) (x : Fin (k + 1) → Fin n) : Fin (k + 2) → Fin n :=
  fun i => if h : i.val = 0 then g else x ⟨i.val - 1, by omega⟩

private lemma part2 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (invN : R) (hinvN : invN * (n : R) = 1) (hact_inv : ∀ g, act.smul g invN = invN)
    (k : Nat) (f : HomogCochain n (k + 1) R)
    (heq : IsEquiv act f) (hdiff : diff f = fun _ => 0) :
    ∃ h : HomogCochain n k R, IsEquiv act h ∧ diff h = f := by
  let h : HomogCochain n k R := fun x => invN * finSum (fun g : Fin n => f (prependFin g x))
  refine ⟨h, ?_, ?_⟩
  · intro g x
    dsimp only [h]
    rw [act.smul_ring_mul, hact_inv g, finSum_smul]
    congr 1
    have hbij := finSum_bij (G.mul g) (G.mul (G.inv g))
      (fun u => f (prependFin u (fun i => G.mul g (x i))))
      (fun u => by rw [← G.mul_assoc, finGroup_mul_right_inv, G.one_mul])
      (fun u => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
    rw [← hbij]
    apply finSum_congr
    intro u
    have hprep : prependFin (G.mul g u) (fun i => G.mul g (x i)) =
        fun i => G.mul g (prependFin u x i) := by
      funext i; dsimp only [prependFin]; split <;> rfl
    rw [hprep, heq]
  · funext y
    dsimp only [diff, h]
    have hpull : altFinSum (fun j : Fin (k + 2) => invN * finSum (fun g : Fin n => f (prependFin g (face j y)))) =
        invN * finSum (fun g : Fin n => altFinSum (fun j : Fin (k + 2) => f (prependFin g (face j y)))) := by
      dsimp only [altFinSum]
      have h1 : finSum (fun j : Fin (k + 2) =>
          if j.val % 2 = 0 then invN * finSum (fun g : Fin n => f (prependFin g (face j y)))
          else -(invN * finSum (fun g : Fin n => f (prependFin g (face j y))))) =
          finSum (fun j : Fin (k + 2) => finSum (fun g : Fin n =>
            invN * (if j.val % 2 = 0 then f (prependFin g (face j y)) else -(f (prependFin g (face j y)))))) := by
        apply finSum_congr
        intro j
        by_cases hj : j.val % 2 = 0
        · rw [if_pos hj, mul_finSum]
          exact finSum_congr _ _ (fun g => by rw [if_pos hj])
        · rw [if_neg hj, mul_finSum, ← finSum_neg]
          exact finSum_congr _ _ (fun g => by rw [if_neg hj, mul_neg])
      rw [h1, finSum_swap, mul_finSum]
      exact finSum_congr _ _ (fun g => (mul_finSum invN _).symm)
    rw [hpull]
    have hinner : ∀ g : Fin n, altFinSum (fun j : Fin (k + 2) => f (prependFin g (face j y))) = f y := by
      intro g
      have h0 : diff f (prependFin g y) = 0 := congrFun hdiff (prependFin g y)
      dsimp only [diff] at h0
      rw [altFinSum_succ] at h0
      have hface0 : face ⟨0, Nat.zero_lt_succ (k + 2)⟩ (prependFin (k := k + 1) g y) = y := by
        funext i; dsimp [face, prependFin]
      have hfacesucc : ∀ j : Fin (k + 2), face j.succ (prependFin (k := k + 1) g y) = prependFin g (face j y) := by
        intro j; funext i
        dsimp only [face, prependFin]
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0, if_pos (by dsimp [Fin.succ]; omega), dif_pos (by dsimp [Fin.castSucc]; omega)]
        · rw [dif_neg hi0]
          by_cases hij : i.val < j.succ.val
          · have h1 : i.val - 1 < j.val := by dsimp [Fin.succ] at hij; omega
            rw [if_pos hij, dif_neg (by dsimp [Fin.castSucc]; omega), if_pos h1]
            rfl
          · have h1 : ¬ (i.val - 1 < j.val) := by dsimp [Fin.succ] at hij; omega
            rw [if_neg hij, dif_neg (by dsimp [Fin.succ]; omega), if_neg h1]
            apply congrArg y; apply Fin.ext; dsimp [Fin.succ]; omega
      rw [hface0] at h0
      have hcongr : altFinSum (fun j : Fin (k + 2) => f (face j.succ (prependFin g y))) =
          altFinSum (fun j : Fin (k + 2) => f (prependFin g (face j y))) := by
        dsimp only [altFinSum]
        exact finSum_congr _ _ (fun j => by rw [hfacesucc j])
      rw [hcongr] at h0
      have := congrArg (· + altFinSum (fun j : Fin (k + 2) => f (prependFin g (face j y)))) h0
      simpa [sub_add_cancel] using this.symm
    rw [finSum_congr _ (fun _ => f y) hinner, finSum_const, ← mul_assoc, hinvN, one_mul]

/-! ### Part 3: Deformation-theoretic obstruction `H^1(G, I)` -/

private lemma diff_deg1 {n : Nat} {R : Type*} [Ring R] (c : HomogCochain n 1 R)
    (x : Fin 3 → Fin n) :
    diff c x = c (face ⟨0, by omega⟩ x) - c (face ⟨1, by omega⟩ x) + c (face ⟨2, by omega⟩ x) := by
  dsimp only [diff, altFinSum, finSum]
  have h0 : ((Fin.last 0).castSucc.castSucc).val % 2 = 0 := rfl
  have h1 : ((Fin.last 1).castSucc).val % 2 ≠ 0 := by decide
  have h2 : (Fin.last 2).val % 2 = 0 := rfl
  rw [if_pos h0, if_neg h1, if_pos h2, zero_add, ← sub_eq_add_neg]
  rfl

private lemma ring_cancel3 {R : Type*} [Ring R] (a b c : R) :
    (c - b) - (c - a) + (b - a) = 0 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
      add_assoc (c + -b), ← add_assoc (a + -c) b (-a), add_comm (a + -c) b,
      ← add_assoc (c + -b) (b + (a + -c)) (-a), ← add_assoc (c + -b) b (a + -c),
      add_assoc c (-b) b, neg_add_cancel, add_zero,
      add_assoc c, add_comm a (-c), add_assoc (-c) a (-a), add_neg_cancel, add_zero, add_neg_cancel]

private lemma part3 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (I : R → Prop) (_hI0 : I 0) (hIadd : ∀ a b, I a → I b → I (a + b))
    (hIneg : ∀ a, I a → I (-a)) (hIsmul : ∀ g a, I a → I (act.smul g a))
    (r : R) (hr : ∀ g, I (act.smul g r - r)) :
    IsEquiv act (connectingCocycle act r) ∧
    diff (connectingCocycle act r) = (fun _ => 0) ∧
    (∀ x, I (connectingCocycle act r x)) ∧
    ((∃ r' : R, I (r' - r) ∧ ∀ g, act.smul g r' = r') ↔
      ∃ b : HomogCochain n 0 R,
        IsEquiv act b ∧ (∀ x, I (b x)) ∧ diff b = connectingCocycle act r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x
    dsimp only [connectingCocycle]
    rw [act.smul_mul, act.smul_mul, sub_eq_add_neg, sub_eq_add_neg, act.smul_add, act.smul_neg]
  · funext x
    rw [diff_deg1]
    exact ring_cancel3 (act.smul (x ⟨0, by omega⟩) r) (act.smul (x ⟨1, by omega⟩) r) (act.smul (x ⟨2, by omega⟩) r)
  · intro x
    dsimp only [connectingCocycle]
    have h1 := hr (x ⟨1, by omega⟩)
    have h0 := hIneg _ (hr (x ⟨0, by omega⟩))
    have heq : act.smul (x ⟨1, by omega⟩) r - act.smul (x ⟨0, by omega⟩) r =
        (act.smul (x ⟨1, by omega⟩) r - r) + -(act.smul (x ⟨0, by omega⟩) r - r) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg,
          add_assoc, ← add_assoc (-r) r, neg_add_cancel, zero_add]
    rw [heq]
    exact hIadd _ _ h1 h0
  · constructor
    · rintro ⟨r', hr'I, hr'inv⟩
      let b : HomogCochain n 0 R := fun x => act.smul (x 0) (r - r')
      refine ⟨b, ?_, ?_, ?_⟩
      · intro g x
        dsimp only [b]
        exact act.smul_mul g (x 0) (r - r')
      · intro x
        dsimp only [b]
        have hneg : r - r' = -(r' - r) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
        rw [hneg]
        exact hIsmul _ _ (hIneg _ hr'I)
      · funext x
        rw [diff_deg0]
        dsimp only [b, connectingCocycle]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, act.smul_add, act.smul_neg,
            act.smul_add, act.smul_neg, hr'inv, hr'inv, neg_add_rev, neg_neg,
            add_assoc, ← add_assoc (-r') r', neg_add_cancel, zero_add]
    · rintro ⟨b, hbeq, hbI, hbdiff⟩
      refine ⟨r - b (fun _ => G.one), ?_, ?_⟩
      · have heq : r - b (fun _ => G.one) - r = -(b (fun _ => G.one)) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm r, add_assoc, add_neg_cancel, add_zero]
        rw [heq]
        exact hIneg _ (hbI _)
      · intro g
        have h0 := congrFun hbdiff (fun i : Fin 2 => if i.val = 0 then G.one else g)
        rw [diff_deg0] at h0
        dsimp only [connectingCocycle] at h0
        simp only [if_true, (by decide : ¬ (1 = 0)), if_false, act.smul_one] at h0
        have hbg : b (fun _ => g) = act.smul g (b (fun _ => G.one)) := by
          have hg1 : (fun _ : Fin 1 => G.mul g G.one) = fun _ => g := funext fun _ => finGroup_mul_one G g
          have heq1 := hbeq g (fun _ => G.one)
          rwa [hg1] at heq1
        rw [hbg, sub_eq_add_neg, sub_eq_add_neg] at h0
        rw [sub_eq_add_neg, act.smul_add, act.smul_neg]
        have h1 := congrArg (· + -(act.smul g (b (fun _ => G.one))) + r) h0
        have hL : (act.smul g (b (fun _ => G.one)) + -(b (fun _ => G.one))) +
            -(act.smul g (b (fun _ => G.one))) + r = r + -(b (fun _ => G.one)) := by
          rw [add_comm (act.smul g (b (fun _ => G.one))), add_assoc (-(b (fun _ => G.one))),
              add_neg_cancel, add_zero, add_comm]
        have hR : (act.smul g r + -r) + -(act.smul g (b (fun _ => G.one))) + r =
            act.smul g r + -(act.smul g (b (fun _ => G.one))) := by
          rw [add_assoc (act.smul g r), add_assoc (act.smul g r), add_comm (-r), add_assoc,
              neg_add_cancel, add_zero]
        rw [hL, hR] at h1
        exact h1.symm

/-! ### Part 4: Wild characteristic non-vanishing `H^1(C_p, R) ≠ 0` -/

private lemma part4 (p : Nat) (hp : 2 ≤ p) {R : Type*} [Ring R]
    (hp0 : (p : R) = 0) (h10 : (1 : R) ≠ 0) :
    let G := cyclicGroup p hp
    let act := trivialAction G R
    ∃ c : HomogCochain p 1 R,
      IsEquiv act c ∧ diff c = (fun _ => 0) ∧
      ∀ b : HomogCochain p 0 R, IsEquiv act b → diff b ≠ c := by
  intro G act
  let c : HomogCochain p 1 R := fun x => ((x ⟨1, by omega⟩).val : R) - ((x ⟨0, by omega⟩).val : R)
  have hmul_zero : ∀ q : Nat, ((p * q : Nat) : R) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Nat.cast_add, ih, hp0, add_zero]
  have hcast_mod : ∀ a : Nat, ((a % p : Nat) : R) = (a : R) := by
    intro a
    have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
    have h1 := congrArg (fun n : Nat => (n : R)) hdiv
    rw [Nat.cast_add, hmul_zero, zero_add] at h1
    exact h1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro g x
    dsimp only [c, act, trivialAction, G, cyclicGroup]
    rw [hcast_mod, hcast_mod, Nat.cast_add, Nat.cast_add, sub_eq_add_neg, sub_eq_add_neg,
        neg_add_rev, add_assoc (g.val : R), add_comm ((x ⟨1, by omega⟩).val : R),
        add_assoc, ← add_assoc (g.val : R), add_comm (g.val : R) (-((x ⟨0, by omega⟩).val : R)),
        add_assoc (-((x ⟨0, by omega⟩).val : R)), ← add_assoc (g.val : R), add_neg_cancel,
        zero_add, add_comm]
  · funext x
    rw [diff_deg1]
    exact ring_cancel3 ((x ⟨0, by omega⟩).val : R) ((x ⟨1, by omega⟩).val : R) ((x ⟨2, by omega⟩).val : R)
  · intro b hbeq hdiff
    have hconst : ∀ g : Fin p, b (fun _ => g) = b (fun _ => G.one) := fun g => by
      have hg1 : (fun _ : Fin 1 => G.mul g G.one) = fun _ => g := funext fun _ => finGroup_mul_one G g
      have heq1 := hbeq g (fun _ => G.one)
      rwa [hg1] at heq1
    have h0 := congrFun hdiff (fun i : Fin 2 => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    rw [diff_deg0] at h0
    dsimp only [c] at h0
    simp only [if_true, (by decide : ¬ (1 = 0)), if_false] at h0
    rw [hconst ⟨1, by omega⟩, hconst ⟨0, by omega⟩, sub_self, Nat.cast_one, Nat.cast_zero,
        sub_eq_add_neg, neg_zero, add_zero] at h0
    exact h10 h0.symm

theorem OMA.solution : type_of% @OMA.S_mo_290977.main :=
  ⟨fun G act => part1 G act,
   fun G act invN hinvN hact k f heq hdiff => part2 G act invN hinvN hact k f heq hdiff,
   fun G act I h0 hadd hneg hsmul r hr => part3 G act I h0 hadd hneg hsmul r hr,
   fun p hp _ _ hp0 h10 => part4 p hp hp0 h10⟩
