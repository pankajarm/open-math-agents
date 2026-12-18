import OMAStatements.S_mo_491809

namespace OMA.S_mo_491809

/-! ## Helper Lemmas on `vecMax`, `vecSum`, `natSum`, `natProd` -/

private theorem le_vecMax {k : Nat} (xs : Fin k → Nat) (i : Fin k) : xs i ≤ vecMax xs := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [vecMax]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j =>
      exact Nat.le_trans (ih (fun r => xs ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) j)
        (Nat.le_max_right _ _)

private theorem vecMax_le {k : Nat} {xs : Fin k → Nat} {B : Nat} (h : ∀ i, xs i ≤ B) :
    vecMax xs ≤ B := by
  induction k with
  | zero => simp [vecMax]
  | succ k ih =>
    simp only [vecMax]
    exact Nat.max_le.mpr ⟨h ⟨0, Nat.zero_lt_succ k⟩,
      ih (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)⟩

private theorem vecMax_vecCons {k : Nat} (a : Nat) (xs : Fin k → Nat) :
    vecMax (vecCons a xs) = max a (vecMax xs) := by
  simp only [vecMax, vecCons]

private theorem vecMax_const_one (n : Nat) : vecMax (fun _ : Fin 1 => n) = n := by
  simp [vecMax]

private theorem le_vecSum {k : Nat} (xs : Fin k → Nat) (i : Fin k) : xs i ≤ vecSum xs := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [vecSum]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ j =>
      exact Nat.le_trans (ih (fun r => xs ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) j)
        (Nat.le_add_left _ _)

private theorem vecSum_const_one (n : Nat) : vecSum (fun _ : Fin 1 => n) = n := by
  simp [vecSum]

private theorem natSum_le_mul (f : Nat → Nat) (b M : Nat) (h : ∀ y, y < b → f y ≤ M) :
    natSum f b ≤ b * M := by
  induction b with
  | zero => simp [natSum]
  | succ b ih =>
    simp only [natSum]
    have h1 := ih (fun y hy => h y (Nat.lt_succ_of_lt hy))
    have h2 := h b (Nat.lt_succ_self b)
    have h3 : (b + 1) * M = b * M + M := Nat.succ_mul b M
    omega

private theorem natProd_le_pow (f : Nat → Nat) (b M : Nat) (h : ∀ y, y < b → f y ≤ M) :
    natProd f b ≤ M ^ b := by
  induction b with
  | zero => simp [natProd]
  | succ b ih =>
    simp only [natProd, Nat.pow_succ]
    exact Nat.mul_le_mul (ih (fun y hy => h y (Nat.lt_succ_of_lt hy))) (h b (Nat.lt_succ_self b))

/-! ## Part 1: Kalmár Elementary Functions vs. Superexponential Tower -/

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem sq_lt_two_pow_add_two (n : Nat) : n * n < 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        let m := n + 1 + 1
        have ih' : m * m < 2 ^ (m + 2) := ih
        have h1 : 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 := Nat.pow_succ 2 (m + 2)
        have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        have h3 : 2 * m ≤ m * m := by
          have hm : 2 ≤ m := by omega
          exact Nat.mul_le_mul_right m hm
        change (m + 1) * (m + 1) < 2 ^ (m + 1 + 2)
        omega

private theorem two_mul_lt_two_pow_add_two (n : Nat) : 2 * n < 2 ^ (n + 2) := by
  have h1 := lt_two_pow (n + 2)
  have h2 : 2 ^ (n + 2) = 2 ^ n * 4 := Nat.pow_add 2 n 2
  have h3 := lt_two_pow n
  omega

private theorem tower_mono_right (h : Nat) {a b : Nat} (hab : a ≤ b) :
    tower h a ≤ tower h b := by
  induction h with
  | zero => exact hab
  | succ h ih =>
    simp only [tower]
    exact Nat.pow_le_pow_right (by decide) ih

private theorem tower_lt_succ (h n : Nat) : tower h n < tower (h + 1) n := by
  simp only [tower]
  exact lt_two_pow (tower h n)

private theorem tower_mono_left {h1 h2 : Nat} (hh : h1 ≤ h2) (n : Nat) :
    tower h1 n ≤ tower h2 n := by
  induction hh with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (tower_lt_succ _ n))

private theorem tower_add (h1 h2 n : Nat) : tower (h1 + h2) n = tower h1 (tower h2 n) := by
  induction h1 with
  | zero => simp [tower]
  | succ h1 ih =>
    rw [Nat.succ_add]
    simp only [tower, ih]

private theorem tower_ge_base (h n : Nat) : n ≤ tower h n := by
  have := tower_mono_left (Nat.zero_le h) n
  simpa [tower] using this

private theorem elem_bound (k : Nat) (e : ElemExpr k) :
    ∃ h : Nat, ∀ xs : Fin k → Nat, evalElem e xs < tower h (vecMax xs + 2) := by
  induction e with
  | zero k =>
    exact ⟨0, fun xs => by simp [evalElem, tower]⟩
  | succ =>
    refine ⟨0, fun xs => ?_⟩
    simp only [evalElem, tower]
    have h := le_vecMax xs ⟨0, Nat.zero_lt_succ 0⟩
    omega
  | proj i =>
    refine ⟨0, fun xs => ?_⟩
    simp only [evalElem, tower]
    have h := le_vecMax xs i
    omega
  | add =>
    refine ⟨1, fun xs => ?_⟩
    simp only [evalElem, tower]
    have h0 := le_vecMax xs ⟨0, by decide⟩
    have h1 := le_vecMax xs ⟨1, by decide⟩
    have h2 := two_mul_lt_two_pow_add_two (vecMax xs)
    omega
  | sub =>
    refine ⟨0, fun xs => ?_⟩
    simp only [evalElem, tower]
    have h0 := le_vecMax xs ⟨0, by decide⟩
    omega
  | mul =>
    refine ⟨1, fun xs => ?_⟩
    simp only [evalElem, tower]
    have h0 := le_vecMax xs ⟨0, by decide⟩
    have h1 := le_vecMax xs ⟨1, by decide⟩
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h0 h1) (sq_lt_two_pow_add_two (vecMax xs))
  | @comp m k g fs ihg ihfs =>
    rcases ihg with ⟨hg, hgb⟩
    have hmax : ∃ H : Nat, ∀ i : Fin m, ∀ xs : Fin k → Nat,
        evalElem (fs i) xs < tower H (vecMax xs + 2) := by
      have haux : ∀ (r : Nat) (hr : r ≤ m), ∃ H : Nat, ∀ i : Fin m, i.val < r →
          ∀ xs : Fin k → Nat, evalElem (fs i) xs < tower H (vecMax xs + 2) := by
        intro r
        induction r with
        | zero => intro _; exact ⟨0, fun i hi => by omega⟩
        | succ r ihr =>
          intro hr
          rcases ihr (by omega) with ⟨H1, hH1⟩
          rcases ihfs ⟨r, hr⟩ with ⟨H2, hH2⟩
          refine ⟨max H1 H2, fun i hi xs => ?_⟩
          by_cases heq : i.val = r
          · have hi' : i = ⟨r, hr⟩ := Fin.ext heq
            subst hi'
            exact Nat.lt_of_lt_of_le (hH2 xs) (tower_mono_left (Nat.le_max_right H1 H2) _)
          · exact Nat.lt_of_lt_of_le (hH1 i (by omega) xs)
              (tower_mono_left (Nat.le_max_left H1 H2) _)
      rcases haux m (Nat.le_refl m) with ⟨H, hH⟩
      exact ⟨H, fun i xs => hH i i.isLt xs⟩
    rcases hmax with ⟨H, hH⟩
    refine ⟨hg + (H + 2), fun xs => ?_⟩
    have hvm : vecMax (fun i => evalElem (fs i) xs) ≤ tower H (vecMax xs + 2) :=
      vecMax_le (fun i => Nat.le_of_lt (hH i xs))
    have hstep : vecMax (fun i => evalElem (fs i) xs) + 2 ≤ tower (H + 2) (vecMax xs + 2) := by
      have h1 : tower H (vecMax xs + 2) < tower (H + 1) (vecMax xs + 2) := tower_lt_succ H _
      have h2 : tower (H + 1) (vecMax xs + 2) < tower (H + 2) (vecMax xs + 2) := tower_lt_succ (H + 1) _
      omega
    rw [tower_add]
    exact Nat.lt_of_lt_of_le (hgb (fun i => evalElem (fs i) xs)) (tower_mono_right hg hstep)
  | @bsum k bound body ihb ihbody =>
    rcases ihb with ⟨hb, hbb⟩
    rcases ihbody with ⟨hbd, hbdb⟩
    let H := max hb hbd
    let K := hbd + (H + 1)
    refine ⟨K + 2, fun xs => ?_⟩
    simp only [evalElem]
    let T := tower H (vecMax xs + 2)
    have hbound : evalElem bound xs < T :=
      Nat.lt_of_lt_of_le (hbb xs) (tower_mono_left (Nat.le_max_left hb hbd) _)
    have hterm : ∀ y, y < evalElem bound xs →
        evalElem body (vecCons y xs) ≤ tower K (vecMax xs + 2) := by
      intro y hy
      have h1 : evalElem body (vecCons y xs) < tower hbd (vecMax (vecCons y xs) + 2) :=
        hbdb (vecCons y xs)
      have h2 : vecMax (vecCons y xs) + 2 ≤ tower (H + 1) (vecMax xs + 2) := by
        rw [vecMax_vecCons]
        have hlt : max y (vecMax xs) < T := by
          have : vecMax xs < T := Nat.lt_of_lt_of_le (by omega) (tower_ge_base H (vecMax xs + 2))
          exact Nat.max_lt.mpr ⟨Nat.lt_trans hy hbound, this⟩
        have hstep : T + 1 ≤ 2 ^ T := by have := lt_two_pow T; omega
        have : tower (H + 1) (vecMax xs + 2) = 2 ^ T := rfl
        omega
      have h3 : tower hbd (vecMax (vecCons y xs) + 2) ≤ tower K (vecMax xs + 2) := by
        rw [tower_add]
        exact tower_mono_right hbd h2
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h3)
    have hsum := natSum_le_mul (fun y => evalElem body (vecCons y xs)) (evalElem bound xs)
      (tower K (vecMax xs + 2)) hterm
    have hTle : T ≤ tower K (vecMax xs + 2) := tower_mono_left (by omega) _
    have hmul : evalElem bound xs * tower K (vecMax xs + 2) ≤
        tower K (vecMax xs + 2) * tower K (vecMax xs + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt hbound) hTle)
    have hsq : tower K (vecMax xs + 2) * tower K (vecMax xs + 2) <
        tower (K + 2) (vecMax xs + 2) := by
      have h1 := sq_lt_two_pow_add_two (tower K (vecMax xs + 2))
      have h2 : tower K (vecMax xs + 2) + 2 ≤ 2 ^ tower K (vecMax xs + 2) := by
        have hge2 : 2 ≤ tower K (vecMax xs + 2) :=
          Nat.le_trans (by omega) (tower_ge_base K (vecMax xs + 2))
        have h3 := sq_lt_two_pow_add_two (tower K (vecMax xs + 2))
        -- For t ≥ 2: t + 2 ≤ 2^t
        have hle : ∀ t, 2 ≤ t → t + 2 ≤ 2 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => omega
            | succ t =>
              cases t with
              | zero => decide
              | succ t =>
                have ih := iht (by omega)
                have hp : 2 ^ (t + 2 + 1) = 2 ^ (t + 2) * 2 := Nat.pow_succ 2 (t + 2)
                omega
        exact hle _ hge2
      have h3 : 2 ^ (tower K (vecMax xs + 2) + 2) ≤ 2 ^ (2 ^ tower K (vecMax xs + 2)) :=
        Nat.pow_le_pow_right (by decide) h2
      exact Nat.lt_of_lt_of_le h1 h3
    exact Nat.lt_of_le_of_lt (Nat.le_trans hsum hmul) hsq
  | @bprod k bound body ihb ihbody =>
    rcases ihb with ⟨hb, hbb⟩
    rcases ihbody with ⟨hbd, hbdb⟩
    let H := max hb hbd
    let K := hbd + (H + 1)
    refine ⟨K + 3, fun xs => ?_⟩
    simp only [evalElem]
    let T := tower H (vecMax xs + 2)
    have hbound : evalElem bound xs < T :=
      Nat.lt_of_lt_of_le (hbb xs) (tower_mono_left (Nat.le_max_left hb hbd) _)
    have hterm : ∀ y, y < evalElem bound xs →
        evalElem body (vecCons y xs) ≤ tower K (vecMax xs + 2) := by
      intro y hy
      have h1 : evalElem body (vecCons y xs) < tower hbd (vecMax (vecCons y xs) + 2) :=
        hbdb (vecCons y xs)
      have h2 : vecMax (vecCons y xs) + 2 ≤ tower (H + 1) (vecMax xs + 2) := by
        rw [vecMax_vecCons]
        have hlt : max y (vecMax xs) < T := by
          have : vecMax xs < T := Nat.lt_of_lt_of_le (by omega) (tower_ge_base H (vecMax xs + 2))
          exact Nat.max_lt.mpr ⟨Nat.lt_trans hy hbound, this⟩
        have hstep : T + 1 ≤ 2 ^ T := by have := lt_two_pow T; omega
        have : tower (H + 1) (vecMax xs + 2) = 2 ^ T := rfl
        omega
      have h3 : tower hbd (vecMax (vecCons y xs) + 2) ≤ tower K (vecMax xs + 2) := by
        rw [tower_add]
        exact tower_mono_right hbd h2
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h3)
    let M := tower K (vecMax xs + 2)
    have hprod := natProd_le_pow (fun y => evalElem body (vecCons y xs)) (evalElem bound xs) M hterm
    have hMge : 2 ≤ M := Nat.le_trans (by omega) (tower_ge_base K (vecMax xs + 2))
    have hble : evalElem bound xs ≤ M :=
      Nat.le_trans (Nat.le_of_lt hbound) (tower_mono_left (by omega) _)
    have h1 : M ^ evalElem bound xs ≤ (2 ^ M) ^ M := by
      have h1a : M ^ evalElem bound xs ≤ M ^ M := Nat.pow_le_pow_right (by omega) hble
      have h1b : M ^ M ≤ (2 ^ M) ^ M := Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow M)) M
      exact Nat.le_trans h1a h1b
    have h2 : (2 ^ M) ^ M = 2 ^ (M * M) := (Nat.pow_mul 2 M M).symm
    have h3 : M * M < 2 ^ (2 ^ M) := by
      have ha := sq_lt_two_pow_add_two M
      have hle : ∀ t, 2 ≤ t → t + 2 ≤ 2 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ t iht =>
          cases t with
          | zero => omega
          | succ t =>
            cases t with
            | zero => decide
            | succ t =>
              have ih := iht (by omega)
              have hp : 2 ^ (t + 2 + 1) = 2 ^ (t + 2) * 2 := Nat.pow_succ 2 (t + 2)
              omega
      exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (hle M hMge))
    have h4 : 2 ^ (M * M) < 2 ^ (2 ^ (2 ^ M)) := Nat.pow_lt_pow_right (by decide) h3
    exact Nat.lt_of_le_of_lt (Nat.le_trans hprod h1) (by rw [h2]; exact h4)

private theorem elem_unary_dom (e : ElemExpr 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalElem e (fun _ => n) < tower n (n + 2) := by
  rcases elem_bound 1 e with ⟨h, hh⟩
  refine ⟨h, fun n hn => ?_⟩
  have h1 := hh (fun _ => n)
  rw [vecMax_const_one] at h1
  exact Nat.lt_of_lt_of_le h1 (tower_mono_left hn (n + 2))

/-! ## Part 2a: `tower` is Primitive Recursive -/

private def prAdd : PrimRecExpr 2 :=
  .prec (.proj ⟨0, Nat.zero_lt_succ 0⟩)
        (.comp .succ (fun _ => .proj ⟨1, by decide⟩))

private theorem evalPR_add (a b : Nat) : evalPR prAdd (pairVec a b) = a + b := by
  induction a with
  | zero => simp [prAdd, evalPR, precLoop, pairVec, vecCons]
  | succ a ih =>
    simp only [prAdd, evalPR, precLoop, pairVec, vecCons] at ih ⊢
    omega

private def prDouble : PrimRecExpr 1 :=
  .comp prAdd (fun _ => .proj ⟨0, Nat.zero_lt_succ 0⟩)

private theorem evalPR_double (n : Nat) : evalPR prDouble (fun _ => n) = n + n := by
  have heq : (fun _ : Fin 2 => n) = pairVec n n := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  simp only [prDouble, evalPR]
  rw [heq, evalPR_add]

private def prPow2 : PrimRecExpr 1 :=
  .prec (.comp .succ (fun _ => .zero 0))
        (.comp prDouble (fun _ => .proj ⟨1, by decide⟩))

private theorem evalPR_pow2 (n : Nat) : evalPR prPow2 (fun _ => n) = 2 ^ n := by
  have hloop : ∀ (k : Nat) (tail : Fin 0 → Nat),
      precLoop (0 + 1)
        (fun y r => evalPR prDouble (fun _ => vecCons y (vecCons r tail) ⟨1, by decide⟩)) k = 2 ^ k := by
    intro k tail
    induction k with
    | zero => simp [precLoop]
    | succ k ih =>
      simp only [precLoop, vecCons] at ih ⊢
      rw [evalPR_double, ih, Nat.pow_succ]
      omega
  exact hloop n _

private def prTower : PrimRecExpr 2 :=
  .prec (.proj ⟨0, Nat.zero_lt_succ 0⟩)
        (.comp prPow2 (fun _ => .proj ⟨1, by decide⟩))

private theorem evalPR_tower (k n : Nat) : evalPR prTower (pairVec k n) = tower k n := by
  induction k with
  | zero => simp [prTower, evalPR, precLoop, pairVec, vecCons, tower]
  | succ k ih =>
    simp only [prTower, evalPR, precLoop, pairVec, vecCons, tower] at ih ⊢
    rw [evalPR_pow2, ih]

/-! ## Part 2b: Primitive Recursive Functions Bounded by Ackermann -/

private theorem ack_gt (m n : Nat) : n < ack m n := by
  induction m generalizing n with
  | zero => simp [ack]
  | succ m ih =>
    induction n with
    | zero =>
      simp only [ack]
      exact Nat.lt_of_le_of_lt (Nat.zero_le 1) (ih 1)
    | succ n ihn =>
      simp only [ack]
      have h1 : ack (m + 1) n < ack m (ack (m + 1) n) := ih (ack (m + 1) n)
      omega

private theorem ack_strictMono_right (m : Nat) {a b : Nat} (hab : a < b) :
    ack m a < ack m b := by
  have hstep : ∀ n, ack m n < ack m (n + 1) := by
    intro n
    cases m with
    | zero => simp [ack]
    | succ m =>
      simp only [ack]
      exact ack_gt m (ack (m + 1) n)
  induction hab with
  | refl => exact hstep a
  | step _ ih => exact Nat.lt_trans ih (hstep _)

private theorem ack_mono_right (m : Nat) {a b : Nat} (hab : a ≤ b) :
    ack m a ≤ ack m b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (ack_strictMono_right m hlt)

private theorem ack_succ_le (m n : Nat) : ack m (n + 1) ≤ ack (m + 1) n := by
  induction n with
  | zero => simp [ack]
  | succ n ih =>
    simp only [ack]
    have h1 : n + 1 + 1 ≤ ack (m + 1) n := by
      have := ack_gt m (n + 1); omega
    exact ack_mono_right m h1

private theorem ack_mono_left {m1 m2 : Nat} (hm : m1 ≤ m2) (n : Nat) :
    ack m1 n ≤ ack m2 n := by
  induction hm with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_lt (ack_strictMono_right _ (Nat.lt_succ_self n)))
      (ack_succ_le _ n))

private theorem ack_two_eq (n : Nat) : ack 2 n = 2 * n + 3 := by
  have hack1 : ∀ k, ack 1 k = k + 2 := by
    intro k
    induction k with
    | zero => simp [ack]
    | succ k ih => simp [ack, ih]
  induction n with
  | zero => simp [ack, hack1]
  | succ n ih =>
    simp only [ack, hack1, ih]
    omega

private theorem ack_comp_le (m1 m2 n : Nat) :
    ack m1 (ack m2 n) ≤ ack (max m1 m2 + 2) n := by
  let M := max m1 m2
  have h1 : ack m1 (ack m2 n) ≤ ack M (ack M n) :=
    Nat.le_trans (ack_mono_left (Nat.le_max_left m1 m2) _)
      (ack_mono_right M (ack_mono_left (Nat.le_max_right m1 m2) n))
  have h2 : ack M (ack M n) ≤ ack (M + 1) (n + 1) := by
    simp only [ack]
    exact ack_mono_right M (ack_mono_left (Nat.le_succ M) n)
  have h3 : ack (M + 1) (n + 1) ≤ ack (M + 2) n := ack_succ_le (M + 1) n
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

private theorem mul_ack_le (k m n : Nat) :
    k * ack m n ≤ ack (max m 2 + 2) (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * ack m n = k * ack m n + ack m n := Nat.succ_mul k (ack m n)
    rw [hmul]
    let M := max m 2 + 2
    have h1 : ack m n ≤ ack (M - 1) (n + k) := by
      have hle : m ≤ M - 1 := by omega
      exact Nat.le_trans (ack_mono_left hle n) (ack_mono_right (M - 1) (Nat.le_add_right n k))
    have h2 : k * ack m n + ack m n ≤ 2 * ack M (n + k) := by
      have hle : ack (M - 1) (n + k) ≤ ack M (n + k) := ack_mono_left (by omega) _
      have hih : k * ack m n ≤ ack M (n + k) := ih
      omega
    have h3 : 2 * ack M (n + k) < ack 2 (ack M (n + k)) := by
      rw [ack_two_eq]; omega
    have h4 : ack 2 (ack M (n + k)) ≤ ack (M - 1) (ack M (n + k)) :=
      ack_mono_left (by omega) _
    have h5 : ack (M - 1) (ack M (n + k)) = ack M (n + (k + 1)) := by
      rw [Nat.add_succ]
      simp [M, ack]
    have hfin : k * ack m n + ack m n ≤ ack M (n + (k + 1)) := by omega
    exact hfin

private theorem vecSum_le_mul_max {k : Nat} (f : Fin k → Nat) (B : Nat) (h : ∀ i, f i ≤ B) :
    vecSum f ≤ k * B := by
  induction k with
  | zero => simp [vecSum]
  | succ k ih =>
    simp only [vecSum]
    have h0 := h ⟨0, Nat.zero_lt_succ k⟩
    have h1 := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hmul : (k + 1) * B = k * B + B := Nat.succ_mul k B
    omega

private theorem pr_bound (k : Nat) (e : PrimRecExpr k) :
    ∃ m : Nat, ∀ xs : Fin k → Nat, evalPR e xs < ack m (vecSum xs) := by
  induction e with
  | zero k =>
    exact ⟨0, fun xs => by simp [evalPR, ack]⟩
  | succ =>
    refine ⟨1, fun xs => ?_⟩
    simp only [evalPR, vecSum]
    have h1 : ack 1 (xs ⟨0, Nat.zero_lt_succ 0⟩ + 0) = xs ⟨0, Nat.zero_lt_succ 0⟩ + 2 := by
      have hack1 : ∀ n, ack 1 n = n + 2 := by
        intro n; induction n with | zero => simp [ack] | succ n ih => simp [ack, ih]
      rw [Nat.add_zero, hack1]
    rw [h1]; omega
  | proj i =>
    refine ⟨0, fun xs => ?_⟩
    simp only [evalPR, ack]
    have h := le_vecSum xs i
    omega
  | @comp m k g fs ihg ihfs =>
    rcases ihg with ⟨mg, hgb⟩
    have hmax : ∃ M : Nat, ∀ i : Fin m, ∀ xs : Fin k → Nat,
        evalPR (fs i) xs < ack M (vecSum xs) := by
      have haux : ∀ (r : Nat) (hr : r ≤ m), ∃ M : Nat, ∀ i : Fin m, i.val < r →
          ∀ xs : Fin k → Nat, evalPR (fs i) xs < ack M (vecSum xs) := by
        intro r
        induction r with
        | zero => intro _; exact ⟨0, fun i hi => by omega⟩
        | succ r ihr =>
          intro hr
          rcases ihr (by omega) with ⟨M1, hM1⟩
          rcases ihfs ⟨r, hr⟩ with ⟨M2, hM2⟩
          refine ⟨max M1 M2, fun i hi xs => ?_⟩
          by_cases heq : i.val = r
          · have hi' : i = ⟨r, hr⟩ := Fin.ext heq
            subst hi'
            exact Nat.lt_of_lt_of_le (hM2 xs) (ack_mono_left (Nat.le_max_right M1 M2) _)
          · exact Nat.lt_of_lt_of_le (hM1 i (by omega) xs)
              (ack_mono_left (Nat.le_max_left M1 M2) _)
      rcases haux m (Nat.le_refl m) with ⟨M, hM⟩
      exact ⟨M, fun i xs => hM i i.isLt xs⟩
    rcases hmax with ⟨M, hM⟩
    let M1 := max M 2 + 2
    -- vecSum (fs xs) ≤ m * ack M (vecSum xs) ≤ ack M1 (vecSum xs + m) ≤ ack (M1 + m) (vecSum xs)
    have hshift : ∀ (d s : Nat), ack M1 (s + d) ≤ ack (M1 + d) s := by
      intro d
      induction d with
      | zero => intro s; simp
      | succ d ihd =>
        intro s
        have h1 : ack M1 (s + (d + 1)) = ack M1 ((s + 1) + d) := by congr 1; omega
        rw [h1]
        have h2 := ihd (s + 1)
        have h3 := ack_succ_le (M1 + d) s
        exact Nat.le_trans h2 h3
    refine ⟨max mg (M1 + m) + 2, fun xs => ?_⟩
    simp only [evalPR]
    have hvs : vecSum (fun i => evalPR (fs i) xs) ≤ ack (M1 + m) (vecSum xs) := by
      have h1 := vecSum_le_mul_max (fun i => evalPR (fs i) xs) (ack M (vecSum xs))
        (fun i => Nat.le_of_lt (hM i xs))
      have h2 := mul_ack_le m M (vecSum xs)
      have h3 := hshift m (vecSum xs)
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    have h4 := hgb (fun i => evalPR (fs i) xs)
    have h5 := ack_mono_right mg hvs
    have h6 := ack_comp_le mg (M1 + m) (vecSum xs)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h4 h5) h6
  | @prec k base step ihb ihs =>
    rcases ihb with ⟨mb, hbb⟩
    rcases ihs with ⟨ms, hsb⟩
    let M := max mb (max ms 2 + 2)
    refine ⟨M + 1, fun xs => ?_⟩
    simp only [evalPR, vecSum]
    let tail : Fin k → Nat := fun i => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hloop : ∀ y : Nat,
        precLoop (evalPR base tail) (fun y r => evalPR step (vecCons y (vecCons r tail))) y <
        ack (M + 1) (y + vecSum tail) := by
      intro y
      induction y with
      | zero =>
        simp only [precLoop, Nat.zero_add]
        exact Nat.lt_of_lt_of_le (hbb tail)
          (ack_mono_left (Nat.le_trans (Nat.le_max_left mb _) (Nat.le_succ M)) _)
      | succ y ihy =>
        simp only [precLoop]
        have hstep_lt := hsb (vecCons y (vecCons
          (precLoop (evalPR base tail) (fun y r => evalPR step (vecCons y (vecCons r tail))) y) tail))
        have hsum_eq : vecSum (vecCons y (vecCons
            (precLoop (evalPR base tail) (fun y r => evalPR step (vecCons y (vecCons r tail))) y) tail)) =
            y + (precLoop (evalPR base tail) (fun y r => evalPR step (vecCons y (vecCons r tail))) y +
            vecSum tail) := rfl
        rw [hsum_eq] at hstep_lt
        let x := ack (M + 1) (y + vecSum tail)
        have h1 : y + vecSum tail < x := ack_gt (M + 1) (y + vecSum tail)
        have h2 : y + (precLoop (evalPR base tail)
            (fun y r => evalPR step (vecCons y (vecCons r tail))) y + vecSum tail) ≤ ack 2 x := by
          rw [ack_two_eq]; omega
        have h3 : ack ms (y + (precLoop (evalPR base tail)
            (fun y r => evalPR step (vecCons y (vecCons r tail))) y + vecSum tail)) ≤
            ack ms (ack 2 x) := ack_mono_right ms h2
        have h4 : ack ms (ack 2 x) ≤ ack (max ms 2 + 2) x := ack_comp_le ms 2 x
        have h5 : ack (max ms 2 + 2) x ≤ ack M x := ack_mono_left (Nat.le_max_right mb _) x
        have h6 : ack M x = ack (M + 1) (y + 1 + vecSum tail) := by
          have : y + 1 + vecSum tail = (y + vecSum tail) + 1 := by omega
          rw [this]; simp [x, ack]
        exact Nat.lt_of_lt_of_le hstep_lt (Nat.le_trans h3 (Nat.le_trans h4 (by rw [← h6]; exact h5)))
    exact hloop (xs ⟨0, Nat.zero_lt_succ k⟩)

private theorem pr_unary_dom (e : PrimRecExpr 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalPR e (fun _ => n) < ack n n := by
  rcases pr_bound 1 e with ⟨m, hm⟩
  refine ⟨m, fun n hn => ?_⟩
  have h1 := hm (fun _ => n)
  rw [vecSum_const_one] at h1
  exact Nat.lt_of_lt_of_le h1 (ack_mono_left hn n)

/-! ## Part 3: First-Principles `Π⁰₁` Machine Non-Halting Independence -/

private theorem pi01_independence
    (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool)
    (hPrv : ∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false)
    (hRef : ∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true)
    (hRep : ∃ e : Nat, ∀ x t : Nat, U e x t = Prv t x) :
    ∃ e : Nat,
      (∀ t : Nat, U e e t = false) ∧
      (∀ p : Nat, Prv p e = false) ∧
      (∀ p : Nat, Ref p e = false) := by
  rcases hRep with ⟨e, he⟩
  have hnonhalt : ∀ t : Nat, U e e t = false := by
    intro t
    cases h : U e e t with
    | false => rfl
    | true =>
      have hp : Prv t e = true := by rw [← he e t]; exact h
      have hf := hPrv t e hp t
      rw [h] at hf
      exact Bool.noConfusion hf
  have hnoPrv : ∀ p : Nat, Prv p e = false := by
    intro p
    rw [← he e p]
    exact hnonhalt p
  have hnoRef : ∀ p : Nat, Ref p e = false := by
    intro p
    cases h : Ref p e with
    | false => rfl
    | true =>
      rcases hRef p e h with ⟨t, ht⟩
      rw [hnonhalt t] at ht
      exact Bool.noConfusion ht
  exact ⟨e, hnonhalt, hnoPrv, hnoRef⟩

/-! ## Part 4: Concrete Non-Degenerate Instantiation -/

private def concretePrv (_p c : Nat) : Bool := decide (c = 1)
private def concreteRef (_p c : Nat) : Bool := decide (2 ≤ c)
private def concreteU (c x t : Nat) : Bool :=
  if c = 0 then concretePrv t x else if c = 1 then false else true

private theorem concrete_instantiation :
    ∃ (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool) (e : Nat),
      (∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false) ∧
      (∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true) ∧
      (∃ p c : Nat, Prv p c = true) ∧
      (∀ n : Nat, ∃ p c : Nat, n ≤ c ∧ Ref p c = true) ∧
      (∀ x t : Nat, U e x t = Prv t x) ∧
      (∀ t : Nat, U e e t = false) ∧
      (∀ p : Nat, Prv p e = false) ∧
      (∀ p : Nat, Ref p e = false) := by
  refine ⟨concreteU, concretePrv, concreteRef, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p c hc t
    simp only [concretePrv, decide_eq_true_eq] at hc
    subst hc
    rfl
  · intro p c hc
    simp only [concreteRef, decide_eq_true_eq] at hc
    refine ⟨0, ?_⟩
    simp only [concreteU]
    have h0 : c ≠ 0 := by omega
    have h1 : c ≠ 1 := by omega
    simp [h0, h1]
  · exact ⟨0, 1, rfl⟩
  · intro n
    refine ⟨0, max n 2, Nat.le_max_left n 2, ?_⟩
    simp only [concreteRef, decide_eq_true_eq]
    exact Nat.le_max_right n 2
  · intro x t; rfl
  · intro t; rfl
  · intro p; rfl
  · intro p; rfl

end OMA.S_mo_491809

theorem OMA.solution : type_of% @OMA.S_mo_491809.main :=
  ⟨⟨OMA.S_mo_491809.elem_bound, OMA.S_mo_491809.elem_unary_dom⟩,
   ⟨⟨OMA.S_mo_491809.prTower, OMA.S_mo_491809.evalPR_tower⟩,
    OMA.S_mo_491809.pr_bound, OMA.S_mo_491809.pr_unary_dom⟩,
   OMA.S_mo_491809.pi01_independence,
   OMA.S_mo_491809.concrete_instantiation⟩
