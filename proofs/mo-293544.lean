import OMAStatements.S_mo_293544

namespace OMA.S_mo_293544

/-! ### Part 1: Fulton specialization diagram -/

private theorem part1 :
    ∀ D : FultonSpecDiagram,
      ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
        ∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y) ∧
      ((∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
        (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) →
        (∀ z1 z2 : D.Gen, D.sp z1 = D.sp z2 → z1 = z2) ∧
        (∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y)) := by
  intro D
  have hsurj : (∀ y : D.Spec, ∃ x : D.Total, D.resS x = y) →
      ∀ y : D.Spec, ∃ z : D.Gen, D.sp z = y := by
    intro h y
    rcases h y with ⟨x, hx⟩
    exact ⟨D.resEta x, (D.comm x).trans hx⟩
  exact ⟨hsurj, fun h1 h2 => ⟨h2, hsurj h1⟩⟩

/-! ### `finSum` and linear algebra helpers -/

private lemma finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

private lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

private lemma finSum_comm {m r : Nat} (f : Fin m → Fin r → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero r).symm
  | succ k ih =>
    simp only [finSum, ih, finSum_add]

private lemma finSum_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ i : Fin n, i ≠ k → f i = 0) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp only [finSum]
      have hrest : finSum (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
        have hfun : (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = fun _ => 0 := by
          funext i
          apply h
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        rw [hfun, finSum_zero]
      rw [hrest, Int.add_zero]
    | succ kv' =>
      simp only [finSum]
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      rw [h0, Int.zero_add]
      exact ih ⟨kv', Nat.lt_of_succ_lt_succ hkv⟩ (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; dsimp at this ⊢; omega))))

private lemma matApply_sub {m r : Nat} (M : Fin m → Fin r → Int) (u v : Fin r → Int) :
    matApply M (fun j => u j - v j) = fun i => matApply M u i - matApply M v i := by
  funext i
  simp only [matApply, Int.mul_sub, finSum_sub]

private lemma formEval_sub_left {n : Nat} (Q : SymForm n) (u v w : Fin n → Int) :
    formEval Q (fun i => u i - v i) w = formEval Q u w - formEval Q v w := by
  simp only [formEval, Int.sub_mul, finSum_sub]

private lemma formEval_zero_left {n : Nat} (Q : SymForm n) (w : Fin n → Int) :
    formEval Q (fun _ => 0) w = 0 := by
  simp only [formEval, Int.zero_mul, finSum_zero]

/-! ### Gaussian elimination over `ℤ`: `m < r` implies nonzero kernel -/

private def skipIdx {r : Nat} (k : Fin (r + 1)) (j : Fin r) : Fin (r + 1) :=
  if j.val < k.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private lemma skipIdx_ne {r : Nat} (k : Fin (r + 1)) (j : Fin r) : skipIdx k j ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [skipIdx] at hv
  split_ifs at hv <;> dsimp at hv <;> omega

private lemma skipIdx_inj {r : Nat} (k : Fin (r + 1)) {j1 j2 : Fin r}
    (h : skipIdx k j1 = skipIdx k j2) : j1 = j2 := by
  have hv := congrArg Fin.val h
  simp only [skipIdx] at hv
  apply Fin.ext
  split_ifs at hv <;> dsimp at hv <;> omega

private lemma finSum_skip {r : Nat} (k : Fin (r + 1)) (f : Fin (r + 1) → Int) :
    finSum f = f k + finSum (fun j : Fin r => f (skipIdx k j)) := by
  induction r with
  | zero =>
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hk
    simp [finSum]
  | succ m ih =>
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      rw [finSum]
      congr 1
    | succ kv' =>
      conv_lhs => rw [finSum]
      have hih := ih ⟨kv', Nat.lt_of_succ_lt_succ hkv⟩
        (fun i : Fin (m + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [hih]
      conv_rhs => rw [finSum]
      have h0 : skipIdx (⟨kv' + 1, hkv⟩ : Fin (m + 2)) ⟨0, Nat.zero_lt_succ m⟩ =
          ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        simp only [skipIdx]
        have hlt : 0 < kv' + 1 := Nat.zero_lt_succ kv'
        simp only [hlt, ite_true]
      have hsucc : ∀ j : Fin m,
          skipIdx (⟨kv' + 1, hkv⟩ : Fin (m + 2)) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
          ⟨(skipIdx (⟨kv', Nat.lt_of_succ_lt_succ hkv⟩ : Fin (m + 1)) j).val + 1,
            Nat.succ_lt_succ (skipIdx (⟨kv', Nat.lt_of_succ_lt_succ hkv⟩ : Fin (m + 1)) j).isLt⟩ := by
        intro j
        simp only [skipIdx]
        by_cases hj : j.val < kv'
        · have h1 : j.val + 1 < kv' + 1 := Nat.succ_lt_succ hj
          simp only [h1, hj, ite_true]
        · have h1 : ¬ j.val + 1 < kv' + 1 := fun h => hj (Nat.lt_of_succ_lt_succ h)
          simp only [h1, hj, ite_false]
      rw [h0]
      simp only [hsucc]
      omega

private lemma exists_nonzero_ker :
    ∀ (m r : Nat) (M : Fin m → Fin r → Int),
      m < r → ∃ u : Fin r → Int, (∃ j : Fin r, u j ≠ 0) ∧ matApply M u = fun _ => 0 := by
  intro m
  induction m with
  | zero =>
    intro r M hr
    refine ⟨fun _ => 1, ⟨⟨0, hr⟩, by dsimp; omega⟩, ?_⟩
    funext i; exact Fin.elim0 i
  | succ m' ih =>
    intro r M hr
    by_cases hrow0 : ∀ j : Fin r, M ⟨0, Nat.zero_lt_succ m'⟩ j = 0
    · let M' : Fin m' → Fin r → Int := fun i j => M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j
      obtain ⟨u, hu, hMu⟩ := ih r M' (Nat.lt_of_succ_lt hr)
      refine ⟨u, hu, ?_⟩
      funext i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
        simp only [matApply]
        have hf : (fun j : Fin r => M ⟨0, hiv⟩ j * u j) = fun _ => 0 := by
          funext j; rw [hrow0 j, Int.zero_mul]
        rw [hf, finSum_zero]
      | succ iv' =>
        exact congrFun hMu ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
    · have hex : ∃ k : Fin r, M ⟨0, Nat.zero_lt_succ m'⟩ k ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hrow0 (fun j => Classical.byContradiction (fun hj => hno ⟨j, hj⟩))
      rcases hex with ⟨k, hk⟩
      cases r with
      | zero => omega
      | succ r' =>
        let a : Int := M ⟨0, Nat.zero_lt_succ m'⟩ k
        let M' : Fin m' → Fin r' → Int := fun i j =>
          a * M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (skipIdx k j) -
          M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k j) * M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ k
        obtain ⟨v, ⟨j0, hj0⟩, hMv⟩ := ih r' M' (Nat.lt_of_succ_lt_succ hr)
        have hbij : ∀ j : Fin (r' + 1), j ≠ k → ∃ t : Fin r', skipIdx k t = j := by
          intro j hj
          by_cases hlt : j.val < k.val
          · refine ⟨⟨j.val, by omega⟩, ?_⟩
            simp only [skipIdx, hlt, ite_true]
          · have hgt : k.val < j.val := by
              have : j.val ≠ k.val := fun heq => hj (Fin.ext heq)
              omega
            refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
            simp only [skipIdx]
            have h1 : ¬ j.val - 1 < k.val := by omega
            simp only [h1, ite_false]
            exact Fin.ext (by dsimp; omega)
        let u' : Fin (r' + 1) → Int := fun j =>
          if h : j = k then
            -finSum (fun t : Fin r' => M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k t) * v t)
          else
            a * v (Classical.choose (hbij j h))
        have hu'_succ : ∀ t : Fin r', u' (skipIdx k t) = a * v t := by
          intro t
          have hne : skipIdx k t ≠ k := skipIdx_ne k t
          simp only [u', dif_neg hne]
          congr 1
          congr 1
          exact skipIdx_inj k (Classical.choose_spec (hbij (skipIdx k t) hne))
        have hu'_k : u' k = -finSum (fun t : Fin r' => M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k t) * v t) := by
          simp only [u', dif_pos rfl]
        refine ⟨u', ⟨skipIdx k j0, ?_⟩, ?_⟩
        · rw [hu'_succ j0]
          intro h0
          exact (Int.mul_eq_zero.mp h0).elim hk hj0
        · funext i
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
            simp only [matApply]
            rw [finSum_skip k]
            simp only [hu'_k, hu'_succ]
            have h1 : finSum (fun j : Fin r' => M ⟨0, hiv⟩ (skipIdx k j) * (a * v j)) =
                a * finSum (fun j : Fin r' => M ⟨0, hiv⟩ (skipIdx k j) * v j) := by
              rw [← finSum_mul_left]
              congr 1; funext j
              rw [← Int.mul_assoc, Int.mul_comm (M ⟨0, hiv⟩ (skipIdx k j)) a, Int.mul_assoc]
            rw [h1, Int.mul_neg]
            change -(a * finSum (fun j : Fin r' => M ⟨0, hiv⟩ (skipIdx k j) * v j)) +
              a * finSum (fun j : Fin r' => M ⟨0, hiv⟩ (skipIdx k j) * v j) = 0
            omega
          | succ iv' =>
            simp only [matApply]
            rw [finSum_skip k]
            simp only [hu'_k, hu'_succ]
            have hmv := congrFun hMv ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
            simp only [matApply, M'] at hmv
            have h2 : M ⟨iv' + 1, hiv⟩ k *
                  (-finSum (fun t : Fin r' => M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k t) * v t)) +
                finSum (fun j : Fin r' => M ⟨iv' + 1, hiv⟩ (skipIdx k j) * (a * v j)) =
                finSum (fun j : Fin r' =>
                  (a * M ⟨iv' + 1, hiv⟩ (skipIdx k j) -
                    M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k j) * M ⟨iv' + 1, hiv⟩ k) * v j) := by
              rw [Int.mul_neg, ← finSum_mul_left]
              have hsub : finSum (fun j : Fin r' =>
                    (a * M ⟨iv' + 1, hiv⟩ (skipIdx k j) -
                      M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k j) * M ⟨iv' + 1, hiv⟩ k) * v j) =
                  finSum (fun j : Fin r' => a * M ⟨iv' + 1, hiv⟩ (skipIdx k j) * v j) -
                  finSum (fun j : Fin r' =>
                    M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k j) * M ⟨iv' + 1, hiv⟩ k * v j) := by
                rw [← finSum_sub]
                congr 1; funext j; rw [Int.sub_mul]
              rw [hsub]
              have ha1 : finSum (fun j : Fin r' => M ⟨iv' + 1, hiv⟩ (skipIdx k j) * (a * v j)) =
                  finSum (fun j : Fin r' => a * M ⟨iv' + 1, hiv⟩ (skipIdx k j) * v j) := by
                congr 1; funext j
                rw [← Int.mul_assoc, Int.mul_comm (M ⟨iv' + 1, hiv⟩ (skipIdx k j)) a]
              have ha2 : finSum (fun t : Fin r' =>
                    M ⟨iv' + 1, hiv⟩ k * (M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k t) * v t)) =
                  finSum (fun j : Fin r' =>
                    M ⟨0, Nat.zero_lt_succ m'⟩ (skipIdx k j) * M ⟨iv' + 1, hiv⟩ k * v j) := by
                congr 1; funext j
                rw [← Int.mul_assoc, Int.mul_comm (M ⟨iv' + 1, hiv⟩ k)]
              rw [ha1, ha2]
              omega
            rw [h2]
            exact hmv

/-! ### Part 2: Intersection-lattice specialization -/

private lemma part2a :
    ∀ (r m : Nat) (Q1 : SymForm r) (Q2 : SymForm m) (M : Fin m → Fin r → Int),
      IsNonDegenerate Q1 → PreservesForm Q1 Q2 M →
      ∀ u v : Fin r → Int, matApply M u = matApply M v → u = v := by
  intro r m Q1 Q2 M hnd hpres u v huv
  have hdiff : matApply M (fun j => u j - v j) = fun _ => 0 := by
    rw [matApply_sub, huv]
    funext i; omega
  have hrad : ∀ w : Fin r → Int, formEval Q1 (fun j => u j - v j) w = 0 := by
    intro w
    rw [← hpres, hdiff, formEval_zero_left]
  have h0 := hnd (fun j => u j - v j) hrad
  funext j
  have hj := congrFun h0 j
  omega

private lemma part2b :
    ∀ (r m : Nat) (M : Fin m → Fin r → Int),
      r < m → ¬ ∀ y : Fin m → Int, ∃ u : Fin r → Int, matApply M u = y := by
  intro r m M hrm hsurj
  obtain ⟨w, ⟨k, hk⟩, hMw⟩ := exists_nonzero_ker r m (fun j i => M i j) hrm
  let ek : Fin m → Int := fun i => if i = k then 1 else 0
  obtain ⟨u, hu⟩ := hsurj ek
  have h1 : finSum (fun i : Fin m => w i * ek i) = w k := by
    rw [finSum_single k]
    · simp [ek]
    · intro i hi; simp [ek, hi]
  have h2 : finSum (fun i : Fin m => w i * matApply M u i) = 0 := by
    simp only [matApply]
    have hpull : finSum (fun i : Fin m => w i * finSum (fun j : Fin r => M i j * u j)) =
        finSum (fun i : Fin m => finSum (fun j : Fin r => w i * (M i j * u j))) := by
      congr 1; funext i; rw [finSum_mul_left]
    rw [hpull, finSum_comm]
    have hzero : (fun j : Fin r => finSum (fun i : Fin m => w i * (M i j * u j))) = fun _ => 0 := by
      funext j
      have hre2 : finSum (fun i : Fin m => w i * (M i j * u j)) =
          u j * finSum (fun i : Fin m => M i j * w i) := by
        rw [← finSum_mul_left]
        congr 1; funext i
        calc w i * (M i j * u j)
            = (M i j * u j) * w i := Int.mul_comm _ _
          _ = M i j * (u j * w i) := Int.mul_assoc _ _ _
          _ = M i j * (w i * u j) := by rw [Int.mul_comm (u j) (w i)]
          _ = (M i j * w i) * u j := (Int.mul_assoc _ _ _).symm
          _ = u j * (M i j * w i) := Int.mul_comm _ _
      rw [hre2]
      have hmj := congrFun hMw j
      simp only [matApply] at hmj
      rw [hmj, Int.mul_zero]
    rw [hzero, finSum_zero]
  rw [hu] at h2
  exact hk (h1.symm.trans h2)

private lemma part2c :
    ∀ (Q1 Q2 : SymForm 2) (M : Fin 2 → Fin 2 → Int),
      PreservesForm Q1 Q2 M →
      det2 Q1.gram = det2 M * det2 M * det2 Q2.gram := by
  intro Q1 Q2 M hpres
  let e0 : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0
  let e1 : Fin 2 → Int := fun i => if i.val = 1 then 1 else 0
  have h00 := hpres e0 e0
  have h01 := hpres e0 e1
  have h10 := hpres e1 e0
  have h11 := hpres e1 e1
  have hsym2 := Q2.symm ⟨0, by decide⟩ ⟨1, by decide⟩
  simp only [formEval, matApply, finSum, e0, e1, det2] at h00 h01 h10 h11 ⊢
  simp only [ite_true, show ¬ (0 = 1) by decide, show ¬ (0 + 1 = 0) by decide, ite_false,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one] at h00 h01 h10 h11
  rw [← h00, ← h01, ← h10, ← h11, ← hsym2]
  let a := M ⟨0, by decide⟩ ⟨0, by decide⟩
  let b := M ⟨0, by decide⟩ ⟨1, by decide⟩
  let c := M ⟨1, by decide⟩ ⟨0, by decide⟩
  let d := M ⟨1, by decide⟩ ⟨1, by decide⟩
  let p := Q2.gram ⟨0, by decide⟩ ⟨0, by decide⟩
  let q := Q2.gram ⟨0, by decide⟩ ⟨1, by decide⟩
  let s := Q2.gram ⟨1, by decide⟩ ⟨1, by decide⟩
  have expand :
      (a * (p * a + q * c) + c * (q * a + s * c)) *
      (b * (p * b + q * d) + d * (q * b + s * d)) -
      (a * (p * b + q * d) + c * (q * b + s * d)) *
      (b * (p * a + q * c) + d * (q * a + s * c)) =
      (a * d - b * c) * (a * d - b * c) * (p * s - q * q) := by
    -- Even cleaner: 2x2 Cauchy-Binet identity directly!
    -- Let X1 = p*a + q*c, Y1 = q*a + s*c, X2 = p*b + q*d, Y2 = q*b + s*d.
    -- Then (a*X1 + c*Y1)*(b*X2 + d*Y2) - (a*X2 + c*Y2)*(b*X1 + d*Y1) = (a*d - b*c)*(X1*Y2 - X2*Y1),
    -- and X1*Y2 - X2*Y1 = (p*a + q*c)*(q*b + s*d) - (p*b + q*d)*(q*a + s*c) = (p*s - q*q)*(a*d - b*c)!
    have hcb : ∀ x1 y1 x2 y2 : Int,
        (a * x1 + c * y1) * (b * x2 + d * y2) - (a * x2 + c * y2) * (b * x1 + d * y1) =
        (a * d - b * c) * (x1 * y2 - x2 * y1) := by
      intro x1 y1 x2 y2
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have e1 : a * x1 * (b * x2) = a * x2 * (b * x1) := by
        calc a * x1 * (b * x2) = a * (b * (x1 * x2)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc x1 b, Int.mul_comm x1 b, Int.mul_assoc]
          _ = a * (b * (x2 * x1)) := by rw [Int.mul_comm x1 x2]
          _ = a * x2 * (b * x1) := by
              rw [Int.mul_assoc, ← Int.mul_assoc x2 b, Int.mul_comm x2 b, Int.mul_assoc]
      have e2 : c * y1 * (d * y2) = c * y2 * (d * y1) := by
        calc c * y1 * (d * y2) = c * (d * (y1 * y2)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc y1 d, Int.mul_comm y1 d, Int.mul_assoc]
          _ = c * (d * (y2 * y1)) := by rw [Int.mul_comm y1 y2]
          _ = c * y2 * (d * y1) := by
              rw [Int.mul_assoc, ← Int.mul_assoc y2 d, Int.mul_comm y2 d, Int.mul_assoc]
      have e3 : a * x1 * (d * y2) = a * d * (x1 * y2) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x1 d, Int.mul_comm x1 d, Int.mul_assoc, ← Int.mul_assoc]
      have e4 : c * y1 * (b * x2) = b * c * (x2 * y1) := by
        calc c * y1 * (b * x2) = c * (b * (x2 * y1)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc y1 b, Int.mul_comm y1 b, Int.mul_assoc, Int.mul_comm y1 x2]
          _ = b * c * (x2 * y1) := by rw [← Int.mul_assoc, Int.mul_comm c b]
      have e5 : a * x2 * (d * y1) = a * d * (x2 * y1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x2 d, Int.mul_comm x2 d, Int.mul_assoc, ← Int.mul_assoc]
      have e6 : c * y2 * (b * x1) = b * c * (x1 * y2) := by
        calc c * y2 * (b * x1) = c * (b * (x1 * y2)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc y2 b, Int.mul_comm y2 b, Int.mul_assoc, Int.mul_comm y2 x1]
          _ = b * c * (x1 * y2) := by rw [← Int.mul_assoc, Int.mul_comm c b]
      rw [e1, e2, e3, e4, e5, e6]
      omega
    have hcb2 : (p * a + q * c) * (q * b + s * d) - (p * b + q * d) * (q * a + s * c) =
        (a * d - b * c) * (p * s - q * q) := by
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      have e1 : p * a * (q * b) = p * b * (q * a) := by
        calc p * a * (q * b) = p * (q * (a * b)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc a q, Int.mul_comm a q, Int.mul_assoc]
          _ = p * (q * (b * a)) := by rw [Int.mul_comm a b]
          _ = p * b * (q * a) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b q, Int.mul_comm b q, Int.mul_assoc]
      have e2 : q * c * (s * d) = q * d * (s * c) := by
        calc q * c * (s * d) = q * (s * (c * d)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc c s, Int.mul_comm c s, Int.mul_assoc]
          _ = q * (s * (d * c)) := by rw [Int.mul_comm c d]
          _ = q * d * (s * c) := by
              rw [Int.mul_assoc, ← Int.mul_assoc d s, Int.mul_comm d s, Int.mul_assoc]
      have e3 : p * a * (s * d) = a * d * (p * s) := by
        calc p * a * (s * d) = (a * p) * (d * s) := by rw [Int.mul_comm p a, Int.mul_comm s d]
          _ = a * d * (p * s) := by
              rw [Int.mul_assoc, ← Int.mul_assoc p d, Int.mul_comm p d, Int.mul_assoc, ← Int.mul_assoc]
      have e4 : q * c * (q * b) = b * c * (q * q) := by
        calc q * c * (q * b) = (c * q) * (b * q) := by rw [Int.mul_comm q c, Int.mul_comm q b]
          _ = b * c * (q * q) := by
              rw [Int.mul_assoc, ← Int.mul_assoc q b, Int.mul_comm q b, Int.mul_assoc,
                  ← Int.mul_assoc, Int.mul_comm c b]
      have e5 : p * b * (s * c) = b * c * (p * s) := by
        calc p * b * (s * c) = (b * p) * (c * s) := by rw [Int.mul_comm p b, Int.mul_comm s c]
          _ = b * c * (p * s) := by
              rw [Int.mul_assoc, ← Int.mul_assoc p c, Int.mul_comm p c, Int.mul_assoc, ← Int.mul_assoc]
      have e6 : q * d * (q * a) = a * d * (q * q) := by
        calc q * d * (q * a) = (d * q) * (a * q) := by rw [Int.mul_comm q d, Int.mul_comm q a]
          _ = a * d * (q * q) := by
              rw [Int.mul_assoc, ← Int.mul_assoc q a, Int.mul_comm q a, Int.mul_assoc,
                  ← Int.mul_assoc, Int.mul_comm d a]
      rw [e1, e2, e3, e4, e5, e6]
      omega
    rw [hcb, hcb2, ← Int.mul_assoc]
  exact expand

private lemma part2d :
    ∀ M : Fin 2 → Fin 2 → Int,
      (∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply M u = y) ↔
      (det2 M = 1 ∨ det2 M = -1) := by
  intro M
  let a := M ⟨0, by decide⟩ ⟨0, by decide⟩
  let b := M ⟨0, by decide⟩ ⟨1, by decide⟩
  let c := M ⟨1, by decide⟩ ⟨0, by decide⟩
  let d := M ⟨1, by decide⟩ ⟨1, by decide⟩
  constructor
  · intro hsurj
    obtain ⟨u, hu⟩ := hsurj (fun i => if i.val = 0 then 1 else 0)
    obtain ⟨v, hv⟩ := hsurj (fun i => if i.val = 1 then 1 else 0)
    have hu0 := congrFun hu ⟨0, by decide⟩
    have hu1 := congrFun hu ⟨1, by decide⟩
    have hv0 := congrFun hv ⟨0, by decide⟩
    have hv1 := congrFun hv ⟨1, by decide⟩
    simp only [matApply, finSum, Int.add_zero] at hu0 hu1 hv0 hv1
    have hmul : (a * d - b * c) * (u ⟨0, by decide⟩ * v ⟨1, by decide⟩ - v ⟨0, by decide⟩ * u ⟨1, by decide⟩) = 1 := by
      have hdet : (a * u ⟨0, by decide⟩ + b * u ⟨1, by decide⟩) *
                  (c * v ⟨0, by decide⟩ + d * v ⟨1, by decide⟩) -
                  (a * v ⟨0, by decide⟩ + b * v ⟨1, by decide⟩) *
                  (c * u ⟨0, by decide⟩ + d * u ⟨1, by decide⟩) = 1 := by
        rw [hu0, hu1, hv0, hv1]; decide
      rw [← hdet]
      simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
      let u0 := u ⟨0, by decide⟩
      let u1 := u ⟨1, by decide⟩
      let v0 := v ⟨0, by decide⟩
      let v1 := v ⟨1, by decide⟩
      have e1 : a * u0 * (c * v0) = a * v0 * (c * u0) := by
        calc a * u0 * (c * v0) = a * (c * (u0 * v0)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc u0 c, Int.mul_comm u0 c, Int.mul_assoc]
          _ = a * (c * (v0 * u0)) := by rw [Int.mul_comm u0 v0]
          _ = a * v0 * (c * u0) := by
              rw [Int.mul_assoc, ← Int.mul_assoc v0 c, Int.mul_comm v0 c, Int.mul_assoc]
      have e2 : b * u1 * (d * v1) = b * v1 * (d * u1) := by
        calc b * u1 * (d * v1) = b * (d * (u1 * v1)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc u1 d, Int.mul_comm u1 d, Int.mul_assoc]
          _ = b * (d * (v1 * u1)) := by rw [Int.mul_comm u1 v1]
          _ = b * v1 * (d * u1) := by
              rw [Int.mul_assoc, ← Int.mul_assoc v1 d, Int.mul_comm v1 d, Int.mul_assoc]
      have e3 : a * u0 * (d * v1) = a * d * (u0 * v1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc u0 d, Int.mul_comm u0 d, Int.mul_assoc, ← Int.mul_assoc]
      have e4 : b * u1 * (c * v0) = b * c * (v0 * u1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc u1 c, Int.mul_comm u1 c, Int.mul_assoc,
            Int.mul_comm u1 v0, ← Int.mul_assoc]
      have e5 : a * v0 * (d * u1) = a * d * (v0 * u1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v0 d, Int.mul_comm v0 d, Int.mul_assoc, ← Int.mul_assoc]
      have e6 : b * v1 * (c * u0) = b * c * (u0 * v1) := by
        rw [Int.mul_assoc, ← Int.mul_assoc v1 c, Int.mul_comm v1 c, Int.mul_assoc,
            Int.mul_comm v1 u0, ← Int.mul_assoc]
      rw [e1, e2, e3, e4, e5, e6]
      dsimp only [u0, u1, v0, v1]
      omega
    have hnat := congrArg Int.natAbs hmul
    rw [Int.natAbs_mul] at hnat
    have hd1 : (a * d - b * c).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hnat
    change a * d - b * c = 1 ∨ a * d - b * c = -1
    omega
  · intro hdet y
    let s := det2 M
    have hs2 : s * s = 1 := by
      rcases hdet with h | h <;> simp [s, h]
    let u : Fin 2 → Int := fun i =>
      if i.val = 0 then s * (d * y ⟨0, by decide⟩ - b * y ⟨1, by decide⟩)
      else s * (-c * y ⟨0, by decide⟩ + a * y ⟨1, by decide⟩)
    refine ⟨u, ?_⟩
    funext i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      simp only [matApply, finSum, u, ite_true, show ¬ (0 + 1 = 0) by decide, ite_false, Int.add_zero]
      have h1 : a * (s * (d * y ⟨0, by decide⟩ - b * y ⟨1, by decide⟩)) +
          b * (s * (-c * y ⟨0, by decide⟩ + a * y ⟨1, by decide⟩)) =
          s * (a * d - b * c) * y ⟨0, by decide⟩ := by
        simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.neg_mul, Int.mul_neg]
        have e1 : a * (s * (d * y ⟨0, by decide⟩)) = s * (a * d) * y ⟨0, by decide⟩ := by
          rw [← Int.mul_assoc, Int.mul_comm a s, Int.mul_assoc, ← Int.mul_assoc a d, ← Int.mul_assoc]
        have e2 : b * (s * (c * y ⟨0, by decide⟩)) = s * (b * c) * y ⟨0, by decide⟩ := by
          rw [← Int.mul_assoc, Int.mul_comm b s, Int.mul_assoc, ← Int.mul_assoc b c, ← Int.mul_assoc]
        have e3 : a * (s * (b * y ⟨1, by decide⟩)) = b * (s * (a * y ⟨1, by decide⟩)) := by
          rw [← Int.mul_assoc, Int.mul_comm a s, Int.mul_assoc s a, ← Int.mul_assoc a b,
              Int.mul_comm a b, Int.mul_assoc b a, ← Int.mul_assoc s b, Int.mul_comm s b,
              Int.mul_assoc]
        rw [e1, e2, e3]
        omega
      change a * (s * (d * y ⟨0, by decide⟩ - b * y ⟨1, by decide⟩)) +
          b * (s * (-c * y ⟨0, by decide⟩ + a * y ⟨1, by decide⟩)) = y ⟨0, by decide⟩
      rw [h1]
      change s * s * y ⟨0, by decide⟩ = y ⟨0, by decide⟩
      rw [hs2, Int.one_mul]
    | succ iv' =>
      cases iv' with
      | zero =>
        simp only [matApply, finSum, u, ite_true, show ¬ (0 + 1 = 0) by decide, ite_false, Int.add_zero]
        have h1 : c * (s * (d * y ⟨0, by decide⟩ - b * y ⟨1, by decide⟩)) +
            d * (s * (-c * y ⟨0, by decide⟩ + a * y ⟨1, by decide⟩)) =
            s * (a * d - b * c) * y ⟨1, by decide⟩ := by
          simp only [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.neg_mul, Int.mul_neg]
          have e1 : d * (s * (a * y ⟨1, by decide⟩)) = s * (a * d) * y ⟨1, by decide⟩ := by
            rw [← Int.mul_assoc, Int.mul_comm d s, Int.mul_assoc, ← Int.mul_assoc d a,
                Int.mul_comm d a, ← Int.mul_assoc]
          have e2 : c * (s * (b * y ⟨1, by decide⟩)) = s * (b * c) * y ⟨1, by decide⟩ := by
            rw [← Int.mul_assoc, Int.mul_comm c s, Int.mul_assoc, ← Int.mul_assoc c b,
                Int.mul_comm c b, ← Int.mul_assoc]
          have e3 : c * (s * (d * y ⟨0, by decide⟩)) = d * (s * (c * y ⟨0, by decide⟩)) := by
            rw [← Int.mul_assoc, Int.mul_comm c s, Int.mul_assoc s c, ← Int.mul_assoc c d,
                Int.mul_comm c d, Int.mul_assoc d c, ← Int.mul_assoc s d, Int.mul_comm s d,
                Int.mul_assoc]
          rw [e1, e2, e3]
          omega
        change c * (s * (d * y ⟨0, by decide⟩ - b * y ⟨1, by decide⟩)) +
            d * (s * (-c * y ⟨0, by decide⟩ + a * y ⟨1, by decide⟩)) = y ⟨1, by decide⟩
        rw [h1]
        change s * s * y ⟨1, by decide⟩ = y ⟨1, by decide⟩
        rw [hs2, Int.one_mul]
      | succ _ => omega

/-! ### Part 3: K3 parity obstruction -/

private lemma polyAdd_len_eq (p q : List Int) (h : p.length = q.length) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [polyAdd, ih qs h]

private lemma polyAdd_reverse (p q : List Int) (h : p.length = q.length) :
    (polyAdd p q).reverse = polyAdd p.reverse q.reverse := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [polyAdd, List.reverse_cons]
      rw [ih qs h]
      have hlen : ps.reverse.length = qs.reverse.length := by simp [h]
      clear ih h
      generalize ps.reverse = p', qs.reverse = q' at hlen ⊢
      induction p' generalizing q' with
      | nil => cases q' <;> simp_all [polyAdd]
      | cons x xs ih' =>
        cases q' with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp [polyAdd, ih' ys hlen]

private lemma polyMul_step (p : List Int) (hp : p ≠ []) :
    polyMul [-1, 1] p = polyAdd (p.map (fun b => -b)) (0 :: p) := by
  simp only [polyMul]
  congr 1
  · simp
  · congr 1
    induction p with
    | nil => rfl
    | cons x xs _ => simp

private lemma polyMul_step_length (p : List Int) (hp : p ≠ []) :
    (polyMul [-1, 1] p).length = p.length + 1 := by
  rw [polyMul_step p hp]
  cases p with
  | nil => exact (hp rfl).elim
  | cons x xs =>
    simp only [List.map_cons, polyAdd, List.length_cons]
    clear hp
    induction xs generalizing x with
    | nil => simp [polyAdd]
    | cons y ys ih =>
      simp only [List.map_cons, polyAdd, List.length_cons]
      rw [ih y]

private lemma polyMul_step_ne_nil (p : List Int) (hp : p ≠ []) :
    polyMul [-1, 1] p ≠ [] := by
  intro h
  have := polyMul_step_length p hp
  rw [h] at this
  simp at this

private lemma polyAdd_comm (p q : List Int) : polyAdd p q = polyAdd q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs => simp [polyAdd, Int.add_comm, ih qs]

private lemma polyAdd_assoc (p q r : List Int) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  induction p generalizing q r with
  | nil => rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      cases r with
      | nil => rfl
      | cons c rs => simp [polyAdd, Int.add_assoc, ih qs rs]

private lemma polyAdd_map_mul (a b : Int) (q : List Int) :
    q.map (fun x => (a + b) * x) = polyAdd (q.map (fun x => a * x)) (q.map (fun x => b * x)) := by
  induction q with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, polyAdd]; rw [ih, Int.add_mul]

private lemma polyAdd_map_neg (p q : List Int) :
    polyAdd (p.map (fun x => -x)) (q.map (fun x => -x)) = (polyAdd p q).map (fun x => -x) := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a ps ih =>
    cases q with
    | nil => rfl
    | cons b qs =>
      simp only [List.map_cons, polyAdd, List.cons.injEq]
      exact ⟨by omega, ih qs⟩

private lemma polyMul_cons_zero (p q : List Int) (hp : p ≠ []) :
    polyMul (0 :: p) q = 0 :: polyMul p q := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons a as =>
    have h0 : q.map (fun b => (0 : Int) * b) = List.replicate q.length 0 := by
      induction q with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.length_cons, List.replicate_succ]; rw [ih, Int.zero_mul]
    have hlen : q.length ≤ (polyMul (a :: as) q).length + 1 := by
      clear hp h0
      cases as with
      | nil => simp [polyMul]
      | cons a' as' =>
        have hdef : polyMul (a :: a' :: as') q =
            polyAdd (q.map (fun b => a * b)) (0 :: polyMul (a' :: as') q) := rfl
        rw [hdef]
        have hlen_add : ∀ l₁ l₂ : List Int, l₁.length ≤ (polyAdd l₁ l₂).length := by
          intro l₁
          induction l₁ with
          | nil => intro l₂; exact Nat.zero_le _
          | cons x xs ih' =>
            intro l₂
            cases l₂ with
            | nil => simp [polyAdd]
            | cons y ys => simp only [polyAdd, List.length_cons]; exact Nat.succ_le_succ (ih' ys)
        have := hlen_add (q.map (fun b => a * b)) (0 :: polyMul (a' :: as') q)
        simp only [List.length_map] at this
        omega
    have hadd0 : ∀ (n : Nat) (l : List Int), n ≤ l.length → polyAdd (List.replicate n 0) l = l := by
      intro n
      induction n with
      | zero => intro l _; cases l <;> rfl
      | succ k ih =>
        intro l hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          simp only [List.length_cons] at hl
          simp [List.replicate_succ, polyAdd, ih xs (Nat.le_of_succ_le_succ hl)]
    have hdef0 : polyMul (0 :: a :: as) q = polyAdd (q.map (fun b => (0 : Int) * b)) (0 :: polyMul (a :: as) q) := rfl
    rw [hdef0, h0]
    exact hadd0 q.length (0 :: polyMul (a :: as) q) (by simpa using hlen)

private lemma polyMul_map_neg (p q : List Int) :
    polyMul (p.map (fun x => -x)) q = (polyMul p q).map (fun x => -x) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    cases ps with
    | nil =>
      simp only [List.map_cons, List.map_nil, polyMul, List.map_map]
      congr 1; funext x; simp
    | cons a' ps' =>
      have hL : polyMul (List.map (fun x => -x) (a :: a' :: ps')) q =
          polyAdd (q.map (fun b => -a * b)) (0 :: polyMul (List.map (fun x => -x) (a' :: ps')) q) := rfl
      have hR : polyMul (a :: a' :: ps') q =
          polyAdd (q.map (fun b => a * b)) (0 :: polyMul (a' :: ps') q) := rfl
      rw [hL, hR, ih]
      have h1 : q.map (fun b => -a * b) = (q.map (fun b => a * b)).map (fun x => -x) := by
        simp [List.map_map]
      have h2 : (0 : Int) :: (polyMul (a' :: ps') q).map (fun x => -x) =
          (0 :: polyMul (a' :: ps') q).map (fun x => -x) := by simp
      rw [h1, h2, polyAdd_map_neg]

private lemma polyMul_add_left (p1 p2 q : List Int) (hp1 : p1 ≠ []) (hp2 : p2 ≠ []) :
    polyMul (polyAdd p1 p2) q = polyAdd (polyMul p1 q) (polyMul p2 q) := by
  induction p1 generalizing p2 with
  | nil => exact (hp1 rfl).elim
  | cons a as ih =>
    cases p2 with
    | nil => exact (hp2 rfl).elim
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil =>
          simp only [polyAdd, polyMul]
          exact polyAdd_map_mul a b q
        | cons b' bs' =>
          simp only [polyAdd, polyMul]
          rw [polyAdd_map_mul a b q, polyAdd_assoc]
      | cons a' as' =>
        cases bs with
        | nil =>
          have hL : polyMul (polyAdd (a :: a' :: as') [b]) q =
              polyAdd (q.map (fun x => (a + b) * x)) (0 :: polyMul (a' :: as') q) := rfl
          have hR1 : polyMul (a :: a' :: as') q =
              polyAdd (q.map (fun x => a * x)) (0 :: polyMul (a' :: as') q) := rfl
          have hR2 : polyMul [b] q = q.map (fun x => b * x) := rfl
          rw [hL, hR1, hR2, polyAdd_map_mul a b q, polyAdd_assoc,
              polyAdd_comm (q.map (fun x => b * x)), ← polyAdd_assoc]
        | cons b' bs' =>
          have hne : polyAdd (a' :: as') (b' :: bs') ≠ [] := by simp [polyAdd]
          cases hpeq : polyAdd (a' :: as') (b' :: bs') with
          | nil => exact (hne hpeq).elim
          | cons c cs =>
            have hL : polyMul (polyAdd (a :: a' :: as') (b :: b' :: bs')) q =
                polyAdd (q.map (fun x => (a + b) * x)) (0 :: polyMul (polyAdd (a' :: as') (b' :: bs')) q) := by
              show polyMul ((a + b) :: polyAdd (a' :: as') (b' :: bs')) q = _
              rw [hpeq]; rfl
            have hR1 : polyMul (a :: a' :: as') q =
                polyAdd (q.map (fun x => a * x)) (0 :: polyMul (a' :: as') q) := rfl
            have hR2 : polyMul (b :: b' :: bs') q =
                polyAdd (q.map (fun x => b * x)) (0 :: polyMul (b' :: bs') q) := rfl
            rw [hL, hR1, hR2, ih (b' :: bs') (by simp) (by simp), polyAdd_map_mul a b q]
            have h0 : (0 : Int) :: polyAdd (polyMul (a' :: as') q) (polyMul (b' :: bs') q) =
                polyAdd (0 :: polyMul (a' :: as') q) (0 :: polyMul (b' :: bs') q) := by
              simp [polyAdd]
            rw [h0, polyAdd_assoc, polyAdd_assoc]
            congr 1
            rw [← polyAdd_assoc, polyAdd_comm (q.map (fun x => b * x)), polyAdd_assoc]

private lemma polyMul_step_assoc (p q : List Int) (hp : p ≠ []) (hq : q ≠ []) :
    polyMul (polyMul [-1, 1] p) q = polyMul [-1, 1] (polyMul p q) := by
  have hne : polyMul p q ≠ [] := by
    cases p with
    | nil => exact (hp rfl).elim
    | cons a as =>
      cases as with
      | nil => simp [polyMul, hq]
      | cons a' as' =>
        simp only [polyMul]
        cases q with
        | nil => exact (hq rfl).elim
        | cons b bs => simp [polyAdd]
  rw [polyMul_step p hp, polyMul_step (polyMul p q) hne]
  rw [polyMul_add_left (p.map (fun b => -b)) (0 :: p) q (by simp [hp]) (by simp)]
  rw [polyMul_map_neg, polyMul_cons_zero p q hp]

private lemma polyMul_step_reverse (p : List Int) (hp : p ≠ []) :
    (polyMul [-1, 1] p).reverse = (polyMul [-1, 1] p.reverse).map (fun x => -x) := by
  rw [polyMul_step p hp, polyMul_step p.reverse (by simp [hp])]
  have h1 : polyAdd (p.map (fun b => -b)) (0 :: p) =
      polyAdd (p.map (fun b => -b) ++ [0]) (0 :: p) := by
    have haux : ∀ (l₁ l₂ : List Int), l₁.length + 1 = l₂.length →
        polyAdd l₁ l₂ = polyAdd (l₁ ++ [0]) l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hl
        cases l₂ with
        | nil => simp at hl
        | cons b bs =>
          cases bs with
          | nil => simp [polyAdd]
          | cons _ _ => simp at hl
      | cons a as ih =>
        intro l₂ hl
        cases l₂ with
        | nil => simp at hl
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          simp [polyAdd, ih bs hl]
    exact haux (p.map (fun b => -b)) (0 :: p) (by simp)
  rw [h1, polyAdd_reverse _ _ (by simp)]
  have h2 : (p.map (fun b => -b) ++ [0]).reverse = 0 :: p.reverse.map (fun b => -b) := by
    simp [List.map_reverse]
  have h3 : (0 :: p).reverse = p.reverse ++ [0] := by simp
  rw [h2, h3]
  have h4 : ∀ (l : List Int),
      polyAdd (0 :: l.map (fun b => -b)) (l ++ [0]) =
      (polyAdd (l.map (fun b => -b)) (0 :: l)).map (fun x => -x) := by
    intro l
    cases l with
    | nil => simp [polyAdd]
    | cons a as =>
      simp only [List.map_cons, List.cons_append, polyAdd, Int.zero_add]
      congr 1
      · omega
      · induction as generalizing a with
        | nil => simp [polyAdd]
        | cons b bs ih =>
          simp only [List.map_cons, List.cons_append, polyAdd, List.cons.injEq]
          exact ⟨by omega, ih b⟩
  exact h4 p.reverse

private lemma polyAdd_map_neg_cons_len (b : Int) (bs : List Int) :
    (polyAdd (bs.map (fun x => -x)) (b :: bs)).length = bs.length + 1 := by
  induction bs generalizing b with
  | nil => simp [polyAdd]
  | cons c cs ih => simp [polyAdd, ih c]

private lemma polyMul_step_cancel (p q : List Int) (hp : p ≠ []) (hq : q ≠ [])
    (h : polyMul [-1, 1] p = polyMul [-1, 1] q) : p = q := by
  rw [polyMul_step p hp, polyMul_step q hq] at h
  have haux : ∀ (l₁ l₂ : List Int),
      polyAdd (l₁.map (fun b => -b)) (0 :: l₁) = polyAdd (l₂.map (fun b => -b)) (0 :: l₂) →
      l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ heq
      cases l₂ with
      | nil => rfl
      | cons b bs =>
        simp only [List.map_nil, List.map_cons, polyAdd, List.cons.injEq] at heq
        have hlen := congrArg List.length heq.2
        simp [polyAdd_map_neg_cons_len] at hlen
    | cons a as _ =>
      intro l₂ heq
      cases l₂ with
      | nil =>
        simp only [List.map_nil, List.map_cons, polyAdd, List.cons.injEq] at heq
        have hlen := congrArg List.length heq.2
        simp [polyAdd_map_neg_cons_len] at hlen
      | cons b bs =>
        simp only [List.map_cons, polyAdd, List.cons.injEq] at heq
        have hab : a = b := by omega
        subst hab
        congr 1
        have hrest : ∀ (x : Int) (xs ys : List Int),
            polyAdd (xs.map (fun b => -b)) (x :: xs) = polyAdd (ys.map (fun b => -b)) (x :: ys) →
            xs = ys := by
          intro x xs
          induction xs generalizing x with
          | nil =>
            intro ys heq'
            cases ys with
            | nil => rfl
            | cons c cs =>
              simp only [List.map_nil, List.map_cons, polyAdd, List.cons.injEq] at heq'
              have hlen := congrArg List.length heq'.2
              simp [polyAdd_map_neg_cons_len] at hlen
          | cons c cs ih' =>
            intro ys heq'
            cases ys with
            | nil =>
              simp only [List.map_nil, List.map_cons, polyAdd, List.cons.injEq] at heq'
              have hlen := congrArg List.length heq'.2
              simp [polyAdd_map_neg_cons_len] at hlen
            | cons d ds =>
              simp only [List.map_cons, polyAdd, List.cons.injEq] at heq'
              have hcd : c = d := by omega
              subst hcd
              congr 1
              exact ih' c ds heq'.2
        exact hrest a as bs heq.2
  exact haux p q h

private lemma polyMul_step_map_neg (p : List Int) (hp : p ≠ []) :
    polyMul [-1, 1] (p.map (fun x => -x)) = (polyMul [-1, 1] p).map (fun x => -x) := by
  rw [polyMul_step (p.map (fun x => -x)) (by simp [hp]), polyMul_step p hp]
  have haux : ∀ (l₁ l₂ : List Int),
      polyAdd (l₁.map (fun x => -x)) (l₂.map (fun x => -x)) =
      (polyAdd l₁ l₂).map (fun x => -x) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; simp [polyAdd]
    | cons a as ih =>
      intro l₂
      cases l₂ with
      | nil => simp [polyAdd]
      | cons b bs =>
        simp only [List.map_cons, polyAdd, List.cons.injEq]
        exact ⟨by omega, ih bs⟩
  have h1 : (p.map (fun x => -x)).map (fun b => -b) = (p.map (fun b => -b)).map (fun x => -x) := by
    simp
  have h2 : (0 : Int) :: p.map (fun x => -x) = (0 :: p).map (fun x => -x) := by simp
  rw [h1, h2, haux]

private lemma polyEval_one_eq_sum (L : List Int) : polyEval L 1 = L.sum := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [polyEval, ih]

private lemma polyEval_one_reverse (L : List Int) : polyEval L.reverse 1 = polyEval L 1 := by
  rw [polyEval_one_eq_sum, polyEval_one_eq_sum, List.sum_reverse]

private lemma polyEval_one_map_neg (L : List Int) : polyEval (L.map (fun x => -x)) 1 = -polyEval L 1 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, polyEval, Int.one_mul, ih]
    omega

private lemma polyPow_step_mul (a : Nat) (R : List Int) (hR : R ≠ []) :
    polyMul (polyPow [-1, 1] (a + 1)) R = polyMul [-1, 1] (polyMul (polyPow [-1, 1] a) R) := by
  simp only [polyPow]
  have hne : polyPow [-1, 1] a ≠ [] := by
    induction a with
    | zero => simp [polyPow]
    | succ k ih => exact polyMul_step_ne_nil _ ih
  exact polyMul_step_assoc (polyPow [-1, 1] a) R hne hR

private lemma polyMul_polyPow_ne_nil (m : Nat) (R : List Int) (hR : R ≠ []) :
    polyMul (polyPow [-1, 1] m) R ≠ [] := by
  induction m with
  | zero => simp [polyPow, polyMul, hR]
  | succ j ih =>
    rw [polyPow_step_mul j R hR]
    exact polyMul_step_ne_nil _ ih

private theorem part3a :
    ∀ (a : Nat) (R : List Int),
      R ≠ [] → polyEval R 1 ≠ 0 →
      (polyMul (polyPow [-1, 1] a) R).reverse = polyMul (polyPow [-1, 1] a) R →
      a % 2 = 0 := by
  intro a R hR hR1 hrev
  have hmap1 : ∀ L : List Int, L.map (fun b => (1 : Int) * b) = L := fun L => by
    induction L with | nil => rfl | cons x xs ih => simp
  have hmain : ∀ k : Nat,
      (polyMul (polyPow [-1, 1] k) R).reverse =
      if k % 2 = 0 then polyMul (polyPow [-1, 1] k) R.reverse
      else (polyMul (polyPow [-1, 1] k) R.reverse).map (fun x => -x) := by
    intro k
    induction k with
    | zero =>
      simp only [polyPow, polyMul, Nat.zero_mod, ite_true, hmap1]
    | succ m ih =>
      rw [polyPow_step_mul m R hR, polyPow_step_mul m R.reverse (by simp [hR])]
      rw [polyMul_step_reverse _ (polyMul_polyPow_ne_nil m R hR), ih]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ite_true, ite_false]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ite_true, ite_false]
        rw [polyMul_step_map_neg _ (polyMul_polyPow_ne_nil m R.reverse (by simp [hR]))]
        simp [List.map_map]
  have hcancel : ∀ k : Nat, ∀ P Q : List Int, P ≠ [] → Q ≠ [] →
      polyMul (polyPow [-1, 1] k) P = polyMul (polyPow [-1, 1] k) Q → P = Q := by
    intro k
    induction k with
    | zero =>
      intro P Q _ _ h
      simp only [polyPow, polyMul, hmap1] at h
      exact h
    | succ m ih =>
      intro P Q hP hQ h
      rw [polyPow_step_mul m P hP, polyPow_step_mul m Q hQ] at h
      exact ih P Q hP hQ
        (polyMul_step_cancel _ _ (polyMul_polyPow_ne_nil m P hP) (polyMul_polyPow_ne_nil m Q hQ) h)
  have hmap_neg_pow : ∀ k : Nat, ∀ Q : List Int, Q ≠ [] →
      (polyMul (polyPow [-1, 1] k) Q).map (fun x => -x) =
      polyMul (polyPow [-1, 1] k) (Q.map (fun x => -x)) := by
    intro k
    induction k with
    | zero =>
      intro Q _
      simp only [polyPow, polyMul, List.map_map]
      congr 1; funext x; simp
    | succ m ih =>
      intro Q hQ
      rw [polyPow_step_mul m Q hQ, polyPow_step_mul m (Q.map (fun x => -x)) (by simp [hQ])]
      rw [← polyMul_step_map_neg _ (polyMul_polyPow_ne_nil m Q hQ), ih Q hQ]
  by_cases ha : a % 2 = 0
  · exact ha
  · exfalso
    rw [hmain a, if_neg ha, hmap_neg_pow a R.reverse (by simp [hR])] at hrev
    have hReq : R.reverse.map (fun x => -x) = R :=
      hcancel a (R.reverse.map (fun x => -x)) R (by simp [hR]) hR hrev
    have hev := congrArg (fun L => polyEval L 1) hReq
    rw [polyEval_one_map_neg, polyEval_one_reverse] at hev
    omega

private theorem part3b :
    ∀ (S : Type) (r : Nat) (Q_gen : SymForm r)
       (m : S → Nat) (Q_s : ∀ s : S, SymForm (m s))
       (spMat : ∀ s : S, Fin (m s) → Fin r → Int),
      r % 2 = 1 →
      IsNonDegenerate Q_gen →
      (∀ s : S, m s % 2 = 0) →
      (∀ s : S, PreservesForm Q_gen (Q_s s) (spMat s)) →
      ∀ s : S, r < m s ∧ ¬ ∀ y : Fin (m s) → Int, ∃ u : Fin r → Int, matApply (spMat s) u = y := by
  intro S r Q_gen m Q_s spMat hr hnd hm hpres s
  have hlt : r < m s := by
    by_cases h : m s < r
    · exfalso
      obtain ⟨u, ⟨j, hj⟩, hMu⟩ := exists_nonzero_ker (m s) r (spMat s) h
      have h0 : matApply (spMat s) (fun _ => 0) = fun _ => 0 := by
        funext i; simp only [matApply, Int.mul_zero, finSum_zero]
      have hu0 := part2a r (m s) Q_gen (Q_s s) (spMat s) hnd (hpres s) u (fun _ => 0) (hMu.trans h0.symm)
      exact hj (congrFun hu0 j)
    · have hne : r ≠ m s := by have := hm s; omega
      omega
  exact ⟨hlt, part2b r (m s) (spMat s) hlt⟩

/-! ### Part 4: Explicit realizations -/

private lemma matApply_idMat {n : Nat} (u : Fin n → Int) : matApply (idMat n) u = u := by
  funext i
  simp only [matApply, idMat]
  rw [finSum_single i]
  · simp
  · intro j hj
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]

private theorem part4 :
    (∀ r : Nat,
        IsNonDegenerate (blowupForm r) ∧
        PreservesForm (blowupForm r) (blowupForm r) (idMat (r + 1)) ∧
        (∀ u v : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = matApply (idMat (r + 1)) v → u = v) ∧
        (∀ y : Fin (r + 1) → Int, ∃ u : Fin (r + 1) → Int, matApply (idMat (r + 1)) u = y)) ∧
      (PreservesForm hypForm4 hypForm twiceId2 ∧
        (∀ u v : Fin 2 → Int, matApply twiceId2 u = matApply twiceId2 v → u = v) ∧
        ¬ ∀ y : Fin 2 → Int, ∃ u : Fin 2 → Int, matApply twiceId2 u = y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      funext k
      let ek : Fin (r + 1) → Int := fun j => if j = k then 1 else 0
      have hk := hu ek
      simp only [formEval] at hk
      rw [finSum_single k] at hk
      · rw [finSum_single k] at hk
        · simp only [blowupForm, ek, ite_true, Int.mul_one] at hk
          split_ifs at hk <;> omega
        · intro j hj; simp [ek, hj]
      · intro i hi
        have hinner : finSum (fun j : Fin (r + 1) => (blowupForm r).gram i j * ek j) = 0 := by
          rw [finSum_single k]
          · have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
            simp [blowupForm, ek, hne]
          · intro j hj; simp [ek, hj]
        rw [hinner, Int.mul_zero]
    · intro u v; rw [matApply_idMat, matApply_idMat]
    · intro u v h; rwa [matApply_idMat, matApply_idMat] at h
    · intro y; exact ⟨y, matApply_idMat y⟩
  · intro u v
    simp only [formEval, matApply, finSum, hypForm4, hypForm, twiceId2]
    simp only [ite_true, show ¬ (0 = 0 + 1) by decide, show ¬ (0 + 1 = 0) by decide, ite_false,
      Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul]
    have h1 : 2 * u ⟨0, by decide⟩ * (2 * v ⟨1, by decide⟩) = u ⟨0, by decide⟩ * (4 * v ⟨1, by decide⟩) := by
      rw [Int.mul_comm 2 (u ⟨0, by decide⟩), Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    have h2 : 2 * u ⟨1, by decide⟩ * (2 * v ⟨0, by decide⟩) = u ⟨1, by decide⟩ * (4 * v ⟨0, by decide⟩) := by
      rw [Int.mul_comm 2 (u ⟨1, by decide⟩), Int.mul_assoc, ← Int.mul_assoc 2 2]
      rfl
    rw [h1, h2]
  · intro u v huv
    funext i
    have hi := congrFun huv i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      simp only [matApply, finSum, twiceId2, ite_true, show ¬ (0 = 0 + 1) by decide, ite_false,
        Int.zero_mul, Int.add_zero] at hi
      omega
    | succ iv' =>
      cases iv' with
      | zero =>
        simp only [matApply, finSum, twiceId2, ite_true, show ¬ (0 + 1 = 0) by decide, ite_false,
          Int.zero_mul, Int.add_zero, Int.zero_add] at hi
        omega
      | succ _ => omega
  · intro hsurj
    obtain ⟨u, hu⟩ := hsurj (fun _ => 1)
    have h0 := congrFun hu ⟨0, by decide⟩
    simp only [matApply, finSum, twiceId2, ite_true, show ¬ (0 = 0 + 1) by decide, ite_false,
      Int.zero_mul, Int.add_zero] at h0
    omega

end OMA.S_mo_293544

theorem OMA.solution : type_of% @OMA.S_mo_293544.main :=
  ⟨OMA.S_mo_293544.part1,
   ⟨OMA.S_mo_293544.part2a, OMA.S_mo_293544.part2b, OMA.S_mo_293544.part2c, OMA.S_mo_293544.part2d⟩,
   ⟨OMA.S_mo_293544.part3a, OMA.S_mo_293544.part3b⟩,
   OMA.S_mo_293544.part4⟩
