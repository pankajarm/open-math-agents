import OMAStatements.S_mo_337688

namespace Mo337688Proof

open OMA.S_mo_337688

/-! ## Section 1: Double-Negation Stability of `SatNeg` -/

theorem satNeg_dne {i : Nat} : ∀ (φ : Form i) (ρ : Env), ¬¬ SatNeg ρ φ → SatNeg ρ φ
  | .bot, _, h => h id
  | .eq0 t₁ t₂, ρ, h =>
    if heq : evalTerm (ρ 0) t₁ = evalTerm (ρ 0) t₂ then heq
    else False.elim (h heq)
  | .mem0 _ _ _, _, h => fun hn => h (fun hnn => hnn hn)
  | .memHi _ _ _ _, _, h => fun hn => h (fun hnn => hnn hn)
  | .imp _ ψ, ρ, h => fun hφ =>
    satNeg_dne ψ ρ (fun hnψ => h (fun himp => hnψ (himp hφ)))
  | .all _ _ φ, _, h => fun x =>
    satNeg_dne φ _ (fun hn => h (fun hall => hn (hall x)))

/-! ## Section 2: Environment & Substitution Lemmas -/

theorem envInsert_self (ρ : Env) (k c : Nat) (x : Obj k) :
    envInsert ρ k c x k = shiftObj (ρ k) c x := by
  dsimp only [envInsert]
  rw [dif_pos rfl]

theorem envInsert_other (ρ : Env) {j k : Nat} (hjk : j ≠ k) (c : Nat) (x : Obj k) :
    envInsert ρ k c x j = ρ j := by
  dsimp only [envInsert]
  rw [dif_neg hjk]

theorem shiftObj_liftIdx {k : Nat} (f : Nat → Obj k) (c : Nat) (x : Obj k) (n : Nat) :
    shiftObj f c x (liftIdx c n) = f n := by
  dsimp only [shiftObj, liftIdx]
  by_cases h : n < c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem shiftObj_substIdx {k : Nat} (f : Nat → Obj k) (c v n : Nat) :
    shiftObj f c (f v) n = f (substIdx c v n) := by
  dsimp only [shiftObj, substIdx]
  by_cases h1 : n < c
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : n = c
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]

theorem shiftObj_comm {k : Nat} (f : Nat → Obj k) (c : Nat) (x y : Obj k) :
    shiftObj (shiftObj f c x) 0 y = shiftObj (shiftObj f 0 y) (c + 1) x := by
  funext n
  dsimp only [shiftObj]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.not_lt_zero, ite_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
    by_cases h1 : m < c
    · have h1' : m + 1 < c + 1 := by omega
      simp only [h1, h1', ite_true]
    · have h1' : ¬ (m + 1 < c + 1) := by omega
      by_cases h2 : m = c
      · subst h2; simp
      · have h2' : ¬ (m + 1 = c + 1) := by omega
        have hm0 : ¬ (m = 0) := by omega
        simp only [h1, h1', h2, h2', hm0, ite_false]

theorem envInsert_comm_ne (ρ : Env) {k m : Nat} (hkm : k ≠ m) (c : Nat) (x : Obj k) (y : Obj m) :
    envInsert (envInsert ρ k c x) m 0 y = envInsert (envInsert ρ m 0 y) k c x := by
  funext j
  by_cases hjm : j = m
  · subst hjm
    rw [envInsert_self, envInsert_other _ hkm.symm, envInsert_other _ hkm.symm, envInsert_self]
  · rw [envInsert_other _ hjm]
    by_cases hjk : j = k
    · subst hjk
      rw [envInsert_self, envInsert_self, envInsert_other _ hkm]
    · rw [envInsert_other _ hjk, envInsert_other _ hjk, envInsert_other _ hjm]

theorem envInsert_comm_eq (ρ : Env) (k c : Nat) (x y : Obj k) :
    envInsert (envInsert ρ k c x) k 0 y = envInsert (envInsert ρ k 0 y) k (c + 1) x := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    rw [envInsert_self, envInsert_self, envInsert_self, envInsert_self]
    exact shiftObj_comm (ρ j) c x y
  · rw [envInsert_other _ hjk, envInsert_other _ hjk, envInsert_other _ hjk, envInsert_other _ hjk]

theorem evalTerm_liftTerm (ρ0 : Nat → Obj 0) (c : Nat) (x : Obj 0) (t : Term) :
    evalTerm (shiftObj ρ0 c x) (liftTerm c t) = evalTerm ρ0 t := by
  induction t with
  | zero => rfl
  | var n =>
    dsimp only [liftTerm]
    by_cases h : n < c
    · rw [if_pos h]; dsimp only [evalTerm, shiftObj]; rw [if_pos h]
    · rw [if_neg h]; dsimp only [evalTerm, shiftObj]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  | succ t ih => simp only [liftTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp only [liftTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp only [liftTerm, evalTerm, ih₁, ih₂]

theorem evalTerm_substTerm (ρ0 : Nat → Obj 0) (c : Nat) (u t : Term) :
    evalTerm ρ0 (substTerm c u t) = evalTerm (shiftObj ρ0 c (evalTerm ρ0 u)) t := by
  induction t with
  | zero => rfl
  | var n =>
    dsimp only [substTerm]
    by_cases h1 : n < c
    · rw [if_pos h1]; dsimp only [evalTerm, shiftObj]; rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n = c
      · rw [if_pos h2]; subst h2; simp [evalTerm, shiftObj]
      · rw [if_neg h2]; simp [evalTerm, shiftObj, h1, h2]
        rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp only [substTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp only [substTerm, evalTerm, ih₁, ih₂]

theorem satNeg_liftForm {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (k c : Nat) (x : Obj k),
      SatNeg (envInsert ρ k c x) (liftForm k c φ) ↔ SatNeg ρ φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, k, c, x => by
    dsimp only [liftForm]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl]
      dsimp only [SatNeg]
      rw [envInsert_self, evalTerm_liftTerm, evalTerm_liftTerm]
    · rw [if_neg hk]
      dsimp only [SatNeg]
      rw [envInsert_other _ (Ne.symm hk)]
  | .mem0 t h X, ρ, k, c, x => by
    dsimp only [liftForm, SatNeg]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true, show (0 : Nat) ≠ 1 by omega, ite_false]
      rw [envInsert_self, envInsert_other _ (by omega : (1 : Nat) ≠ 0), evalTerm_liftTerm]
    · rw [if_neg hk0]
      by_cases hk1 : k = 1
      · subst hk1
        rw [if_pos rfl, envInsert_self, envInsert_other _ (by omega : (0 : Nat) ≠ 1), shiftObj_liftIdx]
      · rw [if_neg hk1, envInsert_other _ (Ne.symm hk0), envInsert_other _ (Ne.symm hk1)]
  | .memHi m h xIdx XIdx, ρ, k, c, x => by
    dsimp only [liftForm, SatNeg]
    by_cases hk1 : k = m + 1
    · subst hk1
      rw [if_pos rfl, if_neg (by omega : m + 1 ≠ m + 2),
          envInsert_self, envInsert_other _ (by omega : m + 2 ≠ m + 1), shiftObj_liftIdx]
    · rw [if_neg hk1]
      by_cases hk2 : k = m + 2
      · subst hk2
        rw [if_pos rfl, envInsert_self, envInsert_other _ (by omega : m + 1 ≠ m + 2), shiftObj_liftIdx]
      · rw [if_neg hk2, envInsert_other _ (Ne.symm hk1), envInsert_other _ (Ne.symm hk2)]
  | .imp φ ψ, ρ, k, c, x => by
    dsimp only [liftForm, SatNeg]
    rw [satNeg_liftForm φ ρ k c x, satNeg_liftForm ψ ρ k c x]
  | .all m hm φ, ρ, k, c, x => by
    dsimp only [liftForm, SatNeg]
    by_cases hkm : k = m
    · subst hkm
      rw [if_pos rfl]
      constructor
      · intro hall y
        have h1 := hall y
        rw [envInsert_comm_eq] at h1
        exact (satNeg_liftForm φ (envInsert ρ k 0 y) k (c + 1) x).mp h1
      · intro hall y
        rw [envInsert_comm_eq]
        exact (satNeg_liftForm φ (envInsert ρ k 0 y) k (c + 1) x).mpr (hall y)
    · rw [if_neg hkm]
      constructor
      · intro hall y
        have h1 := hall y
        rw [envInsert_comm_ne _ hkm] at h1
        exact (satNeg_liftForm φ (envInsert ρ m 0 y) k c x).mp h1
      · intro hall y
        rw [envInsert_comm_ne _ hkm]
        exact (satNeg_liftForm φ (envInsert ρ m 0 y) k c x).mpr (hall y)

theorem satNeg_substForm0 {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (c : Nat) (u : Term),
      SatNeg ρ (substForm0 c u φ) ↔ SatNeg (envInsert ρ 0 c (evalTerm (ρ 0) u)) φ
  | .bot, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, c, u => by
    dsimp only [substForm0, SatNeg]
    rw [envInsert_self ρ 0 c (evalTerm (ρ 0) u), evalTerm_substTerm, evalTerm_substTerm]
  | .mem0 t h X, ρ, c, u => by
    dsimp only [substForm0, SatNeg]
    rw [envInsert_self ρ 0 c (evalTerm (ρ 0) u),
        envInsert_other ρ (by omega : (1 : Nat) ≠ 0) c (evalTerm (ρ 0) u), evalTerm_substTerm]
  | .memHi m h xIdx XIdx, ρ, c, u => by
    dsimp only [substForm0, SatNeg]
    rw [envInsert_other ρ (by omega : m + 1 ≠ 0) c (evalTerm (ρ 0) u),
        envInsert_other ρ (by omega : m + 2 ≠ 0) c (evalTerm (ρ 0) u)]
  | .imp φ ψ, ρ, c, u => by
    dsimp only [substForm0, SatNeg]
    rw [satNeg_substForm0 φ ρ c u, satNeg_substForm0 ψ ρ c u]
  | .all m hm φ, ρ, c, u => by
    dsimp only [substForm0]
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl]
      dsimp only [SatNeg]
      constructor
      · intro hall y
        have h1 := (satNeg_substForm0 φ (envInsert ρ 0 0 y) (c + 1) (liftTerm 0 u)).mp (hall y)
        rw [envInsert_self, evalTerm_liftTerm] at h1
        rw [envInsert_comm_eq ρ 0 c (evalTerm (ρ 0) u) y]
        exact h1
      · intro hall y
        apply (satNeg_substForm0 φ (envInsert ρ 0 0 y) (c + 1) (liftTerm 0 u)).mpr
        rw [envInsert_self, evalTerm_liftTerm]
        have h1 := hall y
        rw [envInsert_comm_eq ρ 0 c (evalTerm (ρ 0) u) y] at h1
        exact h1
    · rw [if_neg hm0]
      dsimp only [SatNeg]
      constructor
      · intro hall y
        have h1 := (satNeg_substForm0 φ (envInsert ρ m 0 y) c u).mp (hall y)
        rw [envInsert_other ρ (Ne.symm hm0) 0 y] at h1
        rw [envInsert_comm_ne ρ (Ne.symm hm0) c (evalTerm (ρ 0) u) y]
        exact h1
      · intro hall y
        apply (satNeg_substForm0 φ (envInsert ρ m 0 y) c u).mpr
        rw [envInsert_other ρ (Ne.symm hm0) 0 y]
        have h1 := hall y
        rw [envInsert_comm_ne ρ (Ne.symm hm0) c (evalTerm (ρ 0) u) y] at h1
        exact h1

theorem satNeg_substFormHi {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (k c v : Nat) (hk : 1 ≤ k),
      SatNeg ρ (substFormHi k c v φ) ↔ SatNeg (envInsert ρ k c (ρ k v)) φ
  | .bot, _, _, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, k, c, v, hk => by
    dsimp only [substFormHi, SatNeg]
    rw [envInsert_other _ (by omega : (0 : Nat) ≠ k)]
  | .mem0 t h X, ρ, k, c, v, _ => by
    dsimp only [substFormHi, SatNeg]
    rw [envInsert_other _ (by omega : (0 : Nat) ≠ k)]
    by_cases hk1 : k = 1
    · subst hk1
      rw [if_pos rfl, envInsert_self, shiftObj_substIdx]
    · rw [if_neg hk1, envInsert_other _ (Ne.symm hk1)]
  | .memHi m h xIdx XIdx, ρ, k, c, v, _ => by
    dsimp only [substFormHi, SatNeg]
    by_cases hk1 : k = m + 1
    · subst hk1
      rw [if_pos rfl, if_neg (by omega : m + 1 ≠ m + 2),
          envInsert_self, envInsert_other _ (by omega : m + 2 ≠ m + 1), shiftObj_substIdx]
    · rw [if_neg hk1]
      by_cases hk2 : k = m + 2
      · subst hk2
        rw [if_pos rfl, envInsert_self, envInsert_other _ (by omega : m + 1 ≠ m + 2), shiftObj_substIdx]
      · rw [if_neg hk2, envInsert_other _ (Ne.symm hk1), envInsert_other _ (Ne.symm hk2)]
  | .imp φ ψ, ρ, k, c, v, hk => by
    dsimp only [substFormHi, SatNeg]
    rw [satNeg_substFormHi φ ρ k c v hk, satNeg_substFormHi ψ ρ k c v hk]
  | .all m hm φ, ρ, k, c, v, hk => by
    dsimp only [substFormHi]
    by_cases hkm : k = m
    · subst hkm
      rw [if_pos rfl]
      dsimp only [SatNeg]
      constructor
      · intro hall y
        have h1 := (satNeg_substFormHi φ (envInsert ρ k 0 y) k (c + 1) (v + 1) hk).mp (hall y)
        rw [envInsert_self] at h1
        have hv : shiftObj (ρ k) 0 y (v + 1) = ρ k v := by
          dsimp only [shiftObj]; simp
        rw [hv] at h1
        rw [envInsert_comm_eq]
        exact h1
      · intro hall y
        apply (satNeg_substFormHi φ (envInsert ρ k 0 y) k (c + 1) (v + 1) hk).mpr
        rw [envInsert_self]
        have hv : shiftObj (ρ k) 0 y (v + 1) = ρ k v := by
          dsimp only [shiftObj]; simp
        rw [hv]
        have h1 := hall y
        rw [envInsert_comm_eq] at h1
        exact h1
    · rw [if_neg hkm]
      dsimp only [SatNeg]
      constructor
      · intro hall y
        have h1 := (satNeg_substFormHi φ (envInsert ρ m 0 y) k c v hk).mp (hall y)
        rw [envInsert_other _ hkm] at h1
        rw [envInsert_comm_ne _ hkm]
        exact h1
      · intro hall y
        apply (satNeg_substFormHi φ (envInsert ρ m 0 y) k c v hk).mpr
        rw [envInsert_other _ hkm]
        have h1 := hall y
        rw [envInsert_comm_ne _ hkm] at h1
        exact h1

/-! ## Section 3: Soundness of `Z_i` (Part 1) -/

theorem satNeg_fNot {i : Nat} (ρ : Env) (φ : Form i) :
    SatNeg ρ (fNot φ) ↔ ¬ SatNeg ρ φ := Iff.rfl

theorem satNeg_fIff {i : Nat} (ρ : Env) (φ ψ : Form i) :
    SatNeg ρ (fIff φ ψ) ↔ (SatNeg ρ φ ↔ SatNeg ρ ψ) := by
  dsimp only [fIff, fAnd, fNot, SatNeg]
  constructor
  · intro h
    constructor
    · intro hφ
      exact satNeg_dne ψ ρ (fun hnψ => h (fun h1 => False.elim (hnψ (h1 hφ))))
    · intro hψ
      exact satNeg_dne φ ρ (fun hnφ => h (fun _ h2 => hnφ (h2 hψ)))
  · intro ⟨h1, h2⟩ hn
    exact hn h1 h2

theorem soundness {i : Nat} : ∀ {φ : Form i}, Proof i φ → ∀ (ρ : Env), SatNeg ρ φ
  | _, .axK _ _, _ => fun h _ => h
  | _, .axS _ _ _, _ => fun h1 h2 h3 => h1 h3 (h2 h3)
  | _, .axDNE φ, ρ => fun h => satNeg_dne φ ρ h
  | _, .axAllDist _ _ _ _, _ => fun h1 h2 x => h1 x (h2 x)
  | _, .axAllVac k _ φ, ρ => fun h x => (satNeg_liftForm φ ρ k 0 x).mpr h
  | _, .axAllInst0 φ t, ρ => fun hall =>
    (satNeg_substForm0 φ ρ 0 t).mpr (hall (evalTerm (ρ 0) t))
  | _, .axAllInstHi k _ φ v, ρ => fun hall =>
    (satNeg_substFormHi φ ρ (k + 1) 0 v (Nat.succ_pos k)).mpr (hall (ρ (k + 1) v))
  | _, .axEqRefl _, _ => rfl
  | _, .axEqSymm _ _, _ => fun h => h.symm
  | _, .axEqTrans _ _ _, _ => fun h1 h2 => h1.trans h2
  | _, .axEqCongSucc _ _, _ => fun h => congrArg (· + 1) h
  | _, .axEqCongAdd _ _ _ _, _ => fun h1 h2 => by dsimp only [SatNeg, evalTerm] at h1 h2 ⊢; rw [h1, h2]
  | _, .axEqCongMul _ _ _ _, _ => fun h1 h2 => by dsimp only [SatNeg, evalTerm] at h1 h2 ⊢; rw [h1, h2]
  | _, .axEqCongMem0 _ _ _ _, _ => fun h1 h2 => by dsimp only [SatNeg] at h1 h2 ⊢; rw [← h1]; exact h2
  | _, .axZeroNeSucc _, _ => fun h => Nat.noConfusion h
  | _, .axSuccInj _ _, _ => fun h => Nat.succ.inj h
  | _, .axAddZero _, _ => Nat.add_zero _
  | _, .axAddSucc _ _, _ => Nat.add_succ _ _
  | _, .axMulZero _, _ => Nat.mul_zero _
  | _, .axMulSucc _ _, _ => Nat.mul_succ _ _
  | _, .axInd φ, ρ => fun hbase hstep n => by
    induction n with
    | zero =>
      exact (satNeg_substForm0 φ ρ 0 .zero).mp hbase
    | succ m ih =>
      have h1 := hstep m ih
      have h2 := (satNeg_substForm0 (liftForm 0 1 φ) (envInsert ρ 0 0 m) 0 (.succ (.var 0))).mp h1
      have hval : evalTerm (envInsert ρ 0 0 m 0) (.succ (.var 0)) = m + 1 := by
        dsimp only [evalTerm, envInsert, shiftObj]; rfl
      rw [hval] at h2
      have hcomm := envInsert_comm_eq ρ 0 0 m (m + 1)
      rw [hcomm] at h2
      exact (satNeg_liftForm φ (envInsert ρ 0 0 (m + 1)) 0 1 m).mp h2
  | _, .axComp0 h φ, ρ => fun hall => by
    let P : Obj 1 := fun n => SatNeg (envInsert ρ 0 0 n) φ
    apply hall P
    intro n
    apply (satNeg_fIff _ _ _).mpr
    dsimp only [SatNeg, evalTerm]
    rw [envInsert_self, envInsert_other _ (by omega : (1 : Nat) ≠ 0), envInsert_self]
    have h0 : shiftObj (envInsert ρ 1 0 P 0) 0 n 0 = n := rfl
    have h1 : shiftObj (ρ 1) 0 P 0 = P := rfl
    rw [h0, h1]
    rw [envInsert_comm_ne ρ (by omega : (1 : Nat) ≠ 0) 0 P n]
    rw [satNeg_liftForm φ (envInsert ρ 0 0 n) 1 0 P]
    exact ⟨fun hnn => satNeg_dne φ _ hnn, fun hp hn => hn hp⟩
  | _, .axCompHi k h φ, ρ => fun hall => by
    let P : Obj (k + 2) := fun x => SatNeg (envInsert ρ (k + 1) 0 x) φ
    apply hall P
    intro x
    apply (satNeg_fIff _ _ _).mpr
    dsimp only [SatNeg]
    rw [envInsert_self, envInsert_other _ (by omega : k + 2 ≠ k + 1), envInsert_self]
    have h0 : shiftObj (envInsert ρ (k + 2) 0 P (k + 1)) 0 x 0 = x := rfl
    have h1 : shiftObj (ρ (k + 2)) 0 P 0 = P := rfl
    rw [h0, h1]
    rw [envInsert_comm_ne ρ (by omega : k + 2 ≠ k + 1) 0 P x]
    rw [satNeg_liftForm φ (envInsert ρ (k + 1) 0 x) (k + 2) 0 P]
    exact ⟨fun hnn => satNeg_dne φ _ hnn, fun hp hn => hn hp⟩
  | _, .mp π₁ π₂, ρ => soundness π₁ ρ (soundness π₂ ρ)
  | _, .gen _ _ π, ρ => fun x => soundness π (envInsert ρ _ 0 x)

/-! ## Section 4: Consistency, Cantor Separation, Tarski Undefinability (Parts 2–4) -/

def defaultObj : (k : Nat) → Obj k
  | 0 => (0 : Nat)
  | _ + 1 => fun _ => False

def defaultEnv : Env := fun k _ => defaultObj k

theorem consistent (i : Nat) (π : Proof i .bot) : False :=
  soundness π defaultEnv

theorem part2_con (i x : Nat) : Con i x :=
  fun π _ => consistent i π

theorem part3_cantor (i : Nat) :
    ¬ ∃ f : Obj i → Obj (i + 1), ∀ P : Obj (i + 1), ∃ a : Obj i, f a = P := by
  rintro ⟨f, hf⟩
  rcases hf (fun a => ¬ f a a) with ⟨a, ha⟩
  have hiff : f a a ↔ ¬ f a a := by
    constructor
    · intro h; rw [ha] at h; exact h
    · intro h; rw [ha]; exact h
  exact hiff.mp (hiff.mpr (fun h => hiff.mp h h)) (hiff.mpr (fun h => hiff.mp h h))

theorem part4_tarski (α : Type) (T : α → Prop)
    (hdiag : ∀ P : α → Prop, ∃ d : α, T d ↔ P d) : False := by
  rcases hdiag (fun x => ¬ T x) with ⟨d, hd⟩
  have hnt : ¬ T d := fun h => hd.mp h h
  exact hnt (hd.mpr hnt)

end Mo337688Proof

theorem OMA.solution : type_of% @OMA.S_mo_337688.main :=
  ⟨fun _ _ π ρ => Mo337688Proof.soundness π ρ,
   Mo337688Proof.part2_con,
   Mo337688Proof.consistent,
   ⟨fun x => Mo337688Proof.part2_con 1 x, Mo337688Proof.consistent 1⟩,
   Mo337688Proof.part3_cantor,
   Mo337688Proof.part4_tarski⟩
