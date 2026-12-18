import OMAStatements.S_mo_152569
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_152569

namespace P152569

/-! ## Soundness -/

theorem evalTerm_lift (ρ : Nat → Nat) (c : Nat) (t : Term) :
    evalTerm ρ (liftTerm c t) = evalTerm (fun n => ρ (liftIdx c n)) t := by
  induction t with
  | zero => rfl
  | var n => simp only [liftTerm, evalTerm, liftIdx]; split_ifs <;> rfl
  | succ t ih => simp only [liftTerm, evalTerm, ih]
  | add a b iha ihb => simp only [liftTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp only [liftTerm, evalTerm, iha, ihb]

theorem evalTerm_subst (ρ : Nat → Nat) (c : Nat) (u t : Term) :
    evalTerm ρ (substTerm c u t) = evalTerm (shift0 ρ c (evalTerm ρ u)) t := by
  induction t with
  | zero => rfl
  | var n =>
    simp only [substTerm, evalTerm, shift0]
    split_ifs <;> rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | add a b iha ihb => simp only [substTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp only [substTerm, evalTerm, iha, ihb]

theorem env_lift0 (ρ : Nat → Nat) (c m : Nat) :
    (fun n => shift0 ρ 0 m (liftIdx (c + 1) n)) = shift0 (fun n => ρ (liftIdx c n)) 0 m := by
  funext n
  rcases n with _ | k
  · simp [shift0, liftIdx]
  · simp only [shift0, liftIdx]
    by_cases h1 : k < c
    · simp [h1]
    · simp [h1]

theorem sat_lift0 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) : ∀ (c : Nat) (ρ0 : Nat → Nat)
    (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ0 ρ2 (liftForm0 c φ) ↔ RamSat (fun n => ρ0 (liftIdx c n)) ρ2 φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; simp only [liftForm0, RamSat, evalTerm_lift]
  | mem t α X => intros; simp only [liftForm0, RamSat, evalTerm_lift]
  | imp a b iha ihb => intros; simp only [liftForm0, RamSat, iha, ihb]
  | all0 a ih =>
    intro c ρ0 ρ2
    simp only [liftForm0, RamSat, ih, env_lift0]
  | all2 α a ih => intros; simp only [liftForm0, RamSat, ih]

theorem env_subst0 (ρ : Nat → Nat) (c m v : Nat) :
    shift0 (shift0 ρ 0 m) (c + 1) v = shift0 (shift0 ρ c v) 0 m := by
  funext n
  rcases n with _ | k
  · simp [shift0]
  · simp only [shift0, Nat.add_sub_cancel]
    by_cases h1 : k < c
    · simp [h1, show k ≠ c by omega]
    · by_cases h2 : k = c
      · subst h2; simp
      · simp [h1, h2, show ¬ k < c by omega]
        rcases k with _ | k
        · omega
        · simp

theorem shift0_lift0 (ρ : Nat → Nat) (m : Nat) : (fun n => shift0 ρ 0 m (liftIdx 0 n)) = ρ := by
  funext n; simp [shift0, liftIdx]

theorem sat_subst0 {Λ : Type} [DecidableEq Λ] (φ : Form Λ) : ∀ (c : Nat) (u : Term) (ρ0 : Nat → Nat)
    (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ0 ρ2 (substForm0 c u φ) ↔ RamSat (shift0 ρ0 c (evalTerm ρ0 u)) ρ2 φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; simp only [substForm0, RamSat, evalTerm_subst]
  | mem t α X => intros; simp only [substForm0, RamSat, evalTerm_subst]
  | imp a b iha ihb => intros; simp only [substForm0, RamSat, iha, ihb]
  | all0 a ih =>
    intro c u ρ0 ρ2
    simp only [substForm0, RamSat, ih, evalTerm_lift, shift0_lift0, env_subst0]
  | all2 α a ih => intros; simp only [substForm0, RamSat, ih]

/-- rename level-β indices by `f`. -/
def ren2 {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ) (f : Nat → Nat) :
    Λ → Nat → Nat → Prop :=
  fun α n => if α = β then ρ2 β (f n) else ρ2 α n

theorem env_lift2 {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (α β : Λ) (c : Nat)
    (X : Nat → Prop) :
    ren2 (shift2 ρ2 α 0 X) β (liftIdx (if α = β then c + 1 else c)) =
      shift2 (ren2 ρ2 β (liftIdx c)) α 0 X := by
  funext γ n
  simp only [ren2, shift2, liftIdx]
  by_cases hab : α = β
  · subst hab
    by_cases hg : γ = α
    · subst hg
      rcases n with _ | k
      · simp
      · simp only [if_true]
        by_cases h1 : k < c <;> simp [h1]
    · simp [hg]
  · by_cases hg : γ = β
    · subst hg; simp [Ne.symm hab, hab]
    · simp only [hg, if_false]
      split_ifs <;> rfl

theorem sat_lift2 {Λ : Type} [DecidableEq Λ] (β : Λ) (φ : Form Λ) : ∀ (c : Nat) (ρ0 : Nat → Nat)
    (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ0 ρ2 (liftForm2 β c φ) ↔ RamSat ρ0 (ren2 ρ2 β (liftIdx c)) φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; rfl
  | mem t α X =>
    intro c ρ0 ρ2
    simp only [liftForm2, RamSat, ren2]
    split_ifs with h
    · subst h; rfl
    · rfl
  | imp a b iha ihb => intros; simp only [liftForm2, RamSat, iha, ihb]
  | all0 a ih => intros; simp only [liftForm2, RamSat, ih]
  | all2 α a ih =>
    intro c ρ0 ρ2
    simp only [liftForm2, RamSat, ih, env_lift2]

theorem env_subst2 {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (β : Λ) (c v : Nat)
    (X : Nat → Prop) :
    ren2 (shift2 ρ2 β 0 X) β (substIdx (c + 1) (v + 1)) =
      shift2 (ren2 ρ2 β (substIdx c v)) β 0 X := by
  funext γ n
  simp only [ren2, shift2, substIdx]
  by_cases hg : γ = β
  · subst hg
    rcases n with _ | k
    · simp
    · simp only [if_true]
      by_cases h1 : k < c
      · simp [h1]
      · by_cases h2 : k = c
        · simp [h2]
        · simp [h1, h2, show k ≠ 0 by omega]
  · simp [hg]

theorem env_subst2' {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (α β : Λ) (h : α ≠ β)
    (f : Nat → Nat) (X : Nat → Prop) :
    ren2 (shift2 ρ2 α 0 X) β f = shift2 (ren2 ρ2 β f) α 0 X := by
  funext γ n
  simp only [ren2, shift2]
  by_cases hg : γ = β
  · subst hg; simp [Ne.symm h]
  · by_cases hga : γ = α
    · subst hga; simp [hg, h]
    · simp [hg, hga]

theorem sat_subst2 {Λ : Type} [DecidableEq Λ] (β : Λ) (φ : Form Λ) : ∀ (c v : Nat) (ρ0 : Nat → Nat)
    (ρ2 : Λ → Nat → Nat → Prop),
    RamSat ρ0 ρ2 (substForm2 β c v φ) ↔ RamSat ρ0 (ren2 ρ2 β (substIdx c v)) φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; rfl
  | mem t α X =>
    intro c v ρ0 ρ2
    simp only [substForm2, RamSat, ren2]
    split_ifs with h
    · subst h; rfl
    · rfl
  | imp a b iha ihb => intros; simp only [substForm2, RamSat, iha, ihb]
  | all0 a ih => intros; simp only [substForm2, RamSat, ih]
  | all2 α a ih =>
    intro c v ρ0 ρ2
    by_cases h : α = β
    · subst h; simp only [substForm2, if_true, RamSat, ih, env_subst2]
    · simp only [substForm2, h, if_false, RamSat, ih, env_subst2' _ _ _ h]

theorem sat_indep {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (hirr : ∀ x, ¬ lt x x) (β : Λ)
    (φ : Form Λ) (hφ : LevelsBelow lt β φ) : ∀ (ρ0 : Nat → Nat) (ρ2 ρ2' : Λ → Nat → Nat → Prop),
    (∀ α, α ≠ β → ρ2 α = ρ2' α) → (RamSat ρ0 ρ2 φ ↔ RamSat ρ0 ρ2' φ) := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; rfl
  | mem t α X =>
    intro ρ0 ρ2 ρ2' h
    have : α ≠ β := fun e => hirr α (e ▸ hφ)
    simp only [RamSat, h α this]
  | imp a b iha ihb =>
    intro ρ0 ρ2 ρ2' h
    simp only [RamSat, iha hφ.1 ρ0 ρ2 ρ2' h, ihb hφ.2 ρ0 ρ2 ρ2' h]
  | all0 a ih =>
    intro ρ0 ρ2 ρ2' h
    simp only [RamSat]
    exact forall_congr' fun n => ih hφ _ _ _ h
  | all2 α a ih =>
    intro ρ0 ρ2 ρ2' h
    simp only [RamSat]
    refine forall_congr' fun X => ih hφ.2 _ _ _ ?_
    intro γ hγ
    funext n
    simp only [shift2]
    by_cases hga : γ = α
    · subst hga; simp [h γ hγ]
    · simp [hga, h γ hγ]

theorem fin_sound {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (hirr : ∀ x, ¬ lt x x)
    {φ : Form Λ} (π : FinProof Λ lt φ) :
    ∀ (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ0 ρ2 φ := by
  induction π with
  | axK φ ψ => intro ρ0 ρ2 h1 _; exact h1
  | axS φ ψ χ => intro ρ0 ρ2 h1 h2 h3; exact h1 h3 (h2 h3)
  | axDNE φ =>
    intro ρ0 ρ2 h
    by_contra hc
    exact h hc
  | axAll0Dist φ ψ => intro ρ0 ρ2 h1 h2 n; exact h1 n (h2 n)
  | axAll0Vac φ =>
    intro ρ0 ρ2 h n
    show RamSat _ _ (liftForm0 0 φ)
    rw [sat_lift0, shift0_lift0]; exact h
  | axAll0Inst φ t =>
    intro ρ0 ρ2 h
    show RamSat _ _ (substForm0 0 t φ)
    rw [sat_subst0]; exact h _
  | axAll2Dist α φ ψ => intro ρ0 ρ2 h1 h2 X; exact h1 X (h2 X)
  | axAll2Vac α φ =>
    intro ρ0 ρ2 h X
    show RamSat _ _ (liftForm2 α 0 φ)
    rw [sat_lift2]
    convert h using 2
    funext γ n
    simp only [ren2, shift2, liftIdx]
    split_ifs with h1 <;> first | omega | contradiction | (subst h1; rfl) | rfl
  | axAll2Inst α φ v =>
    intro ρ0 ρ2 h
    show RamSat _ _ (substForm2 α 0 v φ)
    rw [sat_subst2]
    convert h (ρ2 α v) using 2
    funext γ n
    simp only [ren2, shift2, substIdx]
    split_ifs with h1 h2 <;> first | omega | contradiction | (subst h1; rfl) | rfl
  | axEqRefl t => intros; rfl
  | axEqSymm t₁ t₂ => intro ρ0 ρ2 h; exact h.symm
  | axEqTrans t₁ t₂ t₃ => intro ρ0 ρ2 h1 h2; exact h1.trans h2
  | axEqCongSucc t₁ t₂ => intro ρ0 ρ2 h; simp only [RamSat, evalTerm] at *; omega
  | axEqCongAdd t₁ t₂ u₁ u₂ => intro ρ0 ρ2 h1 h2; simp only [RamSat, evalTerm] at *; omega
  | axEqCongMul t₁ t₂ u₁ u₂ =>
    intro ρ0 ρ2 h1 h2; simp only [RamSat, evalTerm] at *; rw [h1, h2]
  | axEqCongMem t₁ t₂ α X => intro ρ0 ρ2 h1 h2; simp only [RamSat] at *; rw [← h1]; exact h2
  | axZeroNeSucc t => intro ρ0 ρ2 h; simp only [RamSat, evalTerm] at h; omega
  | axSuccInj t₁ t₂ => intro ρ0 ρ2 h; simp only [RamSat, evalTerm] at *; omega
  | axAddZero t => intros; simp [RamSat, evalTerm]
  | axAddSucc t₁ t₂ => intros; simp only [RamSat, evalTerm]; omega
  | axMulZero t => intros; simp [RamSat, evalTerm]
  | axMulSucc t₁ t₂ => intros; simp only [RamSat, evalTerm]; ring
  | axInd φ =>
    intro ρ0 ρ2 h0 hs n
    simp only [RamSat] at *
    rw [sat_subst0] at h0
    induction n with
    | zero => simpa [evalTerm] using h0
    | succ n ih =>
      have := hs n ih
      rw [sat_subst0, sat_lift0] at this
      convert this using 1
      funext k
      rcases k with _ | k
      · simp [shift0, liftIdx, evalTerm]
      · simp [shift0, liftIdx]
  | axComp β φ hβ =>
    intro ρ0 ρ2 h
    apply h (fun n => RamSat (shift0 ρ0 0 n) ρ2 φ)
    intro n
    have key : RamSat (shift0 ρ0 0 n) (shift2 ρ2 β 0 (fun n => RamSat (shift0 ρ0 0 n) ρ2 φ)) φ ↔
        RamSat (shift0 ρ0 0 n) ρ2 φ := by
      apply sat_indep lt hirr β φ hβ
      intro α hα
      funext m
      simp [shift2, hα]
    have hm : RamSat (shift0 ρ0 0 n) (shift2 ρ2 β 0 (fun n => RamSat (shift0 ρ0 0 n) ρ2 φ))
        (Form.mem (Term.var 0) β 0) ↔ RamSat (shift0 ρ0 0 n) ρ2 φ := by
      simp [RamSat, shift2, evalTerm, shift0]
    intro hh
    apply hh
    · intro a; exact key.mpr (hm.mp a)
    · intro a; exact hm.mpr (key.mp a)
  | mp _ _ ih1 ih2 => intro ρ0 ρ2; exact ih1 ρ0 ρ2 (ih2 ρ0 ρ2)
  | gen0 _ ih => intro ρ0 ρ2 n; exact ih _ _
  | gen2 α _ ih => intro ρ0 ρ2 X; exact ih _ _

theorem eval_numeral (ρ : Nat → Nat) (n : Nat) : evalTerm ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, evalTerm, ih]

theorem omega_sound {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (hirr : ∀ x, ¬ lt x x)
    {φ : Form Λ} (π : OmegaProof Λ lt φ) :
    ∀ (ρ0 : Nat → Nat) (ρ2 : Λ → Nat → Nat → Prop), RamSat ρ0 ρ2 φ := by
  induction π with
  | ofFin p => exact fin_sound lt hirr p
  | mp _ _ ih1 ih2 => intro ρ0 ρ2; exact ih1 ρ0 ρ2 (ih2 ρ0 ρ2)
  | gen0 _ ih => intro ρ0 ρ2 n; exact ih _ _
  | gen2 α _ ih => intro ρ0 ρ2 X; exact ih _ _
  | omegaRule φ f ih =>
    intro ρ0 ρ2 n
    have := ih n ρ0 ρ2
    rw [sat_subst0, eval_numeral] at this
    exact this


/-! ## Completeness of the ω-rule for arithmetic sentences -/

section Compl
variable {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}

def ax {φ : Form Λ} (p : FinProof Λ lt φ) : OmegaProof Λ lt φ := .ofFin p

def weaken {φ ψ : Form Λ} (p : OmegaProof Λ lt ψ) : OmegaProof Λ lt (.imp φ ψ) :=
  .mp (ax (.axK ψ φ)) p

def impSelf (φ : Form Λ) : OmegaProof Λ lt (.imp φ φ) :=
  .mp (.mp (ax (.axS φ (.imp φ φ) φ)) (ax (.axK φ (.imp φ φ)))) (ax (.axK φ φ))

def sApp {φ ψ χ : Form Λ} (p : OmegaProof Λ lt (.imp φ (.imp ψ χ))) (q : OmegaProof Λ lt (.imp φ ψ)) :
    OmegaProof Λ lt (.imp φ χ) :=
  .mp (.mp (ax (.axS φ ψ χ)) p) q

def compP {φ ψ χ : Form Λ} (p : OmegaProof Λ lt (.imp φ ψ)) (q : OmegaProof Λ lt (.imp ψ χ)) :
    OmegaProof Λ lt (.imp φ χ) :=
  sApp (weaken q) p

def swapApp {A B C : Form Λ} (p : OmegaProof Λ lt (.imp A (.imp B C))) (q : OmegaProof Λ lt B) :
    OmegaProof Λ lt (.imp A C) :=
  sApp p (weaken q)

def botElim (ψ : Form Λ) : OmegaProof Λ lt (.imp .bot ψ) :=
  compP (ax (.axK .bot (fNot ψ))) (ax (.axDNE ψ))

def exFalso {φ ψ : Form Λ} (p : OmegaProof Λ lt (fNot φ)) : OmegaProof Λ lt (.imp φ ψ) :=
  compP p (botElim ψ)

def negImp {φ ψ : Form Λ} (p : OmegaProof Λ lt φ) (q : OmegaProof Λ lt (fNot ψ)) :
    OmegaProof Λ lt (fNot (.imp φ ψ)) :=
  compP (sApp (impSelf (.imp φ ψ)) (weaken p)) q

def eqSymmP {a b : Term} (p : OmegaProof Λ lt (.eq0 a b)) : OmegaProof Λ lt (.eq0 b a) :=
  .mp (ax (.axEqSymm a b)) p

def eqTransP {a b c : Term} (p : OmegaProof Λ lt (.eq0 a b)) (q : OmegaProof Λ lt (.eq0 b c)) :
    OmegaProof Λ lt (.eq0 a c) :=
  .mp (.mp (ax (.axEqTrans a b c)) p) q

def numAdd (a : Nat) : (b : Nat) →
    OmegaProof Λ lt (.eq0 (.add (numeral a) (numeral b)) (numeral (a + b)))
  | 0 => ax (.axAddZero (numeral a))
  | b + 1 => eqTransP (ax (.axAddSucc (numeral a) (numeral b)))
      (.mp (ax (.axEqCongSucc _ _)) (numAdd a b))

def numMul (a : Nat) : (b : Nat) →
    OmegaProof Λ lt (.eq0 (.mul (numeral a) (numeral b)) (numeral (a * b)))
  | 0 => ax (.axMulZero (numeral a))
  | b + 1 => eqTransP (eqTransP (ax (.axMulSucc (numeral a) (numeral b)))
      (.mp (.mp (ax (.axEqCongAdd _ _ _ _)) (numMul a b)) (ax (.axEqRefl (numeral a)))))
      (numAdd (a * b) a)

def termEval (ρ : Nat → Nat) : (t : Term) → TermClosedBelow 0 t →
    OmegaProof Λ lt (.eq0 t (numeral (evalTerm ρ t)))
  | .zero, _ => ax (.axEqRefl .zero)
  | .var n, h => absurd h (Nat.not_lt_zero n)
  | .succ t, h => .mp (ax (.axEqCongSucc _ _)) (termEval ρ t h)
  | .add a b, h => eqTransP (.mp (.mp (ax (.axEqCongAdd _ _ _ _)) (termEval ρ a h.1)) (termEval ρ b h.2))
      (numAdd _ _)
  | .mul a b, h => eqTransP (.mp (.mp (ax (.axEqCongMul _ _ _ _)) (termEval ρ a h.1)) (termEval ρ b h.2))
      (numMul _ _)

def numNe : (a b : Nat) → a ≠ b → OmegaProof Λ lt (fNot (.eq0 (numeral a) (numeral b)))
  | 0, 0, h => absurd rfl h
  | 0, b + 1, _ => ax (.axZeroNeSucc (numeral b))
  | a + 1, 0, _ => compP (ax (.axEqSymm (.succ (numeral a)) .zero)) (ax (.axZeroNeSucc (numeral a)))
  | a + 1, b + 1, h => compP (ax (.axSuccInj _ _)) (numNe a b (fun e => h (by rw [e])))

def atomFalse (ρ : Nat → Nat) (t1 t2 : Term) (h1 : TermClosedBelow 0 t1) (h2 : TermClosedBelow 0 t2)
    (hne : evalTerm ρ t1 ≠ evalTerm ρ t2) : OmegaProof Λ lt (fNot (.eq0 t1 t2)) :=
  let p1 : OmegaProof Λ lt _ := termEval ρ t1 h1
  let p2 : OmegaProof Λ lt _ := termEval ρ t2 h2
  let s1 : OmegaProof Λ lt (.imp (.eq0 t1 t2) (.eq0 (numeral (evalTerm ρ t1)) t2)) :=
    .mp (ax (.axEqTrans _ t1 t2)) (eqSymmP p1)
  let s2 := swapApp (ax (.axEqTrans (numeral (evalTerm ρ t1)) t2 _)) p2
  compP (compP s1 s2) (numNe _ _ hne)

def atomTrue (ρ : Nat → Nat) (t1 t2 : Term) (h1 : TermClosedBelow 0 t1) (h2 : TermClosedBelow 0 t2)
    (he : evalTerm ρ t1 = evalTerm ρ t2) : OmegaProof Λ lt (.eq0 t1 t2) :=
  eqTransP (termEval ρ t1 h1) (he ▸ eqSymmP (termEval ρ t2 h2))

end Compl

def IsAr {Λ : Type} : Form Λ → Prop
  | .bot => True
  | .eq0 _ _ => True
  | .mem _ _ _ => False
  | .imp a b => IsAr a ∧ IsAr b
  | .all0 a => IsAr a
  | .all2 _ _ => False

def FCl {Λ : Type} : Nat → Form Λ → Prop
  | _, .bot => True
  | k, .eq0 a b => TermClosedBelow k a ∧ TermClosedBelow k b
  | k, .mem t _ _ => TermClosedBelow k t
  | k, .imp a b => FCl k a ∧ FCl k b
  | k, .all0 a => FCl (k + 1) a
  | k, .all2 _ a => FCl k a

def fsz {Λ : Type} : Form Λ → Nat
  | .bot => 0
  | .eq0 _ _ => 0
  | .mem _ _ _ => 0
  | .imp a b => fsz a + fsz b + 1
  | .all0 a => fsz a + 1
  | .all2 _ a => fsz a + 1

theorem tcl_lift (u : Term) : ∀ (c k : Nat), TermClosedBelow k u → TermClosedBelow (k + 1) (liftTerm c u) := by
  induction u with
  | zero => intros; trivial
  | var n => intro c k h; simp only [liftTerm, TermClosedBelow] at *; split_ifs <;> simp [TermClosedBelow] <;> omega
  | succ t ih => intro c k h; exact ih c k h
  | add a b iha ihb => intro c k h; exact ⟨iha c k h.1, ihb c k h.2⟩
  | mul a b iha ihb => intro c k h; exact ⟨iha c k h.1, ihb c k h.2⟩

theorem tcl_subst (t : Term) : ∀ (c k : Nat) (u : Term), c ≤ k → TermClosedBelow k u →
    TermClosedBelow (k + 1) t → TermClosedBelow k (substTerm c u t) := by
  induction t with
  | zero => intros; trivial
  | var n =>
    intro c k u hc hu h; simp only [substTerm, TermClosedBelow] at *
    split_ifs <;> first | exact hu | (simp [TermClosedBelow]; omega)
  | succ t ih => intro c k u hc hu h; exact ih c k u hc hu h
  | add a b iha ihb => intro c k u hc hu h; exact ⟨iha c k u hc hu h.1, ihb c k u hc hu h.2⟩
  | mul a b iha ihb => intro c k u hc hu h; exact ⟨iha c k u hc hu h.1, ihb c k u hc hu h.2⟩

theorem fcl_subst {Λ : Type} (φ : Form Λ) : ∀ (c k : Nat) (u : Term), c ≤ k → TermClosedBelow k u →
    FCl (k + 1) φ → FCl k (substForm0 c u φ) := by
  induction φ with
  | bot => intros; trivial
  | eq0 a b => intro c k u hc hu h; exact ⟨tcl_subst a c k u hc hu h.1, tcl_subst b c k u hc hu h.2⟩
  | mem t α X => intro c k u hc hu h; exact tcl_subst t c k u hc hu h
  | imp a b iha ihb => intro c k u hc hu h; exact ⟨iha c k u hc hu h.1, ihb c k u hc hu h.2⟩
  | all0 a ih => intro c k u hc hu h; exact ih (c + 1) (k + 1) _ (by omega) (tcl_lift u 0 k hu) h
  | all2 α a ih => intro c k u hc hu h; exact ih c k u hc hu h

theorem tcl_numeral (k n : Nat) : TermClosedBelow k (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem fsz_subst {Λ : Type} (φ : Form Λ) : ∀ (c : Nat) (u : Term), fsz (substForm0 c u φ) = fsz φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 a b => intros; rfl
  | mem t α X => intros; rfl
  | imp a b iha ihb => intros; simp only [substForm0, fsz, iha, ihb]
  | all0 a ih => intros; simp only [substForm0, fsz, ih]
  | all2 α a ih => intros; simp only [substForm0, fsz, ih]

theorem isAr_subst {Λ : Type} (φ : Form Λ) : ∀ (c : Nat) (u : Term), IsAr φ → IsAr (substForm0 c u φ) := by
  induction φ with
  | bot => intros; trivial
  | eq0 a b => intros; trivial
  | mem t α X => intro c u h; exact h.elim
  | imp a b iha ihb => intro c u h; exact ⟨iha c u h.1, ihb c u h.2⟩
  | all0 a ih => intro c u h; exact ih _ _ h
  | all2 α a ih => intro c u h; exact h.elim

theorem compl {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (ρ2 : Λ → Nat → Nat → Prop) :
    ∀ (n : Nat) (φ : Form Λ), fsz φ ≤ n → IsAr φ → FCl 0 φ →
      (RamSat (fun _ => 0) ρ2 φ → Nonempty (OmegaProof Λ lt φ)) ∧
      (¬ RamSat (fun _ => 0) ρ2 φ → Nonempty (OmegaProof Λ lt (fNot φ))) := by
  intro n
  induction n with
  | zero =>
    intro φ hs ha hc
    cases φ with
    | bot => exact ⟨fun h => h.elim, fun _ => ⟨impSelf _⟩⟩
    | eq0 a b =>
      exact ⟨fun h => ⟨atomTrue _ a b hc.1 hc.2 h⟩, fun h => ⟨atomFalse _ a b hc.1 hc.2 h⟩⟩
    | mem => exact ha.elim
    | imp a b => simp [fsz] at hs
    | all0 a => simp [fsz] at hs
    | all2 => exact ha.elim
  | succ n ih =>
    intro φ hs ha hc
    cases φ with
    | bot => exact ⟨fun h => h.elim, fun _ => ⟨impSelf _⟩⟩
    | eq0 a b =>
      exact ⟨fun h => ⟨atomTrue _ a b hc.1 hc.2 h⟩, fun h => ⟨atomFalse _ a b hc.1 hc.2 h⟩⟩
    | mem => exact ha.elim
    | all2 => exact ha.elim
    | imp a b =>
      simp only [fsz] at hs
      have iha := ih a (by omega) ha.1 hc.1
      have ihb := ih b (by omega) ha.2 hc.2
      constructor
      · intro h
        by_cases hA : RamSat (fun _ => 0) ρ2 a
        · obtain ⟨p⟩ := ihb.1 (h hA); exact ⟨weaken p⟩
        · obtain ⟨p⟩ := iha.2 hA; exact ⟨exFalso p⟩
      · intro h
        have hA : RamSat (fun _ => 0) ρ2 a := by by_contra hA; exact h (fun x => (hA x).elim)
        have hB : ¬ RamSat (fun _ => 0) ρ2 b := fun hb => h (fun _ => hb)
        obtain ⟨p⟩ := iha.1 hA
        obtain ⟨q⟩ := ihb.2 hB
        exact ⟨negImp p q⟩
    | all0 a =>
      simp only [fsz] at hs
      have key : ∀ m : Nat, (RamSat (fun _ => 0) ρ2 (substForm0 0 (numeral m) a) →
          Nonempty (OmegaProof Λ lt (substForm0 0 (numeral m) a))) ∧
          (¬ RamSat (fun _ => 0) ρ2 (substForm0 0 (numeral m) a) →
          Nonempty (OmegaProof Λ lt (fNot (substForm0 0 (numeral m) a)))) := fun m =>
        ih _ (by rw [fsz_subst]; omega) (isAr_subst a 0 _ ha)
          (fcl_subst a 0 0 _ (le_refl 0) (tcl_numeral 0 m) hc)
      have sem : ∀ m, RamSat (fun _ => 0) ρ2 (substForm0 0 (numeral m) a) ↔
          RamSat (shift0 (fun _ => 0) 0 m) ρ2 a := fun m => by
        rw [sat_subst0, eval_numeral]
      constructor
      · intro h
        exact ⟨.omegaRule a fun m => ((key m).1 ((sem m).mpr (h m))).some⟩
      · intro h
        simp only [RamSat, not_forall] at h
        obtain ⟨m, hm⟩ := h
        obtain ⟨p⟩ := (key m).2 (fun x => hm ((sem m).mp x))
        exact ⟨compP (ax (.axAll0Inst a (numeral m))) p⟩

theorem liftArith_isAr {Λ : Type} (φ : ArithForm) : IsAr (liftArith φ : Form Λ) := by
  induction φ with
  | bot => trivial
  | eq0 => trivial
  | imp a b iha ihb => exact ⟨iha, ihb⟩
  | all0 a ih => exact ih

theorem liftArith_fcl {Λ : Type} (φ : ArithForm) : ∀ k, ArithClosedBelow k φ → FCl k (liftArith φ : Form Λ) := by
  induction φ with
  | bot => intros; trivial
  | eq0 => intro k h; exact h
  | imp a b iha ihb => intro k h; exact ⟨iha k h.1, ihb k h.2⟩
  | all0 a ih => intro k h; exact ih (k + 1) h

theorem liftArith_sat {Λ : Type} [DecidableEq Λ] (ρ2 : Λ → Nat → Nat → Prop) (φ : ArithForm) :
    ∀ ρ0, RamSat ρ0 ρ2 (liftArith φ) ↔ evalArith ρ0 φ := by
  induction φ with
  | bot => intros; rfl
  | eq0 => intros; rfl
  | imp a b iha ihb => intro ρ0; simp only [liftArith, RamSat, evalArith, iha, ihb]
  | all0 a ih =>
    intro ρ0; simp only [liftArith, RamSat, evalArith, ih]
    apply forall_congr'; intro n
    have : shift0 ρ0 0 n = fun k => if k = 0 then n else ρ0 (k - 1) := by
      funext k; simp [shift0]
    rw [this]

/-! ## Level collapse -/

def mapF {Λ : Type} (g : Λ → Nat) : Form Λ → Form Nat
  | .bot => .bot
  | .eq0 a b => .eq0 a b
  | .mem t α X => .mem t (g α) X
  | .imp a b => .imp (mapF g a) (mapF g b)
  | .all0 a => .all0 (mapF g a)
  | .all2 α a => .all2 (g α) (mapF g a)

theorem mapF_lift0 {Λ : Type} (g : Λ → Nat) (φ : Form Λ) : ∀ c, mapF g (liftForm0 c φ) = liftForm0 c (mapF g φ) := by
  induction φ with
  | bot => intros; rfl
  | eq0 => intros; rfl
  | mem => intros; rfl
  | imp a b iha ihb => intro c; simp only [liftForm0, mapF, iha, ihb]
  | all0 a ih => intro c; simp only [liftForm0, mapF, ih]
  | all2 α a ih => intro c; simp only [liftForm0, mapF, ih]

theorem mapF_subst0 {Λ : Type} (g : Λ → Nat) (φ : Form Λ) : ∀ c u, mapF g (substForm0 c u φ) = substForm0 c u (mapF g φ) := by
  induction φ with
  | bot => intros; rfl
  | eq0 => intros; rfl
  | mem => intros; rfl
  | imp a b iha ihb => intro c u; simp only [substForm0, mapF, iha, ihb]
  | all0 a ih => intro c u; simp only [substForm0, mapF, ih]
  | all2 α a ih => intro c u; simp only [substForm0, mapF, ih]

theorem mapF_lift2 {Λ : Type} [DecidableEq Λ] (g : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, g α = g β → α = β) →
    ∀ c, mapF g (liftForm2 β c φ) = liftForm2 (g β) c (mapF g φ) := by
  induction φ with
  | bot => intros; rfl
  | eq0 => intros; rfl
  | mem t α X =>
    intro h c
    simp only [formLevels, List.mem_singleton, forall_eq] at h
    by_cases hab : α = β
    · subst hab; simp [liftForm2, mapF]
    · have : g α ≠ g β := fun e => hab (h e)
      simp [liftForm2, mapF, hab, this]
  | imp a b iha ihb =>
    intro h c
    simp only [formLevels, List.mem_append] at h
    simp only [liftForm2, mapF, iha (fun x hx => h x (Or.inl hx)), ihb (fun x hx => h x (Or.inr hx))]
  | all0 a ih => intro h c; simp only [liftForm2, mapF, ih h]
  | all2 α a ih =>
    intro h c
    simp only [formLevels, List.mem_cons] at h
    have h' := ih (fun x hx => h x (Or.inr hx))
    by_cases hab : α = β
    · subst hab; simp [liftForm2, mapF, h']
    · have : g α ≠ g β := fun e => hab (h α (Or.inl rfl) e)
      simp [liftForm2, mapF, hab, this, h']

theorem mapF_subst2 {Λ : Type} [DecidableEq Λ] (g : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, g α = g β → α = β) →
    ∀ c v, mapF g (substForm2 β c v φ) = substForm2 (g β) c v (mapF g φ) := by
  induction φ with
  | bot => intros; rfl
  | eq0 => intros; rfl
  | mem t α X =>
    intro h c v
    simp only [formLevels, List.mem_singleton, forall_eq] at h
    by_cases hab : α = β
    · subst hab; simp [substForm2, mapF]
    · have : g α ≠ g β := fun e => hab (h e)
      simp [substForm2, mapF, hab, this]
  | imp a b iha ihb =>
    intro h c v
    simp only [formLevels, List.mem_append] at h
    simp only [substForm2, mapF, iha (fun x hx => h x (Or.inl hx)), ihb (fun x hx => h x (Or.inr hx))]
  | all0 a ih => intro h c v; simp only [substForm2, mapF, ih h]
  | all2 α a ih =>
    intro h c v
    simp only [formLevels, List.mem_cons] at h
    have h' := ih (fun x hx => h x (Or.inr hx))
    by_cases hab : α = β
    · subst hab; simp [substForm2, mapF, h']
    · have : g α ≠ g β := fun e => hab (h α (Or.inl rfl) e)
      simp [substForm2, mapF, hab, this, h']

theorem mapF_levelsBelow {Λ : Type} (lt : Λ → Λ → Prop) (g : Λ → Nat) (β : Λ) (φ : Form Λ) :
    (∀ α ∈ formLevels φ, lt α β → g α < g β) → LevelsBelow lt β φ →
    LevelsBelow (· < ·) (g β) (mapF g φ) := by
  induction φ with
  | bot => intros; trivial
  | eq0 => intros; trivial
  | mem t α X => intro h hb; exact h α (by simp [formLevels]) hb
  | imp a b iha ihb =>
    intro h hb
    exact ⟨iha (fun x hx => h x (by simp [formLevels, hx])) hb.1,
      ihb (fun x hx => h x (by simp [formLevels, hx])) hb.2⟩
  | all0 a ih => intro h hb; exact ih h hb
  | all2 α a ih =>
    intro h hb
    exact ⟨h α (by simp [formLevels]) hb.1, ih (fun x hx => h x (by simp [formLevels, hx])) hb.2⟩

theorem mapF_levels {Λ : Type} (g : Λ → Nat) (φ : Form Λ) : formLevels (mapF g φ) = (formLevels φ).map g := by
  induction φ with
  | bot => rfl
  | eq0 => rfl
  | mem => rfl
  | imp a b iha ihb => simp [formLevels, mapF, iha, ihb]
  | all0 a ih => simp [formLevels, mapF, ih]
  | all2 α a ih => simp [formLevels, mapF, ih]

theorem mapF_liftArith {Λ : Type} (g : Λ → Nat) (φ : ArithForm) : mapF g (liftArith φ : Form Λ) = liftArith φ := by
  induction φ with
  | bot => rfl
  | eq0 => rfl
  | imp a b iha ihb => simp [liftArith, mapF, iha, ihb]
  | all0 a ih => simp [liftArith, mapF, ih]

theorem mapPf {Λ : Type} [DecidableEq Λ] (lt : Λ → Λ → Prop) (g : Λ → Nat) (S : List Λ)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) (hmono : ∀ a ∈ S, ∀ b ∈ S, lt a b → g a < g b)
    {φ : Form Λ} (π : FinProof Λ lt φ) (hS : ∀ x ∈ proofLevels π, x ∈ S) :
    ∃ π' : FinProof Nat (· < ·) (mapF g φ), ∀ k ∈ proofLevels π', ∃ x, g x = k := by
  have rng : ∀ (φ : Form Λ), ∀ k ∈ formLevels (mapF g φ), ∃ x, g x = k := by
    intro φ k hk; rw [mapF_levels] at hk; obtain ⟨x, -, hx⟩ := List.mem_map.mp hk; exact ⟨x, hx⟩
  induction π with
  | axK φ ψ =>
    refine ⟨.axK (mapF g φ) (mapF g ψ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_append] at hk
    rcases hk with hk | hk <;> exact rng _ k hk
  | axS φ ψ χ =>
    refine ⟨.axS (mapF g φ) (mapF g ψ) (mapF g χ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_append] at hk
    rcases hk with (hk | hk) | hk <;> exact rng _ k hk
  | axDNE φ => exact ⟨.axDNE (mapF g φ), fun k hk => rng _ k hk⟩
  | axAll0Dist φ ψ =>
    refine ⟨.axAll0Dist (mapF g φ) (mapF g ψ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_append] at hk
    rcases hk with hk | hk <;> exact rng _ k hk
  | axAll0Vac φ =>
    have e : mapF g (.imp φ (.all0 (liftForm0 0 φ))) = .imp (mapF g φ) (.all0 (liftForm0 0 (mapF g φ))) := by
      simp only [mapF, mapF_lift0]
    rw [e]; exact ⟨.axAll0Vac (mapF g φ), fun k hk => rng _ k hk⟩
  | axAll0Inst φ t =>
    have e : mapF g (.imp (.all0 φ) (substForm0 0 t φ)) = .imp (.all0 (mapF g φ)) (substForm0 0 t (mapF g φ)) := by
      simp only [mapF, mapF_subst0]
    rw [e]; exact ⟨.axAll0Inst (mapF g φ) t, fun k hk => rng _ k hk⟩
  | axAll2Dist α φ ψ =>
    refine ⟨.axAll2Dist (g α) (mapF g φ) (mapF g ψ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_append, List.mem_cons] at hk
    rcases hk with hk | hk | hk
    · exact ⟨α, hk.symm⟩
    · exact rng _ k hk
    · exact rng _ k hk
  | axAll2Vac α φ =>
    have hinj' : ∀ x ∈ formLevels φ, g x = g α → x = α := fun x hx e =>
      hinj x (hS x (by simp [proofLevels, hx])) α (hS α (by simp [proofLevels])) e
    have e : mapF g (.imp φ (.all2 α (liftForm2 α 0 φ))) =
        .imp (mapF g φ) (.all2 (g α) (liftForm2 (g α) 0 (mapF g φ))) := by
      simp only [mapF, mapF_lift2 g α φ hinj']
    rw [e]
    refine ⟨.axAll2Vac (g α) (mapF g φ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_cons] at hk
    rcases hk with hk | hk
    · exact ⟨α, hk.symm⟩
    · exact rng _ k hk
  | axAll2Inst α φ v =>
    have hinj' : ∀ x ∈ formLevels φ, g x = g α → x = α := fun x hx e =>
      hinj x (hS x (by simp [proofLevels, hx])) α (hS α (by simp [proofLevels])) e
    have e : mapF g (.imp (.all2 α φ) (substForm2 α 0 v φ)) =
        .imp (.all2 (g α) (mapF g φ)) (substForm2 (g α) 0 v (mapF g φ)) := by
      simp only [mapF, mapF_subst2 g α φ hinj']
    rw [e]
    refine ⟨.axAll2Inst (g α) (mapF g φ) v, ?_⟩
    intro k hk; simp only [proofLevels, List.mem_cons] at hk
    rcases hk with hk | hk
    · exact ⟨α, hk.symm⟩
    · exact rng _ k hk
  | axEqRefl t => exact ⟨.axEqRefl t, fun k hk => by simp [proofLevels] at hk⟩
  | axEqSymm a b => exact ⟨.axEqSymm a b, fun k hk => by simp [proofLevels] at hk⟩
  | axEqTrans a b c => exact ⟨.axEqTrans a b c, fun k hk => by simp [proofLevels] at hk⟩
  | axEqCongSucc a b => exact ⟨.axEqCongSucc a b, fun k hk => by simp [proofLevels] at hk⟩
  | axEqCongAdd a b c d => exact ⟨.axEqCongAdd a b c d, fun k hk => by simp [proofLevels] at hk⟩
  | axEqCongMul a b c d => exact ⟨.axEqCongMul a b c d, fun k hk => by simp [proofLevels] at hk⟩
  | axEqCongMem a b α X =>
    refine ⟨.axEqCongMem a b (g α) X, fun k hk => ?_⟩
    simp only [proofLevels, List.mem_singleton] at hk
    exact ⟨α, hk.symm⟩
  | axZeroNeSucc t => exact ⟨.axZeroNeSucc t, fun k hk => by simp [proofLevels] at hk⟩
  | axSuccInj a b => exact ⟨.axSuccInj a b, fun k hk => by simp [proofLevels] at hk⟩
  | axAddZero t => exact ⟨.axAddZero t, fun k hk => by simp [proofLevels] at hk⟩
  | axAddSucc a b => exact ⟨.axAddSucc a b, fun k hk => by simp [proofLevels] at hk⟩
  | axMulZero t => exact ⟨.axMulZero t, fun k hk => by simp [proofLevels] at hk⟩
  | axMulSucc a b => exact ⟨.axMulSucc a b, fun k hk => by simp [proofLevels] at hk⟩
  | axInd φ =>
    have e : mapF g (.imp (substForm0 0 .zero φ)
          (.imp (.all0 (.imp φ (substForm0 0 (.succ (.var 0)) (liftForm0 1 φ)))) (.all0 φ))) =
        .imp (substForm0 0 .zero (mapF g φ))
          (.imp (.all0 (.imp (mapF g φ) (substForm0 0 (.succ (.var 0)) (liftForm0 1 (mapF g φ)))))
            (.all0 (mapF g φ))) := by
      simp only [mapF, mapF_subst0, mapF_lift0]
    rw [e]; exact ⟨.axInd (mapF g φ), fun k hk => rng _ k hk⟩
  | axComp β φ hβ =>
    have hm : ∀ x ∈ formLevels φ, lt x β → g x < g β := fun x hx h =>
      hmono x (hS x (by simp [proofLevels, hx])) β (hS β (by simp [proofLevels])) h
    refine ⟨.axComp (g β) (mapF g φ) (mapF_levelsBelow lt g β φ hm hβ), ?_⟩
    intro k hk; simp only [proofLevels, List.mem_cons] at hk
    rcases hk with hk | hk
    · exact ⟨β, hk.symm⟩
    · exact rng _ k hk
  | mp p q ih1 ih2 =>
    obtain ⟨p', hp⟩ := ih1 (fun x hx => hS x (by simp [proofLevels, hx]))
    obtain ⟨q', hq⟩ := ih2 (fun x hx => hS x (by simp [proofLevels, hx]))
    refine ⟨.mp p' q', fun k hk => ?_⟩
    simp only [proofLevels, List.mem_append] at hk
    rcases hk with hk | hk
    · exact hp k hk
    · exact hq k hk
  | gen0 p ih =>
    obtain ⟨p', hp⟩ := ih hS
    exact ⟨.gen0 p', hp⟩
  | gen2 α p ih =>
    obtain ⟨p', hp⟩ := ih (fun x hx => hS x (by simp [proofLevels, hx]))
    refine ⟨.gen2 (g α) p', fun k hk => ?_⟩
    simp only [proofLevels, List.mem_cons] at hk
    rcases hk with hk | hk
    · exact ⟨α, hk.symm⟩
    · exact hp k hk

theorem collapse : ∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt],
      IsStrictLinearOrder lt →
      ∀ (φ : ArithForm),
        FinProof Λ lt (liftArith φ) →
        ∃ (N : Nat) (π' : FinProof Nat (· < ·) (liftArith φ)),
          ∀ k, k ∈ proofLevels π' → k < N := by
  intro Λ _ lt _ hlt φ π
  obtain ⟨hirr, htr, htri⟩ := hlt
  let S := (proofLevels π).toFinset
  let g : Λ → Nat := fun a => (S.filter (fun b => lt b a)).card
  have hmono : ∀ a ∈ proofLevels π, ∀ b ∈ proofLevels π, lt a b → g a < g b := by
    intro a ha b hb hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, S, List.mem_toFinset]; exact ⟨ha, hab⟩
      · simp only [Finset.mem_filter]; exact fun h => hirr a h.2
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, htr _ _ _ hx.2 hab⟩
  have hinj : ∀ a ∈ proofLevels π, ∀ b ∈ proofLevels π, g a = g b → a = b := by
    intro a ha b hb e
    rcases htri a b with h | h | h
    · exact absurd e (Nat.ne_of_lt (hmono a ha b hb h))
    · exact h
    · exact absurd e (Nat.ne_of_gt (hmono b hb a ha h))
  obtain ⟨π', hπ'⟩ := mapPf lt g (proofLevels π) hinj hmono π (fun x hx => hx)
  have fin : ∀ ψ, ψ = liftArith φ → ∀ π' : FinProof Nat (· < ·) ψ,
      (∀ k ∈ proofLevels π', ∃ x, g x = k) →
      ∃ (N : Nat) (π'' : FinProof Nat (· < ·) (liftArith φ)), ∀ k ∈ proofLevels π'', k < N := by
    rintro ψ rfl π' hπ'
    refine ⟨S.card + 1, π', fun k hk => ?_⟩
    obtain ⟨x, rfl⟩ := hπ' k hk
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  exact fin _ (mapF_liftArith g φ) π' hπ'

end P152569

open P152569 in
theorem OMA.solution : type_of% @OMA.S_mo_152569.main := by
  refine ⟨collapse, ?_, ?_, ?_, ?_⟩
  · intro Λ _ lt hlt φ π ρ0 ρ2
    exact omega_sound lt hlt.1 π ρ0 ρ2
  · intro Λ _ lt hlt
    have h : OmegaProof Λ lt .bot → False := fun π => omega_sound lt hlt.1 π (fun _ => 0) (fun _ _ _ => True)
    exact ⟨h, fun π => h (.ofFin π)⟩
  · intro Λ _ lt hlt φ hφ
    constructor
    · rintro ⟨π⟩
      exact (liftArith_sat (fun _ _ _ => True) φ _).mp (omega_sound lt hlt.1 π _ _)
    · intro h
      exact (compl lt (fun _ _ _ => True) _ (liftArith φ) le_rfl (liftArith_isAr φ)
        (liftArith_fcl φ 0 hφ)).1 ((liftArith_sat _ φ _).mpr h)
  · refine ⟨.all0 (.eq0 (.var 0) (.var 0)), .omegaRule _ fun n =>
      .mp (.mp (.ofFin (.axK (.eq0 (numeral n) (numeral n))
        (fEx2 n (.all0 (fIff (.mem (.var 0) n 0) .bot))))) (.ofFin (.axEqRefl (numeral n))))
        (.ofFin (.axComp n .bot trivial)), ?_⟩
    intro N
    refine ⟨N, le_rfl, N, Or.inr ?_⟩
    simp [UsesLevel, proofLevels]
