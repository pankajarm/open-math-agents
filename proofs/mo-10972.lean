import OMAStatements.S_mo_10972

-- SPDX-License-Identifier: Apache-2.0
-- Proof of mo-10972 (massively parallel Q&A site = P^NP).
-- Section 1 adapts the BitstringEncoding and finite-alphabet FinTM2 poly-time combinators
-- from FormalConjecturesForMathlib.Computability.BitstringEncoding (Apache-2.0) and
-- @pankajarm's ComplexityTheory.P_ne_NP.R16.H1 / R12.H2 (https://lefttosolve.com/r/100712,
-- adapted from @davegoldblatt #166323 and Pedro Bessa @nijv #6723).


namespace OMA.Mo10972
open Computability Turing StateTransition BigOperators
class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool
namespace BitstringEncoding
variable {α β : Type*}
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a
theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none
@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]
@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input
theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega
private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]
theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)
@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l
end BitstringEncoding
open BitstringEncoding
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ c : Turing.TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode
      (BitstringEncoding.toEncoding (α := β)).encode f,
    ∀ k, Finite (c.tm.Γ k)
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime (BitstringEncoding.toEncoding (α := α)).encode,
    fun _ => by dsimp [idComputableInPolyTime, idComputer]; exact inferInstance⟩
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool
private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ
private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg
private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt
private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)
private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt
private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩
private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)
@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []
private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)
private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []
private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)
private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval
private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]
private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]
theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf, hMf⟩
  rcases hg with ⟨Mg, hMg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  refine ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }, ?_⟩
  intro k; rcases k with _ | kf | kg
  · exact inferInstance
  · exact hMf kf
  · exact hMg kg
private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool
private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ
private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf
private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)
private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)
private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt
private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩
private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)
@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other
private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)
private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]
private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]
private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]
private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]
private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]
theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf, hMf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }, ?_⟩
  intro k; rcases k with _ | kf
  · exact inferInstance
  · exact hMf kf
private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)
private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)
private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]
private lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
private lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
private lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
private lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
private lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))
private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select
private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)
private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl
private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl
private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval
@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []
private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)
private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]
private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]
private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]
private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]
private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]
private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]
private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]
private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]
private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]
private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _
private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]
private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi, hMi⟩
  rcases hstep with ⟨Ms, hMs⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  refine ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }, ?_⟩
  intro k; rcases k with _ | ki | ks
  · exact inferInstance
  · exact hMi ki
  · exact hMs ks
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh, hMh⟩
  have hh' : IsPolyTime h := ⟨Mh, hMh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp
theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1
def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
private lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
private lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
private lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
private lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega
theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
lemma poly_snoc {α : Type} [BitstringEncoding α] {f : α → List Bool} {b : α → Bool}
    (hf : IsPolyTime f) (hb : IsPolyTime b) : IsPolyTime (fun u => f u ++ [b u]) :=
  isPolyTime_comp (isPolyTime_pair hf (isPolyTime_comp hb isPolyTime_singleton)) isPolyTime_append
lemma poly_delimit : IsPolyTime delimit := by
  have block : IsPolyTime (fun b : Bool => [true, b]) :=
    poly_snoc (isPolyTime_const [true]) isPolyTime_id
  have blocks := isPolyTime_flatMap block
  convert poly_snoc blocks (isPolyTime_const false) using 1
  funext xs
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change true :: b :: delimit xs = true :: b :: (xs.flatMap (fun a => [true, a]) ++ [false])
    rw [ih]
lemma poly_and {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x && b x) := by
  convert isPolyTime_ite ha hb (isPolyTime_const false) using 1
  funext x
  cases a x <;> rfl
lemma poly_or {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x || b x) := by
  convert isPolyTime_ite ha (isPolyTime_const true) hb using 1
  funext x
  cases a x <;> rfl
lemma poly_not {α : Type} [BitstringEncoding α] {a : α → Bool}
    (ha : IsPolyTime a) : IsPolyTime (fun x => !(a x)) := by
  convert isPolyTime_ite ha (isPolyTime_const false) (isPolyTime_const true) using 1
  funext x
  cases a x <;> rfl
end OMA.Mo10972
namespace OMA.Mo10972
open Computability Turing StateTransition BigOperators BitstringEncoding OMA.S_mo_10972
local instance instKFin2 (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin2 (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin2 (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin2 (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
section GeneralComp
private structure GCompData (γ : Type) where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ γ
  inG : tmG.Γ tmG.k₀ ≃ γ
  γFin : Fintype γ
  γInh : Inhabited γ
private abbrev GCompData.CK {γ : Type} (C : GCompData γ) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev GCompData.CΛ {γ : Type} (C : GCompData γ) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev GCompData.Cσ {γ : Type} (C : GCompData γ) : Type := Option γ × C.tmF.σ × C.tmG.σ
private abbrev GCompData.cΓ {γ : Type} (C : GCompData γ) : C.CK → Type
  | Sum.inl _ => γ
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg
private def GCompData.liftF {γ : Type} (C : GCompData γ) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)
private def GCompData.liftG {γ : Type} (C : GCompData γ) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt
private def GCompData.cStmt {γ : Type} (C : GCompData γ) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD C.γInh.default)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD C.γInh.default))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)
private abbrev GCompData.cTM {γ : Type} (C : GCompData γ) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  kFin := @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ C.tmF.kFin C.tmG.kFin)
  kDecidableEq := @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ C.tmF.kDecidableEq C.tmG.kDecidableEq)
  ΛFin := @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ C.tmF.ΛFin C.tmG.ΛFin)
  σFin := @instFintypeProd _ _ (@instFintypeOption _ C.γFin) (@instFintypeProd _ _ C.tmF.σFin C.tmG.σFin)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt
private abbrev GCompData.initVar {γ : Type} (C : GCompData γ) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)
@[simp]
private def GCompData.mergeF {γ : Type} (C : GCompData γ)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []
private def GCompData.embedF {γ : Type} (C : GCompData γ) (next : C.CΛ) (v1 : Option γ) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  ⟨match c.l with
    | some lf => some (Sum.inr (Sum.inl lf))
    | none => some next,
   (v1, c.var, v3), C.mergeF c.stk⟩
private lemma gcomp_stepAux_liftF {γ : Type} (C : GCompData γ) (next : C.CΛ) (v1 : Option γ) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [GCompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [GCompData.liftF, TM2.stepAux, GCompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [GCompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [GCompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [GCompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl
private lemma gcomp_sim_tmF {γ : Type} (C : GCompData γ) (v1 : Option γ) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢; rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (gcomp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval
@[simp]
private def GCompData.mergeG {γ : Type} (C : GCompData γ)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []
private def GCompData.embedG {γ : Type} (C : GCompData γ) (v1 : Option γ) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  ⟨c.l.map fun lg => Sum.inr (Sum.inr lg), (v1, v2, c.var), C.mergeG c.stk⟩
private lemma gcomp_stepAux_liftG {γ : Type} (C : GCompData γ) (v1 : Option γ) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [GCompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [GCompData.liftG, TM2.stepAux, GCompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [GCompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [GCompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [GCompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl
private lemma gcomp_sim_tmG {γ : Type} (C : GCompData γ) (v1 : Option γ) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢; rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (gcomp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval
private lemma gcomp_rev1 {γ : Type} (C : GCompData γ) (ys : List γ) :
    ∀ S : ∀ k : C.CK, List (C.cΓ k),
      S (Sum.inr (Sum.inl C.tmF.k₁)) = List.map C.outF.invFun ys →
      ∃ S' : ∀ k : C.CK, List (C.cΓ k),
        (flip bind C.cTM.step)^[ys.length + 1]
          (some ⟨some (Sum.inl 0), C.initVar, S⟩) =
          some ⟨some (Sum.inl 1), C.initVar, S'⟩ ∧
        S' (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
        S' (Sum.inl ()) = ys.reverse ++ S (Sum.inl ()) ∧
        (∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S' k = S k) := by
  induction ys with
  | nil =>
    intro S hS
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ = _
      simp only [TM2.step, TM2.stepAux, GCompData.cStmt, GCompData.initVar, hS,
        List.map_nil, List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false,
        List.tail_nil]; rfl
    · intro k hk1 _; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    intro S hS
    let S1 := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (List.map C.outF.invFun ys))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S1⟩ := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ = _
      simp only [TM2.step, TM2.stepAux, GCompData.cStmt, GCompData.initVar, hS, S1,
        List.map_cons, List.head?_cons, Option.map_some, Equiv.toFun_as_coe, Equiv.invFun_as_coe,
        Equiv.apply_symm_apply, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons,
        Function.update_of_ne (show (Sum.inl () : C.CK) ≠ Sum.inr (Sum.inl C.tmF.k₁) by simp)]; rfl
    obtain ⟨S2, heval, h21, h20, h2o⟩ := ih S1 (by simp [S1])
    refine ⟨S2, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply]
      dsimp only [flip, bind, Option.bind]
      rw [hstep]; exact heval
    · rw [h20]; simp [S1, List.reverse_cons, List.append_assoc]
    · intro k hk1 hk0; rw [h2o k hk1 hk0]; simp [S1, Function.update_of_ne hk0, Function.update_of_ne hk1]
private lemma gcomp_rev2 {γ : Type} (C : GCompData γ) (zs : List γ) :
    ∀ S : ∀ k : C.CK, List (C.cΓ k),
      S (Sum.inl ()) = zs →
      ∃ S' : ∀ k : C.CK, List (C.cΓ k),
        (flip bind C.cTM.step)^[zs.length + 1]
          (some ⟨some (Sum.inl 1), C.initVar, S⟩) =
          some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, S'⟩ ∧
        S' (Sum.inl ()) = [] ∧
        S' (Sum.inr (Sum.inr C.tmG.k₀)) =
          List.map C.inG.invFun zs.reverse ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
        (∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S' k = S k) := by
  induction zs with
  | nil =>
    intro S hS
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ = _
      simp only [TM2.step, TM2.stepAux, GCompData.cStmt, GCompData.initVar, hS,
        List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]; rfl
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    intro S hS
    let S1 := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀)) (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S1⟩ := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ = _
      simp only [TM2.step, TM2.stepAux, GCompData.cStmt, GCompData.initVar, hS, S1,
        List.head?_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]; rfl
    obtain ⟨S2, heval, h20, h2g, h2o⟩ := ih S1 (by simp [S1])
    refine ⟨S2, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply]
      dsimp only [flip, bind, Option.bind]
      rw [hstep]; exact heval
    · rw [h2g]; simp [S1, List.reverse_cons, List.map_append, List.append_assoc]
    · intro k hk0 hkg; rw [h2o k hk0 hkg]; simp [S1, Function.update_of_ne hkg, Function.update_of_ne hk0]
theorem tm2_poly_comp {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : ∃ c : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (c.tm.Γ k))
    (hg : ∃ c : TM2ComputableInPolyTime eb ec g, ∀ k, Finite (c.tm.Γ k)) :
    ∃ c : TM2ComputableInPolyTime ea ec (fun x => g (f x)), ∀ k, Finite (c.tm.Γ k) := by
  rcases hf with ⟨Mf, hMf⟩
  rcases hg with ⟨Mg, hMg⟩
  let C : GCompData βΓ := {
    tmF := Mf.tm, tmG := Mg.tm, outF := Mf.outputAlphabet, inG := Mg.inputAlphabet,
    γFin := inferInstance, γInh := inferInstance
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L := ea x
    let Y := eb (f x)
    let Z := ec (g (f x))
    let ef := Mf.outputsFun x
    let eg := Mg.outputsFun (f x)
    have hYlen : Y.length ≤ polyY.eval L.length := by
      have hstk := evals_stk_length_le C.tmF ef.steps
        (initList C.tmF (List.map Mf.inputAlphabet.invFun L))
        (haltList C.tmF (List.map Mf.outputAlphabet.invFun Y))
        ef.evals_in_steps C.tmF.k₁
      have h0 := initList_stk_length_le C.tmF (List.map Mf.inputAlphabet.invFun L) C.tmF.k₁
      have h1 : (haltList C.tmF (List.map Mf.outputAlphabet.invFun Y)).stk C.tmF.k₁ =
          List.map Mf.outputAlphabet.invFun Y := haltList_stk_k1 _ _
      rw [h1, List.length_map] at hstk
      rw [List.length_map] at h0
      have hmul : ef.steps * Bf ≤ Mf.time.eval L.length * Bf := Nat.mul_le_mul_right Bf ef.steps_le_m
      have hBf : maxPushes C.tmF = Bf := rfl
      rw [hBf] at hstk
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    have hinit : initList C.cTM (List.map Mf.inputAlphabet.invFun L) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (List.map Mf.inputAlphabet.invFun L)) := by
      unfold GCompData.embedF initList
      dsimp only [GCompData.cTM]
      congr 1; funext k; rcases k with _ | kf | kg
      · simp
      · by_cases hk : kf = C.tmF.k₀
        · subst hk; simp
        · simp [hk]
      · simp
    have hsimF := gcomp_sim_tmF C none C.tmG.initialState ef.steps _ _ ef.evals_in_steps
    rw [← hinit] at hsimF
    have hS0 : (C.embedF (Sum.inl 0) none C.tmG.initialState
        (haltList C.tmF (List.map Mf.outputAlphabet.invFun Y))).stk (Sum.inr (Sum.inl C.tmF.k₁)) =
        List.map Mf.outputAlphabet.invFun Y := by
      simp [GCompData.embedF, haltList]
    obtain ⟨S1, hrev1, h1f, h10, h1o⟩ := gcomp_rev1 C Y _ hS0
    have h10' : S1 (Sum.inl ()) = Y.reverse := by
      rw [h10]; simp [GCompData.embedF]
    obtain ⟨S2, hrev2, h20, h2g, h2o⟩ := gcomp_rev2 C Y.reverse S1 h10'
    have hS2eq : S2 = C.mergeG (initList C.tmG (List.map Mg.inputAlphabet.invFun Y)).stk := by
      funext k; rcases k with _ | kf | kg
      · simpa using h20
      · have hne1 : (Sum.inr (Sum.inl kf) : C.CK) ≠ Sum.inl () := by simp
        have hne2 : (Sum.inr (Sum.inl kf) : C.CK) ≠ Sum.inr (Sum.inr C.tmG.k₀) := by simp
        rw [h2o _ hne1 hne2]
        by_cases hk : kf = C.tmF.k₁
        · subst hk; simpa using h1f
        · have hne3 : (Sum.inr (Sum.inl kf) : C.CK) ≠ Sum.inr (Sum.inl C.tmF.k₁) := by
            intro h; exact hk (Sum.inl.inj (Sum.inr.inj h))
          rw [h1o _ hne3 hne1]
          simp [GCompData.embedF, haltList, hk]
      · by_cases hk : kg = C.tmG.k₀
        · subst hk
          have hne1 : (Sum.inr (Sum.inr C.tmG.k₀) : C.CK) ≠ Sum.inr (Sum.inl C.tmF.k₁) := by simp
          have hne2 : (Sum.inr (Sum.inr C.tmG.k₀) : C.CK) ≠ Sum.inl () := by simp
          have hS1g : S1 (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
            rw [h1o _ hne1 hne2]; simp [GCompData.embedF]
          simp [h2g, hS1g, initList, GCompData.mergeG, List.reverse_reverse, C]
        · have hne1 : (Sum.inr (Sum.inr kg) : C.CK) ≠ Sum.inl () := by simp
          have hne2 : (Sum.inr (Sum.inr kg) : C.CK) ≠ Sum.inr (Sum.inr C.tmG.k₀) := by
            intro h; exact hk (Sum.inr.inj (Sum.inr.inj h))
          have hne3 : (Sum.inr (Sum.inr kg) : C.CK) ≠ Sum.inr (Sum.inl C.tmF.k₁) := by simp
          rw [h2o _ hne1 hne2, h1o _ hne3 hne1]
          simp [GCompData.embedF, initList, hk]
    have hcfg2 : (⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, S2⟩ : C.cTM.Cfg) =
        C.embedG none C.tmF.initialState (initList C.tmG (List.map Mg.inputAlphabet.invFun Y)) := by
      simp [GCompData.embedG, GCompData.initVar, initList, hS2eq]
    rw [hcfg2] at hrev2
    have hsimG := gcomp_sim_tmG C none C.tmF.initialState eg.steps _ _ eg.evals_in_steps
    have hhalt : C.embedG none C.tmF.initialState
        (haltList C.tmG (List.map Mg.outputAlphabet.invFun Z)) =
        haltList C.cTM (List.map Mg.outputAlphabet.invFun Z) := by
      unfold GCompData.embedG haltList
      dsimp only [GCompData.cTM]
      congr 1; funext k; rcases k with _ | kf | kg
      · simp
      · simp
      · by_cases hk : kg = C.tmG.k₁
        · subst hk; simp
        · simp [hk]
    rw [hhalt] at hsimG
    let eF : EvalsTo C.cTM.step _ _ := ⟨ef.steps, hsimF⟩
    let eR1 : EvalsTo C.cTM.step _ _ := ⟨Y.length + 1, hrev1⟩
    let eR2 : EvalsTo C.cTM.step _ _ := ⟨Y.reverse.length + 1, hrev2⟩
    let eG : EvalsTo C.cTM.step _ _ := ⟨eg.steps, hsimG⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _
      (EvalsTo.trans C.cTM.step _ _ _ eF eR1)
      (EvalsTo.trans C.cTM.step _ _ _ eR2 eG)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, eF, eR1, eR2, eG, EvalsTo.trans]
    rw [List.length_reverse]
    have hGmono : Mg.time.eval Y.length ≤ Mg.time.eval (polyY.eval L.length) :=
      poly_eval_mono Mg.time hYlen
    have hGsteps : eg.steps ≤ Mg.time.eval (polyY.eval L.length) := le_trans eg.steps_le_m hGmono
    have hFsteps : ef.steps ≤ Mf.time.eval L.length := ef.steps_le_m
    have hYlen' : Y.length ≤ polyY.eval L.length := hYlen
    simp only [totalTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    dsimp only [ef, eg, L, Y] at hFsteps hGsteps hYlen' ⊢
    omega
  refine ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }, ?_⟩
  intro k; rcases k with _ | kf | kg
  · exact Finite.of_fintype βΓ
  · exact hMf kf
  · exact hMg kg
end GeneralComp
lemma bitEncode_listBool_eq (xs : List Bool) :
    bitEncode xs = xs.flatMap (fun b => [true, b, false]) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change delimit [b] ++ bitEncode xs = true :: b :: false :: xs.flatMap (fun b => [true, b, false])
    rw [ih]; rfl
lemma delimit_eq_flatMap (xs : List Bool) :
    delimit xs = xs.flatMap (fun b => [true, b]) ++ [false] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [delimit, ih]
lemma delimit_bitEncode_listBool (xs : List Bool) :
    delimit (bitEncode xs) =
      xs.flatMap (fun b => [true, true, true, b, true, false]) ++ [false] := by
  rw [delimit_eq_flatMap, bitEncode_listBool_eq]
  congr 1
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]
lemma bitEncode_listBool_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  rw [bitEncode_listBool_eq]
  induction xs with
  | nil => simp
  | cons b xs ih => simp [ih]; omega
section Transcoders
private abbrev PairInΓ (k : Fin 4) : Type := if k = 0 then Bool ⊕ Bool else Bool
private def pairInStmt : Fin 4 → TM2.Stmt PairInΓ (Fin 4) (Option (Bool ⊕ Bool))
  | 0 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => match v with | some (.inl _) => true | _ => false)
        (.push 2 (fun v => match v with | some (.inl b) => b | _ => false)
          (.load (fun _ => none) (.goto fun _ => 0)))
        (.branch (fun v => match v with | some (.inr _) => true | _ => false)
          (.push 3 (fun v => match v with | some (.inr b) => b | _ => false)
            (.load (fun _ => none) (.goto fun _ => 1)))
          (.load (fun _ => none) (.goto fun _ => 2))))
  | 1 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => match v with | some (.inr _) => true | _ => false)
        (.push 3 (fun v => match v with | some (.inr b) => b | _ => false)
          (.load (fun _ => none) (.goto fun _ => 1)))
        (.load (fun _ => none) (.goto fun _ => 2)))
  | 2 =>
    .pop 3 (fun _ o => o.map Sum.inr)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => match v with | some (.inr b) => b | _ => false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto fun _ => 2)))))
        (.push 1 (fun _ => false)
          (.load (fun _ => none) (.goto fun _ => 3))))
  | 3 =>
    .pop 2 (fun _ o => o.map Sum.inl)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun v => match v with | some (.inl b) => b | _ => false)
              (.push 1 (fun _ => true)
                (.push 1 (fun _ => true)
                  (.push 1 (fun _ => true)
                    (.load (fun _ => none) (.goto fun _ => 3))))))))
        (.load (fun _ => none) .halt))
private abbrev pairInTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := PairInΓ
  Λ := Fin 4
  main := 0
  σ := Option (Bool ⊕ Bool)
  initialState := none
  Γk₀Fin := show Fintype (Bool ⊕ Bool) from inferInstance
  m := pairInStmt
private def mkPairInStk (s0 : List (Bool ⊕ Bool)) (s1 s2 s3 : List Bool) :
    ∀ k : Fin 4, List (PairInΓ k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
private lemma pairIn_p0 (xs ys s2 : List Bool) :
    (flip bind pairInTM.step)^[xs.length + ys.length + 1]
      (some ⟨some 0, none, mkPairInStk (xs.map Sum.inl ++ ys.map Sum.inr) [] s2 []⟩) =
      some ⟨some 2, none, mkPairInStk [] [] (xs.reverse ++ s2) ys.reverse⟩ := by
  induction xs generalizing s2 with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.length_nil, zero_add, Function.iterate_one]
      change some (TM2.stepAux (pairInStmt 0) none _) = _
      congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
      try (funext k; fin_cases k <;> rfl)
    | cons y ys' =>
      have h1 : pairInTM.step ⟨some 0, none, mkPairInStk (Sum.inr y :: ys'.map Sum.inr) [] s2 []⟩ =
          some ⟨some 1, none, mkPairInStk (ys'.map Sum.inr) [] s2 [y]⟩ := by
        change some (TM2.stepAux (pairInStmt 0) none _) = _
        congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
        try (funext k; fin_cases k <;> rfl)
      have hp1 : ∀ (zs acc : List Bool),
          (flip bind pairInTM.step)^[zs.length + 1]
            (some ⟨some 1, none, mkPairInStk (zs.map Sum.inr) [] s2 acc⟩) =
            some ⟨some 2, none, mkPairInStk [] [] s2 (zs.reverse ++ acc)⟩ := by
        intro zs
        induction zs with
        | nil =>
          intro acc
          simp only [List.length_nil, zero_add, Function.iterate_one]
          change some (TM2.stepAux (pairInStmt 1) none _) = _
          congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
          try (funext k; fin_cases k <;> rfl)
        | cons z zs ih =>
          intro acc
          have hs : pairInTM.step ⟨some 1, none, mkPairInStk (Sum.inr z :: zs.map Sum.inr) [] s2 acc⟩ =
              some ⟨some 1, none, mkPairInStk (zs.map Sum.inr) [] s2 (z :: acc)⟩ := by
            change some (TM2.stepAux (pairInStmt 1) none _) = _
            congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
            try (funext k; fin_cases k <;> rfl)
          rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
          dsimp only [flip, bind, Option.bind]
          rw [List.map_cons, hs]
          simpa [List.reverse_cons, List.append_assoc] using ih (z :: acc)
      simp only [List.length_nil, zero_add, List.nil_append, List.map_nil, List.map_cons,
        List.length_cons, List.reverse_nil]
      rw [show ys'.length + 1 + 1 = (ys'.length + 1) + 1 by omega, Function.iterate_succ_apply]
      dsimp only [flip, bind, Option.bind]
      rw [h1]
      simpa [List.reverse_cons, List.append_assoc] using hp1 ys' [y]
  | cons x xs ih =>
    have hs : pairInTM.step ⟨some 0, none, mkPairInStk (Sum.inl x :: (xs.map Sum.inl ++ ys.map Sum.inr)) [] s2 []⟩ =
        some ⟨some 0, none, mkPairInStk (xs.map Sum.inl ++ ys.map Sum.inr) [] (x :: s2) []⟩ := by
      change some (TM2.stepAux (pairInStmt 0) none _) = _
      congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
      try (funext k; fin_cases k <;> rfl)
    simp only [List.map_cons, List.cons_append, List.length_cons]
    rw [show xs.length + 1 + ys.length + 1 = (xs.length + ys.length + 1) + 1 by omega,
      Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: s2)
private lemma pairIn_p2 (s2 ys acc : List Bool) :
    (flip bind pairInTM.step)^[ys.length + 1]
      (some ⟨some 2, none, mkPairInStk [] acc s2 ys⟩) =
      some ⟨some 3, none, mkPairInStk [] (false :: bitEncode ys.reverse ++ acc) s2 []⟩ := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairInStmt 2) none _) = _
    congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk, bitEncode_listBool_eq]
    try (funext k; fin_cases k <;> rfl)
  | cons y ys ih =>
    have hs : pairInTM.step ⟨some 2, none, mkPairInStk [] acc s2 (y :: ys)⟩ =
        some ⟨some 2, none, mkPairInStk [] (true :: y :: false :: acc) s2 ys⟩ := by
      change some (TM2.stepAux (pairInStmt 2) none _) = _
      congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [bitEncode_listBool_eq, List.reverse_cons, List.flatMap_append, List.append_assoc]
      using ih (true :: y :: false :: acc)
private lemma pairIn_p3 (xs acc : List Bool) :
    (flip bind pairInTM.step)^[xs.length + 1]
      (some ⟨some 3, none, mkPairInStk [] acc xs []⟩) =
      some ⟨none, none, mkPairInStk []
        (xs.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++ acc) [] []⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairInStmt 3) none _) = _
    congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
    try (funext k; fin_cases k <;> rfl)
  | cons x xs ih =>
    have hs : pairInTM.step ⟨some 3, none, mkPairInStk [] acc (x :: xs) []⟩ =
        some ⟨some 3, none, mkPairInStk []
          (true :: true :: true :: x :: true :: false :: acc) xs []⟩ := by
      change some (TM2.stepAux (pairInStmt 3) none _) = _
      congr 1; simp [pairInStmt, TM2.stepAux, mkPairInStk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.flatMap_append, List.append_assoc]
      using ih (true :: true :: true :: x :: true :: false :: acc)
theorem tm2_encodePair_to_bitEncode :
    ∃ c : TM2ComputableInPolyTime encodePair
        (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode
        (id : List Bool × List Bool → List Bool × List Bool),
      ∀ k, Finite (c.tm.Γ k) := by
  refine ⟨{
    tm := pairInTM
    inputAlphabet := Equiv.refl (Bool ⊕ Bool)
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨x, y⟩ => ?_
  }, fun k => by fin_cases k <;> (dsimp [PairInΓ]; exact inferInstance)⟩
  have h0 : initList pairInTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair (x, y))) =
      ⟨some 0, none, mkPairInStk (x.map Sum.inl ++ y.map Sum.inr) [] [] []⟩ := by
    simp only [initList, encodePair, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1; funext k; fin_cases k <;> simp [mkPairInStk]
  let e0 : EvalsTo pairInTM.step _ _ := ⟨x.length + y.length + 1, by
    simpa only [List.append_nil] using pairIn_p0 x y []⟩
  let e2 : EvalsTo pairInTM.step _ _ := ⟨y.reverse.length + 1, by
    simpa only [List.reverse_reverse, List.append_nil] using pairIn_p2 x.reverse y.reverse []⟩
  let e3 : EvalsTo pairInTM.step _ _ := ⟨x.reverse.length + 1,
    pairIn_p3 x.reverse (false :: bitEncode y)⟩
  have hfin : (⟨none, none, mkPairInStk []
      (x.reverse.reverse.flatMap (fun b => [true, true, true, b, true, false]) ++
        (false :: bitEncode y)) [] []⟩ : pairInTM.Cfg) =
      haltList pairInTM (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (id (x, y)))) := by
    simp only [id_eq, List.reverse_reverse, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    have hbe : (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, y) =
        x.flatMap (fun b => [true, true, true, b, true, false]) ++ (false :: bitEncode y) := by
      change delimit (bitEncode x) ++ bitEncode y = _
      rw [delimit_bitEncode_listBool, List.append_assoc]; rfl
    rw [hbe]; unfold haltList; congr 1; funext k; fin_cases k <;> simp [mkPairInStk]
  let eAll := EvalsTo.trans pairInTM.step _ _ _ (EvalsTo.trans pairInTM.step _ _ _ e0 e2) e3
  refine ⟨⟨eAll.steps, by
    change (flip bind pairInTM.step)^[eAll.steps] (some (initList pairInTM _)) = some (haltList pairInTM _)
    rw [h0, ← hfin]; exact eAll.evals_in_steps⟩, ?_⟩
  dsimp only [eAll, e0, e2, e3, EvalsTo.trans]
  simp only [List.length_reverse, encodePair, List.length_append, List.length_map,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private def bencToRawStmt : Fin 2 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 2) (Option Bool)
  | 0 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.push 2 (fun v => v.getD false)
              (.load (fun _ => none) (.goto fun _ => 0)))))
        (.load (fun _ => none) (.goto fun _ => 1)))
  | 1 =>
    .pop 2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun v => v.getD false)
          (.load (fun _ => none) (.goto fun _ => 1)))
        (.load (fun _ => none) .halt))
private abbrev bencToRawTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := bencToRawStmt
private def mk3Stk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
private lemma bencToRaw_p0 (xs acc : List Bool) :
    (flip bind bencToRawTM.step)^[xs.length + 1]
      (some ⟨some 0, none, mk3Stk (bitEncode xs) [] acc⟩) =
      some ⟨some 1, none, mk3Stk [] [] (xs.reverse ++ acc)⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (bencToRawStmt 0) none _) = _
    congr 1; simp [bencToRawStmt, TM2.stepAux, mk3Stk, bitEncode_listBool_eq]
    try (funext k; fin_cases k <;> rfl)
  | cons b xs ih =>
    have hs : bencToRawTM.step ⟨some 0, none, mk3Stk (true :: b :: false :: bitEncode xs) [] acc⟩ =
        some ⟨some 0, none, mk3Stk (bitEncode xs) [] (b :: acc)⟩ := by
      change some (TM2.stepAux (bencToRawStmt 0) none _) = _
      congr 1; simp [bencToRawStmt, TM2.stepAux, mk3Stk]
      try (funext k; fin_cases k <;> rfl)
    have hcons : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
      rw [bitEncode_listBool_eq, bitEncode_listBool_eq]; rfl
    rw [hcons, List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
private lemma bencToRaw_p1 (xs acc : List Bool) :
    (flip bind bencToRawTM.step)^[xs.length + 1]
      (some ⟨some 1, none, mk3Stk [] acc xs⟩) =
      some ⟨none, none, mk3Stk [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (bencToRawStmt 1) none _) = _
    congr 1; simp [bencToRawStmt, TM2.stepAux, mk3Stk]
    try (funext k; fin_cases k <;> rfl)
  | cons b xs ih =>
    have hs : bencToRawTM.step ⟨some 1, none, mk3Stk [] acc (b :: xs)⟩ =
        some ⟨some 1, none, mk3Stk [] (b :: acc) xs⟩ := by
      change some (TM2.stepAux (bencToRawStmt 1) none _) = _
      congr 1; simp [bencToRawStmt, TM2.stepAux, mk3Stk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
theorem tm2_bitEncode_to_raw :
    ∃ c : TM2ComputableInPolyTime
        (BitstringEncoding.toEncoding (α := List Bool)).encode (id : List Bool → List Bool)
        (id : List Bool → List Bool),
      ∀ k, Finite (c.tm.Γ k) := by
  refine ⟨{
    tm := bencToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }, fun _ => inferInstance⟩
  have h0 : initList bencToRawTM (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := List Bool)).encode xs)) =
      ⟨some 0, none, mk3Stk (bitEncode xs) [] []⟩ := by
    simp only [initList, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1; funext k; fin_cases k <;> simp [mk3Stk, bitEncode]
  let e0 : EvalsTo bencToRawTM.step _ _ := ⟨xs.length + 1, by
    simpa only [List.append_nil] using bencToRaw_p0 xs []⟩
  let e1 : EvalsTo bencToRawTM.step _ _ := ⟨xs.reverse.length + 1, bencToRaw_p1 xs.reverse []⟩
  have hfin : (⟨none, none, mk3Stk [] (xs.reverse.reverse ++ []) []⟩ : bencToRawTM.Cfg) =
      haltList bencToRawTM (List.map (Equiv.refl Bool).invFun (id (id xs))) := by
    simp only [id_eq, List.reverse_reverse, List.append_nil, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    unfold haltList; congr 1; funext k; fin_cases k <;> simp [mk3Stk]
  let eAll := EvalsTo.trans bencToRawTM.step _ _ _ e0 e1
  refine ⟨⟨eAll.steps, by
    change (flip bind bencToRawTM.step)^[eAll.steps] (some (initList bencToRawTM _)) = some (haltList bencToRawTM _)
    rw [h0, ← hfin]; exact eAll.evals_in_steps⟩, ?_⟩
  dsimp only [eAll, e0, e1, EvalsTo.trans]
  have hlen : ((BitstringEncoding.toEncoding (α := List Bool)).encode xs).length = 3 * xs.length :=
    bitEncode_listBool_length xs
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hlen]
  omega
private def rawToBencStmt : Fin 2 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 2) (Option Bool)
  | 0 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 2 (fun v => v.getD false)
          (.load (fun _ => none) (.goto fun _ => 0)))
        (.load (fun _ => none) (.goto fun _ => 1)))
  | 1 =>
    .pop 2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto fun _ => 1)))))
        (.load (fun _ => none) .halt))
private abbrev rawToBencTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ := fun _ => Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstance
  m := rawToBencStmt
private lemma rawToBenc_p0 (xs acc : List Bool) :
    (flip bind rawToBencTM.step)^[xs.length + 1]
      (some ⟨some 0, none, mk3Stk xs [] acc⟩) =
      some ⟨some 1, none, mk3Stk [] [] (xs.reverse ++ acc)⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (rawToBencStmt 0) none _) = _
    congr 1; simp [rawToBencStmt, TM2.stepAux, mk3Stk]
    try (funext k; fin_cases k <;> rfl)
  | cons b xs ih =>
    have hs : rawToBencTM.step ⟨some 0, none, mk3Stk (b :: xs) [] acc⟩ =
        some ⟨some 0, none, mk3Stk xs [] (b :: acc)⟩ := by
      change some (TM2.stepAux (rawToBencStmt 0) none _) = _
      congr 1; simp [rawToBencStmt, TM2.stepAux, mk3Stk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
private lemma rawToBenc_p1 (xs acc : List Bool) :
    (flip bind rawToBencTM.step)^[xs.length + 1]
      (some ⟨some 1, none, mk3Stk [] acc xs⟩) =
      some ⟨none, none, mk3Stk [] (bitEncode xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (rawToBencStmt 1) none _) = _
    congr 1; simp [rawToBencStmt, TM2.stepAux, mk3Stk, bitEncode_listBool_eq]
    try (funext k; fin_cases k <;> rfl)
  | cons b xs ih =>
    have hs : rawToBencTM.step ⟨some 1, none, mk3Stk [] acc (b :: xs)⟩ =
        some ⟨some 1, none, mk3Stk [] (true :: b :: false :: acc) xs⟩ := by
      change some (TM2.stepAux (rawToBencStmt 1) none _) = _
      congr 1; simp [rawToBencStmt, TM2.stepAux, mk3Stk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [bitEncode_listBool_eq, List.reverse_cons, List.flatMap_append, List.append_assoc]
      using ih (true :: b :: false :: acc)
theorem tm2_raw_to_bitEncode :
    ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool)
        (BitstringEncoding.toEncoding (α := List Bool)).encode
        (id : List Bool → List Bool),
      ∀ k, Finite (c.tm.Γ k) := by
  refine ⟨{
    tm := rawToBencTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }, fun _ => inferInstance⟩
  have h0 : initList rawToBencTM (List.map (Equiv.refl Bool).invFun (id xs)) =
      ⟨some 0, none, mk3Stk xs [] []⟩ := by
    simp only [initList, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1; funext k; fin_cases k <;> simp [mk3Stk]
  let e0 : EvalsTo rawToBencTM.step _ _ := ⟨xs.length + 1, by
    simpa only [List.append_nil] using rawToBenc_p0 xs []⟩
  let e1 : EvalsTo rawToBencTM.step _ _ := ⟨xs.reverse.length + 1, rawToBenc_p1 xs.reverse []⟩
  have hfin : (⟨none, none, mk3Stk [] (bitEncode xs.reverse.reverse ++ []) []⟩ : rawToBencTM.Cfg) =
      haltList rawToBencTM (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := List Bool)).encode (id xs))) := by
    simp only [id_eq, List.reverse_reverse, List.append_nil, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    unfold haltList; congr 1; funext k; fin_cases k <;> simp [mk3Stk, bitEncode]
  let eAll := EvalsTo.trans rawToBencTM.step _ _ _ e0 e1
  refine ⟨⟨eAll.steps, by
    change (flip bind rawToBencTM.step)^[eAll.steps] (some (initList rawToBencTM _)) = some (haltList rawToBencTM _)
    rw [h0, ← hfin]; exact eAll.evals_in_steps⟩, ?_⟩
  dsimp only [eAll, e0, e1, EvalsTo.trans]
  simp only [List.length_reverse, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev PairOutΓ (k : Fin 4) : Type := if k = 1 then Bool ⊕ Bool else Bool
private def pairOutStmt : Fin 4 → TM2.Stmt PairOutΓ (Fin 4) (Option Bool)
  | 0 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => v == some true)
        (.pop 0 (fun _ o => o)
          (.push 2 (fun v => v.getD false)
            (.load (fun _ => none) (.goto fun _ => 0))))
        (.load (fun _ => none) (.goto fun _ => 1)))
  | 1 =>
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.push 3 (fun v => v.getD false)
              (.load (fun _ => none) (.goto fun _ => 1)))))
        (.load (fun _ => none) (.goto fun _ => 2)))
  | 2 =>
    .pop 3 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun v => Sum.inr (v.getD false))
          (.load (fun _ => none) (.goto fun _ => 2)))
        (.load (fun _ => none) (.goto fun _ => 3)))
  | 3 =>
    .pop 2 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.pop 2 (fun _ o => o)
          (.pop 2 (fun v _ => v)
            (.push 1 (fun v => Sum.inl (v.getD false))
              (.load (fun _ => none) (.goto fun _ => 3)))))
        (.load (fun _ => none) .halt))
private abbrev pairOutTM : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ := PairOutΓ
  Λ := Fin 4
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := show Fintype Bool from inferInstance
  m := pairOutStmt
private def mkPairOutStk (s0 : List Bool) (s1 : List (Bool ⊕ Bool)) (s2 s3 : List Bool) :
    ∀ k : Fin 4, List (PairOutΓ k)
  | ⟨0, _⟩ => s0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => s3
private lemma pairOut_p0 (xs rest acc : List Bool) :
    (flip bind pairOutTM.step)^[xs.length + 1]
      (some ⟨some 0, none, mkPairOutStk (delimit xs ++ rest) [] acc []⟩) =
      some ⟨some 1, none, mkPairOutStk rest [] (xs.reverse ++ acc) []⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairOutStmt 0) none _) = _
    congr 1; simp only [pairOutStmt, TM2.stepAux, mkPairOutStk, delimit, List.cons_append,
      List.head?_cons, List.tail_cons, show (some false == some true) = false from rfl,
      Bool.cond_false, List.reverse_nil, List.nil_append]
    congr 1; funext k; fin_cases k <;> simp [mkPairOutStk]
  | cons b xs ih =>
    have hs : pairOutTM.step ⟨some 0, none, mkPairOutStk (true :: b :: (delimit xs ++ rest)) [] acc []⟩ =
        some ⟨some 0, none, mkPairOutStk (delimit xs ++ rest) [] (b :: acc) []⟩ := by
      change some (TM2.stepAux (pairOutStmt 0) none _) = _
      congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
      try (funext k; fin_cases k <;> rfl)
    simp only [delimit, List.cons_append, List.length_cons]
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
private lemma pairOut_p1 (ys s2 acc : List Bool) :
    (flip bind pairOutTM.step)^[ys.length + 1]
      (some ⟨some 1, none, mkPairOutStk (bitEncode ys) [] s2 acc⟩) =
      some ⟨some 2, none, mkPairOutStk [] [] s2 (ys.reverse ++ acc)⟩ := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairOutStmt 1) none _) = _
    congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk, bitEncode_listBool_eq]
    try (funext k; fin_cases k <;> rfl)
  | cons b ys ih =>
    have hs : pairOutTM.step ⟨some 1, none, mkPairOutStk (true :: b :: false :: bitEncode ys) [] s2 acc⟩ =
        some ⟨some 1, none, mkPairOutStk (bitEncode ys) [] s2 (b :: acc)⟩ := by
      change some (TM2.stepAux (pairOutStmt 1) none _) = _
      congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
      try (funext k; fin_cases k <;> rfl)
    have hcons : bitEncode (b :: ys) = true :: b :: false :: bitEncode ys := by
      rw [bitEncode_listBool_eq, bitEncode_listBool_eq]; rfl
    rw [hcons, List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
private lemma pairOut_p2 (s2 ys : List Bool) (acc : List (Bool ⊕ Bool)) :
    (flip bind pairOutTM.step)^[ys.length + 1]
      (some ⟨some 2, none, mkPairOutStk [] acc s2 ys⟩) =
      some ⟨some 3, none, mkPairOutStk [] (ys.reverse.map Sum.inr ++ acc) s2 []⟩ := by
  induction ys generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairOutStmt 2) none _) = _
    congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
    try (funext k; fin_cases k <;> rfl)
  | cons b ys ih =>
    have hs : pairOutTM.step ⟨some 2, none, mkPairOutStk [] acc s2 (b :: ys)⟩ =
        some ⟨some 2, none, mkPairOutStk [] (Sum.inr b :: acc) s2 ys⟩ := by
      change some (TM2.stepAux (pairOutStmt 2) none _) = _
      congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
      try (funext k; fin_cases k <;> rfl)
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using ih (Sum.inr b :: acc)
private lemma pairOut_p3 (xs : List Bool) (acc : List (Bool ⊕ Bool)) :
    (flip bind pairOutTM.step)^[xs.length + 1]
      (some ⟨some 3, none, mkPairOutStk [] acc (xs.flatMap (fun b => [false, b, true])) []⟩) =
      some ⟨none, none, mkPairOutStk [] (xs.reverse.map Sum.inl ++ acc) [] []⟩ := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, Function.iterate_one]
    change some (TM2.stepAux (pairOutStmt 3) none _) = _
    congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
    try (funext k; fin_cases k <;> rfl)
  | cons b xs ih =>
    have hs : pairOutTM.step ⟨some 3, none,
        mkPairOutStk [] acc (false :: b :: true :: xs.flatMap (fun b => [false, b, true])) []⟩ =
        some ⟨some 3, none,
          mkPairOutStk [] (Sum.inl b :: acc) (xs.flatMap (fun b => [false, b, true])) []⟩ := by
      change some (TM2.stepAux (pairOutStmt 3) none _) = _
      congr 1; simp [pairOutStmt, TM2.stepAux, mkPairOutStk]
      try (funext k; fin_cases k <;> rfl)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    rw [Nat.add_right_comm, Function.iterate_succ_apply]
    dsimp only [flip, bind, Option.bind]
    rw [hs]
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using ih (Sum.inl b :: acc)
private lemma bitEncode_listBool_reverse (x : List Bool) :
    (bitEncode x).reverse = x.reverse.flatMap (fun b => [false, b, true]) := by
  rw [bitEncode_listBool_eq]
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.reverse_cons, List.flatMap_append, ih]
theorem tm2_bitEncode_to_encodePair :
    ∃ c : TM2ComputableInPolyTime
        (BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode encodePair
        (id : List Bool × List Bool → List Bool × List Bool),
      ∀ k, Finite (c.tm.Γ k) := by
  refine ⟨{
    tm := pairOutTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl (Bool ⊕ Bool)
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨x, y⟩ => ?_
  }, fun k => by fin_cases k <;> (dsimp [PairOutΓ]; exact inferInstance)⟩
  have h0 : initList pairOutTM (List.map (Equiv.refl Bool).invFun
      ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, y))) =
      ⟨some 0, none, mkPairOutStk (delimit (bitEncode x) ++ bitEncode y) [] [] []⟩ := by
    simp only [initList, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    congr 1; funext k; fin_cases k <;> simp [mkPairOutStk, BitstringEncoding.toEncoding, bitEncode]
  let e0 : EvalsTo pairOutTM.step _ _ := ⟨(bitEncode x).length + 1, by
    simpa only [List.append_nil] using pairOut_p0 (bitEncode x) (bitEncode y) []⟩
  let e1 : EvalsTo pairOutTM.step _ _ := ⟨y.length + 1, by
    simpa only [List.append_nil] using pairOut_p1 y (bitEncode x).reverse []⟩
  let e2 : EvalsTo pairOutTM.step _ _ := ⟨y.reverse.length + 1, by
    simpa only [List.reverse_reverse, List.append_nil] using pairOut_p2 (bitEncode x).reverse y.reverse []⟩
  let e3 : EvalsTo pairOutTM.step
      ⟨some 3, none, mkPairOutStk [] (y.map Sum.inr) (bitEncode x).reverse []⟩
      (some ⟨none, none, mkPairOutStk [] (x.reverse.reverse.map Sum.inl ++ y.map Sum.inr) [] []⟩) :=
    ⟨x.reverse.length + 1, by
      have h := pairOut_p3 x.reverse (y.map Sum.inr)
      rw [← bitEncode_listBool_reverse x] at h
      exact h⟩
  have hfin : (⟨none, none, mkPairOutStk []
      (x.reverse.reverse.map Sum.inl ++ y.map Sum.inr) [] []⟩ : pairOutTM.Cfg) =
      haltList pairOutTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun (encodePair (id (x, y)))) := by
    simp only [id_eq, List.reverse_reverse, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    unfold haltList encodePair; congr 1; funext k; fin_cases k <;> simp [mkPairOutStk]
  let eAll := EvalsTo.trans pairOutTM.step _ _ _
    (EvalsTo.trans pairOutTM.step _ _ _ e0 e1)
    (EvalsTo.trans pairOutTM.step _ _ _ e2 e3)
  refine ⟨⟨eAll.steps, by
    change (flip bind pairOutTM.step)^[eAll.steps] (some (initList pairOutTM _)) = some (haltList pairOutTM _)
    rw [h0, ← hfin]; exact eAll.evals_in_steps⟩, ?_⟩
  dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
  have hlen : ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, y)).length =
      6 * x.length + 1 + 3 * y.length := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    rw [List.length_append, length_delimit, bitEncode_listBool_length, bitEncode_listBool_length]
    omega
  simp only [List.length_reverse, bitEncode_listBool_length,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hlen]
  omega
theorem polyTimePairFun_of_isPolyTime {f : List Bool × List Bool → List Bool} (hf : IsPolyTime f) :
    PolyTimePairFun f :=
  tm2_poly_comp (f := f) (g := id) (tm2_poly_comp (f := id) (g := f) tm2_encodePair_to_bitEncode hf)
    tm2_bitEncode_to_raw
theorem verifier_of_isPolyTime {V : List Bool × List Bool → Bool} (hV : IsPolyTime V) :
    ∃ c : TM2ComputableInPolyTime encodePair Computability.encodeBool V,
      ∀ k, Finite (c.tm.Γ k) :=
  tm2_poly_comp tm2_encodePair_to_bitEncode hV
theorem isPolyTime_of_polyTimePairFun {f : List Bool × List Bool → List Bool}
    (hf : PolyTimePairFun f) : IsPolyTime f :=
  tm2_poly_comp (f := f) (g := id) (tm2_poly_comp (f := id) (g := f) tm2_bitEncode_to_encodePair hf)
    tm2_raw_to_bitEncode
end Transcoders
section PolyHelpers
lemma bitEncode_pair_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
lemma bitEncode_prod_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length :=
  bitEncode_pair_length p.1 p.2
lemma bitEncode_bool_length (b : Bool) : (bitEncode b).length = 1 := rfl
lemma bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten =
    ((xs.map bitEncode).map delimit).flatten ++ ((ys.map bitEncode).map delimit).flatten
  simp
lemma bitEncode_list_append_length {α : Type} [BitstringEncoding α] (xs ys : List α) :
    (bitEncode (xs ++ ys)).length = (bitEncode xs).length + (bitEncode ys).length := by
  rw [bitEncode_list_append, List.length_append]
lemma bitEncode_list_reverse_length {α : Type} [BitstringEncoding α] (xs : List α) :
    (bitEncode xs.reverse).length = (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons, bitEncode_list_append_length, ih]
    change (bitEncode xs).length + (bitEncode [a]).length = (bitEncode ([a] ++ xs)).length
    rw [bitEncode_list_append_length]; omega
lemma bitEncode_nat_length_le_succ (n : ℕ) : (bitEncode n).length ≤ n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k => exact encodeNat_length_le_of_lt_two_pow (k + 1) (k + 1) (Nat.lt_two_pow_self)
lemma isPolyTime_eqBool : IsPolyTime (fun p : Bool × Bool => (p.1 == p.2)) := by
  convert isPolyTime_ite (isPolyTime_fst (α := Bool) (β := Bool))
    (isPolyTime_snd (α := Bool) (β := Bool))
    (poly_not (isPolyTime_snd (α := Bool) (β := Bool))) using 1
  funext ⟨a, b⟩; cases a <;> cases b <;> rfl
lemma isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := isPolyTime_leNat
  have h2 : IsPolyTime (fun p : ℕ × ℕ => decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat
  convert poly_and h1 h2 using 1
  funext ⟨a, b⟩; by_cases h : a = b
  · simp [h]
  · simp [h]; omega
lemma isPolyTime_addOne {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : IsPolyTime f) :
    IsPolyTime (fun x => f x + 1) :=
  isPolyTime_comp (f := fun x => (f x, 1)) (g := fun p : ℕ × ℕ => p.1 + p.2)
    (isPolyTime_pair hf (isPolyTime_const 1)) isPolyTime_addNat
lemma isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 + 1, p.2)) :=
    isPolyTime_pair (isPolyTime_addOne isPolyTime_fst) isPolyTime_snd
  convert isPolyTime_comp h1 isPolyTime_leNat using 1
  funext ⟨a, b⟩; simp [Nat.succ_le_iff]
lemma isPolyTime_listReverse {α : Type} [BitstringEncoding α] :
    IsPolyTime (List.reverse : List α → List α) := by
  have hStep : IsPolyTime (fun q : (Bool × List α) × α => [q.2] ++ q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List α => p.2.foldl (fun acc x => [x] ++ acc) []) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep Polynomial.X ?_
    intro a done rem
    have hrev : ∀ (l acc : List α), l.foldl (fun r x => [x] ++ r) acc = l.reverse ++ acc := by
      intro l; induction l with
      | nil => intro acc; rfl
      | cons x l ih => intro acc; simp [List.foldl, ih, List.reverse_cons, List.append_assoc]
    rw [hrev done [], List.append_nil, bitEncode_list_reverse_length,
      Polynomial.eval_X, bitEncode_pair_length, bitEncode_list_append_length]
    omega
  have hPair : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  convert isPolyTime_comp hPair hFold using 1
  funext xs
  have hrev : ∀ (l acc : List α), l.foldl (fun r x => [x] ++ r) acc = l.reverse ++ acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons x l ih => intro acc; simp [List.foldl, ih, List.reverse_cons, List.append_assoc]
  simp [hrev]
lemma isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1.getD p.2 d) := by
  let step : (ℕ × (ℕ × α)) × α → ℕ × α := fun q =>
    (q.1.2.1 + 1, if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2)
  have hStep : IsPolyTime step := by
    have hidx : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hk : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.1) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hans : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hnext := isPolyTime_addOne hidx
    have heq : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
      isPolyTime_comp (isPolyTime_pair hidx hk) isPolyTime_eqNat
    exact isPolyTime_pair hnext (isPolyTime_ite heq isPolyTime_snd hans)
  have hinv : ∀ (k : ℕ) (xs : List α) (i : ℕ) (a : α),
      xs.foldl (fun st x => step ((k, st), x)) (i, a) =
        (i + xs.length, if i ≤ k ∧ k < i + xs.length then xs.getD (k - i) d else a) := by
    intro k xs
    induction xs with
    | nil =>
      intro i a; simp only [List.foldl_nil, List.length_nil, add_zero]
      have : ¬ (i ≤ k ∧ k < i) := by omega
      simp [this]
    | cons x xs ih =>
      intro i a
      simp only [List.foldl_cons, step, ih, List.length_cons]
      refine Prod.ext (by omega) ?_
      by_cases hki : i = k
      · subst hki
        have h1 : ¬ (i + 1 ≤ i ∧ i < i + 1 + xs.length) := by omega
        have h2 : i ≤ i ∧ i < i + (xs.length + 1) := by omega
        simp [h1, h2]
      · by_cases hlt : i + 1 ≤ k ∧ k < i + 1 + xs.length
        · have h2 : i ≤ k ∧ k < i + (xs.length + 1) := by omega
          have hsub : k - i = (k - (i + 1)) + 1 := by omega
          simp [hki, hlt, h2, hsub]
        · have h2 : ¬ (i ≤ k ∧ k < i + (xs.length + 1)) := by omega
          have hdec : decide (i = k) = false := decide_eq_false hki
          simp only [hdec, Bool.false_eq_true, hlt, h2, ↓reduceIte]
  let C := (bitEncode d).length
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun st x => step ((p.1, st), x)) (0, d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0, d)) hStep
      (Polynomial.C 3 * Polynomial.X + Polynomial.C (C + 2)) ?_
    intro k done rem
    rw [hinv k done 0 d]; simp only [zero_add]; rw [bitEncode_pair_length]
    have hidxLen : (bitEncode done.length).length ≤ (bitEncode done).length :=
      le_trans (bitEncode_nat_length_le_succ _) (list_length_le_bitEncode_length done)
    have hansLen : (bitEncode (if 0 ≤ k ∧ k < done.length then done.getD (k - 0) d else d)).length ≤
        (bitEncode done).length + C := by
      split_ifs with h
      · have hmem : done.getD (k - 0) d ∈ done := by
          simp only [Nat.sub_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h.2, Option.getD_some]
          exact List.getElem_mem h.2
        have := elem_bitEncode_le_list_bitEncode hmem; omega
      · exact Nat.le_add_left C _
    dsimp only [C] at hansLen ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair_length, bitEncode_list_append_length]
    omega
  have hSwap : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  convert isPolyTime_comp (isPolyTime_comp hSwap hFold) isPolyTime_snd using 1
  funext ⟨xs, k⟩
  dsimp only [Function.comp_apply]
  rw [hinv k xs 0 d]
  by_cases h : k < xs.length
  · simp [h]
  · simp only [Nat.zero_le, zero_add, true_and, h, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
lemma isPolyTime_listTail {α : Type} [BitstringEncoding α] :
    IsPolyTime (List.tail : List α → List α) := by
  let step : (Bool × (Bool × List α)) × α → Bool × List α := fun q =>
    (true, if q.1.2.1 then q.1.2.2 ++ [q.2] else [])
  have hStep : IsPolyTime step := by
    have hseen : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hacc : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have happ : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2 ++ [q.2]) :=
      isPolyTime_comp (isPolyTime_pair hacc (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
        isPolyTime_append
    exact isPolyTime_pair (isPolyTime_const true) (isPolyTime_ite hseen happ (isPolyTime_const []))
  have hspec : ∀ (xs : List α),
      xs.foldl (fun st x => step ((false, st), x)) (false, []) =
        (!xs.isEmpty, xs.tail) := by
    intro xs; cases xs with
    | nil => rfl
    | cons a xs =>
      simp only [List.foldl_cons, step, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
        Bool.not_false, List.tail_cons]
      have hloop : ∀ (ys acc : List α),
          ys.foldl (fun st x => step ((false, st), x)) (true, acc) = (true, acc ++ ys) := by
        intro ys; induction ys with
        | nil => intro acc; simp
        | cons y ys ih => intro acc; simp [List.foldl_cons, step, ih, List.append_assoc]
      simpa using hloop xs []
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun st x => step ((p.1, st), x)) (false, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, [])) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    have hstep_eq : (fun st x => step ((a, st), x)) = (fun st x => step ((false, st), x)) := rfl
    rw [hstep_eq, hspec done, bitEncode_pair_length, bitEncode_bool_length]
    have htail : (bitEncode done.tail).length ≤ (bitEncode done).length := by
      cases done with
      | nil => simp
      | cons x xs =>
        change (bitEncode xs).length ≤ (bitEncode ([x] ++ xs)).length
        rw [bitEncode_list_append_length]; omega
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      bitEncode_pair_length, bitEncode_list_append_length]
    omega
  convert isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
    isPolyTime_snd using 1
  funext xs; simp [hspec]
lemma isPolyTime_listDropWhile {α : Type} [BitstringEncoding α] {pred : α → Bool}
    (hpred : IsPolyTime pred) : IsPolyTime (fun xs : List α => xs.dropWhile pred) := by
  let step : (Bool × (Bool × List α)) × α → Bool × List α := fun q =>
    if q.1.2.1 && pred q.2 then (true, []) else (false, q.1.2.2 ++ [q.2])
  have hStep : IsPolyTime step := by
    have hdrop : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hacc : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hcond : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.1 && pred q.2) :=
      poly_and hdrop (isPolyTime_comp isPolyTime_snd hpred)
    have happ : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2 ++ [q.2]) :=
      isPolyTime_comp (isPolyTime_pair hacc (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
        isPolyTime_append
    exact isPolyTime_ite hcond (isPolyTime_const (true, []))
      (isPolyTime_pair (isPolyTime_const false) happ)
  have hloopF : ∀ (ys acc : List α),
      ys.foldl (fun st x => step ((false, st), x)) (false, acc) = (false, acc ++ ys) := by
    intro ys; induction ys with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons]
      have hst : step ((false, false, acc), y) = (false, acc ++ [y]) := by simp [step]
      rw [hst, ih (acc ++ [y]), List.append_assoc]; rfl
  have hspec : ∀ (xs : List α),
      (xs.foldl (fun st x => step ((false, st), x)) (true, [])).2 = xs.dropWhile pred := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, List.dropWhile_cons]
      cases hpx : pred x
      · have hst : step ((false, true, []), x) = (false, [x]) := by simp [step, hpx]
        rw [hst, hloopF]; simp [hpx]
      · have hst : step ((false, true, []), x) = (true, []) := by simp [step, hpx]
        rw [hst]; simpa [hpx] using ih
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun st x => step ((p.1, st), x)) (true, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (true, [])) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    have hstep_eq : (fun st x => step ((a, st), x)) = (fun st x => step ((false, st), x)) := rfl
    rw [hstep_eq, bitEncode_pair_length, bitEncode_bool_length, hspec done]
    have hdw : (bitEncode (done.dropWhile pred)).length ≤ (bitEncode done).length := by
      induction done with
      | nil => simp
      | cons x xs ih =>
        simp only [List.dropWhile_cons]
        cases pred x
        · exact le_rfl
        · calc (bitEncode (xs.dropWhile pred)).length
              ≤ (bitEncode xs).length := ih
            _ ≤ (bitEncode ([x] ++ xs)).length := by rw [bitEncode_list_append_length]; omega
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      bitEncode_pair_length, bitEncode_list_append_length]
    omega
  convert isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
    isPolyTime_snd using 1
  funext xs; exact (hspec xs).symm
lemma isPolyTime_listTakeWhile {α : Type} [BitstringEncoding α] {pred : α → Bool}
    (hpred : IsPolyTime pred) : IsPolyTime (fun xs : List α => xs.takeWhile pred) := by
  let step : (Bool × (Bool × List α)) × α → Bool × List α := fun q =>
    if q.1.2.1 && pred q.2 then (true, q.1.2.2 ++ [q.2]) else (false, q.1.2.2)
  have hStep : IsPolyTime step := by
    have htk : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hacc : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hcond : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.1 && pred q.2) :=
      poly_and htk (isPolyTime_comp isPolyTime_snd hpred)
    have happ : IsPolyTime (fun q : (Bool × (Bool × List α)) × α => q.1.2.2 ++ [q.2]) :=
      isPolyTime_comp (isPolyTime_pair hacc (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
        isPolyTime_append
    exact isPolyTime_ite hcond (isPolyTime_pair (isPolyTime_const true) happ)
      (isPolyTime_pair (isPolyTime_const false) hacc)
  have hloopF : ∀ (ys acc : List α),
      ys.foldl (fun st x => step ((false, st), x)) (false, acc) = (false, acc) := by
    intro ys; induction ys with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      rw [List.foldl_cons]
      have hst : step ((false, false, acc), y) = (false, acc) := by simp [step]
      rw [hst, ih]
  have hspec : ∀ (xs acc : List α),
      (xs.foldl (fun st x => step ((false, st), x)) (true, acc)).2 = acc ++ xs.takeWhile pred := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, List.takeWhile_cons]
      cases hpx : pred x
      · have hst : step ((false, true, acc), x) = (false, acc) := by simp [step, hpx]
        rw [hst, hloopF]; simp [hpx]
      · have hst : step ((false, true, acc), x) = (true, acc ++ [x]) := by simp [step, hpx]
        rw [hst, ih (acc ++ [x])]; simp [hpx, List.append_assoc]
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun st x => step ((p.1, st), x)) (true, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (true, [])) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    have hstep_eq : (fun st x => step ((a, st), x)) = (fun st x => step ((false, st), x)) := rfl
    rw [hstep_eq, bitEncode_pair_length, bitEncode_bool_length, hspec done [], List.nil_append]
    have htw : (bitEncode (done.takeWhile pred)).length ≤ (bitEncode done).length := by
      induction done with
      | nil => simp
      | cons x xs ih =>
        simp only [List.takeWhile_cons]
        cases hpx : pred x
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.zero_le _
        · simp only [↓reduceIte]
          change (bitEncode ([x] ++ xs.takeWhile pred)).length ≤ (bitEncode ([x] ++ xs)).length
          rw [bitEncode_list_append_length, bitEncode_list_append_length]; omega
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      bitEncode_pair_length, bitEncode_list_append_length]
    omega
  convert isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
    isPolyTime_snd using 1
  funext xs; simpa using (hspec xs []).symm
def isPrefBool (u v : List Bool) : Bool :=
  decide (u.length ≤ v.length) &&
    (u.foldl (fun (st : ℕ × Bool) b => (st.1 + 1, st.2 && (b == v.getD st.1 false))) (0, true)).2
lemma isPrefBool_iff (u v : List Bool) : isPrefBool u v = true ↔ u <+: v := by
  have hloop : ∀ (xs : List Bool) (i : ℕ) (ok : Bool),
      (xs.foldl (fun (st : ℕ × Bool) b => (st.1 + 1, st.2 && (b == v.getD st.1 false))) (i, ok)).2 = true ↔
        ok = true ∧ ∀ j (hj : j < xs.length), xs[j] = v.getD (i + j) false := by
    intro xs; induction xs with
    | nil => intro i ok; simp
    | cons x xs ih =>
      intro i ok
      simp only [List.foldl_cons, ih]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        refine ⟨h1.1, fun j hj => ?_⟩
        cases j with
        | zero => simpa using h1.2
        | succ j =>
          have h := h2 j (by simpa using hj)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · rintro ⟨hok, hall⟩
        have h0 : x = v.getD i false := by
          have := hall 0 (by simp); simpa only [List.getElem_cons_zero, add_zero] using this
        refine ⟨by simp [hok, h0], fun j hj => ?_⟩
        have h := hall (j + 1) (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  simp only [isPrefBool, Bool.and_eq_true, decide_eq_true_eq, hloop, true_and, zero_add]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨v.drop u.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      by_cases hju : j < u.length
      · rw [List.getElem_append_left hju]
        have h := hall j hju
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
        exact h
      · rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left hj]
lemma isPolyTime_isPrefBool : IsPolyTime (fun p : List Bool × List Bool => isPrefBool p.1 p.2) := by
  let step : (List Bool × (ℕ × Bool)) × Bool → ℕ × Bool := fun q =>
    (q.1.2.1 + 1, q.1.2.2 && (q.2 == q.1.1.getD q.1.2.1 false))
  have hStep : IsPolyTime step := by
    have hv : IsPolyTime (fun q : (List Bool × (ℕ × Bool)) × Bool => q.1.1) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hi : IsPolyTime (fun q : (List Bool × (ℕ × Bool)) × Bool => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hok : IsPolyTime (fun q : (List Bool × (ℕ × Bool)) × Bool => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hget : IsPolyTime (fun q : (List Bool × (ℕ × Bool)) × Bool => q.1.1.getD q.1.2.1 false) :=
      isPolyTime_comp (isPolyTime_pair hv hi) (isPolyTime_listGetD false)
    have hbeq : IsPolyTime (fun q : (List Bool × (ℕ × Bool)) × Bool => q.2 == q.1.1.getD q.1.2.1 false) :=
      isPolyTime_comp (isPolyTime_pair isPolyTime_snd hget) isPolyTime_eqBool
    exact isPolyTime_pair (isPolyTime_addOne hi) (poly_and hok hbeq)
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      p.2.foldl (fun st b => step ((p.1, st), b)) (0, true)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0, true)) hStep
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ?_
    intro v done rem
    have hfst : ∀ (xs : List Bool) (i : ℕ) (ok : Bool),
        (xs.foldl (fun st b => step ((v, st), b)) (i, ok)).1 = i + xs.length := by
      intro xs; induction xs with
      | nil => intro i ok; simp
      | cons b xs ih => intro i ok; simp only [List.foldl_cons, step, ih, List.length_cons]; omega
    rw [bitEncode_pair_length, hfst done 0 true, zero_add, bitEncode_bool_length]
    have hlen : (bitEncode done.length).length ≤ (bitEncode done).length :=
      le_trans (bitEncode_nat_length_le_succ _) (list_length_le_bitEncode_length done)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair_length, bitEncode_list_append_length]
    omega
  have hLenLe : IsPolyTime (fun p : List Bool × List Bool => decide (p.1.length ≤ p.2.length)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_listLength)
        (isPolyTime_comp isPolyTime_snd isPolyTime_listLength))
      isPolyTime_leNat
  have hSwap : IsPolyTime (fun p : List Bool × List Bool => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  exact poly_and hLenLe (isPolyTime_comp (isPolyTime_comp hSwap hFold) isPolyTime_snd)
lemma isPolyTime_eqBoolList : IsPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2)) := by
  have h1 := isPolyTime_isPrefBool
  have h2 : IsPolyTime (fun p : List Bool × List Bool => decide (p.2.length ≤ p.1.length)) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_listLength)
        (isPolyTime_comp isPolyTime_fst isPolyTime_listLength))
      isPolyTime_leNat
  convert poly_and h1 h2 using 1
  funext ⟨u, v⟩
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, Bool.and_eq_true, isPrefBool_iff]
  constructor
  · rintro rfl; exact ⟨List.prefix_rfl, le_rfl⟩
  · rintro ⟨⟨t, rfl⟩, hlen⟩
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hlen; omega)
    simp [ht0]
lemma isPolyTime_ofBitsLE : IsPolyTime ofBitsLE := by
  let step : (Bool × ℕ) × Bool → ℕ := fun q => q.1.2 + q.1.2 + if q.2 then 1 else 0
  have hStep : IsPolyTime step := by
    have hacc : IsPolyTime (fun q : (Bool × ℕ) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have h2 : IsPolyTime (fun q : (Bool × ℕ) × Bool => q.1.2 + q.1.2) :=
      isPolyTime_comp (isPolyTime_pair hacc hacc) isPolyTime_addNat
    have hb : IsPolyTime (fun q : (Bool × ℕ) × Bool => if q.2 then (1 : ℕ) else 0) :=
      isPolyTime_ite isPolyTime_snd (isPolyTime_const 1) (isPolyTime_const 0)
    exact isPolyTime_comp (isPolyTime_pair h2 hb) isPolyTime_addNat
  have hfold_lt : ∀ (xs : List Bool) (acc : ℕ),
      xs.foldl (fun a b => a + a + if b then 1 else 0) acc < (acc + 1) * 2 ^ xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons b xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      have h := ih (acc + acc + if b then 1 else 0)
      have hle : acc + acc + (if b then 1 else 0) + 1 ≤ (acc + 1) * 2 := by cases b <;> simp <;> omega
      exact lt_of_lt_of_le h (by calc ((acc + acc + if b then 1 else 0) + 1) * 2 ^ xs.length ≤ ((acc + 1) * 2) * 2 ^ xs.length := Nat.mul_le_mul_right _ hle
      _ = (acc + 1) * (2 ^ xs.length * 2) := by ring)
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun a b => a + a + if b then 1 else 0) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    dsimp only [step]
    have hlt : done.foldl (fun n b => n + n + if b then 1 else 0) 0 < 2 ^ done.length := by
      simpa using hfold_lt done 0
    have hlen : (bitEncode (done.foldl (fun n b => n + n + if b then 1 else 0) 0)).length ≤ done.length :=
      encodeNat_length_le_of_lt_two_pow _ _ hlt
    have hlist : done.length ≤ (bitEncode done).length := list_length_le_bitEncode_length done
    have hbe : (bitEncode (done.foldl (fun n b => n + n + if b then 1 else 0) 0)).length ≤ (bitEncode done).length :=
      le_trans hlen hlist
    rw [Polynomial.eval_X, bitEncode_pair_length, bitEncode_list_append_length]
    omega
  have hhorner : ∀ (xs : List Bool) (acc : ℕ),
      xs.reverse.foldl (fun a b => a + a + if b then 1 else 0) acc =
        ofBitsLE xs + acc * 2 ^ xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp [ofBitsLE]
    | cons b xs ih =>
      intro acc
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        ofBitsLE, List.length_cons, pow_succ]
      cases b <;> simp [ofBitsLE] <;> ring
  have hPrep : IsPolyTime (fun bs : List Bool => (false, bs.reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_listReverse
  convert isPolyTime_comp hPrep hFold using 1
  funext bs; simpa using (hhorner bs 0).symm
lemma isPolyTime_unaryMul :
    IsPolyTime (fun p : List Bool × List Bool => p.1.flatMap (fun _ => p.2)) := by
  let step : (List Bool × List Bool) × Bool → List Bool := fun q => q.1.2 ++ q.1.1
  have hStep : IsPolyTime step :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_append
  have hspec : ∀ (v u acc : List Bool),
      u.foldl (fun a _ => a ++ v) acc = acc ++ u.flatMap (fun _ => v) := by
    intro v u; induction u with
    | nil => intro acc; simp
    | cons _ u ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
  have hFold : IsPolyTime (fun p : List Bool × List Bool => p.2.foldl (fun a _ => a ++ p.1) []) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep (Polynomial.X * Polynomial.X) ?_
    intro v done rem
    rw [hspec v done [], List.nil_append, bitEncode_listBool_length]
    have hfm : (done.flatMap (fun _ => v)).length = done.length * v.length := by
      induction done with
      | nil => simp
      | cons _ ds ih => simp [ih, Nat.succ_mul]; omega
    rw [hfm, Polynomial.eval_mul, Polynomial.eval_X, bitEncode_pair_length,
      bitEncode_list_append_length, bitEncode_listBool_length, bitEncode_listBool_length]
    nlinarith
  have hSwap : IsPolyTime (fun p : List Bool × List Bool => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  convert isPolyTime_comp hSwap hFold using 1
  funext ⟨u, v⟩; simpa using (hspec v u []).symm
lemma isPolyTime_replicatePoly (p : Polynomial ℕ) :
    IsPolyTime (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    convert isPolyTime_comp (isPolyTime_pair hf hg) isPolyTime_append using 1
    funext x; dsimp only [Function.comp_apply]; rw [Polynomial.eval_add, List.replicate_add]
  | monomial n c =>
    have hpow : IsPolyTime (fun x : List Bool => List.replicate (x.length ^ n) true) := by
      induction n with
      | zero => simpa using isPolyTime_const (α := List Bool) [true]
      | succ d ih =>
        convert isPolyTime_comp (isPolyTime_pair isPolyTime_id ih) isPolyTime_unaryMul using 1
        funext x
        have hfm : ∀ (u : List Bool) (m : ℕ),
            u.flatMap (fun _ => List.replicate m true) = List.replicate (u.length * m) true := by
          intro u m; induction u with
          | nil => simp
          | cons _ u ihu => rw [List.flatMap_cons, ihu, List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]
        dsimp only [Function.comp_apply, id_eq]; rw [hfm, pow_succ, Nat.mul_comm]
    convert isPolyTime_comp (isPolyTime_pair (isPolyTime_const (List.replicate c true)) hpow)
      isPolyTime_unaryMul using 1
    funext x
    have hfm : ∀ (k m : ℕ),
        (List.replicate k true).flatMap (fun _ => List.replicate m true) = List.replicate (k * m) true := by
      intro k m; induction k with
      | zero => simp
      | succ k ihk => rw [List.replicate_succ, List.flatMap_cons, ihk, Nat.succ_mul, Nat.add_comm, List.replicate_add]
    dsimp only [Function.comp_apply]; rw [Polynomial.eval_monomial, hfm]
end PolyHelpers
end OMA.Mo10972
namespace OMA.Mo10972
open Computability Turing StateTransition BigOperators BitstringEncoding OMA.S_mo_10972
local instance instKFin3 (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin3 (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin3 (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin3 (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
lemma opt_flip_bind_some {α : Type*} (f : α → Option α) (x : α) :
    flip Option.bind f (some x) = f x := rfl
lemma opt_iterate_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip Option.bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih
def evalsTo_one {α : Type*} {f : α → Option α} {a : α} {b : Option α} (h : f a = b) :
    EvalsTo f a b := ⟨1, h⟩
def evalsTo_of_opt {α : Type*} {f : α → Option α} {a : α} {b : Option α} {n : ℕ}
    (h : (flip Option.bind f)^[n] (some a) = b) : EvalsTo f a b := ⟨n, h⟩
section CircuitChecker
lemma ofBitsLE_natBits (k : ℕ) : ofBitsLE (Nat.bits k) = k := by
  induction k using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; rfl
    · have hne : ¬ (n = 0 ∧ b = false) := h
      have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun h0 => hne ⟨h0, rfl⟩
          exact Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · exact Nat.bits_append_bit n true (fun _ => by simp)
      rw [hbits, ofBitsLE, ih]
      cases b <;> simp [Nat.bit] <;> try omega
lemma natBits_eq_encodeNat (k : ℕ) : Nat.bits k = encodeNat k := by
  symm
  refine encodeNat_eq_of_ofBitsLE ?_ (ofBitsLE_natBits k)
  induction k using Nat.binaryRec with
  | zero => left; rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; left; rfl
    · right
      have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · exact Nat.bits_append_bit n false (fun h0 => absurd ⟨h0, rfl⟩ h)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      rw [hbits]
      rcases ih with hnil | hlast
      · rw [hnil]
        have hn0 : n = 0 := by have := ofBitsLE_natBits n; rw [hnil] at this; exact this.symm
        cases b
        · exact absurd ⟨hn0, rfl⟩ h
        · rfl
      · rw [List.getLast?_cons, hlast]; rfl
def isCanonBits (bs : List Bool) : Bool :=
  decide (bs.length = 0) || bs.reverse.getD 0 false
lemma isCanonBits_iff (bs : List Bool) :
    isCanonBits bs = true ↔ bs = Nat.bits (ofBitsLE bs) := by
  rw [natBits_eq_encodeNat]
  simp only [isCanonBits, Bool.or_eq_true, decide_eq_true_eq, List.length_eq_zero_iff]
  have hrev : bs.reverse.getD 0 false = true ↔ bs.getLast? = some true := by
    cases h : bs.reverse with
    | nil =>
      have hbs : bs = [] := by simpa using congrArg List.reverse h
      subst hbs; simp
    | cons x xs =>
      have hbs : bs = xs.reverse ++ [x] := by
        have := congrArg List.reverse h; simpa using this
      rw [hbs, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
  rw [hrev]
  constructor
  · intro h; exact (encodeNat_eq_of_ofBitsLE h rfl).symm
  · intro h; rw [h]; exact encodeNat_canonical (ofBitsLE bs)
lemma isPolyTime_isCanonBits : IsPolyTime isCanonBits := by
  have h1 : IsPolyTime (fun bs : List Bool => decide (bs.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_listLength (isPolyTime_const 0)) isPolyTime_eqNat
  have h2 : IsPolyTime (fun bs : List Bool => bs.reverse.getD 0 false) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_listReverse (isPolyTime_const 0)) (isPolyTime_listGetD false)
  exact poly_or h1 h2
def parseUnaryStep (st : Bool × List Bool × List Bool) (b : Bool) : Bool × List Bool × List Bool :=
  if st.1 then (true, st.2.1, st.2.2 ++ [b])
  else if b then (false, st.2.1 ++ [true], [])
  else (true, st.2.1, [])
def parseUnary (q : List Bool) : Bool × List Bool × List Bool :=
  q.foldl parseUnaryStep (false, [], [])
private lemma parseUnary_loop_true (rest ones acc : List Bool) :
    rest.foldl parseUnaryStep (true, ones, acc) = (true, ones, acc ++ rest) := by
  induction rest generalizing acc with
  | nil => simp
  | cons b rs ih => simp [List.foldl_cons, parseUnaryStep, ih, List.append_assoc]
lemma parseUnary_encQuestion (N : ℕ) (rest : List Bool) :
    parseUnary (List.replicate N true ++ false :: rest) = (true, List.replicate N true, rest) := by
  have hrep : ∀ (k : ℕ) (ones : List Bool),
      (List.replicate k true ++ false :: rest).foldl parseUnaryStep (false, ones, []) =
        (true, ones ++ List.replicate k true, rest) := by
    intro k; induction k with
    | zero =>
      intro ones
      simp [List.replicate_zero, List.foldl_cons, parseUnaryStep, parseUnary_loop_true]
    | succ k ih =>
      intro ones
      simp only [List.replicate_succ, List.cons_append, List.foldl_cons, parseUnaryStep,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih (ones ++ [true]), List.append_assoc, List.singleton_append, ← List.replicate_succ]
  simpa [parseUnary] using hrep N []
lemma parseUnary_spec (q : List Bool) :
    (parseUnary q).1 = true →
      q = (parseUnary q).2.1 ++ false :: (parseUnary q).2.2 ∧
      (parseUnary q).2.1 = List.replicate (parseUnary q).2.1.length true := by
  have hgen : ∀ (xs ones : List Bool),
      ones = List.replicate ones.length true →
      (xs.foldl parseUnaryStep (false, ones, [])).1 = true →
      ones ++ xs = (xs.foldl parseUnaryStep (false, ones, [])).2.1 ++
          false :: (xs.foldl parseUnaryStep (false, ones, [])).2.2 ∧
      (xs.foldl parseUnaryStep (false, ones, [])).2.1 =
          List.replicate (xs.foldl parseUnaryStep (false, ones, [])).2.1.length true := by
    intro xs; induction xs with
    | nil => intro ones _ h; simp at h
    | cons b xs ih =>
      intro ones hones h
      cases b with
      | false =>
        simp only [List.foldl_cons, parseUnaryStep, Bool.false_eq_true, ↓reduceIte,
          parseUnary_loop_true, List.nil_append] at h ⊢
        exact ⟨trivial, hones⟩
      | true =>
        simp only [List.foldl_cons, parseUnaryStep, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hones' : ones ++ [true] = List.replicate (ones ++ [true]).length true := by
          rw [List.length_append, List.length_singleton, List.replicate_add, ← hones]; rfl
        have hrec := ih (ones ++ [true]) hones' h
        simpa [List.append_assoc] using hrec
  intro h
  simpa [parseUnary] using hgen q [] rfl h
lemma isPolyTime_parseUnary : IsPolyTime parseUnary := by
  have hStep : IsPolyTime (fun p : (Bool × (Bool × List Bool × List Bool)) × Bool =>
      parseUnaryStep p.1.2 p.2) := by
    have hst : IsPolyTime (fun p : (Bool × (Bool × List Bool × List Bool)) × Bool => p.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hf : IsPolyTime (fun p : (Bool × (Bool × List Bool × List Bool)) × Bool => p.1.2.1) :=
      isPolyTime_comp hst isPolyTime_fst
    have hones : IsPolyTime (fun p : (Bool × (Bool × List Bool × List Bool)) × Bool => p.1.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hrest : IsPolyTime (fun p : (Bool × (Bool × List Bool × List Bool)) × Bool => p.1.2.2.2) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have hrest' := poly_snoc hrest isPolyTime_snd
    have hones' := poly_snoc hones (isPolyTime_const true)
    exact isPolyTime_ite hf
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hones hrest'))
      (isPolyTime_ite isPolyTime_snd
        (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hones' (isPolyTime_const ([] : List Bool))))
        (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hones (isPolyTime_const ([] : List Bool)))))
  have hlen : ∀ (xs : List Bool) (st : Bool × List Bool × List Bool),
      (xs.foldl parseUnaryStep st).2.1.length + (xs.foldl parseUnaryStep st).2.2.length ≤
        st.2.1.length + st.2.2.length + xs.length := by
    intro xs; induction xs with
    | nil => intro st; simp
    | cons b xs ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (parseUnaryStep st b)
      have h2 : (parseUnaryStep st b).2.1.length + (parseUnaryStep st b).2.2.length ≤
          st.2.1.length + st.2.2.length + 1 := by
        unfold parseUnaryStep
        cases st.1 <;> cases b <;> simp <;> omega
      omega
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl parseUnaryStep (false, [], [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, [], [])) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    have h1 := hlen done (false, [], [])
    simp only [List.length_nil, add_zero, zero_add] at h1
    change (bitEncode (done.foldl parseUnaryStep (false, [], []))).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    omega
  convert isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold using 1
  funext q; rfl
def buildInputWires (ones a : List Bool) : List Bool :=
  (ones.foldl (fun (st : ℕ × List Bool) _ =>
    (st.1 + 1, st.2 ++ [decide (st.1 < a.length), a.getD st.1 false])) (0, [])).2
lemma buildInputWires_replicate (N : ℕ) (a : List Bool) :
    buildInputWires (List.replicate N true) a = inputWires N a := by
  have hgen : ∀ (k j : ℕ) (acc : List Bool),
      ((List.replicate k true).foldl (fun (st : ℕ × List Bool) _ =>
        (st.1 + 1, st.2 ++ [decide (st.1 < a.length), a.getD st.1 false])) (j, acc)) =
      (j + k, acc ++ (List.ofFn fun i : Fin k =>
        [decide (j + i.val < a.length), a.getD (j + i.val) false]).flatten) := by
    intro k; induction k with
    | zero => intro j acc; simp
    | succ k ih =>
      intro j acc
      simp only [List.replicate_succ, List.foldl_cons, ih, List.ofFn_succ, List.flatten_cons,
        Fin.val_zero, Fin.val_succ, add_zero, List.append_assoc]
      refine Prod.ext (by omega) ?_
      have hfn : (fun i : Fin k => [decide (j + 1 + i.val < a.length), a.getD (j + 1 + i.val) false]) =
          (fun i : Fin k => [decide (j + (i.val + 1) < a.length), a.getD (j + (i.val + 1)) false]) := by
        funext i; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hfn]
  have h := congrArg Prod.snd (hgen N 0 [])
  simpa [buildInputWires, inputWires] using h
lemma isPolyTime_buildInputWires :
    IsPolyTime (fun p : List Bool × List Bool => buildInputWires p.1 p.2) := by
  let step : (List Bool × (ℕ × List Bool)) × Bool → ℕ × List Bool := fun q =>
    (q.1.2.1 + 1, q.1.2.2 ++ [decide (q.1.2.1 < q.1.1.length), q.1.1.getD q.1.2.1 false])
  have hStep : IsPolyTime step := by
    have ha : IsPolyTime (fun q : (List Bool × (ℕ × List Bool)) × Bool => q.1.1) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hj : IsPolyTime (fun q : (List Bool × (ℕ × List Bool)) × Bool => q.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hacc : IsPolyTime (fun q : (List Bool × (ℕ × List Bool)) × Bool => q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hlt : IsPolyTime (fun q : (List Bool × (ℕ × List Bool)) × Bool => decide (q.1.2.1 < q.1.1.length)) :=
      isPolyTime_comp (isPolyTime_pair hj (isPolyTime_comp ha isPolyTime_listLength)) isPolyTime_ltNat
    have hget : IsPolyTime (fun q : (List Bool × (ℕ × List Bool)) × Bool => q.1.1.getD q.1.2.1 false) :=
      isPolyTime_comp (isPolyTime_pair ha hj) (isPolyTime_listGetD false)
    have h1 := poly_snoc hacc hlt
    have h2 := poly_snoc h1 hget
    have hj1 := isPolyTime_addOne hj
    exact isPolyTime_pair hj1 (by convert h2 using 1; funext q; simp [List.append_assoc])
  have hinv : ∀ (a xs : List Bool) (j : ℕ) (acc : List Bool),
      (xs.foldl (fun st b => step ((a, st), b)) (j, acc)).1 = j + xs.length ∧
      (xs.foldl (fun st b => step ((a, st), b)) (j, acc)).2.length = acc.length + 2 * xs.length := by
    intro a xs; induction xs with
    | nil => intro j acc; simp
    | cons _b xs ih =>
      intro j acc
      have h := ih (j + 1) (acc ++ [decide (j < a.length), a.getD j false])
      rw [List.foldl_cons]
      have hst : step ((a, j, acc), _b) = (j + 1, acc ++ [decide (j < a.length), a.getD j false]) := rfl
      rw [hst]
      simp only [List.length_cons, List.length_append, List.length_nil] at h ⊢
      omega
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      p.2.foldl (fun st b => step ((p.1, st), b)) (0, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0, [])) hStep
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    have hi := hinv a done 0 []
    have h1 : (bitEncode (done.foldl (fun st b => step ((a, st), b)) (0, [])).1).length ≤ done.length := by
      rw [hi.1, zero_add]; exact bitEncode_nat_length_le_succ _
    have h2 : (done.foldl (fun st b => step ((a, st), b)) (0, [])).2.length = 2 * done.length := by
      simpa using hi.2
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_listBool_length, h2,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    omega
  exact isPolyTime_comp (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) hFold)
    isPolyTime_snd
abbrev GateTuple := ℕ × ℕ × ℕ
abbrev PState := (ℕ × ℕ × ℕ) × (List Bool × List GateTuple × ℕ)
def gateToTuple : Gate → GateTuple
  | .and i j => (0, i, j)
  | .or i j => (1, i, j)
  | .not i => (2, i, 0)
def tupleToGate (g : GateTuple) : Gate :=
  if g.1 = 0 then .and g.2.1 g.2.2
  else if g.1 = 1 then .or g.2.1 g.2.2
  else .not g.2.1
lemma tupleToGate_gateToTuple (g : Gate) : tupleToGate (gateToTuple g) = g := by
  cases g <;> rfl
def parseCircuitStep (st : PState) (b : Bool) : PState :=
  let mode := st.1.1
  let gKind := st.1.2.1
  let gArg1 := st.1.2.2
  let cur := st.2.1
  let gates := st.2.2.1
  let out := st.2.2.2
  let err : PState := ((99, 0, 0), ([], [], 0))
  if decide (mode = 0) then
    if b then ((1, 0, 0), ([], gates, out)) else ((2, 0, 0), ([], gates, out))
  else if decide (mode = 1) then
    if b then ((3, 0, 0), ([], gates, out)) else ((3, 1, 0), ([], gates, out))
  else if decide (mode = 2) then
    if b then ((3, 2, 0), ([], gates, out)) else ((9, 0, 0), ([], gates, out))
  else if decide (mode = 3) then
    if b then ((4, gKind, 0), (cur, gates, out)) else ((5, gKind, 0), (cur, gates, out))
  else if decide (mode = 4) then
    ((3, gKind, 0), (cur ++ [b], gates, out))
  else if decide (mode = 5) then
    if (!b) && isCanonBits cur then
      if decide (gKind = 2) then
        ((0, 0, 0), ([], gates ++ [(2, ofBitsLE cur, 0)], out))
      else
        ((6, gKind, ofBitsLE cur), ([], gates, out))
    else err
  else if decide (mode = 6) then
    if b then ((7, gKind, gArg1), (cur, gates, out)) else ((8, gKind, gArg1), (cur, gates, out))
  else if decide (mode = 7) then
    ((6, gKind, gArg1), (cur ++ [b], gates, out))
  else if decide (mode = 8) then
    if (!b) && isCanonBits cur then
      ((0, 0, 0), ([], gates ++ [(gKind, gArg1, ofBitsLE cur)], out))
    else err
  else if decide (mode = 9) then
    if b then ((10, 0, 0), (cur, gates, out)) else ((11, 0, 0), (cur, gates, out))
  else if decide (mode = 10) then
    ((9, 0, 0), (cur ++ [b], gates, out))
  else if decide (mode = 11) then
    if (!b) && isCanonBits cur then
      ((12, 0, 0), ([], gates, ofBitsLE cur))
    else err
  else err
def parseCircuitInit : PState := ((0, 0, 0), ([], [], 0))
def parseCircuit (rest : List Bool) : PState :=
  rest.foldl parseCircuitStep parseCircuitInit
private lemma parseCircuit_encNat_arg1 (gKind : ℕ) (gates : List GateTuple) (out k : ℕ) :
    (encNat k).foldl parseCircuitStep ((3, gKind, 0), ([], gates, out)) =
      if gKind = 2 then ((0, 0, 0), ([], gates ++ [(2, k, 0)], out))
      else ((6, gKind, k), ([], gates, out)) := by
  have hbits : ∀ (bs cur : List Bool),
      (bs.flatMap (fun b => [true, b])).foldl parseCircuitStep ((3, gKind, 0), (cur, gates, out)) =
        ((3, gKind, 0), (cur ++ bs, gates, out)) := by
    intro bs; induction bs with
    | nil => intro cur; simp
    | cons b bs ih =>
      intro cur
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        parseCircuitStep]
      simpa [List.append_assoc] using ih (cur ++ [b])
  simp only [encNat, List.foldl_append, hbits, List.nil_append, List.foldl_cons, List.foldl_nil,
    parseCircuitStep, Bool.not_false, Bool.true_and]
  have hc : isCanonBits (Nat.bits k) = true := (isCanonBits_iff _).2 (by rw [ofBitsLE_natBits])
  simp [hc, ofBitsLE_natBits]
private lemma parseCircuit_encNat_arg2 (gKind gArg1 : ℕ) (gates : List GateTuple) (out k : ℕ) :
    (encNat k).foldl parseCircuitStep ((6, gKind, gArg1), ([], gates, out)) =
      ((0, 0, 0), ([], gates ++ [(gKind, gArg1, k)], out)) := by
  have hbits : ∀ (bs cur : List Bool),
      (bs.flatMap (fun b => [true, b])).foldl parseCircuitStep ((6, gKind, gArg1), (cur, gates, out)) =
        ((6, gKind, gArg1), (cur ++ bs, gates, out)) := by
    intro bs; induction bs with
    | nil => intro cur; simp
    | cons b bs ih =>
      intro cur
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        parseCircuitStep]
      simpa [List.append_assoc] using ih (cur ++ [b])
  simp only [encNat, List.foldl_append, hbits, List.nil_append, List.foldl_cons, List.foldl_nil,
    parseCircuitStep, Bool.not_false, Bool.true_and]
  have hc : isCanonBits (Nat.bits k) = true := (isCanonBits_iff _).2 (by rw [ofBitsLE_natBits])
  simp [hc, ofBitsLE_natBits]
private lemma parseCircuit_encNat_out (gates : List GateTuple) (out k : ℕ) :
    (encNat k).foldl parseCircuitStep ((9, 0, 0), ([], gates, out)) =
      ((12, 0, 0), ([], gates, k)) := by
  have hbits : ∀ (bs cur : List Bool),
      (bs.flatMap (fun b => [true, b])).foldl parseCircuitStep ((9, 0, 0), (cur, gates, out)) =
        ((9, 0, 0), (cur ++ bs, gates, out)) := by
    intro bs; induction bs with
    | nil => intro cur; simp
    | cons b bs ih =>
      intro cur
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        parseCircuitStep]
      simpa [List.append_assoc] using ih (cur ++ [b])
  simp only [encNat, List.foldl_append, hbits, List.nil_append, List.foldl_cons, List.foldl_nil,
    parseCircuitStep, Bool.not_false, Bool.true_and]
  have hc : isCanonBits (Nat.bits k) = true := (isCanonBits_iff _).2 (by rw [ofBitsLE_natBits])
  simp [hc, ofBitsLE_natBits]
lemma parseCircuit_encCircuit (C : Circuit) :
    parseCircuit (encCircuit C) = ((12, 0, 0), ([], C.gates.map gateToTuple, C.out)) := by
  have hgates : ∀ (gs : List Gate) (acc : List GateTuple),
      (gs.flatMap encGate).foldl parseCircuitStep ((0, 0, 0), ([], acc, 0)) =
        ((0, 0, 0), ([], acc ++ gs.map gateToTuple, 0)) := by
    intro gs; induction gs with
    | nil => intro acc; simp
    | cons g gs ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, List.map_cons]
      have hg : (encGate g).foldl parseCircuitStep ((0, 0, 0), ([], acc, 0)) =
          ((0, 0, 0), ([], acc ++ [gateToTuple g], 0)) := by
        cases g with
        | and i j =>
          have hpre : [true, true].foldl parseCircuitStep ((0, 0, 0), ([], acc, 0)) = ((3, 0, 0), ([], acc, 0)) := rfl
          simp only [encGate, List.foldl_append, hpre]
          rw [parseCircuit_encNat_arg1, if_neg (by decide), parseCircuit_encNat_arg2]; rfl
        | or i j =>
          have hpre : [true, false].foldl parseCircuitStep ((0, 0, 0), ([], acc, 0)) = ((3, 1, 0), ([], acc, 0)) := rfl
          simp only [encGate, List.foldl_append, hpre]
          rw [parseCircuit_encNat_arg1, if_neg (by decide), parseCircuit_encNat_arg2]; rfl
        | not i =>
          have hpre : [false, true].foldl parseCircuitStep ((0, 0, 0), ([], acc, 0)) = ((3, 2, 0), ([], acc, 0)) := rfl
          simp only [encGate, List.foldl_append, hpre]
          rw [parseCircuit_encNat_arg1, if_pos rfl]; rfl
      rw [hg, ih (acc ++ [gateToTuple g]), List.append_assoc]; rfl
  have hsep : [false, false].foldl parseCircuitStep ((0, 0, 0), ([], C.gates.map gateToTuple, 0)) =
      ((9, 0, 0), ([], C.gates.map gateToTuple, 0)) := rfl
  simp only [parseCircuit, parseCircuitInit, encCircuit, List.foldl_append, hgates, List.nil_append, hsep]
  exact parseCircuit_encNat_out (C.gates.map gateToTuple) 0 C.out
private def encTag (k : ℕ) : List Bool :=
  if k = 0 then [true, true]
  else if k = 1 then [true, false]
  else [false, true]
private def reconstruct (st : PState) : List Bool :=
  let mode := st.1.1
  let gKind := st.1.2.1
  let gArg1 := st.1.2.2
  let cur := st.2.1
  let gs := (st.2.2.1.map tupleToGate).flatMap encGate
  let out := st.2.2.2
  if mode = 0 then gs
  else if mode = 1 then gs ++ [true]
  else if mode = 2 then gs ++ [false]
  else if mode = 3 then gs ++ encTag gKind ++ cur.flatMap (fun b => [true, b])
  else if mode = 4 then gs ++ encTag gKind ++ cur.flatMap (fun b => [true, b]) ++ [true]
  else if mode = 5 then gs ++ encTag gKind ++ cur.flatMap (fun b => [true, b]) ++ [false]
  else if mode = 6 then gs ++ encTag gKind ++ encNat gArg1 ++ cur.flatMap (fun b => [true, b])
  else if mode = 7 then gs ++ encTag gKind ++ encNat gArg1 ++ cur.flatMap (fun b => [true, b]) ++ [true]
  else if mode = 8 then gs ++ encTag gKind ++ encNat gArg1 ++ cur.flatMap (fun b => [true, b]) ++ [false]
  else if mode = 9 then gs ++ [false, false] ++ cur.flatMap (fun b => [true, b])
  else if mode = 10 then gs ++ [false, false] ++ cur.flatMap (fun b => [true, b]) ++ [true]
  else if mode = 11 then gs ++ [false, false] ++ cur.flatMap (fun b => [true, b]) ++ [false]
  else gs ++ [false, false] ++ encNat out
private def pstateOk (st : PState) : Prop :=
  st.1.1 ≤ 12 ∧ st.1.2.1 ≤ 2 ∧ (st.1.1 = 6 ∨ st.1.1 = 7 ∨ st.1.1 = 8 → st.1.2.1 ≤ 1)
private lemma pcs_0 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((0, gk, ga), (cur, gs, out)) b =
      if b then ((1, 0, 0), ([], gs, out)) else ((2, 0, 0), ([], gs, out)) := rfl
private lemma pcs_1 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((1, gk, ga), (cur, gs, out)) b =
      if b then ((3, 0, 0), ([], gs, out)) else ((3, 1, 0), ([], gs, out)) := rfl
private lemma pcs_2 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((2, gk, ga), (cur, gs, out)) b =
      if b then ((3, 2, 0), ([], gs, out)) else ((9, 0, 0), ([], gs, out)) := rfl
private lemma pcs_3 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((3, gk, ga), (cur, gs, out)) b =
      if b then ((4, gk, 0), (cur, gs, out)) else ((5, gk, 0), (cur, gs, out)) := rfl
private lemma pcs_4 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((4, gk, ga), (cur, gs, out)) b = ((3, gk, 0), (cur ++ [b], gs, out)) := rfl
private lemma pcs_5 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((5, gk, ga), (cur, gs, out)) b =
      if (!b) && isCanonBits cur then
        if decide (gk = 2) then ((0, 0, 0), ([], gs ++ [(2, ofBitsLE cur, 0)], out))
        else ((6, gk, ofBitsLE cur), ([], gs, out))
      else ((99, 0, 0), ([], [], 0)) := rfl
private lemma pcs_6 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((6, gk, ga), (cur, gs, out)) b =
      if b then ((7, gk, ga), (cur, gs, out)) else ((8, gk, ga), (cur, gs, out)) := rfl
private lemma pcs_7 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((7, gk, ga), (cur, gs, out)) b = ((6, gk, ga), (cur ++ [b], gs, out)) := rfl
private lemma pcs_8 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((8, gk, ga), (cur, gs, out)) b =
      if (!b) && isCanonBits cur then ((0, 0, 0), ([], gs ++ [(gk, ga, ofBitsLE cur)], out))
      else ((99, 0, 0), ([], [], 0)) := rfl
private lemma pcs_9 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((9, gk, ga), (cur, gs, out)) b =
      if b then ((10, 0, 0), (cur, gs, out)) else ((11, 0, 0), (cur, gs, out)) := rfl
private lemma pcs_10 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((10, gk, ga), (cur, gs, out)) b = ((9, 0, 0), (cur ++ [b], gs, out)) := rfl
private lemma pcs_11 (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((11, gk, ga), (cur, gs, out)) b =
      if (!b) && isCanonBits cur then ((12, 0, 0), ([], gs, ofBitsLE cur))
      else ((99, 0, 0), ([], [], 0)) := rfl
private lemma pcs_ge12 {m : ℕ} (hm : 12 ≤ m) (gk ga : ℕ) (cur : List Bool) (gs : List GateTuple) (out : ℕ) (b : Bool) :
    parseCircuitStep ((m, gk, ga), (cur, gs, out)) b = ((99, 0, 0), ([], [], 0)) := by
  have hne : ∀ k ≤ 11, decide (m = k) = false := fun k hk => decide_eq_false (by omega)
  unfold parseCircuitStep; dsimp only
  simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
    hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
    hne 8 (by decide), hne 9 (by decide), hne 10 (by decide), hne 11 (by decide),
    Bool.false_eq_true, ↓reduceIte]
private lemma parseCircuitStep_reconstruct (st : PState) (b : Bool)
    (hok : pstateOk st) (hok' : (parseCircuitStep st b).1.1 ≠ 99) :
    pstateOk (parseCircuitStep st b) ∧
    reconstruct (parseCircuitStep st b) = reconstruct st ++ [b] := by
  rcases st with ⟨⟨m, gk, ga⟩, ⟨cur, gs, out⟩⟩
  rcases hok with ⟨hm, hgk, hgk6⟩
  dsimp only at hm hgk hgk6
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
      m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases b <;> simp [pcs_0, pstateOk, reconstruct]
  · cases b <;> simp [pcs_1, pstateOk, reconstruct, encTag]
  · cases b <;> simp [pcs_2, pstateOk, reconstruct, encTag]
  · cases b <;> simp [pcs_3, pstateOk, reconstruct, hgk, List.append_assoc]
  · simp [pcs_4, pstateOk, reconstruct, hgk, List.flatMap_append, List.append_assoc]
  · rw [pcs_5] at hok' ⊢
    cases b with
    | true => simp at hok'
    | false =>
      cases hc : isCanonBits cur with
      | false => simp [hc] at hok'
      | true =>
        have hbits : cur = Nat.bits (ofBitsLE cur) := (isCanonBits_iff cur).1 hc
        by_cases h2 : gk = 2
        · subst h2
          simp only [hc, decide_true, Bool.not_false, Bool.true_and, ↓reduceIte]
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by intro h; dsimp only at h; omega⟩, ?_⟩
          simp only [reconstruct, tupleToGate, encGate, encTag, encNat, List.map_append,
            List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc, List.cons_append]; simp [List.append_assoc]; try rw [← hbits]
        · have hgk1 : gk ≤ 1 := by omega
          simp only [hc, decide_eq_false h2, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨by dsimp only; omega, hgk, fun _ => hgk1⟩, ?_⟩
          simp only [reconstruct, encNat, List.append_assoc, List.cons_append, ← hbits]; simp
  · cases b <;> simp [pcs_6, pstateOk, reconstruct, hgk, hgk6, List.append_assoc]
  · simp [pcs_7, pstateOk, reconstruct, hgk, hgk6, List.flatMap_append, List.append_assoc]
  · rw [pcs_8] at hok' ⊢
    cases b with
    | true => simp at hok'
    | false =>
      cases hc : isCanonBits cur with
      | false => simp [hc] at hok'
      | true =>
        have hbits : cur = Nat.bits (ofBitsLE cur) := (isCanonBits_iff cur).1 hc
        have hgk1 : gk ≤ 1 := hgk6 (Or.inr (Or.inr rfl))
        have hgk_cases : gk = 0 ∨ gk = 1 := by omega
        simp only [hc, Bool.not_false, Bool.true_and, ↓reduceIte]
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by intro h; dsimp only at h; omega⟩, ?_⟩
        rcases hgk_cases with rfl | rfl
        · simp only [reconstruct, tupleToGate, encGate, encTag, encNat, List.map_append,
            List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc, List.cons_append]; simp [List.append_assoc]; try rw [← hbits]
        · simp only [reconstruct, tupleToGate, encGate, encTag, encNat, List.map_append,
            List.map_singleton, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc, List.cons_append]; simp [List.append_assoc]; try rw [← hbits]
  · cases b <;> simp [pcs_9, pstateOk, reconstruct, List.append_assoc]
  · simp [pcs_10, pstateOk, reconstruct, List.flatMap_append, List.append_assoc]
  · rw [pcs_11] at hok' ⊢
    cases b with
    | true => simp at hok'
    | false =>
      cases hc : isCanonBits cur with
      | false => simp [hc] at hok'
      | true =>
        have hbits : cur = Nat.bits (ofBitsLE cur) := (isCanonBits_iff cur).1 hc
        simp only [hc, Bool.not_false, Bool.true_and, ↓reduceIte]
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by intro h; dsimp only at h; omega⟩, ?_⟩
        simp only [reconstruct, encNat, List.append_assoc, List.cons_append, ← hbits]; simp
  · rw [pcs_ge12 (by decide)] at hok'; exact absurd rfl hok'
private lemma parseCircuitStep_err (b : Bool) :
    parseCircuitStep ((99, 0, 0), ([], [], 0)) b = ((99, 0, 0), ([], [], 0)) := rfl
private lemma parseCircuit_stay_err (xs : List Bool) :
    xs.foldl parseCircuitStep ((99, 0, 0), ([], [], 0)) = ((99, 0, 0), ([], [], 0)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa [List.foldl_cons, parseCircuitStep_err] using ih
lemma parseCircuit_sound (rest : List Bool) (h12 : (parseCircuit rest).1.1 = 12) :
    rest = encCircuit ⟨(parseCircuit rest).2.2.1.map tupleToGate, (parseCircuit rest).2.2.2⟩ := by
  have hgen : ∀ (xs : List Bool) (st : PState),
      pstateOk st →
      (xs.foldl parseCircuitStep st).1.1 = 12 →
      reconstruct (xs.foldl parseCircuitStep st) = reconstruct st ++ xs := by
    intro xs; induction xs with
    | nil => intro st _ _; simp
    | cons b xs ih =>
      intro st hok hfin
      simp only [List.foldl_cons] at hfin ⊢
      have hne : (parseCircuitStep st b).1.1 ≠ 99 := by
        intro herr
        have hst' : parseCircuitStep st b = ((99, 0, 0), ([], [], 0)) := by
          rcases st with ⟨⟨m, gk, ga⟩, ⟨cur, gs, out⟩⟩
          have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
              m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ 12 ≤ m := by omega
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm12
          · rw [pcs_0] at herr; cases b <;> simp at herr
          · rw [pcs_1] at herr; cases b <;> simp at herr
          · rw [pcs_2] at herr; cases b <;> simp at herr
          · rw [pcs_3] at herr; cases b <;> simp at herr
          · rw [pcs_4] at herr; simp at herr
          · rw [pcs_5] at herr ⊢; split_ifs at herr ⊢ <;> first | rfl | (simp at herr)
          · rw [pcs_6] at herr; cases b <;> simp at herr
          · rw [pcs_7] at herr; simp at herr
          · rw [pcs_8] at herr ⊢; split_ifs at herr ⊢ <;> first | rfl | (simp at herr)
          · rw [pcs_9] at herr; cases b <;> simp at herr
          · rw [pcs_10] at herr; simp at herr
          · rw [pcs_11] at herr ⊢; split_ifs at herr ⊢ <;> first | rfl | (simp at herr)
          · exact pcs_ge12 hm12 gk ga cur gs out b
        rw [hst', parseCircuit_stay_err] at hfin
        simp at hfin
      obtain ⟨hok', hrec⟩ := parseCircuitStep_reconstruct st b hok hne
      rw [ih (parseCircuitStep st b) hok' hfin, hrec, List.append_assoc]; rfl
  have hinitOk : pstateOk parseCircuitInit := ⟨by decide, by decide, by intro h; dsimp [parseCircuitInit] at h; omega⟩
  have h := hgen rest parseCircuitInit hinitOk h12
  simp only [parseCircuitInit, reconstruct, List.map_nil, List.flatMap_nil, List.nil_append] at h
  have hrec12 : reconstruct (parseCircuit rest) =
      encCircuit ⟨(parseCircuit rest).2.2.1.map tupleToGate, (parseCircuit rest).2.2.2⟩ := by
    unfold reconstruct encCircuit
    dsimp only
    rw [h12]
    simp
  rw [← hrec12]; exact h.symm
private lemma bitEncode_nat_le_100 (n : ℕ) (hn : n ≤ 100) : (bitEncode n).length ≤ 10 := by
  exact encodeNat_length_le_of_lt_two_pow n 10 (by omega)
private def pstatePot (st : PState) : ℕ :=
  (bitEncode st.2.2.1).length + 4 * (bitEncode st.1.2.2).length +
    4 * (bitEncode st.2.2.2).length + 20 * st.2.1.length
private lemma bitEncode_gateTuple_length (g : GateTuple) (hg1 : g.1 ≤ 2) :
    (bitEncode [g]).length ≤ 4 * (bitEncode g.2.1).length + 2 * (bitEncode g.2.2).length + 20 := by
  rcases g with ⟨k, i, j⟩
  dsimp only at hg1 ⊢
  change (delimit (bitEncode (k, i, j)) ++ []).length ≤ _
  rw [List.append_nil, length_delimit, bitEncode_pair_length, bitEncode_pair_length]
  have h1 : (bitEncode k).length ≤ 2 := encodeNat_length_le_of_lt_two_pow k 2 (by omega)
  omega
private lemma parseCircuitStep_pot_le (st : PState) (b : Bool) (hgk : st.1.2.1 ≤ 2) :
    (parseCircuitStep st b).1.2.1 ≤ 2 ∧ (parseCircuitStep st b).1.1 ≤ 99 ∧
    pstatePot (parseCircuitStep st b) ≤ pstatePot st + 30 := by
  rcases st with ⟨⟨m, gk, ga⟩, ⟨cur, gs, out⟩⟩
  dsimp only at hgk ⊢
  have hcur : (bitEncode (ofBitsLE cur)).length ≤ cur.length :=
    encodeNat_length_le_of_lt_two_pow _ _ (ofBitsLE_lt_two_pow cur)
  have h0 : (bitEncode (0 : ℕ)).length = 0 := rfl
  have hgt1 : (bitEncode [(2, ofBitsLE cur, 0)]).length ≤ 4 * cur.length + 20 := by
    have h := bitEncode_gateTuple_length (2, ofBitsLE cur, 0) (by dsimp only; omega)
    dsimp only at h; rw [h0] at h; omega
  have hgt2 : (bitEncode [(gk, ga, ofBitsLE cur)]).length ≤
      4 * (bitEncode ga).length + 2 * cur.length + 20 := by
    have h := bitEncode_gateTuple_length (gk, ga, ofBitsLE cur) hgk
    dsimp only at h; omega
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ 12 ≤ m := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm12
  · rw [pcs_0]; cases b <;> simp [pstatePot, h0] <;> omega
  · rw [pcs_1]; cases b <;> simp [pstatePot, h0] <;> omega
  · rw [pcs_2]; cases b <;> simp [pstatePot, h0] <;> omega
  · rw [pcs_3]; cases b <;> simp [pstatePot, h0, hgk] <;> omega
  · rw [pcs_4]; simp [pstatePot, h0, hgk]; omega
  · rw [pcs_5]; split_ifs
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, bitEncode_list_append_length, List.length_nil, h0]; omega
    · refine ⟨hgk, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; omega
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; exact Nat.zero_le _
  · rw [pcs_6]; cases b <;> simp [pstatePot, h0, hgk] <;> omega
  · rw [pcs_7]; simp [pstatePot, h0, hgk]; omega
  · rw [pcs_8]; split_ifs
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, bitEncode_list_append_length, List.length_nil, h0]; omega
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; exact Nat.zero_le _
  · rw [pcs_9]; cases b <;> simp [pstatePot, h0] <;> omega
  · rw [pcs_10]; simp [pstatePot, h0]; omega
  · rw [pcs_11]; split_ifs
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; omega
    · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; exact Nat.zero_le _
  · rw [pcs_ge12 hm12]; refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩; simp only [pstatePot, List.length_nil, h0]; exact Nat.zero_le _
lemma isPolyTime_parseCircuit : IsPolyTime parseCircuit := by
  have hStep : IsPolyTime (fun q : (Bool × PState) × Bool => parseCircuitStep q.1.2 q.2) := by
    have hst : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hm : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.1.1) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_fst
    have hgk : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.1.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
    have hga : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
    have hcur : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hgs : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
    have hout : IsPolyTime (fun q : (Bool × PState) × Bool => q.1.2.2.2.2) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
    have hb : IsPolyTime (fun q : (Bool × PState) × Bool => q.2) := isPolyTime_snd
    have mkEq (c : ℕ) : IsPolyTime (fun q : (Bool × PState) × Bool => decide (q.1.2.1.1 = c)) :=
      isPolyTime_comp (isPolyTime_pair hm (isPolyTime_const c)) isPolyTime_eqNat
    have hcurSnoc := poly_snoc hcur hb
    have hcanon : IsPolyTime (fun q : (Bool × PState) × Bool => (!q.2) && isCanonBits q.1.2.2.1) :=
      poly_and (poly_not hb) (isPolyTime_comp hcur isPolyTime_isCanonBits)
    have hval : IsPolyTime (fun q : (Bool × PState) × Bool => ofBitsLE q.1.2.2.1) :=
      isPolyTime_comp hcur isPolyTime_ofBitsLE
    have hgk2 : IsPolyTime (fun q : (Bool × PState) × Bool => decide (q.1.2.1.2.1 = 2)) :=
      isPolyTime_comp (isPolyTime_pair hgk (isPolyTime_const 2)) isPolyTime_eqNat
    have hgsNot : IsPolyTime (fun q : (Bool × PState) × Bool =>
        q.1.2.2.2.1 ++ [(2, ofBitsLE q.1.2.2.1, 0)]) :=
      isPolyTime_comp (isPolyTime_pair hgs
        (isPolyTime_comp (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_pair hval (isPolyTime_const 0)))
          isPolyTime_singleton)) isPolyTime_append
    have hgsBin : IsPolyTime (fun q : (Bool × PState) × Bool =>
        q.1.2.2.2.1 ++ [(q.1.2.1.2.1, q.1.2.1.2.2, ofBitsLE q.1.2.2.1)]) :=
      isPolyTime_comp (isPolyTime_pair hgs
        (isPolyTime_comp (isPolyTime_pair hgk (isPolyTime_pair hga hval))
          isPolyTime_singleton)) isPolyTime_append
    have herr : IsPolyTime (fun _ : (Bool × PState) × Bool => (((99, 0, 0), ([], [], 0)) : PState)) :=
      isPolyTime_const _
    have h0 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_const (1, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_const (2, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
    have h1 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_const (3, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_const (3, 1, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
    have h2 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_const (3, 2, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_const (9, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout)))
    have h3 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 4) (isPolyTime_pair hgk (isPolyTime_const 0)))
        (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 5) (isPolyTime_pair hgk (isPolyTime_const 0)))
        (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
    have h4 := isPolyTime_pair (isPolyTime_pair (isPolyTime_const 3) (isPolyTime_pair hgk (isPolyTime_const 0)))
      (isPolyTime_pair hcurSnoc (isPolyTime_pair hgs hout))
    have h5 := isPolyTime_ite hcanon
      (isPolyTime_ite hgk2
        (isPolyTime_pair (isPolyTime_const (0, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgsNot hout)))
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 6) (isPolyTime_pair hgk hval))
          (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hout))))
      herr
    have h6 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 7) (isPolyTime_pair hgk hga))
        (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 8) (isPolyTime_pair hgk hga))
        (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
    have h7 := isPolyTime_pair (isPolyTime_pair (isPolyTime_const 6) (isPolyTime_pair hgk hga))
      (isPolyTime_pair hcurSnoc (isPolyTime_pair hgs hout))
    have h8 := isPolyTime_ite hcanon
      (isPolyTime_pair (isPolyTime_const (0, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgsBin hout)))
      herr
    have h9 := isPolyTime_ite hb
      (isPolyTime_pair (isPolyTime_const (10, 0, 0)) (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
      (isPolyTime_pair (isPolyTime_const (11, 0, 0)) (isPolyTime_pair hcur (isPolyTime_pair hgs hout)))
    have h10 := isPolyTime_pair (isPolyTime_const (9, 0, 0)) (isPolyTime_pair hcurSnoc (isPolyTime_pair hgs hout))
    have h11 := isPolyTime_ite hcanon
      (isPolyTime_pair (isPolyTime_const (12, 0, 0)) (isPolyTime_pair (isPolyTime_const ([] : List Bool)) (isPolyTime_pair hgs hval)))
      herr
    exact isPolyTime_ite (mkEq 0) h0 <| isPolyTime_ite (mkEq 1) h1 <|
      isPolyTime_ite (mkEq 2) h2 <| isPolyTime_ite (mkEq 3) h3 <|
      isPolyTime_ite (mkEq 4) h4 <| isPolyTime_ite (mkEq 5) h5 <|
      isPolyTime_ite (mkEq 6) h6 <| isPolyTime_ite (mkEq 7) h7 <|
      isPolyTime_ite (mkEq 8) h8 <| isPolyTime_ite (mkEq 9) h9 <|
      isPolyTime_ite (mkEq 10) h10 <| isPolyTime_ite (mkEq 11) h11 herr
  have hpot : ∀ (xs : List Bool) (st : PState),
      st.1.2.1 ≤ 2 → st.1.1 ≤ 99 →
      let r := xs.foldl parseCircuitStep st
      r.1.2.1 ≤ 2 ∧ r.1.1 ≤ 99 ∧ pstatePot r ≤ pstatePot st + 30 * xs.length := by
    intro xs; induction xs with
    | nil => intro st h1 h2; simp [h1, h2]
    | cons b xs ih =>
      intro st h1 h2
      obtain ⟨h1', h2', hp'⟩ := parseCircuitStep_pot_le st b h1
      obtain ⟨r1, r2, rp⟩ := ih (parseCircuitStep st b) h1' h2'
      simp only [List.foldl_cons, List.length_cons] at r1 r2 rp ⊢
      exact ⟨r1, r2, by omega⟩
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl parseCircuitStep parseCircuitInit) := by
    refine isPolyTime_foldlCtx (isPolyTime_const parseCircuitInit) hStep
      (Polynomial.C 60 * Polynomial.X + Polynomial.C 120) ?_
    intro a done rem
    obtain ⟨hgk, hm, hp⟩ := hpot done parseCircuitInit (by decide) (by decide)
    dsimp only
    have h0 : pstatePot parseCircuitInit = 0 := rfl
    rw [h0, zero_add] at hp
    have hml : (bitEncode (done.foldl parseCircuitStep parseCircuitInit).1.1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    have hgkl : (bitEncode (done.foldl parseCircuitStep parseCircuitInit).1.2.1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    change (bitEncode (done.foldl parseCircuitStep parseCircuitInit)).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    simp only [pstatePot] at hp
    omega
  convert isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold using 1
  funext rest; rfl
def evalGateTuple (v : List Bool) (g : GateTuple) : Bool :=
  if decide (g.1 = 0) then v.getD g.2.1 false && v.getD g.2.2 false
  else if decide (g.1 = 1) then v.getD g.2.1 false || v.getD g.2.2 false
  else !(v.getD g.2.1 false)
lemma evalGateTuple_eq (v : List Bool) (g : GateTuple) :
    evalGateTuple v g = (tupleToGate g).eval v := by
  unfold evalGateTuple tupleToGate
  by_cases h0 : g.1 = 0
  · simp [h0, Gate.eval]
  · by_cases h1 : g.1 = 1 <;> simp [h0, h1, Gate.eval]
def evalCircuitTuple (wires : List Bool) (gates : List GateTuple) (out : ℕ) : Bool :=
  (gates.foldl (fun v g => v ++ [evalGateTuple v g]) wires).getD out false
lemma evalCircuitTuple_eq (wires : List Bool) (gates : List GateTuple) (out : ℕ) :
    evalCircuitTuple wires gates out = (Circuit.mk (gates.map tupleToGate) out).eval wires := by
  unfold evalCircuitTuple Circuit.eval
  congr 1
  induction gates generalizing wires with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons, List.map_cons, List.foldl_cons, evalGateTuple_eq, ih]
lemma isPolyTime_evalCircuitTuple :
    IsPolyTime (fun p : (List Bool × List GateTuple) × ℕ => evalCircuitTuple p.1.1 p.1.2 p.2) := by
  have hEvalGate : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple => evalGateTuple q.1.2 q.2) := by
    have hv : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple => q.1.2) :=
      isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hk : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple => q.2.1) :=
      isPolyTime_comp isPolyTime_snd isPolyTime_fst
    have hi : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple => q.2.2.1) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hj : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple => q.2.2.2) :=
      isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
    have hvi := isPolyTime_comp (isPolyTime_pair hv hi) (isPolyTime_listGetD false)
    have hvj := isPolyTime_comp (isPolyTime_pair hv hj) (isPolyTime_listGetD false)
    have hk0 := isPolyTime_comp (isPolyTime_pair hk (isPolyTime_const 0)) isPolyTime_eqNat
    have hk1 := isPolyTime_comp (isPolyTime_pair hk (isPolyTime_const 1)) isPolyTime_eqNat
    exact isPolyTime_ite hk0 (poly_and hvi hvj) (isPolyTime_ite hk1 (poly_or hvi hvj) (poly_not hvi))
  have hStep : IsPolyTime (fun q : (List Bool × List Bool) × GateTuple =>
      q.1.2 ++ [evalGateTuple q.1.2 q.2]) :=
    poly_snoc (isPolyTime_comp isPolyTime_fst isPolyTime_snd) hEvalGate
  have hFold : IsPolyTime (fun p : List Bool × List GateTuple =>
      p.2.foldl (fun v g => v ++ [evalGateTuple v g]) p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep (Polynomial.C 4 * Polynomial.X) ?_
    intro w done rem
    have hlen : ∀ (gs : List GateTuple) (v : List Bool),
        (gs.foldl (fun v g => v ++ [evalGateTuple v g]) v).length = v.length + gs.length := by
      intro gs; induction gs with
      | nil => intro v; simp
      | cons g gs ih => intro v; rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega
    dsimp only [id_eq]
    rw [bitEncode_listBool_length, hlen done w, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair_length, bitEncode_listBool_length, bitEncode_list_append_length]
    have hd : done.length ≤ (bitEncode done).length := list_length_le_bitEncode_length done
    omega
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hFold) isPolyTime_snd)
    (isPolyTime_listGetD false)
def checkAnswer (q a : List Bool) : Bool :=
  let pu := parseUnary q
  let pc := parseCircuit pu.2.2
  pu.1 && decide (a.length ≤ pu.2.1.length) && decide (pc.1.1 = 12) &&
    evalCircuitTuple (buildInputWires pu.2.1 a) pc.2.2.1 pc.2.2.2
lemma checkAnswer_iff (q a : List Bool) : checkAnswer q a = true ↔ IsAnswer q a := by
  unfold checkAnswer IsAnswer
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hpu, hlen⟩, h12⟩, heval⟩
    obtain ⟨hq, hones⟩ := parseUnary_spec q hpu
    have hrest := parseCircuit_sound (parseUnary q).2.2 h12
    refine ⟨(parseUnary q).2.1.length, ⟨(parseCircuit (parseUnary q).2.2).2.2.1.map tupleToGate,
      (parseCircuit (parseUnary q).2.2).2.2.2⟩, ?_, hlen, ?_⟩
    · unfold encQuestion; rw [← hones, ← hrest]; exact hq
    · rw [← evalCircuitTuple_eq, ← buildInputWires_replicate, ← hones]; exact heval
  · rintro ⟨N, C, rfl, hlen, heval⟩
    have hpu := parseUnary_encQuestion N (encCircuit C)
    have hpc := parseCircuit_encCircuit C
    simp only [encQuestion, hpu, hpc, List.length_replicate, true_and, hlen, and_true]
    rw [buildInputWires_replicate, evalCircuitTuple_eq]
    have hmap : (C.gates.map gateToTuple).map tupleToGate = C.gates := by
      rw [List.map_map]; convert List.map_id C.gates; funext g; exact tupleToGate_gateToTuple g
    simpa [hmap] using heval
lemma isPolyTime_checkAnswer :
    IsPolyTime (fun p : List Bool × List Bool => checkAnswer p.1 p.2) := by
  have hpu := isPolyTime_comp (isPolyTime_fst (α := List Bool) (β := List Bool)) isPolyTime_parseUnary
  have hpu1 := isPolyTime_comp hpu isPolyTime_fst
  have hones := isPolyTime_comp (isPolyTime_comp hpu isPolyTime_snd) isPolyTime_fst
  have hrest := isPolyTime_comp (isPolyTime_comp hpu isPolyTime_snd) isPolyTime_snd
  have hpc := isPolyTime_comp hrest isPolyTime_parseCircuit
  have h12 := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp hpc isPolyTime_fst) isPolyTime_fst)
    (isPolyTime_const 12)) isPolyTime_eqNat
  have hlen := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_listLength)
    (isPolyTime_comp hones isPolyTime_listLength)) isPolyTime_leNat
  have hwires := isPolyTime_comp (isPolyTime_pair hones isPolyTime_snd) isPolyTime_buildInputWires
  have hgs := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hpc isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
  have hout := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hpc isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
  have heval := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hwires hgs) hout) isPolyTime_evalCircuitTuple
  exact poly_and (poly_and (poly_and hpu1 hlen) h12) heval
end CircuitChecker
section PrefixSearchNP
def encQuery (exact : Bool) (q pref : List Bool) : List Bool :=
  exact :: delimit q ++ pref
def parseQueryStep (st : (ℕ × Bool) × (List Bool × List Bool)) (b : Bool) :
    (ℕ × Bool) × (List Bool × List Bool) :=
  let m := st.1.1
  let ex := st.1.2
  let q := st.2.1
  let pf := st.2.2
  if decide (m = 0) then ((1, b), ([], []))
  else if decide (m = 1) then
    if b then ((2, ex), (q, pf)) else ((3, ex), (q, pf))
  else if decide (m = 2) then ((1, ex), (q ++ [b], pf))
  else if decide (m = 3) then ((3, ex), (q, pf ++ [b]))
  else ((9, false), ([], []))
def parseQuery (u : List Bool) : (ℕ × Bool) × (List Bool × List Bool) :=
  u.foldl parseQueryStep ((0, false), ([], []))
lemma parseQuery_encQuery (exact : Bool) (q pref : List Bool) :
    parseQuery (encQuery exact q pref) = ((3, exact), (q, pref)) := by
  have hdel : ∀ (xs acc : List Bool),
      (delimit xs).foldl parseQueryStep ((1, exact), (acc, [])) = ((3, exact), (acc ++ xs, [])) := by
    intro xs; induction xs with
    | nil => intro acc; simp [delimit, parseQueryStep]
    | cons b xs ih =>
      intro acc
      simp only [delimit, List.foldl_cons, parseQueryStep]
      simpa [List.append_assoc] using ih (acc ++ [b])
  have hpf : ∀ (ys q0 acc : List Bool),
      ys.foldl parseQueryStep ((3, exact), (q0, acc)) = ((3, exact), (q0, acc ++ ys)) := by
    intro ys; induction ys with
    | nil => intro q0 acc; simp
    | cons b ys ih =>
      intro q0 acc
      simp only [List.foldl_cons, parseQueryStep]
      simpa [List.append_assoc] using ih q0 (acc ++ [b])
  simp only [parseQuery, encQuery, List.cons_append, List.foldl_cons, parseQueryStep,
    decide_true, ↓reduceIte, List.foldl_append, hdel, List.nil_append, hpf]
lemma parseQuery_sound (u : List Bool) (h3 : (parseQuery u).1.1 = 3) :
    u = encQuery (parseQuery u).1.2 (parseQuery u).2.1 (parseQuery u).2.2 := by
  let recQ (st : (ℕ × Bool) × (List Bool × List Bool)) : List Bool :=
    if st.1.1 = 0 then []
    else if st.1.1 = 1 then st.1.2 :: st.2.1.flatMap (fun b => [true, b])
    else if st.1.1 = 2 then st.1.2 :: st.2.1.flatMap (fun b => [true, b]) ++ [true]
    else st.1.2 :: delimit st.2.1 ++ st.2.2
  have hstep : ∀ (st : (ℕ × Bool) × (List Bool × List Bool)) (b : Bool),
      st.1.1 ≤ 3 → (st.1.1 ≤ 2 → st.2.2 = []) →
      (parseQueryStep st b).1.1 ≤ 3 ∧
      ((parseQueryStep st b).1.1 ≤ 2 → (parseQueryStep st b).2.2 = []) ∧
      recQ (parseQueryStep st b) = recQ st ++ [b] := by
    rintro ⟨⟨m, ex⟩, ⟨q, pf⟩⟩ b hm hpf
    dsimp only at hm hpf
    have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · have hst : parseQueryStep ((0, ex), (q, pf)) b = ((1, b), ([], [])) := rfl
      rw [hst]; simp [recQ]
    · have hpf0 : pf = [] := hpf (by decide); subst hpf0
      cases b
      · have hst : parseQueryStep ((1, ex), (q, [])) false = ((3, ex), (q, [])) := rfl
        rw [hst]; refine ⟨by dsimp only; omega, by intro h; dsimp only at h; omega, ?_⟩
        simp [recQ, delimit_eq_flatMap]
      · have hst : parseQueryStep ((1, ex), (q, [])) true = ((2, ex), (q, [])) := rfl
        rw [hst]; simp [recQ]
    · have hpf0 : pf = [] := hpf (by decide); subst hpf0
      have hst : parseQueryStep ((2, ex), (q, [])) b = ((1, ex), (q ++ [b], [])) := rfl
      rw [hst]; simp [recQ, List.flatMap_append, List.append_assoc]
    · have hst : parseQueryStep ((3, ex), (q, pf)) b = ((3, ex), (q, pf ++ [b])) := rfl
      rw [hst]; refine ⟨by dsimp only; omega, by intro h; dsimp only at h; omega, ?_⟩
      simp [recQ, List.append_assoc]
  have hgen : ∀ (xs : List Bool) (st : (ℕ × Bool) × (List Bool × List Bool)),
      st.1.1 ≤ 3 → (st.1.1 ≤ 2 → st.2.2 = []) →
      recQ (xs.foldl parseQueryStep st) = recQ st ++ xs := by
    intro xs; induction xs with
    | nil => intro st _ _; simp
    | cons b xs ih =>
      intro st hm hpf
      obtain ⟨hm', hpf', hr⟩ := hstep st b hm hpf
      simp only [List.foldl_cons, ih _ hm' hpf', hr, List.append_assoc]; rfl
  have h := hgen u ((0, false), ([], [])) (by decide) (fun _ => rfl)
  have hrec : recQ (parseQuery u) = encQuery (parseQuery u).1.2 (parseQuery u).2.1 (parseQuery u).2.2 := by
    unfold recQ encQuery; rw [h3]; simp
  rw [← hrec]; simpa [recQ, parseQuery] using h.symm
lemma isPolyTime_parseQuery : IsPolyTime parseQuery := by
  have hStep : IsPolyTime (fun p : (Bool × ((ℕ × Bool) × (List Bool × List Bool))) × Bool =>
      parseQueryStep p.1.2 p.2) := by
    have hst := isPolyTime_comp (isPolyTime_fst (α := Bool × ((ℕ × Bool) × (List Bool × List Bool))) (β := Bool))
      isPolyTime_snd
    have hm := isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_fst
    have hex := isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_snd
    have hq := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hpf := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have hb : IsPolyTime (fun p : (Bool × ((ℕ × Bool) × (List Bool × List Bool))) × Bool => p.2) :=
      isPolyTime_snd
    have mkEq (c : ℕ) := isPolyTime_comp (isPolyTime_pair hm (isPolyTime_const c)) isPolyTime_eqNat
    exact isPolyTime_ite (mkEq 0)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hb) (isPolyTime_const ([], [])))
      (isPolyTime_ite (mkEq 1)
        (isPolyTime_ite hb
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 2) hex) (isPolyTime_pair hq hpf))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 3) hex) (isPolyTime_pair hq hpf)))
        (isPolyTime_ite (mkEq 2)
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hex) (isPolyTime_pair (poly_snoc hq hb) hpf))
          (isPolyTime_ite (mkEq 3)
            (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 3) hex) (isPolyTime_pair hq (poly_snoc hpf hb)))
            (isPolyTime_const ((9, false), ([], []))))))
  have hlen : ∀ (xs : List Bool) (st : (ℕ × Bool) × (List Bool × List Bool)),
      st.1.1 ≤ 3 →
      (xs.foldl parseQueryStep st).1.1 ≤ 3 ∧
      (xs.foldl parseQueryStep st).2.1.length + (xs.foldl parseQueryStep st).2.2.length ≤
        st.2.1.length + st.2.2.length + xs.length := by
    intro xs; induction xs with
    | nil => intro st hm; simp [hm]
    | cons b xs ih =>
      intro st hm
      have h1 : (parseQueryStep st b).1.1 ≤ 3 ∧
          (parseQueryStep st b).2.1.length + (parseQueryStep st b).2.2.length ≤
            st.2.1.length + st.2.2.length + 1 := by
        rcases st with ⟨⟨m, ex⟩, ⟨q, pf⟩⟩
        dsimp only at hm
        have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · have hst : parseQueryStep ((0, ex), (q, pf)) b = ((1, b), ([], [])) := rfl
          rw [hst]; simp
        · cases b
          · have hst : parseQueryStep ((1, ex), (q, pf)) false = ((3, ex), (q, pf)) := rfl
            rw [hst]; simp
          · have hst : parseQueryStep ((1, ex), (q, pf)) true = ((2, ex), (q, pf)) := rfl
            rw [hst]; simp
        · have hst : parseQueryStep ((2, ex), (q, pf)) b = ((1, ex), (q ++ [b], pf)) := rfl
          rw [hst]; simp; omega
        · have hst : parseQueryStep ((3, ex), (q, pf)) b = ((3, ex), (q, pf ++ [b])) := rfl
          rw [hst]; simp; omega
      obtain ⟨r1, r2⟩ := ih (parseQueryStep st b) h1.1
      simp only [List.foldl_cons, List.length_cons] at r1 r2 ⊢
      exact ⟨r1, by omega⟩
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl parseQueryStep ((0, false), ([], []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0, false), ([], []))) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 60) ?_
    intro a done rem
    obtain ⟨hm, hl⟩ := hlen done ((0, false), ([], [])) (by decide)
    simp only [List.length_nil, add_zero, zero_add] at hl
    have hml : (bitEncode (done.foldl parseQueryStep ((0, false), ([], []))).1.1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    change (bitEncode (done.foldl parseQueryStep ((0, false), ([], [])))).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair_length, bitEncode_list_append_length, bitEncode_listBool_length, List.length_append]
    omega
  convert isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold using 1
  funext u; rfl
def langPref (alg : List Bool × List Bool → List Bool) : Language Bool :=
  {u | ∃ (exact : Bool) (q pref i : List Bool),
    u = encQuery exact q pref ∧ i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
    (if exact then alg (q, i) = pref else pref <+: alg (q, i))}
lemma langPref_mem_NP {alg : List Bool × List Bool → List Bool} (halg : PolyTimePairFun alg) :
    langPref alg ∈ NP := by
  let V : List Bool × List Bool → Bool := fun p =>
    let pq := parseQuery p.1
    let exact := pq.1.2
    let q := pq.2.1
    let pref := pq.2.2
    let a := alg (q, p.2)
    decide (pq.1.1 = 3) &&
      decide (p.2.length = sizeBound q) &&
      checkAnswer q a &&
      (if exact then decide (a = pref) else isPrefBool pref a)
  have hV_poly : IsPolyTime V := by
    have hu := isPolyTime_fst (α := List Bool) (β := List Bool)
    have hi := isPolyTime_snd (α := List Bool) (β := List Bool)
    have hpq := isPolyTime_comp hu isPolyTime_parseQuery
    have hm3 := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp (isPolyTime_comp hpq isPolyTime_fst) isPolyTime_fst)
      (isPolyTime_const 3)) isPolyTime_eqNat
    have hex := isPolyTime_comp (isPolyTime_comp hpq isPolyTime_fst) isPolyTime_snd
    have hq := isPolyTime_comp (isPolyTime_comp hpq isPolyTime_snd) isPolyTime_fst
    have hpref := isPolyTime_comp (isPolyTime_comp hpq isPolyTime_snd) isPolyTime_snd
    have hsb : IsPolyTime sizeBound := by
      convert isPolyTime_comp (isPolyTime_listTakeWhile (isPolyTime_id (α := Bool))) isPolyTime_listLength using 1
      funext q; unfold sizeBound; congr 2; funext b; cases b <;> rfl
    have hilen := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hi isPolyTime_listLength)
      (isPolyTime_comp hq hsb)) isPolyTime_eqNat
    have ha := isPolyTime_comp (isPolyTime_pair hq hi) (isPolyTime_of_polyTimePairFun halg)
    have hca := isPolyTime_comp (isPolyTime_pair hq ha) isPolyTime_checkAnswer
    have hmatch := isPolyTime_ite hex
      (isPolyTime_comp (isPolyTime_pair ha hpref) isPolyTime_eqBoolList)
      (isPolyTime_comp (isPolyTime_pair hpref ha) isPolyTime_isPrefBool)
    exact poly_and (poly_and (poly_and hm3 hilen) hca) hmatch
  refine ⟨V, Polynomial.X, verifier_of_isPolyTime hV_poly, fun u => ?_⟩
  constructor
  · rintro ⟨exact, q, pref, i, rfl, hilen, hans, hmatch⟩
    refine ⟨i, ?_, ?_⟩
    · simp only [Polynomial.eval_X, encQuery, List.length_cons, List.length_append, length_delimit]
      have hsb : sizeBound q ≤ q.length := List.Sublist.length_le (List.takeWhile_sublist _)
      omega
    · simp only [V, parseQuery_encQuery, decide_true, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, hilen, (checkAnswer_iff q (alg (q, i))).2 hans, true_and]
      cases exact
      · simpa [isPrefBool_iff] using hmatch
      · simpa using hmatch
  · rintro ⟨i, _, hV⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hV
    rcases hV with ⟨⟨⟨h3, hilen⟩, hca⟩, hmatch⟩
    refine ⟨(parseQuery u).1.2, (parseQuery u).2.1, (parseQuery u).2.2, i,
      parseQuery_sound u h3, hilen, (checkAnswer_iff _ _).1 hca, ?_⟩
    cases h : (parseQuery u).1.2 <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
    · exact (isPrefBool_iff _ _).1 hmatch
    · simpa using hmatch
lemma encQuery_mem_langPref (alg : List Bool × List Bool → List Bool)
    (exact : Bool) (q pref : List Bool) :
    encQuery exact q pref ∈ langPref alg ↔
      ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
        (if exact then alg (q, i) = pref else pref <+: alg (q, i)) := by
  constructor
  · rintro ⟨exact', q', pref', i, heq, hilen, hans, hmatch⟩
    have hp := congrArg parseQuery heq
    rw [parseQuery_encQuery, parseQuery_encQuery] at hp
    have h1 : exact = exact' := by simpa using congrArg (fun p => p.1.2) hp
    have h2 : q = q' := by simpa using congrArg (fun p => p.2.1) hp
    have h3 : pref = pref' := by simpa using congrArg (fun p => p.2.2) hp
    subst h1; subst h2; subst h3
    exact ⟨i, hilen, hans, hmatch⟩
  · rintro ⟨i, hilen, hans, hmatch⟩
    exact ⟨exact, q, pref, i, rfl, hilen, hans, hmatch⟩
open Classical in
noncomputable def lexMinAns (alg : List Bool × List Bool → List Bool)
    (q pref : List Bool) : ℕ → List Bool
  | 0 => pref
  | fuel + 1 =>
    if ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧ alg (q, i) = pref then
      pref
    else if ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
        (pref ++ [false]) <+: alg (q, i) then
      lexMinAns alg q (pref ++ [false]) fuel
    else
      lexMinAns alg q (pref ++ [true]) fuel
open Classical in
noncomputable def detSiteResp (alg : List Bool × List Bool → List Bool) :
    ℕ → List Bool → Option (List Bool) :=
  fun _ q =>
    if ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) then
      some (lexMinAns alg q [] (sizeBound q))
    else none
lemma answer_length_le_sizeBound {q a : List Bool} (h : IsAnswer q a) :
    a.length ≤ sizeBound q := by
  rcases h with ⟨N, C, rfl, hlen, _⟩
  have hsb : sizeBound (encQuestion N C) = N := by
    unfold sizeBound encQuestion
    have htw : (List.replicate N true ++ false :: encCircuit C).takeWhile (· = true) =
        List.replicate N true := by
      induction N with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    rw [htw, List.length_replicate]
  omega
lemma lexMinAns_spec (alg : List Bool × List Bool → List Bool) (q : List Bool) :
    ∀ (fuel : ℕ) (pref : List Bool),
      (∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧ pref <+: alg (q, i)) →
      sizeBound q - pref.length ≤ fuel →
      ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
        alg (q, i) = lexMinAns alg q pref fuel := by
  intro fuel; induction fuel with
  | zero =>
    intro pref ⟨i, hilen, hans, hpref⟩ hfuel
    have hle := answer_length_le_sizeBound hans
    rcases hpref with ⟨t, ht⟩
    have ht0 : t = [] := by
      have : pref.length + t.length = (alg (q, i)).length := by rw [← ht, List.length_append]
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst ht0; rw [List.append_nil] at ht
    exact ⟨i, hilen, hans, by simp [lexMinAns, ht]⟩
  | succ fuel ih =>
    intro pref hEx hfuel
    unfold lexMinAns
    split_ifs with hExact hExtF
    · exact hExact
    · exact ih (pref ++ [false]) hExtF (by simp; omega)
    · rcases hEx with ⟨i, hilen, hans, ⟨t, ht⟩⟩
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        exact absurd ⟨i, hilen, hans, ht.symm⟩ hExact
      | cons b t' =>
        cases b with
        | false =>
          have : (pref ++ [false]) <+: alg (q, i) := ⟨t', by simpa [List.append_assoc] using ht⟩
          exact absurd ⟨i, hilen, hans, this⟩ hExtF
        | true =>
          have hExtT : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
              (pref ++ [true]) <+: alg (q, i) :=
            ⟨i, hilen, hans, ⟨t', by simpa [List.append_assoc] using ht⟩⟩
          exact ih (pref ++ [true]) hExtT (by simp; omega)
lemma detSiteResp_mem (alg : List Bool × List Bool → List Bool) (k : ℕ) (q : List Bool) :
    detSiteResp alg k q ∈ massivelyParallelSite alg q := by
  unfold detSiteResp massivelyParallelSite
  split_ifs with hEx
  · left
    have hEx' : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
        [] <+: alg (q, i) := by
      rcases hEx with ⟨i, hi, ha⟩; exact ⟨i, hi, ha, List.nil_prefix⟩
    obtain ⟨i, hilen, hans, heq⟩ := lexMinAns_spec alg q (sizeBound q) [] hEx' (by simp)
    exact ⟨lexMinAns alg q [] (sizeBound q), rfl, heq ▸ hans, i, hilen, heq⟩
  · right
    refine ⟨rfl, fun i hilen hans => hEx ⟨i, hilen, hans⟩⟩
lemma stepAux_sum_stk_length_le {K : Type*} [Fintype K] [DecidableEq K]
    {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (∑ k : K, ((TM2.stepAux q v S).stk k).length) ≤
      (∑ k : K, (S k).length) + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have hsum : (∑ k : K, (Function.update S k' (f v :: S k') k).length) =
        (∑ k : K, (S k).length) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k'),
        ← Finset.add_sum_erase _ (fun k => (S k).length) (Finset.mem_univ k')]
      simp only [Function.update_self, List.length_cons]
      have hrest : (∑ k ∈ Finset.univ.erase k', (Function.update S k' (f v :: S k') k).length) =
          ∑ k ∈ Finset.univ.erase k', (S k).length := by
        apply Finset.sum_congr rfl
        intro k hk; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; omega
    omega
  | peek _ _ _ ih => simpa [TM2.stepAux, stmtPushes] using ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have hsum : (∑ k : K, (Function.update S k' (S k').tail k).length) ≤
        ∑ k : K, (S k).length := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self]; cases S k <;> simp
      · simp [Function.update_of_ne hk]
    omega
  | load _ _ ih => simpa [TM2.stepAux, stmtPushes] using ih _ S
  | branch p _ _ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]; have := ih₂ v S; omega
    · simp only [Bool.cond_true]; have := ih₁ v S; omega
  | goto _ => simp [TM2.stepAux, stmtPushes]
  | halt => simp [TM2.stepAux, stmtPushes]
lemma oracle_step_sum_stk_length_le (M : OracleTM2)
    (R : ℕ → List Bool → Option (List Bool))
    (hR : ∀ k q a, R k q = some a → a.length ≤ q.length) :
    ∀ (steps : ℕ) (c c' : M.Cfg),
      (flip Option.bind (M.step R))^[steps] (some c) = some c' →
      (∑ k : M.tm.K, (c'.1.stk k).length) ≤
        (∑ k : M.tm.K, (c.1.stk k).length) + steps * maxPushes M.tm := by
  intro steps; induction steps with
  | zero =>
    intro c c' h
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at h ⊢
    rw [h]
  | succ steps ih =>
    intro ⟨c1, k1⟩ c' h
    rw [Function.iterate_succ_apply, opt_flip_bind_some] at h
    by_cases hask : c1.l = some M.ask
    · let q := (c1.stk M.kq).reverse.map M.queryBit
      let S := Function.update c1.stk M.kq []
      have hqlen : q.length = (c1.stk M.kq).length := by simp [q]
      have hSsum : (∑ k : M.tm.K, (S k).length) + (c1.stk M.kq).length =
          ∑ k : M.tm.K, (c1.stk k).length := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.kq),
          ← Finset.add_sum_erase _ (fun k => (c1.stk k).length) (Finset.mem_univ M.kq)]
        have hrest : (∑ k ∈ Finset.univ.erase M.kq, (S k).length) =
            ∑ k ∈ Finset.univ.erase M.kq, (c1.stk k).length := by
          apply Finset.sum_congr rfl
          intro k hk; simp [S, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        simp [S, hrest]; omega
      cases hRval : R k1 q with
      | none =>
        have hstep : M.step R (c1, k1) = some ({ l := some M.no, var := c1.var, stk := S }, k1 + 1) := by
          unfold OracleTM2.step; dsimp only; simp only [hask, ↓reduceIte, q, S, hRval]
        rw [hstep] at h
        have hih := ih _ c' h
        dsimp only at hih ⊢
        rw [Nat.succ_mul]; omega
      | some a =>
        have hstep : M.step R (c1, k1) =
            some ({ l := some M.yes, var := c1.var, stk := Function.update S M.ka (a.map M.ansSym ++ S M.ka) }, k1 + 1) := by
          unfold OracleTM2.step; dsimp only; simp only [hask, ↓reduceIte, q, S, hRval]
        rw [hstep] at h
        have halen : a.length ≤ (c1.stk M.kq).length := hqlen ▸ hR k1 q a hRval
        have hih := ih _ c' h
        dsimp only at hih ⊢
        have hAsum : (∑ k : M.tm.K, (Function.update S M.ka (a.map M.ansSym ++ S M.ka) k).length) =
            (∑ k : M.tm.K, (S k).length) + a.length := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.ka),
            ← Finset.add_sum_erase _ (fun k => (S k).length) (Finset.mem_univ M.ka)]
          have hrest : (∑ k ∈ Finset.univ.erase M.ka,
              (Function.update S M.ka (a.map M.ansSym ++ S M.ka) k).length) =
              ∑ k ∈ Finset.univ.erase M.ka, (S k).length := by
            apply Finset.sum_congr rfl
            intro k hk; simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          simp [hrest]; omega
        rw [Nat.succ_mul]; omega
    · rcases c1 with ⟨l1, v1, S1⟩
      cases l1 with
      | none =>
        have hstep : M.step R (⟨none, v1, S1⟩, k1) = none := by
          unfold OracleTM2.step; dsimp only; simp only [hask, ↓reduceIte]; rfl
        rw [hstep, opt_iterate_bind_none] at h; cases h
      | some l =>
        have hstep : M.step R (⟨some l, v1, S1⟩, k1) = some (TM2.stepAux (M.tm.m l) v1 S1, k1) := by
          unfold OracleTM2.step; dsimp only; simp only [hask, ↓reduceIte]; rfl
        rw [hstep] at h
        have hih := ih _ c' h
        have hst := stepAux_sum_stk_length_le (M.tm.m l) v1 S1
        have hle : stmtPushes (M.tm.m l) ≤ maxPushes M.tm :=
          Finset.le_sup (f := fun l : M.tm.Λ => stmtPushes (M.tm.m l)) (Finset.mem_univ l)
        dsimp only at hih ⊢
        rw [Nat.succ_mul]; omega
section PrefixSearchTM
private structure PrefSim (M : OracleTM2) where
  hfin : ∀ k, Finite (M.tm.Γ k)
private abbrev PrefSim.K' {M : OracleTM2} (_ : PrefSim M) : Type := M.tm.K ⊕ Fin 5
private abbrev PrefSim.Γ' {M : OracleTM2} (_ : PrefSim M) : M.tm.K ⊕ Fin 5 → Type
  | .inl k => M.tm.Γ k
  | .inr _ => Bool
private abbrev PrefSim.Λ' {M : OracleTM2} (_ : PrefSim M) : Type := M.tm.Λ ⊕ Fin 14
private abbrev PrefSim.σ' {M : OracleTM2} (_ : PrefSim M) : Type := M.tm.σ × Fin 3 × Option Bool
private def PrefSim.liftStmt {M : OracleTM2} (P : PrefSim M) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt P.Γ' P.Λ' P.σ'
  | .push k f q => .push (.inl k) (fun v => f v.1) (P.liftStmt q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (P.liftStmt q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (P.liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (P.liftStmt q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (P.liftStmt q₁) (P.liftStmt q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt
open Classical in
private noncomputable def PrefSim.stmt {M : OracleTM2} (P : PrefSim M) :
    P.Λ' → TM2.Stmt P.Γ' P.Λ' P.σ'
  | .inl l =>
    if l = M.ask then .goto (fun _ => .inr 0)
    else P.liftStmt (M.tm.m l)
  | .inr 0 =>
    .pop (.inl M.kq) (fun v o => (v.1, 0, o.map M.queryBit))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr 0) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 0)))
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 1)))
  | .inr 1 =>
    .push (.inr 3) (fun v => decide (v.2.1 = 1))
      (.goto fun _ => .inr 2)
  | .inr 2 =>
    .pop (.inr 0) (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr 3) (fun _ => true)
          (.push (.inr 3) (fun v => v.2.2.getD false)
            (.push (.inr 2) (fun v => v.2.2.getD false)
              (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 2)))))
        (.push (.inr 3) (fun _ => false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 3))))
  | .inr 3 =>
    .pop (.inr 2) (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr 0) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 3)))
        (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 4)))
  | .inr 4 =>
    .pop (.inr 1) (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr 2) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 4)))
        (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 5)))
  | .inr 5 =>
    .pop (.inr 2) (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr 3) (fun v => v.2.2.getD false)
          (.push (.inr 1) (fun v => v.2.2.getD false)
            (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 5))))
        (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr 6)))
  | .inr 6 =>
    .branch (fun v => decide (v.2.1 = 2))
      (.push (.inr 3) (fun _ => false) (.goto fun _ => .inr 7))
      (.goto fun _ => .inr 7)
  | .inr 7 => .halt
  | .inr 8 =>
    .branch (fun v => decide (v.2.1 = 0))
      (.load (fun v => (v.1, 1, none)) (.goto fun _ => .inr 1))
      (.branch (fun v => decide (v.2.1 = 1))
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 10))
        (.push (.inr 1) (fun _ => false)
          (.load (fun v => (v.1, 1, none)) (.goto fun _ => .inr 1))))
  | .inr 9 =>
    .branch (fun v => decide (v.2.1 = 0))
      (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 12))
      (.branch (fun v => decide (v.2.1 = 1))
        (.load (fun v => (v.1, 2, none)) (.goto fun _ => .inr 1))
        (.push (.inr 1) (fun _ => true)
          (.load (fun v => (v.1, 1, none)) (.goto fun _ => .inr 1))))
  | .inr 10 =>
    .pop (.inr 0) (fun v o => (v.1, 0, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 10))
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 11)))
  | .inr 11 =>
    .pop (.inr 1) (fun v o => (v.1, 0, o))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inl M.ka) (fun v => M.ansSym (v.2.2.getD false))
          (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 11)))
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inl M.yes)))
  | .inr 12 =>
    .pop (.inr 0) (fun v o => (v.1, 0, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr 12))
        (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inl M.no)))
  | .inr 13 => .halt
private noncomputable abbrev PrefSim.tm' {M : OracleTM2} (P : PrefSim M) : FinTM2 where
  K := P.K'
  k₀ := .inl M.tm.k₀
  k₁ := .inl M.tm.k₁
  Γ := P.Γ'
  Λ := P.Λ'
  main := .inl M.tm.main
  σ := P.σ'
  initialState := (M.tm.initialState, 0, none)
  kFin := inferInstance
  kDecidableEq := inferInstance
  ΛFin := inferInstance
  σFin := inferInstance
  Γk₀Fin := M.tm.Γk₀Fin
  m := P.stmt
private noncomputable abbrev PrefSim.M' {M : OracleTM2} (P : PrefSim M) : OracleTM2 where
  tm := P.tm'
  inSym := M.inSym
  outBit := M.outBit
  kq := .inr 3
  queryBit := id
  ka := .inr 4
  ansSym := id
  ask := .inr 7
  yes := .inr 8
  no := .inr 9
private def PrefSim.mkS {M : OracleTM2} (P : PrefSim M)
    (SM : ∀ k : M.tm.K, List (M.tm.Γ k)) (s0 s1 s2 s3 s4 : List Bool) :
    ∀ k : P.K', List (P.Γ' k)
  | .inl k => SM k
  | .inr 0 => s0
  | .inr 1 => s1
  | .inr 2 => s2
  | .inr 3 => s3
  | .inr 4 => s4
private lemma prefSim_stepAux_lift {M : OracleTM2} (P : PrefSim M)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (P.liftStmt q) (v, 0, none) (P.mkS SM [] [] [] [] []) =
      let r := TM2.stepAux q v SM
      ⟨r.l.map Sum.inl, (r.var, 0, none), P.mkS r.stk [] [] [] [] []⟩ := by
  induction q generalizing v SM with
  | push k f q ih =>
    simp only [PrefSim.liftStmt, TM2.stepAux]
    have hupd : Function.update (P.mkS SM [] [] [] [] []) (.inl k)
        (f v :: P.mkS SM [] [] [] [] [] (.inl k)) =
        P.mkS (Function.update SM k (f v :: SM k)) [] [] [] [] [] := by
      funext x; rcases x with k' | j
      · by_cases h : k' = k
        · subst h; simp [PrefSim.mkS]
        · simp [PrefSim.mkS, h]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [hupd]; exact ih v _
  | peek _ _ _ ih => simp only [PrefSim.liftStmt, TM2.stepAux, PrefSim.mkS]; exact ih _ SM
  | pop k f q ih =>
    simp only [PrefSim.liftStmt, TM2.stepAux]
    have hupd : Function.update (P.mkS SM [] [] [] [] []) (.inl k)
        (P.mkS SM [] [] [] [] [] (.inl k)).tail =
        P.mkS (Function.update SM k (SM k).tail) [] [] [] [] [] := by
      funext x; rcases x with k' | j
      · by_cases h : k' = k
        · subst h; simp [PrefSim.mkS]
        · simp [PrefSim.mkS, h]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PrefSim.liftStmt, TM2.stepAux]; exact ih _ SM
  | branch p _ _ ih₁ ih₂ =>
    simp only [PrefSim.liftStmt, TM2.stepAux]
    cases p v
    · simp only [Bool.cond_false]; exact ih₂ v SM
    · simp only [Bool.cond_true]; exact ih₁ v SM
  | goto _ => rfl
  | halt => rfl
private lemma prefSim_step_nonAsk {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool))
    (l : M.tm.Λ) (hl : l ≠ M.ask) (v : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) (cnt : ℕ) :
    P.M'.step R' (⟨some (.inl l), (v, 0, none), P.mkS SM [] [] [] [] []⟩, cnt) =
      let r := TM2.stepAux (M.tm.m l) v SM
      some (⟨r.l.map Sum.inl, (r.var, 0, none), P.mkS r.stk [] [] [] [] []⟩, cnt) := by
  unfold OracleTM2.step; dsimp only
  have hne : (some (.inl l) : Option P.Λ') ≠ some P.M'.ask := by intro h; cases h
  simp only [hne, ↓reduceIte]
  change (some (TM2.stepAux (P.stmt (.inl l)) (v, 0, none) (P.mkS SM [] [] [] [] []))).map _ = _
  simp only [PrefSim.stmt, if_neg hl, prefSim_stepAux_lift, Option.map_some]
private lemma prefSim_nonAsk_step {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool))
    (j : Fin 14) (hj : j ≠ 7) (v : P.σ') (S : ∀ k, List (P.Γ' k)) (cnt : ℕ) :
    P.M'.step R' (⟨some (.inr j), v, S⟩, cnt) =
      some (TM2.stepAux (P.stmt (.inr j)) v S, cnt) := by
  unfold OracleTM2.step; dsimp only
  have hne : (some (.inr j) : Option P.Λ') ≠ some P.M'.ask := by
    intro h; exact hj (Sum.inr.inj (Option.some.inj h))
  simp only [hne, ↓reduceIte]; rfl
private lemma prefSim_saveQ {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (cnt : ℕ) :
    ∀ (qs : List (M.tm.Γ M.kq)) (SM : ∀ k, List (M.tm.Γ k)) (acc : List Bool),
      SM M.kq = qs →
      (flip Option.bind (P.M'.step R'))^[qs.length + 1]
        (some (⟨some (.inr 0), (v, 0, none), P.mkS SM acc [] [] [] []⟩, cnt)) =
      some (⟨some (.inr 1), (v, 0, none),
        P.mkS (Function.update SM M.kq []) (qs.reverse.map M.queryBit ++ acc) [] [] [] []⟩, cnt) := by
  intro qs; induction qs with
  | nil =>
    intro SM acc hq
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 0 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, hq, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.map_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | j
    · by_cases hk : km = M.kq
      · subst hk; simp [PrefSim.mkS, hq]
      · simp [PrefSim.mkS, hk]
    · fin_cases j <;> simp [PrefSim.mkS]
  | cons x qs ih =>
    intro SM acc hq
    let SM1 := Function.update SM M.kq qs
    have hs : P.M'.step R' (⟨some (.inr 0), (v, 0, none), P.mkS SM acc [] [] [] []⟩, cnt) =
        some (⟨some (.inr 0), (v, 0, none), P.mkS SM1 (M.queryBit x :: acc) [] [] [] []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 0 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, hq, List.head?_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons]
      congr 1; congr 1; funext k; rcases k with km | j
      · by_cases hk : km = M.kq
        · subst hk; simp [PrefSim.mkS, SM1]
        · simp [PrefSim.mkS, SM1, hk]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    have hrec := ih SM1 (M.queryBit x :: acc) (by simp [SM1])
    have hupd : Function.update SM1 M.kq [] = Function.update SM M.kq [] := by
      simp [SM1]
    simpa [hupd, List.reverse_cons, List.map_append, List.append_assoc] using hrec
private lemma prefSim_buildDelQ {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (m : Fin 3)
    (SM : ∀ k, List (M.tm.Γ k)) (sP : List Bool) (cnt : ℕ) :
    ∀ (qs sTmp sKq : List Bool),
      (flip Option.bind (P.M'.step R'))^[qs.length + 1]
        (some (⟨some (.inr 2), (v, m, none), P.mkS SM qs sP sTmp sKq []⟩, cnt)) =
      some (⟨some (.inr 3), (v, m, none),
        P.mkS SM [] sP (qs.reverse ++ sTmp) ((delimit qs).reverse ++ sKq) []⟩, cnt) := by
  intro qs; induction qs with
  | nil =>
    intro sTmp sKq
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 2 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, delimit, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | j
    · simp [PrefSim.mkS]
    · fin_cases j <;> simp [PrefSim.mkS]
  | cons b qs ih =>
    intro sTmp sKq
    have hs : P.M'.step R' (⟨some (.inr 2), (v, m, none), P.mkS SM (b :: qs) sP sTmp sKq []⟩, cnt) =
        some (⟨some (.inr 2), (v, m, none), P.mkS SM qs sP (b :: sTmp) (b :: true :: sKq) []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 2 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | j
      · simp [PrefSim.mkS]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    simpa [delimit, List.reverse_cons, List.append_assoc] using ih (b :: sTmp) (b :: true :: sKq)
private lemma prefSim_restoreQ {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (m : Fin 3)
    (SM : ∀ k, List (M.tm.Γ k)) (sP sKq : List Bool) (cnt : ℕ) :
    ∀ (ts sQ : List Bool),
      (flip Option.bind (P.M'.step R'))^[ts.length + 1]
        (some (⟨some (.inr 3), (v, m, none), P.mkS SM sQ sP ts sKq []⟩, cnt)) =
      some (⟨some (.inr 4), (v, m, none), P.mkS SM (ts.reverse ++ sQ) sP [] sKq []⟩, cnt) := by
  intro ts; induction ts with
  | nil =>
    intro sQ
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 3 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | j
    · simp [PrefSim.mkS]
    · fin_cases j <;> simp [PrefSim.mkS]
  | cons b ts ih =>
    intro sQ
    have hs : P.M'.step R' (⟨some (.inr 3), (v, m, none), P.mkS SM sQ sP (b :: ts) sKq []⟩, cnt) =
        some (⟨some (.inr 3), (v, m, none), P.mkS SM (b :: sQ) sP ts sKq []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 3 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | j
      · simp [PrefSim.mkS]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: sQ)
private lemma prefSim_revP {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (m : Fin 3)
    (SM : ∀ k, List (M.tm.Γ k)) (sQ sKq : List Bool) (cnt : ℕ) :
    ∀ (ps sTmp : List Bool),
      (flip Option.bind (P.M'.step R'))^[ps.length + 1]
        (some (⟨some (.inr 4), (v, m, none), P.mkS SM sQ ps sTmp sKq []⟩, cnt)) =
      some (⟨some (.inr 5), (v, m, none), P.mkS SM sQ [] (ps.reverse ++ sTmp) sKq []⟩, cnt) := by
  intro ps; induction ps with
  | nil =>
    intro sTmp
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 4 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | j
    · simp [PrefSim.mkS]
    · fin_cases j <;> simp [PrefSim.mkS]
  | cons b ps ih =>
    intro sTmp
    have hs : P.M'.step R' (⟨some (.inr 4), (v, m, none), P.mkS SM sQ (b :: ps) sTmp sKq []⟩, cnt) =
        some (⟨some (.inr 4), (v, m, none), P.mkS SM sQ ps (b :: sTmp) sKq []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 4 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | j
      · simp [PrefSim.mkS]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: sTmp)
private lemma prefSim_buildP {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (m : Fin 3)
    (SM : ∀ k, List (M.tm.Γ k)) (sQ : List Bool) (cnt : ℕ) :
    ∀ (ts sP sKq : List Bool),
      (flip Option.bind (P.M'.step R'))^[ts.length + 1]
        (some (⟨some (.inr 5), (v, m, none), P.mkS SM sQ sP ts sKq []⟩, cnt)) =
      some (⟨some (.inr 6), (v, m, none),
        P.mkS SM sQ (ts.reverse ++ sP) [] (ts.reverse ++ sKq) []⟩, cnt) := by
  intro ts; induction ts with
  | nil =>
    intro sP sKq
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 5 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | j
    · simp [PrefSim.mkS]
    · fin_cases j <;> simp [PrefSim.mkS]
  | cons b ts ih =>
    intro sP sKq
    have hs : P.M'.step R' (⟨some (.inr 5), (v, m, none), P.mkS SM sQ sP (b :: ts) sKq []⟩, cnt) =
        some (⟨some (.inr 5), (v, m, none), P.mkS SM sQ (b :: sP) ts (b :: sKq) []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 5 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | j
      · simp [PrefSim.mkS]
      · fin_cases j <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: sP) (b :: sKq)
private lemma prefSim_drainQ {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ)
    (SM : ∀ k, List (M.tm.Γ k)) (sP : List Bool) (cnt : ℕ)
    (j : Fin 14) (nextL : P.Λ')
    (hj : j ≠ 7)
    (hstmt : P.stmt (.inr j) =
      .pop (.inr 0) (fun v o => (v.1, 0, o))
        (.branch (fun v => v.2.2.isSome)
          (.load (fun v => (v.1, 0, none)) (.goto fun _ => .inr j))
          (.load (fun v => (v.1, 0, none)) (.goto fun _ => nextL)))) :
    ∀ (qs : List Bool),
      (flip Option.bind (P.M'.step R'))^[qs.length + 1]
        (some (⟨some (.inr j), (v, 0, none), P.mkS SM qs sP [] [] []⟩, cnt)) =
      some (⟨some nextL, (v, 0, none), P.mkS SM [] sP [] [] []⟩, cnt) := by
  intro qs; induction qs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some, prefSim_nonAsk_step P R' j hj]
    congr 1; simp only [hstmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | i
    · simp [PrefSim.mkS]
    · fin_cases i <;> simp [PrefSim.mkS]
  | cons b qs ih =>
    have hs : P.M'.step R' (⟨some (.inr j), (v, 0, none), P.mkS SM (b :: qs) sP [] [] []⟩, cnt) =
        some (⟨some (.inr j), (v, 0, none), P.mkS SM qs sP [] [] []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' j hj]
      congr 1; simp only [hstmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | i
      · simp [PrefSim.mkS]
      · fin_cases i <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    exact ih
private lemma prefSim_writeAns {M : OracleTM2} (P : PrefSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (v : M.tm.σ) (cnt : ℕ) :
    ∀ (ps : List Bool) (SM : ∀ k, List (M.tm.Γ k)),
      (flip Option.bind (P.M'.step R'))^[ps.length + 1]
        (some (⟨some (.inr 11), (v, 0, none), P.mkS SM [] ps [] [] []⟩, cnt)) =
      some (⟨some (.inl M.yes), (v, 0, none),
        P.mkS (Function.update SM M.ka (ps.reverse.map M.ansSym ++ SM M.ka)) [] [] [] [] []⟩, cnt) := by
  intro ps; induction ps with
  | nil =>
    intro SM
    rw [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some,
      prefSim_nonAsk_step P R' 11 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | i
    · by_cases hk : km = M.ka
      · subst hk; simp [PrefSim.mkS]
      · simp [PrefSim.mkS, hk]
    · fin_cases i <;> simp [PrefSim.mkS]
  | cons b ps ih =>
    intro SM
    let SM1 := Function.update SM M.ka (M.ansSym b :: SM M.ka)
    have hs : P.M'.step R' (⟨some (.inr 11), (v, 0, none), P.mkS SM [] (b :: ps) [] [] []⟩, cnt) =
        some (⟨some (.inr 11), (v, 0, none), P.mkS SM1 [] ps [] [] []⟩, cnt) := by
      rw [prefSim_nonAsk_step P R' 11 (by decide)]
      congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
      congr 1; congr 1; funext k; rcases k with km | i
      · by_cases hk : km = M.ka
        · subst hk; simp [PrefSim.mkS, SM1]
        · simp [PrefSim.mkS, SM1, hk]
      · fin_cases i <;> simp [PrefSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some, hs]
    have hrec := ih SM1
    have hupd : Function.update SM1 M.ka (ps.reverse.map M.ansSym ++ SM1 M.ka) =
        Function.update SM M.ka ((b :: ps).reverse.map M.ansSym ++ SM M.ka) := by
      simp [SM1, List.reverse_cons, List.map_append, List.append_assoc]
    rw [hupd] at hrec; exact hrec
open Classical in
private lemma prefSim_oneQuery {M : OracleTM2} (P : PrefSim M)
    (alg : List Bool × List Bool → List Bool)
    (R' : ℕ → List Bool → Option (List Bool))
    (hR' : ∀ k u, R' k u ∈ boolOracle (langPref alg) u)
    (v : M.tm.σ) (m : Fin 3) (SM : ∀ k, List (M.tm.Γ k))
    (q pref : List Bool) (cnt : ℕ) :
    (flip Option.bind (P.M'.step R'))^[2 * q.length + 2 * pref.length + 7]
      (some (⟨some (.inr 1), (v, m, none), P.mkS SM q pref.reverse [] [] []⟩, cnt)) =
    some (⟨some (if encQuery (decide (m = 1)) q (if m = 2 then pref ++ [false] else pref) ∈ langPref alg
      then .inr 8 else .inr 9), (v, m, none),
      P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) := by
  let u := encQuery (decide (m = 1)) q (if m = 2 then pref ++ [false] else pref)
  change (flip Option.bind (P.M'.step R'))^[2 * q.length + 2 * pref.length + 7]
      (some (⟨some (.inr 1), (v, m, none), P.mkS SM q pref.reverse [] [] []⟩, cnt)) =
    some (⟨some (if u ∈ langPref alg then .inr 8 else .inr 9), (v, m, none),
      P.mkS SM q pref.reverse [] [] []⟩, cnt + 1)
  have h1 : P.M'.step R' (⟨some (.inr 1), (v, m, none), P.mkS SM q pref.reverse [] [] []⟩, cnt) =
      some (⟨some (.inr 2), (v, m, none), P.mkS SM q pref.reverse [] [decide (m = 1)] []⟩, cnt) := by
    rw [prefSim_nonAsk_step P R' 1 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.head?_nil, List.head?_cons, Option.isSome_none, Option.isSome_some, Bool.cond_false, Bool.cond_true, Option.getD_some, List.tail_nil, List.tail_cons, List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext k; rcases k with km | i
    · simp [PrefSim.mkS]
    · fin_cases i <;> simp [PrefSim.mkS]
  let e1 : EvalsTo (P.M'.step R') _ _ := evalsTo_one h1
  let e2 : EvalsTo (P.M'.step R') _ _ := evalsTo_of_opt (by
    simpa only [List.append_nil] using prefSim_buildDelQ P R' v m SM pref.reverse cnt q [] [decide (m = 1)])
  let e3 : EvalsTo (P.M'.step R') _ _ := evalsTo_of_opt (by
    simpa only [List.reverse_reverse, List.append_nil] using
      prefSim_restoreQ P R' v m SM pref.reverse ((delimit q).reverse ++ [decide (m = 1)]) cnt q.reverse [])
  let e4 : EvalsTo (P.M'.step R') _ _ := evalsTo_of_opt (by
    simpa only [List.reverse_reverse, List.append_nil] using
      prefSim_revP P R' v m SM q ((delimit q).reverse ++ [decide (m = 1)]) cnt pref.reverse [])
  let e5 : EvalsTo (P.M'.step R') _ _ := evalsTo_of_opt (by
    simpa only [List.append_nil] using
      prefSim_buildP P R' v m SM q cnt pref [] ((delimit q).reverse ++ [decide (m = 1)]))
  let sKq6 := (if m = 2 then [false] else []) ++ pref.reverse ++ ((delimit q).reverse ++ [decide (m = 1)])
  have h6 : P.M'.step R' (⟨some (.inr 6), (v, m, none),
      P.mkS SM q pref.reverse [] (pref.reverse ++ ((delimit q).reverse ++ [decide (m = 1)])) []⟩, cnt) =
      some (⟨some (.inr 7), (v, m, none), P.mkS SM q pref.reverse [] sKq6 []⟩, cnt) := by
    rw [prefSim_nonAsk_step P R' 6 (by decide)]
    congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, sKq6]
    by_cases hm2 : m = 2
    · simp only [hm2, decide_true, Bool.cond_true, ↓reduceIte, List.singleton_append]
      congr 1; congr 1; funext k; rcases k with km | i
      · simp [PrefSim.mkS]
      · fin_cases i <;> simp [PrefSim.mkS]
    · simp only [hm2, decide_false, Bool.cond_false, ↓reduceIte, List.nil_append]
  let e6 : EvalsTo (P.M'.step R') _ _ := evalsTo_one h6
  have hsKq_rev : sKq6.reverse = u := by
    simp only [sKq6, u, encQuery]
    by_cases hm2 : m = 2 <;> simp [hm2, List.reverse_append, List.append_assoc]
  have hR'val : R' cnt u = if u ∈ langPref alg then some [] else none := by
    have := hR' cnt u; simpa [boolOracle] using this
  have h7 : P.M'.step R' (⟨some (.inr 7), (v, m, none), P.mkS SM q pref.reverse [] sKq6 []⟩, cnt) =
      some (⟨some (if u ∈ langPref alg then .inr 8 else .inr 9), (v, m, none),
        P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) := by
    unfold OracleTM2.step; dsimp only
    simp only [PrefSim.M', ↓reduceIte, PrefSim.mkS, List.map_id, hsKq_rev, hR'val]
    by_cases hmem : u ∈ langPref alg
    · simp only [hmem, ↓reduceIte, List.map_nil, List.nil_append]
      congr 1; congr 1; congr 1; funext k; rcases k with km | i
      · simp [PrefSim.mkS]
      · fin_cases i <;> simp [PrefSim.mkS]
    · simp only [hmem, ↓reduceIte]
      congr 1; congr 1; congr 1; funext k; rcases k with km | i
      · simp [PrefSim.mkS]
      · fin_cases i <;> simp [PrefSim.mkS]
  let e7 : EvalsTo (P.M'.step R') _ _ := evalsTo_one h7
  let eAll := EvalsTo.trans (P.M'.step R') _ _ _
    (EvalsTo.trans (P.M'.step R') _ _ _ (EvalsTo.trans (P.M'.step R') _ _ _ e1 e2)
      (EvalsTo.trans (P.M'.step R') _ _ _ e3 e4))
    (EvalsTo.trans (P.M'.step R') _ _ _ (EvalsTo.trans (P.M'.step R') _ _ _ e5 e6) e7)
  have hsteps : eAll.steps = 2 * q.length + 2 * pref.length + 7 := by
    dsimp only [eAll, e1, e2, e3, e4, e5, e6, e7, EvalsTo.trans, evalsTo_one, evalsTo_of_opt]
    simp only [List.length_reverse]; omega
  rw [← hsteps]; exact eAll.evals_in_steps
private lemma prefSim_searchLoop {M : OracleTM2} (P : PrefSim M)
    (alg : List Bool × List Bool → List Bool)
    (R' : ℕ → List Bool → Option (List Bool))
    (hR' : ∀ k u, R' k u ∈ boolOracle (langPref alg) u)
    (v : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) (q : List Bool) :
    ∀ (fuel : ℕ) (pref : List Bool) (cnt : ℕ),
      (∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧ pref <+: alg (q, i)) →
      sizeBound q - pref.length ≤ fuel →
      ∃ (steps : ℕ) (cnt' : ℕ),
        steps ≤ (fuel + 1) * (4 * q.length + 4 * sizeBound q + 18) ∧
        (flip Option.bind (P.M'.step R'))^[steps]
          (some (⟨some (.inr 1), (v, 1, none), P.mkS SM q pref.reverse [] [] []⟩, cnt)) =
        some (⟨some (.inr 10), (v, 0, none),
          P.mkS SM q (lexMinAns alg q pref fuel).reverse [] [] []⟩, cnt') := by
  intro fuel; induction fuel with
  | zero =>
    intro pref cnt ⟨i, hilen, hans, hpref⟩ hfuel
    have hle := answer_length_le_sizeBound hans
    rcases hpref with ⟨t, ht⟩
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have : pref.length + t.length = (alg (q, i)).length := by rw [← ht, List.length_append]
      omega)
    subst ht0; rw [List.append_nil] at ht
    have hmem : encQuery true q pref ∈ langPref alg :=
      (encQuery_mem_langPref alg true q pref).2 ⟨i, hilen, hans, by simpa using ht.symm⟩
    have hq1 := prefSim_oneQuery P alg R' hR' v 1 SM q pref cnt
    rw [decide_eq_true (rfl : (1 : Fin 3) = 1), if_neg (show (1 : Fin 3) ≠ 2 by decide)] at hq1
    simp only [hmem, ↓reduceIte] at hq1
    have h8 : P.M'.step R' (⟨some (.inr 8), (v, 1, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) =
        some (⟨some (.inr 10), (v, 0, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) := by
      rw [prefSim_nonAsk_step P R' 8 (by decide)]
      simp [PrefSim.stmt, TM2.stepAux]
    let e1 : EvalsTo (P.M'.step R') _ _ := ⟨2 * q.length + 2 * pref.length + 7, hq1⟩
    let e2 : EvalsTo (P.M'.step R') _ _ := evalsTo_one h8
    let eAll := EvalsTo.trans (P.M'.step R') _ _ _ e1 e2
    refine ⟨eAll.steps, cnt + 1, ?_, by simpa [lexMinAns] using eAll.evals_in_steps⟩
    dsimp only [eAll, e1, e2, EvalsTo.trans, evalsTo_one]
    have hpl : pref.length ≤ sizeBound q := by rw [ht]; exact hle
    omega
  | succ fuel ih =>
    intro pref cnt hEx hfuel
    have hpl : pref.length ≤ sizeBound q := by
      rcases hEx with ⟨i, _, hans, ⟨t, ht⟩⟩
      have := answer_length_le_sizeBound hans
      have : pref.length + t.length = (alg (q, i)).length := by rw [← ht, List.length_append]
      omega
    have hq1 := prefSim_oneQuery P alg R' hR' v 1 SM q pref cnt
    rw [decide_eq_true (rfl : (1 : Fin 3) = 1), if_neg (show (1 : Fin 3) ≠ 2 by decide)] at hq1
    by_cases hExact : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧ alg (q, i) = pref
    · have hmem : encQuery true q pref ∈ langPref alg :=
        (encQuery_mem_langPref alg true q pref).2 (by simpa using hExact)
      simp only [hmem, ↓reduceIte] at hq1
      have h8 : P.M'.step R' (⟨some (.inr 8), (v, 1, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) =
          some (⟨some (.inr 10), (v, 0, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) := by
        rw [prefSim_nonAsk_step P R' 8 (by decide)]
        simp [PrefSim.stmt, TM2.stepAux]
      let eAll := EvalsTo.trans (P.M'.step R') _ _ _
        ⟨2 * q.length + 2 * pref.length + 7, hq1⟩
        (evalsTo_one h8)
      refine ⟨eAll.steps, cnt + 1, ?_, ?_⟩
      · dsimp only [eAll, EvalsTo.trans, evalsTo_one]; nlinarith
      · simpa [lexMinAns, hExact] using eAll.evals_in_steps
    · have hnmem : encQuery true q pref ∉ langPref alg := by
        rw [encQuery_mem_langPref]; simpa using hExact
      simp only [hnmem, ↓reduceIte] at hq1
      have h9 : P.M'.step R' (⟨some (.inr 9), (v, 1, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) =
          some (⟨some (.inr 1), (v, 2, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1) := by
        rw [prefSim_nonAsk_step P R' 9 (by decide)]
        simp [PrefSim.stmt, TM2.stepAux]
      have hq2 := prefSim_oneQuery P alg R' hR' v 2 SM q pref (cnt + 1)
      rw [decide_eq_false (show (2 : Fin 3) ≠ 1 by decide), if_pos (rfl : (2 : Fin 3) = 2)] at hq2
      by_cases hExtF : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
          (pref ++ [false]) <+: alg (q, i)
      · have hmem2 : encQuery false q (pref ++ [false]) ∈ langPref alg :=
          (encQuery_mem_langPref alg false q (pref ++ [false])).2 (by simpa using hExtF)
        simp only [hmem2, ↓reduceIte] at hq2
        have h8 : P.M'.step R' (⟨some (.inr 8), (v, 2, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1 + 1) =
            some (⟨some (.inr 1), (v, 1, none), P.mkS SM q (pref ++ [false]).reverse [] [] []⟩, cnt + 2) := by
          rw [prefSim_nonAsk_step P R' 8 (by decide)]
          congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.reverse_append,
            List.reverse_singleton, List.singleton_append,
            show decide ((2 : Fin 3) = 0) = false by decide,
            show decide ((2 : Fin 3) = 1) = false by decide, Bool.cond_false]
          congr 1; congr 1; funext k; rcases k with km | i
          · simp [PrefSim.mkS]
          · fin_cases i <;> simp [PrefSim.mkS]
        obtain ⟨sRec, cnt', hsRec, hevRec⟩ := ih (pref ++ [false]) (cnt + 2) hExtF (by simp; omega)
        let ePre := EvalsTo.trans (P.M'.step R') _ _ _
          (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 2 * pref.length + 7, hq1⟩
            (evalsTo_one h9))
          (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 2 * pref.length + 7, hq2⟩
            (evalsTo_one h8))
        let eAll := EvalsTo.trans (P.M'.step R') _ _ _ ePre ⟨sRec, hevRec⟩
        refine ⟨eAll.steps, cnt', ?_, ?_⟩
        · dsimp only [eAll, ePre, EvalsTo.trans, evalsTo_one]; nlinarith
        · simpa [lexMinAns, hExact, hExtF] using eAll.evals_in_steps
      · have hnmem2 : encQuery false q (pref ++ [false]) ∉ langPref alg := by
          rw [encQuery_mem_langPref]; simpa using hExtF
        simp only [hnmem2, ↓reduceIte] at hq2
        have h9b : P.M'.step R' (⟨some (.inr 9), (v, 2, none), P.mkS SM q pref.reverse [] [] []⟩, cnt + 1 + 1) =
            some (⟨some (.inr 1), (v, 1, none), P.mkS SM q (pref ++ [true]).reverse [] [] []⟩, cnt + 2) := by
          rw [prefSim_nonAsk_step P R' 9 (by decide)]
          congr 1; simp only [PrefSim.stmt, TM2.stepAux, PrefSim.mkS, List.reverse_append,
            List.reverse_singleton, List.singleton_append,
            show decide ((2 : Fin 3) = 0) = false by decide,
            show decide ((2 : Fin 3) = 1) = false by decide, Bool.cond_false]
          congr 1; congr 1; funext k; rcases k with km | i
          · simp [PrefSim.mkS]
          · fin_cases i <;> simp [PrefSim.mkS]
        have hExtT : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧
            (pref ++ [true]) <+: alg (q, i) := by
          rcases hEx with ⟨i, hilen, hans, ⟨t, ht⟩⟩
          cases t with
          | nil => rw [List.append_nil] at ht; exact absurd ⟨i, hilen, hans, ht.symm⟩ hExact
          | cons b t' =>
            cases b with
            | false => exact absurd ⟨i, hilen, hans, ⟨t', by simpa [List.append_assoc] using ht⟩⟩ hExtF
            | true => exact ⟨i, hilen, hans, ⟨t', by simpa [List.append_assoc] using ht⟩⟩
        obtain ⟨sRec, cnt', hsRec, hevRec⟩ := ih (pref ++ [true]) (cnt + 2) hExtT (by simp; omega)
        let ePre := EvalsTo.trans (P.M'.step R') _ _ _
          (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 2 * pref.length + 7, hq1⟩
            (evalsTo_one h9))
          (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 2 * pref.length + 7, hq2⟩
            (evalsTo_one h9b))
        let eAll := EvalsTo.trans (P.M'.step R') _ _ _ ePre ⟨sRec, hevRec⟩
        refine ⟨eAll.steps, cnt', ?_, ?_⟩
        · dsimp only [eAll, ePre, EvalsTo.trans, evalsTo_one]; nlinarith
        · simpa [lexMinAns, hExact, hExtF] using eAll.evals_in_steps
private lemma prefSim_askStep {M : OracleTM2} (P : PrefSim M)
    (alg : List Bool × List Bool → List Bool)
    (R' : ℕ → List Bool → Option (List Bool))
    (hR' : ∀ k u, R' k u ∈ boolOracle (langPref alg) u)
    (v : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) (kM cnt : ℕ) :
    let q := (SM M.kq).reverse.map M.queryBit
    ∃ (steps : ℕ) (cnt' : ℕ) (cM' : M.Cfg),
      M.step (detSiteResp alg) (⟨some M.ask, v, SM⟩, kM) = some cM' ∧
      steps ≤ (q.length + 1) * (8 * q.length + 24) + 20 ∧
      (flip Option.bind (P.M'.step R'))^[steps]
        (some (⟨some (.inl M.ask), (v, 0, none), P.mkS SM [] [] [] [] []⟩, cnt)) =
      some (⟨cM'.1.l.map Sum.inl, (cM'.1.var, 0, none), P.mkS cM'.1.stk [] [] [] [] []⟩, cnt') := by
  intro q
  have hsb : sizeBound q ≤ q.length := List.Sublist.length_le (List.takeWhile_sublist _)
  have h0 : P.M'.step R' (⟨some (.inl M.ask), (v, 0, none), P.mkS SM [] [] [] [] []⟩, cnt) =
      some (⟨some (.inr 0), (v, 0, none), P.mkS SM [] [] [] [] []⟩, cnt) := by
    unfold OracleTM2.step; dsimp only
    have hne : (some (.inl M.ask) : Option P.Λ') ≠ some P.M'.ask := by intro h; cases h
    simp only [hne, ↓reduceIte]
    change (some (TM2.stepAux (P.stmt (.inl M.ask)) _ _)).map _ = _
    simp [PrefSim.stmt, TM2.stepAux]
  let S0 := Function.update SM M.kq []
  let eSave : EvalsTo (P.M'.step R') _ _ :=
    evalsTo_of_opt (by simpa only [q, S0, List.append_nil] using prefSim_saveQ P R' v cnt (SM M.kq) SM [] rfl)
  have hq0 := prefSim_oneQuery P alg R' hR' v 0 S0 q [] cnt
  rw [decide_eq_false (show (0 : Fin 3) ≠ 1 by decide), if_neg (show (0 : Fin 3) ≠ 2 by decide)] at hq0
  simp only [List.length_nil, mul_zero, add_zero, List.reverse_nil] at hq0
  by_cases hEx : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i))
  · have hmem0 : encQuery false q [] ∈ langPref alg := by
      rw [encQuery_mem_langPref]
      rcases hEx with ⟨i, hi, ha⟩; exact ⟨i, hi, ha, by simp⟩
    simp only [hmem0, ↓reduceIte] at hq0
    have h8 : P.M'.step R' (⟨some (.inr 8), (v, 0, none), P.mkS S0 q [] [] [] []⟩, cnt + 1) =
        some (⟨some (.inr 1), (v, 1, none), P.mkS S0 q [] [] [] []⟩, cnt + 1) := by
      rw [prefSim_nonAsk_step P R' 8 (by decide)]; simp [PrefSim.stmt, TM2.stepAux]
    have hEx' : ∃ i : List Bool, i.length = sizeBound q ∧ IsAnswer q (alg (q, i)) ∧ [] <+: alg (q, i) := by
      rcases hEx with ⟨i, hi, ha⟩; exact ⟨i, hi, ha, List.nil_prefix⟩
    obtain ⟨sLoop, cnt', hsLoop, hevLoop⟩ :=
      prefSim_searchLoop P alg R' hR' v S0 q (sizeBound q) [] (cnt + 1) hEx' (by simp)
    let ans := lexMinAns alg q [] (sizeBound q)
    have hans_len : ans.length ≤ sizeBound q := by
      obtain ⟨i, _, ha, heq⟩ := lexMinAns_spec alg q (sizeBound q) [] hEx' (by simp)
      dsimp only [ans]; rw [← heq]; exact answer_length_le_sizeBound ha
    let eDrain : EvalsTo (P.M'.step R') _ _ :=
      ⟨q.length + 1, prefSim_drainQ P R' v S0 ans.reverse cnt' 10 (.inr 11) (by decide) rfl q⟩
    let eWrite : EvalsTo (P.M'.step R') _ _ :=
      evalsTo_of_opt (by simpa only [List.reverse_reverse] using prefSim_writeAns P R' v cnt' ans.reverse S0)
    let eAll := EvalsTo.trans (P.M'.step R') _ _ _
      (EvalsTo.trans (P.M'.step R') _ _ _
        (EvalsTo.trans (P.M'.step R') _ _ _ (evalsTo_one h0) eSave)
        (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 7, hq0⟩
          (evalsTo_one h8)))
      (EvalsTo.trans (P.M'.step R') _ _ _ ⟨sLoop, hevLoop⟩
        (EvalsTo.trans (P.M'.step R') _ _ _ eDrain eWrite))
    refine ⟨eAll.steps, cnt',
      (⟨some M.yes, v, Function.update S0 M.ka (ans.map M.ansSym ++ S0 M.ka)⟩, kM + 1),
      ?_, ?_, eAll.evals_in_steps⟩
    · unfold OracleTM2.step detSiteResp
      simp only [↓reduceIte, hEx, q, S0, ans]
    · dsimp only [eAll, eSave, eDrain, eWrite, EvalsTo.trans, evalsTo_one, evalsTo_of_opt]
      have hql : (SM M.kq).length = q.length := by simp [q]
      simp only [List.length_reverse]
      nlinarith
  · have hnmem0 : encQuery false q [] ∉ langPref alg := by
      rw [encQuery_mem_langPref]; rintro ⟨i, hi, ha, _⟩; exact hEx ⟨i, hi, ha⟩
    simp only [hnmem0, ↓reduceIte] at hq0
    have h9 : P.M'.step R' (⟨some (.inr 9), (v, 0, none), P.mkS S0 q [] [] [] []⟩, cnt + 1) =
        some (⟨some (.inr 12), (v, 0, none), P.mkS S0 q [] [] [] []⟩, cnt + 1) := by
      rw [prefSim_nonAsk_step P R' 9 (by decide)]; simp [PrefSim.stmt, TM2.stepAux]
    let eDrain : EvalsTo (P.M'.step R') _ _ :=
      ⟨q.length + 1, prefSim_drainQ P R' v S0 [] (cnt + 1) 12 (.inl M.no) (by decide) rfl q⟩
    let eAll := EvalsTo.trans (P.M'.step R') _ _ _
      (EvalsTo.trans (P.M'.step R') _ _ _ (evalsTo_one h0) eSave)
      (EvalsTo.trans (P.M'.step R') _ _ _
        (EvalsTo.trans (P.M'.step R') _ _ _ ⟨2 * q.length + 7, hq0⟩
          (evalsTo_one h9))
        eDrain)
    refine ⟨eAll.steps, cnt + 1, (⟨some M.no, v, S0⟩, kM + 1), ?_, ?_, eAll.evals_in_steps⟩
    · unfold OracleTM2.step detSiteResp
      simp only [↓reduceIte, hEx, q, S0]
    · dsimp only [eAll, eSave, eDrain, EvalsTo.trans, evalsTo_one, evalsTo_of_opt]
      have hql : (SM M.kq).length = q.length := by simp [q]
      nlinarith
theorem conj1 :
    ∀ alg : List Bool × List Bool → List Bool, PolyTimePairFun alg →
      OracleClass (massivelyParallelSite alg) ⊆ PNP := by
  intro alg halg L hL
  refine ⟨langPref alg, langPref_mem_NP halg, ?_⟩
  rcases hL with ⟨M, p, hfin, hM⟩
  let P : PrefSim M := ⟨hfin⟩
  let Qpoly : Polynomial ℕ := Polynomial.X + p * Polynomial.C (maxPushes M.tm)
  let stepCost : Polynomial ℕ :=
    (Qpoly + Polynomial.C 1) * (Polynomial.C 8 * Qpoly + Polynomial.C 24) + Polynomial.C 21
  let totalPoly : Polynomial ℕ := p * stepCost
  refine ⟨P.M', totalPoly, ?_, ?_⟩
  · intro k; rcases k with km | j
    · exact hfin km
    · exact inferInstance
  · intro R' hR' x
    obtain ⟨n, hn, cFin, hevalM, hlFin, houtFin⟩ :=
      hM (detSiteResp alg) (detSiteResp_mem alg) x
    have hRdet_len : ∀ k q a, detSiteResp alg k q = some a → a.length ≤ q.length := by
      intro k q a h
      have hmem := detSiteResp_mem alg k q
      rw [h] at hmem
      rcases hmem with ⟨a', ha', hans, _⟩ | ⟨hnone, _⟩
      · cases ha'
        exact le_trans (answer_length_le_sizeBound hans) (List.Sublist.length_le (List.takeWhile_sublist _))
      · cases hnone
    have hinit_sum : (∑ k : M.tm.K, ((M.init x).1.stk k).length) = x.length := by
      unfold OracleTM2.init initList
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₀)]
      have h0 : (∑ k ∈ Finset.univ.erase M.tm.k₀,
          (@dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
            (fun h => by rw [h]; exact x.map M.inSym) (fun _ => [])).length) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        simp [dif_neg (Finset.ne_of_mem_erase hk)]
      rw [h0, add_zero]; simp
    let B := Qpoly.eval x.length
    have hsim : ∀ (s : ℕ) (c1 : M.Cfg) (cnt : ℕ),
        (∑ k : M.tm.K, (c1.1.stk k).length) + s * maxPushes M.tm ≤ B →
        (flip Option.bind (M.step (detSiteResp alg)))^[s] (some c1) = some cFin →
        ∃ (steps : ℕ) (cnt' : ℕ),
          steps ≤ s * ((B + 1) * (8 * B + 24) + 21) ∧
          (flip Option.bind (P.M'.step R'))^[steps]
            (some (⟨c1.1.l.map Sum.inl, (c1.1.var, 0, none), P.mkS c1.1.stk [] [] [] [] []⟩, cnt)) =
          some (⟨cFin.1.l.map Sum.inl, (cFin.1.var, 0, none), P.mkS cFin.1.stk [] [] [] [] []⟩, cnt') := by
      intro s; induction s with
      | zero =>
        intro c1 cnt _ h
        simp only [Function.iterate_zero_apply, Option.some.injEq] at h
        subst h
        exact ⟨0, cnt, by simp, rfl⟩
      | succ s ih =>
        intro ⟨⟨l1, v1, S1⟩, k1⟩ cnt hB h
        rw [Function.iterate_succ_apply] at h
        change (flip Option.bind (M.step (detSiteResp alg)))^[s]
          (M.step (detSiteResp alg) (⟨l1, v1, S1⟩, k1)) = some cFin at h
        cases l1 with
        | none =>
          have : M.step (detSiteResp alg) (⟨none, v1, S1⟩, k1) = none := by
            unfold OracleTM2.step; dsimp only; simp [TM2.step]
          rw [this, opt_iterate_bind_none] at h; cases h
        | some l =>
          by_cases hl : l = M.ask
          · subst hl
            obtain ⟨sAsk, cnt1, cNext, hMstep, hsAsk, hevAsk⟩ :=
              prefSim_askStep P alg R' hR' v1 S1 k1 cnt
            rw [hMstep] at h
            have hqlen : ((S1 M.kq).reverse.map M.queryBit).length ≤ B := by
              have hsum_le : (∑ k : M.tm.K, (S1 k).length) ≤ B := by dsimp only at hB; omega
              have h1 : (S1 M.kq).length ≤ ∑ k : M.tm.K, (S1 k).length :=
                Finset.single_le_sum (f := fun k => (S1 k).length) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ M.kq)
              simp only [List.length_map, List.length_reverse]; omega
            have hnextSum : (∑ k : M.tm.K, (cNext.1.stk k).length) ≤
                (∑ k : M.tm.K, (S1 k).length) + 1 * maxPushes M.tm := by
              exact oracle_step_sum_stk_length_le M (detSiteResp alg) hRdet_len 1
                (⟨some M.ask, v1, S1⟩, k1) cNext (by simpa only [Function.iterate_one, opt_flip_bind_some] using hMstep)
            obtain ⟨sRest, cnt', hsRest, hevRest⟩ := ih cNext cnt1 (by dsimp only at hB hnextSum; rw [Nat.succ_mul] at hB; rw [one_mul] at hnextSum; omega) h
            let eAll := EvalsTo.trans (P.M'.step R') _ _ _ ⟨sAsk, hevAsk⟩ ⟨sRest, hevRest⟩
            refine ⟨eAll.steps, cnt', ?_, eAll.evals_in_steps⟩
            dsimp only [eAll, EvalsTo.trans, evalsTo_one]
            have hcost : sAsk ≤ (B + 1) * (8 * B + 24) + 21 := by nlinarith
            rw [Nat.succ_mul]; omega
          · have hMstep : M.step (detSiteResp alg) (⟨some l, v1, S1⟩, k1) =
                some (TM2.stepAux (M.tm.m l) v1 S1, k1) := by
              unfold OracleTM2.step; dsimp only; simp [hl, TM2.step]
            rw [hMstep] at h
            have hPstep := prefSim_step_nonAsk P R' l hl v1 S1 cnt
            have hnextSum : (∑ k : M.tm.K, ((TM2.stepAux (M.tm.m l) v1 S1).stk k).length) ≤
                (∑ k : M.tm.K, (S1 k).length) + 1 * maxPushes M.tm := by
              exact oracle_step_sum_stk_length_le M (detSiteResp alg) hRdet_len 1
                (⟨some l, v1, S1⟩, k1) (TM2.stepAux (M.tm.m l) v1 S1, k1)
                (by simpa only [Function.iterate_one, opt_flip_bind_some] using hMstep)
            obtain ⟨sRest, cnt', hsRest, hevRest⟩ :=
              ih (TM2.stepAux (M.tm.m l) v1 S1, k1) cnt (by dsimp only at hB hnextSum ⊢; rw [Nat.succ_mul] at hB; rw [one_mul] at hnextSum; omega) h
            let eAll := EvalsTo.trans (P.M'.step R') _ _ _
              (evalsTo_one hPstep) ⟨sRest, hevRest⟩
            refine ⟨eAll.steps, cnt', ?_, eAll.evals_in_steps⟩
            dsimp only [eAll, EvalsTo.trans, evalsTo_one]
            rw [Nat.succ_mul]; omega
    have hB0 : (∑ k : M.tm.K, ((M.init x).1.stk k).length) + n * maxPushes M.tm ≤ B := by
      rw [hinit_sum]
      simp only [B, Qpoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      have := Nat.mul_le_mul_right (maxPushes M.tm) hn; omega
    obtain ⟨steps, cnt', hsteps, hevalP⟩ := hsim n (M.init x) 0 hB0 hevalM
    have hinitEq : P.M'.init x =
        (⟨(M.init x).1.l.map Sum.inl, ((M.init x).1.var, 0, none),
          P.mkS (M.init x).1.stk [] [] [] [] []⟩, 0) := by
      unfold OracleTM2.init initList
      dsimp only [PrefSim.M', PrefSim.tm']
      congr 1; congr 1; funext k; rcases k with km | i
      · by_cases hk : km = M.tm.k₀
        · subst hk; simp [PrefSim.mkS]
        · simp [PrefSim.mkS, hk]
      · fin_cases i <;> simp [PrefSim.mkS]
    rw [← hinitEq] at hevalP
    refine ⟨steps, ?_, _, hevalP, by simp [hlFin], by simpa [PrefSim.M', PrefSim.tm', PrefSim.mkS] using houtFin⟩
    have hpoly : totalPoly.eval x.length = p.eval x.length * ((B + 1) * (8 * B + 24) + 21) := by
      simp [totalPoly, stepCost, B]
    rw [hpoly]
    exact le_trans hsteps (Nat.mul_le_mul_right _ hn)
end PrefixSearchTM
end PrefixSearchNP
end OMA.Mo10972
namespace OMA.Mo10972
open Computability Turing StateTransition BigOperators BitstringEncoding OMA.S_mo_10972
local instance instKFin4 (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin4 (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin4 (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin4 (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
section PayloadCircuit
def payloadCircuit (bits : List Bool) : Circuit :=
  { gates := bits.map (fun b => if b then Gate.and 0 0 else Gate.or 0 0), out := 1 }
lemma inputWires_ge_two {N : ℕ} (hN : 1 ≤ N) (a : List Bool) :
    2 ≤ (inputWires N a).length ∧ (inputWires N a).getD 1 false = a.getD 0 false := by
  cases N with
  | zero => omega
  | succ k =>
    unfold inputWires
    simp [List.ofFn_succ]
lemma payloadCircuit_eval {N : ℕ} (hN : 1 ≤ N) (bits a : List Bool) :
    (payloadCircuit bits).eval (inputWires N a) = a.getD 0 false := by
  have hfold : ∀ (gs : List Gate) (v : List Bool),
      1 < v.length →
      (gs.foldl (fun v g => v ++ [g.eval v]) v).getD 1 false = v.getD 1 false := by
    intro gs; induction gs with
    | nil => intro v _; rfl
    | cons g gs ih =>
      intro v hv
      simp only [List.foldl_cons]
      have hv' : 1 < (v ++ [g.eval v]).length := by simp; omega
      rw [ih (v ++ [g.eval v]) hv']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
  obtain ⟨hlen, hget⟩ := inputWires_ge_two hN a
  unfold Circuit.eval payloadCircuit
  rw [hfold _ _ (by omega), hget]
lemma isAnswer_payloadCircuit_true {N : ℕ} (hN : 1 ≤ N) (bits : List Bool) :
    IsAnswer (encQuestion N (payloadCircuit bits)) [true] :=
  ⟨N, payloadCircuit bits, rfl, by simpa using hN, by rw [payloadCircuit_eval hN]; rfl⟩
lemma not_isAnswer_payloadCircuit_nil {N : ℕ} (hN : 1 ≤ N) (bits : List Bool) :
    ¬ IsAnswer (encQuestion N (payloadCircuit bits)) [] := by
  rintro ⟨N', C', hq, _, heval⟩
  have hpu1 := parseUnary_encQuestion N (encCircuit (payloadCircuit bits))
  have hpu2 := parseUnary_encQuestion N' (encCircuit C')
  unfold encQuestion at hq
  rw [hq] at hpu1
  rw [hpu1] at hpu2
  have hN' : N = N' := by
    have := congrArg (fun p => p.2.1.length) hpu2
    simpa using this
  have hC' : encCircuit (payloadCircuit bits) = encCircuit C' := by
    simpa using congrArg (fun p => p.2.2) hpu2
  have hpc1 := parseCircuit_encCircuit (payloadCircuit bits)
  have hpc2 := parseCircuit_encCircuit C'
  rw [hC'] at hpc1; rw [hpc1] at hpc2
  have hgs : (payloadCircuit bits).gates = C'.gates := by
    have h1 := congrArg (fun p => p.2.2.1.map tupleToGate) hpc2
    have hmap : ∀ (gs : List Gate), (gs.map gateToTuple).map tupleToGate = gs := fun gs => by
      rw [List.map_map]; convert List.map_id gs; funext g; exact tupleToGate_gateToTuple g
    simpa [hmap] using h1
  have hout : (payloadCircuit bits).out = C'.out := by
    simpa using congrArg (fun p => p.2.2.2) hpc2
  have hCeq : payloadCircuit bits = C' := by cases C'; exact congr (congrArg Circuit.mk hgs) hout
  subst hN'; subst hCeq
  rw [payloadCircuit_eval hN] at heval
  cases heval
lemma encQuestion_payloadCircuit_eq (N : ℕ) (bits : List Bool) :
    encQuestion N (payloadCircuit bits) =
      List.replicate N true ++ false ::
        (bits.flatMap (fun b => [true, b, false, false, false, false]) ++
          [false, false, true, true, false, false]) := by
  unfold encQuestion encCircuit payloadCircuit
  congr 1; congr 1
  have h1 : (bits.map (fun b => if b then Gate.and 0 0 else Gate.or 0 0)).flatMap encGate =
      bits.flatMap (fun b => [true, b, false, false, false, false]) := by
    induction bits with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [encGate, encNat, ih]
  have h2 : encNat 1 = [true, true, false, false] := rfl
  rw [h1, h2, List.append_assoc]; rfl
def extractPayloadStep (st : ℕ × List Bool) (b : Bool) : ℕ × List Bool :=
  if decide (st.1 = 0) then
    if b then (0, []) else (1, [])
  else if decide (st.1 = 1) then
    if b then (2, st.2) else (9, st.2)
  else if decide (st.1 = 2) then
    (3, st.2 ++ [b])
  else if decide (st.1 = 3) then (4, st.2)
  else if decide (st.1 = 4) then (5, st.2)
  else if decide (st.1 = 5) then (6, st.2)
  else if decide (st.1 = 6) then (1, st.2)
  else (9, st.2)
def extractPayload (q : List Bool) : List Bool :=
  (q.foldl extractPayloadStep (0, [])).2
lemma extractPayload_encQuestion (N : ℕ) (bits : List Bool) :
    extractPayload (encQuestion N (payloadCircuit bits)) = bits := by
  have hrep : ∀ k, (List.replicate k true).foldl extractPayloadStep (0, []) = (0, []) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, extractPayloadStep] using ih
  have hbits : ∀ (bs acc : List Bool),
      (bs.flatMap (fun b => [true, b, false, false, false, false])).foldl extractPayloadStep (1, acc) =
        (1, acc ++ bs) := by
    intro bs; induction bs with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons,
        extractPayloadStep]
      simpa [List.append_assoc] using ih (acc ++ [b])
  have hdone : ∀ (ys acc : List Bool), ys.foldl extractPayloadStep (9, acc) = (9, acc) := by
    intro ys; induction ys with
    | nil => intro acc; rfl
    | cons _ ys ih => intro acc; simpa [List.foldl_cons, extractPayloadStep] using ih acc
  have hs0 : extractPayloadStep (0, []) false = (1, []) := rfl
  have hs1 : extractPayloadStep (1, bits) false = (9, bits) := rfl
  rw [encQuestion_payloadCircuit_eq, extractPayload, List.foldl_append, hrep, List.foldl_cons, hs0,
    List.foldl_append, hbits, List.nil_append, List.foldl_cons, hs1, hdone]
lemma isPolyTime_extractPayload : IsPolyTime extractPayload := by
  have hStep : IsPolyTime (fun p : (Bool × (ℕ × List Bool)) × Bool => extractPayloadStep p.1.2 p.2) := by
    have hst := isPolyTime_comp (isPolyTime_fst (α := Bool × (ℕ × List Bool)) (β := Bool)) isPolyTime_snd
    have hm := isPolyTime_comp hst isPolyTime_fst
    have ha := isPolyTime_comp hst isPolyTime_snd
    have hb : IsPolyTime (fun p : (Bool × (ℕ × List Bool)) × Bool => p.2) := isPolyTime_snd
    have mkEq (c : ℕ) := isPolyTime_comp (isPolyTime_pair hm (isPolyTime_const c)) isPolyTime_eqNat
    exact isPolyTime_ite (mkEq 0)
      (isPolyTime_ite hb (isPolyTime_const (0, [])) (isPolyTime_const (1, [])))
      (isPolyTime_ite (mkEq 1)
        (isPolyTime_ite hb (isPolyTime_pair (isPolyTime_const 2) ha) (isPolyTime_pair (isPolyTime_const 9) ha))
        (isPolyTime_ite (mkEq 2) (isPolyTime_pair (isPolyTime_const 3) (poly_snoc ha hb))
          (isPolyTime_ite (mkEq 3) (isPolyTime_pair (isPolyTime_const 4) ha)
            (isPolyTime_ite (mkEq 4) (isPolyTime_pair (isPolyTime_const 5) ha)
              (isPolyTime_ite (mkEq 5) (isPolyTime_pair (isPolyTime_const 6) ha)
                (isPolyTime_ite (mkEq 6) (isPolyTime_pair (isPolyTime_const 1) ha)
                  (isPolyTime_pair (isPolyTime_const 9) ha)))))))
  have hlen : ∀ (xs : List Bool) (st : ℕ × List Bool),
      st.1 ≤ 9 →
      let r := xs.foldl extractPayloadStep st
      r.1 ≤ 9 ∧ r.2.length ≤ st.2.length + xs.length := by
    intro xs; induction xs with
    | nil => intro st hm; simp [hm]
    | cons b xs ih =>
      intro st hm
      have h1 : (extractPayloadStep st b).1 ≤ 9 ∧ (extractPayloadStep st b).2.length ≤ st.2.length + 1 := by
        unfold extractPayloadStep; split_ifs <;> simp <;> omega
      obtain ⟨r1, r2⟩ := ih (extractPayloadStep st b) h1.1
      simp only [List.foldl_cons, List.length_cons] at r1 r2 ⊢
      exact ⟨r1, by omega⟩
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl extractPayloadStep (0, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0, [])) hStep
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 30) ?_
    intro a done rem
    obtain ⟨hm, hl⟩ := hlen done (0, []) (by decide)
    dsimp only at hm hl
    simp only [List.length_nil, zero_add] at hl
    have hml : (bitEncode (done.foldl extractPayloadStep (0, [])).1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    change (bitEncode (done.foldl extractPayloadStep (0, []))).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    omega
  convert isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
    isPolyTime_snd using 1
  funext q; rfl
end PayloadCircuit
section PayloadCodec
def splitDelimitStep (st : ℕ × List Bool × List Bool) (b : Bool) : ℕ × List Bool × List Bool :=
  if decide (st.1 = 0) then
    if b then (1, st.2.1, st.2.2) else (2, st.2.1, st.2.2)
  else if decide (st.1 = 1) then
    (0, st.2.1 ++ [b], st.2.2)
  else
    (2, st.2.1, st.2.2 ++ [b])
def splitDelimit (bs : List Bool) : List Bool × List Bool :=
  (bs.foldl splitDelimitStep (0, [], [])).2
lemma splitDelimit_delimit (a b : List Bool) : splitDelimit (delimit a ++ b) = (a, b) := by
  have h1 : ∀ (xs acc : List Bool),
      (delimit xs).foldl splitDelimitStep (0, acc, []) = (2, acc ++ xs, []) := by
    intro xs; induction xs with
    | nil => intro acc; simp [delimit, splitDelimitStep]
    | cons x xs ih =>
      intro acc
      simp only [delimit, List.foldl_cons, splitDelimitStep]
      simpa [List.append_assoc] using ih (acc ++ [x])
  have h2 : ∀ (ys u acc : List Bool),
      ys.foldl splitDelimitStep (2, u, acc) = (2, u, acc ++ ys) := by
    intro ys; induction ys with
    | nil => intro u acc; simp
    | cons y ys ih => intro u acc; simp [List.foldl_cons, splitDelimitStep, ih, List.append_assoc]
  simp [splitDelimit, List.foldl_append, h1, h2]
lemma isPolyTime_splitDelimit : IsPolyTime splitDelimit := by
  have hStep : IsPolyTime (fun p : (Bool × (ℕ × List Bool × List Bool)) × Bool =>
      splitDelimitStep p.1.2 p.2) := by
    have hst := isPolyTime_comp (isPolyTime_fst (α := Bool × (ℕ × List Bool × List Bool)) (β := Bool))
      isPolyTime_snd
    have hm := isPolyTime_comp hst isPolyTime_fst
    have ha := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hr := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have hb : IsPolyTime (fun p : (Bool × (ℕ × List Bool × List Bool)) × Bool => p.2) := isPolyTime_snd
    have mkEq (c : ℕ) := isPolyTime_comp (isPolyTime_pair hm (isPolyTime_const c)) isPolyTime_eqNat
    exact isPolyTime_ite (mkEq 0)
      (isPolyTime_ite hb (isPolyTime_pair (isPolyTime_const 1) (isPolyTime_pair ha hr))
        (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_pair ha hr)))
      (isPolyTime_ite (mkEq 1)
        (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (poly_snoc ha hb) hr))
        (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_pair ha (poly_snoc hr hb))))
  have hlen : ∀ (xs : List Bool) (st : ℕ × List Bool × List Bool),
      st.1 ≤ 2 →
      let r := xs.foldl splitDelimitStep st
      r.1 ≤ 2 ∧ r.2.1.length + r.2.2.length ≤ st.2.1.length + st.2.2.length + xs.length := by
    intro xs; induction xs with
    | nil => intro st hm; simp [hm]
    | cons b xs ih =>
      intro st hm
      have h1 : (splitDelimitStep st b).1 ≤ 2 ∧
          (splitDelimitStep st b).2.1.length + (splitDelimitStep st b).2.2.length ≤
            st.2.1.length + st.2.2.length + 1 := by
        unfold splitDelimitStep; split_ifs <;> simp <;> omega
      obtain ⟨r1, r2⟩ := ih (splitDelimitStep st b) h1.1
      simp only [List.foldl_cons, List.length_cons] at r1 r2 ⊢
      exact ⟨r1, by omega⟩
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl splitDelimitStep (0, [], [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0, [], [])) hStep
      (Polynomial.C 6 * Polynomial.X + Polynomial.C 30) ?_
    intro a done rem
    obtain ⟨hm, hl⟩ := hlen done (0, [], []) (by decide)
    dsimp only at hm hl
    simp only [List.length_nil, add_zero, zero_add] at hl
    have hml : (bitEncode (done.foldl splitDelimitStep (0, [], [])).1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    change (bitEncode (done.foldl splitDelimitStep (0, [], []))).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    omega
  convert isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
    isPolyTime_snd using 1
  funext bs; rfl
def encLNat (ns : List ℕ) : List Bool :=
  ns.flatMap (fun n => true :: delimit (encodeNat n)) ++ [false]
def encLLNat (lls : List (List ℕ)) : List Bool :=
  lls.flatMap (fun ns => true :: encLNat ns) ++ [false]
abbrev LLState := (ℕ × List Bool) × (List ℕ × List (List ℕ))
def parseLLNatStep (st : LLState) (b : Bool) : LLState :=
  let m := st.1.1
  let curB := st.1.2
  let curL := st.2.1
  let out := st.2.2
  if decide (m = 0) then
    if b then ((1, []), ([], out)) else ((4, []), ([], out))
  else if decide (m = 1) then
    if b then ((2, []), (curL, out)) else ((0, []), ([], out ++ [curL]))
  else if decide (m = 2) then
    if b then ((3, curB), (curL, out)) else ((1, []), (curL ++ [ofBitsLE curB], out))
  else if decide (m = 3) then
    ((2, curB ++ [b]), (curL, out))
  else ((4, []), ([], out))
def parseLLNat (bs : List Bool) : List (List ℕ) :=
  (bs.foldl parseLLNatStep ((0, []), ([], []))).2.2
lemma parseLLNat_encLLNat (lls : List (List ℕ)) : parseLLNat (encLLNat lls) = lls := by
  have hdel : ∀ (xs curB : List Bool) (curL : List ℕ) (out : List (List ℕ)),
      (delimit xs).foldl parseLLNatStep ((2, curB), (curL, out)) =
        ((1, []), (curL ++ [ofBitsLE (curB ++ xs)], out)) := by
    intro xs; induction xs with
    | nil => intro curB curL out; simp [delimit, parseLLNatStep]
    | cons b xs ih =>
      intro curB curL out
      simp only [delimit, List.foldl_cons, parseLLNatStep]
      simpa [List.append_assoc] using ih (curB ++ [b]) curL out
  have hlnat : ∀ (ns curL : List ℕ) (out : List (List ℕ)),
      (encLNat ns).foldl parseLLNatStep ((1, []), (curL, out)) =
        ((0, []), ([], out ++ [curL ++ ns])) := by
    intro ns; induction ns with
    | nil => intro curL out; simp [encLNat, parseLLNatStep]
    | cons n ns ih =>
      intro curL out
      have hs : parseLLNatStep ((1, []), (curL, out)) true = ((2, []), (curL, out)) := rfl
      rw [encLNat, List.flatMap_cons, List.cons_append, List.cons_append, List.foldl_cons, hs, List.append_assoc,
        List.foldl_append, hdel, List.nil_append, ofBitsLE_encodeNat]
      simpa only [encLNat, List.append_assoc, List.singleton_append] using ih (curL ++ [n]) out
  have hll : ∀ (rows acc : List (List ℕ)),
      (encLLNat rows).foldl parseLLNatStep ((0, []), ([], acc)) =
        ((4, []), ([], acc ++ rows)) := by
    intro rows; induction rows with
    | nil => intro acc; simp [encLLNat, parseLLNatStep]
    | cons r rows ih =>
      intro acc
      have hs : parseLLNatStep ((0, []), ([], acc)) true = ((1, []), ([], acc)) := rfl
      rw [encLLNat, List.flatMap_cons, List.cons_append, List.cons_append, List.foldl_cons, hs, List.append_assoc,
        List.foldl_append, hlnat, List.nil_append]
      simpa only [encLLNat, List.append_assoc, List.singleton_append] using ih (acc ++ [r])
  simpa [parseLLNat] using congrArg (fun st => st.2.2) (hll lls [])
private def llPot (st : LLState) : ℕ :=
  (bitEncode st.2.2).length + 4 * (bitEncode st.2.1).length + 12 * st.1.2.length
private lemma parseLLNatStep_pot (st : LLState) (b : Bool) :
    (parseLLNatStep st b).1.1 ≤ 4 ∧ llPot (parseLLNatStep st b) ≤ llPot st + 20 := by
  rcases st with ⟨⟨m, curB⟩, ⟨curL, out⟩⟩
  have h1 : (bitEncode [curL]).length = 2 * (bitEncode curL).length + 1 := by
    change (delimit (bitEncode curL) ++ []).length = _; rw [List.append_nil, length_delimit]
  have h2 : (bitEncode [ofBitsLE curB]).length ≤ 2 * curB.length + 1 := by
    change (delimit (encodeNat (ofBitsLE curB)) ++ []).length ≤ _
    rw [List.append_nil, length_delimit]
    have := encodeNat_length_le_of_lt_two_pow _ _ (ofBitsLE_lt_two_pow curB); omega
  have hnilB : (bitEncode ([] : List ℕ)).length = 0 := rfl
  have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
  rcases hm with rfl | rfl | rfl | rfl | hm4
  · have hs : parseLLNatStep ((0, curB), (curL, out)) b =
        if b then ((1, []), ([], out)) else ((4, []), ([], out)) := rfl
    rw [hs]; cases b <;> simp [llPot, hnilB] <;> omega
  · have hs : parseLLNatStep ((1, curB), (curL, out)) b =
        if b then ((2, []), (curL, out)) else ((0, []), ([], out ++ [curL])) := rfl
    rw [hs]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, llPot, bitEncode_list_append_length, List.length_nil, hnilB]; omega
    · simp [llPot]; omega
  · have hs : parseLLNatStep ((2, curB), (curL, out)) b =
        if b then ((3, curB), (curL, out)) else ((1, []), (curL ++ [ofBitsLE curB], out)) := rfl
    rw [hs]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, llPot, bitEncode_list_append_length, List.length_nil]; omega
    · simp [llPot]
  · have hs : parseLLNatStep ((3, curB), (curL, out)) b = ((2, curB ++ [b]), (curL, out)) := rfl
    rw [hs]; simp [llPot]; omega
  · have hne : ∀ k ≤ 3, decide (m = k) = false := fun k hk => decide_eq_false (by omega)
    have hs : parseLLNatStep ((m, curB), (curL, out)) b = ((4, []), ([], out)) := by
      unfold parseLLNatStep; dsimp only
      simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
        Bool.false_eq_true, ↓reduceIte]
    rw [hs]; simp [llPot, hnilB]; omega
lemma isPolyTime_parseLLNat : IsPolyTime parseLLNat := by
  have hStep : IsPolyTime (fun p : (Bool × LLState) × Bool => parseLLNatStep p.1.2 p.2) := by
    have hst := isPolyTime_comp (isPolyTime_fst (α := Bool × LLState) (β := Bool)) isPolyTime_snd
    have hm := isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_fst
    have hcb := isPolyTime_comp (isPolyTime_comp hst isPolyTime_fst) isPolyTime_snd
    have hcl := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hout := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have hb : IsPolyTime (fun p : (Bool × LLState) × Bool => p.2) := isPolyTime_snd
    have mkEq (c : ℕ) := isPolyTime_comp (isPolyTime_pair hm (isPolyTime_const c)) isPolyTime_eqNat
    have hclSnoc := isPolyTime_comp
      (isPolyTime_pair hcl (isPolyTime_comp (isPolyTime_comp hcb isPolyTime_ofBitsLE) isPolyTime_singleton))
      isPolyTime_append
    have houtSnoc := isPolyTime_comp
      (isPolyTime_pair hout (isPolyTime_comp hcl isPolyTime_singleton)) isPolyTime_append
    exact isPolyTime_ite (mkEq 0)
      (isPolyTime_ite hb
        (isPolyTime_pair (isPolyTime_const (1, [])) (isPolyTime_pair (isPolyTime_const []) hout))
        (isPolyTime_pair (isPolyTime_const (4, [])) (isPolyTime_pair (isPolyTime_const []) hout)))
      (isPolyTime_ite (mkEq 1)
        (isPolyTime_ite hb
          (isPolyTime_pair (isPolyTime_const (2, [])) (isPolyTime_pair hcl hout))
          (isPolyTime_pair (isPolyTime_const (0, [])) (isPolyTime_pair (isPolyTime_const []) houtSnoc)))
        (isPolyTime_ite (mkEq 2)
          (isPolyTime_ite hb
            (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 3) hcb) (isPolyTime_pair hcl hout))
            (isPolyTime_pair (isPolyTime_const (1, [])) (isPolyTime_pair hclSnoc hout)))
          (isPolyTime_ite (mkEq 3)
            (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 2) (poly_snoc hcb hb)) (isPolyTime_pair hcl hout))
            (isPolyTime_pair (isPolyTime_const (4, [])) (isPolyTime_pair (isPolyTime_const []) hout)))))
  have hpot : ∀ (xs : List Bool) (st : LLState),
      st.1.1 ≤ 4 →
      let r := xs.foldl parseLLNatStep st
      r.1.1 ≤ 4 ∧ llPot r ≤ llPot st + 20 * xs.length := by
    intro xs; induction xs with
    | nil => intro st hm; simp [hm]
    | cons b xs ih =>
      intro st hm
      obtain ⟨h1, h2⟩ := parseLLNatStep_pot st b
      obtain ⟨r1, r2⟩ := ih (parseLLNatStep st b) h1
      simp only [List.foldl_cons, List.length_cons] at r1 r2 ⊢
      exact ⟨r1, by omega⟩
  have hFold : IsPolyTime (fun p : Bool × List Bool => p.2.foldl parseLLNatStep ((0, []), ([], []))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0, []), ([], []))) hStep
      (Polynomial.C 40 * Polynomial.X + Polynomial.C 60) ?_
    intro a done rem
    obtain ⟨hm, hp⟩ := hpot done ((0, []), ([], [])) (by decide)
    have h0 : llPot ((0, []), ([], [])) = 0 := rfl
    rw [h0, zero_add] at hp
    have hml : (bitEncode (done.foldl parseLLNatStep ((0, []), ([], []))).1.1).length ≤ 10 :=
      bitEncode_nat_le_100 _ (by omega)
    change (bitEncode (done.foldl parseLLNatStep ((0, []), ([], [])))).length ≤ _
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_listBool_length,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      List.length_append]
    simp only [llPot] at hp
    omega
  convert isPolyTime_comp
    (isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold)
      isPolyTime_snd)
    isPolyTime_snd using 1
  funext bs; rfl
end PayloadCodec
section FlatMachine
abbrev FlatProg := List (List ℕ)
abbrev FlatState := (Bool × Bool) × (ℕ × List (ℕ × ℕ))
def readStack (mem : List (ℕ × ℕ)) (k : ℕ) : List ℕ :=
  (mem.filter (fun p => decide (p.1 = k))).map Prod.snd
def popMemStep (k : ℕ) (st : Bool × ℕ × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    Bool × ℕ × List (ℕ × ℕ) :=
  if (!st.1) && decide (e.1 = k) then (true, e.2, st.2.2)
  else (st.1, st.2.1, st.2.2 ++ [e])
def popMem (k : ℕ) (mem : List (ℕ × ℕ)) : Bool × ℕ × List (ℕ × ℕ) :=
  mem.foldl (popMemStep k) (false, 0, [])
lemma popMem_spec (k : ℕ) (mem : List (ℕ × ℕ)) :
    (readStack mem k = [] → popMem k mem = (false, 0, mem)) ∧
    (∀ g rest, readStack mem k = g :: rest →
      (popMem k mem).1 = true ∧ (popMem k mem).2.1 = g ∧
      readStack (popMem k mem).2.2 k = rest ∧
      ∀ k', k' ≠ k → readStack (popMem k mem).2.2 k' = readStack mem k') := by
  have hloopT : ∀ (xs acc : List (ℕ × ℕ)) (g : ℕ),
      xs.foldl (popMemStep k) (true, g, acc) = (true, g, acc ++ xs) := by
    intro xs; induction xs with
    | nil => intro acc g; simp
    | cons e xs ih => intro acc g; simp [List.foldl_cons, popMemStep, ih, List.append_assoc]
  have hgen : ∀ (xs acc : List (ℕ × ℕ)),
      (readStack xs k = [] → xs.foldl (popMemStep k) (false, 0, acc) = (false, 0, acc ++ xs)) ∧
      (∀ g rest, readStack xs k = g :: rest →
        let r := xs.foldl (popMemStep k) (false, 0, acc)
        r.1 = true ∧ r.2.1 = g ∧
        readStack r.2.2 k = readStack acc k ++ rest ∧
        ∀ k', k' ≠ k → readStack r.2.2 k' = readStack acc k' ++ readStack xs k') := by
    intro xs; induction xs with
    | nil =>
      intro acc; constructor
      · intro _; simp
      · intro g rest h; simp [readStack] at h
    | cons e xs ih =>
      intro acc
      by_cases hek : e.1 = k
      · constructor
        · intro h; simp [readStack, hek] at h
        · intro g rest h
          simp only [readStack, List.filter_cons, hek, decide_true, List.map_cons, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.foldl_cons, popMemStep, Bool.not_false, Bool.true_and, hek, decide_true,
            ↓reduceIte, hloopT]
          refine ⟨trivial, trivial, ?_, fun k' hk' => ?_⟩
          · simp [readStack]
          · have hne : e.1 ≠ k' := fun h => hk' (h.symm.trans hek)
            simp [readStack, hne]
      · constructor
        · intro h
          simp only [readStack, List.filter_cons, hek, decide_false] at h
          simp only [List.foldl_cons, popMemStep, Bool.not_false, Bool.true_and, hek, decide_false,
            ↓reduceIte]
          simpa [List.append_assoc] using (ih (acc ++ [e])).1 h
        · intro g rest h
          simp only [readStack, List.filter_cons, hek, decide_false] at h
          have hst : popMemStep k (false, 0, acc) e = (false, 0, acc ++ [e]) := by
            simp [popMemStep, hek]
          rw [List.foldl_cons, hst]
          obtain ⟨h1, h2, h3, h4⟩ := (ih (acc ++ [e])).2 g rest h
          refine ⟨h1, h2, ?_, fun k' hk' => ?_⟩
          · simpa [readStack, hek] using h3
          · rw [h4 k' hk']
            by_cases hek' : e.1 = k' <;> simp [readStack, hek', List.append_assoc]
  simpa [popMem, readStack] using hgen mem []
lemma popMem_bitEncode_le (k : ℕ) (mem : List (ℕ × ℕ)) :
    (bitEncode (popMem k mem).2.2).length ≤ (bitEncode mem).length := by
  have hgen : ∀ (xs acc : List (ℕ × ℕ)) (f : Bool) (g : ℕ),
      (bitEncode (xs.foldl (popMemStep k) (f, g, acc)).2.2).length ≤
        (bitEncode acc).length + (bitEncode xs).length := by
    intro xs; induction xs with
    | nil => intro acc f g; simp
    | cons e xs ih =>
      intro acc f g
      simp only [List.foldl_cons, popMemStep]
      have hcons : (bitEncode (e :: xs)).length = (bitEncode [e]).length + (bitEncode xs).length := by
        change (bitEncode ([e] ++ xs)).length = _; rw [bitEncode_list_append_length]
      split_ifs
      · have h := ih acc true e.2; omega
      · have h := ih (acc ++ [e]) f g; rw [bitEncode_list_append_length] at h; omega
  have hnil : (bitEncode ([] : List (ℕ × ℕ))).length = 0 := rfl
  simpa [popMem, hnil] using hgen mem [] false 0
lemma isPolyTime_popMem :
    IsPolyTime (fun p : ℕ × List (ℕ × ℕ) => popMem p.1 p.2) := by
  have hStep : IsPolyTime (fun q : (ℕ × (Bool × ℕ × List (ℕ × ℕ))) × (ℕ × ℕ) =>
      popMemStep q.1.1 q.1.2 q.2) := by
    have hk := isPolyTime_comp (isPolyTime_fst (α := ℕ × (Bool × ℕ × List (ℕ × ℕ))) (β := ℕ × ℕ)) isPolyTime_fst
    have hst := isPolyTime_comp (isPolyTime_fst (α := ℕ × (Bool × ℕ × List (ℕ × ℕ))) (β := ℕ × ℕ)) isPolyTime_snd
    have hf := isPolyTime_comp hst isPolyTime_fst
    have hg := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_fst
    have hacc := isPolyTime_comp (isPolyTime_comp hst isPolyTime_snd) isPolyTime_snd
    have he1 := isPolyTime_comp (isPolyTime_snd (α := ℕ × (Bool × ℕ × List (ℕ × ℕ))) (β := ℕ × ℕ)) isPolyTime_fst
    have he2 := isPolyTime_comp (isPolyTime_snd (α := ℕ × (Bool × ℕ × List (ℕ × ℕ))) (β := ℕ × ℕ)) isPolyTime_snd
    have hcond := poly_and (poly_not hf) (isPolyTime_comp (isPolyTime_pair he1 hk) isPolyTime_eqNat)
    have happ := isPolyTime_comp (isPolyTime_pair hacc (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
      isPolyTime_append
    exact isPolyTime_ite hcond
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair he2 hacc))
      (isPolyTime_pair hf (isPolyTime_pair hg happ))
  refine isPolyTime_foldlCtx (isPolyTime_const (false, 0, [])) hStep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 10) ?_
  intro k done rem
  have hmem : (bitEncode (popMem k done).2.2).length ≤ (bitEncode done).length :=
    popMem_bitEncode_le k done
  have hg : (bitEncode (popMem k done).2.1).length ≤ (bitEncode done).length := by
    let B := (bitEncode done).length
    have hgen : ∀ (xs acc : List (ℕ × ℕ)) (f : Bool) (g : ℕ),
        (bitEncode g).length ≤ B →
        (∀ e ∈ xs, (bitEncode e.2).length ≤ B) →
        (bitEncode (xs.foldl (popMemStep k) (f, g, acc)).2.1).length ≤ B := by
      intro xs; induction xs with
      | nil => intro acc f g hg _; exact hg
      | cons e xs ih =>
        intro acc f g hg hxs
        rw [List.foldl_cons]; unfold popMemStep; dsimp only
        split_ifs
        · exact ih acc true e.2 (hxs e (List.mem_cons_self ..)) (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        · exact ih (acc ++ [e]) f g hg (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
    apply hgen done [] false 0 (Nat.zero_le _)
    intro e he
    have h1 := elem_bitEncode_le_list_bitEncode he
    rw [bitEncode_prod_length] at h1; omega
  change (bitEncode (popMem k done)).length ≤ _
  simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length, bitEncode_pair_length,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    bitEncode_pair_length, bitEncode_list_append_length]
  omega
def flatStep (prog : FlatProg) (fs : FlatState) : FlatState :=
  if fs.1.1 then fs
  else
    let ins := prog.getD fs.2.1 []
    let kind := ins.getD 0 0
    if decide (kind = 0) then ((true, false), (0, fs.2.2))
    else if decide (kind = 1) then ((true, true), (0, fs.2.2))
    else if decide (kind = 2) then
      ((false, false), (ins.getD 3 0, [(ins.getD 1 0, ins.getD 2 0)] ++ fs.2.2))
    else if decide (kind = 3) then
      let pm := popMem (ins.getD 1 0) fs.2.2
      if pm.1 then ((false, false), (ins.tail.tail.tail.getD pm.2.1 0, pm.2.2))
      else ((false, false), (ins.getD 2 0, pm.2.2))
    else if decide (kind = 4) then
      ((false, false), (ins.getD 1 0, fs.2.2))
    else ((true, false), (0, fs.2.2))
def runFlatM (prog : FlatProg) (mem0 : List (ℕ × ℕ)) (ticks : List Bool) : Bool :=
  let fin := ticks.foldl (fun fs _ => flatStep prog fs) ((false, false), (0, mem0))
  fin.1.1 && fin.1.2
private lemma list_nat_getD_bitEncode_le (ns : List ℕ) (i : ℕ) :
    (bitEncode (ns.getD i 0)).length ≤ (bitEncode ns).length := by
  by_cases h : i < ns.length
  · have hmem : ns.getD i 0 ∈ ns := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact List.getElem_mem h
    exact elem_bitEncode_le_list_bitEncode hmem
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _
private lemma flatProg_ins_bitEncode_le (prog : FlatProg) (st : ℕ) :
    (bitEncode (prog.getD st [])).length ≤ (bitEncode prog).length := by
  by_cases h : st < prog.length
  · have hmem : prog.getD st [] ∈ prog := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact List.getElem_mem h
    exact elem_bitEncode_le_list_bitEncode hmem
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _
private lemma list_tail_bitEncode_le {α : Type} [BitstringEncoding α] (xs : List α) :
    (bitEncode xs.tail).length ≤ (bitEncode xs).length := by
  cases xs with
  | nil => simp
  | cons x xs =>
    change (bitEncode xs).length ≤ (bitEncode ([x] ++ xs)).length
    rw [bitEncode_list_append_length]; omega
private lemma flatStep_size (prog : FlatProg) (fs : FlatState)
    (hst : (bitEncode fs.2.1).length ≤ (bitEncode prog).length) :
    (bitEncode (flatStep prog fs).2.1).length ≤ (bitEncode prog).length ∧
    (bitEncode (flatStep prog fs).2.2).length ≤
      (bitEncode fs.2.2).length + 6 * (bitEncode prog).length + 4 := by
  have hins := flatProg_ins_bitEncode_le prog fs.2.1
  have h0 : (bitEncode (0 : ℕ)).length = 0 := rfl
  have h1 := le_trans (list_nat_getD_bitEncode_le (prog.getD fs.2.1 []) 1) hins
  have h2 := le_trans (list_nat_getD_bitEncode_le (prog.getD fs.2.1 []) 2) hins
  have h3 := le_trans (list_nat_getD_bitEncode_le (prog.getD fs.2.1 []) 3) hins
  have hp : (bitEncode [((prog.getD fs.2.1 []).getD 1 0, (prog.getD fs.2.1 []).getD 2 0)]).length ≤
      6 * (bitEncode prog).length + 4 := by
    change (delimit (bitEncode _) ++ []).length ≤ _
    rw [List.append_nil, length_delimit, bitEncode_pair_length]; omega
  unfold flatStep; dsimp only
  split_ifs
  · exact ⟨hst, by omega⟩
  · exact ⟨by rw [h0]; exact Nat.zero_le _, by dsimp only; omega⟩
  · exact ⟨by rw [h0]; exact Nat.zero_le _, by dsimp only; omega⟩
  · refine ⟨h3, ?_⟩; dsimp only; rw [bitEncode_list_append_length]; omega
  · refine ⟨?_, by dsimp only; have := popMem_bitEncode_le ((prog.getD fs.2.1 []).getD 1 0) fs.2.2; omega⟩
    exact le_trans (list_nat_getD_bitEncode_le _ _)
      (le_trans (list_tail_bitEncode_le _) (le_trans (list_tail_bitEncode_le _)
        (le_trans (list_tail_bitEncode_le _) hins)))
  · exact ⟨h2, by dsimp only; have := popMem_bitEncode_le ((prog.getD fs.2.1 []).getD 1 0) fs.2.2; omega⟩
  · exact ⟨h1, by dsimp only; omega⟩
  · exact ⟨by rw [h0]; exact Nat.zero_le _, by dsimp only; omega⟩
lemma isPolyTime_runFlatM :
    IsPolyTime (fun p : (FlatProg × List (ℕ × ℕ)) × List Bool => runFlatM p.1.1 p.1.2 p.2) := by
  have hStep : IsPolyTime (fun q : ((FlatProg × List (ℕ × ℕ)) × FlatState) × Bool =>
      flatStep q.1.1.1 q.1.2) := by
    have hprog := isPolyTime_comp (isPolyTime_comp
      (isPolyTime_fst (α := (FlatProg × List (ℕ × ℕ)) × FlatState) (β := Bool)) isPolyTime_fst) isPolyTime_fst
    have hfs := isPolyTime_comp
      (isPolyTime_fst (α := (FlatProg × List (ℕ × ℕ)) × FlatState) (β := Bool)) isPolyTime_snd
    have hhalted := isPolyTime_comp (isPolyTime_comp hfs isPolyTime_fst) isPolyTime_fst
    have hst := isPolyTime_comp (isPolyTime_comp hfs isPolyTime_snd) isPolyTime_fst
    have hmem := isPolyTime_comp (isPolyTime_comp hfs isPolyTime_snd) isPolyTime_snd
    have hins := isPolyTime_comp (isPolyTime_pair hprog hst) (isPolyTime_listGetD ([] : List ℕ))
    have hkind := isPolyTime_comp (isPolyTime_pair hins (isPolyTime_const 0)) (isPolyTime_listGetD 0)
    have ha1 := isPolyTime_comp (isPolyTime_pair hins (isPolyTime_const 1)) (isPolyTime_listGetD 0)
    have ha2 := isPolyTime_comp (isPolyTime_pair hins (isPolyTime_const 2)) (isPolyTime_listGetD 0)
    have ha3 := isPolyTime_comp (isPolyTime_pair hins (isPolyTime_const 3)) (isPolyTime_listGetD 0)
    have honSym := isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hins isPolyTime_listTail) isPolyTime_listTail)
      isPolyTime_listTail
    have mkEq (c : ℕ) := isPolyTime_comp (isPolyTime_pair hkind (isPolyTime_const c)) isPolyTime_eqNat
    have hpushMem := isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp (isPolyTime_pair ha1 ha2) isPolyTime_singleton) hmem)
      isPolyTime_append
    have hpm := isPolyTime_comp (isPolyTime_pair ha1 hmem) isPolyTime_popMem
    have hpm1 := isPolyTime_comp hpm isPolyTime_fst
    have hpmG := isPolyTime_comp (isPolyTime_comp hpm isPolyTime_snd) isPolyTime_fst
    have hpmM := isPolyTime_comp (isPolyTime_comp hpm isPolyTime_snd) isPolyTime_snd
    have hpopNext := isPolyTime_comp (isPolyTime_pair honSym hpmG) (isPolyTime_listGetD 0)
    exact isPolyTime_ite hhalted hfs
      (isPolyTime_ite (mkEq 0)
        (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair (isPolyTime_const 0) hmem))
        (isPolyTime_ite (mkEq 1)
          (isPolyTime_pair (isPolyTime_const (true, true)) (isPolyTime_pair (isPolyTime_const 0) hmem))
          (isPolyTime_ite (mkEq 2)
            (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair ha3 hpushMem))
            (isPolyTime_ite (mkEq 3)
              (isPolyTime_ite hpm1
                (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair hpopNext hpmM))
                (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair ha2 hpmM)))
              (isPolyTime_ite (mkEq 4)
                (isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair ha1 hmem))
                (isPolyTime_pair (isPolyTime_const (true, false)) (isPolyTime_pair (isPolyTime_const 0) hmem)))))))
  have hInit : IsPolyTime (fun a : FlatProg × List (ℕ × ℕ) => ((false, false), (0, a.2))) :=
    isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair (isPolyTime_const 0) isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (FlatProg × List (ℕ × ℕ)) × List Bool =>
      p.2.foldl (fun fs _ => flatStep p.1.1 fs) ((false, false), (0, p.1.2))) := by
    refine isPolyTime_foldlCtx hInit hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 12 * Polynomial.X + Polynomial.C 20) ?_
    intro ⟨prog, mem0⟩ done rem
    have hloop : ∀ (ts : List Bool) (fs : FlatState),
        (bitEncode fs.2.1).length ≤ (bitEncode prog).length →
        let r := ts.foldl (fun s _ => flatStep prog s) fs
        (bitEncode r.2.1).length ≤ (bitEncode prog).length ∧
        (bitEncode r.2.2).length ≤
          (bitEncode fs.2.2).length + ts.length * (6 * (bitEncode prog).length + 4) := by
      intro ts; induction ts with
      | nil => intro fs hst; simp [hst]
      | cons _ ts ih =>
        intro fs hst
        obtain ⟨h1, h2⟩ := flatStep_size prog fs hst
        obtain ⟨r1, r2⟩ := ih (flatStep prog fs) h1
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul] at r1 r2 ⊢
        exact ⟨r1, by omega⟩
    obtain ⟨h1, h2⟩ := hloop done ((false, false), (0, mem0)) (Nat.zero_le _)
    simp only [bitEncode_prod_length, bitEncode_pair_length, bitEncode_bool_length]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      bitEncode_pair_length, bitEncode_list_append_length, bitEncode_listBool_length]
    nlinarith
  exact poly_and
    (isPolyTime_comp (isPolyTime_comp hFold isPolyTime_fst) isPolyTime_fst)
    (isPolyTime_comp (isPolyTime_comp hFold isPolyTime_fst) isPolyTime_snd)
end FlatMachine
section UnivAlg
def decodeWitness (i : List Bool) : List Bool :=
  (i.reverse.dropWhile (fun b => !b)).tail.reverse
lemma decodeWitness_length_le {N : ℕ} (hN : 1 ≤ N) {i : List Bool} (hi : i.length = N) :
    (decodeWitness i).length ≤ N - 1 := by
  unfold decodeWitness
  have h1 : (i.reverse.dropWhile (fun b => !b)).length ≤ i.reverse.length :=
    List.Sublist.length_le (List.dropWhile_sublist _)
  rw [List.length_reverse, hi] at h1
  rw [List.length_reverse]
  cases h : i.reverse.dropWhile (fun b => !b) with
  | nil => simp
  | cons x xs => rw [h] at h1; simp only [List.tail_cons, List.length_cons] at h1 ⊢; omega
lemma decodeWitness_encode {N : ℕ} {w : List Bool} (hw : w.length ≤ N - 1) :
    let i := w ++ [true] ++ List.replicate (N - 1 - w.length) false
    (1 ≤ N → i.length = N) ∧ decodeWitness i = w := by
  intro i
  constructor
  · intro hN; simp [i]; omega
  · unfold decodeWitness
    have hrev : i.reverse = List.replicate (N - 1 - w.length) false ++ true :: w.reverse := by
      simp [i, List.reverse_append, List.append_assoc]
    have hdw : ∀ (k : ℕ) (rest : List Bool),
        (List.replicate k false ++ true :: rest).dropWhile (fun b => !b) = true :: rest := by
      intro k; induction k with
      | zero => intro rest; simp
      | succ k ih => intro rest; simp [List.replicate_succ, ih]
    rw [hrev, hdw, List.tail_cons, List.reverse_reverse]
def makeInitMem (x w : List Bool) : List (ℕ × ℕ) :=
  x.map (fun b => (0, if b then 1 else 0)) ++ w.map (fun b => (0, if b then 3 else 2))
def univAlg (p : List Bool × List Bool) : List Bool :=
  let bits := extractPayload p.1
  let s1 := splitDelimit bits
  let s2 := splitDelimit s1.2
  let prog := parseLLNat s1.1
  let x := s2.1
  let ticks := s2.2
  let w := decodeWitness p.2
  if runFlatM prog (makeInitMem x w) ticks then [true] else []
lemma univAlg_polyTime : PolyTimePairFun univAlg := by
  apply polyTimePairFun_of_isPolyTime
  have hq := isPolyTime_fst (α := List Bool) (β := List Bool)
  have hi := isPolyTime_snd (α := List Bool) (β := List Bool)
  have hbits := isPolyTime_comp hq isPolyTime_extractPayload
  have hs1 := isPolyTime_comp hbits isPolyTime_splitDelimit
  have hs2 := isPolyTime_comp (isPolyTime_comp hs1 isPolyTime_snd) isPolyTime_splitDelimit
  have hprog := isPolyTime_comp (isPolyTime_comp hs1 isPolyTime_fst) isPolyTime_parseLLNat
  have hx := isPolyTime_comp hs2 isPolyTime_fst
  have hticks := isPolyTime_comp hs2 isPolyTime_snd
  have hdw : IsPolyTime decodeWitness := by
    convert isPolyTime_comp
      (isPolyTime_comp
        (isPolyTime_comp isPolyTime_listReverse
          (isPolyTime_listDropWhile (poly_not isPolyTime_id)))
        isPolyTime_listTail)
      isPolyTime_listReverse using 1
    funext x; rfl
  have hw := isPolyTime_comp hi hdw
  have hmapX : IsPolyTime (fun xs : List Bool => xs.map (fun b => ((0 : ℕ), if b then 1 else 0))) :=
    isPolyTime_map (isPolyTime_pair (isPolyTime_const 0)
      (isPolyTime_ite isPolyTime_id (isPolyTime_const 1) (isPolyTime_const 0)))
  have hmapW : IsPolyTime (fun xs : List Bool => xs.map (fun b => ((0 : ℕ), if b then 3 else 2))) :=
    isPolyTime_map (isPolyTime_pair (isPolyTime_const 0)
      (isPolyTime_ite isPolyTime_id (isPolyTime_const 3) (isPolyTime_const 2)))
  have hmem := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp hx hmapX) (isPolyTime_comp hw hmapW))
    isPolyTime_append
  have hrun := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hprog hmem) hticks) isPolyTime_runFlatM
  exact isPolyTime_ite hrun (isPolyTime_const [true]) (isPolyTime_const [])
end UnivAlg
section CompileFinTM2
private lemma flatStep_halted (prog : FlatProg) (ans : Bool) (st : ℕ) (mem : List (ℕ × ℕ)) :
    flatStep prog ((true, ans), (st, mem)) = ((true, ans), (st, mem)) := rfl
private lemma flatStep_0 {prog : FlatProg} {st : ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = [0]) :
    flatStep prog ((false, false), (st, mem)) = ((true, false), (0, mem)) := by
  unfold flatStep; rw [h]; rfl
private lemma flatStep_1 {prog : FlatProg} {st : ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = [1]) :
    flatStep prog ((false, false), (st, mem)) = ((true, true), (0, mem)) := by
  unfold flatStep; rw [h]; rfl
private lemma flatStep_2 {prog : FlatProg} {st k g nxt : ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = [2, k, g, nxt]) :
    flatStep prog ((false, false), (st, mem)) = ((false, false), (nxt, (k, g) :: mem)) := by
  unfold flatStep; rw [h]; rfl
private lemma flatStep_3_empty {prog : FlatProg} {st k onE : ℕ} {tbl : List ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = 3 :: k :: onE :: tbl) (hp : (popMem k mem).1 = false) :
    flatStep prog ((false, false), (st, mem)) = ((false, false), (onE, (popMem k mem).2.2)) := by
  unfold flatStep; rw [h]
  simp only [List.getD_cons_zero, List.getD_cons_succ,
    Bool.false_eq_true, ↓reduceIte, show decide (3 = 0) = false by decide,
    show decide (3 = 1) = false by decide, show decide (3 = 2) = false by decide,
    decide_true, hp]
private lemma flatStep_3_some {prog : FlatProg} {st k onE : ℕ} {tbl : List ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = 3 :: k :: onE :: tbl) (hp : (popMem k mem).1 = true) :
    flatStep prog ((false, false), (st, mem)) = ((false, false), (tbl.getD (popMem k mem).2.1 0, (popMem k mem).2.2)) := by
  unfold flatStep; rw [h]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
    Bool.false_eq_true, ↓reduceIte, show decide (3 = 0) = false by decide,
    show decide (3 = 1) = false by decide, show decide (3 = 2) = false by decide,
    decide_true, hp]
private lemma flatStep_4 {prog : FlatProg} {st nxt : ℕ} {mem : List (ℕ × ℕ)}
    (h : prog.getD st [] = [4, nxt]) :
    flatStep prog ((false, false), (st, mem)) = ((false, false), (nxt, mem)) := by
  unfold flatStep; rw [h]; rfl
private def stmtSubs {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | s@(.push _ _ q) => s :: stmtSubs q
  | s@(.peek _ _ q) => s :: stmtSubs q
  | s@(.pop _ _ q) => s :: stmtSubs q
  | s@(.load _ q) => s :: stmtSubs q
  | s@(.branch _ q₁ q₂) => s :: (stmtSubs q₁ ++ stmtSubs q₂)
  | s@(.goto _) => [s]
  | s@(.halt) => [s]
private lemma mem_stmtSubs_self {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (s : TM2.Stmt Γ Λ σ) : s ∈ stmtSubs s := by
  cases s <;> simp [stmtSubs]
private lemma stmtSubs_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Γ k} {q : TM2.Stmt Γ Λ σ} :
    ∀ {t : TM2.Stmt Γ Λ σ}, .push k f q ∈ stmtSubs t → q ∈ stmtSubs t := by
  intro t; induction t with
  | push _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h; exact Or.inr (mem_stmtSubs_self _)
    · exact Or.inr (ih h)
  | peek _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | pop _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | load _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | branch _ t₁ t₂ ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append]; rintro (h | h | h)
    · cases h
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | goto _ => simp [stmtSubs]
  | halt => simp [stmtSubs]
private lemma stmtSubs_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Option (Γ k) → σ} {q : TM2.Stmt Γ Λ σ} :
    ∀ {t : TM2.Stmt Γ Λ σ}, .pop k f q ∈ stmtSubs t → q ∈ stmtSubs t := by
  intro t; induction t with
  | push _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | peek _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | pop _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h; exact Or.inr (mem_stmtSubs_self _)
    · exact Or.inr (ih h)
  | load _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | branch _ t₁ t₂ ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append]; rintro (h | h | h)
    · cases h
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | goto _ => simp [stmtSubs]
  | halt => simp [stmtSubs]
private lemma stmtSubs_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {k : K} {f : σ → Option (Γ k) → σ} {q : TM2.Stmt Γ Λ σ} :
    ∀ {t : TM2.Stmt Γ Λ σ}, .peek k f q ∈ stmtSubs t → q ∈ stmtSubs t := by
  intro t; induction t with
  | push _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | peek _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h; exact Or.inr (mem_stmtSubs_self _)
    · exact Or.inr (ih h)
  | pop _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | load _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | branch _ t₁ t₂ ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append]; rintro (h | h | h)
    · cases h
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | goto _ => simp [stmtSubs]
  | halt => simp [stmtSubs]
private lemma stmtSubs_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {f : σ → σ} {q : TM2.Stmt Γ Λ σ} :
    ∀ {t : TM2.Stmt Γ Λ σ}, .load f q ∈ stmtSubs t → q ∈ stmtSubs t := by
  intro t; induction t with
  | push _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | peek _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | pop _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact Or.inr (ih h)
  | load _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h; exact Or.inr (mem_stmtSubs_self _)
    · exact Or.inr (ih h)
  | branch _ t₁ t₂ ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append]; rintro (h | h | h)
    · cases h
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | goto _ => simp [stmtSubs]
  | halt => simp [stmtSubs]
private lemma stmtSubs_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {p : σ → Bool} {q₁ q₂ : TM2.Stmt Γ Λ σ} :
    ∀ {t : TM2.Stmt Γ Λ σ}, .branch p q₁ q₂ ∈ stmtSubs t → q₁ ∈ stmtSubs t ∧ q₂ ∈ stmtSubs t := by
  intro t; induction t with
  | push _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩
  | peek _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩
  | pop _ _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩
  | load _ t' ih =>
    simp only [stmtSubs, List.mem_cons]; rintro (h | h)
    · cases h
    · exact ⟨Or.inr (ih h).1, Or.inr (ih h).2⟩
  | branch _ t₁ t₂ ih₁ ih₂ =>
    simp only [stmtSubs, List.mem_cons, List.mem_append]; rintro (h | h | h)
    · cases h; exact ⟨Or.inr (Or.inl (mem_stmtSubs_self _)), Or.inr (Or.inr (mem_stmtSubs_self _))⟩
    · exact ⟨Or.inr (Or.inl (ih₁ h).1), Or.inr (Or.inl (ih₁ h).2)⟩
    · exact ⟨Or.inr (Or.inr (ih₂ h).1), Or.inr (Or.inr (ih₂ h).2)⟩
  | goto _ => simp [stmtSubs]
  | halt => simp [stmtSubs]
private def stmtSteps {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtSteps q
  | .peek _ _ q => 2 + stmtSteps q
  | .pop _ _ q => 1 + stmtSteps q
  | .load _ q => 1 + stmtSteps q
  | .branch _ q₁ q₂ => 1 + max (stmtSteps q₁) (stmtSteps q₂)
  | .goto _ => 1
  | .halt => 1
private def tmMaxSubSteps (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtSteps (tm.m l)
private def inSymIdx : Bool ⊕ Bool → Fin 4
  | .inl false => 0
  | .inl true => 1
  | .inr false => 2
  | .inr true => 3
private def inSymEquiv : (Bool ⊕ Bool) ≃ Fin 4 where
  toFun := inSymIdx
  invFun
    | 0 => .inl false
    | 1 => .inl true
    | 2 => .inr false
    | 3 => .inr true
  left_inv x := by rcases x with b | b <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl
private structure CompiledTM (V : List Bool × List Bool → Bool) where
  cV : TM2ComputableInPolyTime encodePair Computability.encodeBool V
  hfin : ∀ k, Finite (cV.tm.Γ k)
open Classical in
private noncomputable def compileVerifier {V : List Bool × List Bool → Bool}
    (cV : TM2ComputableInPolyTime encodePair Computability.encodeBool V)
    (hfin : ∀ k, Finite (cV.tm.Γ k)) :
    ∃ (prog : FlatProg) (C : ℕ),
      ∀ (x w : List Bool) (T : ℕ),
        C * (cV.time.eval (x.length + w.length) + 1) + 5 ≤ T →
        runFlatM prog (makeInitMem x w) (List.replicate T true) = V (x, w) := by
  let tm := cV.tm
  let eK0 : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  have hkPos : 0 < Fintype.card tm.K := Fintype.card_pos_iff.2 ⟨tm.k₀⟩
  let zK : Fin (Fintype.card tm.K) := ⟨0, hkPos⟩
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := eK0.trans (Equiv.swap (eK0 tm.k₀) zK)
  have heK0 : (eK tm.k₀).val = 0 := by simp [eK, zK]
  haveI : ∀ k : tm.K, Fintype (tm.Γ k) := fun k => @Fintype.ofFinite _ (hfin k)
  let nΓ : tm.K → ℕ := fun k => if k = tm.k₀ then 4 else Fintype.card (tm.Γ k)
  let eΓ : ∀ k : tm.K, tm.Γ k ≃ Fin (nΓ k) := fun k =>
    if h : k = tm.k₀ then
      (Equiv.cast (by subst h; rfl)).trans
        ((cV.inputAlphabet.trans inSymEquiv).trans (finCongr (by simp [nΓ, h])))
    else
      (Fintype.equivFin (tm.Γ k)).trans (finCongr (by simp [nΓ, h]))
  have heΓ0 : ∀ s : Bool ⊕ Bool, (eΓ tm.k₀ (cV.inputAlphabet.invFun s)).val = (inSymIdx s).val := by
    intro s; simp [eΓ, inSymEquiv]
  let SubT := {s : TM2.Stmt tm.Γ tm.Λ tm.σ // ∃ l : tm.Λ, s ∈ stmtSubs (tm.m l)}
  let SubIdx := Σ l : tm.Λ, Fin (stmtSubs (tm.m l)).length
  let Node :=
    (SubIdx × tm.σ) ⊕
    (Σ k : tm.K, Fin (nΓ k) × SubIdx × tm.σ) ⊕
    Fin 4
  haveI : Fintype Node := inferInstance
  let nNode := Fintype.card Node
  let eN0 : Node ≃ Fin nNode := Fintype.equivFin Node
  let startIdx : SubIdx := ⟨tm.main, ⟨0, by cases hm : tm.m tm.main <;> simp [stmtSubs]⟩⟩
  let startNode : Node := Sum.inl (startIdx, tm.initialState)
  have hNodePos : 0 < nNode := Fintype.card_pos_iff.2 ⟨startNode⟩
  let zN : Fin nNode := ⟨0, hNodePos⟩
  let eN : Node ≃ Fin nNode := eN0.trans (Equiv.swap (eN0 startNode) zN)
  have heN0 : (eN startNode).val = 0 := by simp [eN, zN]
  let idxOf (l : tm.Λ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ stmtSubs (tm.m l)) : SubIdx :=
    ⟨l, ⟨(stmtSubs (tm.m l)).idxOf q, List.idxOf_lt_length_iff.2 hq⟩⟩
  have hidxOf_get : ∀ l q (hq : q ∈ stmtSubs (tm.m l)),
      (stmtSubs (tm.m l))[(idxOf l q hq).2.val]'(idxOf l q hq).2.isLt = q := by
    intro l q hq; exact List.getElem_idxOf _
  let headIdx (l : tm.Λ) : SubIdx := ⟨l, ⟨0, by cases hm : tm.m l <;> simp [stmtSubs]⟩⟩
  have hheadIdx_get : ∀ l, (stmtSubs (tm.m l))[(headIdx l).2.val]'(headIdx l).2.isLt = tm.m l := by
    intro l
    have hgen : ∀ (s : TM2.Stmt tm.Γ tm.Λ tm.σ) (hpos : 0 < (stmtSubs s).length),
        (stmtSubs s)[0]'hpos = s := fun s => by cases s <;> intro _ <;> rfl
    exact hgen (tm.m l) (headIdx l).2.isLt
  let compileStmt (l : tm.Λ) (v : tm.σ) :
      (s : TM2.Stmt tm.Γ tm.Λ tm.σ) → s ∈ stmtSubs (tm.m l) → List ℕ
    | .push k f q, hsMem =>
      have hq : q ∈ stmtSubs (tm.m l) := stmtSubs_push hsMem
      [2, (eK k).val, (eΓ k (f v)).val, (eN (Sum.inl (idxOf l q hq, v))).val]
    | .pop k f q, hsMem =>
      have hq : q ∈ stmtSubs (tm.m l) := stmtSubs_pop hsMem
      3 :: (eK k).val :: (eN (Sum.inl (idxOf l q hq, f v none))).val ::
        List.ofFn (fun g : Fin (nΓ k) => (eN (Sum.inl (idxOf l q hq, f v (some ((eΓ k).symm g))))).val)
    | .peek k f q, hsMem =>
      have hq : q ∈ stmtSubs (tm.m l) := stmtSubs_peek hsMem
      3 :: (eK k).val :: (eN (Sum.inl (idxOf l q hq, f v none))).val ::
        List.ofFn (fun g : Fin (nΓ k) =>
          (eN (Sum.inr (Sum.inl ⟨k, g, idxOf l q hq, f v (some ((eΓ k).symm g))⟩))).val)
    | .load f q, hsMem =>
      have hq : q ∈ stmtSubs (tm.m l) := stmtSubs_load hsMem
      [4, (eN (Sum.inl (idxOf l q hq, f v))).val]
    | .branch p q₁ q₂, hsMem =>
      have hq12 : q₁ ∈ stmtSubs (tm.m l) ∧ q₂ ∈ stmtSubs (tm.m l) := stmtSubs_branch hsMem
      [4, if p v then (eN (Sum.inl (idxOf l q₁ hq12.1, v))).val else (eN (Sum.inl (idxOf l q₂ hq12.2, v))).val]
    | .goto f, _ =>
      [4, (eN (Sum.inl (headIdx (f v), v))).val]
    | .halt, _ =>
      [4, (eN (Sum.inr (Sum.inr 0))).val]
  let compileNode : Node → List ℕ
    | Sum.inl (⟨l, i⟩, v) =>
      compileStmt l v ((stmtSubs (tm.m l))[i.val]'i.isLt) (List.getElem_mem i.isLt)
    | Sum.inr (Sum.inl ⟨k, g, sub, v⟩) =>
      [2, (eK k).val, g.val, (eN (Sum.inl (sub, v))).val]
    | Sum.inr (Sum.inr 0) =>
      3 :: (eK tm.k₁).val :: (eN (Sum.inr (Sum.inr 3))).val ::
        List.ofFn (fun g : Fin (nΓ tm.k₁) =>
          if g = eΓ tm.k₁ (cV.outputAlphabet.invFun true) then (eN (Sum.inr (Sum.inr 1))).val
          else (eN (Sum.inr (Sum.inr 3))).val)
    | Sum.inr (Sum.inr 1) =>
      3 :: (eK tm.k₁).val :: (eN (Sum.inr (Sum.inr 2))).val ::
        List.ofFn (fun _ : Fin (nΓ tm.k₁) => (eN (Sum.inr (Sum.inr 3))).val)
    | Sum.inr (Sum.inr 2) => [1]
    | Sum.inr (Sum.inr 3) => [0]
  have hcompile_idx : ∀ l q (hq : q ∈ stmtSubs (tm.m l)) v,
      compileNode (Sum.inl (idxOf l q hq, v)) = compileStmt l v q hq := by
    intro l q hq v
    dsimp only [compileNode, idxOf]
    have hgen : ∀ (s1 s2 : TM2.Stmt tm.Γ tm.Λ tm.σ) (h1 : s1 ∈ stmtSubs (tm.m l))
        (h2 : s2 ∈ stmtSubs (tm.m l)), s1 = s2 → compileStmt l v s1 h1 = compileStmt l v s2 h2 := by
      rintro s1 _ h1 h2 rfl; rfl
    exact hgen _ _ _ _ (List.getElem_idxOf _)
  let prog : FlatProg := List.ofFn (fun j : Fin nNode => compileNode (eN.symm j))
  have hprog_get : ∀ nd : Node, prog.getD (eN nd).val [] = compileNode nd := by
    intro nd
    simp only [prog, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eN nd).isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta, Equiv.symm_apply_apply]
  let memRep (mem : List (ℕ × ℕ)) (S : ∀ k : tm.K, List (tm.Γ k)) : Prop :=
    ∀ k : tm.K, readStack mem (eK k).val = (S k).map (fun g => (eΓ k g).val)
  have hstayHalted : ∀ (t : ℕ) (ans : Bool) (st : ℕ) (mem : List (ℕ × ℕ)),
      (List.replicate t true).foldl (fun fs _ => flatStep prog fs) ((true, ans), (st, mem)) =
        ((true, ans), (st, mem)) := by
    intro t; induction t with
    | zero => intro ans st mem; rfl
    | succ t ih =>
      intro ans st mem
      rw [List.replicate_succ, List.foldl_cons, flatStep_halted]
      exact ih ans st mem
  have hsimAux : ∀ (l : tm.Λ) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (hq : q ∈ stmtSubs (tm.m l))
      (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (mem : List (ℕ × ℕ)),
      memRep mem S →
      ∃ (d : ℕ) (mem' : List (ℕ × ℕ)),
        d ≤ stmtSteps q ∧
        memRep mem' (TM2.stepAux q v S).stk ∧
        (List.replicate d true).foldl (fun fs _ => flatStep prog fs)
          ((false, false), ((eN (Sum.inl (idxOf l q hq, v))).val, mem)) =
        ((false, false),
          ((eN (match (TM2.stepAux q v S).l with
            | some l' => Sum.inl (headIdx l', (TM2.stepAux q v S).var)
            | none => Sum.inr (Sum.inr 0))).val, mem')) := by
    intro l q; induction q with
    | push k f q ih =>
      intro hq v S mem hrep
      have hq' : q ∈ stmtSubs (tm.m l) := stmtSubs_push hq
      have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.push k f q) hq, v))).val, mem)) =
          ((false, false), ((eN (Sum.inl (idxOf l q hq', v))).val, ((eK k).val, (eΓ k (f v)).val) :: mem)) :=
        flatStep_2 (by rw [hprog_get, hcompile_idx l (.push k f q) hq v])
      have hrep' : memRep (((eK k).val, (eΓ k (f v)).val) :: mem) (Function.update S k (f v :: S k)) := by
        intro k'
        have hkrep := hrep k'
        by_cases hk : k' = k
        · subst hk
          simp only [readStack, List.filter_cons, decide_true, List.map_cons, Function.update_self]
          exact congrArg _ hkrep
        · have hne : (eK k).val ≠ (eK k').val := fun h => hk (eK.injective (Fin.ext h)).symm
          simp only [readStack, List.filter_cons, hne, decide_false, Function.update_of_ne hk]
          exact hkrep
      obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' v (Function.update S k (f v :: S k)) _ hrep'
      refine ⟨d + 1, mem', by simp [stmtSteps]; omega, hrepFin, ?_⟩
      rw [List.replicate_succ, List.foldl_cons, hstep]; exact hfold
    | pop k f q ih =>
      intro hq v S mem hrep
      have hq' : q ∈ stmtSubs (tm.m l) := stmtSubs_pop hq
      cases hSk : S k with
      | nil =>
        have hpm := (popMem_spec (eK k).val mem).1 (by rw [hrep k, hSk]; rfl)
        have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.pop k f q) hq, v))).val, mem)) =
            ((false, false), ((eN (Sum.inl (idxOf l q hq', f v none))).val, mem)) := by
          rw [flatStep_3_empty (by rw [hprog_get, hcompile_idx l (.pop k f q) hq v]) (by rw [hpm])]
          simp only [hpm]
        have hupd : Function.update S k ([] : List (tm.Γ k)) = S := by
          funext k'; by_cases hk : k' = k
          · subst hk; simp [hSk]
          · simp [hk]
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' (f v none) S mem hrep
        refine ⟨d + 1, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hSk, hupd] using hrepFin, ?_⟩
        rw [List.replicate_succ, List.foldl_cons, hstep]
        simpa [TM2.stepAux, hSk, hupd] using hfold
      | cons g rest =>
        obtain ⟨hpm1, hpmG, hpmRk, hpmRo⟩ :=
          (popMem_spec (eK k).val mem).2 (eΓ k g).val (rest.map (fun a => (eΓ k a).val))
            (by rw [hrep k, hSk]; rfl)
        let mem1 := (popMem (eK k).val mem).2.2
        have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.pop k f q) hq, v))).val, mem)) =
            ((false, false), ((eN (Sum.inl (idxOf l q hq', f v (some g)))).val, mem1)) := by
          rw [flatStep_3_some (by rw [hprog_get, hcompile_idx l (.pop k f q) hq v]) hpm1]
          simp only [hpmG, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eΓ k g).isLt,
            ↓reduceDIte, Option.getD_some, Fin.eta, Equiv.symm_apply_apply, mem1]
        have hrep1 : memRep mem1 (Function.update S k rest) := by
          intro k'
          by_cases hk : k' = k
          · subst hk; simp only [mem1, Function.update_self]; exact hpmRk
          · have hne : (eK k').val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h))
            simp only [mem1, Function.update_of_ne hk]; rw [hpmRo _ hne]; exact hrep k'
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' (f v (some g)) (Function.update S k rest) mem1 hrep1
        refine ⟨d + 1, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hSk] using hrepFin, ?_⟩
        rw [List.replicate_succ, List.foldl_cons, hstep]
        simpa [TM2.stepAux, hSk] using hfold
    | peek k f q ih =>
      intro hq v S mem hrep
      have hq' : q ∈ stmtSubs (tm.m l) := stmtSubs_peek hq
      cases hSk : S k with
      | nil =>
        have hpm := (popMem_spec (eK k).val mem).1 (by rw [hrep k, hSk]; rfl)
        have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.peek k f q) hq, v))).val, mem)) =
            ((false, false), ((eN (Sum.inl (idxOf l q hq', f v none))).val, mem)) := by
          rw [flatStep_3_empty (by rw [hprog_get, hcompile_idx l (.peek k f q) hq v]) (by rw [hpm])]
          simp only [hpm]
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' (f v none) S mem hrep
        refine ⟨d + 1, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hSk] using hrepFin, ?_⟩
        rw [List.replicate_succ, List.foldl_cons, hstep]
        simpa [TM2.stepAux, hSk] using hfold
      | cons g rest =>
        obtain ⟨hpm1, hpmG, hpmRk, hpmRo⟩ :=
          (popMem_spec (eK k).val mem).2 (eΓ k g).val (rest.map (fun a => (eΓ k a).val))
            (by rw [hrep k, hSk]; rfl)
        let mem1 := (popMem (eK k).val mem).2.2
        let midNode : Node := Sum.inr (Sum.inl ⟨k, eΓ k g, idxOf l q hq', f v (some g)⟩)
        have hstep1 : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.peek k f q) hq, v))).val, mem)) =
            ((false, false), ((eN midNode).val, mem1)) := by
          rw [flatStep_3_some (by rw [hprog_get, hcompile_idx l (.peek k f q) hq v]) hpm1]
          simp only [hpmG, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eΓ k g).isLt,
            ↓reduceDIte, Option.getD_some, Fin.eta, Equiv.symm_apply_apply, mem1, midNode]
        let mem2 := ((eK k).val, (eΓ k g).val) :: mem1
        have hstep2 : flatStep prog ((false, false), ((eN midNode).val, mem1)) =
            ((false, false), ((eN (Sum.inl (idxOf l q hq', f v (some g)))).val, mem2)) :=
          flatStep_2 (by rw [hprog_get])
        have hrep2 : memRep mem2 S := by
          intro k'
          by_cases hk : k' = k
          · subst hk
            simp only [mem2, readStack, List.filter_cons, decide_true, List.map_cons, hSk]
            exact congrArg _ hpmRk
          · have hne : (eK k).val ≠ (eK k').val := fun h => hk (eK.injective (Fin.ext h)).symm
            have hne' : (eK k').val ≠ (eK k).val := Ne.symm hne
            simp only [mem2, readStack, List.filter_cons, hne, decide_false]
            change readStack mem1 (eK k').val = _
            rw [hpmRo _ hne']; exact hrep k'
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' (f v (some g)) S mem2 hrep2
        refine ⟨d + 2, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hSk] using hrepFin, ?_⟩
        rw [show d + 2 = (d + 1) + 1 by omega, List.replicate_succ, List.foldl_cons, hstep1,
          List.replicate_succ, List.foldl_cons, hstep2]
        simpa [TM2.stepAux, hSk] using hfold
    | load f q ih =>
      intro hq v S mem hrep
      have hq' : q ∈ stmtSubs (tm.m l) := stmtSubs_load hq
      have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.load f q) hq, v))).val, mem)) =
          ((false, false), ((eN (Sum.inl (idxOf l q hq', f v))).val, mem)) :=
        flatStep_4 (by rw [hprog_get, hcompile_idx l (.load f q) hq v])
      obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih hq' (f v) S mem hrep
      refine ⟨d + 1, mem', by simp [stmtSteps]; omega, hrepFin, ?_⟩
      rw [List.replicate_succ, List.foldl_cons, hstep]; exact hfold
    | branch p q₁ q₂ ih₁ ih₂ =>
      intro hq v S mem hrep
      have hq12 : q₁ ∈ stmtSubs (tm.m l) ∧ q₂ ∈ stmtSubs (tm.m l) := stmtSubs_branch hq
      cases hpv : p v with
      | true =>
        have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.branch p q₁ q₂) hq, v))).val, mem)) =
            ((false, false), ((eN (Sum.inl (idxOf l q₁ hq12.1, v))).val, mem)) :=
          flatStep_4 (by rw [hprog_get, hcompile_idx l (.branch p q₁ q₂) hq v]; simp only [compileStmt, hpv, ↓reduceIte])
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih₁ hq12.1 v S mem hrep
        refine ⟨d + 1, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hpv] using hrepFin, ?_⟩
        rw [List.replicate_succ, List.foldl_cons, hstep]; simpa [TM2.stepAux, hpv] using hfold
      | false =>
        have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.branch p q₁ q₂) hq, v))).val, mem)) =
            ((false, false), ((eN (Sum.inl (idxOf l q₂ hq12.2, v))).val, mem)) :=
          flatStep_4 (by rw [hprog_get, hcompile_idx l (.branch p q₁ q₂) hq v]; simp only [compileStmt, hpv, Bool.false_eq_true, ↓reduceIte])
        obtain ⟨d, mem', hd, hrepFin, hfold⟩ := ih₂ hq12.2 v S mem hrep
        refine ⟨d + 1, mem', by simp [stmtSteps]; omega, by simpa [TM2.stepAux, hpv] using hrepFin, ?_⟩
        rw [List.replicate_succ, List.foldl_cons, hstep]; simpa [TM2.stepAux, hpv] using hfold
    | goto f =>
      intro hq v S mem hrep
      have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l (.goto f) hq, v))).val, mem)) =
          ((false, false), ((eN (Sum.inl (headIdx (f v), v))).val, mem)) :=
        flatStep_4 (by rw [hprog_get, hcompile_idx l (.goto f) hq v])
      refine ⟨1, mem, by simp [stmtSteps], hrep, ?_⟩
      simpa [TM2.stepAux] using hstep
    | halt =>
      intro hq v S mem hrep
      have hstep : flatStep prog ((false, false), ((eN (Sum.inl (idxOf l .halt hq, v))).val, mem)) =
          ((false, false), ((eN (Sum.inr (Sum.inr 0))).val, mem)) :=
        flatStep_4 (by rw [hprog_get, hcompile_idx l .halt hq v])
      refine ⟨1, mem, by simp [stmtSteps], hrep, ?_⟩
      simpa [TM2.stepAux] using hstep
  let C : ℕ := tmMaxSubSteps tm + 1
  have hsimSteps : ∀ (s : ℕ) (c c' : tm.Cfg) (mem : List (ℕ × ℕ)),
      (flip bind tm.step)^[s] (some c) = some c' →
      c'.l = none →
      memRep mem c.stk →
      ∃ (d : ℕ) (mem' : List (ℕ × ℕ)),
        d ≤ C * s ∧
        memRep mem' c'.stk ∧
        (List.replicate d true).foldl (fun fs _ => flatStep prog fs)
          ((false, false),
            ((eN (match c.l with
              | some l => Sum.inl (headIdx l, c.var)
              | none => Sum.inr (Sum.inr 0))).val, mem)) =
        ((false, false), ((eN (Sum.inr (Sum.inr 0))).val, mem')) := by
    intro s; induction s with
    | zero =>
      intro c c' mem h hc' hrep
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      exact ⟨0, mem, by simp, hrep, by simp [hc']⟩
    | succ s ih =>
      intro ⟨cl, cv, cS⟩ c' mem h hc' hrep
      rw [Function.iterate_succ_apply] at h
      cases cl with
      | none =>
        change (flip bind tm.step)^[s] none = some c' at h
        rw [iterate_bind_none] at h; cases h
      | some l =>
        change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) cv cS)) = some c' at h
        have hheadEq : idxOf l (tm.m l) (mem_stmtSubs_self (tm.m l)) = headIdx l := by
          have : (stmtSubs (tm.m l)).idxOf (tm.m l) = 0 := by
            cases hm : tm.m l <;> simp [stmtSubs, List.idxOf_cons_self]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext this))
        obtain ⟨d1, mem1, hd1, hrep1, hf1⟩ := hsimAux l (tm.m l) (mem_stmtSubs_self (tm.m l)) cv cS mem hrep
        rw [hheadEq] at hf1
        obtain ⟨d2, mem2, hd2, hrep2, hf2⟩ := ih (TM2.stepAux (tm.m l) cv cS) c' mem1 h hc' hrep1
        have hleC : stmtSteps (tm.m l) ≤ C := by
          have : stmtSteps (tm.m l) ≤ tmMaxSubSteps tm :=
            Finset.le_sup (f := fun l : tm.Λ => stmtSteps (tm.m l)) (Finset.mem_univ l)
          omega
        refine ⟨d1 + d2, mem2, by rw [Nat.mul_succ]; omega, hrep2, ?_⟩
        rw [List.replicate_add, List.foldl_append, hf1, hf2]
  have hcheckOut : ∀ (b : Bool) (mem : List (ℕ × ℕ)),
      readStack mem (eK tm.k₁).val = [(eΓ tm.k₁ (cV.outputAlphabet.invFun b)).val] →
      ∃ (d : ℕ) (mem' : List (ℕ × ℕ)),
        d ≤ 3 ∧
        (List.replicate d true).foldl (fun fs _ => flatStep prog fs)
          ((false, false), ((eN (Sum.inr (Sum.inr 0))).val, mem)) =
        ((true, b), (0, mem')) := by
    intro b mem hstk
    obtain ⟨hpm1, hpmG, hpmRk, _⟩ := (popMem_spec (eK tm.k₁).val mem).2 _ [] hstk
    let mem1 := (popMem (eK tm.k₁).val mem).2.2
    cases b with
    | true =>
      have hs1 : flatStep prog ((false, false), ((eN (Sum.inr (Sum.inr 0))).val, mem)) =
          ((false, false), ((eN (Sum.inr (Sum.inr 1))).val, mem1)) := by
        rw [flatStep_3_some (by rw [hprog_get]) hpm1]
        simp only [hpmG, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          (eΓ tm.k₁ (cV.outputAlphabet.invFun true)).isLt, ↓reduceDIte, Option.getD_some, Fin.eta,
          ↓reduceIte, mem1]
      have hpm2 := (popMem_spec (eK tm.k₁).val mem1).1 hpmRk
      have hs2 : flatStep prog ((false, false), ((eN (Sum.inr (Sum.inr 1))).val, mem1)) =
          ((false, false), ((eN (Sum.inr (Sum.inr 2))).val, mem1)) := by
        rw [flatStep_3_empty (by rw [hprog_get]) (by rw [hpm2])]
        simp only [hpm2]
      have hs3 : flatStep prog ((false, false), ((eN (Sum.inr (Sum.inr 2))).val, mem1)) =
          ((true, true), (0, mem1)) := flatStep_1 (by rw [hprog_get])
      refine ⟨3, mem1, le_rfl, ?_⟩
      simp only [List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil, hs1, hs2, hs3]
    | false =>
      have hne : eΓ tm.k₁ (cV.outputAlphabet.invFun false) ≠ eΓ tm.k₁ (cV.outputAlphabet.invFun true) := by
        intro h; have := cV.outputAlphabet.symm.injective ((eΓ tm.k₁).injective h); cases this
      have hs1 : flatStep prog ((false, false), ((eN (Sum.inr (Sum.inr 0))).val, mem)) =
          ((false, false), ((eN (Sum.inr (Sum.inr 3))).val, mem1)) := by
        rw [flatStep_3_some (by rw [hprog_get]) hpm1]
        simp only [hpmG, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          (eΓ tm.k₁ (cV.outputAlphabet.invFun false)).isLt, ↓reduceDIte, Option.getD_some, Fin.eta,
          hne, ↓reduceIte, mem1]
      have hs2 : flatStep prog ((false, false), ((eN (Sum.inr (Sum.inr 3))).val, mem1)) =
          ((true, false), (0, mem1)) := flatStep_0 (by rw [hprog_get])
      refine ⟨2, mem1, by decide, ?_⟩
      simp only [List.replicate_succ, List.replicate_zero, List.foldl_cons, List.foldl_nil, hs1, hs2]
  refine ⟨prog, C, fun x w T hT => ?_⟩
  let eo := cV.outputsFun (x, w)
  have hinitRep : memRep (makeInitMem x w)
      (initList tm (List.map cV.inputAlphabet.invFun (encodePair (x, w)))).stk := by
    intro k
    by_cases hk : k = tm.k₀
    · subst hk
      have hmk : makeInitMem x w = (encodePair (x, w)).map (fun s => (0, (inSymIdx s).val)) := by
        unfold makeInitMem encodePair
        rw [List.map_append, List.map_map, List.map_map]
        congr 1
        · congr 1; funext b; cases b <;> rfl
        · congr 1; funext b; cases b <;> rfl
      have hinit0 : (initList tm (List.map cV.inputAlphabet.invFun (encodePair (x, w)))).stk tm.k₀ =
          List.map cV.inputAlphabet.invFun (encodePair (x, w)) := by simp [initList]
      rw [heK0, hmk, hinit0, readStack, List.filter_map, List.map_map, List.map_map]
      simp only [Function.comp_def, decide_true, List.filter_true]
      apply List.map_congr_left; intro s _; exact (heΓ0 s).symm
    · have hne : (0 : ℕ) ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext (by omega))).symm
      have hfilt : (makeInitMem x w).filter (fun p => decide (p.1 = (eK k).val)) = [] := by
        unfold makeInitMem
        rw [List.filter_append, List.filter_map, List.filter_map]
        simp only [Function.comp_def, hne, decide_false, List.filter_false, List.map_nil, List.append_nil]
      simp [readStack, hfilt, initList, hk]
  obtain ⟨d1, mem1, hd1, hrep1, hf1⟩ := hsimSteps eo.steps
    (initList tm (List.map cV.inputAlphabet.invFun (encodePair (x, w))))
    (haltList tm (List.map cV.outputAlphabet.invFun (Computability.encodeBool (V (x, w)))))
    (makeInitMem x w) eo.evals_in_steps rfl hinitRep
  have hstk1 : readStack mem1 (eK tm.k₁).val = [(eΓ tm.k₁ (cV.outputAlphabet.invFun (V (x, w)))).val] := by
    rw [hrep1 tm.k₁]; simp [haltList, Computability.encodeBool]
  obtain ⟨d2, mem2, hd2, hf2⟩ := hcheckOut (V (x, w)) mem1 hstk1
  have hlenPair : (encodePair (x, w)).length = x.length + w.length := by simp [encodePair]
  have hdTot : d1 + d2 ≤ T := by
    have hsteps : eo.steps ≤ cV.time.eval (x.length + w.length) := by
      simpa [hlenPair] using eo.steps_le_m
    have hmul : C * eo.steps ≤ C * (cV.time.eval (x.length + w.length) + 1) :=
      Nat.mul_le_mul_left C (by omega)
    omega
  have hstart : (eN (match (initList tm (List.map cV.inputAlphabet.invFun (encodePair (x, w)))).l with
      | some l => Sum.inl (headIdx l, (initList tm (List.map cV.inputAlphabet.invFun (encodePair (x, w)))).var)
      | none => Sum.inr (Sum.inr 0))).val = 0 := by
    simpa [initList, startNode, startIdx, headIdx] using heN0
  rw [hstart] at hf1
  unfold runFlatM
  rw [show T = (d1 + d2) + (T - (d1 + d2)) by omega, List.replicate_add, List.foldl_append,
    List.replicate_add, List.foldl_append, hf1, hf2, hstayHalted]
  simp
end CompileFinTM2
section UnivSimTM
private structure UnivSim (M : OracleTM2) where
  cQ : FinTM2
  inQ : cQ.Γ cQ.k₀ ≃ Bool
  outQ : cQ.Γ cQ.k₁ ≃ Bool
private abbrev UnivSim.K' {M : OracleTM2} (U : UnivSim M) : Type := M.tm.K ⊕ U.cQ.K ⊕ Fin 2
private abbrev UnivSim.Γ' {M : OracleTM2} (U : UnivSim M) : U.K' → Type
  | .inl k => M.tm.Γ k
  | .inr (.inl kq) => U.cQ.Γ kq
  | .inr (.inr _) => Bool
private abbrev UnivSim.Λ' {M : OracleTM2} (U : UnivSim M) : Type := M.tm.Λ ⊕ U.cQ.Λ ⊕ Fin 5
private abbrev UnivSim.σ' {M : OracleTM2} (U : UnivSim M) : Type := M.tm.σ × U.cQ.σ × Option Bool
private def UnivSim.liftM {M : OracleTM2} (U : UnivSim M) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → TM2.Stmt U.Γ' U.Λ' U.σ'
  | .push k f q => .push (.inl k) (fun v => f v.1) (U.liftM q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (U.liftM q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (U.liftM q)
  | .load f q => .load (fun v => (f v.1, v.2)) (U.liftM q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (U.liftM q₁) (U.liftM q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .halt
private def UnivSim.liftQ {M : OracleTM2} (U : UnivSim M) :
    TM2.Stmt U.cQ.Γ U.cQ.Λ U.cQ.σ → TM2.Stmt U.Γ' U.Λ' U.σ'
  | .push k f q => .push (.inr (.inl k)) (fun v => f v.2.1) (U.liftQ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (U.liftQ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (U.liftQ q)
  | .load f q => .load (fun v => (v.1, f v.2.1, v.2.2)) (U.liftQ q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (U.liftQ q₁) (U.liftQ q₂)
  | .goto f => .goto (fun v => .inr (.inl (f v.2.1)))
  | .halt => .goto (fun _ => .inr (.inr 1))
open Classical in
private noncomputable def UnivSim.stmt {M : OracleTM2} (U : UnivSim M) :
    U.Λ' → TM2.Stmt U.Γ' U.Λ' U.σ'
  | .inl l =>
    if l = M.ask then .goto (fun _ => .inr (.inr 0))
    else U.liftM (M.tm.m l)
  | .inr (.inl lq) => U.liftQ (U.cQ.m lq)
  | .inr (.inr 0) =>
    .pop (.inl M.kq) (fun v o => (v.1, v.2.1, o.map M.queryBit))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inl U.cQ.k₀)) (fun v => U.inQ.invFun (v.2.2.getD false))
          (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr (.inr 0))))
        (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr (.inl U.cQ.main))))
  | .inr (.inr 1) =>
    .pop (.inr (.inl U.cQ.k₁)) (fun v o => (v.1, v.2.1, o.map U.outQ.toFun))
      (.branch (fun v => v.2.2.isSome)
        (.push (.inr (.inr 0)) (fun v => v.2.2.getD false)
          (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr (.inr 1))))
        (.load (fun v => (v.1, v.2.1, none)) (.goto fun _ => .inr (.inr 2))))
  | .inr (.inr 2) => .halt
  | .inr (.inr 3) =>
    .pop (.inr (.inr 1)) (fun v _ => (v.1, v.2.1, none)) (.goto fun _ => .inl M.yes)
  | .inr (.inr 4) =>
    .goto (fun _ => .inl M.no)
private noncomputable abbrev UnivSim.tm' {M : OracleTM2} (U : UnivSim M) : FinTM2 where
  K := U.K'
  k₀ := .inl M.tm.k₀
  k₁ := .inl M.tm.k₁
  Γ := U.Γ'
  Λ := U.Λ'
  main := .inl M.tm.main
  σ := U.σ'
  initialState := (M.tm.initialState, U.cQ.initialState, none)
  kFin := @instFintypeSum _ _ M.tm.kFin (@instFintypeSum _ _ U.cQ.kFin inferInstance)
  kDecidableEq := @instDecidableEqSum _ _ M.tm.kDecidableEq (@instDecidableEqSum _ _ U.cQ.kDecidableEq inferInstance)
  ΛFin := @instFintypeSum _ _ M.tm.ΛFin (@instFintypeSum _ _ U.cQ.ΛFin inferInstance)
  σFin := @instFintypeProd _ _ M.tm.σFin (@instFintypeProd _ _ U.cQ.σFin inferInstance)
  Γk₀Fin := M.tm.Γk₀Fin
  m := U.stmt
private noncomputable abbrev UnivSim.M' {M : OracleTM2} (U : UnivSim M) : OracleTM2 where
  tm := U.tm'
  inSym := M.inSym
  outBit := M.outBit
  kq := .inr (.inr 0)
  queryBit := id
  ka := .inr (.inr 1)
  ansSym := id
  ask := .inr (.inr 2)
  yes := .inr (.inr 3)
  no := .inr (.inr 4)
private def UnivSim.mkS {M : OracleTM2} (U : UnivSim M)
    (SM : ∀ k, List (M.tm.Γ k)) (SQ : ∀ k, List (U.cQ.Γ k)) (sKq sKa : List Bool) :
    ∀ k : U.K', List (U.Γ' k)
  | .inl k => SM k
  | .inr (.inl kq) => SQ kq
  | .inr (.inr 0) => sKq
  | .inr (.inr 1) => sKa
private def emptyQ {M : OracleTM2} (U : UnivSim M) : ∀ k : U.cQ.K, List (U.cQ.Γ k) := fun _ => []
private lemma univSim_stepAux_liftM {M : OracleTM2} (U : UnivSim M)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) :
    TM2.stepAux (U.liftM q) (v, U.cQ.initialState, none) (U.mkS SM (emptyQ U) [] []) =
      let r := TM2.stepAux q v SM
      ⟨r.l.map Sum.inl, (r.var, U.cQ.initialState, none), U.mkS r.stk (emptyQ U) [] []⟩ := by
  induction q generalizing v SM with
  | push k f q ih =>
    simp only [UnivSim.liftM, TM2.stepAux]
    have hupd : Function.update (U.mkS SM (emptyQ U) [] []) (.inl k)
        (f v :: U.mkS SM (emptyQ U) [] [] (.inl k)) =
        U.mkS (Function.update SM k (f v :: SM k)) (emptyQ U) [] [] := by
      funext x; rcases x with km | kq | j
      · by_cases h : km = k <;> simp [UnivSim.mkS, h]
      · simp [UnivSim.mkS]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [hupd]; exact ih v _
  | peek _ _ _ ih => simp only [UnivSim.liftM, TM2.stepAux, UnivSim.mkS]; exact ih _ SM
  | pop k f q ih =>
    simp only [UnivSim.liftM, TM2.stepAux]
    have hupd : Function.update (U.mkS SM (emptyQ U) [] []) (.inl k)
        (U.mkS SM (emptyQ U) [] [] (.inl k)).tail =
        U.mkS (Function.update SM k (SM k).tail) (emptyQ U) [] [] := by
      funext x; rcases x with km | kq | j
      · by_cases h : km = k <;> simp [UnivSim.mkS, h]
      · simp [UnivSim.mkS]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [UnivSim.liftM, TM2.stepAux]; exact ih _ SM
  | branch p _ _ ih₁ ih₂ =>
    simp only [UnivSim.liftM, TM2.stepAux]; cases p v
    · simp only [Bool.cond_false]; exact ih₂ v SM
    · simp only [Bool.cond_true]; exact ih₁ v SM
  | goto _ => rfl
  | halt => rfl
private lemma univSim_stepAux_liftQ {M : OracleTM2} (U : UnivSim M)
    (vM : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k))
    (q : TM2.Stmt U.cQ.Γ U.cQ.Λ U.cQ.σ) (vQ : U.cQ.σ) (SQ : ∀ k, List (U.cQ.Γ k)) :
    TM2.stepAux (U.liftQ q) (vM, vQ, none) (U.mkS SM SQ [] []) =
      let r := TM2.stepAux q vQ SQ
      ⟨some (match r.l with | some lq => .inr (.inl lq) | none => .inr (.inr 1)),
       (vM, r.var, none), U.mkS SM r.stk [] []⟩ := by
  induction q generalizing vQ SQ with
  | push k f q ih =>
    simp only [UnivSim.liftQ, TM2.stepAux]
    have hupd : Function.update (U.mkS SM SQ [] []) (.inr (.inl k))
        (f vQ :: U.mkS SM SQ [] [] (.inr (.inl k))) =
        U.mkS SM (Function.update SQ k (f vQ :: SQ k)) [] [] := by
      funext x; rcases x with km | kq | j
      · simp [UnivSim.mkS]
      · by_cases h : kq = k <;> simp [UnivSim.mkS, h]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [hupd]; exact ih vQ _
  | peek _ _ _ ih => simp only [UnivSim.liftQ, TM2.stepAux, UnivSim.mkS]; exact ih _ SQ
  | pop k f q ih =>
    simp only [UnivSim.liftQ, TM2.stepAux]
    have hupd : Function.update (U.mkS SM SQ [] []) (.inr (.inl k))
        (U.mkS SM SQ [] [] (.inr (.inl k))).tail =
        U.mkS SM (Function.update SQ k (SQ k).tail) [] [] := by
      funext x; rcases x with km | kq | j
      · simp [UnivSim.mkS]
      · by_cases h : kq = k <;> simp [UnivSim.mkS, h]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [UnivSim.liftQ, TM2.stepAux]; exact ih _ SQ
  | branch p _ _ ih₁ ih₂ =>
    simp only [UnivSim.liftQ, TM2.stepAux]; cases p vQ
    · simp only [Bool.cond_false]; exact ih₂ vQ SQ
    · simp only [Bool.cond_true]; exact ih₁ vQ SQ
  | goto _ => rfl
  | halt => rfl
private lemma univSim_simQ {M : OracleTM2} (U : UnivSim M)
    (R' : ℕ → List Bool → Option (List Bool))
    (vM : M.tm.σ) (SM : ∀ k, List (M.tm.Γ k)) (cnt : ℕ)
    (s : ℕ) (c c' : U.cQ.Cfg)
    (heval : (flip bind U.cQ.step)^[s] (some c) = some c') :
    (flip Option.bind (U.M'.step R'))^[s]
      (some (⟨some (match c.l with | some lq => .inr (.inl lq) | none => .inr (.inr 1)),
        (vM, c.var, none), U.mkS SM c.stk [] []⟩, cnt)) =
    some (⟨some (match c'.l with | some lq => .inr (.inl lq) | none => .inr (.inr 1)),
      (vM, c'.var, none), U.mkS SM c'.stk [] []⟩, cnt) := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢; rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply] at heval ⊢
    rcases c with ⟨_ | lq, vQ, SQ⟩
    · change (flip bind U.cQ.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind U.cQ.step)^[s] (some (TM2.stepAux (U.cQ.m lq) vQ SQ)) = some c' at heval
      have hstep : U.M'.step R' (⟨some (.inr (.inl lq)), (vM, vQ, none), U.mkS SM SQ [] []⟩, cnt) =
          some (⟨some (match (TM2.stepAux (U.cQ.m lq) vQ SQ).l with
            | some lq' => .inr (.inl lq') | none => .inr (.inr 1)),
            (vM, (TM2.stepAux (U.cQ.m lq) vQ SQ).var, none),
            U.mkS SM (TM2.stepAux (U.cQ.m lq) vQ SQ).stk [] []⟩, cnt) := by
        unfold OracleTM2.step; dsimp only
        have hne : (some (.inr (.inl lq)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
        simp only [hne, ↓reduceIte]
        change (some (TM2.stepAux (U.liftQ (U.cQ.m lq)) _ _)).map _ = _
        rw [univSim_stepAux_liftQ]; rfl
      rw [opt_flip_bind_some]; dsimp only
      rw [hstep]; exact ih _ heval
private lemma univSim_moveIn {M : OracleTM2} (U : UnivSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (vM : M.tm.σ) (cnt : ℕ) :
    ∀ (qs : List (M.tm.Γ M.kq)) (SM : ∀ k, List (M.tm.Γ k)) (acc : List Bool),
      SM M.kq = qs →
      (flip Option.bind (U.M'.step R'))^[qs.length + 1]
        (some (⟨some (.inr (.inr 0)), (vM, U.cQ.initialState, none),
          U.mkS SM (Function.update (emptyQ U) U.cQ.k₀ (acc.map U.inQ.invFun)) [] []⟩, cnt)) =
      some (⟨some (.inr (.inl U.cQ.main)), (vM, U.cQ.initialState, none),
        U.mkS (Function.update SM M.kq [])
          (Function.update (emptyQ U) U.cQ.k₀ ((qs.reverse.map M.queryBit ++ acc).map U.inQ.invFun)) [] []⟩, cnt) := by
  intro qs; induction qs with
  | nil =>
    intro SM acc hq
    simp only [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some]
    unfold OracleTM2.step; dsimp only
    have hne : (some (.inr (.inr 0)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
    simp only [hne, ↓reduceIte]
    change some (TM2.stepAux (U.stmt (.inr (.inr 0))) _ _, cnt) = _
    congr 1; simp only [UnivSim.stmt, TM2.stepAux, UnivSim.mkS, hq, List.head?_nil, Option.map_none,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.map_nil, List.nil_append]
    congr 1; congr 1; funext x; rcases x with km | kq | j
    · by_cases h : km = M.kq <;> simp [UnivSim.mkS, h, hq]
    · simp [UnivSim.mkS]
    · fin_cases j <;> simp [UnivSim.mkS]
  | cons a qs ih =>
    intro SM acc hq
    let SM1 := Function.update SM M.kq qs
    have hs : U.M'.step R' (⟨some (.inr (.inr 0)), (vM, U.cQ.initialState, none),
        U.mkS SM (Function.update (emptyQ U) U.cQ.k₀ (acc.map U.inQ.invFun)) [] []⟩, cnt) =
      some (⟨some (.inr (.inr 0)), (vM, U.cQ.initialState, none),
        U.mkS SM1 (Function.update (emptyQ U) U.cQ.k₀ ((M.queryBit a :: acc).map U.inQ.invFun)) [] []⟩, cnt) := by
      unfold OracleTM2.step; dsimp only
      have hne : (some (.inr (.inr 0)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
      simp only [hne, ↓reduceIte]
      change some (TM2.stepAux (U.stmt (.inr (.inr 0))) _ _, cnt) = _
      congr 1; simp only [UnivSim.stmt, TM2.stepAux, UnivSim.mkS, hq, List.head?_cons, Option.map_some,
        Option.isSome_some, Bool.cond_true, Option.getD_some, List.tail_cons, List.map_cons]
      congr 1; congr 1; funext x; rcases x with km | kq | j
      · by_cases h : km = M.kq <;> simp [UnivSim.mkS, SM1, h]
      · by_cases h : kq = U.cQ.k₀
        · subst h; simp [UnivSim.mkS]
        · simp [UnivSim.mkS, h]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some]
    rw [hs]
    have hrec := ih SM1 (M.queryBit a :: acc) (by simp [SM1])
    have hupd : Function.update SM1 M.kq [] = Function.update SM M.kq [] := by simp [SM1]
    simpa [hupd, List.reverse_cons, List.map_append, List.append_assoc] using hrec
private lemma univSim_moveOut {M : OracleTM2} (U : UnivSim M)
    (R' : ℕ → List Bool → Option (List Bool)) (vM : M.tm.σ)
    (SM : ∀ k, List (M.tm.Γ k)) (cnt : ℕ) :
    ∀ (ys acc : List Bool),
      (flip Option.bind (U.M'.step R'))^[ys.length + 1]
        (some (⟨some (.inr (.inr 1)), (vM, U.cQ.initialState, none),
          U.mkS SM (Function.update (emptyQ U) U.cQ.k₁ (ys.map U.outQ.invFun)) acc []⟩, cnt)) =
      some (⟨some (.inr (.inr 2)), (vM, U.cQ.initialState, none),
        U.mkS SM (emptyQ U) (ys.reverse ++ acc) []⟩, cnt) := by
  intro ys; induction ys with
  | nil =>
    intro acc
    simp only [List.length_nil, zero_add, Function.iterate_one, opt_flip_bind_some]
    unfold OracleTM2.step; dsimp only
    have hne : (some (.inr (.inr 1)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
    simp only [hne, ↓reduceIte]
    change some (TM2.stepAux (U.stmt (.inr (.inr 1))) _ _, cnt) = _
    congr 1; simp only [UnivSim.stmt, TM2.stepAux, UnivSim.mkS, List.map_nil, Function.update_self,
      List.head?_nil, Option.map_none, Option.isSome_none, Bool.cond_false, List.tail_nil,
      List.reverse_nil, List.nil_append]
    congr 1; congr 1; funext x; rcases x with km | kq | j
    · simp [UnivSim.mkS]
    · by_cases h : kq = U.cQ.k₁
      · subst h; simp [UnivSim.mkS, emptyQ]
      · simp [UnivSim.mkS, h, emptyQ]
    · fin_cases j <;> simp [UnivSim.mkS]
  | cons b ys ih =>
    intro acc
    have hs : U.M'.step R' (⟨some (.inr (.inr 1)), (vM, U.cQ.initialState, none),
        U.mkS SM (Function.update (emptyQ U) U.cQ.k₁ ((b :: ys).map U.outQ.invFun)) acc []⟩, cnt) =
      some (⟨some (.inr (.inr 1)), (vM, U.cQ.initialState, none),
        U.mkS SM (Function.update (emptyQ U) U.cQ.k₁ (ys.map U.outQ.invFun)) (b :: acc) []⟩, cnt) := by
      unfold OracleTM2.step; dsimp only
      have hne : (some (.inr (.inr 1)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
      simp only [hne, ↓reduceIte]
      change some (TM2.stepAux (U.stmt (.inr (.inr 1))) _ _, cnt) = _
      congr 1; simp only [UnivSim.stmt, TM2.stepAux, UnivSim.mkS, List.map_cons, Function.update_self,
        List.head?_cons, Option.map_some, Equiv.apply_symm_apply, Option.isSome_some, Bool.cond_true,
        Option.getD_some, List.tail_cons]
      congr 1; congr 1; funext x; rcases x with km | kq | j
      · simp [UnivSim.mkS]
      · by_cases h : kq = U.cQ.k₁
        · subst h; simp [UnivSim.mkS]
        · simp [UnivSim.mkS, h]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, opt_flip_bind_some]
    rw [hs]
    simpa [List.reverse_cons, List.append_assoc] using ih (b :: acc)
open Classical in
theorem conj2 :
    ∃ alg : List Bool × List Bool → List Bool, PolyTimePairFun alg ∧
      PNP ⊆ OracleClass (massivelyParallelSite alg) := by
  refine ⟨univAlg, univAlg_polyTime, ?_⟩
  intro L ⟨A, hA, hL⟩
  rcases hA with ⟨V, pV, ⟨cV, hVfin⟩, hVspec⟩
  obtain ⟨prog, C, hprog⟩ := compileVerifier cV hVfin
  let pN : Polynomial ℕ := pV + Polynomial.C 1
  let pT : Polynomial ℕ :=
    Polynomial.C C * (cV.time.comp (Polynomial.X + pV) + Polynomial.C 1) + Polynomial.C 5
  let progBits : List Bool := delimit (encLLNat prog)
  let mkQ : List Bool → List Bool := fun x =>
    encQuestion (pN.eval x.length)
      (payloadCircuit (progBits ++ delimit x ++ List.replicate (pT.eval x.length) true))
  have hmkQ_poly : IsPolyTime mkQ := by
    have hbits : IsPolyTime (fun x : List Bool =>
        progBits ++ delimit x ++ List.replicate (pT.eval x.length) true) :=
      isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_pair (isPolyTime_const progBits) poly_delimit) isPolyTime_append)
          (isPolyTime_replicatePoly pT))
        isPolyTime_append
    have hgateMap : IsPolyTime (fun bs : List Bool =>
        bs.flatMap (fun b => [true, b, false, false, false, false])) := by
      convert isPolyTime_flatMap
        (isPolyTime_ite isPolyTime_id
          (isPolyTime_const [true, true, false, false, false, false])
          (isPolyTime_const [true, false, false, false, false, false])) using 1
      funext bs; congr 1; funext b; cases b <;> rfl
    have hbody := isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp hbits hgateMap)
        (isPolyTime_const [false, false, true, true, false, false]))
      isPolyTime_append
    have hpref := isPolyTime_comp
      (isPolyTime_pair (isPolyTime_replicatePoly pN) (isPolyTime_const [false]))
      isPolyTime_append
    convert isPolyTime_comp (isPolyTime_pair hpref hbody) isPolyTime_append using 1
    funext x
    simp only [mkQ, encQuestion_payloadCircuit_eq, List.append_assoc, List.singleton_append]
  obtain ⟨cQ, hQfin⟩ := tm2_poly_comp (tm2_poly_comp tm2_raw_to_bitEncode hmkQ_poly) tm2_bitEncode_to_raw
  have hcQ_eq : (fun x => id (id (mkQ x))) = mkQ := rfl
  have hSite_spec : ∀ (x : List Bool) (r : Option (List Bool)),
      r ∈ massivelyParallelSite univAlg (mkQ x) →
      r = if x ∈ A then some [true] else none := by
    intro x r hr
    have hN1 : 1 ≤ pN.eval x.length := by simp [pN]
    have hsb : sizeBound (mkQ x) = pN.eval x.length := by
      unfold mkQ sizeBound encQuestion
      have htw : ∀ k rest, (List.replicate k true ++ false :: rest).takeWhile (· = true) =
          List.replicate k true := fun k rest => by
        induction k with
        | zero => simp
        | succ k ih => simp [List.replicate_succ, ih]
      rw [htw, List.length_replicate]
    have halg_eval : ∀ i : List Bool, i.length = pN.eval x.length →
        univAlg (mkQ x, i) = if V (x, decodeWitness i) then [true] else [] := by
      intro i hi
      unfold univAlg
      simp only [mkQ, extractPayload_encQuestion, progBits, List.append_assoc,
        splitDelimit_delimit, parseLLNat_encLLNat]
      have hwlen : (decodeWitness i).length ≤ pV.eval x.length := by
        have := decodeWitness_length_le hN1 hi
        simp only [pN, Polynomial.eval_add, Polynomial.eval_C] at this; omega
      have hTge : C * (cV.time.eval (x.length + (decodeWitness i).length) + 1) + 5 ≤
          pT.eval x.length := by
        have hmono := poly_eval_mono cV.time (Nat.add_le_add_left hwlen x.length)
        simp only [pT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_X]
        have := Nat.mul_le_mul_left C (Nat.add_le_add_right hmono 1)
        omega
      rw [hprog x (decodeWitness i) (pT.eval x.length) hTge]
    by_cases hxA : x ∈ A
    · rw [if_pos hxA]
      obtain ⟨w, hwlen, hVw⟩ := (hVspec x).1 hxA
      let i0 := w ++ [true] ++ List.replicate (pN.eval x.length - 1 - w.length) false
      have hi0 : i0.length = pN.eval x.length ∧ decodeWitness i0 = w := by
        have hw' : w.length ≤ pN.eval x.length - 1 := by
          simp only [pN, Polynomial.eval_add, Polynomial.eval_C]; omega
        have h := decodeWitness_encode hw'
        exact ⟨h.1 hN1, h.2⟩
      rcases hr with ⟨a, rfl, hans, i, hilen, rfl⟩ | ⟨rfl, hnone⟩
      · rw [hsb] at hilen
        rw [halg_eval i hilen] at hans ⊢
        cases hVi : V (x, decodeWitness i)
        · rw [hVi] at hans; exact absurd hans (not_isAnswer_payloadCircuit_nil hN1 _)
        · rfl
      · exfalso
        have h1 := hnone i0 (by rw [hsb]; exact hi0.1)
        rw [halg_eval i0 hi0.1, hi0.2, hVw] at h1
        exact h1 (isAnswer_payloadCircuit_true hN1 _)
    · rw [if_neg hxA]
      rcases hr with ⟨a, rfl, hans, i, hilen, rfl⟩ | ⟨rfl, _⟩
      · exfalso
        rw [hsb] at hilen
        have hwlen : (decodeWitness i).length ≤ pV.eval x.length := by
          have := decodeWitness_length_le hN1 hilen
          simp only [pN, Polynomial.eval_add, Polynomial.eval_C] at this; omega
        have hVf : V (x, decodeWitness i) = false := by
          cases h : V (x, decodeWitness i)
          · rfl
          · exact absurd ((hVspec x).2 ⟨decodeWitness i, hwlen, h⟩) hxA
        rw [halg_eval i hilen, hVf] at hans
        exact not_isAnswer_payloadCircuit_nil hN1 _ hans
      · rfl
  rcases hL with ⟨M, pM, hMfin, hM⟩
  let U : UnivSim M := ⟨cQ.tm, cQ.inputAlphabet, cQ.outputAlphabet⟩
  let Qpoly : Polynomial ℕ := Polynomial.X + pM * Polynomial.C (maxPushes M.tm)
  let outPoly : Polynomial ℕ := Qpoly + cQ.time.comp Qpoly * Polynomial.C (maxPushes cQ.tm)
  let stepCost : Polynomial ℕ := Qpoly + cQ.time.comp Qpoly + outPoly + Polynomial.C 10
  let totalPoly : Polynomial ℕ := pM * stepCost
  refine ⟨U.M', totalPoly, ?_, ?_⟩
  · intro k; rcases k with km | kq | j
    · exact hMfin km
    · exact hQfin kq
    · exact inferInstance
  · intro R' hR' x
    let Rbool : ℕ → List Bool → Option (List Bool) := fun _ q => if q ∈ A then some [] else none
    have hRbool : ∀ k q, Rbool k q ∈ boolOracle A q := fun _ _ => rfl
    obtain ⟨n, hn, cFin, hevalM, hlFin, houtFin⟩ := hM Rbool hRbool x
    have hRbool_len : ∀ k q a, Rbool k q = some a → a.length ≤ q.length := by
      intro k q a h; dsimp only [Rbool] at h; split_ifs at h; cases h; exact Nat.zero_le _
    have hinit_sum : (∑ k : M.tm.K, ((M.init x).1.stk k).length) = x.length := by
      unfold OracleTM2.init initList; dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M.tm.k₀)]
      have h0 : (∑ k ∈ Finset.univ.erase M.tm.k₀,
          (@dite (List (M.tm.Γ k)) (k = M.tm.k₀) (M.tm.kDecidableEq k M.tm.k₀)
            (fun h => by rw [h]; exact x.map M.inSym) (fun _ => [])).length) = 0 := by
        apply Finset.sum_eq_zero; intro k hk; simp [dif_neg (Finset.ne_of_mem_erase hk)]
      rw [h0, add_zero]; simp
    let B := Qpoly.eval x.length
    have hsim : ∀ (s : ℕ) (c1 : M.Cfg) (cnt : ℕ),
        (∑ k : M.tm.K, (c1.1.stk k).length) + s * maxPushes M.tm ≤ B →
        (flip Option.bind (M.step Rbool))^[s] (some c1) = some cFin →
        ∃ (steps : ℕ) (cnt' : ℕ),
          steps ≤ s * (B + cQ.time.eval B + (B + cQ.time.eval B * maxPushes cQ.tm) + 10) ∧
          (flip Option.bind (U.M'.step R'))^[steps]
            (some (⟨c1.1.l.map Sum.inl, (c1.1.var, U.cQ.initialState, none),
              U.mkS c1.1.stk (emptyQ U) [] []⟩, cnt)) =
          some (⟨cFin.1.l.map Sum.inl, (cFin.1.var, U.cQ.initialState, none),
            U.mkS cFin.1.stk (emptyQ U) [] []⟩, cnt') := by
      intro s; induction s with
      | zero =>
        intro c1 cnt _ h
        simp only [Function.iterate_zero_apply, Option.some.injEq] at h; subst h
        exact ⟨0, cnt, by simp, rfl⟩
      | succ s ih =>
        intro ⟨⟨l1, v1, S1⟩, k1⟩ cnt hB h
        rw [Function.iterate_succ_apply] at h
        change (flip Option.bind (M.step Rbool))^[s] (M.step Rbool (⟨l1, v1, S1⟩, k1)) = some cFin at h
        cases l1 with
        | none =>
          have : M.step Rbool (⟨none, v1, S1⟩, k1) = none := by unfold OracleTM2.step; dsimp only; simp [TM2.step]
          rw [this, opt_iterate_bind_none] at h; cases h
        | some l =>
          by_cases hl : l = M.ask
          · subst hl
            let q := (S1 M.kq).reverse.map M.queryBit
            let S0 := Function.update S1 M.kq []
            have hqlen : q.length ≤ B := by
              have hsum_le : (∑ k : M.tm.K, (S1 k).length) ≤ B := by dsimp only at hB; omega
              have h1 : (S1 M.kq).length ≤ ∑ k : M.tm.K, (S1 k).length :=
                Finset.single_le_sum (f := fun k => (S1 k).length) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ M.kq)
              simp only [q, List.length_map, List.length_reverse]; omega
            have h0 : U.M'.step R' (⟨some (.inl M.ask), (v1, U.cQ.initialState, none),
                U.mkS S1 (emptyQ U) [] []⟩, cnt) =
                some (⟨some (.inr (.inr 0)), (v1, U.cQ.initialState, none),
                  U.mkS S1 (emptyQ U) [] []⟩, cnt) := by
              unfold OracleTM2.step; dsimp only
              have hne : (some (.inl M.ask) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
              simp only [hne, ↓reduceIte]; change (some (TM2.stepAux (U.stmt (.inl M.ask)) _ _)).map _ = _
              simp [UnivSim.stmt, TM2.stepAux]
            have hupdEmpty : Function.update (emptyQ U) U.cQ.k₀ ([].map U.inQ.invFun) = emptyQ U := by
              funext k; by_cases hk : k = U.cQ.k₀
              · subst hk; simp [emptyQ]
              · simp [hk]
            let eIn : EvalsTo (U.M'.step R') _ _ := evalsTo_of_opt (by
              have hm := univSim_moveIn U R' v1 cnt (S1 M.kq) S1 [] rfl
              simpa only [hupdEmpty, List.append_nil] using hm)
            let eoQ := cQ.outputsFun q
            have hinitQ : (initList cQ.tm (List.map cQ.inputAlphabet.invFun q)).stk =
                Function.update (emptyQ U) U.cQ.k₀ (q.map U.inQ.invFun) := by
              funext k; by_cases hk : k = U.cQ.k₀
              · subst hk; simp [initList, U]
              · simp [initList, hk, emptyQ, U]
            have hhaltQ : (haltList cQ.tm (List.map cQ.outputAlphabet.invFun (mkQ q))).stk =
                Function.update (emptyQ U) U.cQ.k₁ ((mkQ q).map U.outQ.invFun) := by
              funext k; by_cases hk : k = U.cQ.k₁
              · subst hk; simp [haltList, U]
              · simp [haltList, hk, emptyQ, U]
            let eRunQ : EvalsTo (U.M'.step R')
                (⟨some (.inr (.inl U.cQ.main)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (Function.update (emptyQ U) U.cQ.k₀ (q.map U.inQ.invFun)) [] []⟩, cnt)
                (some (⟨some (.inr (.inr 1)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (Function.update (emptyQ U) U.cQ.k₁ ((mkQ q).map U.outQ.invFun)) [] []⟩, cnt)) :=
              evalsTo_of_opt (by
                have hsq := univSim_simQ U R' v1 S0 cnt eoQ.steps _ _ eoQ.evals_in_steps
                have hinit_l : (initList cQ.tm (List.map cQ.inputAlphabet.invFun q)).l = some U.cQ.main := rfl
                have hinit_v : (initList cQ.tm (List.map cQ.inputAlphabet.invFun q)).var = U.cQ.initialState := rfl
                have hhalt_l : (haltList cQ.tm (List.map cQ.outputAlphabet.invFun (mkQ q))).l = none := rfl
                have hhalt_v : (haltList cQ.tm (List.map cQ.outputAlphabet.invFun (mkQ q))).var = U.cQ.initialState := rfl
                simpa only [hinit_l, hinit_v, hhalt_l, hhalt_v, hinitQ, hhaltQ, hcQ_eq, id_eq] using hsq)
            let eOut : EvalsTo (U.M'.step R') _ _ := evalsTo_of_opt (by
              simpa only [List.append_nil] using univSim_moveOut U R' v1 S0 cnt (mkQ q) [])
            have hR'val : R' cnt (mkQ q) = if q ∈ A then some [true] else none :=
              hSite_spec q (R' cnt (mkQ q)) (hR' cnt (mkQ q))
            have hmkQ_len : (mkQ q).length ≤ B + cQ.time.eval B * maxPushes cQ.tm := by
              have hstk := evals_stk_length_le cQ.tm eoQ.steps
                (initList cQ.tm (List.map cQ.inputAlphabet.invFun q))
                (haltList cQ.tm (List.map cQ.outputAlphabet.invFun (mkQ q)))
                (by simpa [hcQ_eq] using eoQ.evals_in_steps) cQ.tm.k₁
              have h0q := initList_stk_length_le cQ.tm (List.map cQ.inputAlphabet.invFun q) cQ.tm.k₁
              have h1q : (haltList cQ.tm (List.map cQ.outputAlphabet.invFun (mkQ q))).stk cQ.tm.k₁ =
                  List.map cQ.outputAlphabet.invFun (mkQ q) := haltList_stk_k1 _ _
              rw [h1q, List.length_map] at hstk; rw [List.length_map] at h0q
              have htime : eoQ.steps ≤ cQ.time.eval B :=
                le_trans eoQ.steps_le_m (poly_eval_mono cQ.time hqlen)
              have := Nat.mul_le_mul_right (maxPushes cQ.tm) htime
              omega
            have hQsteps : eoQ.steps ≤ cQ.time.eval B :=
              le_trans eoQ.steps_le_m (poly_eval_mono cQ.time hqlen)
            by_cases hqA : q ∈ A
            · have hMstep : M.step Rbool (⟨some M.ask, v1, S1⟩, k1) =
                  some (⟨some M.yes, v1, S0⟩, k1 + 1) := by
                unfold OracleTM2.step; dsimp only; simp only [↓reduceIte, Rbool, hqA, q, S0, List.map_nil,
                  List.nil_append, Function.update_eq_self]
              rw [hMstep] at h
              have hAsk : U.M'.step R' (⟨some (.inr (.inr 2)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (emptyQ U) (mkQ q).reverse []⟩, cnt) =
                  some (⟨some (.inr (.inr 3)), (v1, U.cQ.initialState, none),
                    U.mkS S0 (emptyQ U) [] [true]⟩, cnt + 1) := by
                unfold OracleTM2.step; dsimp only
                simp only [UnivSim.M', ↓reduceIte, UnivSim.mkS, List.reverse_reverse, List.map_id,
                  hR'val, hqA]
                congr 1; congr 1; congr 1; funext x; rcases x with km | kq | j
                · simp [UnivSim.mkS]
                · simp [UnivSim.mkS]
                · fin_cases j <;> simp [UnivSim.mkS]
              have hYes : U.M'.step R' (⟨some (.inr (.inr 3)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (emptyQ U) [] [true]⟩, cnt + 1) =
                  some (⟨some (.inl M.yes), (v1, U.cQ.initialState, none),
                    U.mkS S0 (emptyQ U) [] []⟩, cnt + 1) := by
                unfold OracleTM2.step; dsimp only
                have hne : (some (.inr (.inr 3)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
                simp only [hne, ↓reduceIte]; change some (TM2.stepAux (U.stmt (.inr (.inr 3))) _ _, cnt + 1) = _
                congr 1; simp only [UnivSim.stmt, TM2.stepAux, UnivSim.mkS, List.tail_cons]
                congr 1; congr 1; funext x; rcases x with km | kq | j
                · simp [UnivSim.mkS]
                · simp [UnivSim.mkS]
                · fin_cases j <;> simp [UnivSim.mkS]
              have hnextSum : (∑ k : M.tm.K, (S0 k).length) ≤ (∑ k : M.tm.K, (S1 k).length) + 1 * maxPushes M.tm :=
                oracle_step_sum_stk_length_le M Rbool hRbool_len 1 (⟨some M.ask, v1, S1⟩, k1)
                  (⟨some M.yes, v1, S0⟩, k1 + 1) (by simpa [Function.iterate_one, opt_flip_bind_some] using hMstep)
              obtain ⟨sRest, cnt', hsRest, hevRest⟩ :=
                ih (⟨some M.yes, v1, S0⟩, k1 + 1) (cnt + 1) (by dsimp only at hB hnextSum ⊢; rw [Nat.succ_mul] at hB; rw [one_mul] at hnextSum; omega) h
              let eStep := EvalsTo.trans (U.M'.step R') _ _ _
                (EvalsTo.trans (U.M'.step R') _ _ _
                  (EvalsTo.trans (U.M'.step R') _ _ _ (evalsTo_one h0) eIn)
                  (EvalsTo.trans (U.M'.step R') _ _ _ eRunQ eOut))
                (EvalsTo.trans (U.M'.step R') _ _ _ (evalsTo_one hAsk)
                  (evalsTo_one hYes))
              let eAll := EvalsTo.trans (U.M'.step R') _ _ _ eStep ⟨sRest, hevRest⟩
              refine ⟨eAll.steps, cnt', ?_, eAll.evals_in_steps⟩
              dsimp only [eAll, eStep, eIn, eRunQ, eOut, EvalsTo.trans, evalsTo_one, evalsTo_of_opt]
              have hql : (S1 M.kq).length = q.length := by simp [q]
              rw [Nat.succ_mul]; omega
            · have hMstep : M.step Rbool (⟨some M.ask, v1, S1⟩, k1) =
                  some (⟨some M.no, v1, S0⟩, k1 + 1) := by
                unfold OracleTM2.step; dsimp only; simp only [↓reduceIte, Rbool, hqA, q, S0]
              rw [hMstep] at h
              have hAsk : U.M'.step R' (⟨some (.inr (.inr 2)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (emptyQ U) (mkQ q).reverse []⟩, cnt) =
                  some (⟨some (.inr (.inr 4)), (v1, U.cQ.initialState, none),
                    U.mkS S0 (emptyQ U) [] []⟩, cnt + 1) := by
                unfold OracleTM2.step; dsimp only
                simp only [UnivSim.M', ↓reduceIte, UnivSim.mkS, List.reverse_reverse, List.map_id,
                  hR'val, hqA]
                congr 1; congr 1; congr 1; funext x; rcases x with km | kq | j
                · simp [UnivSim.mkS]
                · simp [UnivSim.mkS]
                · fin_cases j <;> simp [UnivSim.mkS]
              have hNo : U.M'.step R' (⟨some (.inr (.inr 4)), (v1, U.cQ.initialState, none),
                  U.mkS S0 (emptyQ U) [] []⟩, cnt + 1) =
                  some (⟨some (.inl M.no), (v1, U.cQ.initialState, none),
                    U.mkS S0 (emptyQ U) [] []⟩, cnt + 1) := by
                unfold OracleTM2.step; dsimp only
                have hne : (some (.inr (.inr 4)) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
                simp only [hne, ↓reduceIte]; rfl
              have hnextSum : (∑ k : M.tm.K, (S0 k).length) ≤ (∑ k : M.tm.K, (S1 k).length) + 1 * maxPushes M.tm :=
                oracle_step_sum_stk_length_le M Rbool hRbool_len 1 (⟨some M.ask, v1, S1⟩, k1)
                  (⟨some M.no, v1, S0⟩, k1 + 1) (by simpa [Function.iterate_one, opt_flip_bind_some] using hMstep)
              obtain ⟨sRest, cnt', hsRest, hevRest⟩ :=
                ih (⟨some M.no, v1, S0⟩, k1 + 1) (cnt + 1) (by dsimp only at hB hnextSum ⊢; rw [Nat.succ_mul] at hB; rw [one_mul] at hnextSum; omega) h
              let eStep := EvalsTo.trans (U.M'.step R') _ _ _
                (EvalsTo.trans (U.M'.step R') _ _ _
                  (EvalsTo.trans (U.M'.step R') _ _ _ (evalsTo_one h0) eIn)
                  (EvalsTo.trans (U.M'.step R') _ _ _ eRunQ eOut))
                (EvalsTo.trans (U.M'.step R') _ _ _ (evalsTo_one hAsk)
                  (evalsTo_one hNo))
              let eAll := EvalsTo.trans (U.M'.step R') _ _ _ eStep ⟨sRest, hevRest⟩
              refine ⟨eAll.steps, cnt', ?_, eAll.evals_in_steps⟩
              dsimp only [eAll, eStep, eIn, eRunQ, eOut, EvalsTo.trans, evalsTo_one, evalsTo_of_opt]
              have hql : (S1 M.kq).length = q.length := by simp [q]
              rw [Nat.succ_mul]; omega
          · have hMstep : M.step Rbool (⟨some l, v1, S1⟩, k1) =
                some (TM2.stepAux (M.tm.m l) v1 S1, k1) := by
              unfold OracleTM2.step; dsimp only; simp [hl, TM2.step]
            rw [hMstep] at h
            have hUstep : U.M'.step R' (⟨some (.inl l), (v1, U.cQ.initialState, none),
                U.mkS S1 (emptyQ U) [] []⟩, cnt) =
                let r := TM2.stepAux (M.tm.m l) v1 S1
                some (⟨r.l.map Sum.inl, (r.var, U.cQ.initialState, none),
                  U.mkS r.stk (emptyQ U) [] []⟩, cnt) := by
              unfold OracleTM2.step; dsimp only
              have hne : (some (.inl l) : Option U.Λ') ≠ some U.M'.ask := by intro h; cases h
              simp only [hne, ↓reduceIte]
              change (some (TM2.stepAux (U.stmt (.inl l)) _ _)).map _ = _
              simp only [UnivSim.stmt, if_neg hl, univSim_stepAux_liftM, Option.map_some]
            have hnextSum : (∑ k : M.tm.K, ((TM2.stepAux (M.tm.m l) v1 S1).stk k).length) ≤
                (∑ k : M.tm.K, (S1 k).length) + 1 * maxPushes M.tm :=
              oracle_step_sum_stk_length_le M Rbool hRbool_len 1 (⟨some l, v1, S1⟩, k1)
                (TM2.stepAux (M.tm.m l) v1 S1, k1) (by simpa [Function.iterate_one, opt_flip_bind_some] using hMstep)
            obtain ⟨sRest, cnt', hsRest, hevRest⟩ :=
              ih (TM2.stepAux (M.tm.m l) v1 S1, k1) cnt (by dsimp only at hB hnextSum ⊢; rw [Nat.succ_mul] at hB; rw [one_mul] at hnextSum; omega) h
            let eAll := EvalsTo.trans (U.M'.step R') _ _ _
              (evalsTo_one hUstep) ⟨sRest, hevRest⟩
            refine ⟨eAll.steps, cnt', ?_, eAll.evals_in_steps⟩
            dsimp only [eAll, EvalsTo.trans, evalsTo_one]; rw [Nat.succ_mul]; omega
    have hB0 : (∑ k : M.tm.K, ((M.init x).1.stk k).length) + n * maxPushes M.tm ≤ B := by
      rw [hinit_sum]
      simp only [B, Qpoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      have := Nat.mul_le_mul_right (maxPushes M.tm) hn; omega
    obtain ⟨steps, cnt', hsteps, hevalU⟩ := hsim n (M.init x) 0 hB0 hevalM
    have hinitEq : U.M'.init x =
        (⟨(M.init x).1.l.map Sum.inl, ((M.init x).1.var, U.cQ.initialState, none),
          U.mkS (M.init x).1.stk (emptyQ U) [] []⟩, 0) := by
      unfold OracleTM2.init initList
      dsimp only [UnivSim.M', UnivSim.tm']
      congr 1; congr 1; funext k; rcases k with km | kq | j
      · by_cases hk : km = M.tm.k₀ <;> simp [UnivSim.mkS, hk]
      · simp [UnivSim.mkS, emptyQ]
      · fin_cases j <;> simp [UnivSim.mkS]
    rw [← hinitEq] at hevalU
    refine ⟨steps, ?_, _, hevalU, by simp [hlFin], by simpa [UnivSim.M', UnivSim.tm', UnivSim.mkS] using houtFin⟩
    have hpoly : totalPoly.eval x.length =
        pM.eval x.length * (B + cQ.time.eval B + (B + cQ.time.eval B * maxPushes cQ.tm) + 10) := by
      simp [totalPoly, stepCost, outPoly, B]
    rw [hpoly]
    exact le_trans hsteps (Nat.mul_le_mul_right _ hn)
end UnivSimTM
end OMA.Mo10972
theorem OMA.solution : type_of% @OMA.S_mo_10972.main :=
  ⟨OMA.Mo10972.conj1, OMA.Mo10972.conj2⟩
