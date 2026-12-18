import OMAStatements.S_mo_297983
import Mathlib
-- Credit: @pankajarm

namespace OMA.X297983

open OMA.S_mo_297983

instance abAdd (G : AbGroupData) : Add G.carrier := ⟨G.add⟩
instance abZero (G : AbGroupData) : Zero G.carrier := ⟨G.zero⟩
instance abNeg (G : AbGroupData) : Neg G.carrier := ⟨G.neg⟩

instance abInst (G : AbGroupData) : AddCommGroup G.carrier where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

@[simp] theorem add_def (G : AbGroupData) (a b : G.carrier) : G.add a b = a + b := rfl
@[simp] theorem neg_def (G : AbGroupData) (a : G.carrier) : G.neg a = -a := rfl
@[simp] theorem zero_def (G : AbGroupData) : G.zero = (0 : G.carrier) := rfl

@[simp] theorem natSmul_eq (A : AbGroupData) : ∀ (n : ℕ) (a : A.carrier), natSmul A n a = n • a
  | 0, a => by simp [natSmul]
  | n + 1, a => by rw [natSmul, natSmul_eq A n a, succ_nsmul']; rfl

@[simp] theorem intSmul_eq (A : AbGroupData) (m : ℤ) (a : A.carrier) : intSmul A m a = m • a := by
  cases m with
  | ofNat n => simp [intSmul]
  | negSucc n =>
    rw [intSmul, natSmul_eq, Int.negSucc_eq, neg_def, neg_smul]
    norm_cast

@[simp] theorem eval_nil (A : AbGroupData) {X : Type} (α : X → A.carrier) :
    evalChain A α [] = 0 := rfl

@[simp] theorem eval_cons (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : ℤ) (x : X)
    (rest : Chain X) : evalChain A α ((m, x) :: rest) = m • α x + evalChain A α rest := by
  simp [evalChain]

@[simp] theorem eval_append (A : AbGroupData) {X : Type} (α : X → A.carrier) :
    ∀ c₁ c₂ : Chain X, evalChain A α (c₁ ++ c₂) = evalChain A α c₁ + evalChain A α c₂
  | [], c₂ => by simp
  | (m, x) :: rest, c₂ => by
    rw [List.cons_append, eval_cons, eval_cons, eval_append A α rest c₂, add_assoc]

theorem eval_mapmul (A : AbGroupData) {X : Type} (α : X → A.carrier) (m : ℤ) :
    ∀ c : Chain X, evalChain A α (c.map (fun p => (m * p.1, p.2))) = m • evalChain A α c
  | [] => by simp
  | (n, x) :: rest => by
    rw [List.map_cons, eval_cons, eval_cons, eval_mapmul A α m rest, smul_add, mul_smul]

theorem eval_bind (A : AbGroupData) {X Y : Type} (α : Y → A.carrier) (f : X → Chain Y) :
    ∀ c : Chain X, evalChain A α (chainBind f c) =
      evalChain A (fun x => evalChain A α (f x)) c
  | [] => rfl
  | (m, x) :: rest => by
    rw [chainBind, chainAdd, eval_append, eval_mapmul, eval_bind A α f rest, eval_cons]

theorem eval_neg (A : AbGroupData) {X : Type} (α : X → A.carrier) :
    ∀ c : Chain X, evalChain A α (chainNeg c) = - evalChain A α c
  | [] => by simp [chainNeg]
  | (m, x) :: rest => by
    have := eval_neg A α rest
    simp only [chainNeg] at this ⊢
    rw [List.map_cons, eval_cons, eval_cons, this, neg_add, neg_smul]

theorem eval_sub (A : AbGroupData) {X : Type} (α : X → A.carrier) (c₁ c₂ : Chain X) :
    evalChain A α (chainSub c₁ c₂) = evalChain A α c₁ - evalChain A α c₂ := by
  rw [chainSub, chainAdd, eval_append, eval_neg, sub_eq_add_neg]

theorem part1 (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f : BarChainMap M G) (k : Nat) :
      (∀ ω : BarTuple G k → A.carrier,
        IsGroupCocycle G A k ω →
        IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
      (∀ ω : BarTuple G (k + 1) → A.carrier,
        IsGroupCoboundary G A k ω →
        IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω)) := by
  constructor
  · intro ω hω c
    have h := f.comm k c A ω
    unfold morseCoboundary pullbackCochain
    rw [← eval_bind, ← h, eval_bind]
    have : (fun x => evalChain A ω (barBoundary G k x)) = fun _ => (0 : A.carrier) := by
      funext x; exact hω x
    rw [this]
    clear h
    induction f.map (k + 1) c with
    | nil => rfl
    | cons p rest ih => obtain ⟨m, x⟩ := p; rw [eval_cons, ih]; simp
  · rintro ω ⟨η, hη⟩
    refine ⟨pullbackCochain A f k η, fun c => ?_⟩
    have h := f.comm k c A η
    unfold morseCoboundary pullbackCochain
    rw [← eval_bind, ← h, eval_bind]
    congr 1
    funext x
    exact hη x

theorem eval_zero_fun (A : AbGroupData) {X : Type} :
    ∀ c : Chain X, evalChain A (fun _ => (0 : A.carrier)) c = 0
  | [] => rfl
  | (m, x) :: rest => by rw [eval_cons, eval_zero_fun A rest]; simp

theorem part2 (M : HandleComplex) (G : GroupData) (A : AbGroupData)
        (f f' : BarChainMap M G) (s : BarChainHomotopy f f')
        (k : Nat) (ω : BarTuple G (k + 1) → A.carrier) :
      IsGroupCocycle G A (k + 1) ω →
      IsMorseCoboundary M A k
        (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                        (A.neg (pullbackCochain A f (k + 1) ω c))) := by
  intro hω
  refine ⟨fun x => evalChain A ω (s.hom k x), fun c => ?_⟩
  have h := s.cond_succ k c A ω
  rw [eval_sub, chainAdd, eval_append, eval_bind, eval_bind] at h
  have : (fun x => evalChain A ω (barBoundary G (k + 1) x)) = fun _ => (0 : A.carrier) := by
    funext x; exact hω x
  rw [this, eval_zero_fun, zero_add] at h
  unfold morseCoboundary pullbackCochain
  simp only [add_def, neg_def]
  rw [← sub_eq_add_neg, h]

theorem bdry1_eval (G : GroupData) (A : AbGroupData) (α : BarTuple G 1 → A.carrier)
    (a b : G.carrier) :
    evalChain A α (barBoundary G 1 (pair2 a b)) =
      α (single1 a) - α (single1 (G.mul a b)) + α (single1 b) := by
  have h2 : barFace G ⟨2, by omega⟩ (pair2 a b) = single1 a := by
    funext j; fin_cases j; simp [barFace, pair2, single1]
  have h1 : barFace G ⟨1, by omega⟩ (pair2 a b) = single1 (G.mul a b) := by
    funext j; fin_cases j; simp [barFace, pair2, single1]
  have h0 : barFace G ⟨0, by omega⟩ (pair2 a b) = single1 b := by
    funext j; fin_cases j; simp [barFace, pair2, single1]
  simp only [barBoundary, barBoundaryAux, eval_cons, eval_nil, h0, h1, h2]
  simp [altSign]
  abel

theorem fill_tele (G : GroupData) {H₁ : Type} (φ : H₁ → G.carrier) (A : AbGroupData)
    (α : BarTuple G 1 → A.carrier) :
    ∀ (w : List (Bool × H₁)) (acc : G.carrier),
      evalChain A (fun x => evalChain A α (barBoundary G 1 x)) (fill2Aux G φ acc w) =
        α (single1 acc) - α (single1 (G.mul acc (wordHolonomy G φ w))) +
          evalChain A (fun e => α (single1 (φ e))) (wordToChain w)
  | [], acc => by simp [fill2Aux, wordHolonomy, wordToChain, G.mul_one]
  | (true, e) :: rest, acc => by
    simp only [fill2Aux, wordHolonomy, wordToChain, eval_cons, bdry1_eval,
      fill_tele G φ A α rest, G.mul_assoc, one_smul]
    abel
  | (false, e) :: rest, acc => by
    have hc : G.mul (G.mul acc (G.inv (φ e))) (φ e) = acc := by
      rw [G.mul_assoc, G.mul_left_inv, G.mul_one]
    simp only [fill2Aux, wordHolonomy, wordToChain, eval_cons, bdry1_eval,
      fill_tele G φ A α rest, G.mul_assoc, neg_smul, one_smul]
    rw [G.mul_assoc] at hc
    rw [hc]
    abel

theorem part3 (G : GroupData) (H₁ : Type) (φ : H₁ → G.carrier) (w : List (Bool × H₁)) :
      wordHolonomy G φ w = G.one →
      ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
              (chainBind (fun e => [(1, single1 (φ e))]) (wordToChain w)) ∧
      (∀ (A : AbGroupData) (η : BarTuple G 1 → A.carrier),
        pullback2Handle G A φ (barCoboundary G A 1 η) w =
          evalChain A (fun e => η (single1 (φ e))) (wordToChain w)) := by
  intro hw
  have key : ∀ (A : AbGroupData) (α : BarTuple G 1 → A.carrier),
      evalChain A α (chainBind (barBoundary G 1) (fill2 G φ w)) =
        evalChain A (fun e => α (single1 (φ e))) (wordToChain w) := by
    intro A α
    rw [eval_bind, fill2, fill_tele, hw, G.mul_one, sub_self, zero_add]
  refine ⟨fun A α => ?_, fun A η => ?_⟩
  · rw [key, eval_bind]
    simp
  · rw [← key]
    unfold pullback2Handle barCoboundary
    rw [eval_bind]

/-- the cellular lift on the torus -/
def tmap : (k : ℕ) → torusHandleComplex.cell k → Chain (BarTuple v4Group k)
  | 0, _ => []
  | 1, e => [(1, single1 (torusPhi e))]
  | 2, _ => fill2 v4Group torusPhi torusWord
  | _ + 3, c => Empty.elim c

theorem thol : wordHolonomy v4Group torusPhi torusWord = v4Group.one := rfl

/-- the torus lift as a chain map -/
def tf : BarChainMap torusHandleComplex v4Group where
  map := tmap
  comm := by
    intro k c
    match k, c with
    | 0, c =>
      intro A α
      have hx : ∀ x y : BarTuple v4Group 0, x = y := fun x y => Subsingleton.elim x y
      show evalChain A α (chainBind (barBoundary v4Group 0) [(1, single1 (torusPhi c))]) =
        evalChain A α []
      rw [eval_bind, eval_cons, eval_nil]
      simp only [barBoundary, barBoundaryAux, eval_cons, eval_nil]
      rw [hx (barFace v4Group ⟨1, by omega⟩ (single1 (torusPhi c)))
        (barFace v4Group ⟨0, by omega⟩ (single1 (torusPhi c)))]
      simp [altSign]
    | 1, c => exact (part3 v4Group Bool torusPhi torusWord thol).1
    | k + 2, c => exact Empty.elim c

theorem tcocycle : IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle := by
  intro t
  have ht : t = ![t 0, t 1, t 2] := by
    funext i; fin_cases i <;> rfl
  rw [ht]
  generalize t 0 = a
  generalize t 1 = b
  generalize t 2 = c
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem tval : pullbackCochain z2AbGroup tf 2 v4CupCocycle () = true := rfl

theorem part4 : (wordHolonomy v4Group torusPhi torusWord = v4Group.one ∧
      IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle ∧
      ∃ f : BarChainMap torusHandleComplex v4Group,
        (∀ e : Bool, f.map 1 e = [(1, single1 (torusPhi e))]) ∧
        pullbackCochain z2AbGroup f 2 v4CupCocycle () = true ∧
        ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
            (pullbackCochain z2AbGroup f 2 v4CupCocycle)) := by
  refine ⟨thol, tcocycle, tf, fun e => rfl, tval, ?_⟩
  rintro ⟨β, hβ⟩
  have h := hβ ()
  rw [tval] at h
  change true = evalChain z2AbGroup β (wordToChain torusWord) at h
  revert h
  cases h1 : β true <;> cases h2 : β false <;>
    simp only [torusWord, wordToChain, evalChain, h1, h2] <;>
    exact fun h => Bool.noConfusion (h.trans rfl : true = false)

end OMA.X297983

theorem OMA.solution : type_of% @OMA.S_mo_297983.main :=
  ⟨fun M G A f k => OMA.X297983.part1 M G A f k,
   fun M G A f f' s k ω => OMA.X297983.part2 M G A f f' s k ω,
   fun G H₁ φ w => OMA.X297983.part3 G H₁ φ w, OMA.X297983.part4⟩
