import OMAStatements.S_mo_334690

open FirstOrder FirstOrder.Language
open OMA.S_mo_334690

namespace OMA.P_mo_334690

private lemma realize_lowerTerm {L : FirstOrder.Language.{0, 0}} {M : Type} {α : Type}
    (s : L.Structure M) (R : RelAssignment M) (t : (WithPreds L).Term α) (v : α → M) :
    @Term.realize L M s _ v (lowerTerm t) = @Term.realize (WithPreds L) M (expand s R) _ v t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [lowerTerm, Term.realize]
    congr 1
    funext i
    exact ih i

private lemma realize_translatedTerm {L : FirstOrder.Language.{0, 0}} {M : Type} {α β : Type} {n : ℕ}
    (s : L.Structure M) (R : RelAssignment M) (t : (WithPreds L).Term (β ⊕ Fin n))
    (a : α → M) (b : β → M) (v : Fin n → M) :
    @Term.realize L M s _ (Sum.elim (Sum.elim a b) v) (translatedTerm t) =
      @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b v) t := by
  unfold translatedTerm
  rw [Term.realize_relabel]
  have hfun : Sum.elim (Sum.elim a b) v ∘ Sum.map Sum.inr id = Sum.elim b v := by
    funext x; cases x <;> rfl
  rw [hfun]
  exact realize_lowerTerm s R t (Sum.elim b v)

private lemma realize_replace {L : FirstOrder.Language.{0, 0}} {M : Type} {α β : Type}
    (s : L.Structure M) (R : RelAssignment M)
    (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M)
    (hR : ∀ k j xs, xs ∈ R k j ↔ @Formula.Realize L M s _ (σ k j) (Sum.elim a xs)) :
    ∀ {n : ℕ} (φ : (WithPreds L).BoundedFormula β n) (b : β → M) (v : Fin n → M),
      @BoundedFormula.Realize L M s _ _ (replace σ φ) (Sum.elim a b) v ↔
        @BoundedFormula.Realize (WithPreds L) M (expand s R) _ _ φ b v := by
  intro n φ
  induction φ with
  | falsum =>
    intro b v; rfl
  | equal t u =>
    intro b v
    simp only [replace, BoundedFormula.Realize, realize_translatedTerm s R _ a b v]
  | rel r ts =>
    intro b v
    cases r with
    | inl r =>
      change s.RelMap r (fun i => @Term.realize L M s _ (Sum.elim (Sum.elim a b) v) (translatedTerm (ts i))) ↔
        s.RelMap r (fun i => @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b v) (ts i))
      have h : (fun i => @Term.realize L M s _ (Sum.elim (Sum.elim a b) v) (translatedTerm (ts i))) =
          (fun i => @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b v) (ts i)) :=
        funext fun i => realize_translatedTerm s R (ts i) a b v
      rw [h]
    | inr j =>
      simp only [replace, BoundedFormula.Realize, BoundedFormula.realize_relabel,
        BoundedFormula.realize_subst]
      change @BoundedFormula.Realize L M s _ 0 (σ _ j)
          (fun x => @Term.realize L M s _ (Sum.elim (Sum.elim a b) (v ∘ Fin.castAdd 0) ∘ id)
            (Sum.elim (Term.var ∘ Sum.inl ∘ Sum.inl) (fun i => translatedTerm (ts i)) x))
          (v ∘ Fin.natAdd _) ↔
        (fun i => @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b v) (ts i)) ∈ R _ j
      rw [hR]
      simp only [Formula.Realize]
      rw [show (fun x => @Term.realize L M s _ (Sum.elim (Sum.elim a b) (v ∘ Fin.castAdd 0) ∘ id)
            (Sum.elim (Term.var ∘ Sum.inl ∘ Sum.inl) (fun i => translatedTerm (ts i)) x)) =
            Sum.elim a (fun i => @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b v) (ts i)) by
          funext x
          cases x with
          | inl y => rfl
          | inr i =>
            change @Term.realize L M s _ (Sum.elim (Sum.elim a b) v) (translatedTerm (ts i)) = _
            exact realize_translatedTerm s R (ts i) a b v]
      exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | imp p q ihp ihq =>
    intro b v
    simp only [replace, BoundedFormula.Realize, ihp b v, ihq b v]
  | all p ih =>
    intro b v
    simp only [replace, BoundedFormula.Realize]
    exact forall_congr' fun x => ih b (Fin.snoc v x)

private def liftTerm {L : FirstOrder.Language.{0, 0}} {α : Type} :
    L.Term α → (WithPreds L).Term α
  | .var x => .var x
  | .func f ts => .func f fun i => liftTerm (ts i)

private lemma realize_liftTerm {L : FirstOrder.Language.{0, 0}} {M : Type} {α : Type}
    (s : L.Structure M) (R : RelAssignment M) (t : L.Term α) (v : α → M) :
    @Term.realize (WithPreds L) M (expand s R) _ v (liftTerm t) = @Term.realize L M s _ v t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [liftTerm, Term.realize]
    congr 1; funext i; exact ih i

private def liftFormula {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → (WithPreds L).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t u => .equal (liftTerm t) (liftTerm u)
  | _, .rel r ts => .rel (.inl r) fun i => liftTerm (ts i)
  | _, .imp p q => (liftFormula p).imp (liftFormula q)
  | _, .all p => (liftFormula p).all

private lemma realize_liftFormula {L : FirstOrder.Language.{0, 0}} {M : Type} {α : Type}
    (s : L.Structure M) (R : RelAssignment M) :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      @BoundedFormula.Realize (WithPreds L) M (expand s R) _ _ (liftFormula φ) v xs ↔
        @BoundedFormula.Realize L M s _ _ φ v xs := by
  intro n φ
  induction φ with
  | falsum => intro _ _; rfl
  | equal t u =>
    intro v xs
    simp only [liftFormula, BoundedFormula.Realize, realize_liftTerm]
  | rel r ts =>
    intro v xs
    change s.RelMap r (fun i => @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim v xs) (liftTerm (ts i))) ↔
      s.RelMap r (fun i => @Term.realize L M s _ (Sum.elim v xs) (ts i))
    simp only [realize_liftTerm]
  | imp p q ihp ihq =>
    intro v xs
    simp only [liftFormula, BoundedFormula.Realize, ihp v xs, ihq v xs]
  | all p ih =>
    intro v xs
    simp only [liftFormula, BoundedFormula.Realize]
    exact forall_congr' fun x => ih v (Fin.snoc xs x)

private lemma realize_close_iff {L : FirstOrder.Language.{0, 0}} {M : Type} [Nonempty M]
    {α : Type} (s : L.Structure M) (φ : L.Formula α) :
    @Sentence.Realize L M s (close φ) ↔ ∀ v : α → M, @Formula.Realize L M s _ φ v := by
  letI : L.Structure M := s
  classical
  unfold close
  rw [Sentence.Realize, Formula.realize_iAlls]
  constructor
  · intro h v
    have h' := h (fun x : φ.freeVarFinset => v x.1)
    rw [Formula.realize_relabel] at h'
    have hcomp : ((fun a => Sum.elim (default : Empty → M) (fun x : φ.freeVarFinset => v x.1) a) ∘ Sum.inr) =
        fun x : φ.freeVarFinset => v x.1 := rfl
    rw [hcomp] at h'
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun x : φ.freeVarFinset => v x.1) (xs := default) v (fun _ => rfl)).mp h'
  · intro h i
    rw [Formula.realize_relabel]
    have hcomp : ((fun a => Sum.elim (default : Empty → M) i a) ∘ Sum.inr) = i := rfl
    rw [hcomp]
    let v : α → M := fun x => if hx : x ∈ φ.freeVarFinset then i ⟨x, hx⟩ else Classical.arbitrary M
    have hv := h v
    have heq : (fun x : φ.freeVarFinset => v x.1) = i := by
      funext x; simp [v, x.2]
    rw [← heq]
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun x : φ.freeVarFinset => v x.1) (xs := default) v (fun _ => rfl)).mpr hv

private lemma conservative_general (L : FirstOrder.Language.{0, 0}) (T : L.Theory)
    (S : (WithPreds L).Theory) : Conservative T S := by
  intro ψ
  constructor
  · intro hH
    rw [Theory.models_sentence_iff]
    intro M
    let s : L.Structure M := M.struc
    let D : RelationDomains M := fun k =>
      { A : Set (Fin k → M) | ∃ (α : Type) (φ : L.Formula (α ⊕ Fin k)) (a : α → M),
        A = {xs | @Formula.Realize L M s _ φ (Sum.elim a xs)} }
    have hModel : HenkinModel T S s D := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro φ hφ
        exact M.is_model.realize_of_mem φ (Or.inl hφ)
      · intro k
        refine ⟨∅, Empty, ⊥, Empty.elim, ?_⟩
        ext xs; simp [Formula.Realize, BoundedFormula.Realize]
      · intro R hR α k φ a
        have hspec : ∀ m j, ∃ (γ : Type) (θ : L.Formula (γ ⊕ Fin m)) (c : γ → M),
            R m j = {xs | @Formula.Realize L M s _ θ (Sum.elim c xs)} :=
          fun m j => hR m j
        choose γ θ c hθ using hspec
        let α_all : Type := Σ (m : ℕ) (j : ℕ), γ m j
        let a_all : α_all → M := fun p => c p.1 p.2.1 p.2.2
        let σ : ∀ m : ℕ, ℕ → L.Formula (α_all ⊕ Fin m) := fun m j =>
          (θ m j).relabel (Sum.map (fun x => ⟨m, j, x⟩) id)
        have hR_eq : ∀ m j xs, xs ∈ R m j ↔ @Formula.Realize L M s _ (σ m j) (Sum.elim a_all xs) := by
          intro m j xs
          rw [hθ m j]
          simp only [Set.mem_setOf_eq, σ, Formula.realize_relabel]
          have hfun : Sum.elim a_all xs ∘ Sum.map (fun x => ⟨m, j, x⟩) id = Sum.elim (c m j) xs := by
            funext x; cases x <;> rfl
          rw [hfun]
        let e : (α_all ⊕ (α ⊕ Fin k)) → ((α_all ⊕ α) ⊕ Fin k) :=
          Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
        refine ⟨α_all ⊕ α, Formula.relabel e (replace σ φ), Sum.elim a_all a, ?_⟩
        ext xs
        simp only [Set.mem_setOf_eq, Formula.realize_relabel]
        have hfun : Sum.elim (Sum.elim a_all a) xs ∘ e = Sum.elim a_all (Sum.elim a xs) := by
          funext x
          rcases x with x | (x | x) <;> rfl
        rw [hfun]
        exact (realize_replace s R σ a_all hR_eq φ (Sum.elim a xs) default).symm
      · intro R hR φ hφ
        have hspec : ∀ m j, ∃ (γ : Type) (θ : L.Formula (γ ⊕ Fin m)) (c : γ → M),
            R m j = {xs | @Formula.Realize L M s _ θ (Sum.elim c xs)} :=
          fun m j => hR m j
        choose γ θ c hθ using hspec
        let α_all : Type := Σ (m : ℕ) (j : ℕ), γ m j
        let a_all : α_all → M := fun p => c p.1 p.2.1 p.2.2
        let σ : ∀ m : ℕ, ℕ → L.Formula (α_all ⊕ Fin m) := fun m j =>
          (θ m j).relabel (Sum.map (fun x => ⟨m, j, x⟩) id)
        have hR_eq : ∀ m j xs, xs ∈ R m j ↔ @Formula.Realize L M s _ (σ m j) (Sum.elim a_all xs) := by
          intro m j xs
          rw [hθ m j]
          simp only [Set.mem_setOf_eq, σ, Formula.realize_relabel]
          have hfun : Sum.elim a_all xs ∘ Sum.map (fun x => ⟨m, j, x⟩) id = Sum.elim (c m j) xs := by
            funext x; cases x <;> rfl
          rw [hfun]
        have hmem : close (replace σ φ) ∈ firstTheory T S :=
          Or.inr ⟨φ, hφ, α_all, σ, rfl⟩
        have hreal := M.is_model.realize_of_mem (close (replace σ φ)) hmem
        have hv := (realize_close_iff s (replace σ φ)).mp hreal (Sum.elim a_all Empty.elim)
        have hres := (realize_replace s R σ a_all hR_eq φ Empty.elim default).mp hv
        rwa [Subsingleton.elim Empty.elim default] at hres
    exact hH M inferInstance s D hModel
  · intro hF M hne s D hModel
    rcases hModel with ⟨hT, hDne, hComp, hS⟩
    letI : L.Structure M := s
    have hM : M ⊨ firstTheory T S := by
      rw [Theory.model_iff]
      intro χ hχ
      rcases hχ with hχT | ⟨φ, hφ, α, σ, rfl⟩
      · exact hT χ hχT
      · rw [realize_close_iff s (replace σ φ)]
        intro v
        let a : α → M := v ∘ Sum.inl
        let R0 : RelAssignment M := fun k _ => (hDne k).some
        have hR0 : Allowed D R0 := fun k _ => (hDne k).some_mem
        let R : RelAssignment M := fun k j =>
          {xs : Fin k → M | @Formula.Realize L M s _ (σ k j) (Sum.elim a xs)}
        have hR : Allowed D R := by
          intro k j
          have hc := hComp R0 hR0 α k (liftFormula (σ k j)) a
          have heq : {xs | @Formula.Realize (WithPreds L) M (expand s R0) _ (liftFormula (σ k j))
              (Sum.elim a xs)} = R k j := by
            ext xs
            exact realize_liftFormula s R0 (σ k j) (Sum.elim a xs) default
          rw [← heq]
          exact hc
        have hφR := hS R hR φ hφ
        have hφR' : @BoundedFormula.Realize (WithPreds L) M (expand s R) _ _ φ Empty.elim default := by
          rwa [Subsingleton.elim Empty.elim default]
        have hv_eq : v = Sum.elim a Empty.elim := by
          funext x; rcases x with x | x
          · rfl
          · exact Empty.elim x
        rw [hv_eq]
        exact (realize_replace s R σ a (fun _ _ _ => Iff.rfl) φ Empty.elim default).mpr hφR'
    rw [Theory.models_sentence_iff] at hF
    exact hF (Theory.ModelType.of (firstTheory T S) M)

private lemma effectiveTranslation_general (L : FirstOrder.Language.{0, 0}) (T : L.Theory)
    (S : (WithPreds L).Theory) : EffectiveTranslation T S := by
  intro sentence check conclusion hcheck hconc hcompl hsound
  let f : ℕ × ℕ → Bool := fun pq =>
    Option.casesOn (conclusion pq.1) false (fun c => check c pq.2)
  have hf : Computable f :=
    Computable.option_casesOn (hconc.comp Computable.fst) (Computable.const false)
      (hcheck.comp₂ Computable.snd (Computable.snd.comp Computable.fst))
  let translate : ℕ →. ℕ := fun p => Nat.rfind (fun q => Part.some (f (p, q)))
  have htrans : Partrec translate := Partrec.rfind hf.partrec
  refine ⟨translate, htrans, ?_⟩
  intro p c hpc
  have hH : HenkinConsequence T S (sentence c) := hsound p c hpc
  have hF : firstTheory T S ⊨ᵇ sentence c := (conservative_general L T S (sentence c)).mp hH
  have hex : ∃ q, check c q = true := (hcompl c).mpr hF
  have hf_eq : ∀ q, f (p, q) = check c q := fun q => by simp [f, hpc]
  constructor
  · rcases hex with ⟨q, hq⟩
    exact Nat.rfind_dom.mpr ⟨q, by simp [hf_eq, hq], fun _ => trivial⟩
  · intro q hq
    have hmem := (Nat.mem_rfind.mp hq).1
    simpa [hf_eq] using hmem

end OMA.P_mo_334690

theorem OMA.solution : type_of% @OMA.S_mo_334690.main :=
  ⟨⟨OMA.P_mo_334690.conservative_general setLanguage setCore setMatrices,
    OMA.P_mo_334690.effectiveTranslation_general setLanguage setCore setMatrices⟩,
   ⟨OMA.P_mo_334690.conservative_general arithLanguage arithCore arithMatrices,
    OMA.P_mo_334690.effectiveTranslation_general arithLanguage arithCore arithMatrices⟩,
   fun L T S => ⟨OMA.P_mo_334690.conservative_general L T S,
    OMA.P_mo_334690.effectiveTranslation_general L T S⟩⟩
