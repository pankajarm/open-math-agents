import OMAStatements.S_mo_144583

open CategoryTheory FirstOrder
open scoped FirstOrder
open OMA.S_mo_144583

private lemma equiv_transfer {C D : Type*} [Category C] [Category D] (E : C ≌ D) :
    (Nonempty C ∧ ∀ A B : C, ∃ X : C, Nonempty (A ⟶ X) ∧ Nonempty (B ⟶ X)) ↔
    (Nonempty D ∧ ∀ M N : D, ∃ P : D, Nonempty (M ⟶ P) ∧ Nonempty (N ⟶ P)) := by
  constructor
  · rintro ⟨⟨A₀⟩, hC⟩
    refine ⟨⟨E.functor.obj A₀⟩, fun M N => ?_⟩
    obtain ⟨X, ⟨f⟩, ⟨g⟩⟩ := hC (E.inverse.obj M) (E.inverse.obj N)
    refine ⟨E.functor.obj X,
      ⟨(E.counitIso.app M).inv ≫ E.functor.map f⟩,
      ⟨(E.counitIso.app N).inv ≫ E.functor.map g⟩⟩
  · rintro ⟨⟨M₀⟩, hD⟩
    refine ⟨⟨E.inverse.obj M₀⟩, fun A B => ?_⟩
    obtain ⟨P, ⟨f⟩, ⟨g⟩⟩ := hD (E.functor.obj A) (E.functor.obj B)
    refine ⟨E.inverse.obj P,
      ⟨(E.unitIso.app A).hom ≫ E.inverse.map f⟩,
      ⟨(E.unitIso.app B).hom ≫ E.inverse.map g⟩⟩

private abbrev withConstStruct (L : FirstOrder.Language) {α N : Type*}
    [L.Structure N] (c : α → N) : L[[α]].Structure N where
  funMap {n} f xs := match n, f with
    | _, Sum.inl f => FirstOrder.Language.Structure.funMap f xs
    | 0, Sum.inr a => c a
    | _ + 1, Sum.inr a => PEmpty.elim a
  RelMap {n} r xs := match r with
    | Sum.inl r => FirstOrder.Language.Structure.RelMap r xs
    | Sum.inr e => Empty.elim e

private def termConsts {L : FirstOrder.Language} {α β : Type*} [DecidableEq α] :
    L[[α]].Term β → Finset α
  | .var _ => ∅
  | .func (Sum.inl _) ts => Finset.univ.biUnion fun i => termConsts (ts i)
  | .func (l := 0) (Sum.inr a) _ => {a}
  | .func (l := _ + 1) (Sum.inr a) _ => PEmpty.elim a

private def formulaConsts {L : FirstOrder.Language} {α β : Type*} [DecidableEq α] :
    ∀ {n}, L[[α]].BoundedFormula β n → Finset α
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => termConsts t₁ ∪ termConsts t₂
  | _, .rel _ ts => Finset.univ.biUnion fun i => termConsts (ts i)
  | _, .imp φ₁ φ₂ => formulaConsts φ₁ ∪ formulaConsts φ₂
  | _, .all φ => formulaConsts φ

private def elimTerm {L : FirstOrder.Language} {α β : Type*} {n : ℕ} [DecidableEq α]
    (S : Finset α) : (t : L[[α]].Term (β ⊕ Fin n)) → termConsts t ⊆ S →
      L.Term ((β ⊕ {a // a ∈ S}) ⊕ Fin n)
  | .var (Sum.inl b), _ => .var (Sum.inl (Sum.inl b))
  | .var (Sum.inr i), _ => .var (Sum.inr i)
  | .func (Sum.inl f) ts, h =>
      .func f fun i =>
        elimTerm S (ts i) (fun _ hx => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
  | .func (l := 0) (Sum.inr a) _, h =>
      .var (Sum.inl (Sum.inr ⟨a, h (Finset.mem_singleton_self a)⟩))
  | .func (l := _ + 1) (Sum.inr a) _, _ => PEmpty.elim a

private def elimFormula {L : FirstOrder.Language} {α β : Type*} [DecidableEq α]
    (S : Finset α) : ∀ {n} (φ : L[[α]].BoundedFormula β n),
      formulaConsts φ ⊆ S → L.BoundedFormula (β ⊕ {a // a ∈ S}) n
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
      .equal (elimTerm S t₁ (Finset.union_subset_left h))
             (elimTerm S t₂ (Finset.union_subset_right h))
  | _, .rel (Sum.inl r) ts, h =>
      .rel r fun i =>
        elimTerm S (ts i) (fun x hx => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
  | _, .rel (Sum.inr e) _, _ => Empty.elim e
  | _, .imp φ₁ φ₂, h =>
      .imp (elimFormula S φ₁ (Finset.union_subset_left h))
           (elimFormula S φ₂ (Finset.union_subset_right h))
  | _, .all φ, h =>
      .all (elimFormula S φ h)

private lemma realize_elimTerm {L : FirstOrder.Language} {α β N : Type*} {n : ℕ}
    [DecidableEq α] [L.Structure N] (S : Finset α) (c : α → N)
    (v : β → N) (xs : Fin n → N) :
    ∀ (t : L[[α]].Term (β ⊕ Fin n)) (ht : termConsts t ⊆ S),
      letI : L[[α]].Structure N := withConstStruct L c
      t.realize (Sum.elim v xs) =
        (elimTerm S t ht).realize (Sum.elim (Sum.elim v fun a => c a.1) xs)
  | .var (Sum.inl b), _ => rfl
  | .var (Sum.inr i), _ => rfl
  | .func (Sum.inl f) ts, ht => by
      simp only [FirstOrder.Language.Term.realize, elimTerm]
      change FirstOrder.Language.Structure.funMap f _ = FirstOrder.Language.Structure.funMap f _
      congr 1
      funext i
      exact realize_elimTerm S c v xs (ts i) _
  | .func (l := 0) (Sum.inr a) _, _ => rfl
  | .func (l := _ + 1) (Sum.inr a) _, _ => PEmpty.elim a

private lemma realize_elimFormula {L : FirstOrder.Language} {α β N : Type*}
    [DecidableEq α] [L.Structure N] (S : Finset α) (c : α → N) :
    ∀ {n} (φ : L[[α]].BoundedFormula β n) (hφ : formulaConsts φ ⊆ S)
      (v : β → N) (xs : Fin n → N),
      letI : L[[α]].Structure N := withConstStruct L c
      φ.Realize v xs ↔ (elimFormula S φ hφ).Realize (Sum.elim v fun a => c a.1) xs
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, hφ, v, xs => by
      simp only [FirstOrder.Language.BoundedFormula.Realize, elimFormula]
      rw [realize_elimTerm S c v xs t₁, realize_elimTerm S c v xs t₂]
  | _, .rel (Sum.inl r) ts, hφ, v, xs => by
      simp only [FirstOrder.Language.BoundedFormula.Realize, elimFormula]
      change FirstOrder.Language.Structure.RelMap r _ ↔ FirstOrder.Language.Structure.RelMap r _
      have h : (fun i => @FirstOrder.Language.Term.realize (L[[α]]) N (withConstStruct L c) _
          (Sum.elim v xs) (ts i)) =
          (fun i => (elimTerm S (ts i)
            (fun _ hx => hφ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))).realize
            (Sum.elim (Sum.elim v fun a => c a.1) xs)) := by
        funext i
        exact realize_elimTerm S c v xs (ts i) _
      rw [h]
  | _, .rel (Sum.inr e) _, _, _, _ => Empty.elim e
  | _, .imp φ₁ φ₂, hφ, v, xs => by
      simp only [FirstOrder.Language.BoundedFormula.Realize, elimFormula]
      rw [realize_elimFormula S c φ₁ _ v xs, realize_elimFormula S c φ₂ _ v xs]
  | _, .all φ, hφ, v, xs => by
      simp only [FirstOrder.Language.BoundedFormula.Realize, elimFormula]
      constructor
      · intro h a
        exact (realize_elimFormula S c φ hφ v (Fin.snoc xs a)).mp (h a)
      · intro h a
        exact (realize_elimFormula S c φ hφ v (Fin.snoc xs a)).mpr (h a)

private def exsFormula {L : FirstOrder.Language} :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => exsFormula φ.ex

private lemma realize_exsFormula {L : FirstOrder.Language} {N : Type*} [L.Structure N] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      (N ⊨ exsFormula φ) ↔ ∃ xs : Fin k → N, φ.Realize default xs
  | 0, φ => by
      constructor
      · intro h
        exact ⟨default, h⟩
      · rintro ⟨xs, h⟩
        rwa [Subsingleton.elim xs default] at h
  | k + 1, φ => by
      simp only [exsFormula, realize_exsFormula, FirstOrder.Language.BoundedFormula.realize_ex]
      constructor
      · rintro ⟨xs, a, h⟩
        exact ⟨Fin.snoc xs a, h⟩
      · rintro ⟨xs, h⟩
        refine ⟨Fin.init xs, xs (Fin.last k), ?_⟩
        rwa [Fin.snoc_init_self]

private def listConj {L : FirstOrder.Language} : List L.Sentence → L.Sentence
  | [] => ⊤
  | φ :: l => φ ⊓ listConj l

private lemma realize_listConj {L : FirstOrder.Language} {N : Type*} [L.Structure N] :
    ∀ (l : List L.Sentence), (N ⊨ listConj l) ↔ ∀ φ ∈ l, N ⊨ φ
  | [] => by simp [listConj]
  | φ :: l => by
      simp only [listConj, FirstOrder.Language.Sentence.realize_inf, realize_listConj,
        List.mem_cons, forall_eq_or_imp]

private lemma jep_of_isComplete {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    (hcomp : T.IsComplete)
    (M N : FirstOrder.Language.Theory.ModelType.{u, v, max u v w} T) :
    ∃ P : FirstOrder.Language.Theory.ModelType.{u, v, max u v w} T,
      Nonempty (M ↪ₑ[L] P) ∧ Nonempty (N ↪ₑ[L] P) := by
  classical
  let inlHom : L[[M]] →ᴸ L[[M ⊕ N]] :=
    { onFunction := fun {n} f => match n, f with
        | _, Sum.inl f => Sum.inl f
        | 0, Sum.inr m => Sum.inr (Sum.inl m)
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_} r => match r with
        | Sum.inl r => Sum.inl r
        | Sum.inr e => Empty.elim e }
  let inrHom : L[[N]] →ᴸ L[[M ⊕ N]] :=
    { onFunction := fun {n} f => match n, f with
        | _, Sum.inl f => Sum.inl f
        | 0, Sum.inr m => Sum.inr (Sum.inr m)
        | _ + 1, Sum.inr e => PEmpty.elim e
      onRelation := fun {_} r => match r with
        | Sum.inl r => Sum.inl r
        | Sum.inr e => Empty.elim e }
  let T' : (L[[M ⊕ N]]).Theory :=
    inlHom.onTheory (L.elementaryDiagram M) ∪ inrHom.onTheory (L.elementaryDiagram N)
  have hfin : T'.IsFinitelySatisfiable := by
    intro T₀ hT₀
    let S_M : Finset (L[[M]]).Sentence :=
      T₀.biUnion fun φ =>
        if h : ∃ ψ ∈ L.elementaryDiagram M, inlHom.onSentence ψ = φ then {h.choose} else ∅
    have hS_M_true : ∀ ψ ∈ S_M, M ⊨ ψ := by
      intro ψ hψ
      rw [Finset.mem_biUnion] at hψ
      rcases hψ with ⟨φ, _, hφ⟩
      split_ifs at hφ with h
      · rw [Finset.mem_singleton] at hφ
        subst hφ
        exact h.choose_spec.1
      · simp at hφ
    let Ψ : (L[[M]]).Sentence := listConj S_M.toList
    have hΨ_M : M ⊨ Ψ := by
      rw [realize_listConj]
      intro ψ hψ
      exact hS_M_true ψ (Finset.mem_toList.mp hψ)
    let S : Finset M := formulaConsts Ψ
    let k := Fintype.card {a // a ∈ S}
    let e : {a // a ∈ S} ≃ Fin k := Fintype.equivFin {a // a ∈ S}
    let Ψ_L : L.BoundedFormula (Empty ⊕ {a // a ∈ S}) 0 := elimFormula S Ψ (Finset.Subset.refl S)
    let Ψ_k : L.BoundedFormula Empty k :=
      Ψ_L.relabel (fun x => Sum.inr (e (x.elim Empty.elim id)))
    have hΨ_M_ex : M ⊨ exsFormula Ψ_k := by
      rw [realize_exsFormula]
      refine ⟨fun i => (e.symm i).1, ?_⟩
      have hst : withConstStruct L (id : M → M) = L.withConstantsSelfStructure := by
        cases h : (L.withConstantsSelfStructure : L[[M]].Structure M) with
        | mk funMap' RelMap' =>
          dsimp only [withConstStruct]
          congr 1
          · funext n fn xs
            cases n with
            | zero =>
              cases fn with
              | inl fn =>
                have h1 := (L.lhomWithConstants M).map_onFunction fn xs
                rw [h] at h1
                exact h1.symm
              | inr m =>
                have h1 : @FirstOrder.Language.Structure.funMap (L[[M]]) M
                    L.withConstantsSelfStructure 0 (Sum.inr m) xs = m := rfl
                rw [h] at h1
                exact h1.symm
            | succ n =>
              cases fn with
              | inl fn =>
                have h1 := (L.lhomWithConstants M).map_onFunction fn xs
                rw [h] at h1
                exact h1.symm
              | inr m => exact PEmpty.elim m
          · funext n r xs
            cases r with
            | inl r =>
              have h1 := (L.lhomWithConstants M).map_onRelation r xs
              rw [h] at h1
              exact h1.symm
            | inr e => exact Empty.elim e
      have h1 : letI : L[[M]].Structure M := withConstStruct L id
          FirstOrder.Language.BoundedFormula.Realize Ψ (default : Empty → M) (default : Fin 0 → M) := by
        rw [hst]
        exact hΨ_M
      have h2 := (realize_elimFormula S id Ψ (Finset.Subset.refl S) default default).mp h1
      rw [FirstOrder.Language.BoundedFormula.realize_relabel]
      convert h2 using 1
      funext x
      rcases x with x | x
      · exact Empty.elim x
      · simp
    have hΨ_N_ex : N ⊨ exsFormula Ψ_k := by
      rcases hcomp.2 (exsFormula Ψ_k) with hT | hT
      · exact hT.realize_sentence N
      · exfalso
        have hMnot : M ⊨ ∼(exsFormula Ψ_k) := hT.realize_sentence M
        rw [FirstOrder.Language.Sentence.realize_not] at hMnot
        exact hMnot hΨ_M_ex
    rw [realize_exsFormula] at hΨ_N_ex
    obtain ⟨d, hd⟩ := hΨ_N_ex
    let f : M → N := fun m =>
      if h : m ∈ S then d (e ⟨m, h⟩) else Classical.arbitrary N
    letI : (L[[M ⊕ N]]).Structure N := withConstStruct L (Sum.elim f id)
    have hN_T₀ : N ⊨ (T₀ : (L[[M ⊕ N]]).Theory) := by
      rw [FirstOrder.Language.Theory.model_iff]
      intro φ hφ
      rcases hT₀ hφ with ⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩
      · have hex : ∃ ψ' ∈ L.elementaryDiagram M, inlHom.onSentence ψ' = inlHom.onSentence ψ :=
          ⟨ψ, hψ, rfl⟩
        have hch_mem : hex.choose ∈ S_M := by
          rw [Finset.mem_biUnion]
          refine ⟨inlHom.onSentence ψ, hφ, ?_⟩
          rw [dif_pos hex, Finset.mem_singleton]
        let : L[[M]].Structure N := withConstStruct L f
        have hΨ_N : N ⊨ Ψ := by
          change FirstOrder.Language.BoundedFormula.Realize Ψ default default
          rw [realize_elimFormula S f Ψ (Finset.Subset.refl S) default default]
          rw [FirstOrder.Language.BoundedFormula.realize_relabel] at hd
          convert hd using 1
          funext x
          rcases x with x | x
          · exact Empty.elim x
          · simp [f]
        have hch_N : N ⊨ hex.choose :=
          (realize_listConj S_M.toList).mp hΨ_N hex.choose (Finset.mem_toList.mpr hch_mem)
        rw [← hex.choose_spec.2]
        have : inlHom.IsExpansionOn N := by
          constructor
          · intro n fn xs
            cases n with
            | zero =>
              cases fn with
              | inl fn => rfl
              | inr m => rfl
            | succ n =>
              cases fn with
              | inl fn => rfl
              | inr m => exact PEmpty.elim m
          · intro n r xs
            cases r with
            | inl r => rfl
            | inr e => exact Empty.elim e
        exact (inlHom.realize_onSentence N hex.choose).mpr hch_N
      · have : inrHom.IsExpansionOn N := by
          constructor
          · intro n fn xs
            cases n with
            | zero =>
              cases fn with
              | inl fn =>
                simp only [inrHom]
                exact ((L.lhomWithConstants N).map_onFunction fn xs).symm |>
                  Eq.trans (rfl : @FirstOrder.Language.Structure.funMap (L[[M ⊕ N]]) N
                    (withConstStruct L (Sum.elim f id)) _ (Sum.inl fn) xs =
                    FirstOrder.Language.Structure.funMap fn xs)
              | inr m => rfl
            | succ n =>
              cases fn with
              | inl fn =>
                simp only [inrHom]
                exact ((L.lhomWithConstants N).map_onFunction fn xs).symm |>
                  Eq.trans (rfl : @FirstOrder.Language.Structure.funMap (L[[M ⊕ N]]) N
                    (withConstStruct L (Sum.elim f id)) _ (Sum.inl fn) xs =
                    FirstOrder.Language.Structure.funMap fn xs)
              | inr m => exact PEmpty.elim m
          · intro n r xs
            cases r with
            | inl r =>
              simp only [inrHom]
              exact ((L.lhomWithConstants N).map_onRelation r xs).symm |>
                Eq.trans (rfl : @FirstOrder.Language.Structure.RelMap (L[[M ⊕ N]]) N
                  (withConstStruct L (Sum.elim f id)) _ (Sum.inl r) xs =
                  FirstOrder.Language.Structure.RelMap r xs)
            | inr e => exact Empty.elim e
        exact (inrHom.realize_onSentence N ψ).mpr hψ
    exact FirstOrder.Language.Theory.Model.isSatisfiable (M := N)
  have hsat : T'.IsSatisfiable :=
    FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  obtain ⟨P₀⟩ := hsat
  letI : L.Structure P₀ := (L.lhomWithConstants (M ⊕ N)).reduct P₀
  letI : (L[[M]]).Structure P₀ := inlHom.reduct P₀
  letI : (L[[N]]).Structure P₀ := inrHom.reduct P₀
  haveI : inlHom.IsExpansionOn P₀ := FirstOrder.Language.LHom.isExpansionOn_reduct inlHom P₀
  haveI : inrHom.IsExpansionOn P₀ := FirstOrder.Language.LHom.isExpansionOn_reduct inrHom P₀
  haveI : P₀ ⊨ L.elementaryDiagram M := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro ψ hψ
    have h1 : P₀ ⊨ inlHom.onSentence ψ :=
      FirstOrder.Language.Theory.realize_sentence_of_mem T' (Or.inl ⟨ψ, hψ, rfl⟩)
    exact (inlHom.realize_onSentence P₀ ψ).mp h1
  haveI : P₀ ⊨ L.elementaryDiagram N := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro ψ hψ
    have h1 : P₀ ⊨ inrHom.onSentence ψ :=
      FirstOrder.Language.Theory.realize_sentence_of_mem T' (Or.inr ⟨ψ, hψ, rfl⟩)
    exact (inrHom.realize_onSentence P₀ ψ).mp h1
  haveI : (L.lhomWithConstants M).IsExpansionOn P₀ := by
    constructor
    · intro n fn xs; rfl
    · intro n r xs; rfl
  haveI : (L.lhomWithConstants N).IsExpansionOn P₀ := by
    constructor
    · intro n fn xs; rfl
    · intro n r xs; rfl
  let fM : M ↪ₑ[L] P₀ := FirstOrder.Language.ElementaryEmbedding.ofModelsElementaryDiagram L M P₀
  let fN : N ↪ₑ[L] P₀ := FirstOrder.Language.ElementaryEmbedding.ofModelsElementaryDiagram L N P₀
  haveI : P₀ ⊨ T := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro φ hφ
    exact (fM.map_sentence φ).mp (FirstOrder.Language.Theory.realize_sentence_of_mem T hφ)
  exact ⟨FirstOrder.Language.Theory.ModelType.of T P₀, ⟨fM⟩, ⟨fN⟩⟩

private def uliftModelEquiv {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    (N : FirstOrder.Language.Theory.ModelType.{u, v, max u v} T) :
    (N.ulift : FirstOrder.Language.Theory.ModelType.{u, v, max u v w} T) ≃[L] N where
  toEquiv := Equiv.ulift
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_144583.main := by
  intro C _ S L T E
  rw [equiv_transfer E]
  constructor
  · intro hcomp
    obtain ⟨M₀⟩ := hcomp.1
    refine ⟨⟨M₀.ulift⟩, fun M N => jep_of_isComplete hcomp M N⟩
  · rintro ⟨⟨M₀⟩, hJEP⟩
    have hsat : T.IsSatisfiable := FirstOrder.Language.Theory.Model.isSatisfiable (M := M₀)
    refine ⟨hsat, fun φ => ?_⟩
    by_cases hφ : M₀ ⊨ φ
    · left
      intro N v xs
      obtain ⟨P, ⟨f⟩, ⟨g⟩⟩ := hJEP M₀ N.ulift
      have hP : P ⊨ φ := (f.map_sentence φ).mp hφ
      have hN' : N.ulift ⊨ φ := (g.map_sentence φ).mpr hP
      have hN : N ⊨ φ := ((uliftModelEquiv N).toElementaryEmbedding.map_sentence φ).mp hN'
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact hN
    · right
      intro N v xs
      obtain ⟨P, ⟨f⟩, ⟨g⟩⟩ := hJEP M₀ N.ulift
      have hnot : M₀ ⊨ ∼φ := by rwa [FirstOrder.Language.Sentence.realize_not]
      have hP : P ⊨ ∼φ := (f.map_sentence (∼φ)).mp hnot
      have hN' : N.ulift ⊨ ∼φ := (g.map_sentence (∼φ)).mpr hP
      have hN : N ⊨ ∼φ := ((uliftModelEquiv N).toElementaryEmbedding.map_sentence (∼φ)).mp hN'
      rw [Subsingleton.elim v default, Subsingleton.elim xs default]
      exact hN
