import OMAStatements.S_mo_413182_c2

/-!
Proof of `OMA.S_mo_413182_c2.main`:
1. Verbatim parent proof of `OMA.S_mo_413182.main` (the `coequalizer` proof from
   `proofs/mo-413182.lean` on `main` by @xor2k, PR #195239; first solved by @faddat, PR #204005).
2. Infinite symmetric product `SP^∞(X, x₀)`:
   - Extend any `σ : Equiv.Perm (Fin n)` to `Fin (n + 1)` fixing `Fin.last n`, proving
     `perm X n σ ≫ prodStep X x₀ n = prodStep X x₀ n ≫ perm X (n + 1) σ'`.
   - Descend `prodStep X x₀ n ≫ spπ X (n + 1)` along the coequalizer `spπ X n` to obtain
     `step n : SP X n ⟶ SP X (n + 1)`.
   - Form `SPInf := colimit (Functor.ofSequence step)` and prove the sequential colimit universal
     property via `NatTrans.ofSequence` / induction on `n - m`.
3. Binomial formula `SP^n(X ⨿ Y) ≅ ∐_{k : Fin (n+1)} (SP X k.1 ⨯ SP Y (n - k.1))` whenever
   `∀ Z, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z)`:
   - Expand `(X ⨿ Y)^n` as the coproduct `∐_{b : Fin n → Bool} term b` by induction on `n`,
     using colimit preservation of `Z ⨯ -` and `- ⨯ Z`.
   - Relate each `term b` to `X^k ⨯ Y^(n-k)` (`k = countX b`) via `isoTermOf`, proving the
     single master permutation compatibility lemma `isoTerm_compat`.
   - Construct mutually inverse morphisms `Φ : SP (X ⨿ Y) n ⟶ RHS` and `Ψ : RHS ⟶ SP (X ⨿ Y) n`
     using the universal properties of coproducts and coequalizers (preserved by `Z ⨯ -` and
     `- ⨯ Z`), and verify `Φ ≫ Ψ = 𝟙 _` and `Ψ ≫ Φ = 𝟙 _`.
4. Failure of the binomial formula in `AddCommGrpCat.{0}` at `Z2 = AddCommGrpCat.of (ZMod 2)`
   and `n = 2`:
   - Establish `(Z2 ⟶ Z2) ≃ Bool`, `(SP A 0 ⟶ Z2) ≃ Unit`, `(SP A 1 ⟶ Z2) ≃ (A ⟶ Z2)`,
     `(SP A 2 ⟶ Z2) ≃ (A ⟶ Z2)`, and `(U ⨯ V ⟶ Z2) ≃ (U ⟶ Z2) × (V ⟶ Z2)` in `AddCommGrpCat`.
   - Deduce `Fintype.card (LHS ⟶ Z2) = 4 ≠ 16 = Fintype.card (RHS ⟶ Z2)`, so `LHS ≅ RHS` is
     empty.

Credit: @pankajarm (corrected edition and proofs of infinite symmetric products, the binomial
coproduct formula, and its counterexample in `AddCommGrpCat`); preserves the finite symmetric
power `coequalizer` proof from `proofs/mo-413182.lean` on `main` by @xor2k (PR #195239; first
credited solver @faddat, PR #204005).
-/

noncomputable section

namespace OMA.Mo413182C2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_413182_c2

universe u v

section Part1

private lemma part1 :
    ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C]
      [HasColimits C] (X : C) (n : ℕ),
      perm X n 1 = 𝟙 _ ∧
      (∀ σ τ, perm X n (σ * τ) = perm X n σ ≫ perm X n τ) ∧
      ∃ (Q : C) (q : (∏ᶜ fun _ : Fin n => X) ⟶ Q),
        (∀ σ, perm X n σ ≫ q = q) ∧
        ∀ (Y : C) (f : (∏ᶜ fun _ : Fin n => X) ⟶ Y),
          (∀ σ, perm X n σ ≫ f = f) → ∃! g : Q ⟶ Y, q ≫ g = f := by
  classical
  intro C _ _ _ X n
  let P := ∏ᶜ fun _ : Fin n => X
  refine ⟨?_, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    simp [perm]
  · intro σ τ
    apply Pi.hom_ext
    intro i
    simp [perm, Category.assoc]
  · let a := Sigma.desc (fun σ : Equiv.Perm (Fin n) => perm X n σ)
    let b := Sigma.desc (fun _ : Equiv.Perm (Fin n) => 𝟙 P)
    refine ⟨coequalizer a b, coequalizer.π a b, ?_, ?_⟩
    · intro σ
      have h := congrArg (fun k => Sigma.ι (fun _ : Equiv.Perm (Fin n) => P) σ ≫ k)
        (coequalizer.condition a b)
      simpa [a, b, P, ← Category.assoc] using h
    · intro Y f hf
      have h : a ≫ f = b ≫ f := by
        apply Sigma.hom_ext
        intro σ
        simpa [a, b, P, ← Category.assoc] using hf σ
      refine ⟨coequalizer.desc f h, by simp, ?_⟩
      intro g hg
      apply coequalizer.hom_ext
      simpa using hg

end Part1

section SPHelpers

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [HasColimits C]

private lemma epi_spπ (X : C) (n : ℕ) : Epi (spπ X n) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

private lemma perm_comp_spπ (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    perm X n σ ≫ spπ X n = spπ X n := by
  unfold SP spπ
  let P := ∏ᶜ fun _ : Fin n => X
  let a := Sigma.desc (fun τ : Equiv.Perm (Fin n) => perm X n τ)
  let b := Sigma.desc (fun _ : Equiv.Perm (Fin n) => 𝟙 P)
  have h := congrArg (fun k => Sigma.ι (fun _ : Equiv.Perm (Fin n) => P) σ ≫ k)
    (coequalizer.condition a b)
  simpa [a, b, P, ← Category.assoc] using h

private def spDesc {X Y : C} {n : ℕ} (f : (∏ᶜ fun _ : Fin n => X) ⟶ Y)
    (hf : ∀ σ : Equiv.Perm (Fin n), perm X n σ ≫ f = f) : SP X n ⟶ Y :=
  coequalizer.desc f (by
    apply Sigma.hom_ext
    intro σ
    simpa [← Category.assoc] using hf σ)

private lemma spπ_desc {X Y : C} {n : ℕ} (f : (∏ᶜ fun _ : Fin n => X) ⟶ Y)
    (hf : ∀ σ : Equiv.Perm (Fin n), perm X n σ ≫ f = f) :
    spπ X n ≫ spDesc f hf = f :=
  coequalizer.π_desc f _

private lemma sp_hom_ext {X Y : C} {n : ℕ} (g₁ g₂ : SP X n ⟶ Y)
    (h : spπ X n ≫ g₁ = spπ X n ≫ g₂) : g₁ = g₂ :=
  coequalizer.hom_ext h

end SPHelpers

section Part2

private def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.1 < n then ⟨(σ ⟨i.1, h⟩).1, Nat.lt_succ_of_lt (σ ⟨i.1, h⟩).2⟩ else Fin.last n
  invFun i := if h : i.1 < n then ⟨(σ.symm ⟨i.1, h⟩).1, Nat.lt_succ_of_lt (σ.symm ⟨i.1, h⟩).2⟩
    else Fin.last n
  left_inv i := by
    by_cases h : i.1 < n
    · apply Fin.ext
      simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
    · have hi : i = Fin.last n := Fin.ext (by have := i.2; dsimp; omega)
      simp [hi]
  right_inv i := by
    by_cases h : i.1 < n
    · apply Fin.ext
      simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
    · have hi : i = Fin.last n := Fin.ext (by have := i.2; dsimp; omega)
      simp [hi]

private lemma part2 :
    ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C] [HasColimits C]
      (X : C) (x₀ : ⊤_ C ⟶ X),
      ∃ (step : ∀ n : ℕ, SP X n ⟶ SP X (n + 1)) (SPInf : C) (ι : ∀ n : ℕ, SP X n ⟶ SPInf),
        (∀ n : ℕ, spπ X n ≫ step n = prodStep X x₀ n ≫ spπ X (n + 1)) ∧
        (∀ n : ℕ, step n ≫ ι (n + 1) = ι n) ∧
        ∀ (Y : C) (f : ∀ n : ℕ, SP X n ⟶ Y),
          (∀ n : ℕ, step n ≫ f (n + 1) = f n) →
            ∃! g : SPInf ⟶ Y, ∀ n : ℕ, ι n ≫ g = f n := by
  intro C _ _ _ X x₀
  have hcompat : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      perm X n σ ≫ prodStep X x₀ n = prodStep X x₀ n ≫ perm X (n + 1) (extendPerm σ) := by
    intro n σ
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, perm, prodStep, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    by_cases h : i.1 < n
    · have h' : (extendPerm σ i).1 < n := by
        simp [extendPerm, h]
      simp only [h, ↓reduceDIte, h']
      have hidx : (⟨(extendPerm σ i).1, h'⟩ : Fin n) = σ ⟨i.1, h⟩ := by
        apply Fin.ext
        simp [extendPerm, h]
      rw [hidx]
      simp
    · have hnot : ¬ (extendPerm σ i).1 < n := by
        simp [extendPerm, h]
      simp only [h, ↓reduceDIte, hnot]
      rw [← Category.assoc, terminal.hom_ext (Pi.lift _ ≫ terminal.from _) (terminal.from _)]
  let step : ∀ n : ℕ, SP X n ⟶ SP X (n + 1) := fun n =>
    spDesc (prodStep X x₀ n ≫ spπ X (n + 1)) fun σ => by
      rw [← Category.assoc, hcompat n σ, Category.assoc, perm_comp_spπ]
  have hstep : ∀ n : ℕ, spπ X n ≫ step n = prodStep X x₀ n ≫ spπ X (n + 1) := fun n =>
    spπ_desc _ _
  let F : ℕ ⥤ C := Functor.ofSequence step
  let SPInf : C := colimit F
  let ι : ∀ n : ℕ, SP X n ⟶ SPInf := fun n => colimit.ι F n
  have hι : ∀ n : ℕ, step n ≫ ι (n + 1) = ι n := by
    intro n
    have h1 : F.map (homOfLE (Nat.le_add_right n 1)) ≫ colimit.ι F (n + 1) = colimit.ι F n :=
      colimit.w F (homOfLE (Nat.le_add_right n 1))
    rw [Functor.ofSequence_map_homOfLE_succ] at h1
    exact h1
  refine ⟨step, SPInf, ι, hstep, hι, fun Y f hf => ?_⟩
  let f' : ∀ n : ℕ, F.obj n ⟶ Y := f
  have hnat : ∀ (i j : ℕ) (h : i ⟶ j), F.map h ≫ f' j = f' i := by
    intro i j h
    have hij : i ≤ j := leOfHom h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero =>
      have heq : h = 𝟙 i := Subsingleton.elim _ _
      subst heq
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    | succ d ih =>
      have h1 : i ≤ i + d := Nat.le_add_right i d
      have h2 : i + d ≤ i + (d + 1) := Nat.le_add_right (i + d) 1
      have hcomp : h = homOfLE h1 ≫ homOfLE h2 := Subsingleton.elim _ _
      rw [hcomp, Functor.map_comp, Category.assoc]
      have hstep_map : F.map (homOfLE h2) ≫ f' (i + (d + 1)) = f' (i + d) := by
        change (Functor.ofSequence step).map (homOfLE h2) ≫ f (i + (d + 1)) = f (i + d)
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact hf (i + d)
      rw [hstep_map]
      exact ih (homOfLE h1) h1
  let c : Cocone F :=
    { pt := Y
      ι :=
        { app := f'
          naturality := fun i j h => by
            change F.map h ≫ f' j = f' i ≫ 𝟙 Y
            rw [Category.comp_id]
            exact hnat i j h } }
  refine ⟨colimit.desc F c, fun n => colimit.ι_desc c n, fun g hg => ?_⟩
  apply colimit.hom_ext
  intro n
  exact (hg n).trans (colimit.ι_desc c n).symm

end Part2

section Part3

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] [HasColimits C]

private abbrev term (X Y : C) (n : ℕ) (b : Fin n → Bool) : C :=
  ∏ᶜ fun i : Fin n => if b i then Y else X

private def termInc (X Y : C) (n : ℕ) (b : Fin n → Bool) :
    term X Y n b ⟶ (∏ᶜ fun _ : Fin n => X ⨿ Y) :=
  Pi.lift fun i =>
    match hb : b i with
    | false => Pi.π (fun j : Fin n => if b j then Y else X) i ≫
        eqToHom (by rw [hb]; rfl) ≫ coprod.inl
    | true => Pi.π (fun j : Fin n => if b j then Y else X) i ≫
        eqToHom (by rw [hb]; rfl) ≫ coprod.inr

private lemma termInc_π_false (X Y : C) (n : ℕ) (b : Fin n → Bool) (i : Fin n)
    (hb : b i = false) :
    termInc X Y n b ≫ Pi.π (fun _ : Fin n => X ⨿ Y) i =
      Pi.π (fun j : Fin n => if b j then Y else X) i ≫
        eqToHom (by rw [hb]; rfl) ≫ coprod.inl := by
  simp only [termInc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  split
  · rfl
  · rename_i h; rw [hb] at h; cases h

private lemma termInc_π_true (X Y : C) (n : ℕ) (b : Fin n → Bool) (i : Fin n)
    (hb : b i = true) :
    termInc X Y n b ≫ Pi.π (fun _ : Fin n => X ⨿ Y) i =
      Pi.π (fun j : Fin n => if b j then Y else X) i ≫
        eqToHom (by rw [hb]; rfl) ≫ coprod.inr := by
  simp only [termInc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  split
  · rename_i h; rw [hb] at h; cases h
  · rfl

omit [HasColimits C] in
private lemma preservesColimits_prod_flip
    (hpres : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z)) (Z : C) :
    PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.flip.obj Z) := by
  have _ := hpres Z
  let e : Limits.prod.functor.obj Z ≅ Limits.prod.functor.flip.obj Z :=
    NatIso.ofComponents (fun A => Limits.prod.braiding Z A) (fun f => by
      change Limits.prod.map (𝟙 Z) f ≫ Limits.prod.lift Limits.prod.snd Limits.prod.fst =
        Limits.prod.lift Limits.prod.snd Limits.prod.fst ≫ Limits.prod.map f (𝟙 Z)
      refine Limits.prod.hom_ext ?_ ?_ <;> simp)
  exact ⟨fun {_} _ => preservesColimitsOfShape_of_natIso e⟩

private def prodSplitIso (Z : C) (n : ℕ) :
    (∏ᶜ fun _ : Fin (n + 1) => Z) ≅ (∏ᶜ fun _ : Fin n => Z) ⨯ Z where
  hom := Limits.prod.lift (Pi.lift fun i : Fin n => Pi.π (fun _ : Fin (n + 1) => Z) i.castSucc)
    (Pi.π (fun _ : Fin (n + 1) => Z) (Fin.last n))
  inv := Pi.lift fun i : Fin (n + 1) =>
    Fin.lastCases Limits.prod.snd (fun j => Limits.prod.fst ≫ Pi.π (fun _ : Fin n => Z) j) i
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Category.assoc, Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
        Fin.lastCases_last, Limits.prod.lift_snd]
    · simp only [Category.assoc, Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
        Fin.lastCases_castSucc, Limits.prod.lift_fst_assoc]
  inv_hom_id := by
    refine Limits.prod.hom_ext ?_ ?_
    · apply Pi.hom_ext
      intro j
      simp only [Category.assoc, Category.id_comp, Limits.prod.lift_fst, limit.lift_π,
        Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc]
    · simp only [Category.assoc, Category.id_comp, Limits.prod.lift_snd, limit.lift_π,
        Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_last]

private def snocBool {n : ℕ} (b : Fin n → Bool) (c : Bool) : Fin (n + 1) → Bool :=
  Fin.lastCases c b

private def termSplitIso (X Y : C) (n : ℕ) (b : Fin n → Bool) (c : Bool) :
    term X Y (n + 1) (snocBool b c) ≅ term X Y n b ⨯ (if c then Y else X) where
  hom := Limits.prod.lift
    (Pi.lift fun j : Fin n =>
      Pi.π (fun i : Fin (n + 1) => if snocBool b c i then Y else X) j.castSucc ≫
        eqToHom (by simp [snocBool]))
    (Pi.π (fun i : Fin (n + 1) => if snocBool b c i then Y else X) (Fin.last n) ≫
      eqToHom (by simp [snocBool]))
  inv := Pi.lift fun i : Fin (n + 1) =>
    Fin.lastCases (motive := fun i => term X Y n b ⨯ (if c then Y else X) ⟶
        (if snocBool b c i then Y else X))
      (Limits.prod.snd ≫ eqToHom (by simp [snocBool]))
      (fun j => Limits.prod.fst ≫ Pi.π (fun k : Fin n => if b k then Y else X) j ≫
        eqToHom (by simp [snocBool]))
      i
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Category.assoc, Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
        Fin.lastCases_last, Limits.prod.lift_snd_assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    · simp only [Category.assoc, Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app,
        Fin.lastCases_castSucc, Limits.prod.lift_fst_assoc, limit.lift_π_assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
  inv_hom_id := by
    refine Limits.prod.hom_ext ?_ ?_
    · apply Pi.hom_ext
      intro j
      simp only [Category.assoc, Category.id_comp, Limits.prod.lift_fst_assoc,
        limit.lift_π, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    · simp only [Category.assoc, Category.id_comp, Limits.prod.lift_snd, limit.lift_π_assoc,
        Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_last, eqToHom_trans, eqToHom_refl,
        Category.comp_id]

private lemma termSplit_compat_false (X Y : C) (n : ℕ) (b : Fin n → Bool) :
    (termSplitIso X Y n b false).inv ≫ termInc X Y (n + 1) (snocBool b false) ≫
      (prodSplitIso (X ⨿ Y) n).hom =
    Limits.prod.map (termInc X Y n b) coprod.inl := by
  refine Limits.prod.hom_ext ?_ ?_
  · apply Pi.hom_ext
    intro j
    simp only [Category.assoc, prodSplitIso, Limits.prod.lift_fst, limit.lift_π,
      Fan.mk_pt, Fan.mk_π_app]
    erw [Limits.prod.map_fst_assoc]
    cases hb : b j
    · have hsnoc : snocBool b false j.castSucc = false := by simp [snocBool, hb]
      rw [termInc_π_false X Y (n + 1) (snocBool b false) j.castSucc hsnoc,
        termInc_π_false X Y n b j hb]
      simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc,
        Category.assoc, eqToHom_trans_assoc]
    · have hsnoc : snocBool b false j.castSucc = true := by simp [snocBool, hb]
      rw [termInc_π_true X Y (n + 1) (snocBool b false) j.castSucc hsnoc,
        termInc_π_true X Y n b j hb]
      simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc,
        Category.assoc, eqToHom_trans_assoc]
  · simp only [Category.assoc, prodSplitIso, Limits.prod.lift_snd, Limits.prod.map_snd]
    have hlast : snocBool b false (Fin.last n) = false := by simp [snocBool]
    rw [termInc_π_false X Y (n + 1) (snocBool b false) (Fin.last n) hlast]
    simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_last,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

private lemma termSplit_compat_true (X Y : C) (n : ℕ) (b : Fin n → Bool) :
    (termSplitIso X Y n b true).inv ≫ termInc X Y (n + 1) (snocBool b true) ≫
      (prodSplitIso (X ⨿ Y) n).hom =
    Limits.prod.map (termInc X Y n b) coprod.inr := by
  refine Limits.prod.hom_ext ?_ ?_
  · apply Pi.hom_ext
    intro j
    simp only [Category.assoc, prodSplitIso, Limits.prod.lift_fst, limit.lift_π,
      Fan.mk_pt, Fan.mk_π_app]
    erw [Limits.prod.map_fst_assoc]
    cases hb : b j
    · have hsnoc : snocBool b true j.castSucc = false := by simp [snocBool, hb]
      rw [termInc_π_false X Y (n + 1) (snocBool b true) j.castSucc hsnoc,
        termInc_π_false X Y n b j hb]
      simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc,
        Category.assoc, eqToHom_trans_assoc]
    · have hsnoc : snocBool b true j.castSucc = true := by simp [snocBool, hb]
      rw [termInc_π_true X Y (n + 1) (snocBool b true) j.castSucc hsnoc,
        termInc_π_true X Y n b j hb]
      simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_castSucc,
        Category.assoc, eqToHom_trans_assoc]
  · simp only [Category.assoc, prodSplitIso, Limits.prod.lift_snd, Limits.prod.map_snd]
    have hlast : snocBool b true (Fin.last n) = true := by simp [snocBool]
    rw [termInc_π_true X Y (n + 1) (snocBool b true) (Fin.last n) hlast]
    simp only [termSplitIso, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, Fin.lastCases_last,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

private def termIsColimit
    (hpres : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z))
    (X Y : C) : ∀ n : ℕ,
      IsColimit (Cofan.mk (∏ᶜ fun _ : Fin n => X ⨿ Y) (termInc X Y n))
  | 0 =>
      Cofan.IsColimit.mk _
        (fun s => (Pi.lift fun i : Fin 0 => Fin.elim0 i) ≫ s.inj (fun i => Fin.elim0 i))
        (fun s b => by
          have hb : b = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
          subst hb
          change termInc X Y 0 (fun i => Fin.elim0 i) ≫
            (Pi.lift fun i : Fin 0 => Fin.elim0 i) ≫ s.inj (fun i => Fin.elim0 i) = _
          rw [← Category.assoc]
          have hid : termInc X Y 0 (fun i => Fin.elim0 i) ≫
              Pi.lift (fun i : Fin 0 => Fin.elim0 i) = 𝟙 _ := by
            apply Pi.hom_ext
            intro i
            exact Fin.elim0 i
          rw [hid, Category.id_comp])
        (fun s m hm => by
          have hid : Pi.lift (fun i : Fin 0 => Fin.elim0 i) ≫
              termInc X Y 0 (fun i => Fin.elim0 i) = 𝟙 (∏ᶜ fun _ : Fin 0 => X ⨿ Y) := by
            apply Pi.hom_ext
            intro i
            exact Fin.elim0 i
          have h0 : termInc X Y 0 (fun i => Fin.elim0 i) ≫ m = s.inj (fun i => Fin.elim0 i) :=
            hm (fun i => Fin.elim0 i)
          calc m = 𝟙 (∏ᶜ fun _ : Fin 0 => X ⨿ Y) ≫ m := (Category.id_comp m).symm
            _ = (Pi.lift (fun i : Fin 0 => Fin.elim0 i) ≫
                  termInc X Y 0 (fun i => Fin.elim0 i)) ≫ m := by rw [hid]
            _ = Pi.lift (fun i : Fin 0 => Fin.elim0 i) ≫ s.inj (fun i => Fin.elim0 i) := by
                  rw [Category.assoc, h0])
  | n + 1 => by
      have ih := termIsColimit hpres X Y n
      have _ := hpres
      have _ : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.flip.obj Z) :=
        preservesColimits_prod_flip hpres
      let hP : IsColimit (Cofan.mk ((∏ᶜ fun _ : Fin n => X ⨿ Y) ⨯ (X ⨿ Y))
          (fun b' => Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)))) :=
        isColimitCofanMkObjOfIsColimit (Limits.prod.functor.flip.obj (X ⨿ Y))
          (term X Y n) (termInc X Y n) ih
      let hBin : ∀ b' : Fin n → Bool,
          IsColimit (BinaryCofan.mk
            (Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y))
            (Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y))) :=
        fun b' => (isColimitMapCoconeBinaryCofanEquiv (Limits.prod.functor.obj (term X Y n b'))
          coprod.inl coprod.inr)
          (isColimitOfPreserves (Limits.prod.functor.obj (term X Y n b')) (coprodIsCoprod X Y))
      let dBin : ∀ (s : Cofan (term X Y (n + 1))) (b' : Fin n → Bool),
          term X Y n b' ⨯ (X ⨿ Y) ⟶ s.pt := fun s b' =>
        BinaryCofan.IsColimit.desc (hBin b')
          ((termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false))
          ((termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true))
      let dAll : ∀ s : Cofan (term X Y (n + 1)),
          (∏ᶜ fun _ : Fin n => X ⨿ Y) ⨯ (X ⨿ Y) ⟶ s.pt := fun s =>
        Cofan.IsColimit.desc hP (dBin s)
      refine Cofan.IsColimit.mk _ (fun s => (prodSplitIso (X ⨿ Y) n).hom ≫ dAll s)
        (fun s b => ?_) (fun s m hm => ?_)
      · generalize hb' : (fun j : Fin n => b j.castSucc) = b'
        generalize hc : b (Fin.last n) = c
        have hbeq : b = snocBool b' c := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [snocBool, hc]
          · simp [snocBool, ← hb']
        subst hbeq
        cases c
        · dsimp only [Cofan.inj, Cofan.mk_pt, Cofan.mk_ι_app]
          rw [← Category.assoc]
          have h1 := termSplit_compat_false X Y n b'
          have h2 : termInc X Y (n + 1) (snocBool b' false) ≫ (prodSplitIso (X ⨿ Y) n).hom =
              (termSplitIso X Y n b' false).hom ≫ Limits.prod.map (termInc X Y n b') coprod.inl := by
            rw [← Iso.inv_comp_eq]
            exact h1
          rw [h2, Category.assoc]
          have hmap : Limits.prod.map (termInc X Y n b') (coprod.inl : X ⟶ X ⨿ Y) =
              Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) := by
            rw [Limits.prod.map_map, Category.id_comp, Category.comp_id]
          have hfac1 : Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) ≫ dAll s = dBin s b' :=
            Cofan.IsColimit.fac hP (dBin s) b'
          erw [hmap]
          rw [Category.assoc, hfac1]
          have hfac2 : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫ dBin s b' =
              (termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false) :=
            (hBin b').fac
              (BinaryCofan.mk
                ((termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false))
                ((termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true)))
              ⟨WalkingPair.left⟩
          rw [hfac2, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          rfl
        · dsimp only [Cofan.inj, Cofan.mk_pt, Cofan.mk_ι_app]
          rw [← Category.assoc]
          have h1 := termSplit_compat_true X Y n b'
          have h2 : termInc X Y (n + 1) (snocBool b' true) ≫ (prodSplitIso (X ⨿ Y) n).hom =
              (termSplitIso X Y n b' true).hom ≫ Limits.prod.map (termInc X Y n b') coprod.inr := by
            rw [← Iso.inv_comp_eq]
            exact h1
          rw [h2, Category.assoc]
          have hmap : Limits.prod.map (termInc X Y n b') (coprod.inr : Y ⟶ X ⨿ Y) =
              Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) := by
            rw [Limits.prod.map_map, Category.id_comp, Category.comp_id]
          have hfac1 : Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) ≫ dAll s = dBin s b' :=
            Cofan.IsColimit.fac hP (dBin s) b'
          erw [hmap]
          rw [Category.assoc, hfac1]
          have hfac2 : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫ dBin s b' =
              (termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true) :=
            (hBin b').fac
              (BinaryCofan.mk
                ((termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false))
                ((termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true)))
              ⟨WalkingPair.right⟩
          rw [hfac2, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          rfl
      · dsimp only [Cofan.mk_pt]
        rw [← Iso.inv_comp_eq]
        refine Cofan.IsColimit.hom_ext hP _ _ fun b' => ?_
        have hfac1 : Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) ≫ dAll s = dBin s b' :=
          Cofan.IsColimit.fac hP (dBin s) b'
        dsimp only [Cofan.inj, Cofan.mk_pt, Cofan.mk_ι_app]
        rw [hfac1]
        refine BinaryCofan.IsColimit.hom_ext (hBin b') ?_ ?_
        · have hfac2 : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫ dBin s b' =
              (termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false) :=
            (hBin b').fac
              (BinaryCofan.mk
                ((termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false))
                ((termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true)))
              ⟨WalkingPair.left⟩
          change Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) ≫
              (prodSplitIso (X ⨿ Y) n).inv ≫ m =
            Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫ dBin s b'
          rw [hfac2, ← Category.assoc, ← Category.assoc]
          have hmap : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inl : X ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) =
              Limits.prod.map (termInc X Y n b') (coprod.inl : X ⟶ X ⨿ Y) := by
            rw [Limits.prod.map_map, Category.id_comp, Category.comp_id]
          rw [hmap]
          erw [← termSplit_compat_false X Y n b']
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          exact congrArg ((termSplitIso X Y n b' false).inv ≫ ·) (hm (snocBool b' false))
        · have hfac2 : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫ dBin s b' =
              (termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true) :=
            (hBin b').fac
              (BinaryCofan.mk
                ((termSplitIso X Y n b' false).inv ≫ s.inj (snocBool b' false))
                ((termSplitIso X Y n b' true).inv ≫ s.inj (snocBool b' true)))
              ⟨WalkingPair.right⟩
          change Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) ≫
              (prodSplitIso (X ⨿ Y) n).inv ≫ m =
            Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫ dBin s b'
          rw [hfac2, ← Category.assoc, ← Category.assoc]
          have hmap : Limits.prod.map (𝟙 (term X Y n b')) (coprod.inr : Y ⟶ X ⨿ Y) ≫
              Limits.prod.map (termInc X Y n b') (𝟙 (X ⨿ Y)) =
              Limits.prod.map (termInc X Y n b') (coprod.inr : Y ⟶ X ⨿ Y) := by
            rw [Limits.prod.map_map, Category.id_comp, Category.comp_id]
          rw [hmap]
          erw [← termSplit_compat_true X Y n b']
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          exact congrArg ((termSplitIso X Y n b' true).inv ≫ ·) (hm (snocBool b' true))

private def countX {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => b i = false).card

private lemma countX_le {n : ℕ} (b : Fin n → Bool) : countX b ≤ n := by
  calc countX b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private abbrev countXFin {n : ℕ} (b : Fin n → Bool) : Fin (n + 1) :=
  ⟨countX b, Nat.lt_succ_of_le (countX_le b)⟩

private def stdEquiv {n : ℕ} (b : Fin n → Bool) :
    Fin n ≃ Fin (countX b) ⊕ Fin (n - countX b) := by
  have h1 : Fintype.card {i : Fin n // b i = false} = countX b := by
    rw [Fintype.card_subtype]
    rfl
  have h2 : Fintype.card {i : Fin n // ¬ b i = false} = n - countX b := by
    have hsum := Fintype.card_subtype_compl (fun i : Fin n => b i = false)
    rw [Fintype.card_fin, h1] at hsum
    exact hsum
  exact (Equiv.sumCompl (fun i : Fin n => b i = false)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq h1) (Fintype.equivFinOfCardEq h2))

private lemma stdEquiv_isLeft {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    b i = false ↔ (stdEquiv b i).isLeft := by
  dsimp only [stdEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  by_cases h : b i = false
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j : Fin n => b j = false) h]
    simp [h]
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j : Fin n => b j = false) h]
    simp [h]

private def bkBool (n : ℕ) (k : Fin (n + 1)) : Fin n → Bool :=
  fun i => decide (k.1 ≤ i.1)

private def bkEquiv (n : ℕ) (k : Fin (n + 1)) :
    Fin n ≃ Fin k.1 ⊕ Fin (n - k.1) where
  toFun i := if h : i.1 < k.1 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k.1, by omega⟩
  invFun s := match s with
    | Sum.inl j => ⟨j.1, by have := j.2; have := k.2; omega⟩
    | Sum.inr j => ⟨k.1 + j.1, by have := j.2; have := k.2; omega⟩
  left_inv i := by
    by_cases h : i.1 < k.1
    · simp [h]
    · simp [h]; ext; dsimp; omega
  right_inv s := by
    cases s with
    | inl j => simp [j.2]
    | inr j =>
      have h : ¬ k.1 + j.1 < k.1 := by omega
      simp [h]

private lemma bkEquiv_isLeft (n : ℕ) (k : Fin (n + 1)) (i : Fin n) :
    bkBool n k i = false ↔ (bkEquiv n k i).isLeft := by
  dsimp only [bkBool, bkEquiv]
  by_cases h : i.1 < k.1
  · have hnot : ¬ k.1 ≤ i.1 := by omega
    simp [h, hnot]
  · have hle : k.1 ≤ i.1 := by omega
    simp [h, hle]

private lemma countX_comp_perm {n : ℕ} (b : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    countX (b ∘ σ) = countX b := by
  dsimp only [countX]
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

private lemma countX_bkBool (n : ℕ) (k : Fin (n + 1)) :
    countX (bkBool n k) = k.1 := by
  dsimp only [countX, bkBool]
  have hcard : (Finset.univ.filter fun i : Fin n => decide (k.1 ≤ i.1) = false).card =
      (Finset.univ : Finset (Fin k.1)).card := by
    refine Finset.card_bij
      (fun i hi => (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not] at hi
        omega⟩ : Fin k.1))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin k.1 => x.1) h))
      (fun j _ => ⟨⟨j.1, by have := j.2; have := k.2; omega⟩, ?_, by ext; rfl⟩)
    simp
  simpa using hcard

private def isoTermOf (X Y : C) (n : ℕ) (b : Fin n → Bool) (k : Fin (n + 1))
    (e : Fin n ≃ Fin k.1 ⊕ Fin (n - k.1))
    (he : ∀ i : Fin n, b i = false ↔ (e i).isLeft) :
    term X Y n b ≅ (∏ᶜ fun _ : Fin k.1 => X) ⨯ (∏ᶜ fun _ : Fin (n - k.1) => Y) where
  hom := Limits.prod.lift
    (Pi.lift fun j : Fin k.1 =>
      Pi.π (fun i : Fin n => if b i then Y else X) (e.symm (Sum.inl j)) ≫
        eqToHom (by
          have hb : b (e.symm (Sum.inl j)) = false := (he _).mpr (by simp)
          rw [hb]; rfl))
    (Pi.lift fun j : Fin (n - k.1) =>
      Pi.π (fun i : Fin n => if b i then Y else X) (e.symm (Sum.inr j)) ≫
        eqToHom (by
          have hb : b (e.symm (Sum.inr j)) = true := by
            cases h : b (e.symm (Sum.inr j))
            · exfalso; have := (he _).mp h; simp at this
            · rfl
          rw [hb]; rfl))
  inv := Pi.lift fun i : Fin n =>
    match h : e i with
    | Sum.inl j => Limits.prod.fst ≫ Pi.π (fun _ : Fin k.1 => X) j ≫
        eqToHom (by
          have hb : b i = false := (he i).mpr (by simp [h])
          rw [hb]; rfl)
    | Sum.inr j => Limits.prod.snd ≫ Pi.π (fun _ : Fin (n - k.1) => Y) j ≫
        eqToHom (by
          have hb : b i = true := by
            cases hb0 : b i
            · exfalso; have := (he i).mp hb0; simp [h] at this
            · rfl
          rw [hb]; rfl)
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Category.id_comp, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    split
    · next j h =>
      simp only [Limits.prod.lift_fst_assoc, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
      have hi : e.symm (Sum.inl j) = i := by rw [← h, Equiv.symm_apply_apply]
      subst hi
      simp
    · next j h =>
      simp only [Limits.prod.lift_snd_assoc, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
      have hi : e.symm (Sum.inr j) = i := by rw [← h, Equiv.symm_apply_apply]
      subst hi
      simp
  inv_hom_id := by
    refine Limits.prod.hom_ext ?_ ?_
    · apply Pi.hom_ext
      intro j
      simp only [Category.assoc, Category.id_comp, Limits.prod.lift_fst_assoc,
        limit.lift_π, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
      split
      · next j' h =>
        have hj : j' = j := Sum.inl.inj (h.symm.trans (Equiv.apply_symm_apply e (Sum.inl j)))
        subst hj
        simp
      · next j' h =>
        have hc := h.symm.trans (Equiv.apply_symm_apply e (Sum.inl j))
        cases hc
    · apply Pi.hom_ext
      intro j
      simp only [Category.assoc, Category.id_comp, Limits.prod.lift_snd_assoc,
        limit.lift_π, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
      split
      · next j' h =>
        have hc := h.symm.trans (Equiv.apply_symm_apply e (Sum.inr j))
        cases hc
      · next j' h =>
        have hj : j' = j := Sum.inr.inj (h.symm.trans (Equiv.apply_symm_apply e (Sum.inr j)))
        subst hj
        simp

private lemma isoTerm_compat (X Y : C) (n : ℕ) (b₁ b₂ : Fin n → Bool) (k : Fin (n + 1))
    (e₁ e₂ : Fin n ≃ Fin k.1 ⊕ Fin (n - k.1))
    (he₁ : ∀ i : Fin n, b₁ i = false ↔ (e₁ i).isLeft)
    (he₂ : ∀ i : Fin n, b₂ i = false ↔ (e₂ i).isLeft)
    (τX : Equiv.Perm (Fin k.1)) (τY : Equiv.Perm (Fin (n - k.1))) :
    let σ : Equiv.Perm (Fin n) := e₂.trans ((Equiv.sumCongr τX τY).trans e₁.symm)
    (isoTermOf X Y n b₁ k e₁ he₁).hom ≫
      Limits.prod.map (perm X k.1 τX) (perm Y (n - k.1) τY) ≫
      (isoTermOf X Y n b₂ k e₂ he₂).inv ≫ termInc X Y n b₂ =
    termInc X Y n b₁ ≫ perm (X ⨿ Y) n σ := by
  intro σ
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, perm, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  cases h2 : e₂ i with
  | inl j =>
    have hb2 : b₂ i = false := (he₂ i).mpr (by simp [h2])
    have hσ : σ i = e₁.symm (Sum.inl (τX j)) := by simp [σ, h2]
    have hb1 : b₁ (e₁.symm (Sum.inl (τX j))) = false := (he₁ _).mpr (by simp)
    rw [hσ, termInc_π_false X Y n b₂ i hb2, termInc_π_false X Y n b₁ _ hb1]
    simp only [isoTermOf, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
    split
    · next j' h' =>
      have hj : j' = j := Sum.inl.inj (h'.symm.trans h2)
      subst hj
      simp only [Category.assoc, Limits.prod.map_fst_assoc, Limits.prod.lift_fst_assoc,
        limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · next j' h' =>
      have hc := h'.symm.trans h2
      cases hc
  | inr j =>
    have hb2 : b₂ i = true := by
      cases hb0 : b₂ i
      · exfalso; have := (he₂ i).mp hb0; simp [h2] at this
      · rfl
    have hσ : σ i = e₁.symm (Sum.inr (τY j)) := by simp [σ, h2]
    have hb1 : b₁ (e₁.symm (Sum.inr (τY j))) = true := by
      cases hb0 : b₁ (e₁.symm (Sum.inr (τY j)))
      · exfalso; have := (he₁ _).mp hb0; simp at this
      · rfl
    rw [hσ, termInc_π_true X Y n b₂ i hb2, termInc_π_true X Y n b₁ _ hb1]
    simp only [isoTermOf, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
    split
    · next j' h' =>
      have hc := h'.symm.trans h2
      cases hc
    · next j' h' =>
      have hj : j' = j := Sum.inr.inj (h'.symm.trans h2)
      subst hj
      simp only [Category.assoc, Limits.prod.map_snd_assoc, Limits.prod.lift_snd_assoc,
        limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]

private lemma isoTerm_cast (X Y : C) (n : ℕ) (b : Fin n → Bool)
    {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂)
    (e₁ : Fin n ≃ Fin k₁.1 ⊕ Fin (n - k₁.1))
    (he₁ : ∀ i : Fin n, b i = false ↔ (e₁ i).isLeft) :
    let e₂ : Fin n ≃ Fin k₂.1 ⊕ Fin (n - k₂.1) :=
      e₁.trans (Equiv.sumCongr (Fin.castOrderIso (congrArg Fin.val hk)).toEquiv
        (Fin.castOrderIso (by rw [hk])).toEquiv)
    let he₂ : ∀ i : Fin n, b i = false ↔ (e₂ i).isLeft := fun i => by
      rw [he₁ i]
      dsimp only [e₂]
      rw [Equiv.trans_apply]
      cases e₁ i <;> simp [Equiv.sumCongr_apply]
    (isoTermOf X Y n b k₂ e₂ he₂).hom ≫
      Limits.prod.map (spπ X k₂.1) (spπ Y (n - k₂.1)) ≫
      Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k₂ =
    (isoTermOf X Y n b k₁ e₁ he₁).hom ≫
      Limits.prod.map (spπ X k₁.1) (spπ Y (n - k₁.1)) ≫
      Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k₁ := by
  subst hk
  intro e₂ he₂
  have heq : e₂ = e₁ := by
    apply Equiv.ext
    intro i
    dsimp only [e₂]
    rw [Equiv.trans_apply]
    cases e₁ i <;> rfl
  have hIso : ∀ (e' : Fin n ≃ Fin k₁.1 ⊕ Fin (n - k₁.1))
      (he' : ∀ i : Fin n, b i = false ↔ (e' i).isLeft),
      e' = e₁ → isoTermOf X Y n b k₁ e' he' = isoTermOf X Y n b k₁ e₁ he₁ := by
    rintro _ _ rfl; rfl
  rw [hIso e₂ he₂ heq]

private lemma perm_sum_decompose {α β : Type} (e : α ⊕ β ≃ α ⊕ β)
    (hleft : ∀ s : α ⊕ β, s.isLeft ↔ (e s).isLeft) :
    ∃ (τ₁ : Equiv.Perm α) (τ₂ : Equiv.Perm β), e = Equiv.sumCongr τ₁ τ₂ := by
  have hinl : ∀ a : α, ∃ a' : α, e (Sum.inl a) = Sum.inl a' := by
    intro a
    cases h : e (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b' => exfalso; have := (hleft (Sum.inl a)).mp rfl; simp [h] at this
  have hinr : ∀ b : β, ∃ b' : β, e (Sum.inr b) = Sum.inr b' := by
    intro b
    cases h : e (Sum.inr b) with
    | inr b' => exact ⟨b', rfl⟩
    | inl a' => exfalso; have := (hleft (Sum.inr b)).mpr (by simp [h]); simp at this
  have hsymm_left : ∀ s : α ⊕ β, s.isLeft ↔ (e.symm s).isLeft := by
    intro s
    have := hleft (e.symm s)
    simpa using this.symm
  have hinl_inv : ∀ a : α, ∃ a' : α, e.symm (Sum.inl a) = Sum.inl a' := by
    intro a
    cases h : e.symm (Sum.inl a) with
    | inl a' => exact ⟨a', rfl⟩
    | inr b' => exfalso; have := (hsymm_left (Sum.inl a)).mp rfl; simp [h] at this
  have hinr_inv : ∀ b : β, ∃ b' : β, e.symm (Sum.inr b) = Sum.inr b' := by
    intro b
    cases h : e.symm (Sum.inr b) with
    | inr b' => exact ⟨b', rfl⟩
    | inl a' => exfalso; have := (hsymm_left (Sum.inr b)).mpr (by simp [h]); simp at this
  let τ₁ : Equiv.Perm α :=
    { toFun := fun a => Classical.choose (hinl a)
      invFun := fun a => Classical.choose (hinl_inv a)
      left_inv := fun a => by
        have h1 := Classical.choose_spec (hinl a)
        have h2 := Classical.choose_spec (hinl_inv (Classical.choose (hinl a)))
        have h3 : Sum.inl (Classical.choose (hinl_inv (Classical.choose (hinl a)))) =
            (Sum.inl a : α ⊕ β) := by
          rw [← h2, ← h1, Equiv.symm_apply_apply]
        exact Sum.inl.inj h3
      right_inv := fun a => by
        have h1 := Classical.choose_spec (hinl_inv a)
        have h2 := Classical.choose_spec (hinl (Classical.choose (hinl_inv a)))
        have h3 : Sum.inl (Classical.choose (hinl (Classical.choose (hinl_inv a)))) =
            (Sum.inl a : α ⊕ β) := by
          rw [← h2, ← h1, Equiv.apply_symm_apply]
        exact Sum.inl.inj h3 }
  let τ₂ : Equiv.Perm β :=
    { toFun := fun b => Classical.choose (hinr b)
      invFun := fun b => Classical.choose (hinr_inv b)
      left_inv := fun b => by
        have h1 := Classical.choose_spec (hinr b)
        have h2 := Classical.choose_spec (hinr_inv (Classical.choose (hinr b)))
        have h3 : Sum.inr (Classical.choose (hinr_inv (Classical.choose (hinr b)))) =
            (Sum.inr b : α ⊕ β) := by
          rw [← h2, ← h1, Equiv.symm_apply_apply]
        exact Sum.inr.inj h3
      right_inv := fun b => by
        have h1 := Classical.choose_spec (hinr_inv b)
        have h2 := Classical.choose_spec (hinr (Classical.choose (hinr_inv b)))
        have h3 : Sum.inr (Classical.choose (hinr (Classical.choose (hinr_inv b)))) =
            (Sum.inr b : α ⊕ β) := by
          rw [← h2, ← h1, Equiv.apply_symm_apply]
        exact Sum.inr.inj h3 }
  refine ⟨τ₁, τ₂, Equiv.ext fun s => ?_⟩
  cases s with
  | inl a => exact (Classical.choose_spec (hinl a))
  | inr b => exact (Classical.choose_spec (hinr b))

private lemma spProd_desc
    (hpres : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z))
    (X Y W : C) (k m : ℕ)
    (f : (∏ᶜ fun _ : Fin k => X) ⨯ (∏ᶜ fun _ : Fin m => Y) ⟶ W)
    (hfX : ∀ τX : Equiv.Perm (Fin k), Limits.prod.map (perm X k τX) (𝟙 _) ≫ f = f)
    (hfY : ∀ τY : Equiv.Perm (Fin m), Limits.prod.map (𝟙 _) (perm Y m τY) ≫ f = f) :
    ∃ g : SP X k ⨯ SP Y m ⟶ W,
      Limits.prod.map (spπ X k) (spπ Y m) ≫ g = f := by
  have _ := hpres (SP X k)
  have _ := preservesColimits_prod_flip hpres (∏ᶜ fun _ : Fin m => Y)
  let PX := ∏ᶜ fun _ : Fin k => X
  let PY := ∏ᶜ fun _ : Fin m => Y
  let aX := Sigma.desc (fun τ : Equiv.Perm (Fin k) => perm X k τ)
  let bX := Sigma.desc (fun _ : Equiv.Perm (Fin k) => 𝟙 PX)
  let hcX := isColimitCoforkMapOfIsColimit (Limits.prod.functor.flip.obj PY)
    (coequalizer.condition aX bX) (coequalizerIsCoequalizer aX bX)
  have hfX_cond : (Limits.prod.functor.flip.obj PY).map aX ≫ f =
      (Limits.prod.functor.flip.obj PY).map bX ≫ f := by
    let hSX := isColimitOfHasCoproductOfPreservesColimit (Limits.prod.functor.flip.obj PY)
      (fun _ : Equiv.Perm (Fin k) => PX)
    refine Cofan.IsColimit.hom_ext hSX _ _ fun τ => ?_
    change Limits.prod.map (Sigma.ι (fun _ : Equiv.Perm (Fin k) => PX) τ) (𝟙 PY) ≫
        Limits.prod.map aX (𝟙 PY) ≫ f =
      Limits.prod.map (Sigma.ι (fun _ : Equiv.Perm (Fin k) => PX) τ) (𝟙 PY) ≫
        Limits.prod.map bX (𝟙 PY) ≫ f
    rw [← Category.assoc, ← Category.assoc, Limits.prod.map_map, Limits.prod.map_map,
      Category.id_comp, Sigma.ι_desc, Sigma.ι_desc, Limits.prod.map_id_id, Category.id_comp]
    exact hfX τ
  let gMid : SP X k ⨯ PY ⟶ W := Cofork.IsColimit.desc hcX f hfX_cond
  have hgMid : Limits.prod.map (spπ X k) (𝟙 PY) ≫ gMid = f :=
    Cofork.IsColimit.π_desc' hcX f hfX_cond
  let aY := Sigma.desc (fun τ : Equiv.Perm (Fin m) => perm Y m τ)
  let bY := Sigma.desc (fun _ : Equiv.Perm (Fin m) => 𝟙 PY)
  let hcY := isColimitCoforkMapOfIsColimit (Limits.prod.functor.obj (SP X k))
    (coequalizer.condition aY bY) (coequalizerIsCoequalizer aY bY)
  have hEpiX : ∀ Z : C, Epi (Limits.prod.map (spπ X k) (𝟙 Z)) := fun Z => by
    have _ := preservesColimits_prod_flip hpres Z
    have _ : Epi (spπ X k) := epi_spπ X k
    exact Functor.map_epi (Limits.prod.functor.flip.obj Z) (spπ X k)
  have hgMid_Y : ∀ τY : Equiv.Perm (Fin m), Limits.prod.map (𝟙 (SP X k)) (perm Y m τY) ≫ gMid = gMid := by
    intro τY
    have _ : Epi (Limits.prod.map (spπ X k) (𝟙 PY)) := hEpiX PY
    rw [← cancel_epi (Limits.prod.map (spπ X k) (𝟙 PY))]
    calc Limits.prod.map (spπ X k) (𝟙 PY) ≫ Limits.prod.map (𝟙 (SP X k)) (perm Y m τY) ≫ gMid
        = Limits.prod.map (spπ X k) (perm Y m τY) ≫ gMid := by
            rw [← Category.assoc, Limits.prod.map_map, Category.comp_id, Category.id_comp]
      _ = Limits.prod.map (𝟙 PX) (perm Y m τY) ≫ Limits.prod.map (spπ X k) (𝟙 PY) ≫ gMid := by
            rw [← Category.assoc, Limits.prod.map_map, Category.id_comp, Category.comp_id]
      _ = Limits.prod.map (𝟙 PX) (perm Y m τY) ≫ f := by rw [hgMid]
      _ = f := hfY τY
      _ = Limits.prod.map (spπ X k) (𝟙 PY) ≫ gMid := hgMid.symm
  have hfY_cond : (Limits.prod.functor.obj (SP X k)).map aY ≫ gMid =
      (Limits.prod.functor.obj (SP X k)).map bY ≫ gMid := by
    let hSY := isColimitOfHasCoproductOfPreservesColimit (Limits.prod.functor.obj (SP X k))
      (fun _ : Equiv.Perm (Fin m) => PY)
    refine Cofan.IsColimit.hom_ext hSY _ _ fun τ => ?_
    change Limits.prod.map (𝟙 (SP X k)) (Sigma.ι (fun _ : Equiv.Perm (Fin m) => PY) τ) ≫
        Limits.prod.map (𝟙 (SP X k)) aY ≫ gMid =
      Limits.prod.map (𝟙 (SP X k)) (Sigma.ι (fun _ : Equiv.Perm (Fin m) => PY) τ) ≫
        Limits.prod.map (𝟙 (SP X k)) bY ≫ gMid
    rw [← Category.assoc, ← Category.assoc, Limits.prod.map_map, Limits.prod.map_map,
      Category.id_comp, Sigma.ι_desc, Sigma.ι_desc, Limits.prod.map_id_id, Category.id_comp]
    exact hgMid_Y τ
  let g : SP X k ⨯ SP Y m ⟶ W := Cofork.IsColimit.desc hcY gMid hfY_cond
  have hg : Limits.prod.map (𝟙 (SP X k)) (spπ Y m) ≫ g = gMid :=
    Cofork.IsColimit.π_desc' hcY gMid hfY_cond
  refine ⟨g, ?_⟩
  have hcomp : Limits.prod.map (spπ X k) (spπ Y m) =
      Limits.prod.map (spπ X k) (𝟙 PY) ≫ Limits.prod.map (𝟙 (SP X k)) (spπ Y m) := by
    rw [Limits.prod.map_map, Category.comp_id, Category.id_comp]
  rw [hcomp, Category.assoc, hg, hgMid]

private lemma epi_prod_spπ
    (hpres : ∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z))
    (X Y : C) (k m : ℕ) :
    Epi (Limits.prod.map (spπ X k) (spπ Y m)) := by
  have _ := hpres (SP X k)
  have _ := preservesColimits_prod_flip hpres (∏ᶜ fun _ : Fin m => Y)
  have _ : Epi (spπ X k) := epi_spπ X k
  have _ : Epi (spπ Y m) := epi_spπ Y m
  have hcomp : Limits.prod.map (spπ X k) (spπ Y m) =
      (Limits.prod.functor.flip.obj (∏ᶜ fun _ : Fin m => Y)).map (spπ X k) ≫
      (Limits.prod.functor.obj (SP X k)).map (spπ Y m) := by
    change Limits.prod.map (spπ X k) (spπ Y m) =
      Limits.prod.map (spπ X k) (𝟙 _) ≫ Limits.prod.map (𝟙 _) (spπ Y m)
    rw [Limits.prod.map_map, Category.comp_id, Category.id_comp]
  rw [hcomp]
  have _ : Epi ((Limits.prod.functor.flip.obj (∏ᶜ fun _ : Fin m => Y)).map (spπ X k)) :=
    Functor.map_epi (Limits.prod.functor.flip.obj (∏ᶜ fun _ : Fin m => Y)) (spπ X k)
  have _ : Epi ((Limits.prod.functor.obj (SP X k)).map (spπ Y m)) :=
    Functor.map_epi (Limits.prod.functor.obj (SP X k)) (spπ Y m)
  exact epi_comp
    ((Limits.prod.functor.flip.obj (∏ᶜ fun _ : Fin m => Y)).map (spπ X k))
    ((Limits.prod.functor.obj (SP X k)).map (spπ Y m))

private lemma part3 :
    ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C] [HasColimits C],
      (∀ Z : C, PreservesColimitsOfSize.{0, 0} (Limits.prod.functor.obj Z)) →
      ∀ (X Y : C) (n : ℕ),
        Nonempty (SP (X ⨿ Y) n ≅ ∐ (fun k : Fin (n + 1) => SP X k.1 ⨯ SP Y (n - k.1))) := by
  intro C _ _ _ hpres X Y n
  let Q_L : C := SP (X ⨿ Y) n
  let Q_R : C := ∐ (fun k : Fin (n + 1) => SP X k.1 ⨯ SP Y (n - k.1))
  let hTerm := termIsColimit hpres X Y n
  let φTerm : ∀ b : Fin n → Bool, term X Y n b ⟶ Q_R := fun b =>
    (isoTermOf X Y n b (countXFin b) (stdEquiv b) (stdEquiv_isLeft b)).hom ≫
      Limits.prod.map (spπ X (countXFin b).1) (spπ Y (n - (countXFin b).1)) ≫
      Sigma.ι (fun k : Fin (n + 1) => SP X k.1 ⨯ SP Y (n - k.1)) (countXFin b)
  let φRaw : (∏ᶜ fun _ : Fin n => X ⨿ Y) ⟶ Q_R := Cofan.IsColimit.desc hTerm φTerm
  have hφRaw : ∀ b : Fin n → Bool, termInc X Y n b ≫ φRaw = φTerm b :=
    fun b => Cofan.IsColimit.fac hTerm φTerm b
  have hφInv : ∀ σ : Equiv.Perm (Fin n), perm (X ⨿ Y) n σ ≫ φRaw = φRaw := by
    intro σ
    refine Cofan.IsColimit.hom_ext hTerm _ _ fun b₁ => ?_
    let b₂ : Fin n → Bool := b₁ ∘ σ
    have hcnt : countXFin b₂ = countXFin b₁ := Fin.ext (countX_comp_perm b₁ σ)
    let k := countXFin b₁
    let e₁ : Fin n ≃ Fin k.1 ⊕ Fin (n - k.1) := stdEquiv b₁
    let e₂_raw : Fin n ≃ Fin (countXFin b₂).1 ⊕ Fin (n - (countXFin b₂).1) := stdEquiv b₂
    let e₂ : Fin n ≃ Fin k.1 ⊕ Fin (n - k.1) :=
      e₂_raw.trans (Equiv.sumCongr (Fin.castOrderIso (congrArg Fin.val hcnt)).toEquiv
        (Fin.castOrderIso (by rw [hcnt])).toEquiv)
    have he₂ : ∀ i : Fin n, b₂ i = false ↔ (e₂ i).isLeft := by
      intro i
      rw [stdEquiv_isLeft b₂ i]
      dsimp only [e₂, e₂_raw]
      rw [Equiv.trans_apply]
      cases stdEquiv b₂ i <;> simp [Equiv.sumCongr_apply]
    let eComp : Fin k.1 ⊕ Fin (n - k.1) ≃ Fin k.1 ⊕ Fin (n - k.1) :=
      e₂.symm.trans (σ.trans e₁)
    have hleft : ∀ s, s.isLeft ↔ (eComp s).isLeft := by
      intro s
      have h1 := (he₂ (e₂.symm s)).symm
      have h2 := stdEquiv_isLeft b₁ (σ (e₂.symm s))
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans h2
    obtain ⟨τX, τY, heComp⟩ := perm_sum_decompose eComp hleft
    have hσ_eq : σ = e₂.trans ((Equiv.sumCongr τX τY).trans e₁.symm) := by
      apply Equiv.ext
      intro i
      have h := congrArg (fun f => e₁.symm (f (e₂ i))) heComp
      simp only [eComp, Equiv.trans_apply, Equiv.symm_apply_apply] at h
      exact h
    have hcompat := isoTerm_compat X Y n b₁ b₂ k e₁ e₂ (stdEquiv_isLeft b₁) he₂ τX τY
    rw [← hσ_eq] at hcompat
    have hφ2 : (isoTermOf X Y n b₂ k e₂ he₂).inv ≫ termInc X Y n b₂ ≫ φRaw =
        Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)) ≫
        Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k := by
      rw [hφRaw b₂]
      dsimp only [φTerm]
      rw [← isoTerm_cast X Y n b₂ hcnt (stdEquiv b₂) (stdEquiv_isLeft b₂), Iso.inv_hom_id_assoc]
    calc termInc X Y n b₁ ≫ perm (X ⨿ Y) n σ ≫ φRaw
        = (termInc X Y n b₁ ≫ perm (X ⨿ Y) n σ) ≫ φRaw := by rw [Category.assoc]
      _ = ((isoTermOf X Y n b₁ k e₁ (stdEquiv_isLeft b₁)).hom ≫
            Limits.prod.map (perm X k.1 τX) (perm Y (n - k.1) τY) ≫
            (isoTermOf X Y n b₂ k e₂ he₂).inv ≫ termInc X Y n b₂) ≫ φRaw := by rw [hcompat]
      _ = (isoTermOf X Y n b₁ k e₁ (stdEquiv_isLeft b₁)).hom ≫
            Limits.prod.map (perm X k.1 τX) (perm Y (n - k.1) τY) ≫
            ((isoTermOf X Y n b₂ k e₂ he₂).inv ≫ termInc X Y n b₂ ≫ φRaw) := by
              simp only [Category.assoc]
      _ = (isoTermOf X Y n b₁ k e₁ (stdEquiv_isLeft b₁)).hom ≫
            Limits.prod.map (perm X k.1 τX) (perm Y (n - k.1) τY) ≫
            Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)) ≫
            Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k := by rw [hφ2]
      _ = (isoTermOf X Y n b₁ k e₁ (stdEquiv_isLeft b₁)).hom ≫
            Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)) ≫
            Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k := by
              rw [← Category.assoc (Limits.prod.map (perm X k.1 τX) _), Limits.prod.map_map,
                perm_comp_spπ, perm_comp_spπ]
      _ = termInc X Y n b₁ ≫ φRaw := (hφRaw b₁).symm
  let Φ : Q_L ⟶ Q_R := spDesc φRaw hφInv
  have hΦ : spπ (X ⨿ Y) n ≫ Φ = φRaw := spπ_desc φRaw hφInv
  have hψ_exists : ∀ k : Fin (n + 1),
      ∃ ψk : SP X k.1 ⨯ SP Y (n - k.1) ⟶ Q_L,
        Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)) ≫ ψk =
          (isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫
          termInc X Y n (bkBool n k) ≫ spπ (X ⨿ Y) n := by
    intro k
    refine spProd_desc hpres X Y Q_L k.1 (n - k.1)
      ((isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫
        termInc X Y n (bkBool n k) ≫ spπ (X ⨿ Y) n) ?_ ?_
    · intro τX
      have h1 := isoTerm_compat X Y n (bkBool n k) (bkBool n k) k (bkEquiv n k) (bkEquiv n k)
        (bkEquiv_isLeft n k) (bkEquiv_isLeft n k) τX 1
      have hperm1 : perm Y (n - k.1) 1 = 𝟙 _ := (part1 C Y (n - k.1)).1
      rw [hperm1] at h1
      have h2 := congrArg (fun f =>
        (isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫ f ≫
          spπ (X ⨿ Y) n) h1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, perm_comp_spπ] using h2
    · intro τY
      have h1 := isoTerm_compat X Y n (bkBool n k) (bkBool n k) k (bkEquiv n k) (bkEquiv n k)
        (bkEquiv_isLeft n k) (bkEquiv_isLeft n k) 1 τY
      have hperm1 : perm X k.1 1 = 𝟙 _ := (part1 C X k.1).1
      rw [hperm1] at h1
      have h2 := congrArg (fun f =>
        (isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫ f ≫
          spπ (X ⨿ Y) n) h1
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, perm_comp_spπ] using h2
  let ψk : ∀ k : Fin (n + 1), SP X k.1 ⨯ SP Y (n - k.1) ⟶ Q_L :=
    fun k => Classical.choose (hψ_exists k)
  have hψk : ∀ k : Fin (n + 1),
      Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)) ≫ ψk k =
        (isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫
        termInc X Y n (bkBool n k) ≫ spπ (X ⨿ Y) n :=
    fun k => Classical.choose_spec (hψ_exists k)
  let Ψ : Q_R ⟶ Q_L := Sigma.desc ψk
  have hΦΨ : Φ ≫ Ψ = 𝟙 Q_L := by
    refine sp_hom_ext _ _ ?_
    rw [Category.comp_id, ← Category.assoc, hΦ]
    refine Cofan.IsColimit.hom_ext hTerm _ _ fun b => ?_
    dsimp only [Cofan.inj, Cofan.mk_pt, Cofan.mk_ι_app]
    rw [← Category.assoc, hφRaw b]
    let k := countXFin b
    dsimp only [φTerm]
    rw [Category.assoc, Category.assoc]
    have hιΨ : Sigma.ι (fun r : Fin (n + 1) => SP X r.1 ⨯ SP Y (n - r.1)) k ≫ Ψ = ψk k :=
      Sigma.ι_desc ψk k
    rw [hιΨ, hψk k]
    have hcompat := isoTerm_compat X Y n b (bkBool n k) k (stdEquiv b) (bkEquiv n k)
      (stdEquiv_isLeft b) (bkEquiv_isLeft n k) 1 1
    have hpermX : perm X k.1 1 = 𝟙 _ := (part1 C X k.1).1
    have hpermY : perm Y (n - k.1) 1 = 𝟙 _ := (part1 C Y (n - k.1)).1
    rw [hpermX, hpermY, Limits.prod.map_id_id, Category.id_comp] at hcompat
    have h2 := congrArg (· ≫ spπ (X ⨿ Y) n) hcompat
    simpa only [Category.assoc, perm_comp_spπ] using h2
  have hΨΦ : Ψ ≫ Φ = 𝟙 Q_R := by
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_desc]
    have _ : Epi (Limits.prod.map (spπ X k.1) (spπ Y (n - k.1))) :=
      epi_prod_spπ hpres X Y k.1 (n - k.1)
    rw [← cancel_epi (Limits.prod.map (spπ X k.1) (spπ Y (n - k.1)))]
    rw [← Category.assoc, hψk k, Category.assoc, Category.assoc, hΦ, hφRaw (bkBool n k)]
    dsimp only [φTerm]
    have hcnt : countXFin (bkBool n k) = k := Fin.ext (countX_bkBool n k)
    let eRaw := stdEquiv (bkBool n k)
    let eStd : Fin n ≃ Fin k.1 ⊕ Fin (n - k.1) :=
      eRaw.trans (Equiv.sumCongr (Fin.castOrderIso (congrArg Fin.val hcnt)).toEquiv
        (Fin.castOrderIso (by rw [countX_bkBool])).toEquiv)
    have heStd : ∀ i : Fin n, bkBool n k i = false ↔ (eStd i).isLeft := by
      intro i
      rw [stdEquiv_isLeft (bkBool n k) i]
      dsimp only [eStd, eRaw]
      rw [Equiv.trans_apply]
      cases stdEquiv (bkBool n k) i <;> simp [Equiv.sumCongr_apply]
    let eComp : Fin k.1 ⊕ Fin (n - k.1) ≃ Fin k.1 ⊕ Fin (n - k.1) :=
      eStd.symm.trans (bkEquiv n k)
    have hleft : ∀ s, s.isLeft ↔ (eComp s).isLeft := by
      intro s
      have h1 := (heStd (eStd.symm s)).symm
      have h2 := bkEquiv_isLeft n k (eStd.symm s)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.trans h2
    obtain ⟨τX, τY, heComp⟩ := perm_sum_decompose eComp hleft
    have hcomp_iso :
        (isoTermOf X Y n (bkBool n k) k (bkEquiv n k) (bkEquiv_isLeft n k)).inv ≫
          (isoTermOf X Y n (bkBool n k) k eStd heStd).hom =
        Limits.prod.map (perm X k.1 τX) (perm Y (n - k.1) τY) := by
      refine Limits.prod.hom_ext ?_ ?_
      · apply Pi.hom_ext
        intro j
        simp only [isoTermOf, Category.assoc, Limits.prod.map_fst, Limits.prod.lift_fst_assoc,
          perm, limit.lift_π, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
        have h := congrArg (fun f => f (Sum.inl j)) heComp
        simp only [eComp, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl] at h
        split
        · next j' h' =>
          have hj : j' = τX j := Sum.inl.inj (h'.symm.trans h)
          subst hj
          simp
        · next j' h' =>
          have hc := h'.symm.trans h
          cases hc
      · apply Pi.hom_ext
        intro j
        simp only [isoTermOf, Category.assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc,
          perm, limit.lift_π, limit.lift_π_assoc, Fan.mk_pt, Fan.mk_π_app]
        have h := congrArg (fun f => f (Sum.inr j)) heComp
        simp only [eComp, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr] at h
        split
        · next j' h' =>
          have hc := h'.symm.trans h
          cases hc
        · next j' h' =>
          have hj : j' = τY j := Sum.inr.inj (h'.symm.trans h)
          subst hj
          simp
    have hcast := isoTerm_cast X Y n (bkBool n k) hcnt (stdEquiv (bkBool n k))
      (stdEquiv_isLeft (bkBool n k))
    rw [← hcast, ← Category.assoc, hcomp_iso, ← Category.assoc, Limits.prod.map_map,
      perm_comp_spπ, perm_comp_spπ]
  exact ⟨⟨Φ, Ψ, hΦΨ, hΨΦ⟩⟩

end Part3

section Part4

private abbrev z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

private def homZ2EquivBool : (z2 ⟶ z2) ≃ Bool where
  toFun f := decide (f.hom (1 : ZMod 2) = 1)
  invFun b := if b then 𝟙 z2 else 0
  left_inv f := by
    dsimp only
    have hval : f.hom (1 : ZMod 2) = 0 ∨ f.hom (1 : ZMod 2) = 1 := by
      generalize f.hom (1 : ZMod 2) = y
      fin_cases y
      · left; rfl
      · right; rfl
    rcases hval with h0 | h1
    · simp only [h0, show (0 : ZMod 2) ≠ 1 by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      ext x
      fin_cases x
      · exact (map_zero f.hom).symm
      · exact h0.symm
    · simp only [h1, decide_true, ↓reduceIte]
      ext x
      fin_cases x
      · exact (map_zero f.hom).symm
      · exact h1.symm
  right_inv b := by
    cases b
    · dsimp only
      change decide ((0 : ZMod 2) = 1) = false
      decide
    · dsimp only
      change decide ((1 : ZMod 2) = 1) = true
      decide

private def addProdHomEquiv (U V W : AddCommGrpCat.{0}) :
    (U ⨯ V ⟶ W) ≃ (U ⟶ W) × (V ⟶ W) where
  toFun f := (Limits.prod.lift (𝟙 U) 0 ≫ f, Limits.prod.lift 0 (𝟙 V) ≫ f)
  invFun p := Limits.prod.fst ≫ p.1 + Limits.prod.snd ≫ p.2
  left_inv f := by
    dsimp only
    have hdecomp : (𝟙 (U ⨯ V) : U ⨯ V ⟶ U ⨯ V) =
        Limits.prod.fst ≫ Limits.prod.lift (𝟙 U) 0 +
        Limits.prod.snd ≫ Limits.prod.lift 0 (𝟙 V) := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.id_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Limits.prod.lift_fst, Limits.prod.lift_fst, Category.comp_id, Limits.comp_zero, add_zero]
      · rw [Category.id_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
          Limits.prod.lift_snd, Limits.prod.lift_snd, Category.comp_id, Limits.comp_zero, zero_add]
    calc Limits.prod.fst ≫ (Limits.prod.lift (𝟙 U) 0 ≫ f) +
          Limits.prod.snd ≫ (Limits.prod.lift 0 (𝟙 V) ≫ f)
        = (Limits.prod.fst ≫ Limits.prod.lift (𝟙 U) 0 +
            Limits.prod.snd ≫ Limits.prod.lift 0 (𝟙 V)) ≫ f := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = 𝟙 (U ⨯ V) ≫ f := by rw [← hdecomp]
      _ = f := Category.id_comp f
  right_inv p := by
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        Limits.prod.lift_fst, Limits.prod.lift_snd, Category.id_comp, Limits.zero_comp, add_zero]
    · dsimp only
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        Limits.prod.lift_fst, Limits.prod.lift_snd, Category.id_comp, Limits.zero_comp, zero_add]

private def addCoprodHomEquiv (U V W : AddCommGrpCat.{0}) :
    (U ⨿ V ⟶ W) ≃ (U ⟶ W) × (V ⟶ W) where
  toFun f := (coprod.inl ≫ f, coprod.inr ≫ f)
  invFun p := coprod.desc p.1 p.2
  left_inv _ := coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
  right_inv _ := Prod.ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)

private def sp0HomEquiv (A W : AddCommGrpCat.{0}) : (SP A 0 ⟶ W) ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv f := by
    dsimp only
    refine sp_hom_ext 0 f ?_
    have hterm : IsTerminal (∏ᶜ fun _ : Fin 0 => A) :=
      IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i : Fin 0 => Fin.elim0 i)
        (fun _ _ => Pi.hom_ext _ _ fun i => Fin.elim0 i)
    have hzero : IsZero (∏ᶜ fun _ : Fin 0 => A) :=
      Limits.isZero_zero AddCommGrpCat.{0} |>.of_iso
        (hterm.uniqueUpToIso (Limits.isZero_zero AddCommGrpCat.{0}).isTerminal)
    exact hzero.eq_of_src _ _
  right_inv u := by cases u; rfl

private def sp1HomEquiv (A W : AddCommGrpCat.{0}) : (SP A 1 ⟶ W) ≃ (A ⟶ W) where
  toFun f := Pi.lift (fun _ : Fin 1 => 𝟙 A) ≫ spπ A 1 ≫ f
  invFun g := spDesc (Pi.π (fun _ : Fin 1 => A) 0 ≫ g) fun σ => by
    have hσ : σ = 1 := Subsingleton.elim σ 1
    rw [hσ, (part1 AddCommGrpCat.{0} A 1).1, Category.id_comp]
  left_inv f := by
    dsimp only
    refine sp_hom_ext _ _ ?_
    rw [spπ_desc]
    have hid : Pi.π (fun _ : Fin 1 => A) 0 ≫ Pi.lift (fun _ : Fin 1 => 𝟙 A) = 𝟙 _ := by
      apply Pi.hom_ext
      intro i
      fin_cases i
      simp
    rw [← Category.assoc, ← Category.assoc, hid, Category.id_comp]
  right_inv g := by
    dsimp only
    rw [spπ_desc, ← Category.assoc, limit.lift_π]
    simp

private def sp2HomEquiv (A W : AddCommGrpCat.{0}) : (SP A 2 ⟶ W) ≃ (A ⟶ W) := by
  let P := ∏ᶜ fun _ : Fin 2 => A
  let ι0 : A ⟶ P := Pi.lift fun i : Fin 2 => if i = 0 then 𝟙 A else 0
  let ι1 : A ⟶ P := Pi.lift fun i : Fin 2 => if i = 1 then 𝟙 A else 0
  have hdecomp : (𝟙 P : P ⟶ P) =
      Pi.π (fun _ : Fin 2 => A) 0 ≫ ι0 + Pi.π (fun _ : Fin 2 => A) 1 ≫ ι1 := by
    apply Pi.hom_ext
    intro i
    fin_cases i <;> simp [ι0, ι1]
  have hswap0 : ι0 ≫ perm A 2 (Equiv.swap 0 1) = ι1 := by
    apply Pi.hom_ext
    intro i
    fin_cases i <;> simp [ι0, ι1, perm]
  refine
    { toFun := fun f => ι0 ≫ spπ A 2 ≫ f
      invFun := fun g => spDesc (Pi.π (fun _ : Fin 2 => A) 0 ≫ g + Pi.π (fun _ : Fin 2 => A) 1 ≫ g)
        fun σ => by
          by_cases h : σ 0 = 0
          · have h1 : σ 1 = 1 := by
              have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
              generalize hy : σ 1 = y
              fin_cases y
              · rw [hy, h] at hne; exact absurd rfl hne
              · rfl
            simp [perm, Preadditive.comp_add, ← Category.assoc, h, h1]
          · have h0 : σ 0 = 1 := by
              generalize hy : σ 0 = y
              fin_cases y
              · exact absurd hy h
              · rfl
            have h1 : σ 1 = 0 := by
              have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
              generalize hy : σ 1 = y
              fin_cases y
              · rfl
              · rw [hy, h0] at hne; exact absurd rfl hne
            simp only [Preadditive.comp_add, ← Category.assoc]
            simp only [perm, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, h0, h1]
            exact add_comm _ _
      left_inv := fun f => by
        dsimp only
        refine sp_hom_ext _ _ ?_
        rw [spπ_desc]
        have h1eq : ι1 ≫ spπ A 2 ≫ f = ι0 ≫ spπ A 2 ≫ f := by
          rw [← hswap0, Category.assoc, ← Category.assoc (perm A 2 _), perm_comp_spπ]
        calc Pi.π (fun _ : Fin 2 => A) 0 ≫ (ι0 ≫ spπ A 2 ≫ f) +
              Pi.π (fun _ : Fin 2 => A) 1 ≫ (ι0 ≫ spπ A 2 ≫ f)
            = Pi.π (fun _ : Fin 2 => A) 0 ≫ (ι0 ≫ spπ A 2 ≫ f) +
              Pi.π (fun _ : Fin 2 => A) 1 ≫ (ι1 ≫ spπ A 2 ≫ f) := by rw [h1eq]
          _ = (Pi.π (fun _ : Fin 2 => A) 0 ≫ ι0 + Pi.π (fun _ : Fin 2 => A) 1 ≫ ι1) ≫
                (spπ A 2 ≫ f) := by rw [Preadditive.add_comp, Category.assoc, Category.assoc]
          _ = 𝟙 P ≫ (spπ A 2 ≫ f) := by rw [← hdecomp]
          _ = spπ A 2 ≫ f := Category.id_comp _
      right_inv := fun g => by
        dsimp only
        rw [spπ_desc, Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
        simp [ι0] }

private lemma part4 :
    let Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
    IsEmpty (SP (Z2 ⨿ Z2) 2 ≅ ∐ (fun k : Fin 3 => SP Z2 k.1 ⨯ SP Z2 (2 - k.1))) := by
  refine ⟨fun e => ?_⟩
  let LHS : AddCommGrpCat.{0} := SP (z2 ⨿ z2) 2
  let RHS : AddCommGrpCat.{0} := ∐ (fun k : Fin 3 => SP z2 k.1 ⨯ SP z2 (2 - k.1))
  have eHom : (LHS ⟶ z2) ≃ (RHS ⟶ z2) :=
    { toFun := fun f => e.inv ≫ f
      invFun := fun g => e.hom ≫ g
      left_inv := fun f => by dsimp only; rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      right_inv := fun g => by dsimp only; rw [← Category.assoc, e.inv_hom_id, Category.id_comp] }
  have eL : (LHS ⟶ z2) ≃ Bool × Bool :=
    (sp2HomEquiv (z2 ⨿ z2) z2).trans
      ((addCoprodHomEquiv z2 z2 z2).trans (Equiv.prodCongr homZ2EquivBool homZ2EquivBool))
  have eSigma : (RHS ⟶ z2) ≃ ∀ k : Fin 3, (SP z2 k.1 ⨯ SP z2 (2 - k.1) ⟶ z2) :=
    { toFun := fun f k => Sigma.ι (fun r : Fin 3 => SP z2 r.1 ⨯ SP z2 (2 - r.1)) k ≫ f
      invFun := fun g => Sigma.desc g
      left_inv := fun f => Sigma.hom_ext _ _ fun k => by simp
      right_inv := fun g => funext fun k => by simp }
  have eFin3 : (∀ k : Fin 3, (SP z2 k.1 ⨯ SP z2 (2 - k.1) ⟶ z2)) ≃
      (SP z2 0 ⨯ SP z2 2 ⟶ z2) × (SP z2 1 ⨯ SP z2 1 ⟶ z2) × (SP z2 2 ⨯ SP z2 0 ⟶ z2) :=
    { toFun := fun g => (g 0, g 1, g 2)
      invFun := fun t k => match k with
        | ⟨0, _⟩ => t.1
        | ⟨1, _⟩ => t.2.1
        | ⟨2, _⟩ => t.2.2
      left_inv := fun g => funext fun k => by fin_cases k <;> rfl
      right_inv := fun t => by rfl }
  have e0 : (SP z2 0 ⨯ SP z2 2 ⟶ z2) ≃ Unit × Bool :=
    (addProdHomEquiv _ _ z2).trans
      (Equiv.prodCongr (sp0HomEquiv z2 z2) ((sp2HomEquiv z2 z2).trans homZ2EquivBool))
  have e1 : (SP z2 1 ⨯ SP z2 1 ⟶ z2) ≃ Bool × Bool :=
    (addProdHomEquiv _ _ z2).trans
      (Equiv.prodCongr ((sp1HomEquiv z2 z2).trans homZ2EquivBool)
        ((sp1HomEquiv z2 z2).trans homZ2EquivBool))
  have e2 : (SP z2 2 ⨯ SP z2 0 ⟶ z2) ≃ Bool × Unit :=
    (addProdHomEquiv _ _ z2).trans
      (Equiv.prodCongr ((sp2HomEquiv z2 z2).trans homZ2EquivBool) (sp0HomEquiv z2 z2))
  have eR : (RHS ⟶ z2) ≃ (Unit × Bool) × (Bool × Bool) × (Bool × Unit) :=
    eSigma.trans (eFin3.trans (Equiv.prodCongr e0 (Equiv.prodCongr e1 e2)))
  have eCard : (Bool × Bool) ≃ (Unit × Bool) × (Bool × Bool) × (Bool × Unit) :=
    eL.symm.trans (eHom.trans eR)
  have hcard := Fintype.card_congr eCard
  norm_num at hcard

end Part4

end OMA.Mo413182C2

theorem OMA.solution : type_of% @OMA.S_mo_413182_c2.main :=
  ⟨OMA.Mo413182C2.part1, OMA.Mo413182C2.part2, OMA.Mo413182C2.part3, OMA.Mo413182C2.part4⟩
