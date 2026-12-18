import OMAStatements.S_mo_466770

namespace OMA_mo_466770_Proof

open OMA.S_mo_466770
open Classical

/-! ### Helper lemmas for Boolean algebras and Cantor's theorem -/

theorem mem_true {X : Type 0} (B : BoolAlgSet X) : B.mem (fun _ => True) := by
  have h := B.mem_compl _ B.mem_false
  have heq : (fun _ : X => ¬ False) = (fun _ : X => True) := by
    funext _; exact propext ⟨fun _ => trivial, fun _ h => h⟩
  rwa [heq] at h

theorem mem_union {X : Type 0} (B : BoolAlgSet X) {A C : X → Prop}
    (hA : B.mem A) (hC : B.mem C) : B.mem (fun x => A x ∨ C x) := by
  have h := B.mem_compl _ (B.mem_inter _ _ (B.mem_compl _ hA) (B.mem_compl _ hC))
  have heq : (fun x => ¬ (¬ A x ∧ ¬ C x)) = (fun x => A x ∨ C x) := by
    funext x
    apply propext
    constructor
    · intro hne
      exact Classical.byContradiction fun hor =>
        hne ⟨fun ha => hor (Or.inl ha), fun hc => hor (Or.inr hc)⟩
    · rintro (ha | hc) ⟨hna, hnc⟩
      · exact hna ha
      · exact hnc hc
  rwa [heq] at h

theorem mem_listInter {X : Type 0} (B : BoolAlgSet X) :
    ∀ L : List (X → Prop), (∀ A, A ∈ L → B.mem A) → B.mem (fun x => ∀ A, A ∈ L → A x)
  | [], _ => by
      have heq : (fun x : X => ∀ A : X → Prop, A ∈ ([] : List (X → Prop)) → A x) = (fun _ => True) := by
        funext _; exact propext ⟨fun _ => trivial, fun _ _ h => nomatch h⟩
      rw [heq]
      exact mem_true B
  | A :: As, hL => by
      have hA : B.mem A := hL A (List.mem_cons_self ..)
      have hAs : B.mem (fun x => ∀ C, C ∈ As → C x) :=
        mem_listInter B As (fun C hC => hL C (List.mem_cons_of_mem _ hC))
      have h := B.mem_inter _ _ hA hAs
      have heq : (fun x => A x ∧ ∀ C, C ∈ As → C x) = (fun x => ∀ C, C ∈ A :: As → C x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨h1, h2⟩ C hC
          cases hC with
          | head => exact h1
          | tail _ hC' => exact h2 C hC'
        · intro h1
          exact ⟨h1 A (List.mem_cons_self ..), fun C hC => h1 C (List.mem_cons_of_mem _ hC)⟩
      rwa [heq] at h

theorem mem_listUnion {X : Type 0} (B : BoolAlgSet X) :
    ∀ L : List (X → Prop), (∀ A, A ∈ L → B.mem A) → B.mem (fun x => ∃ A, A ∈ L ∧ A x)
  | [], _ => by
      have heq : (fun x : X => ∃ A : X → Prop, A ∈ ([] : List (X → Prop)) ∧ A x) = (fun _ => False) := by
        funext _; exact propext ⟨(fun ⟨_, h, _⟩ => by cases h), False.elim⟩
      rw [heq]
      exact B.mem_false
  | A :: As, hL => by
      have hA : B.mem A := hL A (List.mem_cons_self ..)
      have hAs : B.mem (fun x => ∃ C, C ∈ As ∧ C x) :=
        mem_listUnion B As (fun C hC => hL C (List.mem_cons_of_mem _ hC))
      have h := mem_union B hA hAs
      have heq : (fun x => A x ∨ ∃ C, C ∈ As ∧ C x) = (fun x => ∃ C, C ∈ A :: As ∧ C x) := by
        funext x
        apply propext
        constructor
        · rintro (h1 | ⟨C, hC, h2⟩)
          · exact ⟨A, List.mem_cons_self .., h1⟩
          · exact ⟨C, List.mem_cons_of_mem _ hC, h2⟩
        · rintro ⟨C, hC, h1⟩
          cases hC with
          | head => exact Or.inl h1
          | tail _ hC' => exact Or.inr ⟨C, hC', h1⟩
      rwa [heq] at h

theorem cantor_no_inj (α : Type 0) : ¬ ∃ f : (α → Prop) → α, IsInj f := by
  rintro ⟨f, hf⟩
  let D : α → Prop := fun a => ∃ P : α → Prop, f P = a ∧ ¬ P a
  have hiff : D (f D) ↔ ¬ D (f D) := by
    constructor
    · rintro ⟨P, hP, hnP⟩
      have hPD : P = D := hf P D hP
      subst hPD
      exact hnP
    · intro hnD
      exact ⟨D, rfl, hnD⟩
  have hn : ¬ D (f D) := fun h => (hiff.mp h) h
  exact hn (hiff.mpr hn)

/-! ### Part 1: Stone Characterization of Maximal Compact Abstract Logics -/

/-- Adjoining `{x₀}` to `B`: subsets agreeing with some `A ∈ B` off `x₀`. -/
def adjoinSingleton {X : Type 0} (B : BoolAlgSet X) (x₀ : X) : BoolAlgSet X where
  mem C := ∃ A : X → Prop, B.mem A ∧ ∀ x : X, x ≠ x₀ → (C x ↔ A x)
  mem_false := ⟨fun _ => False, B.mem_false, fun _ _ => Iff.rfl⟩
  mem_compl C hC := by
    rcases hC with ⟨A, hA, hEq⟩
    exact ⟨fun x => ¬ A x, B.mem_compl A hA, fun x hx => not_congr (hEq x hx)⟩
  mem_inter C₁ C₂ hC₁ hC₂ := by
    rcases hC₁ with ⟨A₁, hA₁, hEq₁⟩
    rcases hC₂ with ⟨A₂, hA₂, hEq₂⟩
    exact ⟨fun x => A₁ x ∧ A₂ x, B.mem_inter A₁ A₂ hA₁ hA₂,
      fun x hx => and_congr (hEq₁ x hx) (hEq₂ x hx)⟩

theorem extend_compact_of_not_sep {X : Type 0} (B : BoolAlgSet X)
    (hComp : IsCompactAlg B) (hNotSep : ¬ SeparatesPoints B) :
    ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
  have hPair : ∃ x₀ x₁ : X, x₀ ≠ x₁ ∧ ∀ A : X → Prop, B.mem A → (A x₀ ↔ A x₁) := by
    apply Classical.byContradiction
    intro h
    apply hNotSep
    intro x y hxy
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, y, hne, hxy⟩
  rcases hPair with ⟨x₀, x₁, hne, hEq01⟩
  let B' := adjoinSingleton B x₀
  refine ⟨B', ⟨fun A hA => ⟨A, hA, fun _ _ => Iff.rfl⟩, ?_⟩, ?_⟩
  · refine ⟨fun x => x = x₀, ⟨fun _ => False, B.mem_false, ?_⟩, ?_⟩
    · intro x hx
      exact ⟨fun h => False.elim (hx h), False.elim⟩
    · intro hMem
      have := (hEq01 (fun x => x = x₀) hMem).mp rfl
      exact hne this.symm
  · intro F hFB' hFIP
    by_cases hAll : ∀ C : X → Prop, F C → C x₀
    · exact ⟨x₀, hAll⟩
    · have hEx : ∃ C₀ : X → Prop, F C₀ ∧ ¬ C₀ x₀ := by
        apply Classical.byContradiction
        intro h
        exact hAll fun C hC => Classical.byContradiction fun hn => h ⟨C, hC, hn⟩
      rcases hEx with ⟨C₀, hC₀F, hnC₀⟩
      let pickA : (X → Prop) → (X → Prop) := fun C =>
        if h : B'.mem C then Classical.choose h else (fun _ => True)
      have hpickA_mem : ∀ C, B'.mem C → B.mem (pickA C) := fun C hC => by
        simp only [pickA, dif_pos hC]
        exact (Classical.choose_spec hC).1
      have hpickA_eq : ∀ C, B'.mem C → ∀ x, x ≠ x₀ → (C x ↔ pickA C x) := fun C hC => by
        simp only [pickA, dif_pos hC]
        exact (Classical.choose_spec hC).2
      let FB : (X → Prop) → Prop := fun A => ∃ C : X → Prop, F C ∧ A = pickA C
      have hFB_sub : ∀ A, FB A → B.mem A := by
        rintro A ⟨C, hCF, rfl⟩
        exact hpickA_mem C (hFB' C hCF)
      have hFB_fip : HasFIP FB := by
        intro L hL
        have hLift : ∀ L' : List (X → Prop), (∀ A, A ∈ L' → FB A) →
            ∃ K : List (X → Prop), (∀ C, C ∈ K → F C) ∧ ∀ A, A ∈ L' → ∃ C, C ∈ K ∧ A = pickA C := by
          intro L'
          induction L' with
          | nil => intro _; exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | cons A As ih =>
              intro hAllA
              rcases hAllA A (List.mem_cons_self ..) with ⟨C, hCF, hAC⟩
              rcases ih (fun A' hA' => hAllA A' (List.mem_cons_of_mem _ hA')) with ⟨K, hKF, hMap⟩
              refine ⟨C :: K, ?_, ?_⟩
              · intro C' hC'
                cases hC' with
                | head => exact hCF
                | tail _ h' => exact hKF C' h'
              · intro A' hA'
                cases hA' with
                | head => exact ⟨C, List.mem_cons_self .., hAC⟩
                | tail _ h' =>
                    rcases hMap A' h' with ⟨C', hC'K, hEq⟩
                    exact ⟨C', List.mem_cons_of_mem _ hC'K, hEq⟩
        rcases hLift L hL with ⟨K, hKF, hMap⟩
        have hK0 : ∀ C, C ∈ C₀ :: K → F C := by
          intro C hC
          cases hC with
          | head => exact hC₀F
          | tail _ h' => exact hKF C h'
        rcases hFIP (C₀ :: K) hK0 with ⟨x, hx⟩
        have hx_ne : x ≠ x₀ := fun h => hnC₀ (h ▸ hx C₀ (List.mem_cons_self ..))
        refine ⟨x, fun A hAL => ?_⟩
        rcases hMap A hAL with ⟨C, hCK, rfl⟩
        exact (hpickA_eq C (hFB' C (hKF C hCK)) x hx_ne).mp (hx C (List.mem_cons_of_mem _ hCK))
      rcases hComp FB hFB_sub hFB_fip with ⟨y, hy⟩
      by_cases hy0 : y = x₀
      · subst hy0
        refine ⟨x₁, fun C hCF => ?_⟩
        have hA := hy (pickA C) ⟨C, hCF, rfl⟩
        have hA1 := (hEq01 (pickA C) (hpickA_mem C (hFB' C hCF))).mp hA
        exact (hpickA_eq C (hFB' C hCF) x₁ hne.symm).mpr hA1
      · refine ⟨y, fun C hCF => ?_⟩
        have hA := hy (pickA C) ⟨C, hCF, rfl⟩
        exact (hpickA_eq C (hFB' C hCF) y hy0).mpr hA

theorem maximal_of_compact_and_sep {X : Type 0} (B : BoolAlgSet X)
    (hComp : IsCompactAlg B) (hSep : SeparatesPoints B) : IsMaximalCompact B := by
  refine ⟨hComp, ?_⟩
  rintro B' ⟨hLe, A, hAB', hnAB⟩ hComp'
  -- Step 1: for each x with A x, find V_x ∈ B with V_x x and V_x ⊆ A
  have hLocal : ∀ x : X, A x → ∃ V : X → Prop, B.mem V ∧ V x ∧ ∀ y : X, V y → A y := by
    intro x hxA
    let Fx : (X → Prop) → Prop := fun C => (B.mem C ∧ C x) ∨ C = (fun z => ¬ A z)
    have hFx_sub : ∀ C, Fx C → B'.mem C := by
      rintro C (⟨hCB, _⟩ | rfl)
      · exact hLe C hCB
      · exact B'.mem_compl A hAB'
    have hFx_noModel : ¬ ∃ y : X, ∀ C, Fx C → C y := by
      rintro ⟨y, hy⟩
      have hnAy : ¬ A y := hy (fun z => ¬ A z) (Or.inr rfl)
      have hne : x ≠ y := fun h => hnAy (h ▸ hxA)
      have hDiff : ∃ U : X → Prop, B.mem U ∧ ¬ (U x ↔ U y) := by
        apply Classical.byContradiction
        intro h
        exact hne (hSep x y fun U hU => Classical.byContradiction fun hnd => h ⟨U, hU, hnd⟩)
      rcases hDiff with ⟨U, hUB, hnd⟩
      by_cases hUx : U x
      · have hnUy : ¬ U y := fun hUy => hnd ⟨fun _ => hUy, fun _ => hUx⟩
        exact hnUy (hy U (Or.inl ⟨hUB, hUx⟩))
      · have hUy : U y := Classical.byContradiction fun hnUy =>
          hnd ⟨fun h => False.elim (hUx h), fun h => False.elim (hnUy h)⟩
        exact (hy (fun z => ¬ U z) (Or.inl ⟨B.mem_compl U hUB, hUx⟩)) hUy
    have hNotFIP : ¬ HasFIP Fx := fun hFIP => hFx_noModel (hComp' Fx hFx_sub hFIP)
    have hExList : ∃ L : List (X → Prop), (∀ C, C ∈ L → Fx C) ∧ ∀ y : X, ¬ ∀ C, C ∈ L → C y := by
      apply Classical.byContradiction
      intro h
      apply hNotFIP
      intro L hL
      apply Classical.byContradiction
      intro hno
      exact h ⟨L, hL, fun y hy => hno ⟨y, hy⟩⟩
    rcases hExList with ⟨L, hLFx, hEmpty⟩
    let LB : List (X → Prop) := L.filter (fun C => decide (B.mem C ∧ C x))
    have hLB_mem : ∀ C, C ∈ LB → B.mem C ∧ C x := by
      intro C hC
      have h1 := (List.mem_filter.mp hC).2
      exact of_decide_eq_true h1
    let V : X → Prop := fun z => ∀ C, C ∈ LB → C z
    refine ⟨V, mem_listInter B LB (fun C hC => (hLB_mem C hC).1),
      fun C hC => (hLB_mem C hC).2, ?_⟩
    intro y hyV
    apply Classical.byContradiction
    intro hnAy
    apply hEmpty y
    intro C hCL
    rcases hLFx C hCL with (⟨hCB, hCx⟩ | rfl)
    · exact hyV C (List.mem_filter.mpr ⟨hCL, decide_eq_true ⟨hCB, hCx⟩⟩)
    · exact hnAy
  -- Step 2: cover A by finitely many such V_x using compactness of B'
  let G : (X → Prop) → Prop := fun C =>
    (∃ V : X → Prop, B.mem V ∧ (∀ y : X, V y → A y) ∧ C = (fun z => ¬ V z)) ∨ C = A
  have hG_sub : ∀ C, G C → B'.mem C := by
    rintro C (⟨V, hVB, _, rfl⟩ | rfl)
    · exact B'.mem_compl V (hLe V hVB)
    · exact hAB'
  have hG_noModel : ¬ ∃ x : X, ∀ C, G C → C x := by
    rintro ⟨x, hx⟩
    have hxA : A x := hx A (Or.inr rfl)
    rcases hLocal x hxA with ⟨V, hVB, hVx, hVsub⟩
    exact (hx (fun z => ¬ V z) (Or.inl ⟨V, hVB, hVsub, rfl⟩)) hVx
  have hG_notFIP : ¬ HasFIP G := fun hFIP => hG_noModel (hComp' G hG_sub hFIP)
  have hExList : ∃ L : List (X → Prop), (∀ C, C ∈ L → G C) ∧ ∀ x : X, ¬ ∀ C, C ∈ L → C x := by
    apply Classical.byContradiction
    intro h
    apply hG_notFIP
    intro L hL
    apply Classical.byContradiction
    intro hno
    exact h ⟨L, hL, fun x hx => hno ⟨x, hx⟩⟩
  rcases hExList with ⟨L, hLG, hEmpty⟩
  -- Collect the V's from L
  have hExtract : ∀ L' : List (X → Prop), (∀ C, C ∈ L' → G C) →
      ∃ Vs : List (X → Prop),
        (∀ V, V ∈ Vs → B.mem V ∧ ∀ y, V y → A y) ∧
        (∀ x : X, A x → (∀ V, V ∈ Vs → ¬ V x) → ∀ C, C ∈ L' → C x) := by
    intro L'
    induction L' with
    | nil => intro _; exact ⟨[], (fun _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
    | cons C Cs ih =>
        intro hAllC
        rcases ih (fun C' hC' => hAllC C' (List.mem_cons_of_mem _ hC')) with ⟨Vs, hVs, hCov⟩
        rcases hAllC C (List.mem_cons_self ..) with (⟨V, hVB, hVsub, rfl⟩ | rfl)
        · refine ⟨V :: Vs, ?_, ?_⟩
          · intro W hW
            cases hW with
            | head => exact ⟨hVB, hVsub⟩
            | tail _ h' => exact hVs W h'
          · intro x hxA hNotV C' hC'
            cases hC' with
            | head => exact hNotV V (List.mem_cons_self ..)
            | tail _ h' => exact hCov x hxA (fun W hW => hNotV W (List.mem_cons_of_mem _ hW)) C' h'
        · refine ⟨Vs, hVs, ?_⟩
          intro x hxA hNotV C' hC'
          cases hC' with
          | head => exact hxA
          | tail _ h' => exact hCov x hxA hNotV C' h'
  rcases hExtract L hLG with ⟨Vs, hVs, hCov⟩
  have hAeq : A = (fun x => ∃ V, V ∈ Vs ∧ V x) := by
    funext x
    apply propext
    constructor
    · intro hxA
      apply Classical.byContradiction
      intro hno
      exact hEmpty x (hCov x hxA fun V hV hVx => hno ⟨V, hV, hVx⟩)
    · rintro ⟨V, hV, hVx⟩
      exact (hVs V hV).2 x hVx
  rw [hAeq] at hnAB
  exact hnAB (mem_listUnion B Vs fun V hV => (hVs V hV).1)

theorem part1 (X : Type 0) (B : BoolAlgSet X) :
    (IsMaximalCompact B ↔ IsCompactAlg B ∧ SeparatesPoints B) ∧
    (IsCompactAlg B → ¬ SeparatesPoints B → ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') := by
  refine ⟨⟨?_, fun ⟨hC, hS⟩ => maximal_of_compact_and_sep B hC hS⟩,
    extend_compact_of_not_sep B⟩
  intro hMax
  refine ⟨hMax.1, ?_⟩
  apply Classical.byContradiction
  intro hNotSep
  rcases extend_compact_of_not_sep B hMax.1 hNotSep with ⟨B', hLt, hComp'⟩
  exact hMax.2 B' hLt hComp'

/-! ### Part 2: Set-Sized Cantor Obstruction -/

theorem part2 (S : Type 0) :
    (∀ (X : Type 0) (B : BoolAlgSet X),
      (¬ ∃ f : X → (S → Prop), IsInj f) →
      IsIndexedBy B S → IsCompactAlg B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B') ∧
    (∀ (B : BoolAlgSet ((S → Prop) → Prop)),
      IsIndexedBy B S → IsCompactAlg B → ¬ IsMaximalCompact B) := by
  have hGeneral : ∀ (X : Type 0) (B : BoolAlgSet X),
      (¬ ∃ f : X → (S → Prop), IsInj f) →
      IsIndexedBy B S → IsCompactAlg B →
      ∃ B' : BoolAlgSet X, AlgLt B B' ∧ IsCompactAlg B' := by
    intro X B hNoInj hIdx hComp
    apply extend_compact_of_not_sep B hComp
    intro hSep
    rcases hIdx with ⟨sat, hsat⟩
    apply hNoInj
    refine ⟨fun x s => sat s x, ?_⟩
    intro x y hxy
    apply hSep x y
    intro A hAB
    rcases hsat A hAB with ⟨s, rfl⟩
    have := congrFun hxy s
    exact eq_iff_iff.mp this
  refine ⟨hGeneral, ?_⟩
  intro B hIdx hComp hMax
  rcases hGeneral ((S → Prop) → Prop) B (cantor_no_inj (S → Prop)) hIdx hComp with
    ⟨B', hLt, hComp'⟩
  exact hMax.2 B' hLt hComp'

/-! ### Part 3: Regular-Logic Obstruction (Upward Löwenheim-Skolem & Cardinality Indefinability) -/

def expandVocab (τ : RegVocab) (α : Type 0) : RegVocab where
  Rel := τ.Rel
  arity := τ.arity
  Const := Sum τ.Const α

def expandEmb (τ : RegVocab) (α : Type 0) : VocabEmb τ (expandVocab τ α) where
  relMap := id
  rel_inj := fun _ _ h => h
  arity_eq := fun _ => rfl
  constMap := Sum.inl
  const_inj := fun _ _ h => Sum.inl.inj h

def expandStruct {τ : RegVocab} {α : Type 0} (M : RegStruct τ) (c : α → M.Carrier) :
    RegStruct (expandVocab τ α) where
  Carrier := M.Carrier
  nonempty := M.nonempty
  relInterp := M.relInterp
  constInterp := Sum.elim M.constInterp c

theorem reduct_expandStruct {τ : RegVocab} {α : Type 0} (M : RegStruct τ) (c : α → M.Carrier) :
    reductStruct (expandEmb τ α) (expandStruct M c) = M := by
  cases M
  rfl

noncomputable def idxOf {α : Type 0} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else idxOf a xs + 1

theorem idxOf_inj {α : Type 0} [DecidableEq α] {L : List α} {a b : α}
    (ha : a ∈ L) (hb : b ∈ L) (heq : idxOf a L = idxOf b L) : a = b := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
      simp only [idxOf] at heq
      by_cases hax : a = x
      · by_cases hbx : b = x
        · exact hax.trans hbx.symm
        · simp [hax, hbx] at heq
      · by_cases hbx : b = x
        · simp [hax, hbx] at heq
        · simp only [hax, hbx, ite_false] at heq
          have ha' : a ∈ xs := by cases ha with | head => exact False.elim (hax rfl) | tail _ h => exact h
          have hb' : b ∈ xs := by cases hb with | head => exact False.elim (hbx rfl) | tail _ h => exact h
          exact ih ha' hb' (Nat.succ.inj heq)

theorem part3 (L : RegularLogic) (hComp : IsCompactLogic L)
    (τ : RegVocab) (φ : L.Sent τ)
    (hInf : ∃ (M : RegStruct τ) (ι : Nat → M.Carrier), L.Sat M φ ∧ IsInj ι) :
    (∀ α : Type 0, ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g) ∧
    (¬ ∃ α : Type 0, ∀ N : RegStruct τ, L.Sat N φ → ∃ h : N.Carrier → α, IsInj h) := by
  rcases hInf with ⟨M, ι, hMφ, hι⟩
  have hUp : ∀ α : Type 0, ∃ (N : RegStruct τ) (g : α → N.Carrier), L.Sat N φ ∧ IsInj g := by
    intro α
    let τ' := expandVocab τ α
    let e := expandEmb τ α
    let T : L.Sent τ' → Prop := fun ψ =>
      ψ = L.rename e φ ∨
      ∃ a b : α, a ≠ b ∧ ψ = L.neg (L.eqConst (Sum.inr a) (Sum.inr b))
    have hFinSat : ∀ Γ : List (L.Sent τ'), (∀ ψ, ψ ∈ Γ → T ψ) →
        ∃ M' : RegStruct τ', ∀ ψ, ψ ∈ Γ → L.Sat M' ψ := by
      intro Γ hΓ
      have hCollect : ∀ Γ' : List (L.Sent τ'), (∀ ψ, ψ ∈ Γ' → T ψ) →
          ∃ K : List α, ∀ ψ, ψ ∈ Γ' →
            ψ = L.rename e φ ∨
            ∃ a b : α, a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ψ = L.neg (L.eqConst (Sum.inr a) (Sum.inr b)) := by
        intro Γ'
        induction Γ' with
        | nil => intro _; exact ⟨[], fun _ h => nomatch h⟩
        | cons ψ ψs ih =>
            intro hAll
            rcases ih (fun ψ' hψ' => hAll ψ' (List.mem_cons_of_mem _ hψ')) with ⟨K, hK⟩
            rcases hAll ψ (List.mem_cons_self ..) with (rfl | ⟨a, b, hab, rfl⟩)
            · refine ⟨K, fun ψ' hψ' => ?_⟩
              cases hψ' with
              | head => exact Or.inl rfl
              | tail _ h' => exact hK ψ' h'
            · refine ⟨a :: b :: K, fun ψ' hψ' => ?_⟩
              cases hψ' with
              | head =>
                  exact Or.inr ⟨a, b, hab, List.mem_cons_self ..,
                    List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
              | tail _ h' =>
                  rcases hK ψ' h' with (h1 | ⟨a', b', hab', ha', hb', h2⟩)
                  · exact Or.inl h1
                  · exact Or.inr ⟨a', b', hab',
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'),
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), h2⟩
      rcases hCollect Γ hΓ with ⟨K, hK⟩
      let M' : RegStruct τ' := expandStruct M (fun a => ι (idxOf a K))
      refine ⟨M', fun ψ hψ => ?_⟩
      rcases hK ψ hψ with (rfl | ⟨a, b, hab, haK, hbK, rfl⟩)
      · rw [L.reduct_sat, reduct_expandStruct]
        exact hMφ
      · rw [L.sat_neg]
        intro hsat
        have heq := (L.sat_eqConst M' (Sum.inr a : τ'.Const) (Sum.inr b : τ'.Const)).mp hsat
        exact hab (idxOf_inj haK hbK (hι _ _ heq))
    rcases hComp τ' T hFinSat with ⟨N', hN'⟩
    refine ⟨reductStruct e N', fun a => N'.constInterp (Sum.inr a), ?_, ?_⟩
    · rw [← L.reduct_sat e N' φ]
      exact hN' (L.rename e φ) (Or.inl rfl)
    · intro a b hab
      apply Classical.byContradiction
      intro hne
      have hsat := hN' (L.neg (L.eqConst (Sum.inr a) (Sum.inr b)))
        (Or.inr ⟨a, b, hne, rfl⟩)
      rw [L.sat_neg] at hsat
      exact hsat ((L.sat_eqConst N' (Sum.inr a : τ'.Const) (Sum.inr b : τ'.Const)).mpr hab)
  refine ⟨hUp, ?_⟩
  rintro ⟨α, hBound⟩
  rcases hUp (α → Prop) with ⟨N, g, hNφ, hg⟩
  rcases hBound N hNφ with ⟨h, hh⟩
  apply cantor_no_inj α
  exact ⟨fun P => h (g P), fun P Q heq => hg P Q (hh (g P) (g Q) heq)⟩

/-! ### Part 4: One-Point Compactification Algebra and Failure of Chain Unions -/

def onePointAlg : BoolAlgSet (Option Nat) where
  mem := onePointMem
  mem_false := Or.inl ⟨id, ⟨0, fun _ h => False.elim h⟩⟩
  mem_compl A hA := by
    rcases hA with (⟨hn, hB⟩ | ⟨hy, hB⟩)
    · refine Or.inr ⟨hn, ?_⟩
      rcases hB with ⟨N, hN⟩
      exact ⟨N, fun n hnn => hN n (Classical.byContradiction fun h => hnn h)⟩
    · exact Or.inl ⟨fun h => h hy, hB⟩
  mem_inter A B hA hB := by
    rcases hA with (⟨hnA, ⟨NA, hNA⟩⟩ | ⟨hyA, ⟨NA, hNA⟩⟩) <;>
    rcases hB with (⟨hnB, ⟨NB, hNB⟩⟩ | ⟨hyB, ⟨NB, hNB⟩⟩)
    · exact Or.inl ⟨fun h => hnA h.1, ⟨NA, fun n h => hNA n h.1⟩⟩
    · exact Or.inl ⟨fun h => hnA h.1, ⟨NA, fun n h => hNA n h.1⟩⟩
    · exact Or.inl ⟨fun h => hnB h.2, ⟨NB, fun n h => hNB n h.2⟩⟩
    · refine Or.inr ⟨⟨hyA, hyB⟩, ⟨max NA NB, fun n hnot => ?_⟩⟩
      by_cases hAn : A (some n)
      · have hnBn : ¬ B (some n) := fun hBn => hnot ⟨hAn, hBn⟩
        have := hNB n hnBn; omega
      · have := hNA n hAn; omega

theorem onePointAlg_sep : SeparatesPoints onePointAlg := by
  intro x y hxy
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some n =>
          let A : Option Nat → Prop := fun z => z = some n
          have hA : onePointAlg.mem A :=
            Or.inl ⟨(fun h => by cases h), ⟨n + 1, fun m hm => by cases hm; omega⟩⟩
          have := (hxy A hA).mpr rfl
          cases this
  | some n =>
      let A : Option Nat → Prop := fun z => z = some n
      have hA : onePointAlg.mem A :=
        Or.inl ⟨(fun h => by cases h), ⟨n + 1, fun m hm => by cases hm; omega⟩⟩
      exact ((hxy A hA).mp rfl).symm

theorem onePointAlg_compact : IsCompactAlg onePointAlg := by
  intro F hF hFIP
  by_cases hNone : ∀ A, F A → A none
  · exact ⟨none, hNone⟩
  · have hEx : ∃ A₀, F A₀ ∧ ¬ A₀ none := by
      apply Classical.byContradiction
      intro h
      exact hNone fun A hA => Classical.byContradiction fun hn => h ⟨A, hA, hn⟩
    rcases hEx with ⟨A₀, hA₀F, hnA₀⟩
    have hBdd : IsBoundedNat (fun n => A₀ (some n)) := by
      rcases hF A₀ hA₀F with (⟨_, hB⟩ | ⟨hy, _⟩)
      · exact hB
      · exact False.elim (hnA₀ hy)
    rcases hBdd with ⟨N, hN⟩
    apply Classical.byContradiction
    intro hNoModel
    have hMiss : ∀ k : Nat, k < N → ∃ A : Option Nat → Prop, F A ∧ ¬ A (some k) := by
      intro k _
      apply Classical.byContradiction
      intro h
      exact hNoModel ⟨some k, fun A hAF => Classical.byContradiction fun hn => h ⟨A, hAF, hn⟩⟩
    have hBuild : ∀ m : Nat, m ≤ N →
        ∃ L : List (Option Nat → Prop),
          (∀ A, A ∈ L → F A) ∧ ∀ k : Nat, k < m → ∃ A, A ∈ L ∧ ¬ A (some k) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨[], (fun _ h => by cases h), (fun k hk => False.elim (Nat.not_lt_zero k hk))⟩
      | succ m ih =>
          intro hm
          rcases ih (Nat.le_of_succ_le hm) with ⟨L, hLF, hCov⟩
          rcases hMiss m hm with ⟨Am, hAmF, hnAm⟩
          refine ⟨Am :: L, ?_, ?_⟩
          · intro A hA
            cases hA with
            | head => exact hAmF
            | tail _ h' => exact hLF A h'
          · intro k hk
            by_cases hkm : k = m
            · subst hkm; exact ⟨Am, List.mem_cons_self .., hnAm⟩
            · rcases hCov k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm) with ⟨A, hAL, hnA⟩
              exact ⟨A, List.mem_cons_of_mem _ hAL, hnA⟩
    rcases hBuild N (Nat.le_refl N) with ⟨L, hLF, hCov⟩
    have hAll : ∀ A, A ∈ A₀ :: L → F A := by
      intro A hA
      cases hA with
      | head => exact hA₀F
      | tail _ h' => exact hLF A h'
    rcases hFIP (A₀ :: L) hAll with ⟨x, hx⟩
    cases x with
    | none => exact hnA₀ (hx A₀ (List.mem_cons_self ..))
    | some k =>
        have hkN : k < N := hN k (hx A₀ (List.mem_cons_self ..))
        rcases hCov k hkN with ⟨Ak, hAkL, hnAk⟩
        exact hnAk (hx Ak (List.mem_cons_of_mem _ hAkL))

/-- `chainAlg n`: subsets of `Nat` that are constant on `{k | k ≥ n}`. -/
def chainAlg (n : Nat) : BoolAlgSet Nat where
  mem A := ∀ i j : Nat, n ≤ i → n ≤ j → (A i ↔ A j)
  mem_false := fun _ _ _ _ => Iff.rfl
  mem_compl _ hA := fun i j hi hj => not_congr (hA i j hi hj)
  mem_inter _ _ hA hB := fun i j hi hj => and_congr (hA i j hi hj) (hB i j hi hj)

theorem chainAlg_compact (n : Nat) : IsCompactAlg (chainAlg n) := by
  intro F hF hFIP
  apply Classical.byContradiction
  intro hNoModel
  have hMiss : ∀ k : Nat, ∃ A : Nat → Prop, F A ∧ ¬ A k := by
    intro k
    apply Classical.byContradiction
    intro h
    exact hNoModel ⟨k, fun A hAF => Classical.byContradiction fun hn => h ⟨A, hAF, hn⟩⟩
  have hBuild : ∀ m : Nat,
      ∃ L : List (Nat → Prop),
        (∀ A, A ∈ L → F A) ∧ ∀ k : Nat, k < m → ∃ A, A ∈ L ∧ ¬ A k := by
    intro m
    induction m with
    | zero => exact ⟨[], (fun _ h => by cases h), (fun _ hk => by omega)⟩
    | succ m ih =>
        rcases ih with ⟨L, hLF, hCov⟩
        rcases hMiss m with ⟨Am, hAmF, hnAm⟩
        refine ⟨Am :: L, ?_, ?_⟩
        · intro A hA
          cases hA with
          | head => exact hAmF
          | tail _ h' => exact hLF A h'
        · intro k hk
          by_cases hkm : k = m
          · subst hkm; exact ⟨Am, List.mem_cons_self .., hnAm⟩
          · rcases hCov k (by omega) with ⟨A, hAL, hnA⟩
            exact ⟨A, List.mem_cons_of_mem _ hAL, hnA⟩
  rcases hBuild (n + 1) with ⟨L, hLF, hCov⟩
  rcases hFIP L hLF with ⟨x, hx⟩
  by_cases hxn : x < n + 1
  · rcases hCov x hxn with ⟨Ax, hAxL, hnAx⟩
    exact hnAx (hx Ax hAxL)
  · rcases hCov n (by omega) with ⟨An, hAnL, hnAn⟩
    have hAnx : An x := hx An hAnL
    have hEq := hF An (hLF An hAnL) x n (by omega) (Nat.le_refl n)
    exact hnAn (hEq.mp hAnx)

theorem chainAlg_lt (n : Nat) : AlgLt (chainAlg n) (chainAlg (n + 1)) := by
  refine ⟨fun A hA i j hi hj => hA i j (by omega) (by omega), ?_⟩
  refine ⟨fun k => k = n, fun i j hi hj => ?_, ?_⟩
  · exact ⟨fun h => by omega, fun h => by omega⟩
  · intro h
    have := (h n (n + 1) (Nat.le_refl n) (by omega)).mp rfl
    omega

def unionAlg : BoolAlgSet Nat where
  mem A := ∃ n : Nat, (chainAlg n).mem A
  mem_false := ⟨0, (chainAlg 0).mem_false⟩
  mem_compl A hA := let ⟨n, hn⟩ := hA; ⟨n, (chainAlg n).mem_compl A hn⟩
  mem_inter _ _ hA hB :=
    let ⟨n₁, h₁⟩ := hA
    let ⟨n₂, h₂⟩ := hB
    ⟨max n₁ n₂, fun i j hi hj =>
      and_congr (h₁ i j (Nat.le_trans (Nat.le_max_left _ _) hi) (Nat.le_trans (Nat.le_max_left _ _) hj))
                (h₂ i j (Nat.le_trans (Nat.le_max_right _ _) hi) (Nat.le_trans (Nat.le_max_right _ _) hj))⟩

theorem unionAlg_not_compact : ¬ IsCompactAlg unionAlg := by
  intro hComp
  let F : (Nat → Prop) → Prop := fun A => ∃ m : Nat, A = (fun k => m ≤ k)
  have hF_sub : ∀ A, F A → unionAlg.mem A := by
    rintro A ⟨m, rfl⟩
    exact ⟨m, fun i j hi hj => ⟨fun _ => hj, fun _ => hi⟩⟩
  have hF_fip : HasFIP F := by
    intro L hL
    have hBound : ∀ L' : List (Nat → Prop), (∀ A, A ∈ L' → F A) →
        ∃ M : Nat, ∀ A, A ∈ L' → A M := by
      intro L'
      induction L' with
      | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
      | cons A As ih =>
          intro hAll
          rcases hAll A (List.mem_cons_self ..) with ⟨m, rfl⟩
          rcases ih (fun A' hA' => hAll A' (List.mem_cons_of_mem _ hA')) with ⟨M, hM⟩
          refine ⟨max m M, fun A' hA' => ?_⟩
          cases hA' with
          | head => exact Nat.le_max_left m M
          | tail _ h' =>
              rcases hAll A' (List.mem_cons_of_mem _ h') with ⟨m', rfl⟩
              exact Nat.le_trans (hM _ h') (Nat.le_max_right m M)
    exact hBound L hL
  rcases hComp F hF_sub hF_fip with ⟨x, hx⟩
  have h := hx (fun k => x + 1 ≤ k) ⟨x + 1, rfl⟩
  omega

theorem part4 :
    (∃ B : BoolAlgSet (Option Nat), (∀ A, B.mem A ↔ onePointMem A) ∧ IsMaximalCompact B) ∧
    (∃ (C : Nat → BoolAlgSet Nat) (U : BoolAlgSet Nat),
      (∀ n : Nat, IsCompactAlg (C n) ∧ AlgLt (C n) (C (n + 1))) ∧
      (∀ A : Nat → Prop, U.mem A ↔ ∃ n : Nat, (C n).mem A) ∧
      ¬ IsCompactAlg U) :=
  ⟨⟨onePointAlg, fun _ => Iff.rfl, maximal_of_compact_and_sep onePointAlg onePointAlg_compact onePointAlg_sep⟩,
   ⟨chainAlg, unionAlg, fun n => ⟨chainAlg_compact n, chainAlg_lt n⟩, fun _ => Iff.rfl, unionAlg_not_compact⟩⟩

end OMA_mo_466770_Proof

theorem OMA.solution : type_of% @OMA.S_mo_466770.main :=
  ⟨OMA_mo_466770_Proof.part1,
   OMA_mo_466770_Proof.part2,
   OMA_mo_466770_Proof.part3,
   OMA_mo_466770_Proof.part4⟩
