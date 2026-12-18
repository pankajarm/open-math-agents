import OMAStatements.S_mo_463310

namespace Mo463310Proof

open OMA.S_mo_463310

/-! ## Section 1: Propositional Deduction Theorem and Hilbert Combinators -/

section Hilbert
variable {T : AForm → Prop}

/-- Propositional derivability from a finite context `Γ` over `Provable T`. -/
inductive PDer (T : AForm → Prop) : List AForm → AForm → Prop
  | base {Γ φ} : Provable T φ → PDer T Γ φ
  | hyp {Γ φ} : φ ∈ Γ → PDer T Γ φ
  | mp {Γ φ ψ} : PDer T Γ (.imp φ ψ) → PDer T Γ φ → PDer T Γ ψ

theorem pK (φ ψ : AForm) : Provable T (.imp φ (.imp ψ φ)) :=
  .logic (.propK φ ψ)

theorem pS (φ ψ χ : AForm) :
    Provable T (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) :=
  .logic (.propS φ ψ χ)

theorem pDNE (φ : AForm) : Provable T (.imp (AForm.neg (AForm.neg φ)) φ) :=
  .logic (.propDNE φ)

theorem pId (φ : AForm) : Provable T (.imp φ φ) :=
  .mp (.mp (pS φ (.imp φ φ) φ) (pK φ (.imp φ φ))) (pK φ φ)

theorem pDeduct {Γ : List AForm} {φ ψ : AForm} (h : PDer T (φ :: Γ) ψ) :
    PDer T Γ (.imp φ ψ) := by
  induction h with
  | base hψ => exact .mp (.base (pK _ φ)) (.base hψ)
  | hyp hmem =>
    cases hmem with
    | head => exact .base (pId φ)
    | tail _ hmem' => exact .mp (.base (pK _ φ)) (.hyp hmem')
  | mp _ _ ih1 ih2 => exact .mp (.mp (.base (pS φ _ _)) ih1) ih2

theorem pRun {φ : AForm} (h : PDer T [] φ) : Provable T φ := by
  generalize hΓ : ([] : List AForm) = Γ at h
  induction h with
  | base hφ => exact hφ
  | hyp hmem => subst hΓ; cases hmem
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem pBotE {Γ : List AForm} (φ : AForm) (h : PDer T Γ .bot) : PDer T Γ φ :=
  .mp (.base (pDNE φ)) (pDeduct (by
    -- need PDer T (AForm.neg φ :: Γ) .bot
    have : PDer T Γ (.imp (AForm.neg φ) .bot) := .mp (.base (pK .bot (AForm.neg φ))) h
    exact .mp (by
      have hweak : ∀ {Δ : List AForm} {χ : AForm}, PDer T Δ χ → ∀ a, PDer T (a :: Δ) χ := by
        intro Δ χ hd a
        induction hd with
        | base hx => exact .base hx
        | hyp hm => exact .hyp (List.mem_cons_of_mem a hm)
        | mp _ _ i1 i2 => exact .mp i1 i2
      exact hweak this (AForm.neg φ)) (.hyp (List.mem_cons_self ..))))

theorem pAndIntro {φ ψ : AForm} (hφ : Provable T φ) (hψ : Provable T ψ) :
    Provable T (AForm.and φ ψ) :=
  pRun (pDeduct (.mp (.mp (.hyp (List.mem_cons_self ..)) (.base hφ)) (.base hψ)))

theorem pAndLeft {φ ψ : AForm} (h : Provable T (AForm.and φ ψ)) : Provable T φ := by
  apply pRun
  refine .mp (.base (pDNE φ)) (pDeduct (.mp (.base h) (pDeduct (pDeduct ?_))))
  exact .mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem pAndRight {φ ψ : AForm} (h : Provable T (AForm.and φ ψ)) : Provable T ψ := by
  apply pRun
  refine .mp (.base (pDNE ψ)) (pDeduct (.mp (.base h) (pDeduct ?_)))
  exact .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem pIffIntro {φ ψ : AForm}
    (h1 : Provable T (.imp φ ψ)) (h2 : Provable T (.imp ψ φ)) :
    Provable T (AForm.iff φ ψ) :=
  pAndIntro h1 h2

theorem pIffMp {φ ψ : AForm} (h : Provable T (AForm.iff φ ψ)) : Provable T (.imp φ ψ) :=
  pAndLeft h

theorem pIffMpr {φ ψ : AForm} (h : Provable T (AForm.iff φ ψ)) : Provable T (.imp ψ φ) :=
  pAndRight h

theorem pIffRefl (φ : AForm) : Provable T (AForm.iff φ φ) :=
  pIffIntro (pId φ) (pId φ)

theorem pIffSymm {φ ψ : AForm} (h : Provable T (AForm.iff φ ψ)) : Provable T (AForm.iff ψ φ) :=
  pIffIntro (pIffMpr h) (pIffMp h)

theorem pIffTrans {φ ψ χ : AForm}
    (h1 : Provable T (AForm.iff φ ψ)) (h2 : Provable T (AForm.iff ψ χ)) :
    Provable T (AForm.iff φ χ) :=
  pIffIntro
    (pRun (pDeduct (.mp (.base (pIffMp h2)) (.mp (.base (pIffMp h1)) (.hyp (List.mem_cons_self ..))))))
    (pRun (pDeduct (.mp (.base (pIffMpr h1)) (.mp (.base (pIffMpr h2)) (.hyp (List.mem_cons_self ..))))))

theorem pIffImp {φ₁ φ₂ ψ₁ ψ₂ : AForm}
    (hφ : Provable T (AForm.iff φ₁ φ₂)) (hψ : Provable T (AForm.iff ψ₁ ψ₂)) :
    Provable T (AForm.iff (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  pIffIntro
    (pRun (pDeduct (pDeduct
      (.mp (.base (pIffMp hψ))
        (.mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (.mp (.base (pIffMpr hφ)) (.hyp (List.mem_cons_self ..))))))))
    (pRun (pDeduct (pDeduct
      (.mp (.base (pIffMpr hψ))
        (.mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (.mp (.base (pIffMp hφ)) (.hyp (List.mem_cons_self ..))))))))

theorem pAllCongr {x : Nat} {φ ψ : AForm} (h : Provable T (.imp φ ψ)) :
    Provable T (.imp (.all x φ) (.all x ψ)) :=
  .mp (.logic (.allDist x φ ψ)) (.gen h)

theorem pIffAll {x : Nat} {φ ψ : AForm} (h : Provable T (AForm.iff φ ψ)) :
    Provable T (AForm.iff (.all x φ) (.all x ψ)) :=
  pIffIntro (pAllCongr (pIffMp h)) (pAllCongr (pIffMpr h))

theorem pAndImpIff (A B C : AForm) :
    Provable T (AForm.iff (.imp (AForm.and A B) C) (.imp A (.imp B C))) := by
  apply pIffIntro
  · apply pRun; apply pDeduct; apply pDeduct; apply pDeduct
    refine .mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?_
    apply pDeduct
    exact .mp (.mp (.hyp (List.mem_cons_self ..))
                   (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
              (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · apply pRun; apply pDeduct; apply pDeduct
    refine .mp (.base (pDNE C)) (pDeduct ?_)
    refine .mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (pDeduct (pDeduct ?_))
    exact .mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (.mp (.mp (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
                (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
           (.hyp (List.mem_cons_self ..)))

theorem pImpTrueIff {A B : AForm} (hA : Provable T A) :
    Provable T (AForm.iff (.imp A B) B) :=
  pIffIntro
    (pRun (pDeduct (.mp (.hyp (List.mem_cons_self ..)) (.base hA))))
    (pK B A)

theorem pMono {U V : AForm → Prop} (h : ∀ φ, U φ → V φ) {φ : AForm} (hp : Provable U φ) :
    Provable V φ := by
  induction hp with
  | ax hφ => exact .ax (h _ hφ)
  | logic hl => exact .logic hl
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

end Hilbert

/-! ## Section 2: Part 1 — Syntactic Interpretability Calculus -/

def idTr : AForm → AForm
  | .eq t₁ t₂ => .eq t₁ t₂
  | .bot => .bot
  | .imp φ ψ => .imp (idTr φ) (idTr ψ)
  | .all x φ => .all x (.imp (.eq (.var x) (.var x)) (idTr φ))

def idInterp : Interp where
  dom x := .eq (.var x) (.var x)
  tr := idTr
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

theorem idInterp_iff (T : AForm → Prop) (φ : AForm) :
    Provable T (AForm.iff (idInterp.tr φ) φ) := by
  induction φ with
  | eq _ _ => exact pIffRefl _
  | bot => exact pIffRefl _
  | imp φ ψ ih1 ih2 => exact pIffImp ih1 ih2
  | all x φ ih =>
    have h1 : Provable T (AForm.iff (.imp (.eq (.var x) (.var x)) (idInterp.tr φ)) (idInterp.tr φ)) :=
      pImpTrueIff (.logic (.eqRefl (.var x)))
    exact pIffAll (pIffTrans h1 ih)

theorem interp_refl (T : AForm → Prop) : InterpretableIn T T := by
  refine ⟨idInterp, ?_, ?_⟩
  · -- Provable T (AForm.ex 0 (.eq (.var 0) (.var 0)))
    apply pRun
    apply pDeduct
    have hinst : Provable T (.imp (.all 0 (AForm.neg (.eq (.var 0) (.var 0))))
                                  (AForm.neg (.eq (.var 0) (.var 0)))) :=
      .logic (.allInst 0 (.var 0) (AForm.neg (.eq (.var 0) (.var 0))) rfl)
    exact .mp (.mp (.base hinst) (.hyp (List.mem_cons_self ..))) (.base (.logic (.eqRefl (.var 0))))
  · intro φ hφ
    exact .mp (pIffMpr (idInterp_iff T φ)) hφ

def compTr (I₁ I₂ : Interp) : AForm → AForm
  | .eq t₁ t₂ => I₁.tr (I₂.tr (.eq t₁ t₂))
  | .bot => .bot
  | .imp φ ψ => .imp (compTr I₁ I₂ φ) (compTr I₁ I₂ ψ)
  | .all x φ => .all x (.imp (AForm.and (I₁.dom x) (I₁.tr (I₂.dom x))) (compTr I₁ I₂ φ))

def compInterp (I₁ I₂ : Interp) : Interp where
  dom x := AForm.and (I₁.dom x) (I₁.tr (I₂.dom x))
  tr := compTr I₁ I₂
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

theorem compInterp_iff (W : AForm → Prop) (I₁ I₂ : Interp) (φ : AForm) :
    Provable W (AForm.iff ((compInterp I₁ I₂).tr φ) (I₁.tr (I₂.tr φ))) := by
  induction φ with
  | eq t₁ t₂ => exact pIffRefl _
  | bot =>
    change Provable W (AForm.iff .bot (I₁.tr (I₂.tr .bot)))
    rw [I₂.tr_bot, I₁.tr_bot]
    exact pIffRefl .bot
  | imp φ ψ ih1 ih2 =>
    change Provable W (AForm.iff (.imp _ _) (I₁.tr (I₂.tr (.imp φ ψ))))
    rw [I₂.tr_imp, I₁.tr_imp]
    exact pIffImp ih1 ih2
  | all x φ ih =>
    change Provable W (AForm.iff (.all x (.imp (AForm.and (I₁.dom x) (I₁.tr (I₂.dom x))) ((compInterp I₁ I₂).tr φ)))
                                 (I₁.tr (I₂.tr (.all x φ))))
    rw [I₂.tr_all, I₁.tr_all, I₁.tr_imp]
    apply pIffAll
    exact pIffTrans (pAndImpIff (I₁.dom x) (I₁.tr (I₂.dom x)) ((compInterp I₁ I₂).tr φ))
                    (pIffImp (pIffRefl _) (pIffImp (pIffRefl _) ih))

theorem interp_trans (W U T : AForm → Prop)
    (h1 : InterpretableIn W U) (h2 : InterpretableIn U T) :
    InterpretableIn W T := by
  rcases h1 with ⟨I₁, _, htr₁⟩
  rcases h2 with ⟨I₂, hdom₂, htr₂⟩
  refine ⟨compInterp I₁ I₂, ?_, ?_⟩
  · have htr_dom : Provable W (I₁.tr (AForm.ex 0 (I₂.dom 0))) := htr₁ _ hdom₂
    unfold AForm.ex AForm.neg at htr_dom ⊢
    rw [I₁.tr_imp, I₁.tr_bot, I₁.tr_all, I₁.tr_imp, I₁.tr_bot] at htr_dom
    have hiff : Provable W (AForm.iff
        (.all 0 (.imp (AForm.and (I₁.dom 0) (I₁.tr (I₂.dom 0))) .bot))
        (.all 0 (.imp (I₁.dom 0) (.imp (I₁.tr (I₂.dom 0)) .bot)))) :=
      pIffAll (pAndImpIff (I₁.dom 0) (I₁.tr (I₂.dom 0)) .bot)
    exact pRun (pDeduct (.mp (.base htr_dom) (.mp (.base (pIffMp hiff)) (.hyp (List.mem_cons_self ..)))))
  · intro φ hφ
    exact .mp (pIffMpr (compInterp_iff W I₁ I₂ φ)) (htr₁ _ (htr₂ _ hφ))

theorem interp_consistent (U T : AForm → Prop)
    (h : InterpretableIn U T) (hU : Consistent U) : Consistent T := by
  rcases h with ⟨I, _, htr⟩
  intro hbot
  have h1 := htr .bot hbot
  rw [I.tr_bot] at h1
  exact hU h1

/-! ## Section 3: Part 2 — Cantor Normal Form Ordinals and TI(<ε₀) -/

theorem cnfLt_irrefl (x : CNF) : ¬ cnfLt x x := by
  induction x with
  | zero => intro h; exact h
  | cons a b iha ihb =>
    rintro (h | ⟨_, h⟩)
    · exact iha h
    · exact ihb h

theorem cnfLt_trans {x y z : CNF} (h1 : cnfLt x y) (h2 : cnfLt y z) : cnfLt x z := by
  induction x generalizing y z with
  | zero =>
    cases y with
    | zero => cases h1
    | cons a b =>
      cases z with
      | zero => cases h2
      | cons c d => trivial
  | cons a₁ b₁ iha ihb =>
    cases y with
    | zero => cases h1
    | cons a₂ b₂ =>
      cases z with
      | zero => cases h2
      | cons a₃ b₃ =>
        rcases h1 with h1a | ⟨rfl, h1b⟩
        · rcases h2 with h2a | ⟨rfl, _⟩
          · exact Or.inl (iha h1a h2a)
          · exact Or.inl h1a
        · rcases h2 with h2a | ⟨rfl, h2b⟩
          · exact Or.inl h2a
          · exact Or.inr ⟨rfl, ihb h1b h2b⟩

theorem ordTower_lt (n : Nat) : ordLt (ordTower n) (ordTower (n + 1)) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Or.inl ih

theorem cnfLt_cons_left (a b : CNF) : cnfLt a (.cons a b) := by
  induction a generalizing b with
  | zero => trivial
  | cons a' b' iha _ => exact Or.inl (iha b')

theorem cnfLt_omegaPow (a : CNF) : cnfLt a (.cons a .zero) :=
  cnfLt_cons_left a .zero

/-- `cnfBound a b` means every exponent in `b` is strictly less than `a` (so `b < ω^a`). -/
def cnfBound (a : CNF) : CNF → Prop
  | .zero => True
  | .cons c d => cnfLt c a ∧ cnfBound a d

theorem cnfLt_total (x y : CNF) : cnfLt x y ∨ x = y ∨ cnfLt y x := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl trivial
  | cons x1 x2 ih1 ih2 =>
    cases y with
    | zero => exact Or.inr (Or.inr trivial)
    | cons y1 y2 =>
      rcases ih1 y1 with h1 | rfl | h1
      · exact Or.inl (Or.inl h1)
      · rcases ih2 y2 with h2 | rfl | h2
        · exact Or.inl (Or.inr ⟨rfl, h2⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
      · exact Or.inr (Or.inr (Or.inl h1))

theorem cnfBound_of_norm_lt {a c d : CNF} (hnorm : cnfNorm (.cons c d)) (hlt : cnfLt c a) :
    cnfBound a (.cons c d) := by
  induction d generalizing c with
  | zero => exact ⟨hlt, trivial⟩
  | cons c' d' _ ih =>
    rcases hnorm with ⟨_, hnorm', hnotlt⟩
    refine ⟨hlt, ih hnorm' ?_⟩
    rcases cnfLt_total c c' with h | rfl | h
    · exact absurd h hnotlt
    · exact hlt
    · exact cnfLt_trans h hlt

theorem ordZero_acc : Acc ordLt ordZero :=
  Acc.intro ordZero (fun ⟨y, _⟩ hy => by cases y <;> exact False.elim hy)

theorem acc_of_bound : ∀ (a : OrdEps0), Acc ordLt a →
    ∀ (b : OrdEps0), cnfBound a.val b.val → Acc ordLt b := by
  intro a ha
  induction ha with
  | intro a _ iha =>
    intro ⟨b, hb⟩ hbound
    induction b with
    | zero => exact ordZero_acc
    | cons c d _ ihd =>
      rcases hbound with ⟨hca, hda⟩
      have hc_norm : cnfNorm c := by cases d with | zero => exact hb | cons _ _ => exact hb.1
      have hd_norm : cnfNorm d := by cases d with | zero => trivial | cons _ _ => exact hb.2.1
      have hd_acc : Acc ordLt ⟨d, hd_norm⟩ := ihd hd_norm hda
      have hstep : ∀ (d' : OrdEps0), Acc ordLt d' →
          ∀ (hnorm : cnfNorm (.cons c d'.val)), Acc ordLt ⟨.cons c d'.val, hnorm⟩ := by
        intro d' hd'
        induction hd' with
        | intro d' _ ihd' =>
          intro hnorm
          refine Acc.intro (Subtype.mk (CNF.cons c d'.val) hnorm) (fun ⟨y, hy⟩ hylt => ?_)
          cases y with
          | zero => exact ordZero_acc
          | cons c' d'' =>
            rcases hylt with hlt' | ⟨rfl, hlt'⟩
            · exact iha (Subtype.mk c hc_norm) hca (Subtype.mk (.cons c' d'') hy) (cnfBound_of_norm_lt hy hlt')
            · have hd''_norm : cnfNorm d'' := by cases d'' with | zero => trivial | cons _ _ => exact hy.2.1
              exact ihd' (Subtype.mk d'' hd''_norm) hlt' hy
      exact hstep ⟨d, hd_norm⟩ hd_acc hb

theorem ordLt_wf : WellFounded ordLt := by
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  induction x with
  | zero => exact ordZero_acc
  | cons a b iha _ =>
    have ha_norm : cnfNorm a := by cases b with | zero => exact hx | cons _ _ => exact hx.1
    have ha_acc : Acc ordLt ⟨a, ha_norm⟩ := iha ha_norm
    -- Show Acc ordLt (ordOmegaPow ⟨a, ha_norm⟩)
    have hpow_acc : Acc ordLt (ordOmegaPow ⟨a, ha_norm⟩) := by
      refine Acc.intro (ordOmegaPow ⟨a, ha_norm⟩) (fun ⟨y, hy⟩ hylt => ?_)
      cases y with
      | zero => exact ordZero_acc
      | cons c d =>
        rcases hylt with hlt | ⟨_, hlt⟩
        · exact acc_of_bound ⟨a, ha_norm⟩ ha_acc ⟨.cons c d, hy⟩ (cnfBound_of_norm_lt hy hlt)
        · cases d <;> cases hlt
    exact acc_of_bound (ordOmegaPow ⟨a, ha_norm⟩) hpow_acc ⟨.cons a b, hx⟩
      (cnfBound_of_norm_lt hx (cnfLt_omegaPow a))

/-! ## Section 4: Part 3 — Gentzen Cut-Elimination, Compactness, and Consistency of PA -/

theorem gentzen_sound (α : OrdEps0) (Γ : List AForm) (h : GentzenDeriv α Γ) : SeqValid Γ := by
  induction h with
  | init hv => exact hv
  | weaken _ hsub _ ih =>
    intro ρ
    rcases ih ρ with ⟨φ, hmem, hsat⟩
    exact ⟨φ, hsub φ hmem, hsat⟩
  | @cut _ _ _ Γ φ _ _ _ _ ih1 ih2 =>
    intro ρ
    rcases ih1 ρ with ⟨ψ, hmem1, hsat1⟩
    cases hmem1 with
    | head =>
      rcases ih2 ρ with ⟨χ, hmem2, hsat2⟩
      cases hmem2 with
      | head => exact False.elim (hsat2 hsat1)
      | tail _ hmem => exact ⟨χ, hmem, hsat2⟩
    | tail _ hmem => exact ⟨ψ, hmem, hsat1⟩

theorem gentzen_no_empty (α : OrdEps0) : ¬ GentzenDeriv α [] := by
  intro h
  rcases gentzen_sound α [] h (fun _ => 0) with ⟨_, hmem, _⟩
  cases hmem

theorem pa_frag_mono {m n : Nat} (hmn : m ≤ n) {φ : AForm} (h : Provable (isPAFragAx m) φ) :
    Provable (isPAFragAx n) φ := by
  apply pMono _ h
  intro ψ hψ
  rcases hψ with hq | ⟨x, χ, hd, hf, rfl⟩
  · exact Or.inl hq
  · exact Or.inr ⟨x, χ, Nat.le_trans hd hmn, hf, rfl⟩

theorem pa_compact (φ : AForm) :
    Provable isPAAx φ ↔ ∃ n, Provable (isPAFragAx n) φ := by
  constructor
  · intro h
    induction h with
    | ax hax =>
      rcases hax with hq | ⟨x, ψ, hf, rfl⟩
      · exact ⟨0, .ax (Or.inl hq)⟩
      · exact ⟨formDepth ψ, .ax (Or.inr ⟨x, ψ, Nat.le_refl _, hf, rfl⟩)⟩
    | logic hl => exact ⟨0, .logic hl⟩
    | mp _ _ ih1 ih2 =>
      rcases ih1 with ⟨n1, h1⟩
      rcases ih2 with ⟨n2, h2⟩
      exact ⟨Nat.max n1 n2, .mp (pa_frag_mono (Nat.le_max_left n1 n2) h1)
                                (pa_frag_mono (Nat.le_max_right n1 n2) h2)⟩
    | gen _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n, .gen hn⟩
  · rintro ⟨n, hn⟩
    apply pMono _ hn
    intro ψ hψ
    rcases hψ with hq | ⟨x, χ, _, hf, rfl⟩
    · exact Or.inl hq
    · exact Or.inr ⟨x, χ, hf, rfl⟩

/-! ### Standard model soundness of PA -/

theorem evalTerm_eq_of_agree {ρ₁ ρ₂ : Nat → Nat} (t : ATerm)
    (h : ∀ x, freeInTerm x t = true → ρ₁ x = ρ₂ x) :
    evalTerm ρ₁ t = evalTerm ρ₂ t := by
  induction t with
  | var n =>
    exact h n (by simp [freeInTerm])
  | zero => rfl
  | succ t ih =>
    simp only [evalTerm]
    rw [ih (fun x hx => h x hx)]
  | add t₁ t₂ ih1 ih2 =>
    simp only [evalTerm]
    rw [ih1 (fun x hx => h x (by simp [freeInTerm, hx])),
        ih2 (fun x hx => h x (by simp [freeInTerm, hx]))]
  | mul t₁ t₂ ih1 ih2 =>
    simp only [evalTerm]
    rw [ih1 (fun x hx => h x (by simp [freeInTerm, hx])),
        ih2 (fun x hx => h x (by simp [freeInTerm, hx]))]

theorem sat_iff_of_agree {ρ₁ ρ₂ : Nat → Nat} (φ : AForm)
    (h : ∀ x, freeInForm x φ = true → ρ₁ x = ρ₂ x) :
    Sat ρ₁ φ ↔ Sat ρ₂ φ := by
  induction φ generalizing ρ₁ ρ₂ with
  | eq t₁ t₂ =>
    simp only [Sat]
    rw [evalTerm_eq_of_agree t₁ (fun x hx => h x (by simp [freeInForm, hx])),
        evalTerm_eq_of_agree t₂ (fun x hx => h x (by simp [freeInForm, hx]))]
  | bot => exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    simp only [Sat]
    rw [ih1 (fun x hx => h x (by simp [freeInForm, hx])),
        ih2 (fun x hx => h x (by simp [freeInForm, hx]))]
  | all y φ ih =>
    simp only [Sat]
    constructor <;> intro hall v
    · exact (ih (fun x hx => by
        by_cases hxy : x == y
        · simp [hxy]
        · have hyx : (y == x) = false := by
            cases h1 : (y == x)
            · rfl
            · exfalso
              have heq : y = x := eq_of_beq h1
              subst heq; simp at hxy
          simp [hxy]
          exact h x (by simp [freeInForm, hyx, hx]))).mp (hall v)
    · exact (ih (fun x hx => by
        by_cases hxy : x == y
        · simp [hxy]
        · have hyx : (y == x) = false := by
            cases h1 : (y == x)
            · rfl
            · exfalso
              have heq : y = x := eq_of_beq h1
              subst heq; simp at hxy
          simp [hxy]
          exact h x (by simp [freeInForm, hyx, hx]))).mpr (hall v)

theorem evalTerm_subst (ρ : Nat → Nat) (x : Nat) (u t : ATerm) :
    evalTerm ρ (substTerm x u t) =
    evalTerm (fun n => if n == x then evalTerm ρ u else ρ n) t := by
  induction t with
  | var n =>
    simp only [substTerm, evalTerm]
    cases h : (n == x) <;> rfl
  | zero => rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | add t₁ t₂ ih1 ih2 => simp only [substTerm, evalTerm, ih1, ih2]
  | mul t₁ t₂ ih1 ih2 => simp only [substTerm, evalTerm, ih1, ih2]

theorem sat_subst (ρ : Nat → Nat) (x : Nat) (u : ATerm) (φ : AForm)
    (hf : freeFor x u φ = true) :
    Sat ρ (substForm x u φ) ↔ Sat (fun n => if n == x then evalTerm ρ u else ρ n) φ := by
  induction φ generalizing ρ with
  | eq t₁ t₂ =>
    simp only [substForm, Sat, evalTerm_subst]
  | bot => exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    simp only [freeFor, Bool.and_eq_true] at hf
    simp only [substForm, Sat, ih1 ρ hf.1, ih2 ρ hf.2]
  | all y φ ih =>
    simp only [freeFor] at hf
    simp only [substForm]
    by_cases hyx : y == x
    · simp only [hyx, ↓reduceIte, Sat]
      have hyx' : y = x := eq_of_beq hyx
      subst hyx'
      constructor <;> intro hall v
      · exact (sat_iff_of_agree φ (fun z _ => by by_cases hzy : z == y <;> simp [hzy])).mp (hall v)
      · exact (sat_iff_of_agree φ (fun z _ => by by_cases hzy : z == y <;> simp [hzy])).mpr (hall v)
    · rw [if_neg hyx] at hf
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hf
      rw [if_neg hyx]
      simp only [Sat]
      rcases hf with hnotfree | ⟨hyu, hf'⟩
      · -- x not free in φ
        have hsubst_id : ∀ (ψ : AForm), freeInForm x ψ = false → substForm x u ψ = ψ := by
          intro ψ hnf
          induction ψ with
          | eq t₁ t₂ =>
            simp only [freeInForm, Bool.or_eq_false_iff] at hnf
            have ht : ∀ t, freeInTerm x t = false → substTerm x u t = t := by
              intro t hnt
              induction t with
              | var n => simp only [freeInTerm] at hnt; simp [substTerm, hnt]
              | zero => rfl
              | succ t iht => simp [substTerm, iht hnt]
              | add t₁ t₂ iht1 iht2 =>
                simp only [freeInTerm, Bool.or_eq_false_iff] at hnt
                simp [substTerm, iht1 hnt.1, iht2 hnt.2]
              | mul t₁ t₂ iht1 iht2 =>
                simp only [freeInTerm, Bool.or_eq_false_iff] at hnt
                simp [substTerm, iht1 hnt.1, iht2 hnt.2]
            simp [substForm, ht t₁ hnf.1, ht t₂ hnf.2]
          | bot => rfl
          | imp a b iha ihb =>
            simp only [freeInForm, Bool.or_eq_false_iff] at hnf
            simp [substForm, iha hnf.1, ihb hnf.2]
          | all z a iha =>
            simp only [freeInForm] at hnf
            by_cases hzx : z == x
            · simp [substForm, hzx]
            · simp only [hzx] at hnf
              simp [substForm, hzx, iha hnf]
        rw [hsubst_id φ hnotfree]
        constructor <;> intro hall v
        · exact (sat_iff_of_agree φ (fun z hz => by
            by_cases hzy : z == y
            · simp [hzy]
            · have hzx : (z == x) = false := by
                cases h1 : (z == x)
                · rfl
                · have heq : z = x := eq_of_beq h1
                  subst heq; rw [hnotfree] at hz; cases hz
              simp [hzy, hzx])).mp (hall v)
        · exact (sat_iff_of_agree φ (fun z hz => by
            by_cases hzy : z == y
            · simp [hzy]
            · have hzx : (z == x) = false := by
                cases h1 : (z == x)
                · rfl
                · have heq : z = x := eq_of_beq h1
                  subst heq; rw [hnotfree] at hz; cases hz
              simp [hzy, hzx])).mpr (hall v)
      · -- y not free in u, and freeFor x u φ = true
        constructor <;> intro hall v
        · have h1 := (ih (fun n => if n == y then v else ρ n) hf').mp (hall v)
          have hu_eq : evalTerm (fun n => if n == y then v else ρ n) u = evalTerm ρ u :=
            evalTerm_eq_of_agree u (fun z hz => by
              have hzy : (z == y) = false := by
                cases h1 : (z == y)
                · rfl
                · have heq : z = y := eq_of_beq h1
                  subst heq; rw [hyu] at hz; cases hz
              simp [hzy])
          rw [hu_eq] at h1
          exact (sat_iff_of_agree φ (fun z _ => by
            by_cases hzy : z == y
            · have hzx : (z == x) = false := by
                have heq : z = y := eq_of_beq hzy
                subst heq; exact Bool.eq_false_iff.mpr (fun h => hyx h)
              simp [hzy, hzx]
            · by_cases hzx : z == x <;> simp [hzy, hzx])).mp h1
        · have h1 := hall v
          have hu_eq : evalTerm (fun n => if n == y then v else ρ n) u = evalTerm ρ u :=
            evalTerm_eq_of_agree u (fun z hz => by
              have hzy : (z == y) = false := by
                cases h1 : (z == y)
                · rfl
                · have heq : z = y := eq_of_beq h1
                  subst heq; rw [hyu] at hz; cases hz
              simp [hzy])
          apply (ih (fun n => if n == y then v else ρ n) hf').mpr
          rw [hu_eq]
          exact (sat_iff_of_agree φ (fun z _ => by
            by_cases hzy : z == y
            · have hzx : (z == x) = false := by
                have heq : z = y := eq_of_beq hzy
                subst heq; exact Bool.eq_false_iff.mpr (fun h => hyx h)
              simp [hzy, hzx]
            · by_cases hzx : z == x <;> simp [hzy, hzx])).mpr h1

theorem freeFor_zero (x : Nat) (φ : AForm) : freeFor x .zero φ = true := by
  induction φ with
  | eq _ _ => rfl
  | bot => rfl
  | imp φ ψ ih1 ih2 => simp [freeFor, ih1, ih2]
  | all y φ ih =>
    simp only [freeFor]
    by_cases hyx : y == x
    · simp [hyx]
    · simp [hyx, freeInTerm, ih]

theorem logic_sound {φ : AForm} (h : LogicAxiom φ) (ρ : Nat → Nat) : Sat ρ φ := by
  cases h with
  | propK _ _ => intro h1 _; exact h1
  | propS _ _ _ => intro h1 h2 h3; exact h1 h3 (h2 h3)
  | propDNE φ =>
    intro hnn
    exact Classical.byContradiction (fun hn => hnn hn)
  | allInst x u φ hf =>
    intro hall
    exact (sat_subst ρ x u φ hf).mpr (hall (evalTerm ρ u))
  | allDist x φ ψ =>
    intro h1 h2 v
    exact h1 v (h2 v)
  | allVac x φ hfree =>
    intro hφ v
    exact (sat_iff_of_agree φ (fun z hz => by
      have hzx : (z == x) = false := by
        cases h1 : (z == x)
        · rfl
        · have heq : z = x := eq_of_beq h1
          subst heq; rw [hfree] at hz; cases hz
      simp [hzx])).mp hφ
  | eqRefl _ => rfl
  | eqSymm _ _ => intro h; exact h.symm
  | eqTrans _ _ _ => intro h1 h2; exact h1.trans h2
  | eqSucc _ _ => intro h; simp only [Sat, evalTerm] at h ⊢; omega
  | eqAdd _ _ _ _ => intro h1 h2; simp only [Sat, evalTerm] at h1 h2 ⊢; omega
  | eqMul _ _ _ _ => intro h1 h2; simp only [Sat, evalTerm] at h1 h2 ⊢; rw [h1, h2]

theorem pa_sound {φ : AForm} (h : Provable isPAAx φ) (ρ : Nat → Nat) : Sat ρ φ := by
  induction h generalizing ρ with
  | ax hax =>
    rcases hax with hq | ⟨x, ψ, hf, rfl⟩
    · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro v h; simp [Sat, evalTerm] at h
      · intro v1 v2 h; simp [Sat, evalTerm] at h ⊢; omega
      · intro v hne hall
        cases v with
        | zero => exact hne rfl
        | succ k => exact hall k rfl
      · intro v; simp [Sat, evalTerm]
      · intro v1 v2; simp [Sat, evalTerm]; omega
      · intro v; simp [Sat, evalTerm]
      · intro v1 v2; simp [Sat, evalTerm, Nat.mul_succ]
    · intro h0 hstep v
      induction v with
      | zero =>
        exact (sat_subst ρ x .zero ψ (freeFor_zero x ψ)).mp h0
      | succ k ih =>
        have hs := hstep k ih
        have hsub := (sat_subst (fun n => if n == x then k else ρ n) x (.succ (.var x)) ψ hf).mp hs
        simp only [evalTerm, beq_self_eq_true, ↓reduceIte] at hsub
        exact (sat_iff_of_agree ψ (fun z _ => by by_cases hzx : z == x <;> simp [hzx])).mp hsub
  | logic hl => exact logic_sound hl ρ
  | mp _ _ ih1 ih2 => exact ih1 ρ (ih2 ρ)
  | gen _ ih => intro v; exact ih _

theorem pa_consistent : Consistent isPAAx := by
  intro hbot
  exact pa_sound hbot (fun _ => 0)

theorem pa_frag_consistent (n : Nat) : Consistent (isPAFragAx n) := by
  intro hbot
  exact pa_consistent ((pa_compact .bot).mpr ⟨n, hbot⟩)

/-! ## Section 5: Part 4 — Arithmetized Henkin–Lindenbaum Truth Lemma -/

def henkinTr {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) : AForm → AForm
  | .eq t₁ t₂ => D.H (.eq t₁ t₂)
  | .bot => .bot
  | .imp φ ψ => .imp (henkinTr D φ) (henkinTr D ψ)
  | .all x φ => .all x (.imp (D.dom x) (henkinTr D φ))

def henkinInterp {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) : Interp where
  dom := D.dom
  tr := henkinTr D
  tr_bot := rfl
  tr_imp _ _ := rfl
  tr_all _ _ := rfl

theorem henkin_truth {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) (φ : AForm) :
    Provable U (AForm.iff ((henkinInterp D).tr φ) (D.H φ)) := by
  induction φ with
  | eq t₁ t₂ => exact pIffRefl _
  | bot => exact pIffSymm D.H_bot
  | imp φ ψ ih1 ih2 =>
    exact pIffTrans (pIffImp ih1 ih2) (pIffSymm (D.H_imp φ ψ))
  | all x φ ih =>
    exact pIffTrans (pIffAll (pIffImp (pIffRefl _) ih)) (pIffSymm (D.H_all x φ))

theorem henkin_provable {U T : AForm → Prop} (D : DefinableHenkinCompletion U T)
    {φ : AForm} (h : Provable T φ) : Provable U (D.H φ) := by
  induction h with
  | ax hax => exact D.H_ax _ hax
  | logic hl => exact D.H_logic _ hl
  | mp _ _ ih1 ih2 =>
    exact .mp (.mp (pIffMp (D.H_imp _ _)) ih1) ih2
  | gen _ ih =>
    exact .mp (pIffMpr (D.H_all _ _)) (.gen (.mp (pK _ _) ih))

theorem part4 (U T : AForm → Prop) (D : DefinableHenkinCompletion U T) :
    ∃ I : Interp,
      Provable U (AForm.ex 0 (I.dom 0)) ∧
      (∀ φ, Provable U (AForm.iff (I.tr φ) (D.H φ))) ∧
      (∀ φ, Provable T φ → Provable U (I.tr φ)) := by
  refine ⟨henkinInterp D, D.dom_nonempty, henkin_truth D, fun φ hφ => ?_⟩
  exact .mp (pIffMpr (henkin_truth D φ)) (henkin_provable D hφ)

/-! ## Section 6: Part 5 — Affirmative Resolution & Non-Vacuity -/

def paSelfHenkin : DefinableHenkinCompletion isPAAx isPAAx where
  dom x := .eq (.var x) (.var x)
  dom_nonempty := (interp_refl isPAAx).choose_spec.1 |> fun _ => by
    apply pRun; apply pDeduct
    have hinst : Provable isPAAx (.imp (.all 0 (AForm.neg (.eq (.var 0) (.var 0))))
                                       (AForm.neg (.eq (.var 0) (.var 0)))) :=
      .logic (.allInst 0 (.var 0) (AForm.neg (.eq (.var 0) (.var 0))) rfl)
    exact .mp (.mp (.base hinst) (.hyp (List.mem_cons_self ..))) (.base (.logic (.eqRefl (.var 0))))
  H φ := φ
  H_ax _ h := .ax h
  H_logic _ h := .logic h
  H_bot := pIffRefl .bot
  H_imp _ _ := pIffRefl _
  H_all x φ := pIffAll (pIffSymm (pImpTrueIff (.logic (.eqRefl (.var x)))))

theorem part5 :
    (∀ U : AForm → Prop, (∀ φ, isPAAx φ → U φ) → InterpretableIn U isPAAx) ∧
    (∀ U : AForm → Prop, Nonempty (DefinableHenkinCompletion U isPAAx) → InterpretableIn U isPAAx) ∧
    Nonempty (DefinableHenkinCompletion isPAAx isPAAx) ∧
    InterpretableIn isPAAx isQAx ∧
    (∃ Γ : List AForm, GentzenDeriv (ordTower 2) Γ ∧ SeqValid Γ) := by
  refine ⟨?_, ?_, ⟨paSelfHenkin⟩, ?_, ?_⟩
  · intro U hU
    rcases interp_refl isPAAx with ⟨I, hdom, htr⟩
    exact ⟨I, pMono hU hdom, fun φ hφ => pMono hU (htr φ hφ)⟩
  · intro U ⟨D⟩
    rcases part4 U isPAAx D with ⟨I, hdom, _, htr⟩
    exact ⟨I, hdom, htr⟩
  · rcases interp_refl isPAAx with ⟨I, hdom, htr⟩
    exact ⟨I, hdom, fun φ hφ => htr φ (pMono (fun _ hq => Or.inl hq) hφ)⟩
  · refine ⟨[.eq .zero .zero], ?_, fun _ => ⟨.eq .zero .zero, List.mem_cons_self .., rfl⟩⟩
    exact .init (fun _ => ⟨.eq .zero .zero, List.mem_cons_self .., rfl⟩)

end Mo463310Proof

theorem OMA.solution : type_of% @OMA.S_mo_463310.main :=
  ⟨⟨Mo463310Proof.interp_refl, Mo463310Proof.interp_trans, Mo463310Proof.interp_consistent⟩,
   ⟨fun α => Mo463310Proof.cnfLt_irrefl α.val,
    fun _ _ _ h1 h2 => Mo463310Proof.cnfLt_trans h1 h2,
    Mo463310Proof.ordTower_lt,
    Mo463310Proof.ordLt_wf⟩,
   ⟨Mo463310Proof.gentzen_sound,
    Mo463310Proof.gentzen_no_empty,
    Mo463310Proof.pa_compact,
    Mo463310Proof.pa_frag_consistent,
    Mo463310Proof.pa_consistent⟩,
   Mo463310Proof.part4,
   Mo463310Proof.part5⟩

