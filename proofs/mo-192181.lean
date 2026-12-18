import OMAStatements.S_mo_192181

namespace OMA.S_mo_192181

/-! ## Section 1: Propositional Hilbert Calculus Helpers for any `ProvTheory` -/

private lemma tId (T : ProvTheory) (φ : T.Form) : T.Thm (T.imp φ φ) :=
  T.mp _ _ (T.mp _ _ (T.axS φ (T.imp φ φ) φ) (T.axK φ (T.imp φ φ))) (T.axK φ φ)

private lemma tSyll (T : ProvTheory) (φ ψ χ : T.Form) :
    T.Thm (T.imp (T.imp ψ χ) (T.imp (T.imp φ ψ) (T.imp φ χ))) :=
  T.mp _ _ (T.mp _ _ (T.axS (T.imp ψ χ) (T.imp φ (T.imp ψ χ)) (T.imp (T.imp φ ψ) (T.imp φ χ)))
    (T.mp _ _ (T.axK _ _) (T.axS φ ψ χ))) (T.axK (T.imp ψ χ) φ)

private lemma tComp (T : ProvTheory) {φ ψ χ : T.Form}
    (h1 : T.Thm (T.imp φ ψ)) (h2 : T.Thm (T.imp ψ χ)) : T.Thm (T.imp φ χ) :=
  T.mp _ _ (T.mp _ _ (tSyll T φ ψ χ) h2) h1

private lemma tFlip (T : ProvTheory) {φ ψ χ : T.Form}
    (h : T.Thm (T.imp φ (T.imp ψ χ))) : T.Thm (T.imp ψ (T.imp φ χ)) :=
  tComp T (T.axK ψ φ) (T.mp _ _ (T.axS φ ψ χ) h)

private lemma tContract (T : ProvTheory) {φ ψ : T.Form}
    (h : T.Thm (T.imp φ (T.imp φ ψ))) : T.Thm (T.imp φ ψ) :=
  T.mp _ _ (T.mp _ _ (T.axS φ φ ψ) h) (tId T φ)

private lemma tExFalso (T : ProvTheory) (φ : T.Form) : T.Thm (T.imp T.bot φ) :=
  tComp T (T.axK T.bot (tNeg T φ)) (T.axDN φ)

private lemma tContra (T : ProvTheory) {φ ψ : T.Form}
    (h : T.Thm (T.imp φ ψ)) : T.Thm (T.imp (tNeg T ψ) (tNeg T φ)) :=
  tFlip T (tComp T h (tFlip T (tId T (tNeg T ψ))))

private lemma tDNI (T : ProvTheory) (φ : T.Form) : T.Thm (T.imp φ (tNeg T (tNeg T φ))) :=
  tFlip T (tId T (tNeg T φ))

private lemma tAndElimL (T : ProvTheory) (φ ψ : T.Form) : T.Thm (T.imp (tAnd T φ ψ) φ) := by
  have h2 : T.Thm (T.imp (tNeg T φ) (T.imp φ (tNeg T ψ))) :=
    T.mp _ _ (tSyll T φ T.bot (tNeg T ψ)) (tExFalso T (tNeg T ψ))
  exact tComp T (tContra T h2) (T.axDN φ)

private lemma tAndElimR (T : ProvTheory) (φ ψ : T.Form) : T.Thm (T.imp (tAnd T φ ψ) ψ) := by
  have h1 : T.Thm (T.imp (tNeg T ψ) (T.imp φ (tNeg T ψ))) := T.axK (tNeg T ψ) φ
  exact tComp T (tContra T h1) (T.axDN ψ)

private lemma tAndIntro (T : ProvTheory) (φ ψ : T.Form) :
    T.Thm (T.imp φ (T.imp ψ (tAnd T φ ψ))) := by
  -- Want φ → ψ → ((φ → ¬ψ) → ⊥)
  -- First: (φ → ¬ψ) → φ → ψ → ⊥ (flip of id on φ → ψ → ⊥)
  have h1 : T.Thm (T.imp φ (T.imp (T.imp φ (tNeg T ψ)) (tNeg T ψ))) :=
    tFlip T (tId T (T.imp φ (tNeg T ψ)))
  -- For each fixed φ, (T.imp φ (tNeg T ψ)) → (ψ → ⊥) is h1 applied to φ
  -- Using axS: φ → ((φ → ¬ψ) → ¬ψ) → (ψ → ((φ → ¬ψ) → ⊥))
  have h2 : T.Thm (T.imp (T.imp (T.imp φ (tNeg T ψ)) (tNeg T ψ)) (T.imp ψ (tAnd T φ ψ))) := by
    -- Flip of (A → ψ → ⊥) → ψ → A → ⊥!
    -- For any A, B, C: (A → B → C) → B → A → C:
    -- Let's prove tFlipImp: (A → B → C) → B → A → C
    have hflip : ∀ A B C : T.Form, T.Thm (T.imp (T.imp A (T.imp B C)) (T.imp B (T.imp A C))) := by
      intro A B C
      have ha : T.Thm (T.imp (T.imp A (T.imp B C)) (T.imp (T.imp A B) (T.imp A C))) := T.axS A B C
      have hb : T.Thm (T.imp B (T.imp A B)) := T.axK B A
      have hc : T.Thm (T.imp (T.imp (T.imp A B) (T.imp A C)) (T.imp B (T.imp A C))) :=
        tFlip T (tComp T hb (tFlip T (tId T (T.imp (T.imp A B) (T.imp A C)))))
      exact tComp T ha hc
    exact hflip (T.imp φ (tNeg T ψ)) ψ T.bot
  exact tComp T h1 h2

private lemma tIffElimL (T : ProvTheory) {φ ψ : T.Form}
    (h : T.Thm (tIff T φ ψ)) : T.Thm (T.imp φ ψ) :=
  T.mp _ _ (tAndElimL T (T.imp φ ψ) (T.imp ψ φ)) h

private lemma tIffElimR (T : ProvTheory) {φ ψ : T.Form}
    (h : T.Thm (tIff T φ ψ)) : T.Thm (T.imp ψ φ) :=
  T.mp _ _ (tAndElimR T (T.imp φ ψ) (T.imp ψ φ)) h

private lemma tIffIntro (T : ProvTheory) {φ ψ : T.Form}
    (h1 : T.Thm (T.imp φ ψ)) (h2 : T.Thm (T.imp ψ φ)) : T.Thm (tIff T φ ψ) :=
  T.mp _ _ (T.mp _ _ (tAndIntro T (T.imp φ ψ) (T.imp ψ φ)) h1) h2

private lemma tNotAndNot (T : ProvTheory) (φ : T.Form) :
    T.Thm (tNeg T (tAnd T φ (tNeg T φ))) := by
  -- tNeg (tAnd φ (tNeg φ)) = ((φ → ¬¬φ) → ⊥) → ⊥
  exact T.mp _ _ (tDNI T (T.imp φ (tNeg T (tNeg T φ)))) (tDNI T φ)

/-! ## Section 2: Löb's Theorem, G2, and Diagnosis -/

private theorem lob_thm (T : ProvTheory) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) (ψ : T.Form) (h : T.Thm (T.imp (T.Box ψ) ψ)) : T.Thm ψ := by
  obtain ⟨δ, hδ⟩ := hd ψ
  have hL : T.Thm (T.imp δ (T.imp (T.Box δ) ψ)) := tIffElimL T hδ
  have hR : T.Thm (T.imp (T.imp (T.Box δ) ψ) δ) := tIffElimR T hδ
  have hb1 : T.Thm (T.imp (T.Box δ) (T.Box (T.imp (T.Box δ) ψ))) :=
    T.mp _ _ (h2 δ (T.imp (T.Box δ) ψ)) (h1 _ hL)
  have hb2 : T.Thm (T.imp (T.Box δ) (T.imp (T.Box (T.Box δ)) (T.Box ψ))) :=
    tComp T hb1 (h2 (T.Box δ) ψ)
  have hb3 : T.Thm (T.imp (T.Box δ) (T.Box ψ)) :=
    T.mp _ _ (T.mp _ _ (T.axS (T.Box δ) (T.Box (T.Box δ)) (T.Box ψ)) hb2) (h3 δ)
  have hb4 : T.Thm (T.imp (T.Box δ) ψ) := tComp T hb3 h
  have hδ_thm : T.Thm δ := T.mp _ _ hR hb4
  exact T.mp _ _ hb4 (h1 δ hδ_thm)

private theorem g2_thm (T : ProvTheory) (hcon : Consistent T)
    (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T) (hd : HasNegBoxDiag T) :
    ¬ T.Thm (tNeg T (T.Box T.bot)) :=
  fun h => hcon (lob_thm T h1 h2 h3 hd T.bot h)

private theorem diagnosis_thm (T : ProvTheory) (hcon : Consistent T)
    (hprov : T.Thm (tNeg T (T.Box T.bot))) :
    ¬ HBL1 T ∨ ¬ HBL2 T ∨ ¬ HBL3 T ∨ ¬ HasNegBoxDiag T := by
  by_cases h1 : HBL1 T
  · by_cases h2 : HBL2 T
    · by_cases h3 : HBL3 T
      · right; right; right
        intro hd; exact g2_thm T hcon h1 h2 h3 hd hprov
      · right; right; left; exact h3
    · right; left; exact h2
  · left; exact h1

/-! ## Section 3: Gödel–Löb Provability Logic (GL) -/

private def glTheory : ProvTheory where
  Form := ModalForm
  bot := .bot
  imp := .imp
  Box := .box
  Thm := GLProof
  axK := GLProof.axK
  axS := GLProof.axS
  axDN := GLProof.axDN
  mp := fun _ _ => GLProof.mp

private lemma gl_HBL3 (φ : ModalForm) : GLProof (.imp (.box φ) (.box (.box φ))) := by
  let ψ := mAnd φ (.box φ)
  have h1 : GLProof (.imp φ (.imp (.box φ) ψ)) := tAndIntro glTheory φ (.box φ)
  have h2 : GLProof (.imp (.box φ) (.box (.imp (.box φ) ψ))) :=
    GLProof.mp (GLProof.axDist φ (.imp (.box φ) ψ)) (GLProof.nec h1)
  have h3 : GLProof (.imp (.box ψ) (.box φ)) :=
    GLProof.mp (GLProof.axDist ψ φ) (GLProof.nec (tAndElimL glTheory φ (.box φ)))
  have h4 : GLProof (.imp (.imp (.box φ) ψ) (.imp (.box ψ) ψ)) :=
    tFlip glTheory (tComp glTheory h3 (tFlip glTheory (tId glTheory (.imp (.box φ) ψ))))
  have h5 : GLProof (.imp (.box (.imp (.box φ) ψ)) (.box (.imp (.box ψ) ψ))) :=
    GLProof.mp (GLProof.axDist _ _) (GLProof.nec h4)
  have h6 : GLProof (.imp (.box φ) (.box ψ)) :=
    tComp glTheory (tComp glTheory h2 h5) (GLProof.axLob ψ)
  have h7 : GLProof (.imp (.box ψ) (.box (.box φ))) :=
    GLProof.mp (GLProof.axDist ψ (.box φ)) (GLProof.nec (tAndElimR glTheory φ (.box φ)))
  exact tComp glTheory h6 h7

private lemma gl_fixed_point : GLProof (mIff mCon (mNeg (.box mCon))) := by
  have h1 : GLProof (.imp (.box mCon) (.box .bot)) := GLProof.axLob .bot
  have hL : GLProof (.imp mCon (mNeg (.box mCon))) := tContra glTheory h1
  have h2 : GLProof (.imp (.box .bot) (.box mCon)) :=
    GLProof.mp (GLProof.axDist .bot mCon) (GLProof.nec (tExFalso glTheory mCon))
  have hR : GLProof (.imp (mNeg (.box mCon)) mCon) := tContra glTheory h2
  exact tIffIntro glTheory hL hR

private lemma gl_sound (F : KripkeFrame) (hF : IsGLFrame F) (φ : ModalForm) (h : GLProof φ) :
    ValidInFrame F φ := by
  induction h with
  | axK φ ψ => intro V w hφ _; exact hφ
  | axS φ ψ χ => intro V w h1 h2 hφ; exact h1 hφ (h2 hφ)
  | axDN φ =>
    intro V w hnn
    by_cases hφ : Forces F V w φ
    · exact hφ
    · exact False.elim (hnn hφ)
  | axDist φ ψ => intro V w h1 h2 u hwu; exact h1 u hwu (h2 u hwu)
  | axLob φ =>
    intro V w hbox u hwu
    have hind : ∀ x, F.Rel w x → Forces F V x φ := by
      intro x
      refine WellFounded.induction (C := fun x => F.Rel w x → Forces F V x φ) hF.2 x ?_
      intro y ihy hwy
      exact hbox y hwy (fun z hyz => ihy z hyz (hF.1 w y z hwy hyz))
    exact hind u hwu
  | mp _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
  | nec _ ih => intro V w u _; exact ih V u

private lemma gl_indep : ¬ GLProof .bot ∧ ¬ GLProof mCon ∧ ¬ GLProof (.box .bot) := by
  let F1 : KripkeFrame := ⟨Unit, fun _ _ => False⟩
  have hF1 : IsGLFrame F1 := ⟨fun _ _ _ h _ => False.elim h, ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩⟩
  let F2 : KripkeFrame := ⟨Bool, fun x y => x = false ∧ y = true⟩
  have hF2 : IsGLFrame F2 := by
    refine ⟨fun x y z h1 h2 => False.elim (by have := h1.2.symm.trans h2.1; cases this), ⟨fun x => ?_⟩⟩
    cases x
    · exact Acc.intro false (fun y hy => Acc.intro y (fun z hz => False.elim (by have := hy.2.symm.trans hz.1; cases this)))
    · exact Acc.intro true (fun y hy => False.elim (by cases hy.1))
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact gl_sound F1 hF1 .bot h (fun _ _ => False) ()
  · intro h
    have hcon := gl_sound F1 hF1 mCon h (fun _ _ => False) ()
    exact hcon (fun _ hrel => False.elim hrel)
  · intro h
    have hbox := gl_sound F2 hF2 (.box .bot) h (fun _ _ => False) false
    exact hbox true ⟨rfl, rfl⟩

/-! ## Section 4: Guarded Provability Theory -/

private theorem guarded_thm (T : ProvTheory) (hcon : Consistent T)
    (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T) (hd : HasNegBoxDiag T) :
    T.Thm (tNeg (guardedTheory T) ((guardedTheory T).Box (guardedTheory T).bot)) ∧
    HBL2 (guardedTheory T) ∧ ¬ HBL1 (guardedTheory T) := by
  refine ⟨tNotAndNot T (T.Box T.bot), ?_, ?_⟩
  · intro φ ψ
    -- Want: (□(φ→ψ) ∧ ¬□⊥) → (□φ ∧ ¬□⊥) → (□ψ ∧ ¬□⊥)
    let C := tNeg T (T.Box T.bot)
    let A := tAnd T (T.Box (T.imp φ ψ)) C
    let B := tAnd T (T.Box φ) C
    have hA1 : T.Thm (T.imp A (T.Box (T.imp φ ψ))) := tAndElimL T _ _
    have hB1 : T.Thm (T.imp B (T.Box φ)) := tAndElimL T _ _
    have hB2 : T.Thm (T.imp B C) := tAndElimR T _ _
    have hstep1 : T.Thm (T.imp A (T.imp (T.Box φ) (T.Box ψ))) := tComp T hA1 (h2 φ ψ)
    have hstep2 : T.Thm (T.imp A (T.imp B (T.Box ψ))) :=
      tFlip T (tComp T hB1 (tFlip T hstep1))
    have hcomb : T.Thm (T.imp (T.imp B (T.Box ψ)) (T.imp B (tAnd T (T.Box ψ) C))) := by
      have hi1 : T.Thm (T.imp (T.Box ψ) (T.imp C (tAnd T (T.Box ψ) C))) := tAndIntro T (T.Box ψ) C
      have hi2 : T.Thm (T.imp (T.imp B (T.Box ψ)) (T.imp B (T.imp C (tAnd T (T.Box ψ) C)))) :=
        T.mp _ _ (tSyll T B (T.Box ψ) (T.imp C (tAnd T (T.Box ψ) C))) hi1
      have hi3 : T.Thm (T.imp (T.imp B (T.imp C (tAnd T (T.Box ψ) C))) (T.imp B (tAnd T (T.Box ψ) C))) :=
        T.mp _ _ (tFlip T (T.axS B C (tAnd T (T.Box ψ) C))) hB2
      exact tComp T hi2 hi3
    exact tComp T hstep2 hcomb
  · intro h1g
    have hid : T.Thm (T.imp T.bot T.bot) := tId T T.bot
    have hbox : T.Thm (tAnd T (T.Box (T.imp T.bot T.bot)) (tNeg T (T.Box T.bot))) := h1g _ hid
    have hconT : T.Thm (tNeg T (T.Box T.bot)) := T.mp _ _ (tAndElimR T _ _) hbox
    exact g2_thm T hcon h1 h2 h3 hd hconT

/-! ## Section 5: Four Sharpness Models -/

private def boolTheory (boxFn : Bool → Bool) : ProvTheory where
  Form := Bool
  bot := false
  imp a b := (!a) || b
  Box := boxFn
  Thm a := a = true
  axK a b := by cases a <;> cases b <;> rfl
  axS a b c := by cases a <;> cases b <;> cases c <;> rfl
  axDN a := by cases a <;> rfl
  mp a b h1 h2 := by cases a <;> cases b <;> simp_all

private theorem sharp_no_HBL1 :
    ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧ HBL2 T ∧ ¬ HBL1 T := by
  refine ⟨boolTheory (fun _ => false), ?_, rfl, ?_, ?_⟩
  · intro h; cases h
  · intro a b; rfl
  · intro h; have := h true rfl; cases this

private def pairBoolTheory : ProvTheory where
  Form := Bool × Bool
  bot := (false, false)
  imp a b := ((!a.1) || b.1, (!a.2) || b.2)
  Box a := (a.1 || a.2, a.1 || a.2)
  Thm a := a = (true, true)
  axK a b := by cases a; cases b; rename_i a1 a2 b1 b2; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  axS a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  axDN a := by rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mp a b h1 h2 := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all

private theorem sharp_no_HBL2 :
    ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
      HBL1 T ∧ HBL3 T ∧ ¬ HBL2 T := by
  refine ⟨pairBoolTheory, ?_, rfl, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro a ha; subst ha; rfl
  · intro a; rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  · intro h
    have hbad := h (true, false) (false, false)
    cases hbad

private def flipFrameTheory : ProvTheory where
  Form := Bool → Bool
  bot := fun _ => false
  imp f g := fun w => (!f w) || g w
  Box f := fun w => f (!w)
  Thm f := ∀ w, f w = true
  axK f g w := by dsimp only; cases f w <;> cases g w <;> rfl
  axS f g h w := by dsimp only; cases f w <;> cases g w <;> cases h w <;> rfl
  axDN f w := by dsimp only; cases f w <;> rfl
  mp f g h1 h2 w := by
    have hw1 := h1 w; have hw2 := h2 w
    dsimp only at hw1
    cases hf : f w <;> cases hg : g w <;> simp_all

private theorem sharp_no_HBL3 :
    ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
      HBL1 T ∧ HBL2 T ∧ ¬ HBL3 T := by
  refine ⟨flipFrameTheory, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h false; cases this
  · intro w; rfl
  · intro f hf w; exact hf (!w)
  · intro f g w; dsimp only [flipFrameTheory]; cases f (!w) <;> cases g (!w) <;> rfl
  · intro h
    have hbad := h (fun w => w) false
    cases hbad

private theorem sharp_no_Diag :
    ∃ T : ProvTheory, Consistent T ∧ T.Thm (tNeg T (T.Box T.bot)) ∧
      HBL1 T ∧ HBL2 T ∧ HBL3 T ∧ ¬ HasNegBoxDiag T := by
  refine ⟨boolTheory id, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro a ha; exact ha
  · intro a b; cases a <;> cases b <;> rfl
  · intro a; cases a <;> rfl
  · intro hd
    obtain ⟨δ, hδ⟩ := hd false
    cases δ <;> cases hδ

end OMA.S_mo_192181

theorem OMA.solution : type_of% @OMA.S_mo_192181.main :=
  ⟨OMA.S_mo_192181.lob_thm,
   OMA.S_mo_192181.g2_thm,
   OMA.S_mo_192181.diagnosis_thm,
   OMA.S_mo_192181.gl_HBL3,
   OMA.S_mo_192181.gl_fixed_point,
   OMA.S_mo_192181.gl_sound,
   OMA.S_mo_192181.gl_indep,
   OMA.S_mo_192181.guarded_thm,
   OMA.S_mo_192181.sharp_no_HBL1,
   OMA.S_mo_192181.sharp_no_HBL2,
   OMA.S_mo_192181.sharp_no_HBL3,
   OMA.S_mo_192181.sharp_no_Diag⟩
