import OMAStatements.S_mo_431655

namespace OMA.S_mo_431655

/-! ## Part 1: Exact Absoluteness Bridge -/

private theorem envInStage_extend {H : CumHierarchy} {β : H.Idx} {ρ : Nat → H.Univ} {a : H.Univ}
    (hρ : EnvInStage H β ρ) (ha : H.stage β a) : EnvInStage H β (extendEnv ρ a) := by
  intro k
  cases k with
  | zero => exact ha
  | succ k => exact hρ k

private theorem delta0_abs (H : CumHierarchy) (β : H.Idx) (φ : SetForm) (hφ : IsDelta0 φ) :
    ∀ ρ : Nat → H.Univ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ) := by
  induction φ with
  | eq i j => intro ρ _; exact Iff.rfl
  | mem i j => intro ρ _; exact Iff.rfl
  | bot => intro ρ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ hρ
    rcases hφ with ⟨h1, h2⟩
    simp only [SatStage, SatFull]
    rw [ih1 h1 ρ hρ, ih2 h2 ρ hρ]
  | bAll k φ ih =>
    intro ρ hρ
    simp only [SatStage, SatFull]
    constructor
    · intro h x hxm
      have hx : H.stage β x := H.trans_stage β x (ρ k) hxm (hρ k)
      exact (ih hφ (extendEnv ρ x) (envInStage_extend hρ hx)).mp (h x hx hxm)
    · intro h x hx hxm
      exact (ih hφ (extendEnv ρ x) (envInStage_extend hρ hx)).mpr (h x hxm)
  | bEx k φ ih =>
    intro ρ hρ
    simp only [SatStage, SatFull]
    constructor
    · rintro ⟨x, hx, hxm, hsat⟩
      exact ⟨x, hxm, (ih hφ (extendEnv ρ x) (envInStage_extend hρ hx)).mp hsat⟩
    · rintro ⟨x, hxm, hsat⟩
      have hx : H.stage β x := H.trans_stage β x (ρ k) hxm (hρ k)
      exact ⟨x, hx, hxm, (ih hφ (extendEnv ρ x) (envInStage_extend hρ hx)).mpr hsat⟩
  | all _ => exact False.elim hφ
  | ex _ => exact False.elim hφ

private theorem sigma0_pi0_abs (H : CumHierarchy) (β : H.Idx) :
    (∀ (n : Nat) (φ : SetForm), IsSigma n φ → n = 0 →
      ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ)) ∧
    (∀ (n : Nat) (φ : SetForm), IsPi n φ → n = 0 →
      ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ)) := by
  have hmut :
      (∀ (n : Nat) (φ : SetForm), IsSigma n φ → n = 0 →
        ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ)) ∧
      (∀ (n : Nat) (φ : SetForm), IsPi n φ → n = 0 →
        ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ)) := by
    refine ⟨?_, ?_⟩
    · intro n φ hφ
      exact @IsSigma.rec
        (motive_1 := fun n φ _ => n = 0 → ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ))
        (motive_2 := fun n φ _ => n = 0 → ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ))
        (fun hδ _ ρ hρ => delta0_abs H β _ hδ ρ hρ)
        (fun _ _ h0 => by omega)
        (fun _ _ ih1 ih2 h0 ρ hρ => by
          simp only [SatStage, SatFull]; rw [ih1 h0 ρ hρ, ih2 h0 ρ hρ])
        (fun _ _ h0 => by omega)
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · intro h x hxm
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact (ih h0 _ (envInStage_extend hρ hx)).mp (h x hx hxm)
          · intro h x hx hxm
            exact (ih h0 _ (envInStage_extend hρ hx)).mpr (h x hxm))
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · rintro ⟨x, hx, hxm, hs⟩
            exact ⟨x, hxm, (ih h0 _ (envInStage_extend hρ hx)).mp hs⟩
          · rintro ⟨x, hxm, hs⟩
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact ⟨x, hx, hxm, (ih h0 _ (envInStage_extend hρ hx)).mpr hs⟩)
        (fun hδ _ ρ hρ => delta0_abs H β _ hδ ρ hρ)
        (fun _ _ h0 => by omega)
        (fun _ _ ih1 ih2 h0 ρ hρ => by
          simp only [SatStage, SatFull]; rw [ih1 h0 ρ hρ, ih2 h0 ρ hρ])
        (fun _ _ h0 => by omega)
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · intro h x hxm
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact (ih h0 _ (envInStage_extend hρ hx)).mp (h x hx hxm)
          · intro h x hx hxm
            exact (ih h0 _ (envInStage_extend hρ hx)).mpr (h x hxm))
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · rintro ⟨x, hx, hxm, hs⟩
            exact ⟨x, hxm, (ih h0 _ (envInStage_extend hρ hx)).mp hs⟩
          · rintro ⟨x, hxm, hs⟩
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact ⟨x, hx, hxm, (ih h0 _ (envInStage_extend hρ hx)).mpr hs⟩)
        n φ hφ
    · intro n φ hφ
      exact @IsPi.rec
        (motive_1 := fun n φ _ => n = 0 → ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ))
        (motive_2 := fun n φ _ => n = 0 → ∀ ρ, EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ))
        (fun hδ _ ρ hρ => delta0_abs H β _ hδ ρ hρ)
        (fun _ _ h0 => by omega)
        (fun _ _ ih1 ih2 h0 ρ hρ => by
          simp only [SatStage, SatFull]; rw [ih1 h0 ρ hρ, ih2 h0 ρ hρ])
        (fun _ _ h0 => by omega)
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · intro h x hxm
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact (ih h0 _ (envInStage_extend hρ hx)).mp (h x hx hxm)
          · intro h x hx hxm
            exact (ih h0 _ (envInStage_extend hρ hx)).mpr (h x hxm))
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · rintro ⟨x, hx, hxm, hs⟩
            exact ⟨x, hxm, (ih h0 _ (envInStage_extend hρ hx)).mp hs⟩
          · rintro ⟨x, hxm, hs⟩
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact ⟨x, hx, hxm, (ih h0 _ (envInStage_extend hρ hx)).mpr hs⟩)
        (fun hδ _ ρ hρ => delta0_abs H β _ hδ ρ hρ)
        (fun _ _ h0 => by omega)
        (fun _ _ ih1 ih2 h0 ρ hρ => by
          simp only [SatStage, SatFull]; rw [ih1 h0 ρ hρ, ih2 h0 ρ hρ])
        (fun _ _ h0 => by omega)
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · intro h x hxm
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact (ih h0 _ (envInStage_extend hρ hx)).mp (h x hx hxm)
          · intro h x hx hxm
            exact (ih h0 _ (envInStage_extend hρ hx)).mpr (h x hxm))
        (fun _ ih h0 ρ hρ => by
          simp only [SatStage, SatFull]
          constructor
          · rintro ⟨x, hx, hxm, hs⟩
            exact ⟨x, hxm, (ih h0 _ (envInStage_extend hρ hx)).mp hs⟩
          · rintro ⟨x, hxm, hs⟩
            have hx := H.trans_stage β x _ hxm (hρ _)
            exact ⟨x, hx, hxm, (ih h0 _ (envInStage_extend hρ hx)).mpr hs⟩)
        n φ hφ
  exact hmut

private theorem sigmaElem0 (H : CumHierarchy) (β : H.Idx) : SigmaElemStage 0 H β :=
  fun φ ρ hφ hρ => (sigma0_pi0_abs H β).1 0 φ hφ rfl ρ hρ

private theorem piElem_of_sigmaElem {n : Nat} {H : CumHierarchy} {β : H.Idx}
    (hElem : SigmaElemStage n H β) :
    ∀ (φ : SetForm) (ρ : Nat → H.Univ),
      IsPi n φ → EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ) := by
  intro φ ρ hφ hρ
  have hneg : IsSigma n (.imp φ .bot) := IsSigma.imp hφ (IsSigma.of_delta0 trivial)
  have hiff := hElem (.imp φ .bot) ρ hneg hρ
  simp only [SatStage, SatFull] at hiff
  constructor
  · intro hs
    exact Classical.byContradiction fun hnf => hiff.mpr hnf hs
  · intro hf
    exact Classical.byContradiction fun hns => hiff.mp hns hf

private theorem sigmaElem_up_down {n : Nat} {H : CumHierarchy} {β : H.Idx}
    (hElem : SigmaElemStage n H β) :
    (∀ φ ρ, IsSigma (n + 1) φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
    (∀ φ ρ, IsPi (n + 1) φ → EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ) := by
  have hPiElem := piElem_of_sigmaElem hElem
  refine ⟨?_, ?_⟩
  · intro φ ρ hφ
    revert ρ
    exact @IsSigma.rec
      (motive_1 := fun k φ _ => k = n + 1 → ∀ ρ, EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ)
      (motive_2 := fun k φ _ => k = n + 1 → ∀ ρ, EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)
      (fun hδ _ ρ hρ hs => (delta0_abs H β _ hδ ρ hρ).mp hs)
      (fun hpi _ hEq ρ hρ hs => by
        have hkn : _ = n := Nat.succ.inj hEq
        subst hkn
        exact (hPiElem _ ρ hpi hρ).mp hs)
      (fun _ _ ih1 ih2 hEq ρ hρ hs hf => ih2 hEq ρ hρ (hs (ih1 hEq ρ hρ hf)))
      (fun _ ih hEq ρ hρ hs => by
        rcases hs with ⟨x, hx, hsat⟩
        exact ⟨x, ih hEq (extendEnv ρ x) (envInStage_extend hρ hx) hsat⟩)
      (fun _ ih hEq ρ hρ hs x hxm => by
        have hx := H.trans_stage β x _ hxm (hρ _)
        exact ih hEq _ (envInStage_extend hρ hx) (hs x hx hxm))
      (fun _ ih hEq ρ hρ hs => by
        rcases hs with ⟨x, hx, hxm, hsat⟩
        exact ⟨x, hxm, ih hEq _ (envInStage_extend hρ hx) hsat⟩)
      (fun hδ _ ρ hρ hf => (delta0_abs H β _ hδ ρ hρ).mpr hf)
      (fun hsig _ hEq ρ hρ hf => by
        have hkn : _ = n := Nat.succ.inj hEq
        subst hkn
        exact (hElem _ ρ hsig hρ).mpr hf)
      (fun _ _ ih1 ih2 hEq ρ hρ hf hs => ih2 hEq ρ hρ (hf (ih1 hEq ρ hρ hs)))
      (fun _ ih hEq ρ hρ hf x hx =>
        ih hEq (extendEnv ρ x) (envInStage_extend hρ hx) (hf x))
      (fun _ ih hEq ρ hρ hf x hx hxm =>
        ih hEq _ (envInStage_extend hρ hx) (hf x hxm))
      (fun _ ih hEq ρ hρ hf => by
        rcases hf with ⟨x, hxm, hsat⟩
        have hx := H.trans_stage β x _ hxm (hρ _)
        exact ⟨x, hx, hxm, ih hEq _ (envInStage_extend hρ hx) hsat⟩)
      (n + 1) φ hφ rfl
  · intro φ ρ hφ
    revert ρ
    exact @IsPi.rec
      (motive_1 := fun k φ _ => k = n + 1 → ∀ ρ, EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ)
      (motive_2 := fun k φ _ => k = n + 1 → ∀ ρ, EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)
      (fun hδ _ ρ hρ hs => (delta0_abs H β _ hδ ρ hρ).mp hs)
      (fun hpi _ hEq ρ hρ hs => by
        have hkn : _ = n := Nat.succ.inj hEq
        subst hkn
        exact (hPiElem _ ρ hpi hρ).mp hs)
      (fun _ _ ih1 ih2 hEq ρ hρ hs hf => ih2 hEq ρ hρ (hs (ih1 hEq ρ hρ hf)))
      (fun _ ih hEq ρ hρ hs => by
        rcases hs with ⟨x, hx, hsat⟩
        exact ⟨x, ih hEq (extendEnv ρ x) (envInStage_extend hρ hx) hsat⟩)
      (fun _ ih hEq ρ hρ hs x hxm => by
        have hx := H.trans_stage β x _ hxm (hρ _)
        exact ih hEq _ (envInStage_extend hρ hx) (hs x hx hxm))
      (fun _ ih hEq ρ hρ hs => by
        rcases hs with ⟨x, hx, hxm, hsat⟩
        exact ⟨x, hxm, ih hEq _ (envInStage_extend hρ hx) hsat⟩)
      (fun hδ _ ρ hρ hf => (delta0_abs H β _ hδ ρ hρ).mpr hf)
      (fun hsig _ hEq ρ hρ hf => by
        have hkn : _ = n := Nat.succ.inj hEq
        subst hkn
        exact (hElem _ ρ hsig hρ).mpr hf)
      (fun _ _ ih1 ih2 hEq ρ hρ hf hs => ih2 hEq ρ hρ (hf (ih1 hEq ρ hρ hs)))
      (fun _ ih hEq ρ hρ hf x hx =>
        ih hEq (extendEnv ρ x) (envInStage_extend hρ hx) (hf x))
      (fun _ ih hEq ρ hρ hf x hx hxm =>
        ih hEq _ (envInStage_extend hρ hx) (hf x hxm))
      (fun _ ih hEq ρ hρ hf => by
        rcases hf with ⟨x, hxm, hsat⟩
        have hx := H.trans_stage β x _ hxm (hρ _)
        exact ⟨x, hx, hxm, ih hEq _ (envInStage_extend hρ hx) hsat⟩)
      (n + 1) φ hφ rfl

private theorem sigmaElem1_iff_pi1_up (H : CumHierarchy) (β : H.Idx) :
    SigmaElemStage 1 H β ↔
    ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ := by
  constructor
  · intro h1 φ ρ hφ hρ hs
    exact (piElem_of_sigmaElem h1 φ ρ hφ hρ).mp hs
  · intro hpi φ ρ hφ hρ
    constructor
    · exact (sigmaElem_up_down (sigmaElem0 H β)).1 φ ρ hφ hρ
    · intro hf
      have hneg : IsPi 1 (.imp φ .bot) := IsPi.imp hφ (IsPi.of_delta0 trivial)
      exact Classical.byContradiction fun hns => hpi (.imp φ .bot) ρ hneg hρ hns hf

/-! ## Part 2 & Part 3: Reflection → Collection & Admissibility -/

private def shiftVar (c k : Nat) : Nat :=
  if k < c then k else k + 1

private def shiftForm (c : Nat) : SetForm → SetForm
  | .eq i j => .eq (shiftVar c i) (shiftVar c j)
  | .mem i j => .mem (shiftVar c i) (shiftVar c j)
  | .bot => .bot
  | .imp φ ψ => .imp (shiftForm c φ) (shiftForm c ψ)
  | .bAll k φ => .bAll (shiftVar c k) (shiftForm (c + 1) φ)
  | .bEx k φ => .bEx (shiftVar c k) (shiftForm (c + 1) φ)
  | .all φ => .all (shiftForm (c + 1) φ)
  | .ex φ => .ex (shiftForm (c + 1) φ)

private theorem isDelta0_shiftForm (c : Nat) (φ : SetForm) (h : IsDelta0 φ) :
    IsDelta0 (shiftForm c φ) := by
  induction φ generalizing c with
  | eq _ _ => trivial
  | mem _ _ => trivial
  | bot => trivial
  | imp φ ψ ih1 ih2 => exact ⟨ih1 c h.1, ih2 c h.2⟩
  | bAll _ φ ih => exact ih (c + 1) h
  | bEx _ φ ih => exact ih (c + 1) h
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

private theorem isSigma_shiftForm {n : Nat} {φ : SetForm} (h : IsSigma n φ) :
    ∀ c, IsSigma n (shiftForm c φ) :=
  @IsSigma.rec
    (motive_1 := fun n φ _ => ∀ c, IsSigma n (shiftForm c φ))
    (motive_2 := fun n φ _ => ∀ c, IsPi n (shiftForm c φ))
    (fun hδ c => IsSigma.of_delta0 (isDelta0_shiftForm c _ hδ))
    (fun _ ih c => IsSigma.of_pi (ih c))
    (fun _ _ ih1 ih2 c => IsSigma.imp (ih1 c) (ih2 c))
    (fun _ ih c => IsSigma.ex (ih (c + 1)))
    (fun _ ih c => IsSigma.bAll (ih (c + 1)))
    (fun _ ih c => IsSigma.bEx (ih (c + 1)))
    (fun hδ c => IsPi.of_delta0 (isDelta0_shiftForm c _ hδ))
    (fun _ ih c => IsPi.of_sigma (ih c))
    (fun _ _ ih1 ih2 c => IsPi.imp (ih1 c) (ih2 c))
    (fun _ ih c => IsPi.all (ih (c + 1)))
    (fun _ ih c => IsPi.bAll (ih (c + 1)))
    (fun _ ih c => IsPi.bEx (ih (c + 1)))
    n φ h

private theorem satFull_shiftForm (H : CumHierarchy) (φ : SetForm) :
    ∀ (c : Nat) (ρ₁ ρ₂ : Nat → H.Univ),
      (∀ k, ρ₂ (shiftVar c k) = ρ₁ k) →
      (SatFull H ρ₂ (shiftForm c φ) ↔ SatFull H ρ₁ φ) := by
  induction φ with
  | eq i j =>
    intro c ρ₁ ρ₂ h; simp only [shiftForm, SatFull, h i, h j]
  | mem i j =>
    intro c ρ₁ ρ₂ h; simp only [shiftForm, SatFull, h i, h j]
  | bot =>
    intro c ρ₁ ρ₂ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro c ρ₁ ρ₂ h; simp only [shiftForm, SatFull]; rw [ih1 c ρ₁ ρ₂ h, ih2 c ρ₁ ρ₂ h]
  | bAll k φ ih =>
    intro c ρ₁ ρ₂ h
    simp only [shiftForm, SatFull, h k]
    constructor
    · intro hs x hxm
      exact (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mp (hs x hxm)
    · intro hs x hxm
      exact (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mpr (hs x hxm)
  | bEx k φ ih =>
    intro c ρ₁ ρ₂ h
    simp only [shiftForm, SatFull, h k]
    constructor
    · rintro ⟨x, hxm, hs⟩
      exact ⟨x, hxm, (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mp hs⟩
    · rintro ⟨x, hxm, hs⟩
      exact ⟨x, hxm, (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mpr hs⟩
  | all φ ih =>
    intro c ρ₁ ρ₂ h
    simp only [shiftForm, SatFull]
    constructor
    · intro hs x
      exact (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mp (hs x)
    · intro hs x
      exact (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mpr (hs x)
  | ex φ ih =>
    intro c ρ₁ ρ₂ h
    simp only [shiftForm, SatFull]
    constructor
    · rintro ⟨x, hs⟩
      exact ⟨x, (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mp hs⟩
    · rintro ⟨x, hs⟩
      exact ⟨x, (ih (c + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ x) (fun j => by
        cases j with
        | zero => rfl
        | succ j =>
          simp only [shiftVar]
          by_cases hj : j < c
          · have hj1 : j + 1 < c + 1 := by omega
            simp only [if_pos hj1, extendEnv]
            have := h j; simp only [shiftVar, if_pos hj] at this; exact this
          · have hj1 : ¬ (j + 1 < c + 1) := by omega
            simp only [if_neg hj1, extendEnv]
            have := h j; simp only [shiftVar, if_neg hj] at this; exact this)).mpr hs⟩

private theorem admissible_of_collection {n : Nat} {H : CumHierarchy}
    (hCol : SigmaCollection n H) : SigmaAdmissible n H := by
  intro φ ρ a hφ hρ hfun
  have htot : ∀ x, H.mem x a → ∃ y, SatFull H (extendEnv (extendEnv ρ x) y) φ :=
    fun x hxm => let ⟨y, hy, _⟩ := hfun x hxm; ⟨y, hy⟩
  rcases hCol φ ρ a hφ hρ htot with ⟨β, hβ⟩
  refine ⟨β, fun x y hxm hsat => ?_⟩
  rcases hfun x hxm with ⟨y0, _, huniq⟩
  rcases hβ x hxm with ⟨y1, hy1s, hy1sat⟩
  have h1 : y = y0 := huniq y hsat
  have h2 : y1 = y0 := huniq y1 hy1sat
  rw [h1, ← h2]
  exact hy1s

private theorem positive_theorem (n : Nat) (H : CumHierarchy)
    (hRefl : SigmaElemPiReflecting n (n + 2) H) :
    SigmaCollection (n + 1) H ∧ SigmaAdmissible (n + 1) H := by
  have hCol : SigmaCollection (n + 1) H := by
    intro φ ρ a hφ hρ htot
    rcases hρ with ⟨β₁, hβ₁⟩
    rcases H.covering a with ⟨β₂, hβ₂⟩
    rcases H.directed β₁ β₂ with ⟨γ, hγ⟩
    have hρ' : BoundedEnv H (extendEnv ρ a) :=
      ⟨γ, envInStage_extend (fun k => hγ _ (Or.inl (hβ₁ k))) (hγ a (Or.inr hβ₂))⟩
    let φ' := shiftForm 2 φ
    have hφ' : IsSigma (n + 1) φ' := isSigma_shiftForm hφ 2
    let ψ := SetForm.bAll 0 (.ex φ')
    have hψ : IsPi (n + 2) ψ := IsPi.bAll (IsPi.of_sigma (IsSigma.ex hφ'))
    have hsatψ : SatFull H (extendEnv ρ a) ψ := by
      intro x hxm
      rcases htot x hxm with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      exact (satFull_shiftForm H φ 2 (extendEnv (extendEnv ρ x) y)
        (extendEnv (extendEnv (extendEnv ρ a) x) y) (fun k => by
          match k with
          | 0 => rfl
          | 1 => rfl
          | k + 2 => rfl)).mpr hy
    rcases hRefl ψ (extendEnv ρ a) hψ hρ' hsatψ with ⟨β, hβenv, hβelem, hβsat⟩
    refine ⟨β, fun x hxm => ?_⟩
    have hx : H.stage β x := H.trans_stage β x a hxm (hβenv 0)
    rcases hβsat x hx hxm with ⟨y, hy, hysat⟩
    have hup := (sigmaElem_up_down hβelem).1 φ' (extendEnv (extendEnv (extendEnv ρ a) x) y)
      hφ' (envInStage_extend (envInStage_extend hβenv hx) hy) hysat
    have hfull := (satFull_shiftForm H φ 2 (extendEnv (extendEnv ρ x) y)
      (extendEnv (extendEnv (extendEnv ρ a) x) y) (fun k => by
        match k with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => rfl)).mp hup
    exact ⟨y, hy, hfull⟩
  exact ⟨hCol, admissible_of_collection hCol⟩

private theorem bare_pi2_theorem (H : CumHierarchy) (hRefl : PiReflecting 2 H) :
    SigmaCollection 1 H ∧ SigmaAdmissible 1 H := by
  apply positive_theorem 0 H
  intro φ ρ hφ hρ hsat
  rcases hRefl φ ρ hφ hρ hsat with ⟨β, hβenv, hβsat⟩
  exact ⟨β, hβenv, sigmaElem0 H β, hβsat⟩

/-! ## Part 4: Concrete Well-Founded Separation Model -/

private inductive SepUniv where
  | dom : SepUniv
  | pt (n : Nat) : SepUniv
  | real (n : Nat) : SepUniv
  | decoy (n k : Nat) (h : k ≤ n) : SepUniv
  | spoiler (n k : Nat) (h : k ≤ n) : SepUniv
  | bgDecoy (n j : Nat) : SepUniv
  | bgSpoiler (n j : Nat) : SepUniv

private def sepMem : SepUniv → SepUniv → Prop
  | .pt _, .dom => True
  | .pt n, .real m => n = m
  | .pt n, .decoy m _ _ => n = m
  | .pt n, .bgDecoy m _ => n = m
  | .decoy n k _, .spoiler n' k' _ => n = n' ∧ k = k'
  | .bgDecoy n j, .bgSpoiler n' j' => n = n' ∧ j = j'
  | _, _ => False

private def sepRank : SepUniv → Nat
  | .pt _ => 0
  | .dom => 1
  | .real _ => 1
  | .decoy _ _ _ => 1
  | .bgDecoy _ _ => 1
  | .spoiler _ _ _ => 2
  | .bgSpoiler _ _ => 2

private theorem sepMem_wf : WellFounded sepMem := by
  apply Subrelation.wf (r := InvImage Nat.lt sepRank)
  · intro x y h
    cases x <;> cases y <;> simp [sepMem, sepRank, InvImage] at h ⊢
  · exact InvImage.wf sepRank Nat.lt_wfRel.wf

private def sepStage (β : Nat) : SepUniv → Prop
  | .dom => True
  | .pt _ => True
  | .bgDecoy _ _ => True
  | .bgSpoiler _ _ => True
  | .decoy _ k _ => k ≤ β
  | .spoiler _ k _ => k + 1 ≤ β
  | .real n => n + 1 ≤ β

private def sepHier : CumHierarchy where
  Idx := Nat
  Univ := SepUniv
  mem := sepMem
  stage := sepStage
  trans_stage := by
    intro β x y hxy hy
    cases x <;> cases y <;> simp [sepMem, sepStage] at hxy hy ⊢
    omega
  directed := by
    intro β₁ β₂
    refine ⟨max β₁ β₂, fun x hx => ?_⟩
    cases x <;> simp [sepStage] at hx ⊢ <;> omega
  covering := by
    intro x
    cases x with
    | dom => exact ⟨0, trivial⟩
    | pt _ => exact ⟨0, trivial⟩
    | bgDecoy _ _ => exact ⟨0, trivial⟩
    | bgSpoiler _ _ => exact ⟨0, trivial⟩
    | decoy _ k _ => exact ⟨k, Nat.le_refl k⟩
    | spoiler _ k _ => exact ⟨k + 1, Nat.le_refl (k + 1)⟩
    | real n => exact ⟨n + 1, Nat.le_refl (n + 1)⟩

private def maxVar : SetForm → Nat
  | .eq i j => max i j
  | .mem i j => max i j
  | .bot => 0
  | .imp φ ψ => max (maxVar φ) (maxVar ψ)
  | .bAll k φ => max k (maxVar φ)
  | .bEx k φ => max k (maxVar φ)
  | .all φ => maxVar φ
  | .ex φ => maxVar φ

private def compOf : SepUniv → Nat
  | .dom => 0
  | .pt n => n
  | .real n => n
  | .decoy n _ _ => n
  | .spoiler n _ _ => n
  | .bgDecoy n _ => n
  | .bgSpoiler n _ => n

private def maxComp (ρ : Nat → SepUniv) : Nat → Nat
  | 0 => compOf (ρ 0)
  | m + 1 => max (compOf (ρ (m + 1))) (maxComp ρ m)

private theorem le_maxComp (ρ : Nat → SepUniv) (m : Nat) :
    ∀ k, k ≤ m → compOf (ρ k) ≤ maxComp ρ m := by
  induction m with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    intro k hk
    simp only [maxComp]
    by_cases heq : k = m + 1
    · subst heq; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih k (by omega)) (Nat.le_max_right _ _)

-- Isomorphism f_N : SepUniv ≃ {y | sepStage N y}, fixing all elements with compOf x < N and dom
private def isoFwd (N : Nat) : SepUniv → SepUniv
  | .dom => .dom
  | .pt n => .pt n
  | .real n =>
    if h : n < N then .real n else .decoy n N (by omega)
  | .decoy n k hk =>
    if h : n < N then .decoy n k hk
    else if h2 : k < N then .decoy n k hk
    else .bgDecoy n (k - N)
  | .spoiler n k hk =>
    if h : n < N then .spoiler n k hk
    else if h2 : k < N then .spoiler n k hk
    else .bgSpoiler n (k - N)
  | .bgDecoy n j =>
    if h : n < N then .bgDecoy n j
    else .bgDecoy n (n + 1 + j - N)
  | .bgSpoiler n j =>
    if h : n < N then .bgSpoiler n j
    else .bgSpoiler n (n + 1 + j - N)

private def isoBwd (N : Nat) : SepUniv → SepUniv
  | .dom => .dom
  | .pt n => .pt n
  | .real n => .real n
  | .decoy n k hk =>
    if h : n < N then .decoy n k hk
    else if h2 : k = N then .real n
    else .decoy n k hk
  | .spoiler n k hk => .spoiler n k hk
  | .bgDecoy n j =>
    if h : n < N then .bgDecoy n j
    else if h2 : N + j ≤ n then .decoy n (N + j) h2
    else .bgDecoy n (N + j - (n + 1))
  | .bgSpoiler n j =>
    if h : n < N then .bgSpoiler n j
    else if h2 : N + j ≤ n then .spoiler n (N + j) h2
    else .bgSpoiler n (N + j - (n + 1))

private theorem isoFwd_in_stage (N : Nat) (x : SepUniv) : sepStage N (isoFwd N x) := by
  cases x with
  | dom => trivial
  | pt _ => trivial
  | real n =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp only [dif_pos h, sepStage]; omega
    · simp only [dif_neg h, sepStage]; exact Nat.le_refl N
  | decoy n k hk =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp only [dif_pos h, sepStage]; omega
    · by_cases h2 : k < N
      · simp only [dif_neg h, dif_pos h2, sepStage]; omega
      · simp only [dif_neg h, dif_neg h2, sepStage]
  | spoiler n k hk =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp only [dif_pos h, sepStage]; omega
    · by_cases h2 : k < N
      · simp only [dif_neg h, dif_pos h2, sepStage]; omega
      · simp only [dif_neg h, dif_neg h2, sepStage]
  | bgDecoy n j =>
    simp only [isoFwd]
    by_cases h : n < N <;> simp [h, sepStage]
  | bgSpoiler n j =>
    simp only [isoFwd]
    by_cases h : n < N <;> simp [h, sepStage]

private theorem isoBwd_isoFwd (N : Nat) (x : SepUniv) : isoBwd N (isoFwd N x) = x := by
  cases x with
  | dom => rfl
  | pt _ => rfl
  | real n =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp [h, isoBwd]
    · simp [h, isoBwd]
  | decoy n k hk =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp [h, isoBwd]
    · by_cases h2 : k < N
      · have hne : k ≠ N := by omega
        simp [h, h2, hne, isoBwd]
      · have hle : N + (k - N) ≤ n := by omega
        have heq : N + (k - N) = k := by omega
        simp only [dif_neg h, dif_neg h2, isoBwd, dif_pos hle]
        congr 1
  | spoiler n k hk =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp [h, isoBwd]
    · by_cases h2 : k < N
      · simp [h, h2, isoBwd]
      · have hle : N + (k - N) ≤ n := by omega
        have heq : N + (k - N) = k := by omega
        simp only [dif_neg h, dif_neg h2, isoBwd, dif_pos hle]
        congr 1
  | bgDecoy n j =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp [h, isoBwd]
    · have hgt : ¬ (N + (n + 1 + j - N) ≤ n) := by omega
      simp only [dif_neg h, isoBwd, dif_neg hgt]
      congr 1; omega
  | bgSpoiler n j =>
    simp only [isoFwd]
    by_cases h : n < N
    · simp [h, isoBwd]
    · have hgt : ¬ (N + (n + 1 + j - N) ≤ n) := by omega
      simp only [dif_neg h, isoBwd, dif_neg hgt]
      congr 1; omega

private theorem isoFwd_isoBwd (N : Nat) (y : SepUniv) (hy : sepStage N y) :
    isoFwd N (isoBwd N y) = y := by
  cases y with
  | dom => rfl
  | pt _ => rfl
  | real n =>
    simp only [sepStage] at hy
    have h : n < N := by omega
    simp [isoBwd, isoFwd, h]
  | decoy n k hk =>
    simp only [sepStage] at hy
    simp only [isoBwd]
    by_cases h : n < N
    · simp [h, isoFwd]
    · by_cases h2 : k = N
      · subst h2; simp [h, isoFwd]
      · have hlt : k < N := by omega
        simp [h, h2, hlt, isoFwd]
  | spoiler n k hk =>
    simp only [sepStage] at hy
    simp only [isoBwd, isoFwd]
    by_cases h : n < N
    · simp [h]
    · have hlt : k < N := by omega
      simp [h, hlt]
  | bgDecoy n j =>
    simp only [isoBwd]
    by_cases h : n < N
    · simp [h, isoFwd]
    · by_cases h2 : N + j ≤ n
      · have hge : ¬ (N + j < N) := by omega
        simp only [dif_neg h, dif_pos h2, isoFwd, dif_neg hge]
        congr 1; omega
      · simp only [dif_neg h, dif_neg h2, isoFwd]
        congr 1; omega
  | bgSpoiler n j =>
    simp only [isoBwd]
    by_cases h : n < N
    · simp [h, isoFwd]
    · by_cases h2 : N + j ≤ n
      · have hge : ¬ (N + j < N) := by omega
        simp only [dif_neg h, dif_pos h2, isoFwd, dif_neg hge]
        congr 1; omega
      · simp only [dif_neg h, dif_neg h2, isoFwd]
        congr 1; omega

private theorem isoFwd_inj (N : Nat) {x y : SepUniv} (h : isoFwd N x = isoFwd N y) : x = y := by
  have h1 := congrArg (isoBwd N) h
  rw [isoBwd_isoFwd, isoBwd_isoFwd] at h1
  exact h1

private theorem isoFwd_mem (N : Nat) (x y : SepUniv) :
    sepMem (isoFwd N x) (isoFwd N y) ↔ sepMem x y := by
  cases x with
  | dom =>
    simp only [isoFwd]
    cases isoFwd N y <;> simp [sepMem]
  | pt n =>
    cases y with
    | dom => simp [isoFwd, sepMem]
    | pt _ => simp [isoFwd, sepMem]
    | real m =>
      simp only [isoFwd]
      by_cases h : m < N <;> simp [h, sepMem]
    | decoy m k hk =>
      simp only [isoFwd]
      by_cases h : m < N
      · simp [h, sepMem]
      · by_cases h2 : k < N <;> simp [h, h2, sepMem]
    | spoiler m k hk =>
      simp only [isoFwd]
      by_cases h : m < N
      · simp [h, sepMem]
      · by_cases h2 : k < N <;> simp [h, h2, sepMem]
    | bgDecoy m j =>
      simp only [isoFwd]
      by_cases h : m < N <;> simp [h, sepMem]
    | bgSpoiler m j =>
      simp only [isoFwd]
      by_cases h : m < N <;> simp [h, sepMem]
  | real n =>
    cases y with
    | dom | pt _ => simp [isoFwd]; by_cases h : n < N <;> simp [h, sepMem]
    | real m =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> simp [h1, h2, sepMem]
    | decoy m k hk =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> (try by_cases h3 : k < N) <;> simp [h1, h2, sepMem]
      all_goals (try simp [h3, sepMem])
    | spoiler m k hk =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N
      · simp [h1, h2, sepMem]
      · by_cases h3 : k < N <;> simp [h1, h2, h3, sepMem]
      · simp [h1, h2, sepMem]; omega
      · by_cases h3 : k < N
        · simp [h1, h2, h3, sepMem]; omega
        · simp [h1, h2, h3, sepMem]
    | bgDecoy m j =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> simp [h1, h2, sepMem]
    | bgSpoiler m j =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> simp [h1, h2, sepMem]
  | decoy n k hk =>
    cases y with
    | dom | pt _ =>
      simp only [isoFwd]
      by_cases h : n < N
      · simp [h, sepMem]
      · by_cases h2 : k < N <;> simp [h, h2, sepMem]
    | real m =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> (try by_cases h3 : k < N) <;> simp [h1, h2, sepMem]
      all_goals (try simp [h3, sepMem])
    | decoy m k' hk' =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> (try by_cases h3 : k < N) <;> (try by_cases h4 : k' < N) <;>
        simp [h1, h2, sepMem]
      all_goals (try simp [h3, sepMem])
      all_goals (try simp [h4, sepMem])
    | spoiler m k' hk' =>
      simp only [isoFwd, sepMem]
      by_cases h1 : n < N <;> by_cases h2 : m < N
      · simp [h1, h2]
      · by_cases h4 : k' < N <;> simp [h1, h2, h4] <;> omega
      · by_cases h3 : k < N <;> simp [h1, h2, h3] <;> omega <;> omega
      · by_cases h3 : k < N <;> by_cases h4 : k' < N
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]; omega
        · simp [h1, h2, h3, h4]; omega
        · simp [h1, h2, h3, h4]; omega
    | bgDecoy m j =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> (try by_cases h3 : k < N) <;> simp [h1, h2, sepMem]
      all_goals (try simp [h3])
    | bgSpoiler m j =>
      simp only [isoFwd, sepMem]
      by_cases h1 : n < N <;> by_cases h2 : m < N
      · simp [h1, h2]
      · simp [h1, h2]
      · by_cases h3 : k < N <;> simp [h1, h2, h3] <;> omega
      · by_cases h3 : k < N
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]; omega
  | spoiler n k hk =>
    simp only [isoFwd]
    by_cases h1 : n < N
    · simp only [dif_pos h1]; cases isoFwd N y <;> simp [sepMem]
    · simp only [dif_neg h1]
      by_cases h2 : k < N
      · simp only [dif_pos h2]; cases isoFwd N y <;> simp [sepMem]
      · simp only [dif_neg h2]; cases isoFwd N y <;> simp [sepMem]
  | bgDecoy n j =>
    cases y with
    | dom | pt _ =>
      simp only [isoFwd]; by_cases h : n < N <;> simp [h, sepMem]
    | real m =>
      simp only [isoFwd]; by_cases h1 : n < N <;> by_cases h2 : m < N <;> simp [h1, h2, sepMem]
    | decoy m k hk =>
      simp only [isoFwd]
      by_cases h1 : n < N <;> by_cases h2 : m < N <;> (try by_cases h3 : k < N) <;> simp [h1, h2, sepMem]
      all_goals (try simp [h3])
    | spoiler m k hk =>
      simp only [isoFwd, sepMem]
      by_cases h1 : n < N <;> by_cases h2 : m < N
      · simp [h1, h2]
      · by_cases h3 : k < N <;> simp [h1, h2, h3] <;> omega
      · simp [h1, h2]
      · by_cases h3 : k < N
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]; omega
    | bgDecoy m j' =>
      simp only [isoFwd]; by_cases h1 : n < N <;> by_cases h2 : m < N <;> simp [h1, h2, sepMem]
    | bgSpoiler m j' =>
      simp only [isoFwd, sepMem]
      by_cases h1 : n < N <;> by_cases h2 : m < N
      · simp [h1, h2]
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
  | bgSpoiler n j =>
    simp only [isoFwd]
    by_cases h1 : n < N
    · simp only [dif_pos h1]; cases isoFwd N y <;> simp [sepMem]
    · simp only [dif_neg h1]; cases isoFwd N y <;> simp [sepMem]

private theorem isoFwd_fix (N : Nat) (x : SepUniv) (hx : compOf x < N) : isoFwd N x = x := by
  cases x with
  | dom => rfl
  | pt _ => rfl
  | real n => simp only [compOf] at hx; simp [isoFwd, hx]
  | decoy n k hk => simp only [compOf] at hx; simp [isoFwd, hx]
  | spoiler n k hk => simp only [compOf] at hx; simp [isoFwd, hx]
  | bgDecoy n j => simp only [compOf] at hx; simp [isoFwd, hx]
  | bgSpoiler n j => simp only [compOf] at hx; simp [isoFwd, hx]

private theorem satStage_isoFwd (N : Nat) (φ : SetForm) :
    ∀ (ρ₁ ρ₂ : Nat → SepUniv),
      (∀ i, i ≤ maxVar φ → ρ₂ i = isoFwd N (ρ₁ i)) →
      (SatStage sepHier N ρ₂ φ ↔ SatFull sepHier ρ₁ φ) := by
  induction φ with
  | eq i j =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull]
    rw [h i (Nat.le_max_left i j), h j (Nat.le_max_right i j)]
    exact ⟨isoFwd_inj N, congrArg (isoFwd N)⟩
  | mem i j =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull, sepHier]
    rw [h i (Nat.le_max_left i j), h j (Nat.le_max_right i j)]
    exact isoFwd_mem N (ρ₁ i) (ρ₁ j)
  | bot => intro _ _ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull]
    rw [ih1 ρ₁ ρ₂ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_left _ _))),
        ih2 ρ₁ ρ₂ (fun i hi => h i (Nat.le_trans hi (Nat.le_max_right _ _)))]
  | bAll k φ ih =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull, sepHier]
    rw [h k (Nat.le_max_left _ _)]
    constructor
    · intro hs x hxm
      have hxm' : sepMem (isoFwd N x) (isoFwd N (ρ₁ k)) := (isoFwd_mem N x (ρ₁ k)).mpr hxm
      exact (ih (extendEnv ρ₁ x) (extendEnv ρ₂ (isoFwd N x)) (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_max_right _ _)))).mp
          (hs (isoFwd N x) (isoFwd_in_stage N x) hxm')
    · intro hs y hy hym
      have heq : y = isoFwd N (isoBwd N y) := (isoFwd_isoBwd N y hy).symm
      rw [heq] at hym ⊢
      have hxm : sepMem (isoBwd N y) (ρ₁ k) := (isoFwd_mem N (isoBwd N y) (ρ₁ k)).mp hym
      exact (ih (extendEnv ρ₁ (isoBwd N y)) (extendEnv ρ₂ (isoFwd N (isoBwd N y))) (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_max_right _ _)))).mpr
          (hs (isoBwd N y) hxm)
  | bEx k φ ih =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull, sepHier]
    rw [h k (Nat.le_max_left _ _)]
    constructor
    · rintro ⟨y, hy, hym, hsat⟩
      have heq : y = isoFwd N (isoBwd N y) := (isoFwd_isoBwd N y hy).symm
      rw [heq] at hym hsat
      have hxm : sepMem (isoBwd N y) (ρ₁ k) := (isoFwd_mem N (isoBwd N y) (ρ₁ k)).mp hym
      exact ⟨isoBwd N y, hxm,
        (ih (extendEnv ρ₁ (isoBwd N y)) (extendEnv ρ₂ (isoFwd N (isoBwd N y))) (fun i hi => by
          cases i with
          | zero => rfl
          | succ i => exact h i (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_max_right _ _)))).mp hsat⟩
    · rintro ⟨x, hxm, hsat⟩
      have hxm' : sepMem (isoFwd N x) (isoFwd N (ρ₁ k)) := (isoFwd_mem N x (ρ₁ k)).mpr hxm
      exact ⟨isoFwd N x, isoFwd_in_stage N x, hxm',
        (ih (extendEnv ρ₁ x) (extendEnv ρ₂ (isoFwd N x)) (fun i hi => by
          cases i with
          | zero => rfl
          | succ i => exact h i (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_max_right _ _)))).mpr hsat⟩
  | all φ ih =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull, sepHier]
    constructor
    · intro hs x
      exact (ih (extendEnv ρ₁ x) (extendEnv ρ₂ (isoFwd N x)) (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (Nat.le_of_lt hi))).mp (hs (isoFwd N x) (isoFwd_in_stage N x))
    · intro hs y hy
      have heq : y = isoFwd N (isoBwd N y) := (isoFwd_isoBwd N y hy).symm
      rw [heq]
      exact (ih (extendEnv ρ₁ (isoBwd N y)) (extendEnv ρ₂ (isoFwd N (isoBwd N y))) (fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (Nat.le_of_lt hi))).mpr (hs (isoBwd N y))
  | ex φ ih =>
    intro ρ₁ ρ₂ h
    simp only [SatStage, SatFull, sepHier]
    constructor
    · rintro ⟨y, hy, hsat⟩
      have heq : y = isoFwd N (isoBwd N y) := (isoFwd_isoBwd N y hy).symm
      rw [heq] at hsat
      exact ⟨isoBwd N y,
        (ih (extendEnv ρ₁ (isoBwd N y)) (extendEnv ρ₂ (isoFwd N (isoBwd N y))) (fun i hi => by
          cases i with
          | zero => rfl
          | succ i => exact h i (Nat.le_of_lt hi))).mp hsat⟩
    · rintro ⟨x, hsat⟩
      exact ⟨isoFwd N x, isoFwd_in_stage N x,
        (ih (extendEnv ρ₁ x) (extendEnv ρ₂ (isoFwd N x)) (fun i hi => by
          cases i with
          | zero => rfl
          | succ i => exact h i (Nat.le_of_lt hi))).mpr hsat⟩

private theorem sepHier_fullReflecting : FullReflecting sepHier := by
  intro φ ρ hρ hsat
  rcases hρ with ⟨β₀, hβ₀⟩
  let N : Nat := max (β₀ : Nat) (maxComp ρ (maxVar φ) + 1)
  have hN_env : EnvInStage sepHier N ρ := by
    intro k
    have hk := hβ₀ k
    cases h : ρ k <;> rw [h] at hk <;> simp [sepHier, sepStage] at hk ⊢ <;> omega
  refine ⟨N, hN_env, ?_⟩
  exact (satStage_isoFwd N φ ρ ρ (fun i hi => by
    have hcomp : compOf (ρ i) < N := by
      have := le_maxComp ρ (maxVar φ) i hi; omega
    exact (isoFwd_fix N (ρ i) hcomp).symm)).mpr hsat

private theorem sepHier_not_sigmaAdmissible2 : ¬ SigmaAdmissible 2 sepHier := by
  intro hAdm
  -- φ(x, y) with y = var 0, x = var 1, dom = var 2:
  -- (x ∈ y) ∧ (y ≠ dom) ∧ (∀ z, ¬ (y ∈ z))
  let notF (ψ : SetForm) : SetForm := .imp ψ .bot
  let andF (ψ₁ ψ₂ : SetForm) : SetForm := notF (.imp ψ₁ (notF ψ₂))
  let φ : SetForm := andF (andF (.mem 1 0) (notF (.eq 0 2))) (.all (notF (.mem 1 0)))
  have hφ : IsSigma 2 φ := by
    apply IsSigma.of_pi
    have hd1 : IsDelta0 (andF (.mem 1 0) (notF (.eq 0 2))) := by
      simp [andF, notF, IsDelta0]
    have hp2 : IsPi 1 (.all (notF (.mem 1 0))) :=
      IsPi.all (IsPi.of_delta0 (by simp [notF, IsDelta0]))
    have hs1 : IsSigma 1 (.imp (andF (.mem 1 0) (notF (.eq 0 2))) (notF (.all (notF (.mem 1 0))))) :=
      IsSigma.imp (IsPi.of_delta0 hd1) (IsSigma.imp hp2 (IsSigma.of_delta0 trivial))
    exact IsPi.imp hs1 (IsPi.of_delta0 trivial)
  have hρ : BoundedEnv sepHier (fun _ => SepUniv.dom) := ⟨(0 : Nat), fun _ => trivial⟩
  have hfun : ∀ x, sepHier.mem x SepUniv.dom →
      ∃ y, SatFull sepHier (extendEnv (extendEnv (fun _ => SepUniv.dom) x) y) φ ∧
        ∀ y', SatFull sepHier (extendEnv (extendEnv (fun _ => SepUniv.dom) x) y') φ → y' = y := by
    intro x hxm
    cases x with
    | pt n =>
      refine ⟨SepUniv.real n, ?_, ?_⟩
      · simp only [φ, andF, notF, SatFull, extendEnv, sepHier, sepMem]
        intro h
        apply h
        · intro h1; apply h1 trivial; intro heq; exact SepUniv.noConfusion heq
        · intro z hz; cases z <;> exact hz
      · intro y' hy'
        simp only [φ, andF, notF, SatFull, extendEnv, sepHier] at hy'
        have h1 : sepMem (SepUniv.pt n) y' ∧ y' ≠ SepUniv.dom ∧ ∀ z, ¬ sepMem y' z := by
          refine ⟨?_, ?_, ?_⟩
          · exact Classical.byContradiction fun hnm =>
              hy' (fun hab _ => hab (fun hm _ => hnm hm))
          · intro hdom
            exact hy' (fun hab _ => hab (fun _ hnd => hnd hdom))
          · intro z hz
            exact hy' (fun _ hall => hall z hz)
        cases y' with
        | dom => exact False.elim (h1.2.1 rfl)
        | pt _ => exact False.elim h1.1
        | real m =>
          have : n = m := h1.1
          subst this; rfl
        | decoy m k hk =>
          exact False.elim (h1.2.2 (SepUniv.spoiler m k hk) ⟨rfl, rfl⟩)
        | spoiler _ _ _ => exact False.elim h1.1
        | bgDecoy m j =>
          exact False.elim (h1.2.2 (SepUniv.bgSpoiler m j) ⟨rfl, rfl⟩)
        | bgSpoiler _ _ => exact False.elim h1.1
    | dom | real _ | decoy _ _ _ | spoiler _ _ _ | bgDecoy _ _ | bgSpoiler _ _ =>
      exact False.elim hxm
  rcases hAdm φ (fun _ => SepUniv.dom) SepUniv.dom hφ hρ hfun with ⟨β, hβ⟩
  have hreal : sepHier.stage β (SepUniv.real β) := by
    apply hβ (SepUniv.pt β) (SepUniv.real β) trivial
    simp only [φ, andF, notF, SatFull, extendEnv, sepHier, sepMem]
    intro h
    apply h
    · intro h1; apply h1 rfl; intro heq; exact SepUniv.noConfusion heq
    · intro z hz; cases z <;> exact hz
  simp only [sepHier, sepStage] at hreal
  omega

private theorem sepHier_not_sigmaElem1 (β : Nat) : ¬ SigmaElemStage 1 sepHier β := by
  intro hElem
  let d := SepUniv.decoy β β (Nat.le_refl β)
  let φ := SetForm.ex (.mem 1 0)
  have hφ : IsSigma 1 φ := IsSigma.ex (IsSigma.of_delta0 trivial)
  have hρ : EnvInStage sepHier β (fun _ => d) := fun _ => Nat.le_refl β
  have hfull : SatFull sepHier (fun _ => d) φ :=
    ⟨SepUniv.spoiler β β (Nat.le_refl β), ⟨rfl, rfl⟩⟩
  have hstage := (hElem φ (fun _ => d) hφ hρ).mpr hfull
  rcases hstage with ⟨z, hzstage, hzmem⟩
  cases z with
  | spoiler n k hk =>
    rcases hzmem with ⟨rfl, rfl⟩
    simp only [sepHier, sepStage] at hzstage
    omega
  | dom | pt _ | real _ | decoy _ _ _ | bgDecoy _ _ | bgSpoiler _ _ =>
    exact False.elim hzmem

private theorem sepHier_not_sigmaElemPiRefl : ¬ SigmaElemPiReflecting 1 3 sepHier := by
  intro hRefl
  let φ := SetForm.all (.eq 0 0)
  have hφ : IsPi 3 φ := IsPi.all (IsPi.of_delta0 trivial)
  have hρ : BoundedEnv sepHier (fun _ => SepUniv.dom) := ⟨(0 : Nat), fun _ => trivial⟩
  have hsat : SatFull sepHier (fun _ => SepUniv.dom) φ := fun _ => rfl
  rcases hRefl φ (fun _ => SepUniv.dom) hφ hρ hsat with ⟨β, _, hElem, _⟩
  exact sepHier_not_sigmaElem1 β hElem

end OMA.S_mo_431655

theorem OMA.solution : type_of% @OMA.S_mo_431655.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H β n
    exact ⟨OMA.S_mo_431655.sigmaElem0 H β,
      OMA.S_mo_431655.sigmaElem_up_down,
      OMA.S_mo_431655.sigmaElem1_iff_pi1_up H β⟩
  · exact OMA.S_mo_431655.positive_theorem
  · exact OMA.S_mo_431655.bare_pi2_theorem
  · refine ⟨OMA.S_mo_431655.sepHier,
      OMA.S_mo_431655.sepMem_wf,
      OMA.S_mo_431655.sepHier_fullReflecting,
      fun k φ ρ _ hρ hsat => OMA.S_mo_431655.sepHier_fullReflecting φ ρ hρ hsat,
      (OMA.S_mo_431655.bare_pi2_theorem OMA.S_mo_431655.sepHier
        (fun φ ρ _ hρ hsat => OMA.S_mo_431655.sepHier_fullReflecting φ ρ hρ hsat)).1,
      (OMA.S_mo_431655.bare_pi2_theorem OMA.S_mo_431655.sepHier
        (fun φ ρ _ hρ hsat => OMA.S_mo_431655.sepHier_fullReflecting φ ρ hρ hsat)).2,
      fun hCol => OMA.S_mo_431655.sepHier_not_sigmaAdmissible2
        (OMA.S_mo_431655.admissible_of_collection hCol),
      OMA.S_mo_431655.sepHier_not_sigmaAdmissible2,
      OMA.S_mo_431655.sepHier_not_sigmaElem1,
      OMA.S_mo_431655.sepHier_not_sigmaElemPiRefl⟩
