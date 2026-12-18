import OMAStatements.S_mo_221628

namespace OMA.P_mo_221628

open OMA.S_mo_221628

/-! ### Part 0: Basic `OrdinalModel`, `IsLimInf`, and `MoveHead` lemmas -/

private lemma ord_le_refl (M : OrdinalModel) (α : M.Ord) : M.le α α := Or.inr rfl

private lemma ord_le_of_lt (M : OrdinalModel) {α β : M.Ord} (h : M.lt α β) : M.le α β := Or.inl h

private lemma ord_lt_of_lt_of_le (M : OrdinalModel) {α β γ : M.Ord}
    (h1 : M.lt α β) (h2 : M.le β γ) : M.lt α γ := by
  rcases h2 with h | rfl
  · exact M.lt_trans h1 h
  · exact h1

private lemma ord_lt_of_le_of_lt (M : OrdinalModel) {α β γ : M.Ord}
    (h1 : M.le α β) (h2 : M.lt β γ) : M.lt α γ := by
  rcases h1 with h | rfl
  · exact M.lt_trans h h2
  · exact h2

private lemma ord_le_trans (M : OrdinalModel) {α β γ : M.Ord}
    (h1 : M.le α β) (h2 : M.le β γ) : M.le α γ := by
  rcases h1 with h1 | rfl
  · exact Or.inl (ord_lt_of_lt_of_le M h1 h2)
  · exact h2

private lemma ord_not_lt_zero (M : OrdinalModel) (α : M.Ord) : ¬ M.lt α M.zero := by
  intro h
  rcases M.zero_le α with rfl | h0
  · exact M.lt_irrefl _ h
  · exact M.lt_irrefl _ (M.lt_trans h0 h)

private lemma ord_succ_inj (M : OrdinalModel) {α β : M.Ord} (h : M.succ α = M.succ β) : α = β := by
  rcases M.lt_trichotomy α β with h1 | h2 | h3
  · rcases M.succ_le_of_lt h1 with h1' | h1'
    · rw [h] at h1'; exact (M.lt_irrefl _ (h1' ▸ M.lt_succ β)).elim
    · rw [h] at h1'; exact (M.lt_irrefl _ (M.lt_trans h1' (M.lt_succ β))).elim
  · exact h2
  · rcases M.succ_le_of_lt h3 with h3' | h3'
    · rw [← h] at h3'; exact (M.lt_irrefl _ (h3' ▸ M.lt_succ α)).elim
    · rw [← h] at h3'; exact (M.lt_irrefl _ (M.lt_trans h3' (M.lt_succ α))).elim

private lemma ord_cases (M : OrdinalModel) (α : M.Ord) :
    α = M.zero ∨ (∃ β, α = M.succ β) ∨ M.IsLimit α := by
  by_cases h0 : α = M.zero
  · exact Or.inl h0
  · by_cases hs : ∃ β, α = M.succ β
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨h0, fun β h => hs ⟨β, h⟩⟩)

private lemma moveHead_det (M : OrdinalModel) (d : MoveDir) (ξ ξ₁ ξ₂ : M.Ord)
    (h1 : MoveHead M d ξ ξ₁) (h2 : MoveHead M d ξ ξ₂) : ξ₁ = ξ₂ := by
  cases d with
  | stay => rw [h1, h2]
  | right => rw [h1, h2]
  | left =>
    rcases h1 with ⟨β₁, hξ1, rfl⟩ | ⟨hno1, rfl⟩
    · rcases h2 with ⟨β₂, hξ2, rfl⟩ | ⟨hno2, _⟩
      · exact ord_succ_inj M (hξ1.symm.trans hξ2)
      · exact (hno2 ξ₁ hξ1).elim
    · rcases h2 with ⟨β₂, hξ2, _⟩ | ⟨_, rfl⟩
      · exact (hno1 β₂ hξ2).elim
      · rfl

private lemma isLimInf_unique {M : OrdinalModel} {X : Type} {ltX : X → X → Prop}
    (hirrefl : ∀ x, ¬ ltX x x)
    (htrans : ∀ {x y z}, ltX x y → ltX y z → ltX x z)
    (htrich : ∀ x y, ltX x y ∨ x = y ∨ ltX y x)
    {lim : M.Ord} {f g : M.Ord → X} {v₁ v₂ : X}
    (hfg : ∀ τ, M.lt τ lim → f τ = g τ)
    (h1 : IsLimInf M ltX lim f v₁) (h2 : IsLimInf M ltX lim g v₂) : v₁ = v₂ := by
  rcases htrich v₁ v₂ with hlt | heq | hgt
  · rcases h2.1 v₁ hlt with ⟨α, hα, hgt_g⟩
    rcases h1.2 α hα with ⟨τ, hατ, hτlim, hle_f⟩
    have h1' : ltX v₁ (g τ) := hgt_g τ hατ hτlim
    rw [← hfg τ hτlim] at h1'
    rcases hle_f with hlt_f | heq_f
    · exact (hirrefl _ (htrans h1' hlt_f)).elim
    · rw [heq_f] at h1'; exact (hirrefl _ h1').elim
  · exact heq
  · rcases h1.1 v₂ hgt with ⟨α, hα, hgt_f⟩
    rcases h2.2 α hα with ⟨τ, hατ, hτlim, hle_g⟩
    have h1' : ltX v₂ (f τ) := hgt_f τ hατ hτlim
    rw [hfg τ hτlim] at h1'
    rcases hle_g with hlt_g | heq_g
    · exact (hirrefl _ (htrans h1' hlt_g)).elim
    · rw [heq_g] at h1'; exact (hirrefl _ h1').elim

private lemma boolLt_irrefl (a : Bool) : ¬ BoolLt a a := by
  rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2

private lemma boolLt_trans {a b c : Bool} (h1 : BoolLt a b) (h2 : BoolLt b c) : BoolLt a c :=
  ⟨h1.1, h2.2⟩

private lemma boolLt_trich (a b : Bool) : BoolLt a b ∨ a = b ∨ BoolLt b a := by
  cases a <;> cases b
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl rfl)

/-! ### Part 1: Determinism of `OTMKleeneT` -/

private lemma kleeneT_det (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H₁ H₂ : OTMTranscript M) (h1 : OTMKleeneT M P α H₁) (h2 : OTMKleeneT M P α H₂) :
    H₁.haltTime = H₂.haltTime ∧
    ∀ τ, M.le τ H₁.haltTime →
      H₁.state τ = H₂.state τ ∧
      H₁.head τ = H₂.head τ ∧
      ∀ ξ, H₁.tape τ ξ = H₂.tape τ ξ := by
  have hagree : ∀ τ, M.le τ H₁.haltTime → M.le τ H₂.haltTime →
      H₁.state τ = H₂.state τ ∧ H₁.head τ = H₂.head τ ∧ ∀ ξ, H₁.tape τ ξ = H₂.tape τ ξ := by
    intro τ
    induction τ using M.wf.induction with
    | h τ ih =>
      intro hτ1 hτ2
      rcases ord_cases M τ with rfl | ⟨β, rfl⟩ | hlim
      · refine ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, fun ξ => ?_⟩
        have e1 := h1.2.2.1 ξ
        have e2 := h2.2.2.1 ξ
        cases h1b : H₁.tape M.zero ξ <;> cases h2b : H₂.tape M.zero ξ
        · rfl
        · exfalso; exact Bool.false_ne_true (h1b.symm.trans (e1.mpr (e2.mp h2b)))
        · exfalso; exact Bool.false_ne_true (h2b.symm.trans (e2.mpr (e1.mp h1b)))
        · rfl
      · have hβ1 : M.lt β H₁.haltTime := ord_lt_of_lt_of_le M (M.lt_succ β) hτ1
        have hβ2 : M.lt β H₂.haltTime := ord_lt_of_lt_of_le M (M.lt_succ β) hτ2
        rcases ih β (M.lt_succ β) (Or.inl hβ1) (Or.inl hβ2) with ⟨hs, hh, ht⟩
        have step1 := h1.2.2.2.2.2.1 β hβ1
        have step2 := h2.2.2.2.2.2.1 β hβ2
        have hinstr : P.step (H₁.state β) (H₁.tape β (H₁.head β)) =
            P.step (H₂.state β) (H₂.tape β (H₂.head β)) := by
          rw [hs, hh, ht (H₂.head β)]
        refine ⟨?_, ?_, fun ξ => ?_⟩
        · rw [step1.1, step2.1, hinstr]
        · rw [← hinstr] at step2
          rw [← hh] at step2
          exact moveHead_det M _ _ _ _ step1.2.1 step2.2.1
        · by_cases hξ : ξ = H₁.head β
          · subst hξ
            rw [step1.2.2.1, hinstr, hh, step2.2.2.1]
          · have hξ2 : ξ ≠ H₂.head β := by rwa [← hh]
            rw [step1.2.2.2 ξ hξ, step2.2.2.2 ξ hξ2, ht ξ]
      · have lim1 := h1.2.2.2.2.2.2 τ hlim hτ1
        have lim2 := h2.2.2.2.2.2.2 τ hlim hτ2
        have hprev : ∀ σ, M.lt σ τ →
            H₁.state σ = H₂.state σ ∧ H₁.head σ = H₂.head σ ∧ ∀ ξ, H₁.tape σ ξ = H₂.tape σ ξ :=
          fun σ hστ => ih σ hστ (Or.inl (ord_lt_of_lt_of_le M hστ hτ1)) (Or.inl (ord_lt_of_lt_of_le M hστ hτ2))
        refine ⟨?_, ?_, fun ξ => ?_⟩
        · exact isLimInf_unique Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy
            (fun σ hσ => (hprev σ hσ).1) lim1.1 lim2.1
        · exact isLimInf_unique M.lt_irrefl M.lt_trans M.lt_trichotomy
            (fun σ hσ => (hprev σ hσ).2.1) lim1.2.1 lim2.2.1
        · exact isLimInf_unique boolLt_irrefl boolLt_trans boolLt_trich
            (fun σ hσ => (hprev σ hσ).2.2 ξ) (lim1.2.2 ξ) (lim2.2.2 ξ)
  have hhalt : H₁.haltTime = H₂.haltTime := by
    rcases M.lt_trichotomy H₁.haltTime H₂.haltTime with hlt | heq | hgt
    · exfalso
      have hs := (hagree H₁.haltTime (Or.inr rfl) (Or.inl hlt)).1
      have hlt' := h2.2.2.2.1 H₁.haltTime hlt
      have hge := h1.2.2.2.2.1
      omega
    · exact heq
    · exfalso
      have hs := (hagree H₂.haltTime (Or.inl hgt) (Or.inr rfl)).1
      have hlt' := h1.2.2.2.1 H₂.haltTime hgt
      have hge := h2.2.2.2.2.1
      omega
  exact ⟨hhalt, fun τ hτ => hagree τ hτ (hhalt ▸ hτ)⟩

/-! ### Part 2: Absoluteness across Initial-Segment Embeddings -/

private lemma emb_inj {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {α β : M₁.Ord} (h : e.toFun α = e.toFun β) : α = β := by
  rcases M₁.lt_trichotomy α β with h1 | h2 | h3
  · exact (M₂.lt_irrefl _ (h ▸ e.map_lt h1)).elim
  · exact h2
  · exact (M₂.lt_irrefl _ (h ▸ e.map_lt h3)).elim

private lemma emb_le {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {α β : M₁.Ord} (h : M₁.le α β) : M₂.le (e.toFun α) (e.toFun β) := by
  rcases h with h | rfl
  · exact Or.inl (e.map_lt h)
  · exact Or.inr rfl

private lemma emb_isLimit {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {lim : M₁.Ord} (hlim : M₁.IsLimit lim) : M₂.IsLimit (e.toFun lim) := by
  refine ⟨fun h0 => hlim.1 (emb_inj e (h0.trans e.map_zero.symm)), fun y hy => ?_⟩
  have hlt : M₂.lt y (e.toFun lim) := hy ▸ M₂.lt_succ y
  rcases e.downward_closed lim y hlt with ⟨β, _, rfl⟩
  exact hlim.2 β (emb_inj e (hy.trans (e.map_succ β).symm))

private lemma emb_moveHead {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    (d : MoveDir) {ξ ξ' : M₁.Ord} (h : MoveHead M₁ d ξ ξ') :
    MoveHead M₂ d (e.toFun ξ) (e.toFun ξ') := by
  cases d with
  | stay => exact congrArg e.toFun h
  | right => rw [h, e.map_succ]; rfl
  | left =>
    rcases h with ⟨β, rfl, rfl⟩ | ⟨hno, rfl⟩
    · exact Or.inl ⟨e.toFun ξ', e.map_succ ξ', rfl⟩
    · refine Or.inr ⟨fun y hy => ?_, e.map_zero⟩
      have hlt : M₂.lt y (e.toFun ξ) := hy ▸ M₂.lt_succ y
      rcases e.downward_closed ξ y hlt with ⟨β, _, rfl⟩
      exact hno β (emb_inj e (hy.trans (e.map_succ β).symm))

private lemma emb_isLimInf_general {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {X : Type} {ltX : X → X → Prop} {lim : M₁.Ord}
    {f₁ : M₁.Ord → X} {f₂ : M₂.Ord → X} {v : X}
    (heq : ∀ τ, M₁.lt τ lim → f₁ τ = f₂ (e.toFun τ))
    (h1 : IsLimInf M₁ ltX lim f₁ v) :
    IsLimInf M₂ ltX (e.toFun lim) f₂ v := by
  constructor
  · intro u hu
    rcases h1.1 u hu with ⟨α, hα, hgt⟩
    refine ⟨e.toFun α, e.map_lt hα, fun y hαy hylim => ?_⟩
    rcases e.downward_closed lim y hylim with ⟨τ, hτlim, rfl⟩
    have hατ : M₁.le α τ := by
      rcases M₁.lt_trichotomy α τ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hlt := e.map_lt h
        rcases hαy with h1' | h1'
        · exact M₂.lt_irrefl _ (M₂.lt_trans h1' hlt)
        · rw [h1'] at hlt; exact M₂.lt_irrefl _ hlt
    rw [← heq τ hτlim]
    exact hgt τ hατ hτlim
  · intro y hylim
    rcases e.downward_closed lim y hylim with ⟨α, hαlim, rfl⟩
    rcases h1.2 α hαlim with ⟨τ, hατ, hτlim, hle⟩
    refine ⟨e.toFun τ, emb_le e hατ, e.map_lt hτlim, ?_⟩
    rw [← heq τ hτlim]
    exact hle

private lemma emb_isLimInf_ord {M₁ M₂ : OrdinalModel} (e : OrdinalEmbedding M₁ M₂)
    {lim : M₁.Ord} {f₁ : M₁.Ord → M₁.Ord} {f₂ : M₂.Ord → M₂.Ord} {v : M₁.Ord}
    (heq : ∀ τ, M₁.lt τ lim → e.toFun (f₁ τ) = f₂ (e.toFun τ))
    (h1 : IsLimInf M₁ M₁.lt lim f₁ v) :
    IsLimInf M₂ M₂.lt (e.toFun lim) f₂ (e.toFun v) := by
  constructor
  · intro u hu
    rcases e.downward_closed v u hu with ⟨u₁, hu₁, rfl⟩
    rcases h1.1 u₁ hu₁ with ⟨α, hα, hgt⟩
    refine ⟨e.toFun α, e.map_lt hα, fun y hαy hylim => ?_⟩
    rcases e.downward_closed lim y hylim with ⟨τ, hτlim, rfl⟩
    have hατ : M₁.le α τ := by
      rcases M₁.lt_trichotomy α τ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hlt := e.map_lt h
        rcases hαy with h1' | h1'
        · exact M₂.lt_irrefl _ (M₂.lt_trans h1' hlt)
        · rw [h1'] at hlt; exact M₂.lt_irrefl _ hlt
    rw [← heq τ hτlim]
    exact e.map_lt (hgt τ hατ hτlim)
  · intro y hylim
    rcases e.downward_closed lim y hylim with ⟨α, hαlim, rfl⟩
    rcases h1.2 α hαlim with ⟨τ, hατ, hτlim, hle⟩
    refine ⟨e.toFun τ, emb_le e hατ, e.map_lt hτlim, ?_⟩
    rw [← heq τ hτlim]
    rcases hle with h | h
    · exact Or.inl (e.map_lt h)
    · exact Or.inr (congrArg e.toFun h)

private lemma kleeneT_absolute (M₁ M₂ : OrdinalModel) (e : OrdinalEmbedding M₁ M₂)
    (P : OTMProgram) (α : M₁.Ord) (H₁ : OTMTranscript M₁) (H₂ : OTMTranscript M₂)
    (h1 : OTMKleeneT M₁ P α H₁) (h2 : OTMKleeneT M₂ P (e.toFun α) H₂) :
    e.toFun H₁.haltTime = H₂.haltTime ∧
    H₁.state H₁.haltTime = H₂.state H₂.haltTime ∧
    e.toFun (H₁.head H₁.haltTime) = H₂.head H₂.haltTime := by
  have hagree : ∀ τ, M₁.le τ H₁.haltTime → M₂.le (e.toFun τ) H₂.haltTime →
      H₁.state τ = H₂.state (e.toFun τ) ∧
      e.toFun (H₁.head τ) = H₂.head (e.toFun τ) ∧
      (∀ ξ, H₁.tape τ ξ = H₂.tape (e.toFun τ) (e.toFun ξ)) ∧
      (∀ y, (∀ ξ, e.toFun ξ ≠ y) → H₂.tape (e.toFun τ) y = false) := by
    intro τ
    induction τ using M₁.wf.induction with
    | h τ ih =>
      intro hτ1 hτ2
      rcases ord_cases M₁ τ with rfl | ⟨β, rfl⟩ | hlim
      · rw [e.map_zero]
        refine ⟨h1.1.trans h2.1.symm, (congrArg e.toFun h1.2.1).trans (e.map_zero.trans h2.2.1.symm),
          fun ξ => ?_, fun y hy => ?_⟩
        · have e1 := h1.2.2.1 ξ
          have e2 := h2.2.2.1 (e.toFun ξ)
          cases hb1 : H₁.tape M₁.zero ξ <;> cases hb2 : H₂.tape M₂.zero (e.toFun ξ)
          · rfl
          · exfalso; exact Bool.false_ne_true (hb1.symm.trans (e1.mpr (emb_inj e (e2.mp hb2))))
          · exfalso; exact Bool.false_ne_true (hb2.symm.trans (e2.mpr (congrArg e.toFun (e1.mp hb1))))
          · rfl
        · cases hb2 : H₂.tape M₂.zero y
          · rfl
          · exfalso; exact hy α ((h2.2.2.1 y).mp hb2).symm
      · have hβ1 : M₁.lt β H₁.haltTime := ord_lt_of_lt_of_le M₁ (M₁.lt_succ β) hτ1
        have hβ2 : M₂.lt (e.toFun β) H₂.haltTime :=
          ord_lt_of_lt_of_le M₂ (e.map_lt (M₁.lt_succ β)) hτ2
        rcases ih β (M₁.lt_succ β) (Or.inl hβ1) (Or.inl hβ2) with ⟨hs, hh, ht, hout⟩
        have step1 := h1.2.2.2.2.2.1 β hβ1
        have step2 := h2.2.2.2.2.2.1 (e.toFun β) hβ2
        have hinstr : P.step (H₁.state β) (H₁.tape β (H₁.head β)) =
            P.step (H₂.state (e.toFun β)) (H₂.tape (e.toFun β) (H₂.head (e.toFun β))) := by
          rw [hs, ← hh, ht (H₁.head β)]
        rw [e.map_succ]
        refine ⟨?_, ?_, fun ξ => ?_, fun y hy => ?_⟩
        · rw [step1.1, step2.1, hinstr]
        · have hm1 := emb_moveHead e _ step1.2.1
          rw [hinstr, hh] at hm1
          exact moveHead_det M₂ _ _ _ _ hm1 step2.2.1
        · by_cases hξ : ξ = H₁.head β
          · subst hξ
            rw [step1.2.2.1, hinstr, hh, step2.2.2.1]
          · have hξ2 : e.toFun ξ ≠ H₂.head (e.toFun β) := by
              rw [← hh]; exact fun heq => hξ (emb_inj e heq)
            rw [step1.2.2.2 ξ hξ, step2.2.2.2 (e.toFun ξ) hξ2, ht ξ]
        · have hy2 : y ≠ H₂.head (e.toFun β) := by
            rw [← hh]; exact fun heq => hy (H₁.head β) heq.symm
          rw [step2.2.2.2 y hy2, hout y hy]
      · have lim1 := h1.2.2.2.2.2.2 τ hlim hτ1
        have lim2 := h2.2.2.2.2.2.2 (e.toFun τ) (emb_isLimit e hlim) hτ2
        have hprev : ∀ σ, M₁.lt σ τ →
            H₁.state σ = H₂.state (e.toFun σ) ∧
            e.toFun (H₁.head σ) = H₂.head (e.toFun σ) ∧
            (∀ ξ, H₁.tape σ ξ = H₂.tape (e.toFun σ) (e.toFun ξ)) ∧
            (∀ y, (∀ ξ, e.toFun ξ ≠ y) → H₂.tape (e.toFun σ) y = false) :=
          fun σ hστ => ih σ hστ (Or.inl (ord_lt_of_lt_of_le M₁ hστ hτ1))
            (Or.inl (ord_lt_of_lt_of_le M₂ (e.map_lt hστ) hτ2))
        refine ⟨?_, ?_, fun ξ => ?_, fun y hy => ?_⟩
        · have hlim1' := emb_isLimInf_general e (fun σ hσ => (hprev σ hσ).1) lim1.1
          exact isLimInf_unique Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy
            (fun _ _ => rfl) hlim1' lim2.1
        · have hlim1' := emb_isLimInf_ord e (fun σ hσ => (hprev σ hσ).2.1) lim1.2.1
          exact isLimInf_unique M₂.lt_irrefl M₂.lt_trans M₂.lt_trichotomy
            (fun _ _ => rfl) hlim1' lim2.2.1
        · have hlim1' := emb_isLimInf_general e (f₂ := fun σ => H₂.tape σ (e.toFun ξ))
            (fun σ hσ => (hprev σ hσ).2.2.1 ξ) (lim1.2.2 ξ)
          exact isLimInf_unique boolLt_irrefl boolLt_trans boolLt_trich
            (fun _ _ => rfl) hlim1' (lim2.2.2 (e.toFun ξ))
        · have hconst : IsLimInf M₂ BoolLt (e.toFun τ) (fun s => H₂.tape s y) false := by
            refine ⟨fun _ hu => (Bool.false_ne_true hu.2).elim, fun s hs => ?_⟩
            rcases e.downward_closed τ s hs with ⟨σ, hστ, rfl⟩
            exact ⟨e.toFun σ, Or.inr rfl, hs, Or.inr ((hprev σ hστ).2.2.2 y hy)⟩
          exact (isLimInf_unique boolLt_irrefl boolLt_trans boolLt_trich
            (fun _ _ => rfl) hconst (lim2.2.2 y)).symm
  have hhalt : e.toFun H₁.haltTime = H₂.haltTime := by
    rcases M₂.lt_trichotomy (e.toFun H₁.haltTime) H₂.haltTime with hlt | heq | hgt
    · exfalso
      have hs := (hagree H₁.haltTime (Or.inr rfl) (Or.inl hlt)).1
      have hlt2 := h2.2.2.2.1 (e.toFun H₁.haltTime) hlt
      have hge1 := h1.2.2.2.2.1
      omega
    · exact heq
    · exfalso
      rcases e.downward_closed H₁.haltTime H₂.haltTime hgt with ⟨σ, hσ, hσeq⟩
      have hs := (hagree σ (Or.inl hσ) (Or.inr hσeq)).1
      have hlt1 := h1.2.2.2.1 σ hσ
      have hge2 := h2.2.2.2.2.1
      rw [hσeq] at hs
      omega
  have hfin := hagree H₁.haltTime (Or.inr rfl) (Or.inr hhalt)
  rw [hhalt] at hfin
  exact ⟨hhalt, hfin.1, hfin.2.1⟩

/-! ### Part 3: Ordinal Kleene Hierarchy and Strictness -/

private lemma kleeneT_haltTime_not_limit (M : OrdinalModel) (P : OTMProgram) (α : M.Ord)
    (H : OTMTranscript M) (h : OTMKleeneT M P α H) : ¬ M.IsLimit H.haltTime := by
  intro hlim
  have hge : P.numStates ≤ H.state H.haltTime := h.2.2.2.2.1
  have hlim_st := (h.2.2.2.2.2.2 H.haltTime hlim (Or.inr rfl)).1
  by_cases h0 : P.numStates = 0
  · have hlt := h.2.2.2.1 M.zero (by
      rcases M.zero_le H.haltTime with heq | hlt
      · exact (hlim.1 heq).elim
      · exact hlt)
    omega
  · have hlt_u : P.numStates - 1 < H.state H.haltTime := by omega
    rcases hlim_st.1 (P.numStates - 1) hlt_u with ⟨β, hβ, hgt⟩
    have hlt_β := h.2.2.2.1 β hβ
    have hgt_β : P.numStates - 1 < H.state β := hgt β (Or.inr rfl) hβ
    omega

private lemma isLimInf_const (M : OrdinalModel) {X : Type} {ltX : X → X → Prop}
    (lim : M.Ord) (hlim : M.IsLimit lim) (c : X) :
    IsLimInf M ltX lim (fun _ => c) c := by
  constructor
  · intro u hu
    refine ⟨M.zero, ?_, fun _ _ _ => hu⟩
    rcases M.zero_le lim with h | h
    · exact (hlim.1 h).elim
    · exact h
  · intro α hα
    exact ⟨α, Or.inr rfl, hα, Or.inr rfl⟩

private lemma otm_complement (M : OrdinalModel) (S : M.Ord → Prop)
    (hS : OTMDecidable M S) : OTMDecidable M (fun α => ¬ S α) := by
  classical
  rcases hS with ⟨P, hP⟩
  by_cases h0 : P.numStates = 0
  · refine ⟨⟨1, fun _ _ => ⟨false, MoveDir.stay, 2⟩⟩, fun α => ?_⟩
    rcases hP α with ⟨H, hH, hiff⟩
    have hSα : S α := by
      apply hiff.mp
      rcases ord_cases M H.haltTime with hht0 | ⟨β, hht⟩ | hlim
      · rw [hht0, hH.1, h0]
      · have hlt := hH.2.2.2.1 β (hht ▸ M.lt_succ β); omega
      · exact (kleeneT_haltTime_not_limit M P α H hH hlim).elim
    let H' : OTMTranscript M :=
      { haltTime := M.succ M.zero
        state := fun τ => if τ = M.zero then 0 else 2
        head := fun _ => M.zero
        tape := fun τ ξ => if τ = M.zero then decide (ξ = α) else if ξ = M.zero then false else decide (ξ = α) }
    refine ⟨H', ?_, ?_⟩
    · refine ⟨by simp [H'], by simp [H'], fun ξ => by simp [H'], fun τ hτ => ?_, by
        have hne : M.succ M.zero ≠ M.zero := fun h => M.lt_irrefl _ (h ▸ M.lt_succ M.zero)
        simp [H', hne], fun τ hτ => ?_, fun lim hlim hle => ?_⟩
      · have hτ0 : τ = M.zero := by
          rcases M.zero_le τ with rfl | hlt
          · rfl
          · rcases M.succ_le_of_lt hlt with heq | hlt2
            · exact (M.lt_irrefl _ (heq ▸ hτ)).elim
            · exact (M.lt_irrefl _ (M.lt_trans hlt2 hτ)).elim
        simp [H', hτ0]
      · have hτ0 : τ = M.zero := by
          rcases M.zero_le τ with rfl | hlt
          · rfl
          · rcases M.succ_le_of_lt hlt with heq | hlt2
            · exact (M.lt_irrefl _ (heq ▸ hτ)).elim
            · exact (M.lt_irrefl _ (M.lt_trans hlt2 hτ)).elim
        subst hτ0
        have hne : M.succ M.zero ≠ M.zero := fun h => M.lt_irrefl _ (h ▸ M.lt_succ M.zero)
        refine ⟨by simp [H', hne], rfl, by simp [H', hne], fun ξ hξ => by simp [H', hne, hξ]⟩
      · exfalso
        rcases M.zero_le lim with heq | hlt
        · exact hlim.1 heq
        · rcases M.succ_le_of_lt hlt with heq | hlt2
          · exact hlim.2 M.zero heq.symm
          · rcases hle with hle | heq
            · exact M.lt_irrefl _ (M.lt_trans hlt2 hle)
            · exact hlim.2 M.zero heq
    · have hne : M.succ M.zero ≠ M.zero := fun h => M.lt_irrefl _ (h ▸ M.lt_succ M.zero)
      simp [H', hne, hSα]
  · let P' : OTMProgram :=
      { numStates := P.numStates
        step := fun s b =>
          let instr := P.step s b
          if instr.nextState < P.numStates then instr
          else if instr.nextState = P.numStates then ⟨instr.write, instr.dir, P.numStates + 1⟩
          else ⟨instr.write, instr.dir, P.numStates⟩ }
    refine ⟨P', fun α => ?_⟩
    rcases hP α with ⟨H, hH, hiff⟩
    have hne0 : H.haltTime ≠ M.zero := by
      intro hz
      have hge := hH.2.2.2.2.1
      rw [hz, hH.1] at hge
      omega
    let H' : OTMTranscript M :=
      { haltTime := H.haltTime
        state := fun τ =>
          if τ = H.haltTime then
            if H.state H.haltTime = P.numStates then P.numStates + 1 else P.numStates
          else H.state τ
        head := H.head
        tape := H.tape }
    refine ⟨H', ?_, ?_⟩
    · refine ⟨by simp [H', hne0.symm, hH.1], hH.2.1, hH.2.2.1, fun τ hτ => ?_, ?_, fun τ hτ => ?_, fun lim hlim hle => ?_⟩
      · have hne : τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hτ)
        simp [H', hne]; exact hH.2.2.2.1 τ hτ
      · simp only [H', ↓reduceIte, P']; split <;> omega
      · have hne : τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hτ)
        have stepH := hH.2.2.2.2.2.1 τ hτ
        rcases M.succ_le_of_lt hτ with heq | hlt
        · -- M.succ τ = H.haltTime
          have hge : P.numStates ≤ (P.step (H.state τ) (H.tape τ (H.head τ))).nextState := by
            rw [← stepH.1, heq]; exact hH.2.2.2.2.1
          have hnotlt : ¬ (P.step (H.state τ) (H.tape τ (H.head τ))).nextState < P.numStates := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [H', heq, hne, ↓reduceIte, P', hnotlt]
            rw [← heq, stepH.1]
            split <;> rfl
          · simp only [H', hne, ↓reduceIte, P', hnotlt]
            split <;> exact stepH.2.1
          · simp only [H', hne, ↓reduceIte, P', hnotlt]
            split <;> exact stepH.2.2.1
          · exact stepH.2.2.2
        · -- M.succ τ < H.haltTime
          have hne' : M.succ τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hlt)
          have hlt' : (P.step (H.state τ) (H.tape τ (H.head τ))).nextState < P.numStates := by
            rw [← stepH.1]; exact hH.2.2.2.1 (M.succ τ) hlt
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [H', hne, hne', ↓reduceIte, P', hlt']; exact stepH.1
          · simp only [H', hne, ↓reduceIte, P', hlt']; exact stepH.2.1
          · simp only [H', hne, ↓reduceIte, P', hlt']; exact stepH.2.2.1
          · exact stepH.2.2.2
      · have hne_lim : lim ≠ H.haltTime := fun h => kleeneT_haltTime_not_limit M P α H hH (h ▸ hlim)
        have hlim_lt : M.lt lim H.haltTime := by
          rcases hle with h | h
          · exact h
          · exact (hne_lim h).elim
        have limH := hH.2.2.2.2.2.2 lim hlim hle
        refine ⟨?_, limH.2.1, limH.2.2⟩
        have hst_lim : H'.state lim = H.state lim := by simp [H', hne_lim]
        rw [hst_lim]
        have heq_lt : ∀ σ, M.lt σ lim → H'.state σ = H.state σ := fun σ hσ => by
          have hne_σ : σ ≠ H.haltTime := fun h => M.lt_irrefl _ (M.lt_trans (h ▸ hσ) hlim_lt)
          simp [H', hne_σ]
        constructor
        · intro u hu
          rcases limH.1.1 u hu with ⟨β, hβ, hgt⟩
          exact ⟨β, hβ, fun σ hβσ hσlim => by rw [heq_lt σ hσlim]; exact hgt σ hβσ hσlim⟩
        · intro β hβ
          rcases limH.1.2 β hβ with ⟨σ, hβσ, hσlim, hle_σ⟩
          exact ⟨σ, hβσ, hσlim, by rw [heq_lt σ hσlim]; exact hle_σ⟩
    · simp only [H', ↓reduceIte, P']
      split
      · rename_i heq
        constructor
        · intro h; omega
        · intro hns; exact (hns (hiff.mp heq)).elim
      · rename_i hne
        exact ⟨fun _ hSα => hne (hiff.mpr hSα), fun _ => rfl⟩

private lemma otm_semiDecidable_of_decidable (M : OrdinalModel) (S : M.Ord → Prop)
    (hS : OTMDecidable M S) : OTMSemiDecidable M S := by
  classical
  rcases hS with ⟨P, hP⟩
  by_cases h0 : P.numStates = 0
  · refine ⟨P, fun α => ?_⟩
    rcases hP α with ⟨H, hH, hiff⟩
    have hSα : S α := by
      apply hiff.mp
      rcases ord_cases M H.haltTime with hht0 | ⟨β, hht⟩ | hlim
      · rw [hht0, hH.1, h0]
      · have hlt := hH.2.2.2.1 β (hht ▸ M.lt_succ β); omega
      · exact (kleeneT_haltTime_not_limit M P α H hH hlim).elim
    exact ⟨fun _ => ⟨H, hH⟩, fun _ => hSα⟩
  · let Q : OTMProgram :=
      { numStates := P.numStates + 1
        step := fun s b =>
          if s < P.numStates then
            let instr := P.step s b
            if instr.nextState < P.numStates then instr
            else if instr.nextState = P.numStates then ⟨instr.write, instr.dir, P.numStates + 1⟩
            else ⟨instr.write, instr.dir, P.numStates⟩
          else ⟨false, MoveDir.stay, P.numStates⟩ }
    refine ⟨Q, fun α => ?_⟩
    rcases hP α with ⟨H, hH, hiff⟩
    have hne0 : H.haltTime ≠ M.zero := by
      intro hz; have hge := hH.2.2.2.2.1; rw [hz, hH.1] at hge; omega
    constructor
    · intro hSα
      have hacc : H.state H.haltTime = P.numStates := hiff.mpr hSα
      let H' : OTMTranscript M :=
        { haltTime := H.haltTime
          state := fun τ => if τ = H.haltTime then P.numStates + 1 else H.state τ
          head := H.head
          tape := H.tape }
      refine ⟨H', by simp [H', hne0.symm, hH.1], hH.2.1, hH.2.2.1, fun τ hτ => ?_, ?_, fun τ hτ => ?_, fun lim hlim hle => ?_⟩
      · have hne : τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hτ)
        simp only [H', hne, ↓reduceIte, Q]; have := hH.2.2.2.1 τ hτ; omega
      · simp [H', Q]
      · have hne : τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hτ)
        have stepH := hH.2.2.2.2.2.1 τ hτ
        have hst : H'.state τ = H.state τ := by simp [H', hne]
        have hne : τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hτ)
        have hlt_s : H.state τ < P.numStates := hH.2.2.2.1 τ hτ
        rcases M.succ_le_of_lt hτ with heq | hlt
        · have heq_n : (P.step (H.state τ) (H.tape τ (H.head τ))).nextState = P.numStates := by
            rw [← stepH.1, heq, hacc]
          have hnotlt : ¬ (P.step (H.state τ) (H.tape τ (H.head τ))).nextState < P.numStates := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [H', heq, hne, Q, hlt_s, heq_n]
          · simp only [H', hne, ↓reduceIte, Q, hlt_s, heq_n, Nat.lt_irrefl]; exact stepH.2.1
          · simp only [H', hne, ↓reduceIte, Q, hlt_s, heq_n, Nat.lt_irrefl]; exact stepH.2.2.1
          · exact stepH.2.2.2
        · have hne' : M.succ τ ≠ H.haltTime := fun h => M.lt_irrefl _ (h ▸ hlt)
          have hlt' : (P.step (H.state τ) (H.tape τ (H.head τ))).nextState < P.numStates := by
            rw [← stepH.1]; exact hH.2.2.2.1 (M.succ τ) hlt
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [H', hne, hne', ↓reduceIte, Q, hlt_s, hlt']; exact stepH.1
          · simp only [H', hne, ↓reduceIte, Q, hlt_s, hlt']; exact stepH.2.1
          · simp only [H', hne, ↓reduceIte, Q, hlt_s, hlt']; exact stepH.2.2.1
          · exact stepH.2.2.2
      · have hne_lim : lim ≠ H.haltTime := fun h => kleeneT_haltTime_not_limit M P α H hH (h ▸ hlim)
        have hlim_lt : M.lt lim H.haltTime := by
          rcases hle with h | h; exact h; exact (hne_lim h).elim
        have limH := hH.2.2.2.2.2.2 lim hlim hle
        refine ⟨?_, limH.2.1, limH.2.2⟩
        have hst_lim : H'.state lim = H.state lim := by simp [H', hne_lim]
        rw [hst_lim]
        have heq_lt : ∀ σ, M.lt σ lim → H'.state σ = H.state σ := fun σ hσ => by
          have hne_σ : σ ≠ H.haltTime := fun h => M.lt_irrefl _ (M.lt_trans (h ▸ hσ) hlim_lt)
          simp [H', hne_σ]
        constructor
        · intro u hu
          rcases limH.1.1 u hu with ⟨β, hβ, hgt⟩
          exact ⟨β, hβ, fun σ hβσ hσlim => by rw [heq_lt σ hσlim]; exact hgt σ hβσ hσlim⟩
        · intro β hβ
          rcases limH.1.2 β hβ with ⟨σ, hβσ, hσlim, hle_σ⟩
          exact ⟨σ, hβσ, hσlim, by rw [heq_lt σ hσlim]; exact hle_σ⟩
    · rintro ⟨H', hH'⟩
      apply Classical.byContradiction
      intro hnotS
      have hrej : P.numStates < H.state H.haltTime := by
        have hge := hH.2.2.2.2.1
        have hne : H.state H.haltTime ≠ P.numStates := fun heq => hnotS (hiff.mp heq)
        omega
      -- Show H' agrees with H for all τ < H.haltTime, then H'.state τ = P.numStates for all H.haltTime ≤ τ ≤ H'.haltTime!
      have hlt_agree : ∀ τ, M.lt τ H.haltTime → M.le τ H'.haltTime →
          H'.state τ = H.state τ ∧ H'.head τ = H.head τ ∧ ∀ ξ, H'.tape τ ξ = H.tape τ ξ := by
        intro τ
        induction τ using M.wf.induction with
        | h τ ih =>
          intro hτ hτ'
          rcases ord_cases M τ with rfl | ⟨β, rfl⟩ | hlim
          · refine ⟨hH'.1.trans hH.1.symm, hH'.2.1.trans hH.2.1.symm, fun ξ => ?_⟩
            have e1 := hH'.2.2.1 ξ; have e2 := hH.2.2.1 ξ
            cases hb1 : H'.tape M.zero ξ <;> cases hb2 : H.tape M.zero ξ
            · rfl
            · exfalso; exact Bool.false_ne_true (hb1.symm.trans (e1.mpr (e2.mp hb2)))
            · exfalso; exact Bool.false_ne_true (hb2.symm.trans (e2.mpr (e1.mp hb1)))
            · rfl
          · have hβ : M.lt β H.haltTime := M.lt_trans (M.lt_succ β) hτ
            have hβ' : M.lt β H'.haltTime := ord_lt_of_lt_of_le M (M.lt_succ β) hτ'
            rcases ih β (M.lt_succ β) hβ (Or.inl hβ') with ⟨hs, hh, ht⟩
            have step1 := hH'.2.2.2.2.2.1 β hβ'
            have step2 := hH.2.2.2.2.2.1 β hβ
            have hlt_s : H.state β < P.numStates := hH.2.2.2.1 β hβ
            have hlt_n : (P.step (H.state β) (H.tape β (H.head β))).nextState < P.numStates := by
              rw [← step2.1]; exact hH.2.2.2.1 (M.succ β) hτ
            have hinstr : Q.step (H'.state β) (H'.tape β (H'.head β)) =
                P.step (H.state β) (H.tape β (H.head β)) := by
              rw [hs, hh, ht (H.head β)]; simp [Q, hlt_s, hlt_n]
            refine ⟨?_, ?_, fun ξ => ?_⟩
            · rw [step1.1, hinstr, step2.1]
            · rw [hinstr, hh] at step1; exact moveHead_det M _ _ _ _ step1.2.1 step2.2.1
            · by_cases hξ : ξ = H.head β
              · subst hξ; rw [← hh, step1.2.2.1, hinstr, hh, step2.2.2.1]
              · have hξ' : ξ ≠ H'.head β := by rwa [hh]
                rw [step1.2.2.2 ξ hξ', step2.2.2.2 ξ hξ, ht ξ]
          · have lim1 := hH'.2.2.2.2.2.2 τ hlim hτ'
            have lim2 := hH.2.2.2.2.2.2 τ hlim (Or.inl hτ)
            have hprev := fun σ hστ => ih σ hστ (M.lt_trans hστ hτ) (Or.inl (ord_lt_of_lt_of_le M hστ hτ'))
            exact ⟨isLimInf_unique Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy (fun σ hσ => (hprev σ hσ).1) lim1.1 lim2.1,
              isLimInf_unique M.lt_irrefl M.lt_trans M.lt_trichotomy (fun σ hσ => (hprev σ hσ).2.1) lim1.2.1 lim2.2.1,
              fun ξ => isLimInf_unique boolLt_irrefl boolLt_trans boolLt_trich (fun σ hσ => (hprev σ hσ).2.2 ξ) (lim1.2.2 ξ) (lim2.2.2 ξ)⟩
      -- H'.haltTime cannot be < H.haltTime
      have hle_halt : M.le H.haltTime H'.haltTime := by
        rcases M.lt_trichotomy H'.haltTime H.haltTime with hlt | heq | hgt
        · exfalso
          have hs := (hlt_agree H'.haltTime hlt (Or.inr rfl)).1
          have h1 := hH.2.2.2.1 H'.haltTime hlt
          have h2 := hH'.2.2.2.2.1
          simp only [Q] at h2; omega
        · exact Or.inr heq.symm
        · exact Or.inl hgt
      -- For all τ with H.haltTime ≤ τ ≤ H'.haltTime, H'.state τ = P.numStates
      have htrap : ∀ τ, M.le H.haltTime τ → M.le τ H'.haltTime → H'.state τ = P.numStates := by
        intro τ
        induction τ using M.wf.induction with
        | h τ ih =>
          intro hge hle
          rcases hge with hlt | rfl
          · rcases ord_cases M τ with rfl | ⟨β, rfl⟩ | hlim
            · exact (ord_not_lt_zero M H.haltTime hlt).elim
            · have hβ_ge : M.le H.haltTime β := by
                rcases M.lt_trichotomy H.haltTime β with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · rcases M.succ_le_of_lt h with heq | h2
                  · exact (M.lt_irrefl _ (heq ▸ hlt)).elim
                  · exact (M.lt_irrefl _ (M.lt_trans h2 hlt)).elim
              have hβ_lt : M.lt β H'.haltTime := ord_lt_of_lt_of_le M (M.lt_succ β) hle
              have hsβ := ih β (M.lt_succ β) hβ_ge (Or.inl hβ_lt)
              have step1 := hH'.2.2.2.2.2.1 β hβ_lt
              rw [step1.1, hsβ]; simp [Q]
            · have lim1 := (hH'.2.2.2.2.2.2 τ hlim hle).1
              have hconst : IsLimInf M Nat.lt τ H'.state P.numStates := by
                constructor
                · intro u hu
                  exact ⟨H.haltTime, hlt, fun σ hσ1 hσ2 => by
                    rw [ih σ hσ2 hσ1 (Or.inl (ord_lt_of_lt_of_le M hσ2 hle))]; exact hu⟩
                · intro α hα
                  rcases M.lt_trichotomy α H.haltTime with h | rfl | h
                  · exact ⟨H.haltTime, Or.inl h, hlt, Or.inr (ih H.haltTime hlt (Or.inr rfl) (Or.inl (ord_lt_of_lt_of_le M hlt hle)))⟩
                  · exact ⟨H.haltTime, Or.inr rfl, hlt, Or.inr (ih H.haltTime hlt (Or.inr rfl) (Or.inl (ord_lt_of_lt_of_le M hlt hle)))⟩
                  · exact ⟨α, Or.inr rfl, hα, Or.inr (ih α hα (Or.inl h) (Or.inl (ord_lt_of_lt_of_le M hα hle)))⟩
              exact isLimInf_unique Nat.lt_irrefl Nat.lt_trans Nat.lt_trichotomy (fun _ _ => rfl) lim1 hconst
          · -- τ = H.haltTime = M.succ β
            rcases ord_cases M H.haltTime with h0' | ⟨β, hβeq⟩ | hlim
            · exact (hne0 h0').elim
            · have hβ_lt : M.lt β H.haltTime := hβeq ▸ M.lt_succ β
              have hβ_lt' : M.lt β H'.haltTime := ord_lt_of_lt_of_le M hβ_lt hle_halt
              rcases hlt_agree β hβ_lt (Or.inl hβ_lt') with ⟨hs, hh, ht⟩
              have step1 := hH'.2.2.2.2.2.1 β hβ_lt'
              have step2 := hH.2.2.2.2.2.1 β hβ_lt
              have hlt_s : H.state β < P.numStates := hH.2.2.2.1 β hβ_lt
              have hgt_n : P.numStates < (P.step (H.state β) (H.tape β (H.head β))).nextState := by
                rw [← step2.1, ← hβeq]; exact hrej
              have hnotlt : ¬ (P.step (H.state β) (H.tape β (H.head β))).nextState < P.numStates := by omega
              have hneq : (P.step (H.state β) (H.tape β (H.head β))).nextState ≠ P.numStates := by omega
              rw [hβeq, step1.1, hs, hh, ht (H.head β)]
              simp [Q, hlt_s, hnotlt, hneq]
            · exact (kleeneT_haltTime_not_limit M P α H hH hlim).elim
      have hfin := htrap H'.haltTime hle_halt (Or.inr rfl)
      have hge := hH'.2.2.2.2.1
      simp only [Q] at hge
      omega

private lemma otm_hierarchy_part3 (M : OrdinalModel) :
    (∀ (S : M.Ord → Prop),
      OTMDecidable M S →
        OTMDecidable M (fun α => ¬ S α) ∧
        OTMSemiDecidable M S ∧
        OTMCoSemiDecidable M S) ∧
    (∀ (enum : M.Ord → OTMProgram),
      (∀ P, ∃ e, enum e = P) →
      ¬ OTMDecidable M (HaltsOnSelf M enum)) ∧
    (∀ (b : Bool) (n : Nat) (R : (Fin n → M.Ord) → Prop),
      (EvalQ M b n R ↔ EvalQ M (!b) (n + 1) (fun v => R (finTail v))) ∧
      (EvalQ M (!b) n (fun v => ¬ R v) → ¬ EvalQ M b n R)) := by
  have h1 : ∀ (S : M.Ord → Prop), OTMDecidable M S →
      OTMDecidable M (fun α => ¬ S α) ∧ OTMSemiDecidable M S ∧ OTMCoSemiDecidable M S := by
    intro S hS
    have hcomp := otm_complement M S hS
    have hsemi := otm_semiDecidable_of_decidable M S hS
    rcases otm_semiDecidable_of_decidable M (fun α => ¬ S α) hcomp with ⟨Q, hQ⟩
    refine ⟨hcomp, hsemi, ⟨Q, fun α => ?_⟩⟩
    constructor
    · intro hSα hH; exact (hQ α).mpr hH hSα
    · intro hno; exact Classical.byContradiction fun hns => hno ((hQ α).mp hns)
  refine ⟨h1, ?_, ?_⟩
  · intro enum hsurj hdec
    rcases (h1 _ hdec).2.2 with ⟨Q, hQ⟩
    rcases hsurj Q with ⟨e, he⟩
    have hiff := hQ e
    unfold HaltsOnSelf at hiff
    rw [he] at hiff
    have h1' : (∃ H, OTMKleeneT M Q e H) → False := fun h => hiff.mp h h
    exact h1' (hiff.mpr h1')
  · intro b n R
    constructor
    · cases b with
      | true =>
        simp only [Bool.not_true, EvalQ]
        have htail : ∀ (β : M.Ord) (v : Fin n → M.Ord), finTail (finCons β v) = v := fun _ _ => rfl
        simp only [htail]
        exact ⟨fun h _ => h, fun h => h M.zero⟩
      | false =>
        simp only [Bool.not_false, EvalQ]
        have htail : ∀ (β : M.Ord) (v : Fin n → M.Ord), finTail (finCons β v) = v := fun _ _ => rfl
        simp only [htail]
        exact ⟨fun h => ⟨M.zero, h⟩, fun ⟨_, h⟩ => h⟩
    · induction n generalizing b with
      | zero =>
        cases b <;> exact fun h1 h2 => h1 h2
      | succ n ih =>
        cases b with
        | true =>
          intro hall ⟨β, hex⟩
          exact ih false (fun v => R (finCons β v)) (hall β) hex
        | false =>
          rintro ⟨β, hex⟩ hall
          exact ih true (fun v => R (finCons β v)) hex (hall β)

/-! ### Part 4: Genuine Transfinite Witness in `ω + ω` -/

private def omegaPlusOmegaLt : Sum Nat Nat → Sum Nat Nat → Prop
  | Sum.inl a, Sum.inl b => a < b
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr a, Sum.inr b => a < b

private lemma omegaPlusOmega_wf : WellFounded omegaPlusOmegaLt := by
  refine ⟨fun x => ?_⟩
  cases x with
  | inl n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      refine Acc.intro (Sum.inl n) fun y hy => ?_
      cases y with
      | inl m => exact ih m hy
      | inr _ => exact hy.elim
  | inr n =>
    have hall_inl : ∀ m, Acc omegaPlusOmegaLt (Sum.inl m) := fun m => by
      induction m using Nat.strongRecOn with
      | ind m ih =>
        refine Acc.intro (Sum.inl m) fun y hy => ?_
        cases y with
        | inl k => exact ih k hy
        | inr _ => exact hy.elim
    induction n using Nat.strongRecOn with
    | ind n ih =>
      refine Acc.intro (Sum.inr n) fun y hy => ?_
      cases y with
      | inl m => exact hall_inl m
      | inr m => exact ih m hy

private def omegaPlusOmega : OrdinalModel where
  Ord := Sum Nat Nat
  lt := omegaPlusOmegaLt
  zero := Sum.inl 0
  succ := fun x => match x with | Sum.inl n => Sum.inl (n + 1) | Sum.inr n => Sum.inr (n + 1)
  lt_irrefl := fun x => by cases x <;> simp [omegaPlusOmegaLt]
  lt_trans := fun {a b c} h1 h2 => by
    cases a <;> cases b <;> cases c <;> simp [omegaPlusOmegaLt] at h1 h2 ⊢ <;> omega
  lt_trichotomy := fun a b => by
    cases a with
    | inl m =>
      cases b with
      | inl n =>
        rcases Nat.lt_trichotomy m n with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      | inr n => exact Or.inl trivial
    | inr m =>
      cases b with
      | inl n => exact Or.inr (Or.inr trivial)
      | inr n =>
        rcases Nat.lt_trichotomy m n with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
  wf := omegaPlusOmega_wf
  zero_le := fun x => by
    cases x with
    | inl n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (Nat.zero_lt_succ k)
    | inr _ => exact Or.inr trivial
  lt_succ := fun x => by cases x <;> exact Nat.lt_succ_self _
  succ_le_of_lt := fun {a b} h => by
    cases a with
    | inl m =>
      cases b with
      | inl n =>
        by_cases heq : m + 1 = n
        · exact Or.inl (congrArg Sum.inl heq)
        · exact Or.inr (by simp [omegaPlusOmegaLt] at h ⊢; omega)
      | inr n => exact Or.inr trivial
    | inr m =>
      cases b with
      | inl n => exact h.elim
      | inr n =>
        by_cases heq : m + 1 = n
        · exact Or.inl (congrArg Sum.inr heq)
        · exact Or.inr (by simp [omegaPlusOmegaLt] at h ⊢; omega)

private lemma part4_transfinite :
    ∃ (M : OrdinalModel) (lim : M.Ord) (P : OTMProgram) (H : OTMTranscript M),
      M.IsLimit lim ∧ OTMKleeneT M P lim H ∧ M.lt lim H.haltTime ∧ H.head H.haltTime = lim := by
  let lim : omegaPlusOmega.Ord := Sum.inr 0
  let P : OTMProgram :=
    { numStates := 1
      step := fun _ b => if b then ⟨true, MoveDir.stay, 1⟩ else ⟨false, MoveDir.right, 0⟩ }
  let H : OTMTranscript omegaPlusOmega :=
    { haltTime := Sum.inr 1
      state := fun τ => match τ with | Sum.inl _ => 0 | Sum.inr 0 => 0 | Sum.inr (_ + 1) => 1
      head := fun τ => match τ with | Sum.inl n => Sum.inl n | Sum.inr _ => lim
      tape := fun _ ξ => match ξ with | Sum.inr 0 => true | _ => false }
  refine ⟨omegaPlusOmega, lim, P, H, ?_, ?_, Nat.zero_lt_one, rfl⟩
  · refine ⟨(fun h => nomatch h), fun α h => ?_⟩
    cases α <;> simp [omegaPlusOmega, lim] at h
  · refine ⟨rfl, rfl, fun ξ => ?_, fun τ hτ => ?_, Nat.le_refl 1, fun τ hτ => ?_, fun l hl hle => ?_⟩
    · cases ξ with
      | inl _ => simp [H, lim]
      | inr n =>
        cases n with
        | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
        | succ k => exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => by dsimp [lim] at h; cases h⟩
    · cases τ with
      | inl _ => exact Nat.zero_lt_one
      | inr n =>
        have hn : n = 0 := by simp [omegaPlusOmega, omegaPlusOmegaLt, H] at hτ; omega
        subst hn; exact Nat.zero_lt_one
    · cases τ with
      | inl n =>
        refine ⟨by simp [H, P, omegaPlusOmega], by simp [H, P, MoveHead, omegaPlusOmega],
          by simp [H, P], fun ξ _ => rfl⟩
      | inr n =>
        have hn : n = 0 := by simp [omegaPlusOmega, omegaPlusOmegaLt, H] at hτ; omega
        subst hn
        refine ⟨by simp [H, P, lim, omegaPlusOmega], by simp [H, P, lim, MoveHead, omegaPlusOmega],
          by simp [H, P, lim], fun ξ _ => rfl⟩
    · have hl_eq : l = lim := by
        cases l with
        | inl n =>
          cases n with
          | zero => exact (hl.1 rfl).elim
          | succ k => exact (hl.2 (Sum.inl k) rfl).elim
        | inr n =>
          cases n with
          | zero => rfl
          | succ k => exact (hl.2 (Sum.inr k) rfl).elim
      subst hl_eq
      refine ⟨?_, ?_, fun ξ => ?_⟩
      · constructor
        · intro u hu; simp [H, lim] at hu
        · intro α hα
          cases α with
          | inl n => exact ⟨Sum.inl n, Or.inr rfl, trivial, Or.inr rfl⟩
          | inr n => exact (Nat.not_lt_zero n hα).elim
      · constructor
        · intro u hu
          cases u with
          | inl m =>
            refine ⟨Sum.inl (m + 1), trivial, fun τ hle' hlt' => ?_⟩
            cases τ with
            | inl n =>
              rcases hle' with h | h
              · exact Nat.lt_trans (Nat.lt_succ_self m) h
              · cases h; exact Nat.lt_succ_self m
            | inr n => exact (Nat.not_lt_zero n hlt').elim
          | inr m => exact (Nat.not_lt_zero m hu).elim
        · intro α hα
          cases α with
          | inl n => exact ⟨Sum.inl n, Or.inr rfl, trivial, Or.inl trivial⟩
          | inr n => exact (Nat.not_lt_zero n hα).elim
      · exact isLimInf_const omegaPlusOmega lim hl (match ξ with | Sum.inr 0 => true | _ => false)

end OMA.P_mo_221628

theorem OMA.solution : type_of% @OMA.S_mo_221628.main :=
  ⟨OMA.P_mo_221628.kleeneT_det,
   OMA.P_mo_221628.kleeneT_absolute,
   OMA.P_mo_221628.otm_hierarchy_part3,
   OMA.P_mo_221628.part4_transfinite⟩
