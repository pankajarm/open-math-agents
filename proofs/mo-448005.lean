import OMAStatements.S_mo_448005
import Mathlib
-- Credit: @pankajarm
-- Standard proofs (Kripke canonical model via Zorn prime extension, Glivenko, Goedel-Gentzen, Friedman A-translation).

namespace OMA.S_mo_448005.Pf
open OMA.S_mo_448005

theorem ipc_wk {Γ : List Form} {A : Form} (h : IPCProv Γ A) :
    ∀ {Δ : List Form}, Γ ⊆ Δ → IPCProv Δ A := by
  induction h with
  | ax hm => intro Δ hΔ; exact IPCProv.ax (hΔ hm)
  | botE _ ih => intro Δ hΔ; exact IPCProv.botE (ih hΔ)
  | andI _ _ ih1 ih2 => intro Δ hΔ; exact IPCProv.andI (ih1 hΔ) (ih2 hΔ)
  | andEL _ ih => intro Δ hΔ; exact IPCProv.andEL (ih hΔ)
  | andER _ ih => intro Δ hΔ; exact IPCProv.andER (ih hΔ)
  | orIL _ ih => intro Δ hΔ; exact IPCProv.orIL (ih hΔ)
  | orIR _ ih => intro Δ hΔ; exact IPCProv.orIR (ih hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hΔ
    exact IPCProv.orE (ih1 hΔ) (ih2 (List.cons_subset_cons _ hΔ)) (ih3 (List.cons_subset_cons _ hΔ))
  | impI _ ih => intro Δ hΔ; exact IPCProv.impI (ih (List.cons_subset_cons _ hΔ))
  | impE _ _ ih1 ih2 => intro Δ hΔ; exact IPCProv.impE (ih1 hΔ) (ih2 hΔ)

theorem cpc_wk {Γ : List Form} {A : Form} (h : CPCProv Γ A) :
    ∀ {Δ : List Form}, Γ ⊆ Δ → CPCProv Δ A := by
  induction h with
  | ax hm => intro Δ hΔ; exact CPCProv.ax (hΔ hm)
  | dne _ ih => intro Δ hΔ; exact CPCProv.dne (ih hΔ)
  | andI _ _ ih1 ih2 => intro Δ hΔ; exact CPCProv.andI (ih1 hΔ) (ih2 hΔ)
  | andEL _ ih => intro Δ hΔ; exact CPCProv.andEL (ih hΔ)
  | andER _ ih => intro Δ hΔ; exact CPCProv.andER (ih hΔ)
  | orIL _ ih => intro Δ hΔ; exact CPCProv.orIL (ih hΔ)
  | orIR _ ih => intro Δ hΔ; exact CPCProv.orIR (ih hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro Δ hΔ
    exact CPCProv.orE (ih1 hΔ) (ih2 (List.cons_subset_cons _ hΔ)) (ih3 (List.cons_subset_cons _ hΔ))
  | impI _ ih => intro Δ hΔ; exact CPCProv.impI (ih (List.cons_subset_cons _ hΔ))
  | impE _ _ ih1 ih2 => intro Δ hΔ; exact CPCProv.impE (ih1 hΔ) (ih2 hΔ)

theorem wk1 {Γ : List Form} {A B : Form} (h : IPCProv Γ A) : IPCProv (B :: Γ) A :=
  ipc_wk h (List.subset_cons_self _ _)

theorem wk2 {Γ : List Form} {A B C : Form} (h : IPCProv (C :: Γ) A) : IPCProv (C :: B :: Γ) A :=
  ipc_wk h (List.cons_subset_cons _ (List.subset_cons_self _ _))

theorem hd {Γ : List Form} {A : Form} : IPCProv (A :: Γ) A := IPCProv.ax List.mem_cons_self

theorem hd2 {Γ : List Form} {A B : Form} : IPCProv (B :: A :: Γ) A :=
  IPCProv.ax (List.mem_cons_of_mem _ List.mem_cons_self)

theorem nn_intro {Γ : List Form} {A : Form} (h : IPCProv Γ A) : IPCProv Γ A.neg.neg :=
  IPCProv.impI (IPCProv.impE hd (wk1 h))

theorem nn_bind {Γ : List Form} {A B : Form} (h1 : IPCProv Γ A.neg.neg)
    (h2 : IPCProv (A :: Γ) B.neg.neg) : IPCProv Γ B.neg.neg :=
  IPCProv.impI (IPCProv.impE (wk1 h1) (IPCProv.impI (IPCProv.impE (wk2 h2) hd2)))

theorem tne {Γ : List Form} {X : Form} (h : IPCProv Γ X.neg.neg.neg) : IPCProv Γ X.neg :=
  IPCProv.impI (IPCProv.impE (wk1 h) (nn_intro hd))

theorem glivenko {Γ : List Form} {A : Form} (h : CPCProv Γ A) : IPCProv Γ A.neg.neg := by
  induction h with
  | ax hm => exact nn_intro (IPCProv.ax hm)
  | dne _ ih => exact nn_bind ih hd
  | andI _ _ ih1 ih2 => exact nn_bind ih1 (nn_bind (wk1 ih2) (nn_intro (IPCProv.andI hd2 hd)))
  | andEL _ ih => exact nn_bind ih (nn_intro (IPCProv.andEL hd))
  | andER _ ih => exact nn_bind ih (nn_intro (IPCProv.andER hd))
  | orIL _ ih => exact nn_bind ih (nn_intro (IPCProv.orIL hd))
  | orIR _ ih => exact nn_bind ih (nn_intro (IPCProv.orIR hd))
  | orE _ _ _ ih1 ih2 ih3 => exact nn_bind ih1 (IPCProv.orE hd (wk2 ih2) (wk2 ih3))
  | impI _ ih =>
    exact IPCProv.impI (IPCProv.impE hd (IPCProv.impI (IPCProv.botE
      (IPCProv.impE (wk2 ih) (IPCProv.impI (IPCProv.impE
        (IPCProv.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (IPCProv.impI hd2)))))))
  | impE _ _ ih1 ih2 => exact nn_bind ih1 (nn_bind (wk1 ih2) (nn_intro (IPCProv.impE hd2 hd)))

theorem ipc_to_cpc {Γ : List Form} {A : Form} (h : IPCProv Γ A) : CPCProv Γ A := by
  induction h with
  | ax hm => exact CPCProv.ax hm
  | botE _ ih => exact CPCProv.dne (CPCProv.impI (cpc_wk ih (List.subset_cons_self _ _)))
  | andI _ _ ih1 ih2 => exact CPCProv.andI ih1 ih2
  | andEL _ ih => exact CPCProv.andEL ih
  | andER _ ih => exact CPCProv.andER ih
  | orIL _ ih => exact CPCProv.orIL ih
  | orIR _ ih => exact CPCProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact CPCProv.orE ih1 ih2 ih3
  | impI _ ih => exact CPCProv.impI ih
  | impE _ _ ih1 ih2 => exact CPCProv.impE ih1 ih2

theorem stable (A : Form) : ∀ {Γ : List Form}, IPCProv Γ (negTrans A).neg.neg → IPCProv Γ (negTrans A) := by
  induction A with
  | var p => intro Γ h; exact tne h
  | bot => intro Γ h; exact IPCProv.impE h (IPCProv.impI hd)
  | and A B ihA ihB =>
    intro Γ h
    exact IPCProv.andI (ihA (nn_bind h (nn_intro (IPCProv.andEL hd))))
      (ihB (nn_bind h (nn_intro (IPCProv.andER hd))))
  | or A B _ _ => intro Γ h; exact tne h
  | imp A B _ ihB =>
    intro Γ h
    exact IPCProv.impI (ihB (nn_bind (wk1 h) (nn_intro (IPCProv.impE hd hd2))))

theorem negTrans_sound {Γ : List Form} {A : Form} (h : CPCProv Γ A) :
    IPCProv (Γ.map negTrans) (negTrans A) := by
  induction h with
  | ax hm => exact IPCProv.ax (List.mem_map_of_mem hm)
  | dne _ ih => exact stable _ ih
  | andI _ _ ih1 ih2 => exact IPCProv.andI ih1 ih2
  | andEL _ ih => exact IPCProv.andEL ih
  | andER _ ih => exact IPCProv.andER ih
  | orIL _ ih => exact IPCProv.impI (IPCProv.impE (IPCProv.andEL hd) (wk1 ih))
  | orIR _ ih => exact IPCProv.impI (IPCProv.impE (IPCProv.andER hd) (wk1 ih))
  | orE _ _ _ ih1 ih2 ih3 =>
    exact stable _ (IPCProv.impI (IPCProv.impE (wk1 ih1) (IPCProv.andI
      (IPCProv.impI (IPCProv.impE hd2 (wk2 ih2)))
      (IPCProv.impI (IPCProv.impE hd2 (wk2 ih3))))))
  | impI _ ih => exact IPCProv.impI ih
  | impE _ _ ih1 ih2 => exact IPCProv.impE ih1 ih2

theorem aTrans_of (A φ : Form) : ∀ {Γ : List Form}, IPCProv Γ A → IPCProv Γ (aTrans A φ) := by
  induction φ with
  | var p => intro Γ h; exact IPCProv.orIR h
  | bot => intro Γ h; exact h
  | and B C ihB ihC => intro Γ h; exact IPCProv.andI (ihB h) (ihC h)
  | or B C ihB _ => intro Γ h; exact IPCProv.orIL (ihB h)
  | imp B C _ ihC => intro Γ h; exact IPCProv.impI (ihC (wk1 h))

theorem aTrans_sound (A : Form) {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) :
    IPCProv (Γ.map (aTrans A)) (aTrans A φ) := by
  induction h with
  | ax hm => exact IPCProv.ax (List.mem_map_of_mem hm)
  | botE _ ih => exact aTrans_of A _ ih
  | andI _ _ ih1 ih2 => exact IPCProv.andI ih1 ih2
  | andEL _ ih => exact IPCProv.andEL ih
  | andER _ ih => exact IPCProv.andER ih
  | orIL _ ih => exact IPCProv.orIL ih
  | orIR _ ih => exact IPCProv.orIR ih
  | orE _ _ _ ih1 ih2 ih3 => exact IPCProv.orE ih1 ih2 ih3
  | impI _ ih => exact IPCProv.impI ih
  | impE _ _ ih1 ih2 => exact IPCProv.impE ih1 ih2

end OMA.S_mo_448005.Pf
namespace OMA.S_mo_448005.Pf
open OMA.S_mo_448005

theorem forces_mono {W : Type} (M : KripkeModel W) (A : Form) :
    ∀ {u v : W}, M.le u v → Forces M u A → Forces M v A := by
  induction A with
  | var p => intro u v huv h; exact M.val_mono u v huv p h
  | bot => intro u v _ h; exact h
  | and A B ihA ihB => intro u v huv h; exact ⟨ihA huv h.1, ihB huv h.2⟩
  | or A B ihA ihB =>
    intro u v huv h
    rcases h with h | h
    · exact Or.inl (ihA huv h)
    · exact Or.inr (ihB huv h)
  | imp A B _ _ =>
    intro u v huv h t hvt ht
    exact h t (M.le_trans u v t huv hvt) ht

theorem kripke_sound {Γ : List Form} {φ : Form} (h : IPCProv Γ φ) {W : Type} (M : KripkeModel W) :
    ∀ w : W, (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ := by
  induction h with
  | ax hm => intro w hw; exact hw _ hm
  | botE _ ih => intro w hw; exact (ih w hw).elim
  | andI _ _ ih1 ih2 => intro w hw; exact ⟨ih1 w hw, ih2 w hw⟩
  | andEL _ ih => intro w hw; exact (ih w hw).1
  | andER _ ih => intro w hw; exact (ih w hw).2
  | orIL _ ih => intro w hw; exact Or.inl (ih w hw)
  | orIR _ ih => intro w hw; exact Or.inr (ih w hw)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro w hw
    rcases ih1 w hw with h | h
    · exact ih2 w (by
        intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact h
        · exact hw ψ hψ)
    · exact ih3 w (by
        intro ψ hψ
        rcases List.mem_cons.1 hψ with rfl | hψ
        · exact h
        · exact hw ψ hψ)
  | impI _ ih =>
    intro w hw v hwv hv
    exact ih v (by
      intro ψ hψ
      rcases List.mem_cons.1 hψ with rfl | hψ
      · exact hv
      · exact forces_mono M ψ hwv (hw ψ hψ))
  | impE _ _ ih1 ih2 =>
    intro w hw
    exact ih1 w hw w (M.le_refl w) (ih2 w hw)

def Derives (T : Set Form) (φ : Form) : Prop :=
  ∃ L : List Form, (∀ x ∈ L, x ∈ T) ∧ IPCProv L φ

theorem derives_of_mem {T : Set Form} {φ : Form} (h : φ ∈ T) : Derives T φ :=
  ⟨[φ], by simpa using h, hd⟩

theorem split_insert {T : Set Form} {ψ : Form} {L : List Form} (h : ∀ x ∈ L, x ∈ insert ψ T) :
    ∃ L' : List Form, (∀ x ∈ L', x ∈ T) ∧ L ⊆ ψ :: L' := by
  refine ⟨L.filter (fun x => decide (x ≠ ψ)), ?_, ?_⟩
  · intro x hx
    rw [List.mem_filter] at hx
    have h1 := h x hx.1
    have h2 : x ≠ ψ := by simpa using hx.2
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · exact h1
  · intro x hx
    by_cases hxψ : x = ψ
    · subst hxψ; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hx, by simpa using hxψ⟩)

theorem derives_cut {T : Set Form} {ψ φ : Form} (h1 : Derives T ψ) (h2 : Derives (insert ψ T) φ) :
    Derives T φ := by
  obtain ⟨L1, hL1, p1⟩ := h1
  obtain ⟨L2, hL2, p2⟩ := h2
  obtain ⟨L', hL', hs⟩ := split_insert hL2
  refine ⟨L1 ++ L', ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hL1 x hx
    · exact hL' x hx
  · refine IPCProv.impE (IPCProv.impI (ipc_wk p2 ?_)) (ipc_wk p1 ?_)
    · intro x hx
      rcases List.mem_cons.1 (hs hx) with hx | hx
      · subst hx; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    · intro x hx; exact List.mem_append_left _ hx

theorem derives_deduction {T : Set Form} {A B : Form} (h : Derives (insert A T) B) :
    Derives T (Form.imp A B) := by
  obtain ⟨L, hL, p⟩ := h
  obtain ⟨L', hL', hs⟩ := split_insert hL
  exact ⟨L', hL', IPCProv.impI (ipc_wk p hs)⟩

theorem derives_orE {T : Set Form} {A B φ : Form} (hor : Form.or A B ∈ T)
    (h1 : Derives (insert A T) φ) (h2 : Derives (insert B T) φ) : Derives T φ := by
  obtain ⟨L1, hL1, p1⟩ := h1
  obtain ⟨L2, hL2, p2⟩ := h2
  obtain ⟨M1, hM1, hs1⟩ := split_insert hL1
  obtain ⟨M2, hM2, hs2⟩ := split_insert hL2
  refine ⟨Form.or A B :: (M1 ++ M2), ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · subst hx; exact hor
    · rcases List.mem_append.1 hx with hx | hx
      · exact hM1 x hx
      · exact hM2 x hx
  · refine IPCProv.orE hd (ipc_wk p1 ?_) (ipc_wk p2 ?_)
    · intro x hx
      rcases List.mem_cons.1 (hs1 hx) with hx | hx
      · subst hx; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    · intro x hx
      rcases List.mem_cons.1 (hs2 hx) with hx | hx
      · subst hx; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))

theorem list_in_chain {c : Set (Set Form)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ L : List Form, (∀ x ∈ L, x ∈ ⋃₀ c) → ∃ s ∈ c, ∀ x ∈ L, x ∈ s := by
  intro L
  induction L with
  | nil => intro _; obtain ⟨s, hs⟩ := hne; exact ⟨s, hs, by simp⟩
  | cons a L ih =>
    intro h
    obtain ⟨s1, hs1, ha⟩ := Set.mem_sUnion.1 (h a List.mem_cons_self)
    obtain ⟨s2, hs2, hL⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases hc.total hs1 hs2 with h12 | h21
    · refine ⟨s2, hs2, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; exact h12 ha
      · exact hL x hx
    · refine ⟨s1, hs1, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; exact ha
      · exact h21 (hL x hx)

theorem prime_ext {T0 : Set Form} {φ : Form} (h0 : ¬ Derives T0 φ) :
    ∃ T : Set Form, T0 ⊆ T ∧ ¬ Derives T φ ∧ ∀ ψ, ψ ∉ T → Derives (insert ψ T) φ := by
  obtain ⟨T, hT0, hmax⟩ := zorn_subset_nonempty {T : Set Form | T0 ⊆ T ∧ ¬ Derives T φ}
    (by
      intro c hcS hc hne
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · obtain ⟨s, hs⟩ := hne
        exact (hcS hs).1.trans (Set.subset_sUnion_of_mem hs)
      · rintro ⟨L, hL, p⟩
        obtain ⟨s, hs, hLs⟩ := list_in_chain hc hne L hL
        exact (hcS hs).2 ⟨L, hLs, p⟩) T0 ⟨subset_rfl, h0⟩
  refine ⟨T, hT0, hmax.prop.2, ?_⟩
  intro ψ hψ
  by_contra hd'
  have hle : insert ψ T ⊆ T :=
    hmax.le_of_ge ⟨hT0.trans (Set.subset_insert _ _), hd'⟩ (Set.subset_insert _ _)
  exact hψ (hle (Set.mem_insert _ _))

structure PT where
  T : Set Form
  closed : ∀ ψ, Derives T ψ → ψ ∈ T
  prime : ∀ A B, Form.or A B ∈ T → A ∈ T ∨ B ∈ T
  cons : Form.bot ∉ T

theorem exists_PT {T0 : Set Form} {φ : Form} (h0 : ¬ Derives T0 φ) :
    ∃ w : PT, T0 ⊆ w.T ∧ φ ∉ w.T := by
  obtain ⟨T, hT0, hnd, hmax⟩ := prime_ext h0
  have hcl : ∀ ψ, Derives T ψ → ψ ∈ T := by
    intro ψ hψ
    by_contra hn
    exact hnd (derives_cut hψ (hmax ψ hn))
  refine ⟨⟨T, hcl, ?_, ?_⟩, hT0, fun h => hnd (derives_of_mem h)⟩
  · intro A B hAB
    by_contra hn
    push Not at hn
    exact hnd (derives_orE hAB (hmax A hn.1) (hmax B hn.2))
  · intro hb
    obtain ⟨L, hL, p⟩ := derives_of_mem hb
    exact hnd ⟨L, hL, IPCProv.botE p⟩

def canon : KripkeModel PT where
  le u v := u.T ⊆ v.T
  le_refl _ := subset_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  val w p := Form.var p ∈ w.T
  val_mono _ _ h _ hp := h hp

theorem truth (A : Form) : ∀ w : PT, Forces canon w A ↔ A ∈ w.T := by
  induction A with
  | var p => intro w; exact Iff.rfl
  | bot => intro w; exact ⟨fun h => h.elim, fun h => w.cons h⟩
  | and A B ihA ihB =>
    intro w
    show Forces canon w A ∧ Forces canon w B ↔ _
    rw [ihA, ihB]
    constructor
    · rintro ⟨hA, hB⟩
      exact w.closed _ ⟨[A, B], by simp [hA, hB], IPCProv.andI hd hd2⟩
    · intro h
      exact ⟨w.closed _ ⟨[Form.and A B], by simp [h], IPCProv.andEL hd⟩,
        w.closed _ ⟨[Form.and A B], by simp [h], IPCProv.andER hd⟩⟩
  | or A B ihA ihB =>
    intro w
    show Forces canon w A ∨ Forces canon w B ↔ _
    rw [ihA, ihB]
    constructor
    · rintro (h | h)
      · exact w.closed _ ⟨[A], by simp [h], IPCProv.orIL hd⟩
      · exact w.closed _ ⟨[B], by simp [h], IPCProv.orIR hd⟩
    · exact w.prime A B
  | imp A B ihA ihB =>
    intro w
    show (∀ v : PT, w.T ⊆ v.T → Forces canon v A → Forces canon v B) ↔ _
    constructor
    · intro h
      by_contra hn
      have hnd : ¬ Derives (insert A w.T) B := fun hd' => hn (w.closed _ (derives_deduction hd'))
      obtain ⟨v, hv, hBv⟩ := exists_PT hnd
      have hAv : A ∈ v.T := hv (Set.mem_insert _ _)
      exact hBv ((ihB v).1 (h v ((Set.subset_insert _ _).trans hv) ((ihA v).2 hAv)))
    · intro h v hwv hA
      rw [ihA] at hA
      rw [ihB]
      exact v.closed _ ⟨[Form.imp A B, A], by simp [hwv h, hA], IPCProv.impE hd hd2⟩

theorem kripke_complete {Γ : List Form} {φ : Form}
    (H : ∀ (W : Type) (M : KripkeModel W) (w : W), (∀ ψ ∈ Γ, Forces M w ψ) → Forces M w φ) :
    IPCProv Γ φ := by
  by_contra hn
  have hnd : ¬ Derives {x | x ∈ Γ} φ := by
    rintro ⟨L, hL, p⟩
    exact hn (ipc_wk p (fun x hx => hL x hx))
  obtain ⟨w, hw, hφ⟩ := exists_PT hnd
  exact hφ ((truth φ w).1 (H PT canon w (fun ψ hψ => (truth ψ w).2 (hw hψ))))

end OMA.S_mo_448005.Pf

open OMA.S_mo_448005 OMA.S_mo_448005.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_448005.main := by
  refine ⟨fun Γ φ => ⟨fun h W M w hw => kripke_sound h M w hw, kripke_complete⟩,
    fun Γ φ h => negTrans_sound h, fun φ => ⟨glivenko, ?_⟩, fun Γ => ⟨?_, ipc_to_cpc⟩,
    fun A Γ φ h => aTrans_sound A h⟩
  · intro h
    exact CPCProv.dne (ipc_to_cpc h)
  · intro h
    exact IPCProv.impE (glivenko h) (IPCProv.impI hd)
