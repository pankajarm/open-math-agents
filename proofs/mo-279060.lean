import OMAStatements.S_mo_279060
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_279060

theorem emb_consEnv {M N : SetModel} (E : EndExtension M N) (z : M.Dom) (env : Nat → M.Dom) :
    E.emb ∘ consEnv z env = consEnv (E.emb z) (E.emb ∘ env) := by
  funext n; cases n <;> rfl

theorem delta0_abs {M N : SetModel} (E : EndExtension M N) (φ : Delta0Formula) :
    ∀ env : Nat → M.Dom, evalDelta0 M env φ ↔ evalDelta0 N (E.emb ∘ env) φ := by
  induction φ with
  | eq i j => intro env; exact ⟨fun h => congrArg E.emb h, fun h => E.inj _ _ h⟩
  | mem i j => intro env; exact E.pres_mem _ _
  | not φ ih => intro env; simp only [evalDelta0]; rw [ih]
  | and φ ψ ih1 ih2 => intro env; simp only [evalDelta0]; rw [ih1, ih2]
  | or φ ψ ih1 ih2 => intro env; simp only [evalDelta0]; rw [ih1, ih2]
  | bExists b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨E.emb z, (E.pres_mem _ _).1 hz, ?_⟩
      rw [← emb_consEnv]; exact (ih _).1 h
    · rintro ⟨z, hz, h⟩
      obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
      refine ⟨z₀, hz₀, ?_⟩
      rw [← emb_consEnv] at h; exact (ih _).2 h
  | bForall b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · intro h z hz
      obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
      rw [← emb_consEnv]; exact (ih _).1 (h z₀ hz₀)
    · intro h z hz
      have := h (E.emb z) ((E.pres_mem _ _).1 hz)
      rw [← emb_consEnv] at this; exact (ih _).2 this

theorem sigma1_up {M N : SetModel} (E : EndExtension M N) (φ : Sigma1Formula) :
    ∀ env : Nat → M.Dom, evalSigma1 M env φ → evalSigma1 N (E.emb ∘ env) φ := by
  induction φ with
  | ofDelta0 φ => intro env h; exact (delta0_abs E φ env).1 h
  | and φ ψ ih1 ih2 => intro env h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | or φ ψ ih1 ih2 => intro env h; exact h.elim (fun h => Or.inl (ih1 _ h)) (fun h => Or.inr (ih2 _ h))
  | bExists b φ ih =>
    rintro env ⟨z, hz, h⟩
    refine ⟨E.emb z, (E.pres_mem _ _).1 hz, ?_⟩
    rw [← emb_consEnv]; exact ih _ h
  | bForall b φ ih =>
    intro env h z hz
    obtain ⟨z₀, rfl, hz₀⟩ := E.end_ext _ _ hz
    rw [← emb_consEnv]; exact ih _ (h z₀ hz₀)
  | uExists φ ih =>
    rintro env ⟨z, h⟩
    refine ⟨E.emb z, ?_⟩
    rw [← emb_consEnv]; exact ih _ h

theorem consEnv_upRen {D : Type} (σ : Nat → Nat) (z : D) (env : Nat → D) :
    consEnv z env ∘ upRen σ = consEnv z (env ∘ σ) := by
  funext n; cases n <;> rfl

theorem delta0_ren (M : SetModel) (φ : Delta0Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalDelta0 M env (substDelta0 σ φ) ↔ evalDelta0 M (env ∘ σ) φ := by
  induction φ with
  | eq i j => intro σ env; rfl
  | mem i j => intro σ env; rfl
  | not φ ih => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih]
  | and φ ψ ih1 ih2 => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih1, ih2]
  | or φ ψ ih1 ih2 => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih1, ih2]
  | bExists b φ ih =>
    intro σ env; simp only [evalDelta0, substDelta0]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [ih, consEnv_upRen]
  | bForall b φ ih =>
    intro σ env; simp only [evalDelta0, substDelta0]
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    rw [ih, consEnv_upRen]

theorem sigma1_ren (M : SetModel) (φ : Sigma1Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalSigma1 M env (substSigma1 σ φ) ↔ evalSigma1 M (env ∘ σ) φ := by
  induction φ with
  | ofDelta0 φ => intro σ env; exact delta0_ren M φ σ env
  | and φ ψ ih1 ih2 => intro σ env; simp only [evalSigma1, substSigma1]; rw [ih1, ih2]
  | or φ ψ ih1 ih2 => intro σ env; simp only [evalSigma1, substSigma1]; rw [ih1, ih2]
  | bExists b φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [ih, consEnv_upRen]
  | bForall b φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    rw [ih, consEnv_upRen]
  | uExists φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    refine exists_congr fun z => ?_
    rw [ih, consEnv_upRen]

theorem comp_graph (M : SetModel) (φ ψ : Sigma1Formula) (x y : M.Dom) :
    Graph M (compSigma1 φ ψ) x y ↔ ∃ z : M.Dom, Graph M φ x z ∧ Graph M ψ z y := by
  unfold Graph compSigma1
  simp only [evalSigma1]
  refine exists_congr fun z => ?_
  rw [sigma1_ren, sigma1_ren]
  have h1 : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 1 else 0) = env2 x z := by
    funext n; cases n <;> rfl
  have h2 : consEnv z (env2 x y) ∘ (fun i => if i = 0 then 0 else 2) = env2 z y := by
    funext n; cases n <;> rfl
  rw [h1, h2]

theorem part_one (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula)
    (hF : Functional N φ) (x y : M.Dom) (h : Graph M φ x y) (z : N.Dom) :
    Graph N φ (E.emb x) z ↔ z = E.emb y := by
  have hy : Graph N φ (E.emb x) (E.emb y) := by
    have := sigma1_up E φ _ h
    have he : E.emb ∘ env2 x y = env2 (E.emb x) (E.emb y) := by
      funext n; cases n <;> rfl
    unfold Graph; rw [← he]; exact this
  constructor
  · intro hz; exact hF _ _ _ hz hy
  · rintro rfl; exact hy

end OMA.S_mo_279060

theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  refine ⟨fun M N E φ hF x y h z => OMA.S_mo_279060.part_one M N E φ hF x y h z, ?_⟩
  intro φ ψ
  refine ⟨OMA.S_mo_279060.compSigma1 φ ψ, fun M => ⟨OMA.S_mo_279060.comp_graph M φ ψ, ?_⟩⟩
  intro hφ hψ x y1 y2 h1 h2
  rw [OMA.S_mo_279060.comp_graph] at h1 h2
  obtain ⟨z1, a1, b1⟩ := h1
  obtain ⟨z2, a2, b2⟩ := h2
  have := hφ _ _ _ a1 a2
  subst this
  exact hψ _ _ _ b1 b2
