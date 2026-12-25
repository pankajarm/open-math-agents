import OMAStatements.S_mo_437462
import Mathlib

namespace OMA_H_S
open FirstOrder FirstOrder.Language OMA.S_mo_437462

variable {M : Type} [LE.Structure M] (u : ℕ → M)

lemma memF_iff [(constantsOn ℕ).Structure M] {α : Type} {k : ℕ} (a b : LU.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (memF a b).Realize v xs ↔ Structure.RelMap (L := LE) MemRel.mem ![a.realize (Sum.elim v xs), b.realize (Sum.elim v xs)] := by
  unfold memF
  rw [BoundedFormula.realize_rel₂]
  exact Iff.rfl

lemma univ_eq (n : ℕ) {α : Type} (v : α → M) : letI := constantsOn.structure u
    (univ n : LU.Term α).realize v = u n := rfl

lemma rel_iff (n : ℕ) : letI := constantsOn.structure u
    ∀ {k : ℕ} (φ : LE.BoundedFormula Empty k) (v : Empty → M) (xs : Fin k → Sub (u n)),
    (rel n φ).Realize v (fun i => (xs i).1) ↔ φ.Realize (default : Empty → Sub (u n)) xs := by
  letI := constantsOn.structure u
  intro k φ
  have term : ∀ {k : ℕ} (t : LE.Term (Empty ⊕ Fin k)) (v : Empty → M) (xs : Fin k → Sub (u n)),
      (ι.onTerm t).realize (Sum.elim v (fun i => (xs i).1)) = (t.realize (Sum.elim (default : Empty → Sub (u n)) xs)).1 := by
    intro k t v xs
    cases t with
    | var a =>
      cases a with
      | inl e => exact e.elim
      | inr i => rfl
    | func f _ => exact Empty.elim f
  induction φ with
  | falsum => intro v xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro v xs
    simp only [rel, BoundedFormula.Realize, term]
    exact Subtype.coe_injective.eq_iff
  | rel R ts =>
    intro v xs
    simp only [rel, BoundedFormula.Realize, term]
    exact Iff.rfl
  | imp a b iha ihb =>
    intro v xs
    simp only [rel, BoundedFormula.realize_imp, iha, ihb]
  | all a ih =>
    intro v xs
    simp only [rel, BoundedFormula.realize_all, BoundedFormula.realize_imp, memF_iff]
    have key : ∀ y : Sub (u n), (Fin.snoc (fun i => (xs i).1) y.1 : _ → M) = fun i => (Fin.snoc (α := fun _ => Sub (u n)) xs y i).1 := by
      intro y
      exact (Fin.comp_snoc Subtype.val xs y).symm
    constructor
    · intro h y
      have := h y.1 (by simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, univ_eq]; exact y.2)
      rw [key y] at this
      exact (ih _ _).1 this
    · intro h x hx
      have hx' : Structure.RelMap (L := LE) MemRel.mem ![x, u n] := by
        simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, univ_eq] at hx; exact hx
      have := (ih v _).2 (h ⟨x, hx'⟩)
      rw [← key ⟨x, hx'⟩] at this
      exact this

lemma gall_of (n : ℕ) : letI := constantsOn.structure u
    ∀ (k : ℕ) (ψ : LU.BoundedFormula Empty k),
    (∀ xs : Fin k → Sub (u n), ψ.Realize (default : Empty → M) (fun i => (xs i).1)) → M ⊨ gall n k ψ := by
  letI := constantsOn.structure u
  intro k
  induction k with
  | zero =>
    intro ψ h
    have := h (fun i => i.elim0)
    have e : (fun i : Fin 0 => (i.elim0 : Sub (u n)).1) = (default : Fin 0 → M) := Subsingleton.elim _ _
    rw [e] at this
    exact this
  | succ k ih =>
    intro ψ h
    apply ih
    intro xs
    rw [BoundedFormula.realize_all]
    intro x
    rw [BoundedFormula.realize_imp, memF_iff]
    intro hx
    have hx' : Structure.RelMap (L := LE) MemRel.mem ![x, u n] := by
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last, univ_eq] at hx; exact hx
    have := h (Fin.snoc (α := fun _ => Sub (u n)) xs ⟨x, hx'⟩)
    have e := Fin.comp_snoc (Subtype.val : Sub (u n) → M) xs ⟨x, hx'⟩
    change ψ.Realize default (Subtype.val ∘ Fin.snoc (α := fun _ => Sub (u n)) xs ⟨x, hx'⟩) at this
    rw [e] at this
    exact this

lemma sat (T T' : LE.Theory) (hR : ∀ (M : Type) [LE.Structure M] [Nonempty M], M ⊨ T → Reflects M)
    (hs : T'.IsSatisfiable) (hsub : T ⊆ T') : (feferman T').IsSatisfiable := by
  classical
  obtain ⟨N⟩ := hs
  have hT : N ⊨ T := (N.is_model).mono hsub
  have hr := hR N hT
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T0 hT0
  let F : Finset (Σ k, LE.BoundedFormula Empty k) := T0.image (fun s =>
    if h : ∃ p : ℕ × (Σ k, LE.BoundedFormula Empty k), reflAx p.1 p.2.1 p.2.2 = s then h.choose.2 else ⟨0, ⊥⟩)
  choose g hg1 hg2 hg3 using fun a : N => hr F a
  obtain ⟨a0⟩ := (inferInstance : Nonempty N)
  let u : ℕ → N := fun n => Nat.rec (g a0) (fun _ x => g x) n
  have hu : ∀ n, ∃ a, u n = g a := by
    intro n
    cases n with
    | zero => exact ⟨a0, rfl⟩
    | succ n => exact ⟨u n, rfl⟩
  letI := constantsOn.structure u
  have hM : N ⊨ (T0 : LU.Theory) := by
    refine ⟨fun s hs => ?_⟩
    have hs' := hT0 hs
    rcases hs' with ((h | h) | h) | h
    · obtain ⟨t, ht, rfl⟩ := h
      exact (LHom.realize_onSentence N ι t).2 (N.is_model.realize_of_mem t ht)
    · have hex : ∃ p : ℕ × (Σ k, LE.BoundedFormula Empty k), reflAx p.1 p.2.1 p.2.2 = s := h
      have hF : hex.choose.2 ∈ F := by
        refine Finset.mem_image.2 ⟨s, hs, ?_⟩
        rw [dif_pos hex]
      have key := hex.choose_spec
      generalize hex.choose = p at hF key
      subst key
      obtain ⟨n, k, φ⟩ := p
      apply gall_of u n
      intro xs
      rw [BoundedFormula.realize_iff, rel_iff u n, LHom.realize_onBoundedFormula]
      obtain ⟨a, ha⟩ := hu n
      have H := hg3 a ⟨k, φ⟩ hF
      rw [← ha] at H
      exact H xs
    · obtain ⟨n, rfl⟩ := h
      show BoundedFormula.Realize (memF (univ n) (univ (n+1))) default default
      rw [memF_iff]
      have : Structure.RelMap (L := LE) MemRel.mem ![u n, u (n+1)] := hg1 (u n)
      rw [univ_eq, univ_eq]; exact this
    · obtain ⟨n, rfl⟩ := h
      show BoundedFormula.Realize (transAx n) default default
      unfold transAx
      rw [BoundedFormula.realize_all]
      intro x
      rw [BoundedFormula.realize_all]
      intro y
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, memF_iff, memF_iff, memF_iff]
      intro h1 h2
      obtain ⟨a, ha⟩ := hu n
      have H := hg2 a x y
      rw [← ha] at H
      rw [univ_eq] at h1 ⊢
      simp [Fin.snoc] at h1 h2 ⊢
      exact H h2 h1
  exact ⟨Theory.ModelType.of (T0 : LU.Theory) N⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_437462.main := by
  intro T hR
  open FirstOrder FirstOrder.Language OMA.S_mo_437462 in
  refine ⟨fun σ => ⟨fun h => ?_, fun h => ?_⟩, fun hs => OMA_H_S.sat T T hR hs subset_rfl⟩
  · by_contra hc
    rw [FirstOrder.Language.Theory.models_iff_not_satisfiable, not_not] at hc
    have H := OMA_H_S.sat T _ hR hc Set.subset_union_left
    rw [FirstOrder.Language.Theory.models_iff_not_satisfiable] at h
    apply h
    refine H.mono ?_
    rintro s (hs | hs)
    · rcases hs with ((hs | hs) | hs) | hs
      · exact Or.inl (Or.inl (Or.inl (Set.image_mono Set.subset_union_left hs)))
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact Or.inl (Or.inl (Or.inl ⟨σ.not, Or.inr rfl, rfl⟩))
  · rw [FirstOrder.Language.Theory.models_sentence_iff]
    intro N
    letI := OMA.S_mo_437462.ι.reduct N
    have : OMA.S_mo_437462.ι.IsExpansionOn N := FirstOrder.Language.LHom.isExpansionOn_reduct _ _
    have hN : N ⊨ T := by
      apply (FirstOrder.Language.LHom.onTheory_model OMA.S_mo_437462.ι T).1
      exact N.is_model.mono (fun s hs => Or.inl (Or.inl (Or.inl hs)))
    rw [FirstOrder.Language.LHom.realize_onSentence]
    exact h.realize_sentence N
