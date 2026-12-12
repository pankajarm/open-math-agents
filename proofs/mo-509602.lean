import OMAStatements.S_mo_509602
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_509602

lemma x5_lifts_bij_left {A B X Y : Type} (l : A → B) (r : X → Y) (hl : Function.Bijective l) :
    Lifts l r := by
  intro u v huv
  let e := Equiv.ofBijective l hl
  refine ⟨u ∘ e.symm, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext a; simp [e]
    · funext b
      have := congrFun huv (e.symm b)
      have hb : l (e.symm b) = b := e.apply_symm_apply b
      simp only [Function.comp_apply] at this ⊢
      rw [this, hb]
  · rintro d ⟨hd1, _⟩
    funext b
    have := congrFun hd1 (e.symm b)
    have hb : l (e.symm b) = b := e.apply_symm_apply b
    simp only [Function.comp_apply] at this ⊢
    rw [← this, hb]

lemma x5_lifts_bij_right {A B X Y : Type} (l : A → B) (r : X → Y) (hr : Function.Bijective r) :
    Lifts l r := by
  intro u v huv
  let e := Equiv.ofBijective r hr
  refine ⟨e.symm ∘ v, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext a
      have := congrFun huv a
      apply hr.1
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      exact e.apply_symm_apply _
    · funext b; exact e.apply_symm_apply _
  · rintro d ⟨_, hd2⟩
    funext b
    apply hr.1
    have := congrFun hd2 b
    simp only [Function.comp_apply] at this ⊢
    rw [this]
    exact (e.apply_symm_apply _).symm

lemma x5_lifts_surj_inj {A B X Y : Type} (l : A → B) (r : X → Y) (hl : Function.Surjective l)
    (hr : Function.Injective r) : Lifts l r := by
  intro u v huv
  refine ⟨u ∘ Function.surjInv hl, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · funext a
      apply hr
      have h1 := congrFun huv (Function.surjInv hl (l a))
      have h2 := congrFun huv a
      simp only [Function.comp_apply, Function.surjInv_eq hl] at h1 h2 ⊢
      rw [h1, h2]
    · funext b
      have h1 := congrFun huv (Function.surjInv hl b)
      simp only [Function.comp_apply, Function.surjInv_eq hl] at h1 ⊢
      exact h1
  · rintro d ⟨hd1, _⟩
    funext b
    have := congrFun hd1 (Function.surjInv hl b)
    simp only [Function.comp_apply, Function.surjInv_eq hl] at this ⊢
    exact this

lemma x5_lifts_ne {A B X Y : Type} (l : A → B) (r : X → Y) (hl : Nonempty B → Nonempty A)
    (hr : Function.Bijective r ∨ IsEmpty X) : Lifts l r := by
  rcases hr with hr | hr
  · exact x5_lifts_bij_right l r hr
  · intro u v _
    have hA : IsEmpty A := ⟨fun a => hr.false (u a)⟩
    have hB : IsEmpty B := by
      rw [← not_nonempty_iff]; intro hb; exact (not_nonempty_iff.mpr hA) (hl hb)
    refine ⟨fun b => (hB.false b).elim, ⟨funext fun a => (hA.false a).elim,
      funext fun b => (hB.false b).elim⟩, ?_⟩
    intro d _; funext b; exact (hB.false b).elim

section
variable (L R : MapClass) (h : IsOFS L R)
include h

lemma x5_Lchar {A B : Type} (f : A → B)
    (hf : ∀ (X Y : Type) (r : X → Y), R r → Lifts f r) : L f := by
  obtain ⟨X, l, r, hl, hr, hlr⟩ := h.2.2.2.1 f
  obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := hf X B r hr l id (by rw [hlr]; rfl)
  obtain ⟨d', _, hu⟩ := h.2.2.2.2 l r hl hr l r rfl
  have e1 : id = d' := hu id ⟨rfl, rfl⟩
  have e2 : d ∘ r = d' := hu (d ∘ r) ⟨by rw [Function.comp_assoc, hlr, hd1], by
    rw [← Function.comp_assoc, hd2]; rfl⟩
  have hrb : Function.Bijective r := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrFun (e2.trans e1.symm) x
      have h2 := congrFun (e2.trans e1.symm) y
      simp only [Function.comp_apply, id] at this h2
      rw [← this, ← h2, hxy]
    · intro y; exact ⟨d y, congrFun hd2 y⟩
  rw [← hlr]
  exact h.2.1 l r hl (h.1 r hrb).1

lemma x5_Rchar {X Y : Type} (f : X → Y)
    (hf : ∀ (A B : Type) (l : A → B), L l → Lifts l f) : R f := by
  obtain ⟨M, l, r, hl, hr, hlr⟩ := h.2.2.2.1 f
  obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := hf X M l hl id r (by rw [hlr]; rfl)
  obtain ⟨d', _, hu⟩ := h.2.2.2.2 l r hl hr l r rfl
  have e1 : id = d' := hu id ⟨rfl, rfl⟩
  have e2 : l ∘ d = d' := hu (l ∘ d) ⟨by rw [Function.comp_assoc, hd1]; rfl, by
    rw [← Function.comp_assoc, hlr, hd2]⟩
  have hlb : Function.Bijective l := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 := congrFun hd1 x
      have h2 := congrFun hd1 y
      simp only [Function.comp_apply, id] at h1 h2
      rw [← h1, ← h2, hxy]
    · intro m
      exact ⟨d m, by have := congrFun (e2.trans e1.symm) m; simpa using this⟩
  rw [← hlr]
  exact h.2.2.1 l r (h.1 l hlb).2 hr

lemma x5_classify :
      (∀ (A B : Type) (f : A → B), L f ∧ (R f ↔ Function.Bijective f)) ∨
      (∀ (A B : Type) (f : A → B), (L f ↔ Function.Bijective f) ∧ R f) ∨
      (∀ (A B : Type) (f : A → B),
        (L f ↔ Function.Surjective f) ∧ (R f ↔ Function.Injective f)) ∨
      (∀ (A B : Type) (f : A → B),
        (L f ↔ (Nonempty B → Nonempty A)) ∧ (R f ↔ (Function.Bijective f ∨ IsEmpty A))) := by
  classical
  have LR : ∀ {A B : Type} (f : A → B), L f → R f → Function.Bijective f := by
    intro A B f hL hR
    obtain ⟨d, ⟨hd1, hd2⟩, _⟩ := h.2.2.2.2 f f hL hR id id rfl
    exact ⟨fun x y hxy => by
      have h1 := congrFun hd1 x; have h2 := congrFun hd1 y
      simp only [Function.comp_apply, id] at h1 h2; rw [← h1, ← h2, hxy],
      fun y => ⟨d y, congrFun hd2 y⟩⟩
  by_cases hinj : ∀ {X Y : Type} (r : X → Y), R r → Function.Injective r
  · have surjL : ∀ {A B : Type} (f : A → B), Function.Surjective f → L f := fun f hf =>
      x5_Lchar L R h f (fun X Y r hr => x5_lifts_surj_inj f r hf (hinj r hr))
    by_cases hsurj : ∀ {X Y : Type} (r : X → Y), R r → Function.Surjective r
    · left
      intro A B f
      refine ⟨x5_Lchar L R h f (fun X Y r hr => x5_lifts_bij_right f r ⟨hinj r hr, hsurj r hr⟩),
        ⟨fun hf => ⟨hinj f hf, hsurj f hf⟩, fun hf => (h.1 f hf).2⟩⟩
    · push Not at hsurj
      obtain ⟨X0, Y0, r0, hr0, hns⟩ := hsurj
      by_cases hB1 : ∃ (X Y : Type) (r : X → Y), R r ∧ ¬ Function.Surjective r ∧ Nonempty X
      · right; right; left
        obtain ⟨X, Y, r, hr, hns', ⟨x0⟩⟩ := hB1
        obtain ⟨y0, hy0⟩ : ∃ y, ∀ x, r x ≠ y := by
          simpa [Function.Surjective] using hns'
        have Lsurj : ∀ {A B : Type} (l : A → B), L l → Function.Surjective l := by
          intro A B l hl b
          by_contra hb
          obtain ⟨d, ⟨_, hd2⟩, _⟩ := h.2.2.2.2 l r hl hr (fun _ => x0)
            (fun b => if ∃ a, l a = b then r x0 else y0) (by
              funext a; simp)
          have := congrFun hd2 b
          simp only [Function.comp_apply] at this
          rw [if_neg hb] at this
          exact hy0 _ this
        intro A B f
        exact ⟨⟨Lsurj f, surjL f⟩, ⟨hinj f, fun hf => x5_Rchar L R h f
          (fun A B l hl => x5_lifts_surj_inj l f (Lsurj l hl) hf)⟩⟩
      · right; right; right
        push Not at hB1
        have Rform : ∀ {X Y : Type} (r : X → Y), R r → Function.Bijective r ∨ IsEmpty X := by
          intro X Y r hr
          by_cases hs : Function.Surjective r
          · exact Or.inl ⟨hinj r hr, hs⟩
          · exact Or.inr (hB1 X Y r hr hs)
        have hX0 : IsEmpty X0 := by
          rcases Rform r0 hr0 with hb | he
          · exact absurd hb.2 hns
          · exact he
        obtain ⟨y0, _⟩ : ∃ y, ∀ x, r0 x ≠ y := by
          simpa [Function.Surjective] using hns
        intro A B f
        refine ⟨⟨fun hf => ?_, fun hf => x5_Lchar L R h f
          (fun X Y r hr => x5_lifts_ne f r hf (Rform r hr))⟩,
          ⟨Rform f, fun hf => x5_Rchar L R h f (fun A B l hl => x5_lifts_ne l f ?_ hf)⟩⟩
        · rintro ⟨b0⟩
          by_contra hA
          rw [not_nonempty_iff] at hA
          obtain ⟨d, _, _⟩ := h.2.2.2.2 f r0 hf hr0 (fun a => (hA.false a).elim)
            (fun _ => y0) (funext fun a => (hA.false a).elim)
          exact hX0.false (d b0)
        · rintro ⟨b0⟩
          by_contra hA
          rw [not_nonempty_iff] at hA
          obtain ⟨d, _, _⟩ := h.2.2.2.2 l r0 hl hr0 (fun a => (hA.false a).elim)
            (fun _ => y0) (funext fun a => (hA.false a).elim)
          exact hX0.false (d b0)
  · right; left
    simp only [not_forall, Function.Injective] at hinj
    obtain ⟨X, Y, r, hr, x1, x2, hx, hne⟩ := hinj
    have Lbij : ∀ {A B : Type} (l : A → B), L l → Function.Bijective l := by
      intro A B l hl
      refine ⟨?_, ?_⟩
      · intro a1 a2 ha
        by_contra hna
        obtain ⟨d, ⟨hd1, _⟩, _⟩ := h.2.2.2.2 l r hl hr (fun a => if a = a1 then x1 else x2)
          (fun _ => r x1) (by funext a; by_cases e : a = a1 <;> simp [e, hx])
        have e1 := congrFun hd1 a1
        have e2 := congrFun hd1 a2
        simp only [Function.comp_apply] at e1 e2
        rw [if_pos trivial] at e1
        rw [if_neg (Ne.symm hna)] at e2
        rw [ha] at e1
        exact hne (e1.symm.trans e2)
      · intro b
        by_contra hb
        push Not at hb
        obtain ⟨d, _, hu⟩ := h.2.2.2.2 l r hl hr (fun _ => x1) (fun _ => r x1) rfl
        have k1 := hu (fun _ => x1) ⟨rfl, rfl⟩
        have k2 := hu (fun b => if ∃ a, l a = b then x1 else x2) ⟨by funext a; simp, by
          funext b; by_cases e : ∃ a, l a = b <;> simp [e, hx]⟩
        have := congrFun (k2.trans k1.symm) b
        try dsimp only at this
        rw [if_neg (by push Not; exact hb)] at this
        exact hne this.symm
    intro A B f
    exact ⟨⟨Lbij f, fun hf => (h.1 f hf).1⟩, x5_Rchar L R h f
      (fun A B l hl => x5_lifts_bij_left l f (Lbij l hl))⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  classical
  refine ⟨fun L R h => x5_classify L R h, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun f hf => ⟨trivial, hf⟩, fun _ _ _ _ => trivial, fun f g hf hg => hg.comp hf,
      fun {A B} f => ⟨B, f, id, trivial, Function.bijective_id, rfl⟩,
      fun l r _ hr => x5_lifts_bij_right l r hr⟩
  · refine ⟨fun f hf => ⟨hf, trivial⟩, fun f g hf hg => hg.comp hf, fun _ _ _ _ => trivial,
      fun {A B} f => ⟨A, id, f, Function.bijective_id, trivial, rfl⟩,
      fun l r hl _ => x5_lifts_bij_left l r hl⟩
  · refine ⟨fun f hf => ⟨hf.2, hf.1⟩, fun f g hf hg => hg.comp hf, fun f g hf hg => hg.comp hf,
      fun {A B} f => ⟨Set.range f, Set.rangeFactorization f, Subtype.val,
        Set.rangeFactorization_surjective, Subtype.val_injective, rfl⟩,
      fun l r hl hr => x5_lifts_surj_inj l r hl hr⟩
  · refine ⟨fun f hf => ⟨fun ⟨b⟩ => ⟨(hf.2 b).choose⟩, Or.inl hf⟩,
      fun f g hf hg => fun hC => hf (hg hC), ?_, ?_,
      fun l r hl hr => x5_lifts_ne l r hl hr⟩
    · intro A B C f g hf hg
      rcases hf with hf | hf
      · rcases hg with hg | hg
        · exact Or.inl (hg.comp hf)
        · exact Or.inr ⟨fun a => hg.false (f a)⟩
      · exact Or.inr hf
    · intro A B f
      by_cases hA : Nonempty A
      · exact ⟨B, f, id, fun _ => hA, Or.inl Function.bijective_id, rfl⟩
      · rw [not_nonempty_iff] at hA
        exact ⟨A, id, f, fun h => h, Or.inr hA, rfl⟩
