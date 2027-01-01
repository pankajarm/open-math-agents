import OMAStatements.S_mo_323549_c2
import Mathlib

open OMA.S_mo_323549_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_323549_c2.main := by
  intro X BG BH EG EH G H _ _ _ _ θ π ρ Bθ F f hπ hGfib hρ hHfib hfree hF hFeq
  -- the map on representatives
  let A0 : PB f π × H → PB (fun x => Bθ (f x)) ρ :=
    fun a => ⟨(a.1.val.1, a.2 • F a.1.val.2), by
      show Bθ (f a.1.val.1) = ρ (a.2 • F a.1.val.2)
      rw [hρ, hF, a.1.property]⟩
  have hA0 : ∀ a b, rel θ f π a b → A0 a = A0 b := by
    rintro a b ⟨g, h1, h2, h3⟩
    apply Subtype.ext
    simp only [A0, h1, h2, hFeq, smul_smul, h3]
  let A : Quot (rel θ f π) → PB (fun x => Bθ (f x)) ρ := Quot.lift A0 hA0
  have hinj : Function.Injective A := by
    rintro ⟨a⟩ ⟨b⟩ hab
    have hab' := congrArg Subtype.val hab
    change (a.1.val.1, a.2 • F a.1.val.2) = (b.1.val.1, b.2 • F b.1.val.2) at hab'
    rw [Prod.mk.injEq] at hab'
    obtain ⟨hx, hh⟩ := hab'
    have hpi : π a.1.val.2 = π b.1.val.2 := by
      rw [← a.1.property, ← b.1.property, hx]
    obtain ⟨g, hg⟩ := hGfib _ _ hpi
    apply Quot.sound
    refine ⟨g, hx.symm, hg, ?_⟩
    rw [hg, hFeq, smul_smul] at hh
    exact (hfree _ _ _ hh).symm
  have hsurj : Function.Surjective A := by
    rintro ⟨⟨x, e''⟩, hx⟩
    obtain ⟨e, he⟩ := hπ (f x)
    have hr : ρ (F e) = ρ e'' := by rw [hF, he]; exact hx
    obtain ⟨h, hh⟩ := hHfib _ _ hr
    refine ⟨Quot.mk _ (⟨(x, e), he.symm⟩, h), ?_⟩
    apply Subtype.ext
    change (x, h • F e) = (x, e'')
    rw [hh]
  -- the action of `H` on the quotient
  let act : H → Quot (rel θ f π) → Quot (rel θ f π) := fun h' =>
    Quot.map (fun a => (a.1, h' * a.2)) (by
      rintro a b ⟨g, h1, h2, h3⟩
      exact ⟨g, h1, h2, by show h' * b.2 * θ g = h' * a.2; rw [mul_assoc, h3]⟩)
  let inst : MulAction H (Quot (rel θ f π)) :=
    { smul := act
      one_smul := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk _) (Prod.ext rfl (one_mul _))
      mul_smul := by
        rintro x y ⟨a⟩
        exact congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc _ _ _)) }
  let q : Quot (rel θ f π) → X := Quot.lift (fun a => a.1.val.1) (by
    rintro a b ⟨g, h1, -, -⟩
    exact h1.symm)
  have hAq : ∀ z, (A z).val.1 = q z := by rintro ⟨a⟩; rfl
  have hAact : ∀ (h : H) z, (A (h • z)).val.2 = h • (A z).val.2 := by
    rintro h ⟨a⟩
    exact mul_smul h a.2 (F a.1.val.2)
  refine ⟨inst, q, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, A, ⟨hinj, hsurj⟩, ?_⟩
  · intro x
    obtain ⟨e, he⟩ := hπ (f x)
    exact ⟨Quot.mk _ (⟨(x, e), he.symm⟩, 1), rfl⟩
  · intro h z hz
    have h1 := hAact h z
    rw [hz] at h1
    refine hfree h 1 (A z).val.2 ?_
    rw [one_smul]
    exact h1.symm
  · intro z w
    constructor
    · intro hzw
      have hr : ρ (A z).val.2 = ρ (A w).val.2 := by
        rw [← (A z).property, ← (A w).property]
        show Bθ (f (A z).val.1) = Bθ (f (A w).val.1)
        rw [hAq, hAq, hzw]
      obtain ⟨h, hh⟩ := hHfib _ _ hr
      refine ⟨h, hinj (Subtype.ext (Prod.ext ?_ ?_))⟩
      · rw [hAq, hAq, ← hzw]
        obtain ⟨a⟩ := z
        rfl
      · rw [hAact, hh]
    · rintro ⟨h, rfl⟩
      obtain ⟨a⟩ := z
      rfl
  · intro A'
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext z
      obtain ⟨p, h⟩ := z
      apply Subtype.ext
      refine Prod.ext (h1 _) ?_
      have e : Quot.mk (rel θ f π) (p, h) = h • Quot.mk (rel θ f π) (p, 1) :=
        congrArg (Quot.mk _) (Prod.ext rfl (mul_one h).symm)
      rw [e, h2, h3]
      exact (hAact h (Quot.mk _ (p, 1))).symm ▸ (by
        show h • F p.val.2 = h • ((1 : H) • F p.val.2)
        rw [one_smul])
    · rintro rfl
      exact ⟨hAq, hAact, fun p => one_smul H _⟩
