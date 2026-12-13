import OMAStatements.S_mo_275163
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_275163

universe u v

/-- Induced map on cocycles. -/
def x200w6_cyc {C : ℤ → Type u} [∀ p, AddCommGroup (C p)] {E : ℤ → Type v}
    [∀ p, AddCommGroup (E p)]
    (dC : ∀ p : ℤ, C p →+ C (p + 1)) (dE : ∀ p : ℤ, E p →+ E (p + 1))
    (f : ∀ p : ℤ, C p →+ E p)
    (hf : ∀ (p : ℤ) (x : C p), dE p (f p x) = f (p + 1) (dC p x)) (p : ℤ) :
    (dC (p + 1)).ker →+ (dE (p + 1)).ker where
  toFun z := ⟨f (p + 1) z.1, by
    show dE (p + 1) (f (p + 1) z.1) = 0
    rw [hf (p + 1) z.1, z.2, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    exact map_add _ _ _

/-- Induced map on cohomology. -/
def x200w6_coh {C : ℤ → Type u} [∀ p, AddCommGroup (C p)] {E : ℤ → Type v}
    [∀ p, AddCommGroup (E p)]
    (dC : ∀ p : ℤ, C p →+ C (p + 1)) (dE : ∀ p : ℤ, E p →+ E (p + 1))
    (f : ∀ p : ℤ, C p →+ E p)
    (hf : ∀ (p : ℤ) (x : C p), dE p (f p x) = f (p + 1) (dC p x)) (p : ℤ) :
    Cohom dC p →+ Cohom dE p :=
  QuotientAddGroup.map _ _ (x200w6_cyc dC dE f hf p) (by
    rintro z ⟨y, hy⟩
    refine ⟨f p y, ?_⟩
    rw [hf p y, hy]
    rfl)

theorem x200w6_coh_mk {C : ℤ → Type u} [∀ p, AddCommGroup (C p)] {E : ℤ → Type v}
    [∀ p, AddCommGroup (E p)]
    (dC : ∀ p : ℤ, C p →+ C (p + 1)) (dE : ∀ p : ℤ, E p →+ E (p + 1))
    (f : ∀ p : ℤ, C p →+ E p)
    (hf : ∀ (p : ℤ) (x : C p), dE p (f p x) = f (p + 1) (dC p x)) (p : ℤ)
    (z : (dC (p + 1)).ker) :
    x200w6_coh dC dE f hf p (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (x200w6_cyc dC dE f hf p z) := rfl

theorem x200w6_inv {C : ℤ → Type u} [∀ p, AddCommGroup (C p)] {E : ℤ → Type v}
    [∀ p, AddCommGroup (E p)]
    (dC : ∀ p : ℤ, C p →+ C (p + 1)) (dE : ∀ p : ℤ, E p →+ E (p + 1))
    (f : ∀ p : ℤ, C p →+ E p) (g : ∀ p : ℤ, E p →+ C p)
    (hf : ∀ (p : ℤ) (x : C p), dE p (f p x) = f (p + 1) (dC p x))
    (hg : ∀ (p : ℤ) (x : E p), dC p (g p x) = g (p + 1) (dE p x))
    (A : ∀ p : ℤ, C (p + 1) →+ C p)
    (hA : ∀ (p : ℤ) (x : C (p + 1)),
        x - g (p + 1) (f (p + 1) x) = dC p (A p x) + A (p + 1) (dC (p + 1) x))
    (p : ℤ) (q : Cohom dC p) :
    x200w6_coh dE dC g hg p (x200w6_coh dC dE f hf p q) = q := by
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    rw [x200w6_coh_mk, x200w6_coh_mk, QuotientAddGroup.eq]
    refine ⟨A p z.1, ?_⟩
    have h1 := hA p z.1
    rw [z.2, map_zero, add_zero] at h1
    show dC p (A p z.1) = -(g (p + 1) (f (p + 1) z.1)) + z.1
    rw [← h1]
    abel

theorem x200w6_sol {Ω : ℤ → Type u} {D : ℤ → Type v} [∀ p, AddCommGroup (Ω p)]
      [∀ p, AddCommGroup (D p)]
      (dΩ : ∀ p : ℤ, Ω p →+ Ω (p + 1))
      (dD : ∀ p : ℤ, D p →+ D (p + 1))
      (i : ∀ p : ℤ, Ω p →+ D p)
      (R : ∀ p : ℤ, D p →+ Ω p)
      (AΩ : ∀ p : ℤ, Ω (p + 1) →+ Ω p)
      (AD : ∀ p : ℤ, D (p + 1) →+ D p)
      (hi : ∀ (p : ℤ) (x : Ω p), dD p (i p x) = i (p + 1) (dΩ p x))
      (hR : ∀ (p : ℤ) (x : D p), dΩ p (R p x) = R (p + 1) (dD p x))
      (h1 : ∀ (p : ℤ) (x : Ω (p + 1)),
        x - R (p + 1) (i (p + 1) x) = dΩ p (AΩ p x) + AΩ (p + 1) (dΩ (p + 1) x))
      (h2 : ∀ (p : ℤ) (x : D (p + 1)),
        x - i (p + 1) (R (p + 1) x) = dD p (AD p x) + AD (p + 1) (dD (p + 1) x))
      (p : ℤ) :
        ∃ e : Cohom dΩ p ≃+ Cohom dD p,
          ∀ z : (dΩ (p + 1)).ker,
            e (QuotientAddGroup.mk z) =
              QuotientAddGroup.mk ⟨i (p + 1) z.1, by
                show dD (p + 1) (i (p + 1) z.1) = 0
                rw [hi (p + 1) z.1, z.2, map_zero]⟩ :=
  ⟨{ toFun := x200w6_coh dΩ dD i hi p
     invFun := x200w6_coh dD dΩ R hR p
     left_inv := fun q => x200w6_inv dΩ dD i R hi hR AΩ h1 p q
     right_inv := fun q => x200w6_inv dD dΩ R i hR hi AD h2 p q
     map_add' := map_add _ }, fun _ => rfl⟩

end OMA.S_mo_275163

theorem OMA.solution : type_of% @OMA.S_mo_275163.main :=
  fun dΩ dD i R AΩ AD hi hR h1 h2 p => OMA.S_mo_275163.x200w6_sol dΩ dD i R AΩ AD hi hR h1 h2 p
