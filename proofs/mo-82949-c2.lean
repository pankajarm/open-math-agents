import OMAStatements.S_mo_82949_c2
import Mathlib

open OMA.S_mo_82949_c2

namespace FlagConv

variable {G : Type} [Group G]

lemma exists_desc (I : Subgroup G) (A₁ A₂ : G ⧸ I → ℂ) (h : Invariant I A₂) :
    ∃ A : Twisted I I → ℂ, ∀ a, A (q I I a) = A₁ (p I a).1 * A₂ (p I a).2 := by
  refine ⟨Quotient.lift (fun a => A₁ (p I a).1 * A₂ (p I a).2) ?_, fun a => rfl⟩
  rintro a b ⟨j, hj, rfl⟩
  have h1 : (QuotientGroup.mk (a.1 * j) : G ⧸ I) = QuotientGroup.mk a.1 :=
    (QuotientGroup.mk_mul_of_mem a.1 hj)
  simp only [p, h1, h _ (I.inv_mem hj)]

/-- The fibre of `m` over `x I` is `G/I`, through `y ↦ [y, y⁻¹ x]`. -/
noncomputable def fibre (I : Subgroup G) (x : G) :
    (G ⧸ I) ≃ {z : Twisted I I // m I I z = QuotientGroup.mk x} := by
  refine Equiv.ofBijective
    (fun y => ⟨q I I (y.out, QuotientGroup.mk (y.out⁻¹ * x)), ?_⟩) ⟨?_, ?_⟩
  · show y.out • (QuotientGroup.mk (y.out⁻¹ * x) : G ⧸ I) = _
    show (QuotientGroup.mk (y.out * (y.out⁻¹ * x)) : G ⧸ I) = _
    rw [mul_inv_cancel_left]
  · intro y y' h
    obtain ⟨j, hj, h2⟩ := Quotient.exact (congrArg Subtype.val h)
    have h3 : y'.out = y.out * j := congrArg Prod.fst h2
    have : (QuotientGroup.mk y'.out : G ⧸ I) = QuotientGroup.mk y.out := by
      rw [h3]; exact QuotientGroup.mk_mul_of_mem _ hj
    simpa using this.symm
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with
    | h a =>
      obtain ⟨g, v⟩ := a
      have hz' : g • v = QuotientGroup.mk x := hz
      refine ⟨QuotientGroup.mk g, Subtype.ext ?_⟩
      obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul I g
      refine (Quotient.sound ⟨(i : G), i.2, ?_⟩ : (Quotient.mk _ _ : Twisted I I) = Quotient.mk _ _).symm
      have hv : v = g⁻¹ • (QuotientGroup.mk x : G ⧸ I) := by rw [← hz', inv_smul_smul]
      rw [hv]
      show _ = (g * (i : G), (i : G)⁻¹ • g⁻¹ • (QuotientGroup.mk x : G ⧸ I))
      rw [hi, ← mul_smul, ← mul_inv_rev]
      rfl

end FlagConv

open FlagConv in
theorem OMA.solution : type_of% @OMA.S_mo_82949_c2.main := by
  intro G _ I J hIJ
  refine ⟨fun A₁ A₂ h => ?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_desc I A₁ A₂ h
    refine ⟨A, ⟨hA, fun x => ?_⟩, ?_⟩
    · refine (finsum_eq_of_bijective (fibre I x) (fibre I x).bijective (fun y => ?_)).symm
      show _ = A (q I I (y.out, QuotientGroup.mk (y.out⁻¹ * x)))
      rw [hA]
      simp [p]
    · rintro B ⟨hB, -⟩
      funext z
      induction z using Quotient.inductionOn with
      | h a => exact (hB a).trans (hA a).symm
  · intro h
    refine le_antisymm (fun j hj => ?_) hIJ
    classical
    have inv : Invariant I (fun x : G ⧸ I => if x = QuotientGroup.mk 1 then (1 : ℂ) else 0) := by
      intro i hi x
      have e : i • (QuotientGroup.mk 1 : G ⧸ I) = QuotientGroup.mk 1 := by
        show (QuotientGroup.mk (i * 1) : G ⧸ I) = _
        rw [mul_one, QuotientGroup.eq]; simpa using hi
      have : i • x = QuotientGroup.mk 1 ↔ x = QuotientGroup.mk 1 := by
        constructor
        · intro hx; rw [← e] at hx; exact smul_left_cancel i hx
        · rintro rfl; exact e
      simp only [this]
    obtain ⟨A, hA⟩ := h _ _ inv inv
    have h1 := hA (1, QuotientGroup.mk 1)
    have h2 := hA (1 * j, j⁻¹ • QuotientGroup.mk 1)
    have e : q I J (1, QuotientGroup.mk 1) = q I J (1 * j, j⁻¹ • QuotientGroup.mk 1) :=
      Quotient.sound ⟨j, hj, rfl⟩
    rw [← e, h1] at h2
    by_contra hne
    have : ¬ ((QuotientGroup.mk (1 * j) : G ⧸ I) = QuotientGroup.mk 1) := by
      rw [one_mul, QuotientGroup.eq]; simpa using hne
    simp only [p, this] at h2
    simp at h2
  · rintro rfl A₁ A₂ - h
    exact exists_desc _ A₁ A₂ h
