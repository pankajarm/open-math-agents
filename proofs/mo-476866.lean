import OMAStatements.S_mo_476866
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_476866

namespace OMA.P476866

theorem part_comm (R : Type) [CommRing R] (ι : Type) (I : TwoSidedIdeal (FreeAlgebra R ι))
    (h : ∀ a b : ι,
      FreeAlgebra.ι R a * FreeAlgebra.ι R b - FreeAlgebra.ι R b * FreeAlgebra.ι R a ∈ I)
    (x y : (TwoSidedIdeal.orderIsoRingCon I).Quotient) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (TwoSidedIdeal.orderIsoRingCon I) x
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (TwoSidedIdeal.orderIsoRingCon I) y
  set c := TwoSidedIdeal.orderIsoRingCon I with hc
  let f := c.mk'
  have hι : ∀ a b : ι, Commute (f (FreeAlgebra.ι R a)) (f (FreeAlgebra.ι R b)) := by
    intro a b
    show f _ * f _ = f _ * f _
    rw [← map_mul, ← map_mul]
    show ((FreeAlgebra.ι R a * FreeAlgebra.ι R b : FreeAlgebra R ι) : c.Quotient) =
      ((FreeAlgebra.ι R b * FreeAlgebra.ι R a : FreeAlgebra R ι) : c.Quotient)
    rw [RingCon.eq, hc, TwoSidedIdeal.orderIsoRingCon_apply, TwoSidedIdeal.rel_iff]
    exact h a b
  have halg : ∀ (r : R) (b : FreeAlgebra R ι),
      Commute (f (algebraMap R (FreeAlgebra R ι) r)) (f b) := by
    intro r b
    show f _ * f _ = f _ * f _
    rw [← map_mul, ← map_mul, Algebra.commutes]
  have h1 : ∀ (a : ι) (b : FreeAlgebra R ι), Commute (f (FreeAlgebra.ι R a)) (f b) := by
    intro a b
    induction b using FreeAlgebra.induction with
    | grade0 r => exact (halg r _).symm
    | grade1 x => exact hι a x
    | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv
    | add u v hu hv => rw [map_add]; exact hu.add_right hv
  have h2 : ∀ a b : FreeAlgebra R ι, Commute (f a) (f b) := by
    clear a b
    intro a b
    induction a using FreeAlgebra.induction with
    | grade0 r => exact halg r b
    | grade1 x => exact h1 x b
    | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv
    | add u v hu hv => rw [map_add]; exact hu.add_left hv
  exact h2 a b

noncomputable def symE (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial.symmetricSubalgebra (Fin n) R :=
  MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)

theorem sym_noeth (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPolynomial.symmetricSubalgebra (Fin n) R) :=
  isNoetherianRing_of_ringEquiv _ (symE R n).toRingEquiv

theorem sym_fp (R : Type) [CommRing R] (n : ℕ) :
    Algebra.FinitePresentation R (MvPolynomial.symmetricSubalgebra (Fin n) R) :=
  Algebra.FinitePresentation.equiv (symE R n)

theorem sym_dim (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ringKrullDim (MvPolynomial.symmetricSubalgebra (Fin n) R) = ringKrullDim R + n := by
  rw [← ringKrullDim_eq_of_ringEquiv (symE R n).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem loc_dim_le {S : Type} [CommRing S] (f : S) :
    ringKrullDim (Localization.Away f) ≤ ringKrullDim S := by
  apply Order.krullDim_le_of_strictMono
    (fun I ↦ (⟨Ideal.comap (algebraMap S (Localization.Away f)) I.asIdeal, inferInstance⟩ :
      PrimeSpectrum S))
  intro p q hpq
  have hle : p.asIdeal ≤ q.asIdeal := hpq.le
  have hne : p.asIdeal ≠ q.asIdeal := fun h => hpq.ne (PrimeSpectrum.ext h)
  refine lt_of_le_of_ne ?_ ?_
  · show Ideal.comap _ p.asIdeal ≤ Ideal.comap _ q.asIdeal
    exact Ideal.comap_mono hle
  · intro h
    apply hne
    have h' := congrArg PrimeSpectrum.asIdeal h
    have := congrArg (Ideal.map (algebraMap S (Localization.Away f))) h'
    simp only [IsLocalization.map_under (Submonoid.powers f)] at this
    exact this

theorem detChar_eq (R : Type) [CommRing R] (n : ℕ) :
    (symE R (n + 1)).symm (detChar R n) = MvPolynomial.X (Fin.last n) := by
  have := MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin (n + 1)) (R := R)
    (Fintype.card_fin (n + 1)) (Fin.last n)
  simpa [symE, detChar] using this

theorem gl_props (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (glCharRing R n) ∧
      Algebra.FinitePresentation R (glCharRing R n) ∧
      ringKrullDim (glCharRing R n) ≤ ringKrullDim R + (n + 1 : ℕ) := by
  have := sym_noeth R (n + 1)
  have := sym_fp R (n + 1)
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact (loc_dim_le _).trans (sym_dim R (n + 1)).le

theorem gl_dim_ge (k : Type) [Field k] (n : ℕ) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (glCharRing k n) := by
  let S := MvPolynomial.symmetricSubalgebra (Fin (n + 1)) k
  let L := glCharRing k n
  let d : S := detChar k n
  let e := (symE k (n + 1)).symm
  let ψ : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval (fun i : Fin (n + 1) =>
      if h : (i : ℕ) < n then MvPolynomial.X ⟨i, h⟩ else 1)
  let g : S →+* MvPolynomial (Fin n) k := (ψ.comp e.toAlgHom).toRingHom
  have hgd : g d = 1 := by
    show ψ (e d) = 1
    rw [show e d = MvPolynomial.X (Fin.last n) from detChar_eq k n]
    simp [ψ]
  have hg : IsUnit (g d) := by rw [hgd]; exact isUnit_one
  let φ : L →+* MvPolynomial (Fin n) k := IsLocalization.Away.lift d hg
  have hφ : ∀ a : S, φ (algebraMap S L a) = ψ (e a) := fun a =>
    IsLocalization.Away.lift_eq d hg a
  have hψr : ψ.comp (MvPolynomial.rename Fin.castSucc) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [ψ]
  have hsurj : Function.Surjective φ := by
    intro p
    refine ⟨algebraMap S L (e.symm (MvPolynomial.rename Fin.castSucc p)), ?_⟩
    rw [hφ, AlgEquiv.apply_symm_apply]
    exact congrArg (fun F : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k => F p) hψr
  have hd0 : d ≠ 0 := by
    intro h
    have : e d = 0 := by rw [h, map_zero]
    rw [show e d = MvPolynomial.X (Fin.last n) from detChar_eq k n] at this
    exact MvPolynomial.X_ne_zero _ this
  have hM : Submonoid.powers d ≤ nonZeroDivisors S :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hd0
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hM
  let y : L := algebraMap S L (e.symm (MvPolynomial.X (Fin.last n) - 1))
  have hy : y ≠ 0 := by
    intro h
    have h1 := IsLocalization.injective L hM (h.trans (map_zero _).symm)
    have h2 : MvPolynomial.X (Fin.last n) - 1 = (0 : MvPolynomial (Fin (n + 1)) k) := by
      have := congrArg e h1
      rwa [AlgEquiv.apply_symm_apply, map_zero] at this
    have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h2
    simp at h3
  have hφy : φ y = 0 := by
    show φ (algebraMap S L _) = 0
    rw [hφ, AlgEquiv.apply_symm_apply]
    simp [ψ]
  have hq := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hy)
  let φq : L ⧸ Ideal.span {y} →+* MvPolynomial (Fin n) k :=
    Ideal.Quotient.lift (Ideal.span {y}) φ (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hφy, mul_zero])
  have hφq : Function.Surjective φq := Ideal.Quotient.lift_surjective_of_surjective _ _ hsurj
  have hdim := ringKrullDim_le_of_surjective φq hφq
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at hdim
  refine le_trans ?_ hq
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left hdim 1

end OMA.P476866

open OMA.P476866 in
theorem OMA.solution : type_of% @OMA.S_mo_476866.main := by
  refine ⟨part_comm, ?_, gl_props, ?_⟩
  · intro R _ _ n
    exact ⟨sym_noeth R n, sym_fp R n, sym_dim R n⟩
  · intro k _ n
    refine le_antisymm ?_ (gl_dim_ge k n)
    have := (gl_props k n).2.2
    rwa [ringKrullDim_eq_zero_of_field, zero_add] at this
