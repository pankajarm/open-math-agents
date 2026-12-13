import OMAStatements.S_mo_444582
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

theorem OMA.x212w7_part2 (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    (L : Type) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    (hs : Function.Surjective (algebraMap A L)) :
    ∃ f : Derivation k L L →ₗ[L] Derivation k A L,
      Function.Injective f ∧ ∀ D a, f D a = D (algebraMap A L a) := by
  refine ⟨Derivation.compAlgebraMapL k A L L, ?_, fun D a => rfl⟩
  intro D₁ D₂ h
  ext x
  obtain ⟨a, rfl⟩ := hs x
  have := congrArg (fun D : Derivation k A L => D a) h
  simpa using this

theorem OMA.x212w7_kill (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k)
    (d : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) (x : MvPolynomial (Fin 2) k)
    (hx : Ideal.Quotient.mkₐ k (OMA.S_mo_444582.insepIdeal k p s t) x = 0) :
    Ideal.Quotient.mkₐ k (OMA.S_mo_444582.insepIdeal k p s t) (d x) = 0 := by
  set I := OMA.S_mo_444582.insepIdeal k p s t
  set π := Ideal.Quotient.mkₐ k I
  have hg : ∀ (i : Fin 2) (c : k), X i ^ p - C c ∈ I → π (X i ^ p - C c) = 0 ∧
      π (d (X i ^ p - C c)) = 0 := by
    intro i c hm
    refine ⟨(Ideal.Quotient.eq_zero_iff_mem).2 hm, ?_⟩
    rw [map_sub, Derivation.leibniz_pow]
    have hC : d (C c) = 0 := by
      have : (C c : MvPolynomial (Fin 2) k) = algebraMap k _ c := rfl
      rw [this, Derivation.map_algebraMap]
    rw [hC, sub_zero, nsmul_eq_mul, map_mul, map_natCast]
    have : (p : MvPolynomial (Fin 2) k ⧸ I) = algebraMap k _ (p : k) := (map_natCast _ p).symm
    rw [this, CharP.cast_eq_zero, map_zero, zero_mul]
  have h1 := hg 0 s (Ideal.subset_span (by simp))
  have h2 := hg 1 t (Ideal.subset_span (by simp))
  have hxI : x ∈ I := (Ideal.Quotient.eq_zero_iff_mem).1 hx
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hxI
  simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul, h1.1, h1.2, h2.1, h2.2]
  ring

theorem OMA.x212w7_part1 (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k) :
    Nonempty
      (Derivation k
        (MvPolynomial (Fin 2) k ⧸ OMA.S_mo_444582.insepIdeal k p s t)
        (MvPolynomial (Fin 2) k ⧸ OMA.S_mo_444582.insepIdeal k p s t) ≃ₗ[
          MvPolynomial (Fin 2) k ⧸ OMA.S_mo_444582.insepIdeal k p s t]
        (Fin 2 → (MvPolynomial (Fin 2) k ⧸ OMA.S_mo_444582.insepIdeal k p s t))) := by
  set I := OMA.S_mo_444582.insepIdeal k p s t
  let π := Ideal.Quotient.mkₐ k I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k I
  let Φ : Derivation k (MvPolynomial (Fin 2) k ⧸ I) (MvPolynomial (Fin 2) k ⧸ I) →ₗ[
      MvPolynomial (Fin 2) k ⧸ I] (Fin 2 → (MvPolynomial (Fin 2) k ⧸ I)) :=
    { toFun := fun D i => D (π (X i))
      map_add' := fun D₁ D₂ => by funext i; simp
      map_smul' := fun c D => by funext i; simp }
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro D hD
    have hX : ∀ i, D (π (X i)) = 0 := fun i => congrFun hD i
    ext y
    obtain ⟨y, rfl⟩ := hπ y
    simp only [Derivation.zero_apply]
    induction y using MvPolynomial.induction_on with
    | C a =>
      have : π (C a) = algebraMap k _ a := rfl
      rw [this, Derivation.map_algebraMap]
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | mul_X f i hf => rw [map_mul, Derivation.leibniz, hf, hX, smul_zero, smul_zero, add_zero]
  · intro v
    choose w hw using fun i => hπ (v i)
    let d : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) := mkDerivation k w
    have hd : ∀ x, π x = 0 → π (d x) = 0 := fun x hx => OMA.x212w7_kill k p s t d x hx
    refine ⟨Derivation.liftOfSurjective hπ hd, ?_⟩
    funext i
    show Derivation.liftOfSurjective hπ hd (π (X i)) = v i
    rw [Derivation.liftOfSurjective_apply]
    simp [d, mkDerivation_X, hw]

theorem OMA.x212w7_noinj (L : Type) [CommRing L] [Nontrivial L]
    (Ψ : (Fin 2 → L) →ₗ[L] L) (hΨ : Function.Injective Ψ) : False := by
  set u := Ψ (Pi.single 0 1)
  set w := Ψ (Pi.single 1 1)
  have h : Ψ (w • Pi.single 0 1 - u • Pi.single 1 1) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  rw [← map_zero Ψ] at h
  have h0 := congrFun (hΨ h) 0
  have h1 := congrFun (hΨ h) 1
  simp at h0 h1
  have : Ψ (Pi.single 0 1) = Ψ 0 := by rw [map_zero]; exact h1
  have := congrFun (hΨ this) 0
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_444582.main := by
  refine ⟨fun k _ p _ s t => OMA.x212w7_part1 k p s t,
    fun k _ A _ _ L _ _ _ _ hs => OMA.x212w7_part2 k A L hs, ?_⟩
  intro k _ p _ s t _ A _ _ _ _ hs
  rintro ⟨g, hg⟩
  obtain ⟨e⟩ := OMA.x212w7_part1 k p s t
  obtain ⟨f, hf, -⟩ := OMA.x212w7_part2 k A _ hs
  exact OMA.x212w7_noinj _ ((g.comp f).comp e.symm.toLinearMap)
    (hg.comp (hf.comp e.symm.injective))
