import OMAStatements.S_mo_336394_c2
import Mathlib

namespace P1Tate
open OMA.S_mo_336394_c2

section
variable {R : Type} [CommRing R]

theorem free_add (m n : ℤ → ℕ) : Iso (dsum (free R m) (free R n)) (free R (m + n)) := fun i =>
  ⟨(LinearEquiv.sumArrowLequivProdArrow (Fin (m i)) (Fin (n i)) R R).symm.trans
    (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)⟩

theorem iso_symm {M N : Graded R} (h : Iso M N) : Iso N M := fun i => (h i).map LinearEquiv.symm

theorem tate_free (n : ℤ →₀ ℕ) : IsTate (free R n) := by
  refine ⟨free R 0, n, ?_, ?_⟩
  · exact n.hasFiniteSupport
  · have := free_add (R := R) n 0
    rwa [add_zero] at this

theorem tate_mod {M : Graded R} (h : IsTate M) (i : ℤ) :
    Module.Finite R (M i) ∧ Module.Projective R (M i) := by
  obtain ⟨N, n, -, e⟩ := h
  obtain ⟨e⟩ : Nonempty ((M i × N i) ≃ₗ[R] (Fin (n i) → R)) := e i
  let f : M i →ₗ[R] (Fin (n i) → R) := e.toLinearMap ∘ₗ LinearMap.inl R (M i) (N i)
  let g : (Fin (n i) → R) →ₗ[R] M i := LinearMap.fst R (M i) (N i) ∘ₗ e.symm.toLinearMap
  have hgf : g ∘ₗ f = LinearMap.id := by
    ext x
    change (e.symm (e (x, 0))).1 = x
    rw [e.symm_apply_apply]
  refine ⟨Module.Finite.of_surjective g fun x => ⟨f x, LinearMap.congr_fun hgf x⟩,
    Module.Projective.of_split f g hgf⟩

variable [Nontrivial R]

theorem tate_supp {M : Graded R} (h : IsTate M) :
    (Function.support fun i => Module.finrank R (M i)).Finite := by
  obtain ⟨N, n, hn, e⟩ := h
  refine hn.subset fun i hi h0 => hi ?_
  obtain ⟨e⟩ : Nonempty ((M i × N i) ≃ₗ[R] (Fin (n i) → R)) := e i
  have h0' : n i = 0 := h0
  have : Subsingleton (Fin (n i) → R) := by
    rw [h0']; infer_instance
  have h2 : Subsingleton (M i × N i) := e.toEquiv.subsingleton
  have : Subsingleton (M i) := ⟨fun a b => congrArg Prod.fst (h2.elim (a, 0) (b, 0))⟩
  exact Module.finrank_zero_of_subsingleton

open Classical in
noncomputable def rk (M : Graded R) : ℤ →₀ ℕ :=
  if h : (Function.support fun i => Module.finrank R (M i)).Finite then Finsupp.ofSupportFinite _ h else 0

theorem rk_apply {M : Graded R} (h : IsTate M) (i : ℤ) : rk M i = Module.finrank R (M i) := by
  rw [rk, dif_pos (tate_supp h)]; rfl

theorem rk_free (n : ℤ →₀ ℕ) : rk (free R n) = n := by
  ext i
  rw [rk_apply (tate_free n)]
  exact Module.finrank_fin_fun R

theorem iso_free (hR : ProjFree R) {M : Graded R} (h : IsTate M) : Iso M (free R (rk M)) := by
  intro i
  obtain ⟨h1, h2⟩ := tate_mod h i
  have := hR (M i) h1 h2
  rw [free, rk_apply h]
  exact ⟨(Module.finBasis R (M i)).equivFun⟩

theorem tate_dsum {M N : Graded R} (hM : IsTate M) (hN : IsTate N) : IsTate (dsum M N) := by
  obtain ⟨M', m, hm, e⟩ := hM
  obtain ⟨N', n, hn, e'⟩ := hN
  refine ⟨dsum M' N', m + n, (hm.union hn).subset ?_, fun i => ?_⟩
  · intro i hi
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hi (by simp [hc.1, hc.2])
  · obtain ⟨a⟩ := e i
    obtain ⟨b⟩ := e' i
    obtain ⟨d⟩ := free_add (R := R) m n i
    exact ⟨((LinearEquiv.prodProdProdComm R (M i) (N i) (M' i) (N' i)).trans (a.prodCongr b)).trans d⟩

theorem rk_dsum (hR : ProjFree R) {M N : Graded R} (hM : IsTate M) (hN : IsTate N) :
    rk (dsum M N) = rk M + rk N := by
  ext i
  obtain ⟨h1, h2⟩ := tate_mod hM i
  obtain ⟨h3, h4⟩ := tate_mod hN i
  have := hR (M i) h1 h2
  have := hR (N i) h3 h4
  rw [rk_apply (tate_dsum hM hN), Finsupp.add_apply, rk_apply hM, rk_apply hN]
  exact Module.finrank_prod

theorem rk_iso {M N : Graded R} (hM : IsTate M) (hN : IsTate N) (h : Iso M N) : rk M = rk N := by
  ext i
  obtain ⟨e⟩ := h i
  rw [rk_apply hM, rk_apply hN, e.finrank_eq]

theorem twist_eq (j : ℤ) : twist R j = free R (Finsupp.single j 1) := by
  unfold twist
  congr 1
  ext i
  rw [Finsupp.single_apply]
  simp [eq_comm]

noncomputable def poly : (ℤ →₀ ℕ) →+ LaurentPolynomial ℤ :=
  Finsupp.liftAddHom fun j => (multiplesHom _ (LaurentPolynomial.T j : LaurentPolynomial ℤ))

theorem poly_single (j : ℤ) : poly (Finsupp.single j 1) = LaurentPolynomial.T j := by
  simp [poly]

theorem value {S : Type} [CommRing S] (L : Sˣ) (χ : Graded R → S) (hχ : IsAdditive χ)
    (hL : ∀ j : ℤ, χ (twist R j) = ((L ^ j : Sˣ) : S)) (n : ℤ →₀ ℕ) :
    χ (free R n) = LaurentPolynomial.eval₂ (Int.castRingHom S) L (poly n) := by
  have hadd : ∀ m n : ℤ →₀ ℕ, χ (free R ⇑(m + n)) = χ (free R m) + χ (free R n) := by
    intro m n
    rw [← hχ.2 _ _ (tate_free m) (tate_free n)]
    refine hχ.1 _ _ (tate_free _) (tate_dsum (tate_free m) (tate_free n)) ?_
    rw [Finsupp.coe_add]
    exact iso_symm (free_add _ _)
  let F : (ℤ →₀ ℕ) →+ S := AddMonoidHom.mk' (fun n => χ (free R n)) hadd
  let G : (ℤ →₀ ℕ) →+ S := (LaurentPolynomial.eval₂ (Int.castRingHom S) L).toAddMonoidHom.comp poly
  have hFG : F = G := by
    refine Finsupp.addHom_ext' fun j => AddMonoidHom.ext_nat ?_
    change χ (free R (Finsupp.single j 1)) =
      LaurentPolynomial.eval₂ (Int.castRingHom S) L (poly (Finsupp.single j 1))
    rw [← twist_eq, hL, poly_single, LaurentPolynomial.eval₂_T]
  exact DFunLike.congr_fun hFG n

end

end P1Tate

open P1Tate OMA.S_mo_336394_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_336394_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ P _ _ _ _
    exact Module.free_of_flat_of_isLocalRing
  · intro R _ _ _ P _ _ _ _
    exact Module.free_of_finite_type_torsion_free'
  · intro R _ _ hR
    refine ⟨fun M => poly (rk M), ⟨fun M N hM hN h => ?_, fun M N hM hN => ?_⟩, fun j => ?_, ?_⟩
    · exact congrArg poly (rk_iso hM hN h)
    · change poly (rk (dsum M N)) = _
      rw [rk_dsum hR hM hN, map_add]
    · change poly (rk (twist R j)) = _
      rw [twist_eq, rk_free, poly_single]
    · intro S _ L χ hχ hL M hM
      rw [hχ.1 _ _ hM (tate_free (rk M)) (iso_free hR hM)]
      exact value L χ hχ hL (rk M)
