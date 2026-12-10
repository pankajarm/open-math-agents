import OMAStatements.S_mo_325302
import Mathlib

theorem OMA.mo325302_tele : ∀ (m : ℕ) (d : Fin (m+1) → ℕ) (r : Fin m → ℕ),
    (∀ i : Fin m, d i.succ = d i.castSucc + r i) → d (Fin.last m) = d 0 + ∑ i, r i := by
  intro m
  induction m with
  | zero => intro d r _; simp
  | succ m ih =>
    intro d r h
    have := ih (fun j => d j.castSucc) (fun j => r j.castSucc) (fun j => by
      have := h j.castSucc
      simpa using this)
    rw [Fin.sum_univ_castSucc]
    have h2 := h (Fin.last m)
    simp only [Fin.succ_last, Fin.castSucc_zero] at h2 this
    rw [h2, this]
    simp [add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_325302.main := by
  intro k A _ _ _ _
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsNoetherianRing A := isNoetherian_of_tower k inferInstance
  obtain ⟨s, hh, hl⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A A
  have hsimple : ∀ i : Fin s.length,
      IsSimpleModule A (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) := fun i =>
    (covBy_iff_quot_is_simple (s.step i).le).1 (s.step i)
  have hex : ∀ i : Fin s.length, ∃ p : MaximalSpectrum A,
      Nonempty ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ p.asIdeal) := by
    intro i
    obtain ⟨I, hI, he⟩ := isSimpleModule_iff_quot_maximal.1 (hsimple i)
    exact ⟨⟨I, hI⟩, he⟩
  choose x hx using hex
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  refine ⟨Finset.univ, s, x, fun p => Finset.mem_univ p, hh, hl, hx, ?_⟩
  have hfin : ∀ N : Submodule A A, Module.Finite k N := fun N =>
    Module.Finite.of_injective (N.subtype.restrictScalars k) Subtype.val_injective
  have hstep : ∀ i : Fin s.length, Module.finrank k (s i.succ) =
      Module.finrank k (s i.castSucc) + Module.finrank k (A ⧸ (x i).asIdeal) := by
    intro i
    obtain ⟨e⟩ := hx i
    set N := s i.succ
    set P := (s i.castSucc).comap N.subtype
    have h1 := Submodule.finrank_quotient_add_finrank (P.restrictScalars k)
    have h2 : Module.finrank k (N ⧸ P.restrictScalars k) = Module.finrank k (A ⧸ (x i).asIdeal) :=
      ((Submodule.Quotient.restrictScalarsEquiv k P).trans (e.restrictScalars k)).finrank_eq
    have h3 : Module.finrank k (P.restrictScalars k) = Module.finrank k (s i.castSucc) :=
      ((Submodule.comapSubtypeEquivOfLe (s.step i).le).restrictScalars k).finrank_eq
    omega
  have ht := OMA.mo325302_tele s.length (fun j => Module.finrank k (s j))
    (fun i => Module.finrank k (A ⧸ (x i).asIdeal)) hstep
  rw [show s.toFun (Fin.last _) = ⊤ from hl, show s.toFun 0 = ⊥ from hh] at ht
  have e0 : Module.finrank k (⊥ : Submodule A A) = 0 := Module.finrank_zero_of_subsingleton
  have e1 : Module.finrank k (⊤ : Submodule A A) = Module.finrank k A :=
    (Submodule.topEquiv.restrictScalars k).finrank_eq
  rw [e0, e1, zero_add] at ht
  rw [ht]
  rw [← Finset.sum_fiberwise Finset.univ x (fun i => Module.finrank k (A ⧸ (x i).asIdeal))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const,
    smul_eq_mul]
  congr 1

