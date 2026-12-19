import OMAStatements.S_mo_215162
import Mathlib
-- Credit: @pankajarm

namespace OMA.P215162

open OMA.S_mo_215162

theorem fin_mid {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] (f : C →ₗ[ℂ] B) (g : B →ₗ[ℂ] A) (h : Function.Exact f g)
    [FiniteDimensional ℂ C] [FiniteDimensional ℂ A] : FiniteDimensional ℂ B := by
  have : FiniteDimensional ℂ (LinearMap.ker g) := by
    rw [h.linearMap_ker_eq]; infer_instance
  have : FiniteDimensional ℂ (B ⧸ LinearMap.ker g) :=
    LinearEquiv.finiteDimensional (g.quotKerEquivRange).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

theorem fiber_trivial {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] V) (g : V →ₗ[ℂ] W) (h : W →ₗ[ℂ] V)
    (h1 : Function.Exact f g) (h2 : Function.Exact g h) (h3 : Function.Exact h f)
    (hf : Function.Injective f) [FiniteDimensional ℂ V] : Subsingleton W := by
  have hs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf
  have hg : ∀ v, g v = 0 := by
    intro v
    obtain ⟨w, rfl⟩ := hs v
    exact (h1 _).mpr ⟨w, rfl⟩
  have hh : ∀ w, h w = 0 := by
    intro w
    have : f (h w) = 0 := (h3 _).mpr ⟨w, rfl⟩
    exact hf (by rw [this, map_zero])
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by
    obtain ⟨v, hv⟩ := (h2 a).mp (hh a)
    rw [← hv, hg]
  have hb : b = 0 := by
    obtain ⟨v, hv⟩ := (h2 b).mp (hh b)
    rw [← hv, hg]
  rw [ha, hb]

theorem exists_inj {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (u : Module.End ℂ V) : ∃ a : ℂ, LinearMap.ker (u - a • (1 : Module.End ℂ V)) = ⊥ := by
  obtain ⟨a, ha⟩ := (u.finite_hasEigenvalue).infinite_compl.nonempty
  refine ⟨a, ?_⟩
  rw [← Module.End.eigenspace_def]
  by_contra hc
  exact ha (Module.End.hasEigenvalue_iff.mpr hc)

theorem supp_cover {X T : Type} (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (hF : Full D s) : ∀ E, D.supp E ⊆ ⋃ i, D.supp (s i) := by
  refine hF (fun E => D.supp E ⊆ ⋃ i, D.supp (s i)) ?_ ?_ ?_ ?_
  · intro i; exact Set.subset_iUnion (fun i => D.supp (s i)) i
  · intro E i hE; exact (D.shiftSupp E i).trans hE
  · intro E F hr hF; exact (D.retractSupp E F hr).trans hF
  · intro A B C ht hA hC; exact (D.triangleSupp A B C ht).trans (Set.union_subset hA hC)

theorem part1 {X T : Type} [TopologicalSpace X] (D : Operations X T) {n : ℕ} (s : Fin n → T)
    (hc : ∀ i, IsCompact (D.supp (s i))) (hF : Full D s) : IsCompact (Set.univ : Set X) := by
  have : (Set.univ : Set X) = ⋃ i, D.supp (s i) := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨E, hE⟩ := D.point x
    exact supp_cover D s hF E hE
  rw [this]
  exact isCompact_iUnion hc

theorem findim_all {X T : Type} [TopologicalSpace X] {D : Operations X T} (H : ExtData D)
    {n : ℕ} (s : Fin n → T) (hF : Full D s) (F : T)
    (hs : ∀ i, FiniteDimensional ℂ (H.H (s i) F)) : ∀ E, FiniteDimensional ℂ (H.H E F) := by
  refine hF (fun E => FiniteDimensional ℂ (H.H E F)) hs ?_ ?_ ?_
  · intro E i hE
    obtain ⟨e⟩ := H.shift E F i
    exact LinearEquiv.finiteDimensional e.symm
  · intro E G hr hG
    obtain ⟨f, hf⟩ := H.retract E G F hr
    exact Module.Finite.of_injective f hf
  · intro A B C ht hA hC
    obtain ⟨f, g, hfg⟩ := H.triangle A B C F ht
    exact fin_mid f g hfg

theorem compact_of_findim {X T : Type} [TopologicalSpace X] {D : Operations X T} (H : ExtData D)
    (E : T) (hfin : ∀ G, FiniteDimensional ℂ (H.H G E)) : IsCompact (D.supp E) := by
  by_contra hnc
  obtain ⟨C, Z, p, hCE, hp, hu⟩ := H.curve E hnc
  obtain ⟨u, hu⟩ := hu E
  haveI := hfin C
  obtain ⟨a, ha⟩ := exists_inj u
  obtain ⟨g, h, h1, h2, h3⟩ := hu a
  have hsub := fiber_trivial _ g h h1 h2 h3 (LinearMap.ker_eq_bot.mp ha)
  obtain ⟨hpC, hpZ, hZfin⟩ := hp a
  have hnt := H.overlap (Z a) E (p a) hZfin hpZ (hCE hpC)
  exact not_subsingleton _ hsub

theorem part2 {X T : Type} [TopologicalSpace X] {D : Operations X T} (H : ExtData D)
    {n : ℕ} (s : Fin n → T)
    (h1 : ∀ i, Nonempty (H.H (s i) (s i) ≃ₗ[ℂ] ℂ))
    (h2 : ∀ i j, i < j → Subsingleton (H.H (s j) (s i)))
    (hF : Full D s) : ∀ i, IsCompact (D.supp (s i)) := by
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val < k → IsCompact (D.supp (s i)) := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.val < k
      · exact ih i hik
      · apply compact_of_findim H
        apply findim_all H s hF
        intro j
        rcases lt_trichotomy j i with hji | hji | hji
        · exact H.proper _ _ (ih j (by
            have : j.val < i.val := hji
            omega))
        · subst hji
          obtain ⟨e⟩ := h1 j
          exact LinearEquiv.finiteDimensional e.symm
        · haveI := h2 i j hji
          infer_instance
  intro i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

end OMA.P215162

theorem OMA.solution : type_of% @OMA.S_mo_215162.main := by
  intro X T _ D n s
  refine ⟨OMA.P215162.part1 D s, fun H h1 h2 hF => ?_⟩
  have hc := OMA.P215162.part2 H s h1 h2 hF
  exact ⟨hc, OMA.P215162.part1 D s hc hF⟩
