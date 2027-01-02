import OMAStatements.S_mo_508583_c2
import Mathlib

namespace BoolSpecW

open PrimeSpectrum

variable (K : Type) [Field K] (X : Type) [TopologicalSpace X]

lemma evalRingHom_surj (x : X) :
    Function.Surjective (LocallyConstant.evalRingHom (Y := K) x) := fun c =>
  ⟨LocallyConstant.const X c, rfl⟩

lemma ker_max (x : X) : (RingHom.ker (LocallyConstant.evalRingHom (Y := K) x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalRingHom_surj K X x)

/-- The point of the spectrum attached to `x`. -/
noncomputable def pt (x : X) : PrimeSpectrum (LocallyConstant X K) :=
  ⟨RingHom.ker (LocallyConstant.evalRingHom (Y := K) x), (ker_max K X x).isPrime⟩

lemma mem_pt (x : X) (g : LocallyConstant X K) : g ∈ (pt K X x).asIdeal ↔ g x = 0 := by
  show g ∈ RingHom.ker _ ↔ _
  rw [RingHom.mem_ker]
  rfl

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

lemma pt_injective : Function.Injective (pt K X) := by
  intro x y hxy
  by_contra hne
  have hopen : IsOpen ({y}ᶜ : Set X) := isOpen_compl_singleton
  obtain ⟨U, hU, hxU, hUy⟩ :=
    isTopologicalBasis_isClopen.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set X) from hne) hopen
  have hyU : y ∉ U := fun h => hUy h rfl
  have h1 : LocallyConstant.charFn K hU ∈ (pt K X y).asIdeal := by
    rw [mem_pt]; exact (LocallyConstant.charFn_eq_zero K y hU).2 hyU
  rw [← hxy, mem_pt, LocallyConstant.charFn_eq_zero K x hU] at h1
  exact h1 hxU

lemma charFn_union {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) :
    LocallyConstant.charFn K (hU.union hV) =
      LocallyConstant.charFn K hU + LocallyConstant.charFn K hV -
        LocallyConstant.charFn K hU * LocallyConstant.charFn K hV := by
  ext z
  simp only [LocallyConstant.coe_charFn, LocallyConstant.coe_add, LocallyConstant.coe_sub,
    LocallyConstant.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Set.indicator_apply,
    Set.mem_union, Pi.one_apply]
  by_cases h1 : z ∈ U <;> by_cases h2 : z ∈ V <;> simp [h1, h2]

lemma exists_point (P : PrimeSpectrum (LocallyConstant X K)) :
    ∃ x : X, ∀ (U : Set X) (hU : IsClopen U), LocallyConstant.charFn K hU ∈ P.asIdeal → x ∉ U := by
  by_contra hcon
  push_neg at hcon
  -- the clopens with characteristic function in `P` cover `X`
  let ι := {U : Set X // ∃ hU : IsClopen U, LocallyConstant.charFn K hU ∈ P.asIdeal}
  have hcover : (Set.univ : Set X) ⊆ ⋃ i : ι, i.1 := by
    intro x _
    obtain ⟨U, hU, hmem, hx⟩ := hcon x
    exact Set.mem_iUnion.2 ⟨⟨U, hU, hmem⟩, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : ι => i.1)
    (fun i => i.2.1.isOpen) hcover
  classical
  -- the union over a finite set of such clopens again has characteristic function in `P`
  have key : ∀ s : Finset ι, ∃ hW : IsClopen (⋃ i ∈ s, i.1),
      LocallyConstant.charFn K hW ∈ P.asIdeal := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using isClopen_empty, ?_⟩
      have : LocallyConstant.charFn K (show IsClopen (⋃ i ∈ (∅ : Finset ι), i.1) by
          simpa using isClopen_empty) = 0 := by
        ext z; simp [LocallyConstant.coe_charFn]
      rw [this]; exact P.asIdeal.zero_mem
    | insert a s ha ih =>
      obtain ⟨hW, hWm⟩ := ih
      obtain ⟨hA, hAm⟩ := a.2
      have heq : (⋃ i ∈ insert a s, i.1) = a.1 ∪ ⋃ i ∈ s, i.1 := by
        rw [Finset.set_biUnion_insert]
      have hcl : IsClopen (⋃ i ∈ insert a s, i.1) := heq ▸ hA.union hW
      refine ⟨hcl, ?_⟩
      have : LocallyConstant.charFn K hcl = LocallyConstant.charFn K (hA.union hW) := by
        ext z; simp only [LocallyConstant.coe_charFn]; rw [heq]
      rw [this, charFn_union K X hA hW]
      exact P.asIdeal.sub_mem (P.asIdeal.add_mem hAm hWm) (P.asIdeal.mul_mem_left _ hWm)
  obtain ⟨hW, hWm⟩ := key t
  have hall : (⋃ i ∈ t, i.1) = Set.univ := Set.eq_univ_of_univ_subset ht
  have hone : LocallyConstant.charFn K hW = 1 := by
    ext z; simp [LocallyConstant.coe_charFn, hall]
  rw [hone] at hWm
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hWm)

lemma pt_surjective : Function.Surjective (pt K X) := by
  intro P
  obtain ⟨x, hx⟩ := exists_point K X P
  refine ⟨x, ?_⟩
  have hle : (pt K X x).asIdeal ≤ P.asIdeal := by
    intro f hf
    rw [mem_pt] at hf
    have hU : IsClopen (f ⁻¹' {0}) := f.isLocallyConstant.isClopen_fiber 0
    have hprod : f * LocallyConstant.charFn K hU = 0 := by
      ext z
      rw [LocallyConstant.coe_mul, Pi.mul_apply, LocallyConstant.coe_zero, Pi.zero_apply]
      by_cases h : f z = 0
      · rw [h, zero_mul]
      · rw [(LocallyConstant.charFn_eq_zero K z hU).2 (by simpa using h), mul_zero]
    have h0 : f * LocallyConstant.charFn K hU ∈ P.asIdeal := by
      rw [hprod]; exact P.asIdeal.zero_mem
    rcases P.isPrime.mem_or_mem h0 with h | h
    · exact h
    · exact absurd (show x ∈ f ⁻¹' {0} from hf) (hx _ hU h)
  have := (ker_max K X x).eq_of_le P.isPrime.ne_top hle
  exact PrimeSpectrum.ext this

lemma preimage_basicOpen (g : LocallyConstant X K) :
    pt K X ⁻¹' (basicOpen g : Set (PrimeSpectrum (LocallyConstant X K))) = {z | g z ≠ 0} := by
  ext z
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_basicOpen, Set.mem_setOf_eq, mem_pt]

lemma pt_continuous : Continuous (pt K X) := by
  rw [isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨g, rfl⟩
  rw [preimage_basicOpen]
  exact g.isLocallyConstant ({0}ᶜ : Set K)

lemma pt_isOpenMap : IsOpenMap (pt K X) := by
  rw [isTopologicalBasis_isClopen.isOpenMap_iff]
  intro U hU
  have hpre : pt K X ⁻¹' (basicOpen (LocallyConstant.charFn K hU) :
      Set (PrimeSpectrum (LocallyConstant X K))) = U := by
    rw [preimage_basicOpen]
    ext z
    simp only [Set.mem_setOf_eq, ne_eq, LocallyConstant.charFn_eq_zero K z hU, not_not]
  rw [← hpre, Set.image_preimage_eq _ (pt_surjective K X)]
  exact (basicOpen _).isOpen

end BoolSpecW

theorem OMA.solution : type_of% @OMA.S_mo_508583_c2.main := by
  intro K _ X _ _ _ _
  refine ⟨(Equiv.ofBijective (BoolSpecW.pt K X)
    ⟨BoolSpecW.pt_injective K X, BoolSpecW.pt_surjective K X⟩).toHomeomorphOfContinuousOpen
    (BoolSpecW.pt_continuous K X) (BoolSpecW.pt_isOpenMap K X), fun x => rfl, ?_⟩
  intro Y _ f x
  ext g
  show g.comap f ∈ RingHom.ker _ ↔ g ∈ RingHom.ker _
  simp only [RingHom.mem_ker, LocallyConstant.evalRingHom_apply, LocallyConstant.coe_comap,
    Function.comp_apply]
