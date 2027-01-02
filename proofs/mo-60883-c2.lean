import OMAStatements.S_mo_60883_c2
import Mathlib

/-!
Proof: on the dense set where `f` misses `p`, any two local nowhere zero fields through the
coordinates are parallel; by continuity of their determinant they are parallel on overlaps,
so the local spans glue to a unique line field.
-/

namespace MO60883C2Aux

open TopologicalSpace

def cross (a b : ℂ × ℂ) : ℂ := a.1 * b.2 - a.2 * b.1

lemma cross_smul_smul (s t : ℂ) (c : ℂ × ℂ) : cross (s • c) (t • c) = 0 := by
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma continuous_cross {X : Type*} [TopologicalSpace X] {a b : X → ℂ × ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun z => cross (a z) (b z) := by
  unfold cross
  fun_prop

lemma span_eq_of_cross {a b : ℂ × ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : cross a b = 0) :
    Submodule.span ℂ {a} = Submodule.span ℂ {b} := by
  have key : ∃ c : ℂ, b = c • a := by
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    simp only [cross] at h
    by_cases h1 : a1 = 0
    · have h2 : a2 ≠ 0 := by
        intro h2; exact ha (by simp [h1, h2])
      have hb1 : b1 = 0 := by
        subst h1
        have : a2 * b1 = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h2
        · exact h'
      refine ⟨b2 / a2, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, h1, hb1, mul_zero, true_and]
      field_simp
    · refine ⟨b1 / a1, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor
      · field_simp
      · field_simp
        linear_combination h
  obtain ⟨c, rfl⟩ := key
  have hc : c ≠ 0 := by rintro rfl; exact hb (zero_smul _ _)
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) a).symm

lemma mem_span_cross {a b : ℂ × ℂ} (h : b ∈ Submodule.span ℂ {a}) (c : ℂ × ℂ)
    (hc : c ∈ Submodule.span ℂ {a}) : cross b c = 0 := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
  exact cross_smul_smul s t a

/-- A continuous function on an open set vanishing on a dense set vanishes on the open set. -/
lemma zero_of_dense {X : Type*} [TopologicalSpace X] {D s : Set X} (hD : Dense D)
    (hs : IsOpen s) {F : X → ℂ} (hF : ContinuousOn F s) (h0 : ∀ z ∈ s ∩ D, F z = 0) :
    ∀ z ∈ s, F z = 0 := by
  intro z hz
  by_contra hne
  have hO : IsOpen (s ∩ F ⁻¹' {0}ᶜ) := hF.isOpen_inter_preimage hs isOpen_compl_singleton
  obtain ⟨w, ⟨hws, hwF⟩, hwD⟩ := hD.inter_open_nonempty _ hO ⟨z, hz, hne⟩
  exact hwF (h0 w ⟨hws, hwD⟩)

/-- Extension by zero of a function on an open subset. -/
noncomputable def ext0 {X : Type*} [TopologicalSpace X] (W : Opens X) (g : W → ℂ × ℂ) :
    X → ℂ × ℂ := by
  classical
  exact fun z => if h : z ∈ W then g ⟨z, h⟩ else 0

lemma ext0_apply {X : Type*} [TopologicalSpace X] (W : Opens X) (g : W → ℂ × ℂ) (y : W) :
    ext0 W g y = g y := by
  simp only [ext0]
  split_ifs with h
  · rfl
  · exact absurd y.2 h

lemma ext0_continuousOn {X : Type*} [TopologicalSpace X] (W : Opens X) (g : W → ℂ × ℂ)
    (hg : Continuous g) : ContinuousOn (ext0 W g) (W : Set X) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (W : Set X).domRestrict (ext0 W g) = g := by
    funext y; exact ext0_apply W g y
  rw [this]; exact hg


lemma cross_of_mem {a b c : ℂ × ℂ} (hc : c ≠ 0) (ha : c ∈ Submodule.span ℂ {a})
    (hb : c ∈ Submodule.span ℂ {b}) : cross a b = 0 := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ha
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hb
  have hs0 : s ≠ 0 := by rintro rfl; exact hc (by rw [← hs, zero_smul])
  have ht0 : t ≠ 0 := by rintro rfl; exact hc (by rw [← ht, zero_smul])
  have ea : a = s⁻¹ • c := by rw [← hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have eb : b = t⁻¹ • c := by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  rw [ea, eb]
  exact cross_smul_smul _ _ c

/-- Two continuous local vector fields that are parallel on a dense set are parallel on
their common domain. -/
lemma cross_eq_zero_of_dense {X : Type*} [TopologicalSpace X] {D : Set X} (hD : Dense D)
    (W₁ W₂ : Opens X) (a : W₁ → ℂ × ℂ) (b : W₂ → ℂ × ℂ) (ha : Continuous a)
    (hb : Continuous b)
    (h0 : ∀ z (h₁ : z ∈ W₁) (h₂ : z ∈ W₂), z ∈ D → cross (a ⟨z, h₁⟩) (b ⟨z, h₂⟩) = 0) :
    ∀ z (h₁ : z ∈ W₁) (h₂ : z ∈ W₂), cross (a ⟨z, h₁⟩) (b ⟨z, h₂⟩) = 0 := by
  have hA := ext0_continuousOn W₁ a ha
  have hB := ext0_continuousOn W₂ b hb
  have hF : ContinuousOn (fun z => cross (ext0 W₁ a z) (ext0 W₂ b z))
      ((W₁ : Set X) ∩ W₂) := by
    have hA' := hA.mono (Set.inter_subset_left (t := (W₂ : Set X)))
    have hB' := hB.mono (Set.inter_subset_right (s := (W₁ : Set X)))
    unfold cross
    exact ((hA'.fst.mul hB'.snd).sub (hA'.snd.mul hB'.fst))
  have key := zero_of_dense hD (W₁.isOpen.inter W₂.isOpen) hF (by
    rintro z ⟨⟨h₁, h₂⟩, hz⟩
    have e1 := ext0_apply W₁ a ⟨z, h₁⟩
    have e2 := ext0_apply W₂ b ⟨z, h₂⟩
    simp only at e1 e2
    rw [e1, e2]
    exact h0 z h₁ h₂ hz)
  intro z h₁ h₂
  have := key z ⟨h₁, h₂⟩
  have e1 := ext0_apply W₁ a ⟨z, h₁⟩
  have e2 := ext0_apply W₂ b ⟨z, h₂⟩
  simp only at e1 e2 this
  rwa [e1, e2] at this

end MO60883C2Aux

theorem OMA.solution : type_of% @OMA.S_mo_60883_c2.main := by
  intro d M N _ _ _ _ _ _ _ _ _ _ p f hf hint hloc
  set U := OMA.S_mo_60883_c2.chartPreimage p f hf.1 with hU
  let D : Set U := {z | OMA.S_mo_60883_c2.centeredCoordinates p f z ≠ 0}
  have hfp : ∀ z : U, OMA.S_mo_60883_c2.centeredCoordinates p f z = 0 → f z = p := by
    intro z hz
    have h1 : chartAt (ℂ × ℂ) p (f z) = chartAt (ℂ × ℂ) p p := sub_eq_zero.1 hz
    exact (chartAt (ℂ × ℂ) p).injOn z.2 (mem_chart_source _ p) h1
  have hD : Dense D := by
    refine dense_iff_inter_open.2 fun O hO hne => ?_
    by_contra hemp
    obtain ⟨w, hw⟩ := hne
    have hopen : IsOpen (Subtype.val '' O : Set M) := U.isOpen.isOpenMap_subtype_val O hO
    have hsub : (Subtype.val '' O : Set M) ⊆ f ⁻¹' {p} := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzp
      exact hemp ⟨z, hz, fun h0 => hzp (hfp z h0)⟩
    have := interior_maximal hsub hopen
    rw [hint] at this
    exact this ⟨w, hw, rfl⟩
  have hloc' := hloc
  dsimp only [OMA.S_mo_60883_c2.LocallyPrincipalPullback] at hloc'
  choose W hxW h g hg using hloc'
  let line : U → Submodule ℂ (ℂ × ℂ) := fun x => Submodule.span ℂ {g x ⟨x, hxW x⟩}
  have hmemg : ∀ (x : U) (y : W x),
      OMA.S_mo_60883_c2.centeredCoordinates p f y ∈ Submodule.span ℂ {g x y} := by
    intro x y
    rw [(hg x y).2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hpar : ∀ (x y : U) (z : U) (h₁ : z ∈ W x) (h₂ : z ∈ W y),
      MO60883C2Aux.cross (g x ⟨z, h₁⟩) (g y ⟨z, h₂⟩) = 0 :=
    fun x y => MO60883C2Aux.cross_eq_zero_of_dense hD (W x) (W y) (g x) (g y)
      (g x).contMDiff.continuous (g y).contMDiff.continuous
      (fun z h₁ h₂ hz => MO60883C2Aux.cross_of_mem hz (hmemg x ⟨z, h₁⟩) (hmemg y ⟨z, h₂⟩))
  have hlift : OMA.S_mo_60883_c2.IsSmoothBlowupLift (d := d) p f hf.1 line := by
    refine ⟨fun x => hmemg x ⟨x, hxW x⟩, fun x => ⟨W x, hxW x, g x, fun y => ?_⟩⟩
    refine ⟨(hg x y).1, ?_⟩
    exact MO60883C2Aux.span_eq_of_cross (hg y.1 ⟨y.1, hxW y.1⟩).1 (hg x y).1
      (hpar y.1 x y.1 (hxW y.1) y.2)
  refine ⟨line, hlift, fun l hl => ?_⟩
  funext x
  obtain ⟨W₁, hx₁, v₁, hv₁⟩ := hl.2 x
  obtain ⟨W₂, hx₂, v₂, hv₂⟩ := hlift.2 x
  have hc := MO60883C2Aux.cross_eq_zero_of_dense hD W₁ W₂ v₁ v₂ v₁.contMDiff.continuous
    v₂.contMDiff.continuous (fun z h₁ h₂ hz => MO60883C2Aux.cross_of_mem hz
      (by rw [← (hv₁ ⟨z, h₁⟩).2]; exact hl.1 z)
      (by rw [← (hv₂ ⟨z, h₂⟩).2]; exact hlift.1 z)) x hx₁ hx₂
  rw [(hv₁ ⟨x, hx₁⟩).2, (hv₂ ⟨x, hx₂⟩).2]
  exact MO60883C2Aux.span_eq_of_cross (hv₁ ⟨x, hx₁⟩).1 (hv₂ ⟨x, hx₂⟩).1 hc
