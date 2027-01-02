import OMAStatements.S_mo_120147_c2
import Mathlib

namespace OMA.P_mo_120147_c2

open Topology
open OMA.S_mo_120147_c2

lemma hom_const {X : Type} [TopologicalSpace X] (φ : C(X, ℝ) →+* ℝ) (r : ℝ) :
    φ (ContinuousMap.const X r) = r := by
  have := RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℝ C(X, ℝ))) (RingHom.id ℝ)) r
  exact this

/-- finitely many functions take the values prescribed by `φ` at a common point -/
lemma common {X : Type} [TopologicalSpace X] (φ : C(X, ℝ) →+* ℝ) {ι : Type} (s : Finset ι)
    (f : ι → C(X, ℝ)) : ∃ x : X, ∀ i ∈ s, f i x = φ (f i) := by
  by_contra h
  push Not at h
  let g : C(X, ℝ) := ∑ i ∈ s, (f i - ContinuousMap.const X (φ (f i))) ^ 2
  have hg : φ g = 0 := by
    simp only [g, map_sum, map_pow, map_sub, hom_const, sub_self]
    simp
  have hpos : ∀ x, g x ≠ 0 := by
    intro x
    obtain ⟨i, hi, hne⟩ := h x
    have : g x = ∑ i ∈ s, (f i x - φ (f i)) ^ 2 := by simp [g]
    rw [this]
    apply ne_of_gt
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, by
      have := sub_ne_zero.2 hne
      positivity⟩
  let k : C(X, ℝ) := ⟨fun x => (g x)⁻¹, g.continuous.inv₀ hpos⟩
  have hk : g * k = 1 := by
    ext x
    exact mul_inv_cancel₀ (hpos x)
  have := congrArg φ hk
  rw [map_mul, hg, zero_mul, map_one] at this
  exact zero_ne_one this

lemma of_closed {X I : Type} [TopologicalSpace X] (e : X → I → ℝ) (he : IsClosedEmbedding e) :
    Realcompact X := by
  classical
  intro φ
  let c : I → C(X, ℝ) := fun i => ⟨fun x => e x i, (continuous_apply i).comp he.continuous⟩
  -- points that match `φ` on finitely many coordinates and on `f`
  have H : ∀ (f : C(X, ℝ)) (s : Finset I), ∃ x, (∀ i ∈ s, e x i = φ (c i)) ∧ f x = φ f := by
    intro f s
    obtain ⟨x, hx⟩ := common φ (insert none (s.image some)) (fun o => o.elim f c)
    exact ⟨x, fun i hi => hx (some i) (by simp [hi]), hx none (by simp)⟩
  have T : ∀ x : Finset I → X, (∀ s, ∀ i ∈ s, e (x s) i = φ (c i)) →
      Filter.Tendsto (fun s => e (x s)) Filter.atTop (nhds fun i => φ (c i)) := by
    intro x hx
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
    exact (hx s i (hs (by simp))).symm
  choose y hy using H 0
  have hmem : (fun i => φ (c i)) ∈ Set.range e :=
    he.isClosed_range.mem_of_tendsto (T y fun s => (hy s).1) (Filter.Eventually.of_forall
      fun s => ⟨_, rfl⟩)
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, fun f => ?_⟩
  choose x hx using H f
  have h1 := T x fun s => (hx s).1
  rw [← hp] at h1
  have h2 : Filter.Tendsto x Filter.atTop (nhds p) := he.isInducing.tendsto_nhds_iff.2 h1
  have h3 := (f.continuous.tendsto p).comp h2
  have h4 : f ∘ x = fun _ => φ f := funext fun s => (hx s).2
  rw [h4] at h3
  exact tendsto_nhds_unique tendsto_const_nhds h3

lemma to_closed {X : Type} [TopologicalSpace X] [T35Space X] (h : Realcompact X) :
    IsClosedEmbedding (fun (x : X) (f : C(X, ℝ)) => f x) := by
  have hc : Continuous (fun (x : X) (f : C(X, ℝ)) => f x) :=
    continuous_pi fun f => f.continuous
  have sep : ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
      ∃ f : C(X, ℝ), f x = 0 ∧ ∀ y ∈ K, f y = 1 := by
    intro x K hK hx
    obtain ⟨f, hf, h0, h1⟩ := CompletelyRegularSpace.completely_regular x K hK hx
    exact ⟨⟨fun y => (f y : ℝ), continuous_subtype_val.comp hf⟩, by simp [h0],
      fun y hy => by simp [h1 hy]⟩
  refine ⟨⟨isInducing_iff_nhds.2 fun x => le_antisymm (hc.tendsto x).le_comap ?_, ?_⟩, ?_⟩
  · intro V hV
    obtain ⟨U, hUV, hU, hx⟩ := mem_nhds_iff.1 hV
    obtain ⟨f, h0, h1⟩ := sep x Uᶜ hU.isClosed_compl (by simpa using hx)
    refine Filter.mem_comap.2 ⟨{p | p f < 1}, ?_, ?_⟩
    · exact (isOpen_lt (continuous_apply f) continuous_const).mem_nhds (by simp [h0])
    · intro y hy
      by_contra hyU
      have : f y < 1 := hy
      rw [h1 y fun h => hyU (hUV h)] at this
      exact lt_irrefl _ this
  · intro x y hxy
    by_contra hne
    obtain ⟨f, h0, h1⟩ := sep x {y} isClosed_singleton hne
    have : f x = f y := congrFun hxy f
    rw [h0, h1 y rfl] at this
    exact zero_ne_one this
  · rw [← closure_subset_iff_isClosed]
    intro p hp
    have cl : ∀ {q : (C(X, ℝ) → ℝ) → Prop}, IsClosed {p | q p} → (∀ x : X, q fun f => f x) → q p :=
      fun hq hx => closure_minimal (by rintro _ ⟨x, rfl⟩; exact hx x) hq hp
    let φ : C(X, ℝ) →+* ℝ :=
      { toFun := p
        map_one' := cl (q := fun p => p 1 = 1)
          (isClosed_eq (continuous_apply _) continuous_const) fun x => rfl
        map_zero' := cl (q := fun p => p 0 = 0)
          (isClosed_eq (continuous_apply _) continuous_const) fun x => rfl
        map_add' := fun f g => cl (q := fun p => p (f + g) = p f + p g)
          (isClosed_eq (continuous_apply _) ((continuous_apply f).add (continuous_apply g)))
          fun x => rfl
        map_mul' := fun f g => cl (q := fun p => p (f * g) = p f * p g)
          (isClosed_eq (continuous_apply _) ((continuous_apply f).mul (continuous_apply g)))
          fun x => rfl }
    obtain ⟨x, hx⟩ := h φ
    exact ⟨x, funext fun f => (hx f).symm⟩

theorem result :
    (∀ (X : Type) [TopologicalSpace X] [T35Space X],
      Realcompact X ↔ ∃ (I : Type) (e : X → I → ℝ), IsClosedEmbedding e) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T35Space Y] (i : X → Y),
      IsClosedEmbedding i → Realcompact Y → Realcompact X) ∧
    (∀ (J : Type) (X : J → Type) [∀ j, TopologicalSpace (X j)] [∀ j, T35Space (X j)],
      (∀ j, Realcompact (X j)) → Realcompact (∀ j, X j)) ∧
    (∀ (X : Type) [TopologicalSpace X] [T35Space X] [CompactSpace X], Realcompact X) := by
  refine ⟨fun X _ _ => ⟨fun h => ⟨_, _, to_closed h⟩, fun ⟨I, e, he⟩ => of_closed e he⟩,
    fun X Y _ _ _ i hi hY => of_closed _ ((to_closed hY).comp hi), fun J X _ _ h => ?_,
    fun X _ _ _ => ?_⟩
  · let e : (∀ j, X j) → (Σ j, C(X j, ℝ)) → ℝ := fun x p => p.2 (x p.1)
    have h1 : IsClosedEmbedding (fun (x : ∀ j, X j) (j : J) (f : C(X j, ℝ)) => f (x j)) := by
      refine ⟨IsEmbedding.piMap fun j => (to_closed (h j)).isEmbedding, ?_⟩
      have : Set.range (fun (x : ∀ j, X j) (j : J) (f : C(X j, ℝ)) => f (x j)) =
          Set.pi Set.univ fun j => Set.range fun (x : X j) (f : C(X j, ℝ)) => f x :=
        Set.range_piMap fun j (x : X j) (f : C(X j, ℝ)) => f x
      rw [this]
      exact isClosed_set_pi fun j _ => (to_closed (h j)).isClosed_range
    let H : (∀ j, C(X j, ℝ) → ℝ) ≃ₜ ((Σ j, C(X j, ℝ)) → ℝ) :=
      { toFun := fun g p => g p.1 p.2
        invFun := fun g j f => g ⟨j, f⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h2 : IsClosedEmbedding e := H.isClosedEmbedding.comp h1
    exact of_closed e h2
  · intro φ
    by_contra hne
    push Not at hne
    choose f hf using hne
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | φ (f x) ≠ f x y})
      (fun x => isOpen_ne_fun continuous_const (f x).continuous)
      (fun x _ => Set.mem_iUnion.2 ⟨x, hf x⟩)
    obtain ⟨y, hy⟩ := common φ t f
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact hxy (hy x hx).symm

end OMA.P_mo_120147_c2

theorem OMA.solution : type_of% @OMA.S_mo_120147_c2.main := @OMA.P_mo_120147_c2.result
