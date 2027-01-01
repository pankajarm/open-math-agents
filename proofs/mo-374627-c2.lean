import OMAStatements.S_mo_374627_c2
import Mathlib

open OMA.S_mo_374627_c2 Topology

namespace SomewhatConn

/-- Extension by zero along an open embedding of a function vanishing at infinity. -/
lemma ext_zero {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z] [T2Space Z] {e : U → Z} (he : IsOpenEmbedding e)
    (f : U → ℂ) (hf : Continuous f) (h0 : ∀ ε > 0, IsCompact {u | ε ≤ ‖f u‖}) :
    ∃ F : C(Z, ℂ), (∀ u, F (e u) = f u) ∧ ∀ z, z ∉ Set.range e → F z = 0 := by
  classical
  have h1 : ∀ u, Function.extend e f (0 : Z → ℂ) (e u) = f u := fun u => he.injective.extend_apply f (0 : Z → ℂ) u
  have h2 : ∀ z, z ∉ Set.range e → Function.extend e f (0 : Z → ℂ) z = 0 := fun z hz =>
    Function.extend_apply' f (0 : Z → ℂ) z (fun ⟨u, hu⟩ => hz ⟨u, hu⟩)
  refine ⟨⟨Function.extend e f (0 : Z → ℂ), continuous_iff_continuousAt.2 fun z => ?_⟩, h1, h2⟩
  by_cases hz : z ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hz
    rw [he.continuousAt_iff.symm]
    have : Function.extend e f (0 : Z → ℂ) ∘ e = f := funext h1
    rw [this]; exact hf.continuousAt
  · rw [ContinuousAt, h2 z hz, Metric.tendsto_nhds]
    intro ε hε
    have hc : IsClosed (e '' {u | ε ≤ ‖f u‖}) := ((h0 ε hε).image he.continuous).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (fun ⟨u, _, hu⟩ => hz ⟨u, hu⟩)] with y hy
    rw [dist_zero_right]
    by_cases hy' : y ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hy'
      rw [h1]
      by_contra hcon
      exact hy ⟨u, not_lt.1 hcon, rfl⟩
    · rw [h2 y hy', norm_zero]; exact hε

/-- A dense embedding of a locally compact space in a Hausdorff space is open. -/
lemma open_of_dense {U K : Type} [TopologicalSpace U] [LocallyCompactSpace U] [TopologicalSpace K] [T2Space K] {e : U → K}
    (he : IsEmbedding e) (hd : DenseRange e) : IsOpenEmbedding e := by
  refine ⟨he, isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨C, hC, hu⟩ := exists_compact_mem_nhds u
  rw [he.nhds_eq_comap, Filter.mem_comap] at hu
  obtain ⟨t, ht, htC⟩ := hu
  obtain ⟨O, hOt, hO, huO⟩ := mem_nhds_iff.1 ht
  refine Filter.mem_of_superset (hO.mem_nhds huO) ?_
  have h1 : O ⊆ closure (O ∩ Set.range e) := hd.open_subset_closure_inter hO
  have h2 : O ∩ Set.range e ⊆ e '' C := by
    rintro _ ⟨hx, v, rfl⟩
    exact ⟨v, htC (hOt hx), rfl⟩
  have h3 : IsClosed (e '' C) := (hC.image he.continuous).isClosed
  exact (h1.trans ((closure_mono h2).trans h3.closure_eq.subset)).trans (Set.image_subset_range _ _)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A function equal to 1 at `x` and to 0 off the open set `V`. -/
lemma bump {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) : ∃ f : C(X, ℂ), f x = 1 ∧ ∀ y ∉ V, f y = 0 := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl (isClosed_singleton (x := x))
    (by rw [Set.disjoint_singleton_right]; exact fun h => h hx)
  refine ⟨⟨fun y => (f y : ℂ), by fun_prop⟩, ?_, fun y hy => ?_⟩
  · show ((f x : ℝ) : ℂ) = 1
    rw [h1 rfl]; simp
  · show ((f y : ℝ) : ℂ) = 0
    rw [h0 hy]; simp

lemma cpt_of_vanish {U : Set X} (f : C(X, ℂ)) (hf : ∀ x ∉ U, f x = 0) (ε : ℝ) (hε : 0 < ε) :
    IsCompact {u : U | ε ≤ ‖f u‖} := by
  rw [Subtype.isCompact_iff]
  have : ((↑) '' {u : U | ε ≤ ‖f u‖} : Set X) = {x | ε ≤ ‖f x‖} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      have : x ∈ U := by
        by_contra h
        have h2 : ε ≤ ‖f x‖ := hx
        rw [hf x h, norm_zero] at h2; linarith
      exact ⟨⟨x, this⟩, hx, rfl⟩
  rw [this]
  exact (isClosed_le continuous_const (by fun_prop)).isCompact

lemma idem_const {K : Type} [TopologicalSpace K] [PreconnectedSpace K] (e : C(K, ℂ)) (h : e * e = e) : e = 0 ∨ e = 1 := by
  have h1 : ∀ z, e z = 0 ∨ e z = 1 := by
    intro z
    have : e z * e z = e z := DFunLike.congr_fun h z
    have h2 : e z * (e z - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (sub_eq_zero.1 h3)
  have hc : IsClopen {z | e z = 1} := by
    refine ⟨isClosed_eq e.continuous continuous_const, ?_⟩
    have : {z | e z = 1} = {z | e z ≠ 0} := by
      ext z
      constructor
      · intro hz h0; rw [Set.mem_ofPred_eq, h0] at hz; norm_num at hz
      · intro hz; exact (h1 z).resolve_left hz
    rw [this]; exact isOpen_ne_fun e.continuous continuous_const
  rcases isClopen_iff.1 hc with h2 | h2
  · left; ext z
    refine (h1 z).resolve_right fun h3 => ?_
    have : z ∈ {z | e z = 1} := h3
    rw [h2] at this; exact this
  · right; ext z
    have : z ∈ {z | e z = 1} := by rw [h2]; trivial
    exact this

lemma sc_of_space (h : SomewhatConnected X) : IsSC C(X, ℂ) := by
  classical
  obtain ⟨U, hU, hUd, K, _, _, _, _, e, he, hed⟩ := h
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have heo := open_of_dense he hed
  have hvo : IsOpenEmbedding ((↑) : U → X) := hU.isOpenEmbedding_subtypeVal
  have hI : ∀ f : C(X, ℂ), f ∈ ContinuousMap.idealOfSet ℂ U ↔ ∀ x ∉ U, f x = 0 := fun f => Iff.rfl
  have key : ∀ f : ContinuousMap.idealOfSet ℂ U, ∃ F : C(K, ℂ), (∀ u, F (e u) = f.1 u) ∧ ∀ z, z ∉ Set.range e → F z = 0 :=
    fun f => ext_zero heo (fun u => f.1 u) (by fun_prop) (fun ε hε => cpt_of_vanish f.1 f.2 ε hε)
  choose ι h1 h2 using key
  have ext : ∀ F G : C(K, ℂ), (∀ u, F (e u) = G (e u)) → F = G := fun F G h =>
    ContinuousMap.coe_injective (hed.equalizer F.continuous G.continuous (funext h))
  have extX : ∀ F : C(X, ℂ), (∀ u ∈ U, F u = 0) → F = 0 := fun F h => by
    refine ContinuousMap.coe_injective (Continuous.ext_on hUd F.continuous continuous_const ?_)
    intro u hu; exact h u hu
  have left : ∀ (d : C(K, ℂ)) (x : ContinuousMap.idealOfSet ℂ U), ∃ y, ι y = d * ι x := by
    intro d x
    obtain ⟨F, hF1, hF2⟩ := ext_zero hvo (fun u : U => d (e u) * x.1 u) (by have := he.continuous; fun_prop) (by
      intro ε hε
      have hpos : 0 < ‖d‖ + 1 := by positivity
      refine (cpt_of_vanish x.1 x.2 (ε / (‖d‖ + 1)) (by positivity)).of_isClosed_subset
        (isClosed_le continuous_const (by have := he.continuous; fun_prop)) ?_
      intro u hu
      have hu' : ε ≤ ‖d (e u) * x.1 u‖ := hu
      rw [norm_mul] at hu'
      show ε / (‖d‖ + 1) ≤ ‖x.1 u‖
      rw [div_le_iff₀ hpos]
      have := d.norm_coe_le_norm (e u)
      nlinarith [norm_nonneg (x.1 u)])
    refine ⟨⟨F, fun z hz => hF2 z (by simpa using hz)⟩, ext _ _ fun u => ?_⟩
    rw [h1, ContinuousMap.mul_apply, h1]
    exact hF1 u
  refine ⟨ContinuousMap.idealOfSet ℂ U, inferInstance, ContinuousMap.idealOfSet_closed ℂ U, ?_, C(K, ℂ), inferInstance,
    ⟨ι, ?_, ?_, ?_, ?_, ?_, left, fun d x => ?_, ?_⟩, fun e h => idem_const e h⟩
  · intro f hf
    refine extX f fun u hu => ?_
    obtain ⟨g, hg1, hg2⟩ := bump hU hu
    have := DFunLike.congr_fun (hf g hg2) u
    rw [ContinuousMap.mul_apply, hg1, mul_one] at this
    exact this
  · intro x y hxy
    refine Subtype.ext (ContinuousMap.ext fun z => ?_)
    by_cases hz : z ∈ U
    · have := DFunLike.congr_fun hxy (e ⟨z, hz⟩)
      rwa [h1, h1] at this
    · rw [x.2 z hz, y.2 z hz]
  · intro x y; refine ext _ _ fun u => ?_
    rw [ContinuousMap.add_apply, h1, h1, h1]; rfl
  · intro c x y h; refine ext _ _ fun u => ?_
    rw [ContinuousMap.smul_apply, h1, h1, h]; rfl
  · intro x y z h; refine ext _ _ fun u => ?_
    rw [ContinuousMap.mul_apply, h1, h1, h1, h]; rfl
  · intro x y h; refine ext _ _ fun u => ?_
    rw [ContinuousMap.star_apply, h1, h1, h]; rfl
  · obtain ⟨y, hy⟩ := left d x
    exact ⟨y, by rw [hy, mul_comm]⟩
  · intro d hd
    refine ext _ _ fun u => ?_
    obtain ⟨g, hg1, hg2⟩ := bump hU u.2
    have := DFunLike.congr_fun (hd ⟨g, hg2⟩) (e u)
    rw [ContinuousMap.mul_apply, h1] at this
    simpa [hg1] using this

lemma unit_comm {I : Ideal C(X, ℂ)} {D : Type} [CStarAlgebra D] (T : Unitization C(X, ℂ) I D) : ∀ d d' : D, d * d' = d' * d := by
  have ic : ∀ i j : I, T.ι i * T.ι j = T.ι j * T.ι i := fun i j => by
    rw [← T.mul i j ⟨i.1 * j.1, I.mul_mem_left _ j.2⟩ rfl, ← T.mul j i ⟨i.1 * j.1, I.mul_mem_left _ j.2⟩ (mul_comm _ _)]
  intro d d'
  refine sub_eq_zero.1 (T.ess _ fun i => T.ess _ fun j => ?_)
  obtain ⟨k, hk⟩ := T.left d' i
  obtain ⟨l, hl⟩ := T.left d j
  rw [sub_mul, sub_mul, sub_eq_zero]
  calc d * d' * T.ι i * T.ι j = d * ((d' * T.ι i) * T.ι j) := by simp only [mul_assoc]
    _ = (d * T.ι j) * T.ι k := by rw [← hk, ic k j, mul_assoc]
    _ = T.ι k * T.ι l := by rw [← hl, ic]
    _ = d' * (T.ι i * (d * T.ι j)) := by rw [hk, hl, mul_assoc]
    _ = d' * ((d * T.ι j) * T.ι i) := by rw [← hl, ic]
    _ = d' * (d * (T.ι i * T.ι j)) := by rw [mul_assoc d, ic]
    _ = _ := by simp only [mul_assoc]

lemma space_of_sc (h : IsSC C(X, ℂ)) : SomewhatConnected X := by
  classical
  obtain ⟨I, -, -, hess, D, hD, T, hid⟩ := h
  let _ : CommCStarAlgebra D := { hD with mul_comm := unit_comm T }
  let U : Set X := {x | ∃ f ∈ I, f x ≠ 0}
  have hUo : IsOpen U := by
    have : U = ⋃ f ∈ I, {x | f x ≠ 0} := by ext x; simp [U]
    rw [this]
    exact isOpen_biUnion fun f _ => isOpen_ne_fun f.continuous continuous_const
  have off : ∀ f ∈ I, ∀ x ∉ U, f x = 0 := fun f hf x hx => by
    by_contra h; exact hx ⟨f, hf, h⟩
  have hUd : Dense U := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    by_contra hx
    obtain ⟨g, hg1, hg2⟩ := bump isClosed_closure.isOpen_compl hx
    have := hess g fun y hy => by
      ext z
      by_cases hz : z ∈ U
      · simp [hg2 z (fun h => h (subset_closure hz))]
      · simp [off y hy z hz]
    rw [this] at hg1; simp at hg1
  choose L hL using T.left
  have e0 : ∀ x : U, ∃ f : I, f.1 x = 1 := by
    rintro ⟨x, f, hf, hx⟩
    refine ⟨⟨ContinuousMap.C (f x)⁻¹ * f, I.mul_mem_left _ hf⟩, ?_⟩
    show (f x)⁻¹ * f x = 1
    exact inv_mul_cancel₀ hx
  choose E hE using e0
  have Lmul : ∀ (d : D) (i j : I) (x : X), (L d i).1 x * j.1 x = (L d j).1 x * i.1 x := by
    intro d i j x
    have h1 : (⟨(L d i).1 * j.1, I.mul_mem_left _ j.2⟩ : I) = ⟨(L d j).1 * i.1, I.mul_mem_left _ i.2⟩ := by
      apply T.inj
      rw [T.mul (L d i) j ⟨(L d i).1 * j.1, _⟩ rfl, T.mul (L d j) i ⟨(L d j).1 * i.1, _⟩ rfl, hL, hL, mul_assoc, mul_assoc, unit_comm T (T.ι i)]
    exact DFunLike.congr_fun (congrArg Subtype.val h1) x
  have Lval : ∀ (d : D) (j : I) (x : U), (L d (E x)).1 x * j.1 x = (L d j).1 x := by
    intro d j x; rw [Lmul, hE, mul_one]
  let φ : U → (D →ₐ[ℂ] ℂ) := fun x =>
    { toFun := fun d => (L d (E x)).1 x
      map_one' := by
        have : L 1 (E x) = E x := T.inj (by rw [hL, one_mul])
        rw [this, hE]
      map_mul' := fun d d' => by
        rw [Lval]
        have : L (d * d') (E x) = L d (L d' (E x)) := T.inj (by rw [hL, hL, hL, mul_assoc])
        rw [this]
      map_zero' := by
        have : L 0 (E x) = 0 := T.inj (by rw [hL, zero_mul, T.smul 0 0 0 (by simp), zero_smul])
        rw [this]; rfl
      map_add' := fun d d' => by
        have : L (d + d') (E x) = L d (E x) + L d' (E x) := T.inj (by rw [hL, T.add, hL, hL, add_mul])
        rw [this]; rfl
      commutes' := fun c => by
        have h1 : (L (algebraMap ℂ D c) (E x)) = ⟨ContinuousMap.C c * (E x).1, I.mul_mem_left _ (E x).2⟩ := T.inj (by
          rw [hL, T.smul c (E x) ⟨ContinuousMap.C c * (E x).1, _⟩ (by ext z; rfl), Algebra.smul_def])
        rw [h1]
        show c * (E x).1 x = c
        rw [hE, mul_one] }
  let ψ : U → WeakDual.characterSpace ℂ D := fun x => WeakDual.CharacterSpace.equivAlgHom.symm (φ x)
  have hψ : ∀ x d, ψ x d = (L d (E x)).1 x := fun x d => rfl
  have hψι : ∀ x i, ψ x (T.ι i) = i.1 x := by
    intro x i
    rw [hψ]
    have : L (T.ι i) (E x) = ⟨i.1 * (E x).1, I.mul_mem_left _ (E x).2⟩ := T.inj (by rw [hL, T.mul i (E x) ⟨i.1 * (E x).1, _⟩ rfl])
    rw [this]
    show i.1 x * (E x).1 x = _
    rw [hE, mul_one]
  have hcont : Continuous ψ := by
    refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun d => ?_) _
    refine continuous_iff_continuousAt.2 fun x0 => ?_
    have h1 : ContinuousAt (fun x : U => (L d (E x0)).1 x / (E x0).1 x) x0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [hE]; exact one_ne_zero)
    refine h1.congr ?_
    have h2 : ∀ᶠ x : U in 𝓝 x0, (E x0).1 x ≠ 0 :=
      (show ContinuousAt (fun x : U => (E x0).1 x) x0 by fun_prop).eventually_ne (by rw [hE]; exact one_ne_zero)
    filter_upwards [h2] with x hx
    rw [div_eq_iff hx]
    exact (Lval d (E x0) x).symm
  have sep : ∀ (x : U) (V : Set U), IsOpen V → x ∈ V → ∃ i : I, i.1 x ≠ 0 ∧ ∀ y : U, y ∉ V → i.1 y = 0 := by
    intro x V hV hx
    obtain ⟨g, hg1, hg2⟩ := bump (hUo.isOpenMap_subtype_val V hV) ⟨x, hx, rfl⟩
    refine ⟨⟨g * (E x).1, I.mul_mem_left _ (E x).2⟩, ?_, fun y hy => ?_⟩
    · show g x * (E x).1 x ≠ 0
      rw [hg1, hE]; norm_num
    · show g y * (E x).1 y = 0
      rw [hg2 y (by rintro ⟨z, hz, h⟩; exact hy (Subtype.ext h ▸ hz)), zero_mul]
  have hemb : IsEmbedding ψ := by
    refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (hcont.tendsto x).le_comap ?_, fun x y hxy => ?_⟩
    · intro V hV
      obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
      obtain ⟨i, hi1, hi2⟩ := sep x W hW hxW
      refine ⟨{χ | χ (T.ι i) ≠ 0}, ?_, fun y hy => hWV ?_⟩
      · refine IsOpen.mem_nhds (isOpen_ne_fun ?_ continuous_const) (by rw [Set.mem_ofPred_eq, hψι]; exact hi1)
        exact (WeakDual.eval_continuous (T.ι i)).comp continuous_subtype_val
      · by_contra h
        have h1 : ψ y (T.ι i) ≠ 0 := hy
        rw [hψι, hi2 y h] at h1; exact h1 rfl
    · by_contra hne
      obtain ⟨i, hi1, hi2⟩ := sep x {y}ᶜ isOpen_compl_singleton hne
      have := hi2 y (by simp)
      rw [← hψι, ← hxy, hψι] at this
      exact hi1 this
  have hdense : DenseRange ψ := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro χ
    by_contra hχ
    obtain ⟨g, hg1, hg2⟩ := bump isClosed_closure.isOpen_compl hχ
    obtain ⟨d, rfl⟩ := (gelfandTransform_bijective D).2 g
    have hz : ∀ x, ψ x d = 0 := fun x => hg2 _ (fun h => h (subset_closure ⟨x, rfl⟩))
    have : d = 0 := T.ess d fun i => by
      have h1 : L d i = 0 := by
        refine Subtype.ext (ContinuousMap.ext fun z => ?_)
        by_cases hzU : z ∈ U
        · have := Lval d i ⟨z, hzU⟩
          rw [← hψ, hz, zero_mul] at this
          exact this.symm
        · exact off _ (L d i).2 z hzU
      rw [← hL, h1, T.smul 0 0 0 (by simp), zero_smul]
    rw [this, map_zero] at hg1
    simp at hg1
  refine ⟨U, hUo, hUd, WeakDual.characterSpace ℂ D, inferInstance, inferInstance, inferInstance, ?_, ψ, hemb, hdense⟩
  refine preconnectedSpace_iff_clopen.2 fun S hS => ?_
  let g : C(WeakDual.characterSpace ℂ D, ℂ) := ⟨S.indicator 1, hS.continuous_indicator continuous_one⟩
  obtain ⟨d, hd⟩ := (gelfandTransform_bijective D).2 g
  have hg : g * g = g := by
    ext χ
    show S.indicator 1 χ * S.indicator 1 χ = (S.indicator 1 χ : ℂ)
    by_cases h : χ ∈ S <;> simp [h]
  have hdd : d * d = d := (gelfandTransform_bijective D).1 (by rw [map_mul, hd, hg])
  rcases hid d hdd with h | h
  · left
    rw [h, map_zero] at hd
    refine Set.eq_empty_iff_forall_notMem.2 fun χ hχ => ?_
    have h1 : (0 : ℂ) = S.indicator 1 χ := DFunLike.congr_fun hd χ
    simp [hχ] at h1
  · right
    rw [h, map_one] at hd
    refine Set.eq_univ_iff_forall.2 fun χ => ?_
    by_contra hχ
    have h1 : (1 : ℂ) = S.indicator 1 χ := DFunLike.congr_fun hd χ
    simp [hχ] at h1

lemma prod_space {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (hX : SomewhatConnected X)
    (hY : SomewhatConnected Y) : SomewhatConnected (X × Y) := by
  obtain ⟨U, hU, hUd, K, _, _, _, _, e, he, hed⟩ := hX
  obtain ⟨V, hV, hVd, K', _, _, _, _, e', he', hed'⟩ := hY
  refine ⟨U ×ˢ V, hU.prod hV, hUd.prod hVd, K × K', inferInstance, inferInstance, inferInstance, inferInstance,
    Prod.map e e' ∘ Homeomorph.Set.prod U V, (he.prodMap he').comp (Homeomorph.Set.prod U V).isEmbedding, ?_⟩
  exact (hed.prodMap hed').comp (Homeomorph.Set.prod U V).surjective.denseRange (he.prodMap he').continuous

end SomewhatConn

open SomewhatConn in
theorem OMA.solution : type_of% @OMA.S_mo_374627_c2.main := by
  intro X Y _ _ _ _ _ _
  exact ⟨⟨space_of_sc, sc_of_space⟩, fun h1 h2 => sc_of_space (prod_space (space_of_sc h1) (space_of_sc h2))⟩
