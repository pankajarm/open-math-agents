import OMAStatements.S_mo_137884_c2
import Mathlib

/-!
mo-137884-c2: a k-equiprojective polyhedron for every k ≥ 5.
P = convexHull of the 2(L+1) points (i, i^2, 0), (i, i^2, 1), i ≤ L, L = k - 3 (prism over a convex (L+1)-gon).
* `isPoly`: P is a polyhedron; `cond_of_not_parallel`: the top face and the L+1 side faces are faces, so a
  direction v not parallel to a face has v_z ≠ 0 and (v_x, v_y) not parallel to an edge of the polygon.
* `classify`: the vertex (i, z) projects to an extreme point of the shadow iff one of the two adjacent side
  values (`xs`, `nx`) has the sign of 1 - 2z (`ext_vertex`: strictly maximised functional killing v;
  `nonext_vertex`: explicit convex combination); extreme vertices have pairwise distinct projections.
* `count_mono`, `count_xs`: the number of such vertices is (L+1) + (cyclic sign changes = 2) = L + 3 = k.
-/

open OMA.S_mo_137884_c2

namespace W137884

theorem arith_aux {a b u w M : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hu : u ≤ M)
    (hw : w ≤ M) (h : a * u + b * w = M) : u = M ∧ w = M := by
  have hs1 : (a + b) * M = M := by rw [hab, one_mul]
  have e1 : a * (M - u) + b * (M - w) = 0 := by linear_combination hs1 - h
  have n1 : 0 ≤ a * (M - u) := mul_nonneg ha.le (sub_nonneg.mpr hu)
  have n2 : 0 ≤ b * (M - w) := mul_nonneg hb.le (sub_nonneg.mpr hw)
  have z1 : a * (M - u) = 0 := by linarith
  have z2 : b * (M - w) = 0 := by linarith
  constructor
  · rcases mul_eq_zero.mp z1 with h' | h'
    · exact absurd h' ha.ne'
    · linarith
  · rcases mul_eq_zero.mp z2 with h' | h'
    · exact absurd h' hb.ne'
    · linarith

/-- The shadow of a convex hull is the convex hull of the projected points. -/
theorem shadow_convexHull (S : Set E3) (v : E3) :
    shadow (convexHull ℝ S) v = convexHull ℝ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto '' S) :=
  ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto : E3 →ₗ[ℝ] (ℝ ∙ v)ᗮ).image_convexHull S

/-- Extreme points of the shadow are projections of points of `S`. -/
theorem extreme_shadow_subset (S : Set E3) (v : E3) :
    Set.extremePoints ℝ (shadow (convexHull ℝ S) v) ⊆
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto '' S := by
  rw [shadow_convexHull]; exact extremePoints_convexHull_subset

/-- A functional vanishing on `v` factors through the projection. -/
theorem f_proj (v : E3) (f : E3 →L[ℝ] ℝ) (hfv : f v = 0) (x : E3) :
    f (((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : (ℝ ∙ v)ᗮ) : E3) = f x := by
  have h1 : x - (((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : (ℝ ∙ v)ᗮ) : E3) ∈ (ℝ ∙ v)ᗮᗮ := by
    have h0 := Submodule.ker_orthogonalProjectionOnto (K := (ℝ ∙ v)ᗮ)
    rw [← h0]
    simp [LinearMap.mem_ker, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at h1
  obtain ⟨a, ha⟩ := h1
  have h2 := congrArg f ha
  simp only [map_smul, map_sub, hfv, smul_zero] at h2
  linarith

/-- Certificate: a point of `S` at which a functional killing `v` has its strict maximum over `S`
projects to an extreme point of the shadow. -/
theorem extreme_of_functional (S : Set E3) (v s : E3) (hs : s ∈ S)
    (f : E3 →L[ℝ] ℝ) (hfv : f v = 0) (hf : ∀ s' ∈ S, s' ≠ s → f s' < f s) :
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s ∈ Set.extremePoints ℝ (shadow (convexHull ℝ S) v) := by
  have hT : Convex ℝ {x : E3 | f x ≤ f s ∧ (f x = f s → x = s)} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hz : f (a • x + b • y) = a * f x + b * f y := by simp
    have hs1 : (a + b) * f s = f s := by rw [hab, one_mul]
    refine ⟨by rw [hz]; linarith [mul_le_mul_of_nonneg_left hx1 ha,
      mul_le_mul_of_nonneg_left hy1 hb], fun hzeq => ?_⟩
    rw [hz] at hzeq
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp at hzeq ⊢
      exact hy2 hzeq
    rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp at hzeq ⊢
      exact hx2 hzeq
    obtain ⟨hxs, hys⟩ := arith_aux ha' hb' hab hx1 hy1 hzeq
    rw [hx2 hxs, hy2 hys, ← add_smul, hab, one_smul]
  have hhull : ∀ x ∈ convexHull ℝ S, f x ≤ f s ∧ (f x = f s → x = s) := by
    intro x hx
    refine convexHull_min (fun s' hs' => ?_) hT hx
    by_cases h : s' = s
    · subst h; exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨(hf s' hs' h).le, fun heq => absurd heq (hf s' hs' h).ne⟩
  rw [mem_extremePoints]
  refine ⟨⟨s, subset_convexHull ℝ S hs, rfl⟩, ?_⟩
  rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩ ⟨a, b, ha, hb, hab, hseg⟩
  have key : a * f x1 + b * f x2 = f s := by
    have h3 := congrArg (fun y : (ℝ ∙ v)ᗮ => f (y : E3)) hseg
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
      f_proj v f hfv] at h3
    linarith
  obtain ⟨h1a, h1b⟩ := hhull x1 hx1
  obtain ⟨h2a, h2b⟩ := hhull x2 hx2
  obtain ⟨hxs, hys⟩ := arith_aux ha hb hab h1a h2a key
  exact ⟨by rw [h1b hxs], by rw [h2b hys]⟩

/-- Certificate: a point whose projection lies strictly inside a segment of the shadow is not an
extreme point of the shadow. -/
theorem not_extreme_of_segment (S : Set E3) (v s x1 x2 : E3)
    (hx1 : x1 ∈ convexHull ℝ S) (hx2 : x2 ∈ convexHull ℝ S) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : a • x1 + b • x2 = s + c • v)
    (hne : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x1 ≠ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s) :
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s ∉ Set.extremePoints ℝ (shadow (convexHull ℝ S) v) := by
  intro hext
  rw [mem_extremePoints] at hext
  have h1 := congrArg (fun x => (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x) h
  simp only [map_add, map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
    add_zero] at h1
  exact hne (hext.2 _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩ ⟨a, b, ha, hb, hab, h1⟩).1

end W137884

namespace W137884

/-- A supporting functional with three independent contact points gives a face with span `ker l`. -/
theorem parallel_of_functional (P : Set E3) (l : E3 →L[ℝ] ℝ) (M : ℝ) (hle : ∀ y ∈ P, l y ≤ M)
    (e : E3) (he : l e ≠ 0) (p0 p1 p2 : E3) (h0 : p0 ∈ P) (h1 : p1 ∈ P) (h2 : p2 ∈ P)
    (e0 : l p0 = M) (e1 : l p1 = M) (e2 : l p2 = M)
    (hli : LinearIndependent ℝ ![p1 - p0, p2 - p0]) (v : E3) (hv : l v = 0) :
    ParallelToFace P v := by
  have hmem : ∀ p ∈ P, l p = M → p ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x} :=
    fun p hp hpe => ⟨hp, fun y hy => hpe ▸ hle y hy⟩
  have hFM : ∀ x ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x}, l x = M :=
    fun x hx => le_antisymm (hle x hx.1) (e0 ▸ hx.2 p0 h0)
  have hE : Module.finrank ℝ E3 = 3 := by simp
  have hker : LinearMap.ker (l : E3 →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have h' : e ∈ LinearMap.ker (l : E3 →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    exact he (by simpa using h')
  have hk2 : Module.finrank ℝ (LinearMap.ker (l : E3 →ₗ[ℝ] ℝ)) ≤ 2 := by
    have := Submodule.finrank_lt hker
    omega
  have hVle : vectorSpan ℝ {x ∈ P | ∀ y ∈ P, l y ≤ l x} ≤ LinearMap.ker (l : E3 →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [LinearMap.mem_ker, hFM x hx, hFM y hy]
  have hspan : Submodule.span ℝ (Set.range ![p1 - p0, p2 - p0]) ≤
      vectorSpan ℝ {x ∈ P | ∀ y ∈ P, l y ≤ l x} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact vsub_mem_vectorSpan ℝ (hmem p1 h1 e1) (hmem p0 h0 e0)
    · exact vsub_mem_vectorSpan ℝ (hmem p2 h2 e2) (hmem p0 h0 e0)
  have h2le : 2 ≤ Module.finrank ℝ (vectorSpan ℝ {x ∈ P | ∀ y ∈ P, l y ≤ l x}) := by
    have := Submodule.finrank_mono hspan
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
  have heq : vectorSpan ℝ {x ∈ P | ∀ y ∈ P, l y ≤ l x} = LinearMap.ker (l : E3 →ₗ[ℝ] ℝ) :=
    Submodule.eq_of_le_of_finrank_le hVle (hk2.trans h2le)
  refine ⟨{x ∈ P | ∀ y ∈ P, l y ≤ l x}, ⟨fun _ => ⟨l, rfl⟩, ?_⟩, ?_⟩
  · exact le_antisymm (heq ▸ hk2) h2le
  · rw [heq]; simpa using hv

/-- The functional `(α, β, γ)`. -/
noncomputable def lin (α β γ : ℝ) : E3 →L[ℝ] ℝ :=
  α • EuclideanSpace.proj 0 + β • EuclideanSpace.proj 1 + γ • EuclideanSpace.proj 2

@[simp] theorem lin_apply (α β γ : ℝ) (x : E3) : lin α β γ x = α * x 0 + β * x 1 + γ * x 2 := by
  simp [lin]

/-- The vertices: `(i, i², z)`. -/
noncomputable def pt (i : ℕ) (z : ℝ) : E3 := !₂[(i : ℝ), (i : ℝ) ^ 2, z]

@[simp] theorem pt_0 (i : ℕ) (z : ℝ) : pt i z 0 = i := by simp [pt]
@[simp] theorem pt_1 (i : ℕ) (z : ℝ) : pt i z 1 = (i : ℝ) ^ 2 := by simp [pt]
@[simp] theorem pt_2 (i : ℕ) (z : ℝ) : pt i z 2 = z := by simp [pt]

/-- Vertex set of the prism over the polygon with vertices `(i, i²)`, `i ≤ L`. -/
def S (L : ℕ) : Set E3 := (fun q : ℕ × ℝ => pt q.1 q.2) '' (Set.Iic L ×ˢ ({0, 1} : Set ℝ))

theorem S_finite (L : ℕ) : (S L).Finite :=
  ((Set.finite_Iic L).prod (by simp)).image _

theorem mem_S {L i : ℕ} (hi : i ≤ L) {z : ℝ} (hz : z = 0 ∨ z = 1) : pt i z ∈ S L :=
  ⟨(i, z), ⟨hi, by simpa using hz⟩, rfl⟩

theorem mem_hull {L i : ℕ} (hi : i ≤ L) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    pt i z ∈ convexHull ℝ (S L) := subset_convexHull ℝ _ (mem_S hi hz)

theorem le_on_hull (T : Set E3) (l : E3 →L[ℝ] ℝ) (M : ℝ) (h : ∀ s ∈ T, l s ≤ M) :
    ∀ y ∈ convexHull ℝ T, l y ≤ M := fun y hy =>
  convexHull_min (s := T) (t := {x | l x ≤ M}) h
    (convex_halfSpace_le (l : E3 →ₗ[ℝ] ℝ).isLinear M) hy

theorem isPoly (L : ℕ) (hL : 2 ≤ L) : IsPolyhedron (convexHull ℝ (S L)) := by
  refine ⟨⟨S L, S_finite L, rfl⟩, ?_⟩
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro x _
  have h00 : pt 0 0 ∈ affineSpan ℝ (S L) := subset_affineSpan ℝ _ (mem_S (by omega) (Or.inl rfl))
  have h10 : pt 1 0 ∈ affineSpan ℝ (S L) := subset_affineSpan ℝ _ (mem_S (by omega) (Or.inl rfl))
  have h20 : pt 2 0 ∈ affineSpan ℝ (S L) := subset_affineSpan ℝ _ (mem_S (by omega) (Or.inl rfl))
  have h01 : pt 0 1 ∈ affineSpan ℝ (S L) := subset_affineSpan ℝ _ (mem_S (by omega) (Or.inr rfl))
  have hx : x = (x 2) • (pt 0 1 - pt 0 0) + (((x 1 - x 0) / 2) • (pt 2 0 - pt 0 0) +
      ((2 * x 0 - x 1) • (pt 1 0 - pt 0 0) + pt 0 0)) := by
    ext i
    fin_cases i <;> simp <;> ring
  rw [hx]
  exact (affineSpan ℝ (S L)).smul_vsub_vadd_mem _ h01 h00
    ((affineSpan ℝ (S L)).smul_vsub_vadd_mem _ h20 h00
      ((affineSpan ℝ (S L)).smul_vsub_vadd_mem _ h10 h00 h00))

theorem cond_of_not_parallel (L : ℕ) (hL : 2 ≤ L) (v : E3)
    (hv : ¬ ParallelToFace (convexHull ℝ (S L)) v) :
    v 2 ≠ 0 ∧ (∀ j : ℕ, j < L → (2 * (j : ℝ) + 1) * v 0 - v 1 ≠ 0) ∧ (L : ℝ) * v 0 - v 1 ≠ 0 := by
  refine ⟨fun h => hv ?_, fun j hj h => hv ?_, fun h => hv ?_⟩
  · refine parallel_of_functional _ (lin 0 0 1) 1 (le_on_hull _ _ _ ?_) (pt 0 1) (by simp)
      (pt 0 1) (pt 1 1) (pt 2 1) (mem_hull (by omega) (Or.inr rfl)) (mem_hull (by omega) (Or.inr rfl))
      (mem_hull (by omega) (Or.inr rfl)) (by simp) (by simp) (by simp) ?_ v (by simpa using h)
    · rintro _ ⟨⟨i, z⟩, ⟨-, hz⟩, rfl⟩
      rcases hz with rfl | rfl <;> simp
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have a0 := congrArg (fun w : E3 => w 0) hst
      have a1 := congrArg (fun w : E3 => w 1) hst
      simp at a0 a1
      constructor <;> linarith
  · refine parallel_of_functional _ (lin (2 * (j : ℝ) + 1) (-1) 0) ((j : ℝ) ^ 2 + j)
      (le_on_hull _ _ _ ?_) !₂[1, 0, 0] (by simp; positivity)
      (pt j 0) (pt (j + 1) 0) (pt j 1) (mem_hull (by omega) (Or.inl rfl))
      (mem_hull (by omega) (Or.inl rfl)) (mem_hull (by omega) (Or.inr rfl))
      (by simp; ring) (by simp; ring) (by simp; ring) ?_ v (by simp; linarith)
    · rintro _ ⟨⟨i, z⟩, ⟨-, -⟩, rfl⟩
      simp only [lin_apply, pt_0, pt_1, pt_2]
      rcases Nat.lt_or_ge j i with h' | h'
      · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ i - j - 1) (by linarith : (0:ℝ) ≤ i - j)]
      · have h1 : (i : ℝ) ≤ j := by exact_mod_cast h'
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ j - i) (by linarith : (0:ℝ) ≤ j + 1 - i)]
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have a0 := congrArg (fun w : E3 => w 0) hst
      have a2 := congrArg (fun w : E3 => w 2) hst
      simp at a0 a2
      exact ⟨a0, by simpa [a0] using a2⟩
  · have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    refine parallel_of_functional _ (lin (-(L : ℝ)) 1 0) 0
      (le_on_hull _ _ _ ?_) !₂[1, 0, 0] (by simp; linarith)
      (pt 0 0) (pt L 0) (pt 0 1) (mem_hull (by omega) (Or.inl rfl))
      (mem_hull le_rfl (Or.inl rfl)) (mem_hull (by omega) (Or.inr rfl))
      (by simp) (by simp; ring) (by simp) ?_ v (by simp; linarith)
    · rintro _ ⟨⟨i, z⟩, ⟨hi, -⟩, rfl⟩
      simp only [lin_apply, pt_0, pt_1, pt_2]
      have h1 : (i : ℝ) ≤ L := by exact_mod_cast hi
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h1)]
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have a0 := congrArg (fun w : E3 => w 0) hst
      have a2 := congrArg (fun w : E3 => w 2) hst
      simp at a0 a2
      have hs : s = 0 := by
        rcases a0 with h' | h'
        · exact h'
        · linarith
      exact ⟨hs, by simpa [hs] using a2⟩

end W137884

namespace W137884

theorem aux_pos (x y : ℝ) (hx : 0 < x) : ∃ t : ℝ, 0 < t ∧ 0 < x + t * y := by
  by_cases hy : 0 ≤ y
  · exact ⟨1, one_pos, by nlinarith⟩
  · push Not at hy
    refine ⟨x / (-2 * y), div_pos hx (by linarith), ?_⟩
    have h : x / (-2 * y) * y = -x / 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by linarith) (by norm_num)]; ring
    linarith

/-- `s` projects to an extreme point of the shadow, and no other vertex has the same projection. -/
def Good (L : ℕ) (v : E3) (s : E3) : Prop :=
  (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s ∈ Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v) ∧
    ∀ s' ∈ S L, s' ≠ s → (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s' ≠ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto s

/-- Extremality certificate for the vertex `(i, z)`: neighbours `t1, t2` with orientations `s1, s2`,
and the first adjacent side normal has the good sign. -/
theorem ext_vertex (L : ℕ) (v : E3) (hC : v 2 ≠ 0) (i : ℕ) (hi : i ≤ L) (z : ℝ)
    (hz : z = 0 ∨ z = 1) (t1 t2 s1 s2 : ℝ)
    (H1 : ∀ j : ℕ, j ≤ L → 0 ≤ s1 * (((j : ℝ) - i) * (j - t1)))
    (H2 : ∀ j : ℕ, j ≤ L → 0 ≤ s2 * (((j : ℝ) - i) * (j - t2)))
    (H3 : ∀ j : ℕ, j ≤ L → j ≠ i →
      0 < s1 * (((j : ℝ) - i) * (j - t1)) + s2 * (((j : ℝ) - i) * (j - t2)))
    (hs : 0 < (1 - 2 * z) * (s1 * (((i : ℝ) + t1) * v 0 - v 1)) * v 2) :
    Good L v (pt i z) := by
  obtain ⟨lam, hlam, hpos⟩ :=
    aux_pos _ ((1 - 2 * z) * (s2 * (((i : ℝ) + t2) * v 0 - v 1)) * v 2) hs
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = s1 * (i + t1) + lam * (s2 * (i + t2)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = -(s1 + lam * s2) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = -(α * v 0 + β * v 1) / v 2 := ⟨_, rfl⟩
  have h1 : 0 < (1 - 2 * z) * (α * v 0 + β * v 1) * v 2 := by
    have e : (1 - 2 * z) * (α * v 0 + β * v 1) * v 2 =
        (1 - 2 * z) * (s1 * (((i : ℝ) + t1) * v 0 - v 1)) * v 2 +
          lam * ((1 - 2 * z) * (s2 * (((i : ℝ) + t2) * v 0 - v 1)) * v 2) := by
      rw [hα, hβ]; ring
    rw [e]; exact hpos
  have hγs : (1 - 2 * z) * γ < 0 := by
    have e : (1 - 2 * z) * γ = -((1 - 2 * z) * (α * v 0 + β * v 1) * v 2) / (v 2) ^ 2 := by
      rw [hγ]; field_simp
    rw [e]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_iff.mpr hC)
  have hfv : lin α β γ v = 0 := by
    simp only [lin_apply]
    rw [hγ]; field_simp; ring
  suffices hf : ∀ s' ∈ S L, s' ≠ pt i z → lin α β γ s' < lin α β γ (pt i z) by
    refine ⟨extreme_of_functional (S L) v (pt i z) (mem_S hi hz) (lin α β γ) hfv hf,
      fun s' hs' hne heq => ?_⟩
    have h3 := hf s' hs' hne
    rw [← f_proj v _ hfv s', ← f_proj v _ hfv (pt i z), heq] at h3
    exact lt_irrefl _ h3
  · rintro _ ⟨⟨j, z'⟩, ⟨hj, hz'⟩, rfl⟩ hne
    have hz'' : z' = 0 ∨ z' = 1 := by simpa using hz'
    simp only [lin_apply, pt_0, pt_1, pt_2]
    have e : α * j + β * (j : ℝ) ^ 2 + γ * z' - (α * i + β * (i : ℝ) ^ 2 + γ * z) =
        -(s1 * (((j : ℝ) - i) * (j - t1)) + lam * (s2 * (((j : ℝ) - i) * (j - t2)))) +
          γ * (z' - z) := by
      rw [hα, hβ]; ring
    have hzz : γ * (z' - z) ≤ 0 ∧ (j = i → γ * (z' - z) < 0) := by
      rcases hz with rfl | rfl <;> rcases hz'' with rfl | rfl
      · exact ⟨by simp, fun h => absurd (by rw [h]) hne⟩
      · exact ⟨by nlinarith, fun _ => by nlinarith⟩
      · exact ⟨by nlinarith, fun _ => by nlinarith⟩
      · exact ⟨by simp, fun h => absurd (by rw [h]) hne⟩
    by_cases hji : j = i
    · have h2 := hzz.2 hji
      subst hji
      simp only [sub_self, zero_mul, mul_zero, add_zero, neg_zero, zero_add] at e
      linarith
    · have hx1 := H1 j hj
      have hx2 := H2 j hj
      have hx3 := H3 j hj hji
      have hst : 0 < s1 * (((j : ℝ) - i) * (j - t1)) + lam * (s2 * (((j : ℝ) - i) * (j - t2))) := by
        rcases hx1.lt_or_eq with h | h
        · have := mul_nonneg hlam.le hx2
          linarith
        · have h' : 0 < s2 * (((j : ℝ) - i) * (j - t2)) := by linarith
          have := mul_pos hlam h'
          linarith
      linarith [hzz.1]

/-- Non-extremality certificate for the vertex `(i, z)` with neighbours `j1, j2`: both adjacent
side normals have the bad sign. -/
theorem nonext_vertex (L : ℕ) (v : E3) (hC : v 2 ≠ 0) (i j1 j2 : ℕ) (hi : i ≤ L) (hj1 : j1 ≤ L)
    (hj2 : j2 ≤ L) (z : ℝ) (hz : z = 0 ∨ z = 1) (s1 s2 : ℝ)
    (K1 : 0 < s1 * (((j2 : ℝ) - i) * (j2 - j1)))
    (K2 : 0 < s2 * (((j1 : ℝ) - i) * (j1 - j2)))
    (hs1 : (1 - 2 * z) * (s1 * (((i : ℝ) + j1) * v 0 - v 1)) * v 2 < 0)
    (hs2 : (1 - 2 * z) * (s2 * (((i : ℝ) + j2) * v 0 - v 1)) * v 2 < 0) :
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (pt i z) ∉
      Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v) := by
  have hs1' : s1 ≠ 0 := by rintro rfl; simp at K1
  have hs2' : s2 ≠ 0 := by rintro rfl; simp at K2
  have hd : (j1 : ℝ) - j2 ≠ 0 := by intro h; rw [h] at K2; simp at K2
  have hd1 : (j1 : ℝ) - i ≠ 0 := by intro h; rw [h] at K2; simp at K2
  have hd2 : (j2 : ℝ) - i ≠ 0 := by intro h; rw [h] at K1; simp at K1
  have hd' : (j2 : ℝ) - j1 ≠ 0 := by intro h; rw [h] at K1; simp at K1
  obtain ⟨m2, hm2⟩ : ∃ m2 : ℝ, m2 = -((1 - 2 * z) * (s1 * (((i : ℝ) + j1) * v 0 - v 1)) * v 2) /
      (s1 * (((j2 : ℝ) - i) * (j2 - j1))) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1 : ℝ, m1 = -((1 - 2 * z) * (s2 * (((i : ℝ) + j2) * v 0 - v 1)) * v 2) /
      (s2 * (((j1 : ℝ) - i) * (j1 - j2))) := ⟨_, rfl⟩
  have m2pos : 0 < m2 := by rw [hm2]; exact div_pos (by linarith) K1
  have m1pos : 0 < m1 := by rw [hm1]; exact div_pos (by linarith) K2
  have q2 : m2 * ((j2 : ℝ) - i) * (j1 - j2) = (1 - 2 * z) * (((i : ℝ) + j1) * v 0 - v 1) * v 2 := by
    rw [hm2]; field_simp; ring
  have q1 : m1 * ((j1 : ℝ) - i) * (j1 - j2) = -((1 - 2 * z) * (((i : ℝ) + j2) * v 0 - v 1) * v 2) := by
    rw [hm1]; field_simp
  have hC2 : 0 < (v 2) ^ 2 := sq_pos_iff.mpr hC
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (m1 + m2 + (v 2) ^ 2) := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ * (m1 + m2 + (v 2) ^ 2) = 1 := by rw [hκ]; field_simp
  have ex : m1 * ((j1 : ℝ) - i) + m2 * ((j2 : ℝ) - i) = (1 - 2 * z) * v 2 * v 0 := by
    refine mul_right_cancel₀ hd ?_
    linear_combination q1 + q2
  have ey : m1 * ((j1 : ℝ) ^ 2 - (i : ℝ) ^ 2) + m2 * ((j2 : ℝ) ^ 2 - (i : ℝ) ^ 2) =
      (1 - 2 * z) * v 2 * v 1 := by
    refine mul_right_cancel₀ hd ?_
    linear_combination ((j1 : ℝ) + i) * q1 + ((j2 : ℝ) + i) * q2
  have hb : 0 < κ * m1 + κ * m2 := by positivity
  have hx2 : ((κ * m1) / (κ * m1 + κ * m2)) • pt j1 z + ((κ * m2) / (κ * m1 + κ * m2)) • pt j2 z ∈
      convexHull ℝ (S L) :=
    convex_convexHull ℝ (S L) (mem_hull hj1 hz) (mem_hull hj2 hz) (by positivity) (by positivity)
      (by field_simp)
  have h1z : (1 - z = 0 ∨ 1 - z = 1) := by rcases hz with rfl | rfl <;> simp
  refine not_extreme_of_segment (S L) v (pt i z) (pt i (1 - z)) _ (mem_hull hi h1z) hx2
    (κ * (v 2) ^ 2) (κ * m1 + κ * m2) ((1 - 2 * z) * v 2 * κ) (by positivity) hb
    (by linear_combination hκ1) ?_ ?_
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hb.ne', mul_div_cancel₀ _ hb.ne']
    ext k
    fin_cases k
    · simp
      linear_combination (i : ℝ) * hκ1 + κ * ex
    · simp
      linear_combination (i : ℝ) ^ 2 * hκ1 + κ * ey
    · simp
      linear_combination z * hκ1
  · intro heq
    have hA : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [hcon.1, hcon.2] at hs1
      simp at hs1
    rcases hA with hA | hA
    · have g1 := f_proj v (lin (v 2) 0 (-(v 0))) (by simp; ring) (pt i (1 - z))
      have g2 := f_proj v (lin (v 2) 0 (-(v 0))) (by simp; ring) (pt i z)
      rw [heq] at g1
      have g3 := g1.symm.trans g2
      simp only [lin_apply, pt_0, pt_1, pt_2] at g3
      rcases hz with rfl | rfl
      · exact hA (by linarith)
      · exact hA (by linarith)
    · have g1 := f_proj v (lin 0 (v 2) (-(v 1))) (by simp; ring) (pt i (1 - z))
      have g2 := f_proj v (lin 0 (v 2) (-(v 1))) (by simp; ring) (pt i z)
      rw [heq] at g1
      have g3 := g1.symm.trans g2
      simp only [lin_apply, pt_0, pt_1, pt_2] at g3
      rcases hz with rfl | rfl
      · exact hA (by linarith)
      · exact hA (by linarith)

end W137884

namespace W137884

theorem classify_aux (L : ℕ) (v : E3) (hC : v 2 ≠ 0) (i j1 j2 : ℕ) (hi : i ≤ L) (hj1 : j1 ≤ L)
    (hj2 : j2 ≤ L) (z : ℝ) (hz : z = 0 ∨ z = 1) (s1 s2 : ℝ)
    (H1 : ∀ j : ℕ, j ≤ L → 0 ≤ s1 * (((j : ℝ) - i) * (j - j1)))
    (H2 : ∀ j : ℕ, j ≤ L → 0 ≤ s2 * (((j : ℝ) - i) * (j - j2)))
    (H3 : ∀ j : ℕ, j ≤ L → j ≠ i →
      0 < s1 * (((j : ℝ) - i) * (j - j1)) + s2 * (((j : ℝ) - i) * (j - j2)))
    (K1 : 0 < s1 * (((j2 : ℝ) - i) * (j2 - j1)))
    (K2 : 0 < s2 * (((j1 : ℝ) - i) * (j1 - j2)))
    (d1 d2 : ℝ) (hd1 : d1 = s1 * (((i : ℝ) + j1) * v 0 - v 1) * v 2)
    (hd2 : d2 = s2 * (((i : ℝ) + j2) * v 0 - v 1) * v 2) :
    ((0 < (1 - 2 * z) * d1 ∨ 0 < (1 - 2 * z) * d2) →
      Good L v (pt i z)) ∧
    (((1 - 2 * z) * d1 < 0 ∧ (1 - 2 * z) * d2 < 0) →
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (pt i z) ∉
        Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v)) := by
  subst hd1 hd2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact ext_vertex L v hC i hi z hz j1 j2 s1 s2 H1 H2 H3 (lt_of_lt_of_eq h (by ring))
    · exact ext_vertex L v hC i hi z hz j2 j1 s2 s1 H2 H1
        (fun j hj hji => by linarith [H3 j hj hji]) (lt_of_lt_of_eq h (by ring))
  · exact nonext_vertex L v hC i j1 j2 hi hj1 hj2 z hz s1 s2 K1 K2
      (lt_of_eq_of_lt (by ring) h.1) (lt_of_eq_of_lt (by ring) h.2)

/-- Cyclic sequence of side values: `xs 0` is the closing side `L → 0`, and `xs (k+1)` is the side
`k → k+1`. -/
noncomputable def xs (L : ℕ) (v : E3) (k : ℕ) : ℝ :=
  if k = 0 then -(((L : ℝ) * v 0 - v 1) * v 2) else ((2 * (k : ℝ) - 1) * v 0 - v 1) * v 2

/-- The side after the vertex `i`. -/
noncomputable def nx (L : ℕ) (v : E3) (i : ℕ) : ℝ := if i = L then xs L v 0 else xs L v (i + 1)

theorem int_aux (j i : ℕ) : (0 : ℝ) ≤ ((j : ℝ) - (i + 1)) * (j - i) := by
  rcases Nat.lt_or_ge i j with h | h
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  · have h1 : (j : ℝ) ≤ i := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Classification of the vertices: the vertex `(i, z)` projects to an extreme point of the shadow
iff one of the two adjacent side values has the sign of `1 - 2z`. -/
theorem classify (L : ℕ) (hL : 2 ≤ L) (v : E3) (hC : v 2 ≠ 0) (i : ℕ) (hi : i ≤ L) (z : ℝ)
    (hz : z = 0 ∨ z = 1) :
    ((0 < (1 - 2 * z) * xs L v i ∨ 0 < (1 - 2 * z) * nx L v i) →
      Good L v (pt i z)) ∧
    (((1 - 2 * z) * xs L v i < 0 ∧ (1 - 2 * z) * nx L v i < 0) →
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (pt i z) ∉
        Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v)) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- the vertex 0: neighbours L (closing side) and 1
    have hne : (0 : ℕ) ≠ L := by omega
    refine classify_aux L v hC 0 L 1 hi le_rfl (by omega) z hz (-1) 1 (fun j hj => ?_)
      (fun j hj => ?_) (fun j hj hji => ?_) ?_ ?_ _ _ ?_ ?_
    · have h1 : (j : ℝ) ≤ L := by exact_mod_cast hj
      have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    · have := int_aux j 0
      push_cast at this ⊢
      nlinarith
    · have h1 : (j : ℝ) ≤ L := by exact_mod_cast hj
      have h0 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hji
      push_cast
      nlinarith [mul_pos (by linarith : (0 : ℝ) < j) (by linarith : (0 : ℝ) < (L : ℝ) - 1)]
    · push_cast; nlinarith
    · push_cast; nlinarith
    · rw [xs, if_pos rfl]; push_cast; ring
    · rw [nx, if_neg hne, xs, if_neg (by norm_num)]; push_cast; ring
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rcases Nat.lt_or_ge (i' + 1) L with hlt | hge
    · -- a middle vertex: neighbours i' and i' + 2
      refine classify_aux L v hC (i' + 1) i' (i' + 2) hi (by omega) (by omega) z hz 1 1
        (fun j hj => ?_) (fun j hj => ?_) (fun j hj hji => ?_) ?_ ?_ _ _ ?_ ?_
      · have := int_aux j i'
        push_cast at this ⊢
        nlinarith
      · have := int_aux j (i' + 1)
        push_cast at this ⊢
        nlinarith
      · have h1 : (j : ℝ) ≠ (i' : ℝ) + 1 := by exact_mod_cast hji
        have h2 := sq_pos_iff.mpr (sub_ne_zero.mpr h1)
        push_cast
        nlinarith
      · push_cast; nlinarith
      · push_cast; nlinarith
      · rw [xs, if_neg (by omega)]; push_cast; ring
      · have hne : i' + 1 ≠ L := by omega
        rw [nx, if_neg hne, xs, if_neg (by omega)]; push_cast; ring
    · -- the vertex L: neighbours L - 1 and 0 (closing side)
      have hLe : L = i' + 1 := by omega
      have hi1 : (1 : ℝ) ≤ i' := by
        have : 1 ≤ i' := by omega
        exact_mod_cast this
      subst hLe
      refine classify_aux (i' + 1) v hC (i' + 1) i' 0 hi (by omega) (by omega) z hz 1 (-1)
        (fun j hj => ?_) (fun j hj => ?_) (fun j hj hji => ?_) ?_ ?_ _ _ ?_ ?_
      · have := int_aux j i'
        push_cast at this ⊢
        nlinarith
      · have h1 : (j : ℝ) ≤ (i' : ℝ) + 1 := by exact_mod_cast hj
        have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        push_cast
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      · have h1 : (j : ℝ) + 1 ≤ (i' : ℝ) + 1 := by
          have : j + 1 ≤ i' + 1 := by omega
          exact_mod_cast this
        push_cast
        nlinarith [mul_pos (by linarith : (0 : ℝ) < i') (by linarith : (0 : ℝ) < (i' : ℝ) + 1 - j)]
      · push_cast; nlinarith
      · push_cast; nlinarith
      · rw [xs, if_neg (by omega)]; push_cast; ring
      · rw [nx, if_pos rfl, xs, if_pos rfl]; push_cast; ring

end W137884

namespace W137884

theorem pt_inj {i i' : ℕ} {z z' : ℝ} (h : pt i z = pt i' z') : i = i' ∧ z = z' := by
  have h0 := congrArg (fun w : E3 => w 0) h
  have h2 := congrArg (fun w : E3 => w 2) h
  simp only [pt_0, pt_2] at h0 h2
  exact ⟨by exact_mod_cast h0, h2⟩

/-- The number of vertices of the shadow, reduced to a count of signs of the side values. -/
theorem ncard_of_count (L : ℕ) (hL : 2 ≤ L) (v : E3) (hC : v 2 ≠ 0)
    (hX : ∀ i ≤ L, xs L v i ≠ 0) (hN : ∀ i ≤ L, nx L v i ≠ 0)
    (hcount : ((Finset.range (L + 1)).filter (fun i => 0 < xs L v i ∨ 0 < nx L v i)).card +
      ((Finset.range (L + 1)).filter (fun i => xs L v i < 0 ∨ nx L v i < 0)).card = L + 3) :
    (Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v)).ncard = L + 3 := by
  have hE : Set.extremePoints ℝ (shadow (convexHull ℝ (S L)) v) =
      (fun i : ℕ => (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (pt i 0)) ''
        (↑((Finset.range (L + 1)).filter (fun i => 0 < xs L v i ∨ 0 < nx L v i)) : Set ℕ) ∪
      (fun i : ℕ => (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (pt i 1)) ''
        (↑((Finset.range (L + 1)).filter (fun i => xs L v i < 0 ∨ nx L v i < 0)) : Set ℕ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨⟨i, z⟩, ⟨hi, hz⟩, rfl⟩, rfl⟩ := extreme_shadow_subset (S L) v hx
      have hi' : i ≤ L := hi
      have hz' : z = 0 ∨ z = 1 := by simpa using hz
      have hXi := hX i hi'
      have hNi := hN i hi'
      rcases hz' with rfl | rfl
      · left
        refine ⟨i, ?_, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by omega, ?_⟩
        by_contra hcon
        push Not at hcon
        exact (classify L hL v hC i hi' 0 (Or.inl rfl)).2
          ⟨by have := lt_of_le_of_ne hcon.1 hXi; linarith,
           by have := lt_of_le_of_ne hcon.2 hNi; linarith⟩ hx
      · right
        refine ⟨i, ?_, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by omega, ?_⟩
        by_contra hcon
        push Not at hcon
        exact (classify L hL v hC i hi' 1 (Or.inr rfl)).2
          ⟨by have := lt_of_le_of_ne hcon.1 hXi.symm; linarith,
           by have := lt_of_le_of_ne hcon.2 hNi.symm; linarith⟩ hx
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        refine ((classify L hL v hC i (by omega) 0 (Or.inl rfl)).1 ?_).1
        rcases hi.2 with h | h
        · left; linarith
        · right; linarith
      · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        refine ((classify L hL v hC i (by omega) 1 (Or.inr rfl)).1 ?_).1
        rcases hi.2 with h | h
        · left; linarith
        · right; linarith
  have good0 : ∀ i ∈ (↑((Finset.range (L + 1)).filter
      (fun i => 0 < xs L v i ∨ 0 < nx L v i)) : Set ℕ), Good L v (pt i 0) := by
    intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    refine (classify L hL v hC i (by omega) 0 (Or.inl rfl)).1 ?_
    rcases hi.2 with h | h
    · left; linarith
    · right; linarith
  have good1 : ∀ i ∈ (↑((Finset.range (L + 1)).filter
      (fun i => xs L v i < 0 ∨ nx L v i < 0)) : Set ℕ), Good L v (pt i 1) := by
    intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
    refine (classify L hL v hC i (by omega) 1 (Or.inr rfl)).1 ?_
    rcases hi.2 with h | h
    · left; linarith
    · right; linarith
  have memS : ∀ i ∈ Finset.range (L + 1), ∀ z : ℝ, (z = 0 ∨ z = 1) → pt i z ∈ S L :=
    fun i hi z hz => mem_S (by have := Finset.mem_range.mp hi; omega) hz
  rw [hE, Set.ncard_union_eq, Set.InjOn.ncard_image, Set.InjOn.ncard_image,
    Set.ncard_coe_finset, Set.ncard_coe_finset, hcount]
  · intro i hi i' hi' heq
    by_contra hne
    have hi2 : i' ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hi').1
    exact (good1 i hi).2 (pt i' 1) (memS i' hi2 1 (Or.inr rfl))
      (fun h => hne (pt_inj h).1.symm) heq.symm
  · intro i hi i' hi' heq
    by_contra hne
    have hi2 : i' ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hi').1
    exact (good0 i hi).2 (pt i' 0) (memS i' hi2 0 (Or.inl rfl))
      (fun h => hne (pt_inj h).1.symm) heq.symm
  · rw [Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨i', hi', heq⟩
    have hi2 : i' ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hi').1
    exact (good0 i hi).2 (pt i' 1) (memS i' hi2 1 (Or.inr rfl))
      (fun h => by have := (pt_inj h).2; norm_num at this) heq

/-- The statement, reduced to the purely combinatorial count of sign changes. -/
theorem main_of_count
    (hcount : ∀ (L : ℕ) (v : E3), 2 ≤ L → (∀ i ≤ L, xs L v i ≠ 0) →
      ((Finset.range (L + 1)).filter (fun i => 0 < xs L v i ∨ 0 < nx L v i)).card +
      ((Finset.range (L + 1)).filter (fun i => xs L v i < 0 ∨ nx L v i < 0)).card = L + 3) :
    ∀ k : ℕ, 5 ≤ k → ∃ P : Set E3, IsEquiprojective k P := by
  intro k hk
  have hL : 2 ≤ k - 3 := by omega
  refine ⟨convexHull ℝ (S (k - 3)), isPoly (k - 3) hL, fun v _ hpar => ?_⟩
  obtain ⟨hC, hEd, hc⟩ := cond_of_not_parallel (k - 3) hL v hpar
  have hX : ∀ i ≤ k - 3, xs (k - 3) v i ≠ 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [xs, if_pos rfl]
      exact neg_ne_zero.mpr (mul_ne_zero hc hC)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [xs, if_neg (by omega)]
      refine mul_ne_zero ?_ hC
      have := hEd j (by omega)
      push_cast
      intro h
      apply this
      linarith
  have hN : ∀ i ≤ k - 3, nx (k - 3) v i ≠ 0 := by
    intro i hi
    by_cases h : i = k - 3
    · rw [nx, if_pos h]; exact hX 0 (by omega)
    · rw [nx, if_neg h]; exact hX (i + 1) (by omega)
  have := ncard_of_count (k - 3) hL v hC hX hN (hcount (k - 3) v hL hX)
  omega

end W137884

namespace W137884

/-- The count of cyclic sign changes for a sequence whose positivity propagates upwards. -/
theorem count_mono (n : ℕ) (X : ℕ → ℝ) (hne : ∀ i ≤ n + 1, X i ≠ 0)
    (hmono : ∀ k, 1 ≤ k → k ≤ n → 0 < X k → 0 < X (k + 1))
    (hclose : 2 * X 0 = -(X 1 + X (n + 1))) :
    ((Finset.range (n + 2)).filter
      (fun i => 0 < X i ∨ 0 < (if i = n + 1 then X 0 else X (i + 1)))).card +
    ((Finset.range (n + 2)).filter
      (fun i => X i < 0 ∨ (if i = n + 1 then X 0 else X (i + 1)) < 0)).card = n + 4 := by
  have hchain : ∀ k, 1 ≤ k → k ≤ n + 1 → 0 < X 1 → 0 < X k := by
    intro k hk1 hk2 h1
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact h1
      · exact hmono m hm (by omega) (ih hm (by omega))
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, g = fun i =>
      (if 0 < X i ∨ 0 < (if i = n + 1 then X 0 else X (i + 1)) then (1 : ℤ) else 0) +
      (if X i < 0 ∨ (if i = n + 1 then X 0 else X (i + 1)) < 0 then (1 : ℤ) else 0) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℤ, s = fun i => if 0 < X (i + 1) then (1 : ℤ) else 0 := ⟨_, rfl⟩
  have h_cards : (((Finset.range (n + 2)).filter
      (fun i => 0 < X i ∨ 0 < (if i = n + 1 then X 0 else X (i + 1)))).card : ℤ) +
      (((Finset.range (n + 2)).filter
      (fun i => X i < 0 ∨ (if i = n + 1 then X 0 else X (i + 1)) < 0)).card : ℤ) =
      ∑ i ∈ Finset.range (n + 2), g i := by
    rw [hg, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [Finset.sum_add_distrib]
  have h_split : ∑ i ∈ Finset.range (n + 2), g i =
      (∑ i ∈ Finset.range n, g (i + 1)) + g 0 + g (n + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h_mid : ∑ i ∈ Finset.range n, g (i + 1) =
      ∑ i ∈ Finset.range n, (1 + (s (i + 1) - s i)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [hg, hs]
    simp only []
    rw [if_neg (by omega : ¬ (i + 1 = n + 1))]
    rcases lt_or_gt_of_ne (hne (i + 1) (by omega)) with h | h
    · rcases lt_or_gt_of_ne (hne (i + 1 + 1) (by omega)) with h' | h'
      · simp [h, h', lt_asymm h, lt_asymm h']
      · simp [h, h', lt_asymm h, lt_asymm h']
    · have h' := hmono (i + 1) (by omega) (by omega) h
      simp [h, h', lt_asymm h, lt_asymm h']
  have h_tel : ∑ i ∈ Finset.range n, (1 + (s (i + 1) - s i)) = n + (s n - s 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub]
    simp
  have key : (((Finset.range (n + 2)).filter
      (fun i => 0 < X i ∨ 0 < (if i = n + 1 then X 0 else X (i + 1)))).card : ℤ) +
      (((Finset.range (n + 2)).filter
      (fun i => X i < 0 ∨ (if i = n + 1 then X 0 else X (i + 1)) < 0)).card : ℤ) = n + 4 := by
    rw [h_cards, h_split, h_mid, h_tel, hg, hs]
    simp only []
    rcases lt_or_gt_of_ne (hne 1 (by omega)) with h1 | h1
    · rcases lt_or_gt_of_ne (hne (n + 1) le_rfl) with hL | hL
      · have h0 : 0 < X 0 := by linarith
        simp [h0, h1, hL, lt_asymm h0, lt_asymm h1, lt_asymm hL]
        try ring
      · rcases lt_or_gt_of_ne (hne 0 (by omega)) with h0 | h0
        · simp [h0, h1, hL, lt_asymm h0, lt_asymm h1, lt_asymm hL]
          try ring
        · simp [h0, h1, hL, lt_asymm h0, lt_asymm h1, lt_asymm hL]
          try ring
    · have hL := hchain (n + 1) (by omega) le_rfl h1
      have h0 : X 0 < 0 := by linarith
      simp [h0, h1, hL, lt_asymm h0, lt_asymm h1, lt_asymm hL]
      try ring
  exact_mod_cast key

theorem count_xs (L : ℕ) (v : E3) (hL : 2 ≤ L) (hne : ∀ i ≤ L, xs L v i ≠ 0) :
    ((Finset.range (L + 1)).filter (fun i => 0 < xs L v i ∨ 0 < nx L v i)).card +
    ((Finset.range (L + 1)).filter (fun i => xs L v i < 0 ∨ nx L v i < 0)).card = L + 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hstep : ∀ k : ℕ, 1 ≤ k → xs (n + 1) v (k + 1) = xs (n + 1) v k + 2 * (v 0 * v 2) := by
    intro k hk
    rw [xs, if_neg (by omega), xs, if_neg (by omega)]
    push_cast
    ring
  have hclose : 2 * xs (n + 1) v 0 = -(xs (n + 1) v 1 + xs (n + 1) v (n + 1)) := by
    rw [xs, if_pos rfl, xs, if_neg (by norm_num), xs, if_neg (by omega)]
    push_cast
    ring
  simp only [nx]
  rcases le_or_gt 0 (v 0 * v 2) with ha | ha
  · exact count_mono n (xs (n + 1) v) hne
      (fun k hk1 _ h => by rw [hstep k hk1]; linarith) hclose
  · have h := count_mono n (fun i => -xs (n + 1) v i) (fun i hi => neg_ne_zero.mpr (hne i hi))
      (fun k hk1 _ h => by
        have := hstep k hk1
        linarith) (by linarith)
    have e1 : ∀ i : ℕ, (0 < -xs (n + 1) v i ∨
        0 < (if i = n + 1 then -xs (n + 1) v 0 else -xs (n + 1) v (i + 1))) ↔
        (xs (n + 1) v i < 0 ∨ (if i = n + 1 then xs (n + 1) v 0 else xs (n + 1) v (i + 1)) < 0) := by
      intro i; split_ifs <;> simp
    have e2 : ∀ i : ℕ, (-xs (n + 1) v i < 0 ∨
        (if i = n + 1 then -xs (n + 1) v 0 else -xs (n + 1) v (i + 1)) < 0) ↔
        (0 < xs (n + 1) v i ∨ 0 < (if i = n + 1 then xs (n + 1) v 0 else xs (n + 1) v (i + 1))) := by
      intro i; split_ifs <;> simp
    simp only [e1, e2] at h
    rw [add_comm] at h
    exact h

end W137884

theorem OMA.solution : type_of% @OMA.S_mo_137884_c2.main :=
  W137884.main_of_count W137884.count_xs
