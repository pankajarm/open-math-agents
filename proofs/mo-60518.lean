import OMAStatements.S_mo_60518

-- SPDX-License-Identifier: Apache-2.0
-- Proof of mo-60518 (Aronov-Naiman-Pach-Sharir 1993, Theorem 1):
-- In a general-position arrangement of n hyperplanes in R^d, the number of inballs
-- whose open interior meets exactly k hyperplanes is C(n - k - 1, d).

namespace OMA.Mo60518

open Finset Metric Topology Bornology OMA.S_mo_60518 Classical

/-! ### Section 1: Affine General Position, Barycentric Coordinates, and Inballs -/

/-- Affine general position (without the sphere tangency condition). -/
def AffGP {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) : Prop :=
  (∀ T : Finset (Fin n), T.card = d →
    ∃! x : Point d, ∀ i ∈ T, onPlane (u i) x (b i)) ∧
  (∀ T : Finset (Fin n), T.card = d + 1 →
    ¬ ∃ x : Point d, ∀ i ∈ T, onPlane (u i) x (b i))

lemma affGP_of_generalPosition {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : generalPosition u b) : AffGP u b :=
  ⟨hgp.1, hgp.2.1⟩

/-- The evaluation map `x ↦ (⟨u_i, x⟩)_{i ∈ T}` for a subset `T` of hyperplanes. -/
noncomputable def evalMap {d n : ℕ} (u : Fin n → Point d) (T : Finset (Fin n)) :
    Point d →ₗ[ℝ] (T → ℝ) where
  toFun x i := inner ℝ (u i.1) x
  map_add' x y := by funext i; exact inner_add_right _ _ _
  map_smul' c x := by funext i; exact inner_smul_right _ _ _

lemma evalMap_bijective {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d) :
    Function.Bijective (evalMap u T) := by
  have hinj : Function.Injective (evalMap u T) := by
    obtain ⟨x₀, hx₀, huniq⟩ := hgp.1 T hT
    intro x y hxy
    have h1 : ∀ i ∈ T, onPlane (u i) (x₀ + (x - y)) (b i) := by
      intro i hi
      have hsub : inner ℝ (u i) (x - y) = 0 := by
        rw [inner_sub_right]
        have := congrFun hxy ⟨i, hi⟩
        dsimp [evalMap] at this
        linarith
      unfold onPlane
      rw [inner_add_right, hsub, add_zero]
      exact hx₀ i hi
    have heq := huniq (x₀ + (x - y)) h1
    have hxy0 : x - y = 0 := by
      have := congrArg (fun z => z - x₀) heq
      simpa using this
    exact sub_eq_zero.mp hxy0
  have hfin : Module.finrank ℝ (Point d) = Module.finrank ℝ (T → ℝ) := by
    simp [Point, hT]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

lemma linearIndependent_of_card_eq {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d) :
    LinearIndependent ℝ (fun i : T => u i.1) := by
  have hbij := evalMap_bijective hgp hT
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨v, hv⟩ := hbij.2 (Pi.single (M := fun _ : T => ℝ) j (1 : ℝ))
  have h0 : inner ℝ (∑ i : T, c i • u i.1) v = 0 := by rw [hc, inner_zero_left]
  rw [sum_inner] at h0
  have h1 : ∑ i : T, inner ℝ (c i • u i.1) v = c j := by
    calc ∑ i : T, inner ℝ (c i • u i.1) v
        = ∑ i : T, c i * inner ℝ (u i.1) v := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [real_inner_smul_left]
      _ = ∑ i : T, c i * (Pi.single (M := fun _ : T => ℝ) j (1 : ℝ) i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have := congrFun hv i
            dsimp [evalMap] at this
            rw [this]
      _ = c j := by simp [Pi.single_apply]
  linarith

lemma linearIndependent_of_card_le {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card ≤ d) (hd : d ≤ n) :
    LinearIndependent ℝ (fun i : T => u i.1) := by
  obtain ⟨S, hTS, hScard⟩ := Finset.exists_superset_card_eq hT (by simpa using hd)
  have hS := linearIndependent_of_card_eq hgp hScard
  let f : T → S := fun i => ⟨i.1, hTS i.2⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (by simpa [f] using congrArg (Subtype.val : S → Fin n) h)
  exact hS.comp f hf

lemma u_ne_zero {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) (hd : 0 < d) (hn : d ≤ n) (i : Fin n) : u i ≠ 0 := by
  have hli := linearIndependent_of_card_le hgp (T := {i}) (by simp; omega) hn
  exact hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩

/-- Given a `(d+1)`-subset `T` in affine general position, extract its unique simplex vertices,
inward orientation signs, and positive altitudes. -/
noncomputable def simplexVert {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) : Point d :=
  Classical.choose (hgp.1 (T.erase i.1) (by rw [Finset.card_erase_of_mem i.2, hT]; omega))

lemma simplexVert_spec {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) :
    (∀ j ∈ T, j ≠ i.1 → onPlane (u j) (simplexVert hgp hT i) (b j)) ∧
    ∀ y : Point d, (∀ j ∈ T, j ≠ i.1 → onPlane (u j) y (b j)) → y = simplexVert hgp hT i := by
  have h := Classical.choose_spec
    (hgp.1 (T.erase i.1) (by rw [Finset.card_erase_of_mem i.2, hT]; omega))
  refine ⟨fun j hj hne => h.1 j (Finset.mem_erase.mpr ⟨hne, hj⟩), fun y hy => h.2 y ?_⟩
  intro j hj
  rw [Finset.mem_erase] at hj
  exact hy j hj.2 hj.1

lemma simplexVert_off_plane {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) :
    inner ℝ (u i.1) (simplexVert hgp hT i) - b i.1 ≠ 0 := by
  intro h0
  apply hgp.2 T hT
  refine ⟨simplexVert hgp hT i, fun j hj => ?_⟩
  by_cases hji : j = i.1
  · subst hji; unfold onPlane; linarith
  · exact (simplexVert_spec hgp hT i).1 j hj hji

noncomputable def simplexSgn {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) : ℝ :=
  if 0 < inner ℝ (u i.1) (simplexVert hgp hT i) - b i.1 then 1 else -1

lemma simplexSgn_sq {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) :
    simplexSgn hgp hT i * simplexSgn hgp hT i = 1 := by
  unfold simplexSgn; split_ifs <;> norm_num

lemma abs_simplexSgn {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) :
    |simplexSgn hgp hT i| = 1 := by
  unfold simplexSgn; split_ifs <;> norm_num

noncomputable def simplexEll {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) (y : Point d) : ℝ :=
  simplexSgn hgp hT i * (inner ℝ (u i.1) y - b i.1)

noncomputable def simplexAlt {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) : ℝ :=
  simplexEll hgp hT i (simplexVert hgp hT i)

lemma simplexAlt_pos {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) :
    0 < simplexAlt hgp hT i := by
  have hne := simplexVert_off_plane hgp hT i
  unfold simplexAlt simplexEll simplexSgn
  split_ifs with h
  · linarith
  · have : inner ℝ (u i.1) (simplexVert hgp hT i) - b i.1 < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    linarith

lemma simplexEll_vert {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i j : T) :
    simplexEll hgp hT i (simplexVert hgp hT j) =
      if i = j then simplexAlt hgp hT i else 0 := by
  by_cases hij : i = j
  · subst hij; simp [simplexAlt]
  · simp only [hij, ↓reduceIte, simplexEll]
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hop := (simplexVert_spec hgp hT j).1 i.1 i.2 hne
    unfold onPlane at hop
    rw [hop, sub_self, mul_zero]

noncomputable def baryCoord {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i : T) (y : Point d) : ℝ :=
  simplexEll hgp hT i y / simplexAlt hgp hT i

lemma baryCoord_vert {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (i j : T) :
    baryCoord hgp hT i (simplexVert hgp hT j) = if i = j then 1 else 0 := by
  unfold baryCoord
  rw [simplexEll_vert]
  split_ifs
  · exact div_self (ne_of_gt (simplexAlt_pos hgp hT i))
  · simp

lemma simplex_sum_baryCoord {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (y : Point d) :
    ∑ i : T, baryCoord hgp hT i y = 1 := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hTne
  let i₀' : T := ⟨i₀, hi₀⟩
  let S := T.erase i₀
  have hScard : S.card = d := by rw [Finset.card_erase_of_mem hi₀, hT]; omega
  let L := evalMap u S
  have hLbij := evalMap_bijective hgp hScard
  -- Define linear functional φ(w) = ∑ i : T, (sgn i / alt i) * ⟨u i, w⟩
  let φ : Point d →ₗ[ℝ] ℝ :=
    ∑ i : T, (simplexSgn hgp hT i / simplexAlt hgp hT i) • innerSL ℝ (u i.1)
  have hφ_eq : ∀ z : Point d,
      φ (z - simplexVert hgp hT i₀') =
        (∑ i : T, baryCoord hgp hT i z) - (∑ i : T, baryCoord hgp hT i (simplexVert hgp hT i₀')) := by
    intro z
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold baryCoord simplexEll
    rw [inner_sub_right]
    ring
  have hS_vert : ∀ j : T, ∑ i : T, baryCoord hgp hT i (simplexVert hgp hT j) = 1 := by
    intro j
    simp [baryCoord_vert]
  -- Show φ vanishes on every vector w ∈ Point d by expressing L w in the basis {L(v_j - v_{i₀})}_{j ∈ S}
  have hφ_zero : ∀ w : Point d, φ w = 0 := by
    intro w
    let c : S → ℝ := fun j =>
      let j' : T := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
      L w j / (inner ℝ (u j.1) (simplexVert hgp hT j') - b j.1)
    let w' : Point d := ∑ j : S,
      let j' : T := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
      c j • (simplexVert hgp hT j' - simplexVert hgp hT i₀')
    have hw_eq : w = w' := by
      apply hLbij.1
      funext k
      have hkT : k.1 ∈ T := Finset.mem_of_mem_erase k.2
      have hkne : k.1 ≠ i₀ := (Finset.mem_erase.mp k.2).1
      have hvi0 : inner ℝ (u k.1) (simplexVert hgp hT i₀') = b k.1 :=
        (simplexVert_spec hgp hT i₀').1 k.1 hkT hkne
      have hterm : ∀ j : S,
          c j * L (simplexVert hgp hT ⟨j.1, Finset.mem_of_mem_erase j.2⟩ - simplexVert hgp hT i₀') k =
            if j = k then L w k else 0 := by
        intro j
        let j' : T := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
        dsimp only [L, evalMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [inner_sub_right, hvi0]
        by_cases hjk : j = k
        · subst hjk
          have hne0 := simplexVert_off_plane hgp hT j'
          simp only [↓reduceIte, c, L, evalMap, LinearMap.coe_mk, AddHom.coe_mk]
          exact div_mul_cancel₀ _ hne0
        · simp only [hjk, ↓reduceIte]
          have hkj_ne : k.1 ≠ j.1 := fun h => hjk (Subtype.ext h.symm)
          have hvk := (simplexVert_spec hgp hT j').1 k.1 hkT hkj_ne
          unfold onPlane at hvk
          rw [hvk, sub_self, mul_zero]
      calc L w k = ∑ j : S, if j = k then L w k else 0 := by simp
        _ = ∑ j : S, c j * L (simplexVert hgp hT ⟨j.1, Finset.mem_of_mem_erase j.2⟩ - simplexVert hgp hT i₀') k :=
            Finset.sum_congr rfl fun j _ => (hterm j).symm
        _ = L w' k := by
            dsimp only [w']
            rw [map_sum]
            simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hw_eq]
    dsimp only [w']
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    let j' : T := ⟨j.1, Finset.mem_of_mem_erase j.2⟩
    rw [map_smul, hφ_eq (simplexVert hgp hT j'), hS_vert j', hS_vert i₀', sub_self, smul_zero]
  have h := hφ_eq y
  rw [hφ_zero, hS_vert i₀'] at h
  linarith

lemma simplex_positive_span {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) :
    ∑ i : T, (simplexSgn hgp hT i / simplexAlt hgp hT i) • u i.1 = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, sum_inner]
  have h1 := simplex_sum_baryCoord hgp hT w
  have h0 := simplex_sum_baryCoord hgp hT 0
  have hdiff : ∑ i : T, (baryCoord hgp hT i w - baryCoord hgp hT i 0) = 0 := by
    rw [Finset.sum_sub_distrib, h1, h0, sub_self]
  rw [← hdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  unfold baryCoord simplexEll
  rw [inner_zero_right]
  ring

lemma simplex_baryCoord_repr {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (y : Point d) :
    ∑ i : T, baryCoord hgp hT i y • simplexVert hgp hT i = y := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hTne
  let S := T.erase i₀
  have hScard : S.card = d := by rw [Finset.card_erase_of_mem hi₀, hT]; omega
  apply (evalMap_bijective hgp hScard).1
  funext k
  let k' : T := ⟨k.1, Finset.mem_of_mem_erase k.2⟩
  dsimp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sum]
  have hsplit : ∑ i : T, inner ℝ (u k.1) (baryCoord hgp hT i y • simplexVert hgp hT i) =
      ∑ i : T, (baryCoord hgp hT i y * (inner ℝ (u k.1) (simplexVert hgp hT i) - b k.1) +
        baryCoord hgp hT i y * b k.1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]; ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, simplex_sum_baryCoord hgp hT y, one_mul]
  have hterm : ∀ i : T,
      baryCoord hgp hT i y * (inner ℝ (u k.1) (simplexVert hgp hT i) - b k.1) =
        if i = k' then inner ℝ (u k.1) y - b k.1 else 0 := by
    intro i
    by_cases hik : i = k'
    · subst hik
      simp only [↓reduceIte, baryCoord, simplexAlt, simplexEll]
      have hne := simplexVert_off_plane hgp hT k'
      have hsq := simplexSgn_sq hgp hT k'
      have hsgne : simplexSgn hgp hT k' ≠ 0 := by intro h; rw [h, mul_zero] at hsq; norm_num at hsq
      field_simp [hne, hsgne]
      ring
    · simp only [hik, ↓reduceIte]
      have hne : k.1 ≠ i.1 := fun h => hik (Subtype.ext h.symm)
      have hop := (simplexVert_spec hgp hT i).1 k.1 k'.2 hne
      unfold onPlane at hop
      rw [hop, sub_self, mul_zero]
  simp [hterm]

lemma mem_convexHull_simplex_iff {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) (y : Point d) :
    y ∈ convexHull ℝ (Set.range (simplexVert hgp hT)) ↔ ∀ i : T, 0 ≤ simplexEll hgp hT i y := by
  constructor
  · intro hy i
    have hsub : Set.range (simplexVert hgp hT) ⊆ {z : Point d | 0 ≤ simplexEll hgp hT i z} := by
      rintro _ ⟨j, rfl⟩
      rw [Set.mem_setOf_eq, simplexEll_vert]
      split_ifs
      · exact le_of_lt (simplexAlt_pos hgp hT i)
      · exact le_rfl
    have hconv : Convex ℝ {z : Point d | 0 ≤ simplexEll hgp hT i z} := by
      intro x hx z hz p q hp hq hpq
      simp only [Set.mem_setOf_eq, simplexEll] at hx hz ⊢
      have hlin : inner ℝ (u i.1) (p • x + q • z) - b i.1 =
          p * (inner ℝ (u i.1) x - b i.1) + q * (inner ℝ (u i.1) z - b i.1) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc p * inner ℝ (u i.1) x + q * inner ℝ (u i.1) z - b i.1
            = p * inner ℝ (u i.1) x + q * inner ℝ (u i.1) z - (p + q) * b i.1 := by rw [hpq, one_mul]
          _ = _ := by ring
      rw [hlin]
      have : simplexSgn hgp hT i * (p * (inner ℝ (u i.1) x - b i.1) + q * (inner ℝ (u i.1) z - b i.1)) =
          p * (simplexSgn hgp hT i * (inner ℝ (u i.1) x - b i.1)) +
          q * (simplexSgn hgp hT i * (inner ℝ (u i.1) z - b i.1)) := by ring
      rw [this]
      exact add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hz)
    exact convexHull_min hsub hconv hy
  · intro hy
    have hw0 : ∀ i ∈ (Finset.univ : Finset T), 0 ≤ baryCoord hgp hT i y := fun i _ =>
      div_nonneg (hy i) (le_of_lt (simplexAlt_pos hgp hT i))
    have hw1 : ∑ i ∈ (Finset.univ : Finset T), baryCoord hgp hT i y = 1 :=
      simplex_sum_baryCoord hgp hT y
    have hmem : ∀ i ∈ (Finset.univ : Finset T),
        simplexVert hgp hT i ∈ Set.range (simplexVert hgp hT) := fun i _ => ⟨i, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull Finset.univ hw0 (by rw [hw1]; exact zero_lt_one) hmem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, simplex_baryCoord_repr] at hcm
    exact hcm

lemma ball_subset_simplex_iff {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1)
    (x : Point d) {r : ℝ} (hr : 0 < r) :
    Metric.ball x r ⊆ convexHull ℝ (Set.range (simplexVert hgp hT)) ↔
      ∀ i : T, r ≤ simplexEll hgp hT i x := by
  constructor
  · intro hsub i
    by_contra hlt
    push_neg at hlt
    let ε : ℝ := min (r / 2) ((r - simplexEll hgp hT i x) / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_lt : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let y : Point d := x - (r - ε) • (simplexSgn hgp hT i • u i.1)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub_eq : y - x = -((r - ε) • (simplexSgn hgp hT i • u i.1)) := by
        dsimp only [y]; abel
      rw [hsub_eq, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        Real.norm_eq_abs, abs_simplexSgn, hu i.1]
      linarith
    have hy_ell := (mem_convexHull_simplex_iff hgp hT y).1 (hsub hy_ball) i
    have hcalc : simplexEll hgp hT i y = simplexEll hgp hT i x - (r - ε) := by
      unfold simplexEll
      dsimp only [y]
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu i.1, one_pow, mul_one]
      have hsq := simplexSgn_sq hgp hT i
      nlinarith
    have hε_le : ε ≤ (r - simplexEll hgp hT i x) / 2 := min_le_right _ _
    linarith
  · intro hge y hy
    rw [mem_convexHull_simplex_iff]
    intro i
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcs : |inner ℝ (u i.1) (y - x)| ≤ r := by
      have h1 := abs_real_inner_le_norm (u i.1) (y - x)
      rw [hu i.1, one_mul] at h1
      linarith
    have hlin : simplexEll hgp hT i y =
        simplexEll hgp hT i x + simplexSgn hgp hT i * inner ℝ (u i.1) (y - x) := by
      unfold simplexEll; rw [inner_sub_right]; ring
    have habs : |simplexSgn hgp hT i * inner ℝ (u i.1) (y - x)| ≤ r := by
      rw [abs_mul, abs_simplexSgn, one_mul]; exact hcs
    have hlb : -r ≤ simplexSgn hgp hT i * inner ℝ (u i.1) (y - x) := (abs_le.mp habs).1
    have := hge i
    linarith

lemma isInball_iff {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1)
    (x : Point d) (r : ℝ) :
    isInball u b T x r ↔ 0 < r ∧ ∀ i : T, simplexEll hgp hT i x = r := by
  constructor
  · rintro ⟨hr, hdist, verts, hverts, hball⟩
    have hveq : verts = simplexVert hgp hT := by
      funext i
      exact (simplexVert_spec hgp hT i).2 (verts i) (hverts i)
    subst hveq
    have hge := (ball_subset_simplex_iff hu hgp hT x hr).1 hball
    refine ⟨hr, fun i => ?_⟩
    have hdi := hdist i.1 i.2
    unfold planeDistance at hdi
    have habs : |simplexEll hgp hT i x| = r := by
      unfold simplexEll; rw [abs_mul, abs_simplexSgn, one_mul]; exact hdi
    have hgei := hge i
    rw [abs_of_nonneg (by linarith)] at habs
    exact habs
  · rintro ⟨hr, hell⟩
    refine ⟨hr, ?_, simplexVert hgp hT, fun i => (simplexVert_spec hgp hT i).1, ?_⟩
    · intro i hi
      unfold planeDistance
      have h1 := hell ⟨i, hi⟩
      unfold simplexEll at h1
      have h2 : |simplexSgn hgp hT ⟨i, hi⟩ * (inner ℝ (u i) x - b i)| = r := by
        rw [h1, abs_of_pos hr]
      rwa [abs_mul, abs_simplexSgn, one_mul] at h2
    · exact (ball_subset_simplex_iff hu hgp hT x hr).2 (fun i => le_of_eq (hell i).symm)

/-- The canonical inradius of the simplex `T`. -/
noncomputable def inballRadius {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) : ℝ :=
  (∑ i : T, (simplexAlt hgp hT i)⁻¹)⁻¹

/-- The canonical incenter of the simplex `T`. -/
noncomputable def inballCenter {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) : Point d :=
  ∑ i : T, (inballRadius hgp hT / simplexAlt hgp hT i) • simplexVert hgp hT i

lemma inballRadius_pos {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) :
    0 < inballRadius hgp hT := by
  unfold inballRadius
  rw [inv_pos]
  have hTne : (Finset.univ : Finset T).Nonempty := by
    have : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := this
    exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (simplexAlt_pos hgp hT i)) hTne

lemma inball_exists_unique {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hgp : AffGP u b) {T : Finset (Fin n)} (hT : T.card = d + 1) :
    isInball u b T (inballCenter hgp hT) (inballRadius hgp hT) ∧
      ∀ x r, isInball u b T x r → x = inballCenter hgp hT ∧ r = inballRadius hgp hT := by
  have hrpos := inballRadius_pos hgp hT
  have hsum_pos : 0 < ∑ i : T, (simplexAlt hgp hT i)⁻¹ := by
    have hTne : (Finset.univ : Finset T).Nonempty := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (simplexAlt_pos hgp hT i)) hTne
  have hsum_w : ∑ i : T, inballRadius hgp hT / simplexAlt hgp hT i = 1 := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum, inballRadius]
    exact inv_mul_cancel₀ (ne_of_gt hsum_pos)
  have hex : isInball u b T (inballCenter hgp hT) (inballRadius hgp hT) := by
    rw [isInball_iff hu hgp hT]
    refine ⟨hrpos, fun j => ?_⟩
    unfold simplexEll inballCenter
    rw [inner_sum]
    have hcalc : inner ℝ (u j.1) (∑ i : T, (inballRadius hgp hT / simplexAlt hgp hT i) • simplexVert hgp hT i) - b j.1 =
        ∑ i : T, (inballRadius hgp hT / simplexAlt hgp hT i) * (inner ℝ (u j.1) (simplexVert hgp hT i) - b j.1) := by
      rw [inner_sum]
      calc (∑ i : T, inner ℝ (u j.1) ((inballRadius hgp hT / simplexAlt hgp hT i) • simplexVert hgp hT i)) - b j.1
          = (∑ i : T, (inballRadius hgp hT / simplexAlt hgp hT i) * inner ℝ (u j.1) (simplexVert hgp hT i)) -
              (∑ i : T, inballRadius hgp hT / simplexAlt hgp hT i) * b j.1 := by
                rw [hsum_w, one_mul]
                congr 1; exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
        _ = ∑ i : T, (inballRadius hgp hT / simplexAlt hgp hT i) * (inner ℝ (u j.1) (simplexVert hgp hT i) - b j.1) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
    rw [← inner_sum, hcalc, Finset.mul_sum]
    have hterm : ∀ i : T,
        simplexSgn hgp hT j * ((inballRadius hgp hT / simplexAlt hgp hT i) *
          (inner ℝ (u j.1) (simplexVert hgp hT i) - b j.1)) =
        if j = i then inballRadius hgp hT else 0 := by
      intro i
      have h1 : simplexSgn hgp hT j * ((inballRadius hgp hT / simplexAlt hgp hT i) *
          (inner ℝ (u j.1) (simplexVert hgp hT i) - b j.1)) =
          (inballRadius hgp hT / simplexAlt hgp hT i) * simplexEll hgp hT j (simplexVert hgp hT i) := by
        unfold simplexEll; ring
      rw [h1, simplexEll_vert]
      split_ifs with hji
      · subst hji; exact div_mul_cancel₀ _ (ne_of_gt (simplexAlt_pos hgp hT j))
      · ring
    simp [hterm]
  refine ⟨hex, fun x r hxr => ?_⟩
  rw [isInball_iff hu hgp hT] at hxr
  have h1 := simplex_sum_baryCoord hgp hT x
  have hreq : r = inballRadius hgp hT := by
    have : r * (∑ i : T, (simplexAlt hgp hT i)⁻¹) = 1 := by
      rw [Finset.mul_sum]
      calc ∑ i : T, r * (simplexAlt hgp hT i)⁻¹
          = ∑ i : T, baryCoord hgp hT i x := by
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold baryCoord; rw [hxr.2 i, div_eq_mul_inv]
        _ = 1 := h1
    unfold inballRadius
    exact eq_inv_of_mul_eq_one_left this
  refine ⟨?_, hreq⟩
  rw [← simplex_baryCoord_repr hgp hT x]
  unfold inballCenter
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold baryCoord; rw [hxr.2 i, hreq]

/-! ### Section 2: Zaslavsky's Theorem for Bounded Cells -/

def signVal (s : Bool) : ℝ := if s then 1 else -1

lemma signVal_sq (s : Bool) : signVal s * signVal s = 1 := by
  cases s <;> norm_num [signVal]

lemma abs_signVal (s : Bool) : |signVal s| = 1 := by
  cases s <;> norm_num [signVal]

def cellOpen {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) : Set (Point d) :=
  {x | ∀ i, 0 < signVal (σ i) * (inner ℝ (u i) x - b i)}

def cellClosed {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) : Set (Point d) :=
  {x | ∀ i, 0 ≤ signVal (σ i) * (inner ℝ (u i) x - b i)}

def IsBoundedCell {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) : Prop :=
  (cellOpen u b σ).Nonempty ∧ Bornology.IsBounded (cellOpen u b σ)

lemma isOpen_cellOpen {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) :
    IsOpen (cellOpen u b σ) := by
  have heq : cellOpen u b σ = ⋂ i : Fin n, {x : Point d | 0 < signVal (σ i) * (inner ℝ (u i) x - b i)} := by
    ext x; simp [cellOpen]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_const.mul ((continuous_const.inner continuous_id).sub continuous_const))

lemma isClosed_cellClosed {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) :
    IsClosed (cellClosed u b σ) := by
  have heq : cellClosed u b σ = ⋂ i : Fin n, {x : Point d | 0 ≤ signVal (σ i) * (inner ℝ (u i) x - b i)} := by
    ext x; simp [cellClosed]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_const.mul ((continuous_const.inner continuous_id).sub continuous_const))

lemma convex_cellOpen {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (σ : Fin n → Bool) :
    Convex ℝ (cellOpen u b σ) := by
  intro x hx y hy p q hp hq hpq i
  have hx' := hx i; have hy' := hy i
  have hlin : signVal (σ i) * (inner ℝ (u i) (p • x + q • y) - b i) =
      p * (signVal (σ i) * (inner ℝ (u i) x - b i)) +
      q * (signVal (σ i) * (inner ℝ (u i) y - b i)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc signVal (σ i) * (p * inner ℝ (u i) x + q * inner ℝ (u i) y - b i)
        = signVal (σ i) * (p * inner ℝ (u i) x + q * inner ℝ (u i) y - (p + q) * b i) := by
            rw [hpq, one_mul]
      _ = _ := by ring
  rw [hlin]
  by_cases hp0 : p = 0
  · subst hp0; have hq1 : q = 1 := by linarith
    subst hq1; simp [hy']
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm hp0)) hx')
      (mul_nonneg hq (le_of_lt hy'))

/-- Recession cone characterization of boundedness for a nonempty open polyhedron. -/
lemma isBounded_cellOpen_iff {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ} {σ : Fin n → Bool}
    (hne : (cellOpen u b σ).Nonempty) :
    Bornology.IsBounded (cellOpen u b σ) ↔
      ∀ w : Point d, (∀ i, 0 ≤ signVal (σ i) * inner ℝ (u i) w) → w = 0 := by
  constructor
  · intro hbd w hw
    by_contra hne0
    obtain ⟨x, hx⟩ := hne
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
    obtain ⟨R, hR⟩ := hbd
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hne0
    let t : ℝ := (|R| + ‖x‖ + 1) / ‖w‖
    have ht : 0 ≤ t := div_nonneg (by positivity) (le_of_lt hwn)
    have hmem : x + t • w ∈ cellOpen u b σ := by
      intro i
      have hxi := hx i
      have hwi := hw i
      have : signVal (σ i) * (inner ℝ (u i) (x + t • w) - b i) =
          signVal (σ i) * (inner ℝ (u i) x - b i) + t * (signVal (σ i) * inner ℝ (u i) w) := by
        rw [inner_add_right, real_inner_smul_right]; ring
      rw [this]
      exact add_pos_of_pos_of_nonneg hxi (mul_nonneg ht hwi)
    have hle := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    have htri : ‖t • w‖ - ‖x‖ ≤ ‖x + t • w‖ := by
      have h1 : (x + t • w) + (-x) = t • w := by abel
      have h2 := norm_add_le (x + t • w) (-x)
      rw [h1, norm_neg] at h2
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at htri
    have htw : t * ‖w‖ = |R| + ‖x‖ + 1 := div_mul_cancel₀ _ (ne_of_gt hwn)
    have hRle : R ≤ |R| := le_abs_self R
    linarith
  · intro hrec
    by_contra hunb
    have hseq : ∀ k : ℕ, ∃ x ∈ cellOpen u b σ, (k : ℝ) + 1 ≤ ‖x‖ := by
      intro k
      by_contra hall
      push_neg at hall
      apply hunb
      rw [Metric.isBounded_iff_subset_closedBall 0]
      exact ⟨(k : ℝ) + 1, fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt (hall x hx)⟩
    choose xs hxs_mem hxs_norm using hseq
    let ws : ℕ → Point d := fun k => (‖xs k‖)⁻¹ • xs k
    have hws_sph : ∀ k, ws k ∈ Metric.sphere (0 : Point d) 1 := by
      intro k
      rw [Metric.mem_sphere, dist_zero_right]
      have hpos : 0 < ‖xs k‖ := lt_of_lt_of_le (by positivity) (hxs_norm k)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    have hcomp : IsCompact (Metric.sphere (0 : Point d) 1) := isCompact_sphere 0 1
    obtain ⟨w, hw_sph, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hws_sph
    have hw_ne0 : w ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw_sph; norm_num at hw_sph
    apply hw_ne0
    apply hrec w
    intro i
    have hlim : Filter.Tendsto (fun k => signVal (σ i) * inner ℝ (u i) (ws (φ k))) Filter.atTop
        (𝓝 (signVal (σ i) * inner ℝ (u i) w)) :=
      (continuous_const.mul (continuous_const.inner continuous_id)).continuousAt.tendsto.comp hφ_tend
    have h0lim : Filter.Tendsto (fun k => signVal (σ i) * b i * (‖xs (φ k)‖)⁻¹) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun k => (‖xs (φ k)‖)⁻¹) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos]
        · have hge1 : (k : ℝ) + 1 ≤ ‖xs (φ k)‖ := by
            have h1 := hxs_norm (φ k)
            have h2 : k ≤ φ k := hφ_mono.id_le k
            have h3 : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr h2
            linarith
          have hgeN : ε⁻¹ < ‖xs (φ k)‖ := by
            have h4 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hε) hgeN) hε).mpr hgeN
        · exact inv_pos.mpr (lt_of_lt_of_le (by positivity) (hxs_norm (φ k)))
      simpa using hinv.const_mul (signVal (σ i) * b i)
    have hdiff : Filter.Tendsto
        (fun k => signVal (σ i) * inner ℝ (u i) (ws (φ k)) - signVal (σ i) * b i * (‖xs (φ k)‖)⁻¹)
        Filter.atTop (𝓝 (signVal (σ i) * inner ℝ (u i) w - 0)) := hlim.sub h0lim
    rw [sub_zero] at hdiff
    refine ge_of_tendsto hdiff (Filter.Eventually.of_forall fun k => ?_)
    have hpos : 0 < ‖xs (φ k)‖ := lt_of_lt_of_le (by positivity) (hxs_norm (φ k))
    have hxmem := hxs_mem (φ k) i
    have hrew : signVal (σ i) * inner ℝ (u i) (ws (φ k)) - signVal (σ i) * b i * (‖xs (φ k)‖)⁻¹ =
        (‖xs (φ k)‖)⁻¹ * (signVal (σ i) * (inner ℝ (u i) (xs (φ k)) - b i)) := by
      dsimp only [ws]; rw [real_inner_smul_right]; ring
    rw [hrew]
    exact le_of_lt (mul_pos (inv_pos.mpr hpos) hxmem)

lemma closure_cellOpen_eq_cellClosed {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    {σ : Fin n → Bool} (hne : (cellOpen u b σ).Nonempty) :
    closure (cellOpen u b σ) = cellClosed u b σ := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun x hx i => le_of_lt (hx i)) (isClosed_cellClosed u b σ)
  · intro y hy
    obtain ⟨x₀, hx₀⟩ := hne
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * (‖x₀ - y‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - δ) • y + δ • x₀, ?_, ?_⟩
    · intro i
      have hx' := hx₀ i; have hy' := hy i
      have hlin : signVal (σ i) * (inner ℝ (u i) ((1 - δ) • y + δ • x₀) - b i) =
          (1 - δ) * (signVal (σ i) * (inner ℝ (u i) y - b i)) +
          δ * (signVal (σ i) * (inner ℝ (u i) x₀ - b i)) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc signVal (σ i) * ((1 - δ) * inner ℝ (u i) y + δ * inner ℝ (u i) x₀ - b i)
            = signVal (σ i) * ((1 - δ) * inner ℝ (u i) y + δ * inner ℝ (u i) x₀ - ((1 - δ) + δ) * b i) := by
                ring
          _ = _ := by ring
      rw [hlin]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hy') (mul_pos hδ_pos hx')
    · rw [dist_eq_norm]
      have hsub : y - ((1 - δ) • y + δ • x₀) = -(δ • (x₀ - y)) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hδ_le : δ ≤ ε / (2 * (‖x₀ - y‖ + 1)) := min_le_right _ _
      have h1 : δ * ‖x₀ - y‖ ≤ ε / (2 * (‖x₀ - y‖ + 1)) * ‖x₀ - y‖ :=
        mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
      have h2 : ε / (2 * (‖x₀ - y‖ + 1)) * ‖x₀ - y‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖x₀ - y‖ + 1))]
        nlinarith [norm_nonneg (x₀ - y)]
      linarith

/-- No bounded cells when `n ≤ d` and `0 < d`. -/
lemma not_isBoundedCell_of_le {d n : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : AffGP u b) (hd : 0 < d) (hnd : n ≤ d) (σ : Fin n → Bool) :
    ¬ IsBoundedCell u b σ := by
  rintro ⟨hne, hbd⟩
  have hrec := (isBounded_cellOpen_iff hne).1 hbd
  -- Since n ≤ d, choose a nonzero vector w with inner (u i) w = signVal (σ i) ≥ 0
  -- Actually: if n < d, ker (evalMap u univ) is nontrivial! If n = d, evalMap u univ is bijective!
  by_cases heq : n = d
  · have hbij := evalMap_bijective hgp (T := Finset.univ) (by simpa using heq)
    obtain ⟨w, hw⟩ := hbij.2 (fun i => signVal (σ i.1))
    have hw0 : w = 0 := hrec w fun i => by
      have hi := congrFun hw ⟨i, Finset.mem_univ i⟩
      dsimp [evalMap] at hi
      rw [hi, signVal_sq]; norm_num
    have h0' : Fin.mk 0 (by omega : 0 < n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hi := congrFun hw ⟨⟨0, by omega⟩, h0'⟩
    dsimp [evalMap] at hi
    rw [hw0, inner_zero_right] at hi
    have hsq := signVal_sq (σ ⟨0, by omega⟩)
    rw [← hi, mul_zero] at hsq; norm_num at hsq
  · have hlt : n < d := lt_of_le_of_ne hnd heq
    have hfin1 : Module.finrank ℝ (Point d) = d := by simp [Point]
    have hfin2 : Module.finrank ℝ (↥(Finset.univ : Finset (Fin n)) → ℝ) = n := by simp
    have hnotinj : ¬ Function.Injective (evalMap u Finset.univ) := by
      intro hinj
      have := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
    push_neg at hnotinj
    obtain ⟨w, hwker, hwne⟩ := hnotinj
    apply hwne
    apply hrec w
    intro i
    have hi : inner ℝ (u i) w = 0 := congrFun hwker ⟨i, Finset.mem_univ i⟩
    rw [hi, mul_zero]

/-- Base case `d = 1` of Zaslavsky's bounded-cell count. -/
lemma card_boundedCells_one {n : ℕ} {u : Fin n → Point 1} {b : Fin n → ℝ}
    (hgp : AffGP u b) :
    (Finset.univ.filter (fun σ : Fin n → Bool => IsBoundedCell u b σ)).card =
      if n = 0 then 0 else (n - 1).choose 1 := by
  by_cases hn0 : n = 0
  · subst hn0; simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    exact not_isBoundedCell_of_le hgp (by norm_num) (by norm_num) σ
  · simp only [hn0, ↓reduceIte, Nat.choose_one_right]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hu0 : ∀ i : Fin n, u i 0 ≠ 0 := by
      intro i h0
      have hne := u_ne_zero hgp (by norm_num) hn1 i
      apply hne; ext j; fin_cases j; exact h0
    let c : Fin n → ℝ := fun i => b i / u i 0
    have hc_inj : Function.Injective c := by
      intro i j hij
      by_contra hne
      apply hgp.2 {i, j} (Finset.card_pair hne)
      let x : Point 1 := WithLp.toLp 2 (fun _ => c i)
      refine ⟨x, fun k hk => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · unfold onPlane
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp [x, c]; exact div_mul_cancel₀ _ (hu0 k)
      · unfold onPlane
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp [x]; rw [hij]; dsimp [c]; exact div_mul_cancel₀ _ (hu0 k)
    -- Orient each hyperplane by whether u i 0 > 0
    let orient : Fin n → Bool := fun i => decide (0 < u i 0)
    -- Map each σ to the adjusted sign vector τ i = (σ i == orient i), where true means x 0 > c i
    let adj : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun σ i => (σ i == orient i)
        invFun := fun τ i => (τ i == orient i)
        left_inv := fun σ => by funext i; cases h1 : σ i <;> cases h2 : orient i <;> simp [h1, h2]
        right_inv := fun τ => by funext i; cases h1 : τ i <;> cases h2 : orient i <;> simp [h1, h2] }
    have hcell_adj : ∀ (σ : Fin n → Bool) (x : Point 1),
        x ∈ cellOpen u b σ ↔ ∀ i, if adj σ i then c i < x 0 else x 0 < c i := by
      intro σ x
      constructor <;> intro h i
      · have hi := h i
        rw [PiLp.inner_apply, Fin.sum_univ_one] at hi
        simp only [RCLike.inner_apply, conj_trivial] at hi
        dsimp [adj, orient, c, signVal] at hi ⊢
        by_cases hu : 0 < u i 0
        · simp only [hu, decide_true]
          cases hsi : σ i
          · simp [hsi] at hi ⊢
            rw [lt_div_iff₀ hu]; linarith
          · simp [hsi] at hi ⊢
            rw [div_lt_iff₀ hu]; linarith
        · have hneg : u i 0 < 0 := lt_of_le_of_ne (not_lt.mp hu) (hu0 i)
          simp only [hu, decide_false]
          cases hsi : σ i
          · simp [hsi] at hi ⊢
            rw [div_lt_iff_of_neg hneg]; linarith
          · simp [hsi] at hi ⊢
            rw [lt_div_iff_of_neg hneg]; linarith
      · have hi := h i
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [RCLike.inner_apply, conj_trivial]
        dsimp [adj, orient, c, signVal] at hi ⊢
        by_cases hu : 0 < u i 0
        · simp only [hu, decide_true] at hi
          cases hsi : σ i
          · simp [hsi] at hi ⊢
            rw [lt_div_iff₀ hu] at hi; linarith
          · simp [hsi] at hi ⊢
            rw [div_lt_iff₀ hu] at hi; linarith
        · have hneg : u i 0 < 0 := lt_of_le_of_ne (not_lt.mp hu) (hu0 i)
          simp only [hu, decide_false] at hi
          cases hsi : σ i
          · simp [hsi] at hi ⊢
            rw [div_lt_iff_of_neg hneg] at hi; linarith
          · simp [hsi] at hi ⊢
            rw [lt_div_iff_of_neg hneg] at hi; linarith
    -- Sort the values c i using orderIsoOfFin on the image Finset
    let S : Finset ℝ := Finset.univ.image c
    have hScard : S.card = n := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
    let e : Fin n ≃o S := S.orderIsoOfFin hScard
    -- A threshold k : Fin (n - 1) defines τ_k(i) = decide (c i ≤ (e ⟨k, _⟩).1)
    let f : Fin (n - 1) → (Fin n → Bool) := fun k =>
      adj.symm (fun i => decide (c i ≤ (e ⟨k.1, by omega⟩).1))
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      have h1 := congrArg adj h
      simp only [f, Equiv.apply_symm_apply] at h1
      by_contra hne
      have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := lt_or_gt_of_ne (fun heq => hne (Fin.ext heq))
      rcases hlt_or with hlt | hlt
      · have hmem : (e ⟨k₂.1, by omega⟩).1 ∈ S := (e ⟨k₂.1, by omega⟩).2
        rw [Finset.mem_image] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        have hv := congrFun h1 i
        rw [hi] at hv
        have hlt_e : (e ⟨k₁.1, by omega⟩).1 < (e ⟨k₂.1, by omega⟩).1 :=
          e.strictMono (by exact hlt)
        simp only [le_refl, decide_true, show ¬ ((e ⟨k₂.1, by omega⟩).1 ≤ (e ⟨k₁.1, by omega⟩).1) by linarith,
          decide_false] at hv
        cases hv
      · have hmem : (e ⟨k₁.1, by omega⟩).1 ∈ S := (e ⟨k₁.1, by omega⟩).2
        rw [Finset.mem_image] at hmem
        obtain ⟨i, _, hi⟩ := hmem
        have hv := congrFun h1 i
        rw [hi] at hv
        have hlt_e : (e ⟨k₂.1, by omega⟩).1 < (e ⟨k₁.1, by omega⟩).1 :=
          e.strictMono (by exact hlt)
        simp only [le_refl, decide_true, show ¬ ((e ⟨k₁.1, by omega⟩).1 ≤ (e ⟨k₂.1, by omega⟩).1) by linarith,
          decide_false] at hv
        cases hv
    have hf_eq : Finset.univ.filter (fun σ : Fin n → Bool => IsBoundedCell u b σ) =
        Finset.univ.image f := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨x₀, hx₀⟩, hbd⟩
        have hx₀' := (hcell_adj σ x₀).1 hx₀
        -- Both true and false must occur in adj σ, else unbounded
        have hexT : ∃ i, adj σ i = true := by
          by_contra hall
          push_neg at hall
          rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
          obtain ⟨R, hR⟩ := hbd
          let y : Point 1 := WithLp.toLp 2 (fun _ => min (x₀ 0) (-|R| - 1))
          have hy : y ∈ cellOpen u b σ := by
            rw [hcell_adj]
            intro i
            have hi := hx₀' i
            have hfi : adj σ i = false := Bool.eq_false_iff.mpr (hall i)
            simp only [hfi, Bool.false_eq_true, ↓reduceIte] at hi ⊢
            exact lt_of_le_of_lt (min_le_left _ _) hi
          have hle := hR hy
          rw [Metric.mem_closedBall, dist_zero_right] at hle
          have hyn : |y 0| ≤ ‖y‖ := by
            have := PiLp.norm_apply_le y (0 : Fin 1)
            simpa [Real.norm_eq_abs] using this
          have hyle : y 0 ≤ -|R| - 1 := min_le_right _ _
          have hRle : R ≤ |R| := le_abs_self R
          have : |y 0| = -(y 0) := abs_of_neg (by linarith [abs_nonneg R])
          linarith
        have hexF : ∃ i, adj σ i = false := by
          by_contra hall
          push_neg at hall
          rw [Metric.isBounded_iff_subset_closedBall 0] at hbd
          obtain ⟨R, hR⟩ := hbd
          let y : Point 1 := WithLp.toLp 2 (fun _ => max (x₀ 0) (|R| + 1))
          have hy : y ∈ cellOpen u b σ := by
            rw [hcell_adj]
            intro i
            have hi := hx₀' i
            have hti : adj σ i = true := by cases h : adj σ i; exact absurd h (hall i); rfl
            simp only [hti, ↓reduceIte] at hi ⊢
            exact lt_of_lt_of_le hi (le_max_left _ _)
          have hle := hR hy
          rw [Metric.mem_closedBall, dist_zero_right] at hle
          have hyn : |y 0| ≤ ‖y‖ := by
            have := PiLp.norm_apply_le y (0 : Fin 1)
            simpa [Real.norm_eq_abs] using this
          have hyge : |R| + 1 ≤ y 0 := le_max_right _ _
          have hRle : R ≤ |R| := le_abs_self R
          have : |y 0| = y 0 := abs_of_pos (by linarith [abs_nonneg R])
          linarith
        let Tset : Finset (Fin n) := Finset.univ.filter (fun i => adj σ i = true)
        have hTne : Tset.Nonempty := by obtain ⟨i, hi⟩ := hexT; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨iMax, hiMax_mem, hiMax_ge⟩ := Tset.exists_max_image c hTne
        have hciMax_mem : c iMax ∈ S := Finset.mem_image.mpr ⟨iMax, Finset.mem_univ _, rfl⟩
        let idx : Fin n := e.symm ⟨c iMax, hciMax_mem⟩
        have hidx_val : (e idx).1 = c iMax := by simp [idx]
        have hidx_lt : idx.1 < n - 1 := by
          obtain ⟨jF, hjF⟩ := hexF
          have hjF_gt : c iMax < c jF := by
            have h1 := hx₀' iMax; have h2 := hx₀' jF
            have hiMaxT : adj σ iMax = true := (Finset.mem_filter.mp hiMax_mem).2
            simp only [hiMaxT, ↓reduceIte] at h1
            simp only [hjF, Bool.false_eq_true, ↓reduceIte] at h2
            linarith
          have hj_mem : c jF ∈ S := Finset.mem_image.mpr ⟨jF, Finset.mem_univ _, rfl⟩
          let jdx : Fin n := e.symm ⟨c jF, hj_mem⟩
          have hjdx_val : (e jdx).1 = c jF := by simp [jdx]
          have hlt_ij : idx < jdx := by
            have hlt_e : e idx < e jdx := Subtype.coe_lt_coe.mp (by rw [hidx_val, hjdx_val]; exact hjF_gt)
            exact e.lt_iff_lt.mp hlt_e
          omega
        refine ⟨⟨idx.1, hidx_lt⟩, ?_⟩
        apply adj.injective
        simp only [f, Equiv.apply_symm_apply]
        funext i
        have he_eq : (e ⟨idx.1, by omega⟩).1 = c iMax := by simpa using hidx_val
        rw [he_eq]
        cases hsi : adj σ i
        · simp only [decide_eq_false_iff_not, not_le]
          have h1 := hx₀' iMax; have h2 := hx₀' i
          have hiMaxT : adj σ iMax = true := (Finset.mem_filter.mp hiMax_mem).2
          simp only [hiMaxT, ↓reduceIte] at h1
          simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h2
          linarith
        · simp only [decide_eq_true_eq]
          exact hiMax_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩)
      · rintro ⟨k, rfl⟩
        let a : ℝ := (e ⟨k.1, by omega⟩).1
        let a' : ℝ := (e ⟨k.1 + 1, by omega⟩).1
        have ha_lt : a < a' := e.strictMono (by exact Nat.lt_succ_self k.1)
        refine ⟨⟨WithLp.toLp 2 (fun _ => (a + a') / 2), ?_⟩, ?_⟩
        · rw [hcell_adj]
          intro i
          simp only [f, Equiv.apply_symm_apply]
          by_cases hci : c i ≤ (e ⟨k.1, by omega⟩).1
          · simp only [hci, decide_true, ↓reduceIte]; dsimp [a]; linarith
          · simp only [hci, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hci_mem : c i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            let j := e.symm ⟨c i, hci_mem⟩
            have hj_gt : (⟨k.1, by omega⟩ : Fin n) < j := by
              have hj_eq : (e j).1 = c i := by simp [j]
              have hlt_e : e ⟨k.1, by omega⟩ < e j :=
                Subtype.coe_lt_coe.mp (by rw [hj_eq]; exact lt_of_not_ge hci)
              exact e.lt_iff_lt.mp hlt_e
            have hj_ge : (⟨k.1 + 1, by omega⟩ : Fin n) ≤ j := hj_gt
            have ha'_le : a' ≤ c i := by
              have h1 : (e ⟨k.1 + 1, by omega⟩).1 ≤ (e j).1 := e.monotone hj_ge
              simpa [a', j] using h1
            dsimp [a, a']; linarith
        · rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨max |a| |a'|, fun x hx => ?_⟩
          have hx' := (hcell_adj _ x).1 hx
          have ha_mem : a ∈ S := (e ⟨k.1, by omega⟩).2
          have ha'_mem : a' ∈ S := (e ⟨k.1 + 1, by omega⟩).2
          rw [Finset.mem_image] at ha_mem ha'_mem
          obtain ⟨i₁, _, hi₁⟩ := ha_mem
          obtain ⟨i₂, _, hi₂⟩ := ha'_mem
          have h1 := hx' i₁; have h2 := hx' i₂
          simp only [f, Equiv.apply_symm_apply, hi₁, hi₂] at h1 h2
          dsimp only [a, a'] at h1 h2
          simp only [le_refl, decide_true, ↓reduceIte] at h1
          simp only [show ¬ ((e ⟨k.1 + 1, by omega⟩).1 ≤ (e ⟨k.1, by omega⟩).1) by exact not_le.mpr ha_lt,
            decide_false, Bool.false_eq_true, ↓reduceIte] at h2
          rw [Metric.mem_closedBall, dist_zero_right]
          have hnorm : ‖x‖ = |x 0| := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
          rw [hnorm, abs_le]
          constructor
          · have : -max |a| |a'| ≤ -|a| := neg_le_neg (le_max_left _ _)
            have : -|a| ≤ a := neg_abs_le a
            linarith
          · have : a' ≤ |a'| := le_abs_self a'
            have : |a'| ≤ max |a| |a'| := le_max_right _ _
            linarith
    rw [hf_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Zaslavsky's theorem: an affine general-position arrangement of `n` hyperplanes in `ℝ^d`
(`d ≥ 1`) has `(n - 1).choose d` bounded cells (and `0` if `n = 0`). -/
theorem card_boundedCells :
    ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ) (u : Fin n → Point d) (b : Fin n → ℝ),
      AffGP u b →
      (Finset.univ.filter (fun σ : Fin n → Bool => IsBoundedCell u b σ)).card =
        if n = 0 then 0 else (n - 1).choose d := by
  intro d hd
  induction d with
  | zero => omega
  | succ d' ihd =>
    by_cases hd0 : d' = 0
    · subst hd0
      intro n u b hgp
      exact card_boundedCells_one hgp
    · have hd'_pos : 1 ≤ d' := Nat.pos_of_ne_zero hd0
      intro n
      induction n with
      | zero =>
        intro u b hgp
        simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _
        exact not_isBoundedCell_of_le hgp (by omega) (by omega) σ
      | succ n ihn =>
        intro u b hgp
        by_cases hnd : n + 1 ≤ d' + 1
        · have hch : n.choose (d' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hch,
            Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro σ _
          exact not_isBoundedCell_of_le hgp (by omega) hnd σ
        · have hge : d' + 1 ≤ n := by omega
          -- Split off the last hyperplane H_last = {⟨u_last, x⟩ = b_last}
          let u' : Fin n → Point (d' + 1) := fun i => u i.castSucc
          let b' : Fin n → ℝ := fun i => b i.castSucc
          let uL : Point (d' + 1) := u (Fin.last n)
          let bL : ℝ := b (Fin.last n)
          have hgp' : AffGP u' b' := by
            refine ⟨fun T hT => ?_, fun T hT => ?_⟩
            · obtain ⟨x, hx, hu⟩ := hgp.1 (T.map Fin.castSuccEmb) (by simpa using hT)
              refine ⟨x, fun i hi => hx _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩), fun y hy => hu y ?_⟩
              intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hy i hi
            · rintro ⟨x, hx⟩
              apply hgp.2 (T.map Fin.castSuccEmb) (by simpa using hT)
              refine ⟨x, fun j hj => ?_⟩
              rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hx i hi
          have huL_ne0 : uL ≠ 0 := u_ne_zero hgp (by omega) (by omega) (Fin.last n)
          -- Isometric parameterization of H_last by Point d'
          let W : Submodule ℝ (Point (d' + 1)) := (Submodule.span ℝ ({uL} : Set (Point (d' + 1))))ᗮ
          have hfinW : Module.finrank ℝ W = d' := by
            have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({uL} : Set (Point (d' + 1))))
            have h2 : Module.finrank ℝ (Submodule.span ℝ ({uL} : Set (Point (d' + 1)))) = 1 :=
              finrank_span_singleton huL_ne0
            have h3 : Module.finrank ℝ (Point (d' + 1)) = d' + 1 := by simp [Point]
            change Module.finrank ℝ (Submodule.span ℝ ({uL} : Set (Point (d' + 1))))ᗮ = d'
            omega
          let eW : W ≃ₗᵢ[ℝ] Point d' :=
            ((stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq (by simp [hfinW]))).repr
          let Φ : Point d' →ₗᵢ[ℝ] Point (d' + 1) := W.subtypeₗᵢ.comp eW.symm.toLinearIsometry
          have hΦ_orth : ∀ y : Point d', inner ℝ uL (Φ y) = 0 := by
            intro y
            have hm : Φ y ∈ W := (eW.symm y).2
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
            exact hm
          have hΦ_range : ∀ v : Point (d' + 1), inner ℝ uL v = 0 → ∃! y : Point d', Φ y = v := by
            intro v hv
            have hvW : v ∈ W := by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hv
            refine ⟨eW ⟨v, hvW⟩, ?_, fun y hy => ?_⟩
            · dsimp [Φ]; simp
            · have : eW.symm y = ⟨v, hvW⟩ := Subtype.ext hy
              rw [← this, eW.apply_symm_apply]
          let x₀ : Point (d' + 1) := (bL / ‖uL‖ ^ 2) • uL
          have hx₀_on : inner ℝ uL x₀ = bL := by
            dsimp only [x₀]
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr huL_ne0))
          let φ : Point d' → Point (d' + 1) := fun y => x₀ + Φ y
          have hφ_on : ∀ y, onPlane uL (φ y) bL := by
            intro y; unfold onPlane; dsimp only [φ]
            rw [inner_add_right, hx₀_on, hΦ_orth, add_zero]
          have hφ_bij : ∀ x : Point (d' + 1), onPlane uL x bL → ∃! y : Point d', φ y = x := by
            intro x hx
            have horth : inner ℝ uL (x - x₀) = 0 := by
              rw [inner_sub_right, hx, hx₀_on, sub_self]
            obtain ⟨y, hy, huniq⟩ := hΦ_range (x - x₀) horth
            refine ⟨y, by dsimp only [φ]; rw [hy, add_sub_cancel], fun y' hy' => huniq y' ?_⟩
            dsimp only [φ] at hy'; exact eq_sub_of_add_eq' hy'
          -- Induced arrangement on Point d'
          let uInd : Fin n → Point d' := fun i => Φ.toLinearMap.adjoint (u' i)
          let bInd : Fin n → ℝ := fun i => b' i - inner ℝ (u' i) x₀
          have hind_lin : ∀ (i : Fin n) (y : Point d'),
              inner ℝ (uInd i) y = inner ℝ (u' i) (Φ y) := fun i y => by
            dsimp only [uInd]
            rw [LinearMap.adjoint_inner_left]
            rfl
          have hind_eq : ∀ (i : Fin n) (y : Point d'),
              inner ℝ (uInd i) y - bInd i = inner ℝ (u' i) (φ y) - b' i := fun i y => by
            dsimp only [bInd, φ]
            rw [hind_lin, inner_add_right]; ring
          have hgpInd : AffGP uInd bInd := by
            refine ⟨fun T hT => ?_, fun T hT => ?_⟩
            · let T' : Finset (Fin (n + 1)) := insert (Fin.last n) (T.map Fin.castSuccEmb)
              have hnotmem : Fin.last n ∉ T.map Fin.castSuccEmb := by
                simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
                intro i _ h; exact Fin.castSucc_ne_last i h
              have hT'card : T'.card = d' + 1 := by
                rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hT]
              obtain ⟨x, hx, huniq⟩ := hgp.1 T' hT'card
              have hxL : onPlane uL x bL := hx (Fin.last n) (Finset.mem_insert_self _ _)
              obtain ⟨y, hy, hyuniq⟩ := hφ_bij x hxL
              refine ⟨y, fun i hi => ?_, fun y' hy' => ?_⟩
              · unfold onPlane
                have h1 := hx i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
                have h2 := hind_eq i y
                rw [hy] at h2
                unfold onPlane at h1
                dsimp only [u', b'] at h2
                linarith
              · apply hyuniq
                apply huniq (φ y')
                intro j hj
                rw [Finset.mem_insert] at hj
                rcases hj with rfl | hj
                · exact hφ_on y'
                · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
                  have h1 := hy' i hi
                  have h2 := hind_eq i y'
                  unfold onPlane at h1 ⊢
                  dsimp only [Fin.castSuccEmb_apply]
                  dsimp only [u', b'] at h2
                  linarith
            · rintro ⟨y, hy⟩
              let T' : Finset (Fin (n + 1)) := insert (Fin.last n) (T.map Fin.castSuccEmb)
              have hnotmem : Fin.last n ∉ T.map Fin.castSuccEmb := by
                simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
                intro i _ h; exact Fin.castSucc_ne_last i h
              have hT'card : T'.card = d' + 2 := by
                rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hT]
              apply hgp.2 T' hT'card
              refine ⟨φ y, fun j hj => ?_⟩
              rw [Finset.mem_insert] at hj
              rcases hj with rfl | hj
              · exact hφ_on y
              · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
                have h1 := hy i hi
                have h2 := hind_eq i y
                unfold onPlane at h1 ⊢
                dsimp only [Fin.castSuccEmb_apply]
                dsimp only [u', b'] at h2
                linarith
          -- Pointwise counting identity for each τ : Fin n → Bool
          have hfiber : ∀ τ : Fin n → Bool,
              (if IsBoundedCell u b (Fin.snoc τ true) then (1 : ℕ) else 0) +
              (if IsBoundedCell u b (Fin.snoc τ false) then (1 : ℕ) else 0) =
              (if IsBoundedCell u' b' τ then (1 : ℕ) else 0) +
              (if IsBoundedCell uInd bInd τ then (1 : ℕ) else 0) := by
            intro τ
            have hmemP : ∀ (s : Bool) (x : Point (d' + 1)),
                x ∈ cellOpen u b (Fin.snoc τ s) ↔
                  x ∈ cellOpen u' b' τ ∧ 0 < signVal s * (inner ℝ uL x - bL) := by
              intro s x
              constructor
              · intro hx
                refine ⟨fun i => ?_, ?_⟩
                · simpa [u', b', Fin.snoc_castSucc] using hx i.castSucc
                · simpa [uL, bL, Fin.snoc_last] using hx (Fin.last n)
              · rintro ⟨hx', hxL⟩ j
                refine Fin.lastCases ?_ ?_ j
                · simpa [uL, bL, Fin.snoc_last] using hxL
                · intro i; simpa [u', b', Fin.snoc_castSucc] using hx' i
            have hmemInd : ∀ y : Point d',
                y ∈ cellOpen uInd bInd τ ↔ φ y ∈ cellOpen u' b' τ := by
              intro y; constructor <;> intro hy i
              · have := hy i; rwa [hind_eq i y] at this
              · have := hy i; rwa [← hind_eq i y] at this
            have hrecEq : ∀ (s : Bool) (w : Point (d' + 1)),
                (∀ j, 0 ≤ signVal ((Fin.snoc τ s : Fin (n + 1) → Bool) j) * inner ℝ (u j) w) ↔
                  (∀ i, 0 ≤ signVal (τ i) * inner ℝ (u' i) w) ∧
                  0 ≤ signVal s * inner ℝ uL w := by
              intro s w
              constructor
              · intro hw
                refine ⟨fun i => ?_, ?_⟩
                · simpa [u', Fin.snoc_castSucc] using hw i.castSucc
                · simpa [uL, Fin.snoc_last] using hw (Fin.last n)
              · rintro ⟨hw', hwL⟩ j
                refine Fin.lastCases ?_ ?_ j
                · simpa [uL, Fin.snoc_last] using hwL
                · intro i; simpa [u', Fin.snoc_castSucc] using hw' i
            -- First check whether cellOpen u' b' τ is empty
            by_cases hPne : (cellOpen u' b' τ).Nonempty
            · -- Check whether cellOpen uInd bInd τ is nonempty
              by_cases hIndNe : (cellOpen uInd bInd τ).Nonempty
              · -- Both P⁺ and P⁻ are nonempty!
                obtain ⟨y₀, hy₀⟩ := hIndNe
                have hφy₀ : φ y₀ ∈ cellOpen u' b' τ := (hmemInd y₀).1 hy₀
                have hopenP := isOpen_cellOpen u' b' τ
                rw [Metric.isOpen_iff] at hopenP
                obtain ⟨ε, hε, hball⟩ := hopenP (φ y₀) hφy₀
                let tε : ℝ := ε / (2 * ‖uL‖)
                have htε : 0 < tε := div_pos hε (by positivity)
                have hφ0 : inner ℝ uL (φ y₀) = bL := hφ_on y₀
                have hpos_ne : (cellOpen u b (Fin.snoc τ true)).Nonempty := by
                  refine ⟨φ y₀ + tε • uL, (hmemP true _).2 ⟨hball ?_, ?_⟩⟩
                  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, abs_of_pos htε]
                    have : tε * ‖uL‖ = ε / 2 := by
                      dsimp only [tε]; field_simp [norm_ne_zero_iff.mpr huL_ne0]
                    linarith
                  · simp only [signVal, ↓reduceIte, one_mul, inner_add_right, real_inner_smul_right,
                      real_inner_self_eq_norm_sq, hφ0, add_sub_cancel_left]
                    exact mul_pos htε (pow_pos (norm_pos_iff.mpr huL_ne0) 2)
                have hneg_ne : (cellOpen u b (Fin.snoc τ false)).Nonempty := by
                  refine ⟨φ y₀ - tε • uL, (hmemP false _).2 ⟨hball ?_, ?_⟩⟩
                  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                      Real.norm_eq_abs, abs_of_pos htε]
                    have : tε * ‖uL‖ = ε / 2 := by
                      dsimp only [tε]; field_simp [norm_ne_zero_iff.mpr huL_ne0]
                    linarith
                  · simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul, inner_sub_right,
                      real_inner_smul_right, real_inner_self_eq_norm_sq, hφ0]
                    have hmul : 0 < tε * ‖uL‖ ^ 2 := mul_pos htε (pow_pos (norm_pos_iff.mpr huL_ne0) 2)
                    linarith
                -- Now split on boundedness of P and P_ind via recession cones!
                by_cases hPbd : Bornology.IsBounded (cellOpen u' b' τ)
                · -- P bounded => P⁺, P⁻, P_ind all bounded!
                  have h1 : IsBoundedCell u b (Fin.snoc τ true) :=
                    ⟨hpos_ne, hPbd.subset fun x hx => ((hmemP true x).1 hx).1⟩
                  have h2 : IsBoundedCell u b (Fin.snoc τ false) :=
                    ⟨hneg_ne, hPbd.subset fun x hx => ((hmemP false x).1 hx).1⟩
                  have h3 : IsBoundedCell u' b' τ := ⟨hPne, hPbd⟩
                  have h4 : IsBoundedCell uInd bInd τ := by
                    refine ⟨⟨y₀, hy₀⟩, (isBounded_cellOpen_iff ⟨y₀, hy₀⟩).2 fun w hw => ?_⟩
                    have hΦw0 : Φ w = 0 := (isBounded_cellOpen_iff hPne).1 hPbd (Φ w) fun i => by
                      rw [← hind_lin i w]; exact hw i
                    exact Φ.injective (by rw [hΦw0, map_zero])
                  simp [h1, h2, h3, h4]
                · -- P unbounded
                  have h3 : ¬ IsBoundedCell u' b' τ := fun h => hPbd h.2
                  by_cases hIndBd : Bornology.IsBounded (cellOpen uInd bInd τ)
                  · -- P unbounded, P_ind bounded => EXACTLY ONE of P⁺, P⁻ is bounded!
                    have h4 : IsBoundedCell uInd bInd τ := ⟨⟨y₀, hy₀⟩, hIndBd⟩
                    have hrecP := (isBounded_cellOpen_iff hPne).not.mp hPbd
                    push_neg at hrecP
                    obtain ⟨w₁, hw₁_rec, hw₁_ne⟩ := hrecP
                    -- No nonzero vector in Rec(P) can be orthogonal to uL
                    have hno_orth : ∀ w : Point (d' + 1),
                        (∀ i, 0 ≤ signVal (τ i) * inner ℝ (u' i) w) →
                        inner ℝ uL w = 0 → w = 0 := by
                      intro w hw horth
                      obtain ⟨y, hy, _⟩ := hΦ_range w horth
                      have hy0 : y = 0 := (isBounded_cellOpen_iff ⟨y₀, hy₀⟩).1 hIndBd y fun i => by
                        rw [hind_lin i y, hy]; exact hw i
                      rw [← hy, hy0, map_zero]
                    have hw₁_nz : inner ℝ uL w₁ ≠ 0 := fun h => hw₁_ne (hno_orth w₁ hw₁_rec h)
                    -- Every nonzero vector in Rec(P) has the SAME strict sign of inner uL w as w₁!
                    have hsame_sign : ∀ w : Point (d' + 1),
                        (∀ i, 0 ≤ signVal (τ i) * inner ℝ (u' i) w) →
                        w ≠ 0 → 0 < inner ℝ uL w₁ * inner ℝ uL w := by
                      intro w hw hwne
                      have hw_nz : inner ℝ uL w ≠ 0 := fun h => hwne (hno_orth w hw h)
                      by_contra hle
                      push_neg at hle
                      have hlt : inner ℝ uL w₁ * inner ℝ uL w < 0 :=
                        lt_of_le_of_ne hle (mul_ne_zero hw₁_nz hw_nz)
                      -- Combine |inner uL w| • w₁ + |inner uL w₁| • w ∈ Rec(P) ∩ uLᗮ
                      let a : ℝ := |inner ℝ uL w|
                      let c : ℝ := |inner ℝ uL w₁|
                      have ha : 0 < a := abs_pos.mpr hw_nz
                      have hc : 0 < c := abs_pos.mpr hw₁_nz
                      let z : Point (d' + 1) := a • w₁ + c • w
                      have hz_rec : ∀ i, 0 ≤ signVal (τ i) * inner ℝ (u' i) z := by
                        intro i
                        dsimp only [z]
                        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                        have : signVal (τ i) * (a * inner ℝ (u' i) w₁ + c * inner ℝ (u' i) w) =
                            a * (signVal (τ i) * inner ℝ (u' i) w₁) + c * (signVal (τ i) * inner ℝ (u' i) w) := by ring
                        rw [this]
                        exact add_nonneg (mul_nonneg (le_of_lt ha) (hw₁_rec i))
                          (mul_nonneg (le_of_lt hc) (hw i))
                      have hz_orth : inner ℝ uL z = 0 := by
                        dsimp only [z]
                        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                        rcases lt_or_gt_of_ne hw₁_nz with h1 | h1
                        · have h2 : 0 < inner ℝ uL w := by nlinarith
                          dsimp only [a, c]
                          rw [abs_of_pos h2, abs_of_neg h1]; ring
                        · have h2 : inner ℝ uL w < 0 := by nlinarith
                          dsimp only [a, c]
                          rw [abs_of_neg h2, abs_of_pos h1]; ring
                      have hz0 : z = 0 := hno_orth z hz_rec hz_orth
                      -- Then w = -(a/c) • w₁, so BOTH w₁ and -w₁ are in Rec(P), hence ⟨u' i, w₁⟩ = 0 for all i!
                      have hw_eq : w = -(a / c) • w₁ := by
                        have h1 : c • w = -(a • w₁) := eq_neg_of_add_eq_zero_right hz0
                        calc w = c⁻¹ • (c • w) := by rw [inv_smul_smul₀ (ne_of_gt hc)]
                          _ = c⁻¹ • (-(a • w₁)) := by rw [h1]
                          _ = -(a / c) • w₁ := by rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
                      have hall0 : ∀ i : Fin n, inner ℝ (u' i) w₁ = 0 := by
                        intro i
                        have h1 := hw₁_rec i
                        have h2 := hw i
                        rw [hw_eq, real_inner_smul_right] at h2
                        have hac : 0 < a / c := div_pos ha hc
                        have h3 : signVal (τ i) * (-(a / c) * inner ℝ (u' i) w₁) =
                            -(a / c) * (signVal (τ i) * inner ℝ (u' i) w₁) := by ring
                        rw [h3] at h2
                        have h4 : signVal (τ i) * inner ℝ (u' i) w₁ = 0 := by nlinarith
                        have hsq := signVal_sq (τ i)
                        have h5 : signVal (τ i) * (signVal (τ i) * inner ℝ (u' i) w₁) = 0 := by
                          rw [h4, mul_zero]
                        rw [← mul_assoc, hsq, one_mul] at h5
                        exact h5
                      -- Contradicts injectivity of evalMap u' T on any (d'+1)-subset T ⊆ Fin n!
                      obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq
                        (s := (Finset.univ : Finset (Fin n))) (n := d' + 1)
                        (by rw [Finset.card_univ, Fintype.card_fin]; exact hge)
                      have hbij := evalMap_bijective hgp' hTcard
                      apply hw₁_ne
                      apply hbij.1
                      funext j
                      simp [evalMap, hall0 j.1]
                    rcases lt_or_gt_of_ne hw₁_nz with h1 | h1
                    · -- inner uL w₁ < 0 => P⁻ unbounded, P⁺ bounded!
                      have hpos_bd : IsBoundedCell u b (Fin.snoc τ true) := by
                        refine ⟨hpos_ne, (isBounded_cellOpen_iff hpos_ne).2 fun w hw => ?_⟩
                        rw [hrecEq] at hw
                        by_contra hwne
                        have hs := hsame_sign w hw.1 hwne
                        simp only [signVal, ↓reduceIte, one_mul] at hw
                        nlinarith
                      have hneg_unb : ¬ IsBoundedCell u b (Fin.snoc τ false) := by
                        intro h
                        have h0 := (isBounded_cellOpen_iff hneg_ne).1 h.2 w₁ ((hrecEq false w₁).2
                          ⟨hw₁_rec, by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith⟩)
                        exact hw₁_ne h0
                      simp [hpos_bd, hneg_unb, h3, h4]
                    · -- inner uL w₁ > 0 => P⁺ unbounded, P⁻ bounded!
                      have hpos_unb : ¬ IsBoundedCell u b (Fin.snoc τ true) := by
                        intro h
                        have h0 := (isBounded_cellOpen_iff hpos_ne).1 h.2 w₁ ((hrecEq true w₁).2
                          ⟨hw₁_rec, by simp only [signVal, ↓reduceIte]; linarith⟩)
                        exact hw₁_ne h0
                      have hneg_bd : IsBoundedCell u b (Fin.snoc τ false) := by
                        refine ⟨hneg_ne, (isBounded_cellOpen_iff hneg_ne).2 fun w hw => ?_⟩
                        rw [hrecEq] at hw
                        by_contra hwne
                        have hs := hsame_sign w hw.1 hwne
                        simp only [signVal, Bool.false_eq_true, ↓reduceIte] at hw
                        nlinarith
                      simp [hpos_unb, hneg_bd, h3, h4]
                  · -- P unbounded, P_ind unbounded => BOTH P⁺ and P⁻ unbounded!
                    have h4 : ¬ IsBoundedCell uInd bInd τ := fun h => hIndBd h.2
                    have hrecInd := (isBounded_cellOpen_iff ⟨y₀, hy₀⟩).not.mp hIndBd
                    push_neg at hrecInd
                    obtain ⟨w, hw, hwne⟩ := hrecInd
                    have hΦne : Φ w ≠ 0 := fun h0 => hwne (Φ.injective (by rw [h0, map_zero]))
                    have hΦrec : ∀ i, 0 ≤ signVal (τ i) * inner ℝ (u' i) (Φ w) := fun i => by
                      rw [← hind_lin i w]; exact hw i
                    have hpos_unb : ¬ IsBoundedCell u b (Fin.snoc τ true) := fun h =>
                      hΦne ((isBounded_cellOpen_iff hpos_ne).1 h.2 (Φ w) ((hrecEq true (Φ w)).2
                        ⟨hΦrec, by rw [hΦ_orth w, mul_zero]⟩))
                    have hneg_unb : ¬ IsBoundedCell u b (Fin.snoc τ false) := fun h =>
                      hΦne ((isBounded_cellOpen_iff hneg_ne).1 h.2 (Φ w) ((hrecEq false (Φ w)).2
                        ⟨hΦrec, by rw [hΦ_orth w, mul_zero]⟩))
                    simp [hpos_unb, hneg_unb, h3, h4]
              · -- P nonempty, P_ind empty => P lies strictly on one side of H_last!
                have h4 : ¬ IsBoundedCell uInd bInd τ := fun h => hIndNe h.1
                -- Cannot have both P⁺ and P⁻ nonempty (else segment crosses H_last)
                have hnotboth : ¬ ((cellOpen u b (Fin.snoc τ true)).Nonempty ∧
                    (cellOpen u b (Fin.snoc τ false)).Nonempty) := by
                  rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
                  have h1 := (hmemP true x₁).1 hx₁
                  have h2 := (hmemP false x₂).1 hx₂
                  simp only [signVal, ↓reduceIte, one_mul, Bool.false_eq_true, neg_one_mul] at h1 h2
                  let a₁ : ℝ := inner ℝ uL x₁ - bL
                  let a₂ : ℝ := bL - inner ℝ uL x₂
                  have ha₁ : 0 < a₁ := h1.2
                  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
                  let t : ℝ := a₂ / (a₁ + a₂)
                  have ht0 : 0 ≤ t := div_nonneg (le_of_lt ha₂) (by linarith)
                  have ht1 : 0 ≤ 1 - t := by
                    have : 1 - t = a₁ / (a₁ + a₂) := by dsimp [t]; field_simp [show a₁ + a₂ ≠ 0 by linarith]; ring
                    rw [this]; exact div_nonneg (le_of_lt ha₁) (by linarith)
                  let xm : Point (d' + 1) := t • x₁ + (1 - t) • x₂
                  have hxmP : xm ∈ cellOpen u' b' τ := convex_cellOpen u' b' τ h1.1 h2.1 ht0 ht1 (by ring)
                  have hxmL : onPlane uL xm bL := by
                    unfold onPlane; dsimp only [xm]
                    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
                    dsimp only [t, a₁, a₂]
                    have hden : inner ℝ uL x₁ - bL + (bL - inner ℝ uL x₂) ≠ 0 := by linarith
                    field_simp [hden]
                    ring
                  obtain ⟨y, hy, _⟩ := hφ_bij xm hxmL
                  exact hIndNe ⟨y, (hmemInd y).2 (by rw [hy]; exact hxmP)⟩
                obtain ⟨x₀', hx₀'⟩ := hPne
                have hne_bL : inner ℝ uL x₀' ≠ bL := by
                  intro heq
                  obtain ⟨y, hy, _⟩ := hφ_bij x₀' heq
                  exact hIndNe ⟨y, (hmemInd y).2 (by rw [hy]; exact hx₀')⟩
                rcases lt_or_gt_of_ne hne_bL with hlt | hgt
                · -- x₀' ∈ P⁻, so P⁺ = ∅ and P⁻ = P
                  have hneg_ne : (cellOpen u b (Fin.snoc τ false)).Nonempty :=
                    ⟨x₀', (hmemP false x₀').2 ⟨hx₀', by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith⟩⟩
                  have hpos_emp : ¬ (cellOpen u b (Fin.snoc τ true)).Nonempty := fun h => hnotboth ⟨h, hneg_ne⟩
                  have hneg_eq : cellOpen u b (Fin.snoc τ false) = cellOpen u' b' τ := by
                    ext x; rw [hmemP false x]; constructor
                    · exact And.left
                    · intro hx
                      refine ⟨hx, ?_⟩
                      have hnx : inner ℝ uL x ≠ bL := by
                        intro heq; obtain ⟨y, hy, _⟩ := hφ_bij x heq
                        exact hIndNe ⟨y, (hmemInd y).2 (by rw [hy]; exact hx)⟩
                      rcases lt_or_gt_of_ne hnx with h1 | h1
                      · simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith
                      · exact absurd ⟨x, (hmemP true x).2 ⟨hx, by simp only [signVal, ↓reduceIte]; linarith⟩⟩ hpos_emp
                  have h1 : ¬ IsBoundedCell u b (Fin.snoc τ true) := fun h => hpos_emp h.1
                  have h2 : IsBoundedCell u b (Fin.snoc τ false) ↔ IsBoundedCell u' b' τ := by
                    unfold IsBoundedCell; rw [hneg_eq]
                  simp [h1, h2, h4]
                · -- x₀' ∈ P⁺, so P⁻ = ∅ and P⁺ = P
                  have hpos_ne : (cellOpen u b (Fin.snoc τ true)).Nonempty :=
                    ⟨x₀', (hmemP true x₀').2 ⟨hx₀', by simp only [signVal, ↓reduceIte]; linarith⟩⟩
                  have hneg_emp : ¬ (cellOpen u b (Fin.snoc τ false)).Nonempty := fun h => hnotboth ⟨hpos_ne, h⟩
                  have hpos_eq : cellOpen u b (Fin.snoc τ true) = cellOpen u' b' τ := by
                    ext x; rw [hmemP true x]; constructor
                    · exact And.left
                    · intro hx
                      refine ⟨hx, ?_⟩
                      have hnx : inner ℝ uL x ≠ bL := by
                        intro heq; obtain ⟨y, hy, _⟩ := hφ_bij x heq
                        exact hIndNe ⟨y, (hmemInd y).2 (by rw [hy]; exact hx)⟩
                      rcases lt_or_gt_of_ne hnx with h1 | h1
                      · exact absurd ⟨x, (hmemP false x).2 ⟨hx, by simp only [signVal, Bool.false_eq_true, ↓reduceIte]; linarith⟩⟩ hneg_emp
                      · simp only [signVal, ↓reduceIte]; linarith
                  have h2 : ¬ IsBoundedCell u b (Fin.snoc τ false) := fun h => hneg_emp h.1
                  have h1 : IsBoundedCell u b (Fin.snoc τ true) ↔ IsBoundedCell u' b' τ := by
                    unfold IsBoundedCell; rw [hpos_eq]
                  simp [h1, h2, h4]
            · -- P empty => P⁺, P⁻, P_ind all empty
              have h1 : ¬ IsBoundedCell u b (Fin.snoc τ true) := fun ⟨⟨x, hx⟩, _⟩ => hPne ⟨x, ((hmemP true x).1 hx).1⟩
              have h2 : ¬ IsBoundedCell u b (Fin.snoc τ false) := fun ⟨⟨x, hx⟩, _⟩ => hPne ⟨x, ((hmemP false x).1 hx).1⟩
              have h3 : ¬ IsBoundedCell u' b' τ := fun h => hPne h.1
              have h4 : ¬ IsBoundedCell uInd bInd τ := fun ⟨⟨y, hy⟩, _⟩ => hPne ⟨φ y, (hmemInd y).1 hy⟩
              simp [h1, h2, h3, h4]
          -- Sum hfiber over all τ : Fin n → Bool
          have hsum_lhs :
              (Finset.univ.filter (fun σ : Fin (n + 1) → Bool => IsBoundedCell u b σ)).card =
              ∑ τ : Fin n → Bool,
                ((if IsBoundedCell u b (Fin.snoc τ true) then (1 : ℕ) else 0) +
                 (if IsBoundedCell u b (Fin.snoc τ false) then (1 : ℕ) else 0)) := by
            rw [Finset.card_filter]
            let eSnoc : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) :=
              { toFun := fun p => Fin.snoc p.1 p.2
                invFun := fun σ => (fun i => σ i.castSucc, σ (Fin.last n))
                left_inv := fun ⟨τ, s⟩ =>
                  Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
                right_inv := fun σ => by
                  funext j
                  refine Fin.lastCases ?_ ?_ j
                  · simp [Fin.snoc_last]
                  · intro i; simp [Fin.snoc_castSucc] }
            rw [← Equiv.sum_comp eSnoc]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun τ _ => ?_
            simp only [eSnoc, Equiv.coe_fn_mk, Fintype.sum_bool]
          rw [hsum_lhs]
          have hsum_eq :
              (∑ τ : Fin n → Bool,
                ((if IsBoundedCell u b (Fin.snoc τ true) then (1 : ℕ) else 0) +
                 (if IsBoundedCell u b (Fin.snoc τ false) then (1 : ℕ) else 0))) =
              (Finset.univ.filter (fun τ : Fin n → Bool => IsBoundedCell u' b' τ)).card +
              (Finset.univ.filter (fun τ : Fin n → Bool => IsBoundedCell uInd bInd τ)).card := by
            simp_rw [hfiber]
            rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
          rw [hsum_eq, ihn u' b' hgp', ihd hd'_pos n uInd bInd hgpInd]
          have hn_ne : n ≠ 0 := by omega
          simp only [hn_ne, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hchoose : (n - 1).choose (d' + 1) + (n - 1).choose d' = n.choose (d' + 1) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
            simp [Nat.choose_succ_succ, add_comm]
          exact hchoose

/-! ### Section 3: Bijection Between Empty Inballs and Bounded Cells -/

def IsEmptyInball {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) (T : Finset (Fin n)) : Prop :=
  T.card = d + 1 ∧ ∃ (x : Point d) (r : ℝ), isInball u b T x r ∧
    ∀ i : Fin n, r ≤ planeDistance (u i) x (b i)

lemma card_emptyInballs {d n : ℕ} (hd : 0 < d) (hnd : d + 1 ≤ n)
    {u : Fin n → Point d} {b : Fin n → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hgp : generalPosition u b) :
    (Finset.univ.filter (fun T : Finset (Fin n) => IsEmptyInball u b T)).card =
      (n - 1).choose d := by
  have hagp : AffGP u b := affGP_of_generalPosition hgp
  rw [← (by
    have h := card_boundedCells d hd n u b hagp
    have hn0 : n ≠ 0 := by omega
    simpa [hn0] using h : (Finset.univ.filter (fun σ : Fin n → Bool => IsBoundedCell u b σ)).card = (n - 1).choose d)]
  -- Build a bijection between empty inballs T and bounded cells σ!
  let cellOf : Finset (Fin n) → (Fin n → Bool) := fun T =>
    if hT : T.card = d + 1 then
      fun i => decide (0 < inner ℝ (u i) (inballCenter hagp hT) - b i)
    else fun _ => false
  -- Show cellOf maps IsEmptyInball into IsBoundedCell, is injective, and surjective!
  have hmaps : ∀ T, IsEmptyInball u b T → IsBoundedCell u b (cellOf T) := by
    intro T ⟨hT, x, r, hxr, hempty⟩
    obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp hT).2 x r hxr
    have hcell_eq : cellOf T = fun i => decide (0 < inner ℝ (u i) (inballCenter hagp hT) - b i) := by
      simp [cellOf, hT]
    have hrpos := inballRadius_pos hagp hT
    have hmem : inballCenter hagp hT ∈ cellOpen u b (cellOf T) := by
      intro i
      rw [hcell_eq]
      have hdi := hempty i
      unfold planeDistance at hdi
      have hne : inner ℝ (u i) (inballCenter hagp hT) - b i ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdi; linarith
      by_cases hpos : 0 < inner ℝ (u i) (inballCenter hagp hT) - b i
      · simp [hpos, signVal]
      · have hneg : inner ℝ (u i) (inballCenter hagp hT) - b i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        simp only [hpos, decide_false, signVal, Bool.false_eq_true, ↓reduceIte]; linarith
    -- Show every point of cellOpen lies in the bounded simplex convexHull (range simplexVert)!
    have hsub_simp : cellOpen u b (cellOf T) ⊆ convexHull ℝ (Set.range (simplexVert hagp hT)) := by
      intro y hy
      rw [mem_convexHull_simplex_iff]
      intro i
      have hxi := ((isInball_iff hu hagp hT _ _).1 hxr).2 i
      have hyi := hy i.1
      rw [hcell_eq] at hyi
      have hsgn_eq : signVal (decide (0 < inner ℝ (u i.1) (inballCenter hagp hT) - b i.1)) =
          simplexSgn hagp hT i := by
        unfold simplexEll at hxi
        by_cases hpos : 0 < inner ℝ (u i.1) (inballCenter hagp hT) - b i.1
        · simp only [hpos, decide_true, signVal, ↓reduceIte]
          unfold simplexSgn at hxi ⊢
          split_ifs at hxi ⊢
          · rfl
          · linarith
        · simp only [hpos, decide_false, signVal, Bool.false_eq_true, ↓reduceIte]
          have hne : inner ℝ (u i.1) (inballCenter hagp hT) - b i.1 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hxi; linarith
          have hneg : inner ℝ (u i.1) (inballCenter hagp hT) - b i.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          unfold simplexSgn at hxi ⊢
          split_ifs at hxi ⊢
          · linarith
          · rfl
      rw [hsgn_eq] at hyi
      exact le_of_lt hyi
    have hbd_simp : Bornology.IsBounded (convexHull ℝ (Set.range (simplexVert hagp hT))) :=
      ((Set.finite_range _).isCompact_convexHull ℝ).isBounded
    exact ⟨⟨inballCenter hagp hT, hmem⟩, hbd_simp.subset hsub_simp⟩
  -- Key helper: for any empty inball T in cell σ, r_T maximizes min_i σ_i(⟨u_i, y⟩ - b_i) over cellClosed σ,
  -- and achieves equality ONLY on T!
  have hinball_max : ∀ (T : Finset (Fin n)) (hT : T.card = d + 1) (σ : Fin n → Bool),
      IsEmptyInball u b T → cellOf T = σ →
      ∀ y ∈ cellClosed u b σ, ∀ r' : ℝ,
        (∀ i : Fin n, r' ≤ signVal (σ i) * (inner ℝ (u i) y - b i)) →
        r' ≤ inballRadius hagp hT ∧
          (r' = inballRadius hagp hT → ∀ i ∈ T, signVal (σ i) * (inner ℝ (u i) y - b i) = inballRadius hagp hT) := by
    intro T hT σ ⟨_, x, r, hxr, hempty⟩ hσ y hy r' hr'
    obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp hT).2 x r hxr
    have hcell_eq : σ = fun i => decide (0 < inner ℝ (u i) (inballCenter hagp hT) - b i) := by
      rw [← hσ]; simp [cellOf, hT]
    have hsgn_eq : ∀ i : T, signVal (σ i.1) = simplexSgn hagp hT i := by
      intro i
      rw [hcell_eq]
      have hxi := ((isInball_iff hu hagp hT _ _).1 hxr).2 i
      have hrpos := inballRadius_pos hagp hT
      unfold simplexEll at hxi
      by_cases hpos : 0 < inner ℝ (u i.1) (inballCenter hagp hT) - b i.1
      · simp only [hpos, decide_true, signVal, ↓reduceIte]
        unfold simplexSgn at hxi ⊢; split_ifs at hxi ⊢; rfl; linarith
      · have hne : inner ℝ (u i.1) (inballCenter hagp hT) - b i.1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hxi; linarith
        have hneg : inner ℝ (u i.1) (inballCenter hagp hT) - b i.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        simp only [hpos, decide_false, signVal, Bool.false_eq_true, ↓reduceIte]
        unfold simplexSgn at hxi ⊢; split_ifs at hxi ⊢; linarith; rfl
    -- Weighted sum identity: ∑_{i ∈ T} (1 / alt i) * σ_i (⟨u_i, y⟩ - b_i) = 1 = ∑_{i ∈ T} (1 / alt i) * r_T
    have hsum_y : ∑ i : T, (simplexAlt hagp hT i)⁻¹ * (signVal (σ i.1) * (inner ℝ (u i.1) y - b i.1)) = 1 := by
      have h1 := simplex_sum_baryCoord hagp hT y
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsgn_eq i]; unfold baryCoord simplexEll; ring
    have hsum_inv : ∑ i : T, (simplexAlt hagp hT i)⁻¹ = (inballRadius hagp hT)⁻¹ := by
      unfold inballRadius; rw [inv_inv]
    have hrpos := inballRadius_pos hagp hT
    have hsum_ge : r' * (inballRadius hagp hT)⁻¹ ≤ 1 := by
      rw [← hsum_y, ← hsum_inv, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm r']
      exact mul_le_mul_of_nonneg_left (hr' i.1) (inv_nonneg.mpr (le_of_lt (simplexAlt_pos hagp hT i)))
    have hr'_le : r' ≤ inballRadius hagp hT := by
      have := mul_le_mul_of_nonneg_right hsum_ge (le_of_lt hrpos)
      rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hrpos), mul_one, one_mul] at this
    refine ⟨hr'_le, fun heq i hi => ?_⟩
    subst heq
    have hdiff0 : ∑ j : T, (simplexAlt hagp hT j)⁻¹ *
        (signVal (σ j.1) * (inner ℝ (u j.1) y - b j.1) - inballRadius hagp hT) = 0 := by
      rw [Finset.sum_congr rfl fun j _ => mul_sub _ _ _, Finset.sum_sub_distrib, hsum_y,
        ← Finset.sum_mul, hsum_inv, inv_mul_cancel₀ (ne_of_gt hrpos), sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset T),
        0 ≤ (simplexAlt hagp hT j)⁻¹ * (signVal (σ j.1) * (inner ℝ (u j.1) y - b j.1) - inballRadius hagp hT) :=
      fun j _ => mul_nonneg (inv_nonneg.mpr (le_of_lt (simplexAlt_pos hagp hT j))) (sub_nonneg.mpr (hr' j.1))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 ⟨i, hi⟩ (Finset.mem_univ _)
    rcases mul_eq_zero.mp hterm0 with hinv0 | hsub0
    · exact absurd hinv0 (inv_ne_zero (ne_of_gt (simplexAlt_pos hagp hT ⟨i, hi⟩)))
    · linarith
  -- Injectivity of cellOf on empty inballs
  have hinj : Set.InjOn cellOf {T | IsEmptyInball u b T} := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := hT₁.1; have h2 := hT₂.1
    let σ := cellOf T₁
    have hσ2 : cellOf T₂ = σ := heq.symm
    have hx₁_cl : inballCenter hagp h1 ∈ cellClosed u b σ :=
      fun i => le_of_lt (by
        have hmem := (hmaps T₁ hT₁).1
        -- actually prove directly
        have hcell1 : σ = fun i => decide (0 < inner ℝ (u i) (inballCenter hagp h1) - b i) := by
          simp [σ, cellOf, h1]
        rw [hcell1]
        obtain ⟨_, x₁, r₁, hx₁r₁, hemp₁⟩ := hT₁
        obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp h1).2 x₁ r₁ hx₁r₁
        have hdi := hemp₁ i; unfold planeDistance at hdi
        have hne : inner ℝ (u i) (inballCenter hagp h1) - b i ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hdi; linarith [inballRadius_pos hagp h1]
        by_cases hpos : 0 < inner ℝ (u i) (inballCenter hagp h1) - b i
        · simp [hpos, signVal]
        · have : inner ℝ (u i) (inballCenter hagp h1) - b i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          simp [hpos, signVal]; linarith)
    have hx₂_cl : inballCenter hagp h2 ∈ cellClosed u b σ :=
      fun i => le_of_lt (by
        have hcell2 : σ = fun i => decide (0 < inner ℝ (u i) (inballCenter hagp h2) - b i) := by
          rw [← hσ2]; simp [cellOf, h2]
        rw [hcell2]
        obtain ⟨_, x₂, r₂, hx₂r₂, hemp₂⟩ := hT₂
        obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp h2).2 x₂ r₂ hx₂r₂
        have hdi := hemp₂ i; unfold planeDistance at hdi
        have hne : inner ℝ (u i) (inballCenter hagp h2) - b i ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hdi; linarith [inballRadius_pos hagp h2]
        by_cases hpos : 0 < inner ℝ (u i) (inballCenter hagp h2) - b i
        · simp [hpos, signVal]
        · have : inner ℝ (u i) (inballCenter hagp h2) - b i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          simp [hpos, signVal]; linarith)
    have hr₁_ge : ∀ i : Fin n, inballRadius hagp h1 ≤ signVal (σ i) * (inner ℝ (u i) (inballCenter hagp h1) - b i) := by
      intro i
      obtain ⟨_, x₁, r₁, hx₁r₁, hemp₁⟩ := hT₁
      obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp h1).2 x₁ r₁ hx₁r₁
      have hdi := hemp₁ i; unfold planeDistance at hdi
      have hnn := hx₁_cl i
      have habs : |signVal (σ i) * (inner ℝ (u i) (inballCenter hagp h1) - b i)| =
          |inner ℝ (u i) (inballCenter hagp h1) - b i| := by rw [abs_mul, abs_signVal, one_mul]
      rw [abs_of_nonneg hnn] at habs; linarith
    have hr₂_ge : ∀ i : Fin n, inballRadius hagp h2 ≤ signVal (σ i) * (inner ℝ (u i) (inballCenter hagp h2) - b i) := by
      intro i
      obtain ⟨_, x₂, r₂, hx₂r₂, hemp₂⟩ := hT₂
      obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp h2).2 x₂ r₂ hx₂r₂
      have hdi := hemp₂ i; unfold planeDistance at hdi
      have hnn := hx₂_cl i
      have habs : |signVal (σ i) * (inner ℝ (u i) (inballCenter hagp h2) - b i)| =
          |inner ℝ (u i) (inballCenter hagp h2) - b i| := by rw [abs_mul, abs_signVal, one_mul]
      rw [abs_of_nonneg hnn] at habs; linarith
    have hle12 := (hinball_max T₂ h2 σ hT₂ hσ2 (inballCenter hagp h1) hx₁_cl (inballRadius hagp h1) hr₁_ge).1
    have hle21 := (hinball_max T₁ h1 σ hT₁ rfl (inballCenter hagp h2) hx₂_cl (inballRadius hagp h2) hr₂_ge).1
    have hreq : inballRadius hagp h1 = inballRadius hagp h2 := le_antisymm hle12 hle21
    have hT₂_on : ∀ i ∈ T₂, planeDistance (u i) (inballCenter hagp h1) (b i) = inballRadius hagp h1 := by
      intro i hi
      have heqi := (hinball_max T₂ h2 σ hT₂ hσ2 (inballCenter hagp h1) hx₁_cl (inballRadius hagp h1) hr₁_ge).2 hreq i hi
      unfold planeDistance
      have habs : |signVal (σ i) * (inner ℝ (u i) (inballCenter hagp h1) - b i)| =
          |inner ℝ (u i) (inballCenter hagp h1) - b i| := by rw [abs_mul, abs_signVal, one_mul]
      rw [← habs, heqi, ← hreq, abs_of_pos (inballRadius_pos hagp h1)]
    -- Both T₁ and T₂ are contained in the sphere-tangency set of (x₁, r₁), which has card ≤ d + 1!
    have hT₁_sub : (T₁ : Set (Fin n)) ⊆ {i : Fin n | planeDistance (u i) (inballCenter hagp h1) (b i) = inballRadius hagp h1} := by
      intro i hi
      exact (inball_exists_unique hu hagp h1).1.2.1 i hi
    have hT₂_sub : (T₂ : Set (Fin n)) ⊆ {i : Fin n | planeDistance (u i) (inballCenter hagp h1) (b i) = inballRadius hagp h1} :=
      fun i hi => hT₂_on i hi
    have hunion_sub : ((T₁ ∪ T₂ : Finset (Fin n)) : Set (Fin n)) ⊆
        {i : Fin n | planeDistance (u i) (inballCenter hagp h1) (b i) = inballRadius hagp h1} := by
      rw [Finset.coe_union]; exact Set.union_subset hT₁_sub hT₂_sub
    have hcard_le : (T₁ ∪ T₂).card ≤ d + 1 := by
      have h1' := Set.ncard_le_ncard hunion_sub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h1'
      exact le_trans h1' (hgp.2.2 (inballCenter hagp h1) (inballRadius hagp h1) (inballRadius_pos hagp h1))
    have hsub12 : T₁ ⊆ T₁ ∪ T₂ := Finset.subset_union_left
    have hsub21 : T₂ ⊆ T₁ ∪ T₂ := Finset.subset_union_right
    have heq1 := Finset.eq_of_subset_of_card_le hsub12 (by omega)
    have heq2 := Finset.eq_of_subset_of_card_le hsub21 (by omega)
    exact heq1.trans heq2.symm
  -- Surjectivity: every bounded cell σ has a maximizing empty inball T with cellOf T = σ!
  have hsurj : ∀ σ, IsBoundedCell u b σ → ∃ T, IsEmptyInball u b T ∧ cellOf T = σ := by
    intro σ ⟨hne, hbd⟩
    have hcomp : IsCompact (cellClosed u b σ) := by
      rw [← closure_cellOpen_eq_cellClosed hne]
      exact hbd.isCompact_closure
    have hcl_ne : (cellClosed u b σ).Nonempty :=
      hne.mono (show cellOpen u b σ ⊆ cellClosed u b σ from fun x hx i => le_of_lt (hx i))
    have hn_pos : (Finset.univ : Finset (Fin n)).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let g : Point d → ℝ := fun x =>
      Finset.univ.inf' hn_pos (fun i => signVal (σ i) * (inner ℝ (u i) x - b i))
    have hg_cont : Continuous g := by
      -- inf' over finite nonempty set of continuous functions is continuous
      have : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
          Continuous (fun x : Point d => S.inf' hS (fun i => signVal (σ i) * (inner ℝ (u i) x - b i))) := by
        intro S
        refine Finset.induction_on S (fun h => absurd h Finset.not_nonempty_empty) ?_
        intro a s ha ih _
        by_cases hs : s.Nonempty
        · have heq : (fun x : Point d => (insert a s).inf' (Finset.insert_nonempty a s)
              (fun i => signVal (σ i) * (inner ℝ (u i) x - b i))) =
              fun x => min (signVal (σ a) * (inner ℝ (u a) x - b a))
                (s.inf' hs (fun i => signVal (σ i) * (inner ℝ (u i) x - b i))) := by
            funext x; exact Finset.inf'_insert hs _
          rw [heq]
          exact (continuous_const.mul ((continuous_const.inner continuous_id).sub continuous_const)).min (ih hs)
        · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
          have h1 : Continuous (fun x : Point d => signVal (σ a) * (inner ℝ (u a) x - b a)) :=
            continuous_const.mul ((continuous_const.inner continuous_id).sub continuous_const)
          convert h1 using 1
          funext x; simp
      exact this Finset.univ hn_pos
    obtain ⟨x, hx_cl, hx_max⟩ := hcomp.exists_isMaxOn hcl_ne hg_cont.continuousOn
    let r : ℝ := g x
    have hr_pos : 0 < r := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_cl : x₀ ∈ cellClosed u b σ := fun i => le_of_lt (hx₀ i)
      have hgx₀ : 0 < g x₀ := (Finset.lt_inf'_iff hn_pos).mpr fun i _ => hx₀ i
      exact lt_of_lt_of_le hgx₀ (hx_max hx₀_cl)
    have hge_r : ∀ i : Fin n, r ≤ signVal (σ i) * (inner ℝ (u i) x - b i) := fun i =>
      Finset.inf'_le _ (Finset.mem_univ i)
    -- Active constraints T = {i | σ_i (⟨u_i, x⟩ - b_i) = r}
    let T : Finset (Fin n) := Finset.univ.filter fun i => signVal (σ i) * (inner ℝ (u i) x - b i) = r
    -- Claim: 0 ∈ convexHull ℝ {signVal (σ i) • u i | i ∈ T}
    let K : Set (Point d) := convexHull ℝ ((fun i : Fin n => signVal (σ i) • u i) '' (T : Set (Fin n)))
    have h0_mem : (0 : Point d) ∈ K := by
      by_contra h0_not
      have hK_comp : IsCompact K := (T.finite_toSet.image _).isCompact_convexHull ℝ
      have hK_conv : Convex ℝ K := convex_convexHull _ _
      obtain ⟨f, s, hfs0, hfsK⟩ := geometric_hahn_banach_point_closed hK_conv hK_comp.isClosed h0_not
      -- Represent f by a vector w ∈ Point d via Riesz representation!
      let w : Point d := (InnerProductSpace.toDual ℝ (Point d)).symm f
      have hw_inner : ∀ v : Point d, inner ℝ w v = f v := fun v => by
        dsimp only [w]; rw [InnerProductSpace.toDual_symm_apply]
      have hs_pos : 0 < s := by have := hfs0; rw [map_zero] at this; exact this
      have hw_pos : ∀ i ∈ T, 0 < signVal (σ i) * inner ℝ (u i) w := by
        intro i hi
        have hmemK : signVal (σ i) • u i ∈ K := subset_convexHull _ _ ⟨i, hi, rfl⟩
        have hgt := hfsK _ hmemK
        rw [← hw_inner, real_inner_comm, real_inner_smul_left] at hgt
        linarith
      -- Move x slightly in direction w to strictly increase g!
      let M : ℝ := (Finset.univ.sup' hn_pos fun i => |inner ℝ (u i) w|) + 1
      have hM_pos : 0 < M := by
        have : 0 ≤ Finset.univ.sup' hn_pos fun i => |inner ℝ (u i) w| :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |inner ℝ (u i) w|) (Finset.mem_univ ⟨0, by omega⟩))
        linarith
      -- Minimum slack on inactive constraints
      let inactive := Finset.univ.filter fun i => i ∉ T
      have hδ_ex : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, r < signVal (σ i) * (inner ℝ (u i) (x + t • w) - b i) := by
        by_cases hI : inactive.Nonempty
        · let slack := inactive.inf' hI fun i => signVal (σ i) * (inner ℝ (u i) x - b i) - r
          have hslack : 0 < slack := by
            rw [Finset.lt_inf'_iff]
            intro i hi
            rw [Finset.mem_filter] at hi
            have hge := hge_r i
            have hne : signVal (σ i) * (inner ℝ (u i) x - b i) ≠ r := by
              intro heq; apply hi.2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
            linarith [lt_of_le_of_ne hge (Ne.symm hne)]
          refine ⟨slack / (2 * M), div_pos hslack (by positivity), fun i => ?_⟩
          have hlin : signVal (σ i) * (inner ℝ (u i) (x + (slack / (2 * M)) • w) - b i) =
              signVal (σ i) * (inner ℝ (u i) x - b i) + (slack / (2 * M)) * (signVal (σ i) * inner ℝ (u i) w) := by
            rw [inner_add_right, real_inner_smul_right]; ring
          rw [hlin]
          by_cases hiT : i ∈ T
          · have heq : signVal (σ i) * (inner ℝ (u i) x - b i) = r := (Finset.mem_filter.mp hiT).2
            rw [heq]
            have := mul_pos (div_pos hslack (by positivity : 0 < 2 * M)) (hw_pos i hiT)
            linarith
          · have hiI : i ∈ inactive := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩
            have h1 : slack ≤ signVal (σ i) * (inner ℝ (u i) x - b i) - r := Finset.inf'_le _ hiI
            have h2 : |signVal (σ i) * inner ℝ (u i) w| ≤ M := by
              rw [abs_mul, abs_signVal, one_mul]
              have := Finset.le_sup' (fun j => |inner ℝ (u j) w|) (Finset.mem_univ i)
              linarith
            have h3 : -M ≤ signVal (σ i) * inner ℝ (u i) w := (abs_le.mp h2).1
            have h4 : (slack / (2 * M)) * (-M) = -slack / 2 := by field_simp [ne_of_gt hM_pos]
            have h5 : -slack / 2 ≤ (slack / (2 * M)) * (signVal (σ i) * inner ℝ (u i) w) := by
              rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (le_of_lt (div_pos hslack (by positivity)))
            linarith
        · refine ⟨1, zero_lt_one, fun i => ?_⟩
          have hiT : i ∈ T := by
            by_contra hni; exact hI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩⟩
          have heq : signVal (σ i) * (inner ℝ (u i) x - b i) = r := (Finset.mem_filter.mp hiT).2
          rw [inner_add_right, real_inner_smul_right, one_mul]
          have hlin : signVal (σ i) * (inner ℝ (u i) x + inner ℝ (u i) w - b i) =
              signVal (σ i) * (inner ℝ (u i) x - b i) + signVal (σ i) * inner ℝ (u i) w := by ring
          rw [hlin, heq]
          linarith [hw_pos i hiT]
      obtain ⟨t, ht, hgt⟩ := hδ_ex
      have hxt_cl : x + t • w ∈ cellClosed u b σ := fun i => le_of_lt (lt_trans hr_pos (hgt i))
      have hgt_g : r < g (x + t • w) := (Finset.lt_inf'_iff hn_pos).mpr fun i _ => hgt i
      exact not_lt_of_ge (hx_max hxt_cl) hgt_g
    -- Write 0 as a convex combination of {signVal (σ i) • u i | i ∈ T}
    dsimp only [K] at h0_mem
    rw [Finset.coe_image.symm, Finset.convexHull_eq] at h0_mem
    obtain ⟨w, hw0, hw1, hcm⟩ := h0_mem
    -- Actually easier: use Set.mem_convexHull_iff or Finset.mem_convexHull'
    -- Wait: h0_mem has centerMass on the image finset; let's pull weights back to T!
    let img := T.image (fun i : Fin n => signVal (σ i) • u i)
    -- Re-derive weights indexed by T directly from hcm
    have hex_lam : ∃ lam : Fin n → ℝ, (∀ i ∈ T, 0 ≤ lam i) ∧ (∑ i ∈ T, lam i = 1) ∧
        ∑ i ∈ T, lam i • (signVal (σ i) • u i) = 0 := by
      -- Map each y ∈ img to a chosen preimage in T
      have hpre : ∀ y ∈ img, ∃ i ∈ T, signVal (σ i) • u i = y := fun y hy => Finset.mem_image.mp hy
      choose pre hpreT hpreEq using hpre
      let lam : Fin n → ℝ := fun i =>
        ∑ y ∈ img.attach, if pre y.1 y.2 = i then w y.1 else 0
      refine ⟨lam, fun i _ => Finset.sum_nonneg fun y _ => by split_ifs; exact hw0 y.1 y.2; exact le_rfl, ?_, ?_⟩
      · calc ∑ i ∈ T, lam i
            = ∑ y ∈ img.attach, ∑ i ∈ T, (if pre y.1 y.2 = i then w y.1 else 0) := Finset.sum_comm
          _ = ∑ y ∈ img.attach, w y.1 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                simp [hpreT y.1 y.2]
          _ = ∑ y ∈ img, w y := Finset.sum_attach img w
          _ = 1 := hw1
      · calc ∑ i ∈ T, lam i • (signVal (σ i) • u i)
            = ∑ i ∈ T, ∑ y ∈ img.attach, (if pre y.1 y.2 = i then w y.1 else 0) • (signVal (σ i) • u i) := by
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
          _ = ∑ y ∈ img.attach, ∑ i ∈ T, (if pre y.1 y.2 = i then w y.1 else 0) • (signVal (σ i) • u i) :=
                Finset.sum_comm
          _ = ∑ y ∈ img.attach, w y.1 • y.1 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                simp only [ite_smul, zero_smul, Finset.sum_ite_eq, hpreT y.1 y.2, ↓reduceIte, hpreEq y.1 y.2]
          _ = ∑ y ∈ img, w y • y := Finset.sum_attach img (fun y => w y • y)
          _ = 0 := by
                rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
                exact hcm
    obtain ⟨lam, hlam0, hlam1, hlamsum⟩ := hex_lam
    -- Show T.card = d + 1 and every lam i > 0!
    have hT_le : T.card ≤ d + 1 := by
      have hsub : (T : Set (Fin n)) ⊆ {i : Fin n | planeDistance (u i) x (b i) = r} := by
        intro i hi
        have heq : signVal (σ i) * (inner ℝ (u i) x - b i) = r := (Finset.mem_filter.mp hi).2
        show |inner ℝ (u i) x - b i| = r
        have habs : |signVal (σ i) * (inner ℝ (u i) x - b i)| = |inner ℝ (u i) x - b i| := by
          rw [abs_mul, abs_signVal, one_mul]
        rw [← habs, heq, abs_of_pos hr_pos]
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h1
      exact le_trans h1 (hgp.2.2 x r hr_pos)
    let supp := T.filter fun i => 0 < lam i
    have hsupp_gt : d < supp.card := by
      by_contra hle
      push_neg at hle
      have hli := linearIndependent_of_card_le hagp hle (by omega)
      rw [Fintype.linearIndependent_iff] at hli
      have hcomb : ∑ i : supp, (lam i.1 * signVal (σ i.1)) • u i.1 = 0 := by
        rw [← hlamsum]
        have h1 : ∑ i ∈ T, lam i • (signVal (σ i) • u i) = ∑ i ∈ supp, (lam i * signVal (σ i)) • u i := by
          rw [← Finset.sum_subset (Finset.filter_subset (fun i => 0 < lam i) T)]
          · refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
          · intro i hiT hni
            have hl0 : lam i = 0 := le_antisymm (not_lt.mp (fun h => hni (Finset.mem_filter.mpr ⟨hiT, h⟩))) (hlam0 i hiT)
            simp [hl0]
        rw [h1, ← Finset.sum_attach supp]
        rfl
      have hall0 := hli (fun i : supp => lam i.1 * signVal (σ i.1)) hcomb
      have hsupp_ne : supp.Nonempty := by
        by_contra hemp
        have h0 : ∑ i ∈ T, lam i = 0 := Finset.sum_eq_zero fun i hi =>
          le_antisymm (not_lt.mp fun h => hemp ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩) (hlam0 i hi)
        linarith
      obtain ⟨i, hi⟩ := hsupp_ne
      have hprod0 := hall0 ⟨i, hi⟩
      have hlpos : 0 < lam i := (Finset.mem_filter.mp hi).2
      have hsq := signVal_sq (σ i)
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · linarith
      · rw [h0, mul_zero] at hsq; norm_num at hsq
    have hsupp_le : supp.card ≤ T.card := Finset.card_filter_le _ _
    have hTcard : T.card = d + 1 := by omega
    have hsupp_eq : supp = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (by omega)
    have hlam_pos : ∀ i ∈ T, 0 < lam i := fun i hi => by
      rw [← hsupp_eq] at hi; exact (Finset.mem_filter.mp hi).2
    -- Prove σ matches simplexSgn on T!
    have hsgn_match : ∀ j : T, signVal (σ j.1) = simplexSgn hagp hTcard j := by
      intro j
      -- Evaluate ∑_{i ∈ T} lam i * σ_i * (⟨u_i, v_j⟩ - b_i) = ∑_{i ∈ T} lam i * σ_i * (⟨u_i, x⟩ - b_i) = r > 0!
      have hconst : ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) (simplexVert hagp hTcard j) - b i)) = r := by
        have hdiff : ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) (simplexVert hagp hTcard j) - b i)) -
            ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) x - b i)) = 0 := by
          rw [← Finset.sum_sub_distrib]
          have hrew : ∑ i ∈ T, (lam i * (signVal (σ i) * (inner ℝ (u i) (simplexVert hagp hTcard j) - b i)) -
              lam i * (signVal (σ i) * (inner ℝ (u i) x - b i))) =
              inner ℝ (∑ i ∈ T, lam i • (signVal (σ i) • u i)) (simplexVert hagp hTcard j - x) := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring
          rw [hrew, hlamsum, inner_zero_left]
        have hsum_x : ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) x - b i)) = r := by
          calc ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) x - b i))
              = ∑ i ∈ T, lam i * r := Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            _ = (∑ i ∈ T, lam i) * r := (Finset.sum_mul _ _ _).symm
            _ = r := by rw [hlam1, one_mul]
        linarith
      have hsingle : ∑ i ∈ T, lam i * (signVal (σ i) * (inner ℝ (u i) (simplexVert hagp hTcard j) - b i)) =
          lam j.1 * (signVal (σ j.1) * (inner ℝ (u j.1) (simplexVert hagp hTcard j) - b j.1)) := by
        rw [Finset.sum_eq_single j.1]
        · intro i hi hne
          have hop := (simplexVert_spec hagp hTcard j).1 i hi hne
          unfold onPlane at hop; rw [hop, sub_self, mul_zero, mul_zero]
        · intro hnot; exact absurd j.2 hnot
      rw [hsingle] at hconst
      have hprod_pos : 0 < signVal (σ j.1) * (inner ℝ (u j.1) (simplexVert hagp hTcard j) - b j.1) := by
        have hlj := hlam_pos j.1 j.2
        nlinarith
      unfold simplexSgn
      by_cases hpos : 0 < inner ℝ (u j.1) (simplexVert hagp hTcard j) - b j.1
      · simp only [hpos, ↓reduceIte]
        cases hσj : σ j.1
        · simp only [hσj, signVal, Bool.false_eq_true, ↓reduceIte] at hprod_pos; linarith
        · rfl
      · simp only [hpos, ↓reduceIte]
        have hne := simplexVert_off_plane hagp hTcard j
        have hneg : inner ℝ (u j.1) (simplexVert hagp hTcard j) - b j.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        cases hσj : σ j.1
        · rfl
        · simp only [hσj, signVal, ↓reduceIte] at hprod_pos; linarith
    have hisInb : isInball u b T x r := by
      rw [isInball_iff hu hagp hTcard]
      refine ⟨hr_pos, fun j => ?_⟩
      unfold simplexEll
      rw [← hsgn_match j]
      exact (Finset.mem_filter.mp j.2).2
    have hemp : ∀ i : Fin n, r ≤ planeDistance (u i) x (b i) := by
      intro i
      unfold planeDistance
      have h1 := hge_r i
      have habs : |signVal (σ i) * (inner ℝ (u i) x - b i)| = |inner ℝ (u i) x - b i| := by
        rw [abs_mul, abs_signVal, one_mul]
      rw [← habs, abs_of_pos (lt_of_lt_of_le hr_pos h1)]
      exact h1
    have hT_empty : IsEmptyInball u b T := ⟨hTcard, x, r, hisInb, hemp⟩
    obtain ⟨hx_eq, hr_eq⟩ := (inball_exists_unique hu hagp hTcard).2 x r hisInb
    refine ⟨T, hT_empty, ?_⟩
    funext i
    simp only [cellOf, hTcard, ↓reduceDIte, ← hx_eq]
    have h1 := hge_r i
    cases hσi : σ i
    · simp only [hσi, signVal, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [decide_eq_false_iff_not, not_lt]; linarith
    · simp only [hσi, signVal, ↓reduceIte] at h1
      simp only [decide_eq_true_eq]; linarith
  exact Finset.card_bij (fun T _ => cellOf T)
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps T (Finset.mem_filter.mp hT).2⟩)
    (fun T₁ hT₁ T₂ hT₂ h => hinj (Finset.mem_filter.mp hT₁).2 (Finset.mem_filter.mp hT₂).2 h)
    (fun σ hσ => by
      obtain ⟨T, hT, heq⟩ := hsurj σ (Finset.mem_filter.mp hσ).2
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, heq⟩)

/-! ### Section 4: Double-Counting & Binomial Inversion for Arbitrary `k` -/

lemma hockey_stick (a m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (a + j).choose j = (a + m + 1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + (m + 1) + 1 = (a + m + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    have h2 : a + m + 1 = a + (m + 1) := by omega
    rw [h2, add_comm]

lemma binom_inversion_identity (n d m : ℕ) (hm : m ≤ n - d - 1) (hnd : d + 1 ≤ n) :
    ∑ k ∈ Finset.range (m + 1), (n - d - 1 - k).choose (m - k) * (n - k - 1).choose d =
      n.choose m * (n - m - 1).choose d := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (n - d - 1 - k).choose (m - k) * (n - k - 1).choose d =
        (n - k - 1).choose (m - k) * (n - m - 1).choose d := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    -- Both sides equal (n-k-1)! / ((m-k)! * d! * (n-d-1-m)!)
    -- Use Nat.choose_mul!
    have h3 : n - k - 1 - (m - k) = n - m - 1 := by omega
    have h4 : n - k - 1 - d = n - d - 1 - k := by omega
    have hL : (n - k - 1).choose (d + (m - k)) * (d + (m - k)).choose d =
        (n - k - 1).choose d * (n - d - 1 - k).choose (m - k) := by
      have := Nat.choose_mul (n := n - k - 1) (k := d + (m - k)) (s := d) (Nat.le_add_right d (m - k))
      simpa [h4, Nat.add_sub_cancel_left] using this
    have hR : (n - k - 1).choose ((m - k) + d) * ((m - k) + d).choose (m - k) =
        (n - k - 1).choose (m - k) * (n - m - 1).choose d := by
      have := Nat.choose_mul (n := n - k - 1) (k := (m - k) + d) (s := m - k) (Nat.le_add_right (m - k) d)
      simpa [h3, Nat.add_sub_cancel_left] using this
    have hcomm : ((m - k) + d).choose (m - k) = (d + (m - k)).choose d := by
      rw [add_comm (m - k) d, Nat.choose_symm_add]
    have hdirect : (n - k - 1).choose d * (n - d - 1 - k).choose (m - k) =
        (n - k - 1).choose (m - k) * (n - m - 1).choose d := by
      rw [← hL, ← hR, add_comm d (m - k), hcomm, add_comm d (m - k)]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  -- Reindex j = m - k
  have hre : ∑ k ∈ Finset.range (m + 1), (n - k - 1).choose (m - k) =
      ∑ j ∈ Finset.range (m + 1), ((n - m - 1) + j).choose j := by
    rw [← Finset.sum_range_reflect (fun j => ((n - m - 1) + j).choose j) (m + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : m + 1 - 1 - k = m - k := by omega
    have h2 : n - m - 1 + (m - k) = n - k - 1 := by omega
    rw [h1, h2]
  rw [hre, hockey_stick]
  have h3 : n - m - 1 + m + 1 = n := by omega
  rw [h3]

lemma generalPosition_sub {d n m : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (hgp : generalPosition u b) (f : Fin m ↪ Fin n) :
    generalPosition (u ∘ f) (b ∘ f) := by
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun x r hr => ?_⟩
  · obtain ⟨x, hx, hu⟩ := hgp.1 (T.map f) (by simpa using hT)
    refine ⟨x, fun i hi => hx _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩), fun y hy => hu y ?_⟩
    intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hy i hi
  · rintro ⟨x, hx⟩
    apply hgp.2.1 (T.map f) (by simpa using hT)
    refine ⟨x, fun j hj => ?_⟩
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hx i hi
  · have hsub : f '' {i : Fin m | planeDistance (u (f i)) x (b (f i)) = r} ⊆
        {j : Fin n | planeDistance (u j) x (b j) = r} := by
      rintro _ ⟨i, hi, rfl⟩; exact hi
    have h1 : ({i : Fin m | planeDistance (u (f i)) x (b (f i)) = r} : Set (Fin m)).ncard =
        (f '' {i : Fin m | planeDistance (u (f i)) x (b (f i)) = r}).ncard :=
      (Set.ncard_image_of_injective _ f.injective).symm
    dsimp only [Function.comp_apply]
    rw [h1]
    exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (hgp.2.2 x r hr)

lemma isInball_sub_iff {d n m : ℕ} {u : Fin n → Point d} {b : Fin n → ℝ}
    (f : Fin m ↪ Fin n) (T : Finset (Fin m)) (x : Point d) (r : ℝ) :
    isInball (u ∘ f) (b ∘ f) T x r ↔ isInball u b (T.map f) x r := by
  unfold isInball
  constructor
  · rintro ⟨hr, hdist, verts, hverts, hball⟩
    refine ⟨hr, ?_, ?_⟩
    · intro j hj; rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩; exact hdist i hi
    · let eT : T ≃ (T.map f) :=
        { toFun := fun i => ⟨f i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
          invFun := fun j => ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩
          left_inv := fun i => by
            apply Subtype.ext; apply f.injective
            exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)).choose_spec.2
          right_inv := fun j => Subtype.ext (Finset.mem_map.mp j.2).choose_spec.2 }
      refine ⟨verts ∘ eT.symm, ?_, ?_⟩
      · intro j k hk hne
        rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
        have hne' : i ≠ (eT.symm j).1 := fun h => hne (by
          have : f (eT.symm j).1 = j.1 := (Finset.mem_map.mp j.2).choose_spec.2
          rw [h, this])
        exact hverts (eT.symm j) i hi hne'
      · have hrg : Set.range (verts ∘ eT.symm) = Set.range verts :=
          Function.Surjective.range_comp eT.symm.surjective verts
        rw [hrg]; exact hball
  · rintro ⟨hr, hdist, verts, hverts, hball⟩
    refine ⟨hr, fun i hi => hdist (f i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩), ?_⟩
    let eT : T ≃ (T.map f) :=
      { toFun := fun i => ⟨f i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        invFun := fun j => ⟨(Finset.mem_map.mp j.2).choose, (Finset.mem_map.mp j.2).choose_spec.1⟩
        left_inv := fun i => by
          apply Subtype.ext; apply f.injective
          exact (Finset.mem_map.mp (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)).choose_spec.2
        right_inv := fun j => Subtype.ext (Finset.mem_map.mp j.2).choose_spec.2 }
    refine ⟨verts ∘ eT, fun i j hj hne => ?_, ?_⟩
    · exact hverts (eT i) (f j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (fun h => hne (f.injective h))
    · have hrg : Set.range (verts ∘ eT) = Set.range verts :=
        Function.Surjective.range_comp eT.surjective verts
      rw [hrg]; exact hball

theorem anps_main : ∀ (d n : ℕ), 0 < d → d + 1 ≤ n →
    ∀ (u : Fin n → Point d) (b : Fin n → ℝ),
    (∀ i, ‖u i‖ = 1) → generalPosition u b → ∀ k ≤ n - d - 1,
    ({T : Finset (Fin n) | T.card = d + 1 ∧
      ∃ (x : Point d) (r : ℝ), isInball u b T x r ∧
        ({i : Fin n | planeDistance (u i) x (b i) < r} : Set (Fin n)).ncard = k} :
          Set (Finset (Fin n))).ncard = (n - k - 1).choose d := by
  intro d n hd hnd u b hu hgp
  have hagp : AffGP u b := affGP_of_generalPosition hgp
  -- Define N(k) cleanly as a Finset card
  let depth (T : Finset (Fin n)) (hT : T.card = d + 1) : ℕ :=
    (Finset.univ.filter fun i : Fin n =>
      planeDistance (u i) (inballCenter hagp hT) (b i) < inballRadius hagp hT).card
  let setK (k : ℕ) : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T => ∃ hT : T.card = d + 1, depth T hT = k
  have hsetK_eq : ∀ k : ℕ,
      ({T : Finset (Fin n) | T.card = d + 1 ∧
        ∃ (x : Point d) (r : ℝ), isInball u b T x r ∧
          ({i : Fin n | planeDistance (u i) x (b i) < r} : Set (Fin n)).ncard = k} :
        Set (Finset (Fin n))).ncard = (setK k).card := by
    intro k
    rw [← Set.ncard_coe_finset]
    congr 1; ext T
    simp only [Set.mem_setOf_eq, Finset.mem_coe, setK, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hT, x, r, hxr, hk⟩
      obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp hT).2 x r hxr
      refine ⟨hT, ?_⟩
      dsimp only [depth]
      rw [← Set.ncard_coe_finset]
      convert hk using 2
      ext i; simp
    · rintro ⟨hT, hdep⟩
      refine ⟨hT, inballCenter hagp hT, inballRadius hagp hT, (inball_exists_unique hu hagp hT).1, ?_⟩
      dsimp only [depth] at hdep
      rw [← hdep, ← Set.ncard_coe_finset]
      congr 1; ext i; simp
  -- Double-counting equation for every m ≤ n - d - 1!
  have hdouble : ∀ m ≤ n - d - 1,
      ∑ k ∈ Finset.range (m + 1), (n - d - 1 - k).choose (m - k) * (setK k).card =
        n.choose m * (n - m - 1).choose d := by
    intro m hm
    -- Set of valid pairs (S, T) where S.card = n - m, T ⊆ S, T.card = d + 1, and T has no planes of S in its open inball
    let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (Finset.univ.powersetCard (n - m) ×ˢ Finset.univ.powersetCard (d + 1)).filter fun p =>
        p.2 ⊆ p.1 ∧ ∃ hT : p.2.card = d + 1,
          ∀ i ∈ p.1, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)
    -- Count P by S first
    have hbyS : P.card = n.choose m * (n - m - 1).choose d := by
      have hpart : P.card = ∑ S ∈ Finset.univ.powersetCard (n - m),
          ((Finset.univ.powersetCard (d + 1)).filter fun T =>
            T ⊆ S ∧ ∃ hT : T.card = d + 1,
              ∀ i ∈ S, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.card_filter]
      rw [hpart]
      have heach : ∀ S ∈ Finset.univ.powersetCard (n - m),
          ((Finset.univ.powersetCard (d + 1)).filter fun T =>
            T ⊆ S ∧ ∃ hT : T.card = d + 1,
              ∀ i ∈ S, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)).card =
          (n - m - 1).choose d := by
        intro S hS
        have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS).2
        let f : Fin (n - m) ↪ Fin n := (S.orderEmbOfFin hScard).toEmbedding
        have hf_range : ∀ j, j ∈ S ↔ ∃ i : Fin (n - m), f i = j := fun j => by
          constructor
          · intro hj
            have h1 : j ∈ Set.range (S.orderEmbOfFin hScard) := by rw [Finset.range_orderEmbOfFin]; exact hj
            rcases h1 with ⟨i, hi⟩; exact ⟨i, hi⟩
          · rintro ⟨i, rfl⟩
            have := Finset.orderEmbOfFin_mem S hScard i
            exact this
        have hgpS := generalPosition_sub hgp f
        have huS : ∀ i : Fin (n - m), ‖(u ∘ f) i‖ = 1 := fun i => hu (f i)
        have hcnt := card_emptyInballs hd (by omega : d + 1 ≤ n - m) huS hgpS
        rw [← hcnt]
        symm
        refine Finset.card_bij (fun (T : Finset (Fin (n - m))) _ => T.map f) ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter] at hT
          obtain ⟨hTcard, x, r, hxr, hemp⟩ := hT.2
          have hTmap_card : (T.map f).card = d + 1 := by rw [Finset.card_map, hTcard]
          have hTmap_sub : T.map f ⊆ S := by
            intro j hj; rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩; exact (hf_range _).2 ⟨i, rfl⟩
          have hxr' : isInball u b (T.map f) x r := (isInball_sub_iff f T x r).1 hxr
          obtain ⟨rfl, rfl⟩ := (inball_exists_unique hu hagp hTmap_card).2 x r hxr'
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTmap_card⟩,
            hTmap_sub, hTmap_card, fun j hj => ?_⟩
          obtain ⟨i, rfl⟩ := (hf_range j).1 hj
          exact hemp i
        · intro T₁ _ T₂ _ h; exact Finset.map_injective f h
        · intro T' hT'
          rw [Finset.mem_filter] at hT'
          obtain ⟨_, hT'sub, hT'card, hemp'⟩ := hT'
          -- Pull T' back along f
          let T : Finset (Fin (n - m)) := Finset.univ.filter fun i => f i ∈ T'
          have hTmap : T.map f = T' := by
            ext j; simp only [Finset.mem_map, T, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hj; obtain ⟨i, rfl⟩ := (hf_range j).1 (hT'sub hj); exact ⟨i, hj, rfl⟩
          have hTcard : T.card = d + 1 := by rw [← Finset.card_map f, hTmap, hT'card]
          have hxrS : isInball (u ∘ f) (b ∘ f) T (inballCenter hagp hT'card) (inballRadius hagp hT'card) := by
            rw [isInball_sub_iff f T, hTmap]
            exact (inball_exists_unique hu hagp hT'card).1
          refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTcard,
            inballCenter hagp hT'card, inballRadius hagp hT'card, hxrS, fun i => hemp' (f i) ((hf_range _).2 ⟨i, rfl⟩)⟩,
            hTmap⟩
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, Nat.choose_symm (by omega : m ≤ n)]
    -- Count P by T second
    have hbyT : P.card = ∑ k ∈ Finset.range (m + 1), (n - d - 1 - k).choose (m - k) * (setK k).card := by
      have hpart : P.card = ∑ T ∈ Finset.univ.powersetCard (d + 1),
          ((Finset.univ.powersetCard (n - m)).filter fun S =>
            T ⊆ S ∧ ∃ hT : T.card = d + 1,
              ∀ i ∈ S, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.card_filter]
      rw [hpart]
      -- Compute fiber size for each T of card d + 1
      have hfiberT : ∀ T (hTm : T ∈ Finset.univ.powersetCard (d + 1)),
          ((Finset.univ.powersetCard (n - m)).filter fun S =>
            T ⊆ S ∧ ∃ hT : T.card = d + 1,
              ∀ i ∈ S, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)).card =
          let hT := (Finset.mem_powersetCard.mp hTm).2
          if depth T hT ≤ m then (n - d - 1 - depth T hT).choose (m - depth T hT) else 0 := by
        intro T hTm
        have hT : T.card = d + 1 := (Finset.mem_powersetCard.mp hTm).2
        let I : Finset (Fin n) := Finset.univ.filter fun i =>
          planeDistance (u i) (inballCenter hagp hT) (b i) < inballRadius hagp hT
        have hTI_disj : Disjoint T I := by
          rw [Finset.disjoint_left]
          intro i hiT hiI
          have h1 : planeDistance (u i) (inballCenter hagp hT) (b i) = inballRadius hagp hT :=
            (inball_exists_unique hu hagp hT).1.2.1 i hiT
          have h2 := (Finset.mem_filter.mp hiI).2
          linarith
        let R : Finset (Fin n) := Finset.univ \ (T ∪ I)
        have hRcard : R.card = n - d - 1 - depth T hT := by
          have h1 : (T ∪ I).card = T.card + I.card := Finset.card_union_of_disjoint hTI_disj
          have h2 : R.card = (Finset.univ : Finset (Fin n)).card - (T ∪ I).card := by
            rw [Finset.card_sdiff, Finset.inter_univ]
          rw [h2, Finset.card_univ, Fintype.card_fin, h1, hT]
          dsimp only [depth, I]; omega
        have hdep_le : depth T hT ≤ n - d - 1 := by
          have h1 := Finset.card_le_univ (T ∪ I)
          rw [Finset.card_union_of_disjoint hTI_disj, hT, Fintype.card_fin] at h1
          dsimp only [depth, I] at h1 ⊢; omega
        -- Valid S are in bijection with subsets A ⊆ R of size (n - m - (d + 1)) via A ↦ T ∪ A!
        have hbij_card : ((Finset.univ.powersetCard (n - m)).filter fun S =>
            T ⊆ S ∧ ∃ hT' : T.card = d + 1,
              ∀ i ∈ S, inballRadius hagp hT' ≤ planeDistance (u i) (inballCenter hagp hT') (b i)).card =
            (R.powersetCard (n - m - (d + 1))).card := by
          refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
          · intro S hS
            rw [Finset.mem_filter] at hS
            have hScard : S.card = n - m := (Finset.mem_powersetCard.mp hS.1).2
            obtain ⟨hTS, _, hemp⟩ := hS.2
            refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hScard, hT]⟩
            intro i hi
            rw [Finset.mem_sdiff] at hi
            rw [Finset.mem_sdiff, Finset.mem_union]
            refine ⟨Finset.mem_univ i, ?_⟩
            rintro (hiT | hiI)
            · exact hi.2 hiT
            · have hlt := (Finset.mem_filter.mp hiI).2
              have hge := hemp i hi.1
              linarith
          · intro S₁ hS₁ S₂ hS₂ heq
            have h1 := (Finset.mem_filter.mp hS₁).2.1
            have h2 := (Finset.mem_filter.mp hS₂).2.1
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
          · intro A hA
            rw [Finset.mem_powersetCard] at hA
            obtain ⟨hAR, hAcard⟩ := hA
            have hTA_disj : Disjoint T A := by
              rw [Finset.disjoint_left]
              intro i hiT hiA
              have hiR := hAR hiA
              rw [Finset.mem_sdiff, Finset.mem_union] at hiR
              exact hiR.2 (Or.inl hiT)
            refine ⟨T ∪ A, ?_, by rw [Finset.union_sdiff_cancel_left hTA_disj]⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.subset_union_left, hT, ?_⟩
            · rw [Finset.card_union_of_disjoint hTA_disj, hT, hAcard]; omega
            · intro i hi
              rw [Finset.mem_union] at hi
              rcases hi with hiT | hiA
              · exact le_of_eq ((inball_exists_unique hu hagp hT).1.2.1 i hiT).symm
              · have hiR := hAR hiA
                rw [Finset.mem_sdiff, Finset.mem_union] at hiR
                have hniI : i ∉ I := fun h => hiR.2 (Or.inr h)
                rw [Finset.mem_filter] at hniI
                exact not_lt.mp fun h => hniI ⟨Finset.mem_univ i, h⟩
        rw [hbij_card, Finset.card_powersetCard, hRcard]
        dsimp only
        by_cases hkm : depth T hT ≤ m
        · simp only [hkm, ↓reduceIte]
          have hsym : n - d - 1 - depth T hT - (m - depth T hT) = n - m - (d + 1) := by omega
          rw [← hsym, Nat.choose_symm (by omega : m - depth T hT ≤ n - d - 1 - depth T hT)]
        · simp only [hkm, ↓reduceIte]
          exact Nat.choose_eq_zero_of_lt (by omega)
      -- Partition Finset.univ.powersetCard (d + 1) by k = depth T hT
      calc ∑ T ∈ Finset.univ.powersetCard (d + 1),
            ((Finset.univ.powersetCard (n - m)).filter fun S =>
              T ⊆ S ∧ ∃ hT : T.card = d + 1,
                ∀ i ∈ S, inballRadius hagp hT ≤ planeDistance (u i) (inballCenter hagp hT) (b i)).card
          = ∑ T ∈ Finset.univ.powersetCard (d + 1),
              ∑ k ∈ Finset.range (m + 1),
                if ∃ hT : T.card = d + 1, depth T hT = k then (n - d - 1 - k).choose (m - k) else 0 := by
            refine Finset.sum_congr rfl fun T hTm => ?_
            rw [hfiberT T hTm]
            have hT : T.card = d + 1 := (Finset.mem_powersetCard.mp hTm).2
            dsimp only
            by_cases hkm : depth T hT ≤ m
            · simp only [hkm, ↓reduceIte]
              rw [Finset.sum_eq_single (depth T hT)]
              · simp [hT]
              · intro k _ hne; simp [hT, hne.symm]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hnot
            · simp only [hkm, ↓reduceIte]
              symm; apply Finset.sum_eq_zero
              intro k hk
              have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              simp only [ite_eq_right_iff]; rintro ⟨_, heq⟩; omega
        _ = ∑ k ∈ Finset.range (m + 1),
              ∑ T ∈ Finset.univ.powersetCard (d + 1),
                if ∃ hT : T.card = d + 1, depth T hT = k then (n - d - 1 - k).choose (m - k) else 0 :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range (m + 1), (n - d - 1 - k).choose (m - k) * (setK k).card := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 1
            congr 1; ext T
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
              setK, Finset.mem_univ]
            exact ⟨fun h => h.2, fun ⟨hT, hd⟩ => ⟨hT, ⟨hT, hd⟩⟩⟩
    rw [← hbyT, hbyS]
  -- Strong induction on k ≤ n - d - 1!
  have hmainK : ∀ k ≤ n - d - 1, (setK k).card = (n - k - 1).choose d := by
    intro k
    induction k using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have h1 := hdouble m hm
      have h2 := binom_inversion_identity n d m hm hnd
      rw [← h2] at h1
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h1
      have hpre : ∑ k ∈ Finset.range m, (n - d - 1 - k).choose (m - k) * (setK k).card =
          ∑ k ∈ Finset.range m, (n - d - 1 - k).choose (m - k) * (n - k - 1).choose d := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [ih k hkm (by omega)]
      rw [hpre, Nat.sub_self, Nat.choose_zero_right, one_mul, one_mul] at h1
      exact Nat.add_left_cancel h1
  intro k hk
  rw [hsetK_eq k]
  exact hmainK k hk

end OMA.Mo60518

theorem OMA.solution : type_of% @OMA.S_mo_60518.main :=
  OMA.Mo60518.anps_main
