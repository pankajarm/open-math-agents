import OMAStatements.S_mo_323910

namespace OMA.S_mo_323910

open Set Filter Topology
open scoped NNReal

-- ============================================================================
-- Part 1: Sheaf Gluing Law for Locally Lipschitz Functions
-- ============================================================================

private lemma gluing_proof (X : Type) [MetricSpace X] : Gluing X := by
  intro ι U hUopen hUcover s hcompat
  have hmem : ∀ x : X, ∃ i : ι, x ∈ U i := fun x => by
    have hx : x ∈ ⋃ i, U i := by rw [hUcover]; trivial
    exact mem_iUnion.mp hx
  let f : X → ℝ := fun x => (s (Classical.choose (hmem x))).val ⟨x, Classical.choose_spec (hmem x)⟩
  have hf_eq : ∀ i (x : U i), f x.val = (s i).val x := by
    intro i x
    exact hcompat _ i x.val (Classical.choose_spec (hmem x.val)) x.property
  have hf_lip : LocallyLipschitz f := by
    intro x
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨K, t, ht, hlip⟩ := (s i).property ⟨x, hi⟩
    have hUi_nhds : U i ∈ 𝓝 x := (hUopen i).mem_nhds hi
    rw [nhds_subtype_eq_comap] at ht
    obtain ⟨v, hv, hvt⟩ := mem_comap.mp ht
    refine ⟨K, v ∩ U i, inter_mem hv hUi_nhds, ?_⟩
    intro a ha b hb
    have ha_t : (⟨a, ha.2⟩ : U i) ∈ t := hvt ha.1
    have hb_t : (⟨b, hb.2⟩ : U i) ∈ t := hvt hb.1
    rw [hf_eq i ⟨a, ha.2⟩, hf_eq i ⟨b, hb.2⟩]
    exact hlip ha_t hb_t
  refine ⟨⟨f, hf_lip⟩, hf_eq, ?_⟩
  intro g hg
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := hmem x
  exact (hg i ⟨x, hi⟩).trans (hf_eq i ⟨x, hi⟩).symm

-- ============================================================================
-- Part 2: Character Reconstruction & Map Reconstruction
-- ============================================================================

private noncomputable def constL {X : Type} [MetricSpace X] (c : ℝ) : L X :=
  ⟨fun _ => c, LocallyLipschitz.const c⟩

private noncomputable def coordL {n : ℕ} (S : Set (Plane n)) (k : Fin n) : L ↥S :=
  ⟨fun x => x.val k, (LipschitzWith.eval k).locallyLipschitz.comp
    (LipschitzWith.id.restrict S).locallyLipschitz⟩

private lemma ringHom_real_eq_id (φ : ℝ →+* ℝ) : ∀ r : ℝ, φ r = r := by
  have hmono : ∀ a b : ℝ, a ≤ b → φ a ≤ φ b := by
    intro a b hab
    have hnonneg : 0 ≤ φ (b - a) := by
      have hsq : b - a = (Real.sqrt (b - a)) ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hab)).symm
      rw [hsq, map_pow]
      exact sq_nonneg _
    rw [map_sub] at hnonneg
    linarith
  intro r
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 : (q : ℝ) ≤ r := le_of_lt hq2
    have h2 := hmono (q : ℝ) r h1
    rw [map_ratCast] at h2
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    have h1 : r ≤ (q : ℝ) := le_of_lt hq1
    have h2 := hmono r (q : ℝ) h1
    rw [map_ratCast] at h2
    linarith

private lemma char_const {X : Type} [MetricSpace X] (χ : L X →+* ℝ) (c : ℝ) :
    χ (constL c) = c := by
  let ψ : ℝ →+* ℝ :=
    { toFun := fun r => χ (constL r)
      map_one' := by
        have h : constL (X := X) 1 = 1 := rfl
        rw [h, map_one]
      map_mul' := fun a b => by
        have h : constL (X := X) (a * b) = constL a * constL b := rfl
        rw [h, map_mul]
      map_zero' := by
        have h : constL (X := X) 0 = 0 := rfl
        rw [h, map_zero]
      map_add' := fun a b => by
        have h : constL (X := X) (a + b) = constL a + constL b := rfl
        rw [h, map_add] }
  exact ringHom_real_eq_id ψ c

private lemma inv_mem_L {X : Type} [MetricSpace X] (g : L X) (hg : ∀ x : X, g.val x ≠ 0) :
    LocallyLipschitz (fun x : X => (g.val x)⁻¹) := by
  intro x
  obtain ⟨K, t, ht, hlip⟩ := g.property x
  have hgx : 0 < |g.val x| := abs_pos.mpr (hg x)
  have hcont : ContinuousAt g.val x := g.property.continuous.continuousAt
  have hu : { y : X | |g.val x| / 2 < |g.val y| } ∈ 𝓝 x :=
    (continuous_abs.continuousAt.comp hcont).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (half_lt_self hgx))
  let M : ℝ≥0 := ⟨(2 / |g.val x|) ^ 2, sq_nonneg _⟩
  refine ⟨M * K, t ∩ { y : X | |g.val x| / 2 < |g.val y| }, inter_mem ht hu, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have hga : |g.val x| / 2 < |g.val a| := ha.2
  have hgb : |g.val x| / 2 < |g.val b| := hb.2
  have hga0 : g.val a ≠ 0 := hg a
  have hgb0 : g.val b ≠ 0 := hg b
  have hdist_g : dist (g.val a) (g.val b) ≤ K * dist a b :=
    lipschitzOnWith_iff_dist_le_mul.mp hlip a ha.1 b hb.1
  rw [Real.dist_eq, inv_sub_inv hga0 hgb0, abs_div, abs_mul, abs_sub_comm]
  have hprod : (|g.val x| / 2) ^ 2 ≤ |g.val a| * |g.val b| := by
    nlinarith [sq_nonneg (|g.val x| / 2)]
  have hpos : 0 < (|g.val x| / 2) ^ 2 := sq_pos_of_pos (half_pos hgx)
  have hdiv : |g.val a - g.val b| / (|g.val a| * |g.val b|) ≤
      |g.val a - g.val b| / (|g.val x| / 2) ^ 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) hpos hprod
  have hM : ((M * K : ℝ≥0) : ℝ) = (2 / |g.val x|) ^ 2 * K := by
    rw [NNReal.coe_mul]; rfl
  rw [hM]
  calc |g.val a - g.val b| / (|g.val a| * |g.val b|)
      ≤ |g.val a - g.val b| / (|g.val x| / 2) ^ 2 := hdiv
    _ = (2 / |g.val x|) ^ 2 * |g.val a - g.val b| := by field_simp
    _ ≤ (2 / |g.val x|) ^ 2 * (K * dist a b) := by
        rw [← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left hdist_g (sq_nonneg _)
    _ = (2 / |g.val x|) ^ 2 * K * dist a b := by ring

private lemma char_eq_ev {n : ℕ} (S : Set (Plane n)) (χ : L ↥S →+* ℝ) :
    ∃! y : S, χ = ev y := by
  let y : Plane n := fun k => χ (coordL S k)
  let hL : L ↥S := ∑ k : Fin n, (coordL S k - constL (y k)) ^ 2
  have hh_val : ∀ x : S, hL.val x = ∑ k : Fin n, (x.val k - y k) ^ 2 := by
    intro x
    change (ev x) hL = _
    simp [hL, ev, coordL, constL]
  have hh_chi : χ hL = 0 := by
    simp [hL, map_sum, map_pow, map_sub, char_const, y]
  have hyS : y ∈ S := by
    by_contra hy_not
    have hh_ne : ∀ x : S, hL.val x ≠ 0 := by
      intro x hx
      rw [hh_val x] at hx
      have hall : ∀ k : Fin n, (x.val k - y k) ^ 2 = 0 := by
        intro k
        have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x.val i - y i))).mp hx
        exact hsum k (Finset.mem_univ k)
      have hxy : x.val = y := funext fun k => sub_eq_zero.mp (sq_eq_zero_iff.mp (hall k))
      exact hy_not (hxy ▸ x.property)
    let hInv : L ↥S := ⟨fun x => (hL.val x)⁻¹, inv_mem_L hL hh_ne⟩
    have hmul : hL * hInv = 1 := by
      apply Subtype.ext; funext x
      exact mul_inv_cancel₀ (hh_ne x)
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = χ 1 := (map_one χ).symm
        _ = χ (hL * hInv) := by rw [hmul]
        _ = χ hL * χ hInv := map_mul χ hL hInv
        _ = 0 * χ hInv := by rw [hh_chi]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  refine ⟨⟨y, hyS⟩, ?_, ?_⟩
  · ext a
    change χ a = a.val ⟨y, hyS⟩
    by_contra hne
    let bL : L ↥S := a - constL (χ a)
    have hb_chi : χ bL = 0 := by simp [bL, char_const]
    let gL : L ↥S := bL ^ 2 + hL
    have hg_chi : χ gL = 0 := by simp [gL, hb_chi, hh_chi]
    have hg_ne : ∀ x : S, gL.val x ≠ 0 := by
      intro x hx
      have hgx : (a.val x - χ a) ^ 2 + ∑ k : Fin n, (x.val k - y k) ^ 2 = 0 := by
        have h1 : gL.val x = (bL.val x) ^ 2 + hL.val x := rfl
        rw [h1, hh_val x] at hx
        exact hx
      have hsum_nonneg : 0 ≤ ∑ k : Fin n, (x.val k - y k) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      have hb0 : (a.val x - χ a) ^ 2 = 0 := by nlinarith [sq_nonneg (a.val x - χ a)]
      have hh0 : ∑ k : Fin n, (x.val k - y k) ^ 2 = 0 := by linarith
      have hall : ∀ k : Fin n, (x.val k - y k) ^ 2 = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x.val i - y i))).mp hh0 k (Finset.mem_univ k)
      have hxy : x = ⟨y, hyS⟩ := Subtype.ext (funext fun k => sub_eq_zero.mp (sq_eq_zero_iff.mp (hall k)))
      rw [hxy] at hb0
      exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp hb0)).symm
    let gInv : L ↥S := ⟨fun x => (gL.val x)⁻¹, inv_mem_L gL hg_ne⟩
    have hmul : gL * gInv = 1 := by
      apply Subtype.ext; funext x
      exact mul_inv_cancel₀ (hg_ne x)
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = χ 1 := (map_one χ).symm
        _ = χ (gL * gInv) := by rw [hmul]
        _ = χ gL * χ gInv := map_mul χ gL gInv
        _ = 0 * χ gInv := by rw [hg_chi]
        _ = 0 := zero_mul _
    exact one_ne_zero h1
  · intro y' hy'
    apply Subtype.ext
    funext k
    have hk := congrArg (fun ψ : L ↥S →+* ℝ => ψ (coordL S k)) hy'
    exact hk.symm

private lemma map_reconstruction {n : ℕ} (S : Set (Plane n))
    (X : Type) [MetricSpace X] (φ : L ↥S →+* L X) :
    ∃! f : X → S, LocallyLipschitz f ∧
      ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) := by
  have hex : ∀ x : X, ∃! y : S, (ev x).comp φ = ev y := fun x => char_eq_ev S ((ev x).comp φ)
  let f : X → S := fun x => Classical.choose (hex x)
  have hf_ev : ∀ x : X, (ev x).comp φ = ev (f x) := fun x => (Classical.choose_spec (hex x)).1
  have hf_eq : ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) := fun a x =>
    congrArg (fun ψ : L ↥S →+* ℝ => ψ a) (hf_ev x)
  have hf_lip : LocallyLipschitz f := by
    intro x
    have hcoord : ∀ k : Fin n, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fun z : X => (f z).val k) t := by
      intro k
      have hlipk := (φ (coordL S k)).property x
      obtain ⟨K, t, ht, hK⟩ := hlipk
      refine ⟨K, t, ht, ?_⟩
      intro a ha b hb
      have h1 : (f a).val k = (φ (coordL S k)).val a := (hf_eq (coordL S k) a).symm
      have h2 : (f b).val k = (φ (coordL S k)).val b := (hf_eq (coordL S k) b).symm
      dsimp only
      rw [h1, h2]
      exact hK ha hb
    let K : Fin n → ℝ≥0 := fun k => Classical.choose (hcoord k)
    let t : Fin n → Set X := fun k => Classical.choose (Classical.choose_spec (hcoord k))
    have ht_mem : ∀ k : Fin n, t k ∈ 𝓝 x := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hcoord k))).1
    have ht_lip : ∀ k : Fin n, LipschitzOnWith (K k) (fun z : X => (f z).val k) (t k) := fun k =>
      (Classical.choose_spec (Classical.choose_spec (hcoord k))).2
    let Kmax : ℝ≥0 := Finset.univ.sup K
    refine ⟨Kmax, ⋂ k : Fin n, t k, Filter.iInter_mem.mpr ht_mem, ?_⟩
    intro a ha b hb
    rw [Subtype.edist_eq, edist_pi_le_iff]
    intro k
    have ha_k : a ∈ t k := mem_iInter.mp ha k
    have hb_k : b ∈ t k := mem_iInter.mp hb k
    have hle : (K k : ENNReal) ≤ (Kmax : ENNReal) :=
      ENNReal.coe_le_coe.mpr (Finset.le_sup (f := K) (Finset.mem_univ k))
    exact (ht_lip k ha_k hb_k).trans (by gcongr)
  refine ⟨f, ⟨hf_lip, hf_eq⟩, ?_⟩
  intro g ⟨_, hg_eq⟩
  funext x
  apply (Classical.choose_spec (hex x)).2
  ext a
  exact hg_eq a x

-- ============================================================================
-- Part 3: Parametrized ↔ CharacterTest
-- ============================================================================

private lemma parametrized_iff_characterTest {n : ℕ} (S : Set (Plane n))
    (m : ℕ) (E : Set S) : Parametrized m S E ↔ CharacterTest m S E := by
  constructor
  · rintro ⟨ι, hι, D, f, hflip, hcov⟩
    let φ : ∀ i, L ↥S →+* L ↥(D i) := fun i =>
      { toFun := fun a =>
          ⟨fun z => a.val (f i z), a.property.comp (Classical.choose_spec (hflip i)).locallyLipschitz⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨ι, hι, D, φ, ?_⟩
    intro χ hχ
    obtain ⟨y, hy, _⟩ := char_eq_ev S χ
    have hyE : y ∉ E := fun h => hχ y h hy
    obtain ⟨i, z, hfz⟩ := hcov y hyE
    refine ⟨i, ev z, ?_⟩
    ext a
    change a.val (f i z) = χ a
    rw [hfz, hy]
    rfl
  · rintro ⟨ι, hι, D, φ, hlift⟩
    have hrec : ∀ i : ι, ∃ f : D i → S, LocallyLipschitz f ∧
        ∀ (a : L ↥S) (z : D i), (φ i a).val z = a.val (f z) :=
      fun i => let ⟨f, hf, _⟩ := map_reconstruction S (D i) (φ i); ⟨f, hf⟩
    let f : ∀ i : ι, D i → S := fun i => Classical.choose (hrec i)
    have hf_lip : ∀ i : ι, LocallyLipschitz (f i) := fun i => (Classical.choose_spec (hrec i)).1
    have hf_eq : ∀ i (a : L ↥S) (z : D i), (φ i a).val z = a.val (f i z) :=
      fun i => (Classical.choose_spec (hrec i)).2
    -- Index by `(i, q, r, K)` where `q : Fin m → ℚ`, `r : ℚ`, `K : ℕ`
    let qPt : (Fin m → ℚ) → Plane m := fun q j => (q j : ℝ)
    let GoodIdx := { p : ι × (Fin m → ℚ) × ℚ × ℕ //
      LipschitzWith (p.2.2.2 : ℝ≥0)
        (fun z : ↥(D p.1 ∩ Metric.ball (qPt p.2.1) (p.2.2.1 : ℝ)) =>
          f p.1 ⟨z.val, z.property.1⟩) }
    have : Countable ι := hι
    have : Countable GoodIdx := Subtype.countable
    refine ⟨GoodIdx, inferInstance,
      fun p => D p.val.1 ∩ Metric.ball (qPt p.val.2.1) (p.val.2.2.1 : ℝ),
      fun p z => f p.val.1 ⟨z.val, z.property.1⟩,
      fun p => ⟨(p.val.2.2.2 : ℝ≥0), p.property⟩, ?_⟩
    intro x hxE
    have hne : ∀ y ∈ E, ev x ≠ ev y := fun y hy heq =>
      hxE (by
        have hxy : x = y := by
          obtain ⟨_, _, huniq⟩ := char_eq_ev S (ev x)
          exact (huniq x rfl).trans (huniq y heq).symm
        exact hxy ▸ hy)
    obtain ⟨i, ψ, hψ⟩ := hlift (ev x) hne
    obtain ⟨z, hz, _⟩ := char_eq_ev (D i) ψ
    have hfz : f i z = x := by
      have h1 : ev (f i z) = ev x := by
        ext a
        change a.val (f i z) = a.val x
        rw [← hf_eq i a z]
        have h2 := congrArg (fun χ : L ↥S →+* ℝ => χ a) hψ
        rw [hz] at h2
        exact h2
      obtain ⟨_, _, huniq⟩ := char_eq_ev S (ev x)
      exact (huniq (f i z) h1.symm).trans (huniq x rfl).symm
    -- Find a rational ball around `z` on which `f i` is Lipschitz with some `N : ℕ`
    obtain ⟨K, t, ht, hK⟩ := hf_lip i z
    rw [Metric.mem_nhds_iff] at ht
    obtain ⟨ε, hε, hball⟩ := ht
    -- Pick rational `r` with `0 < r < ε / 2` and rational `q` with `dist (qPt q) z.val < r`
    obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (half_pos hε)
    have hq_ex : ∀ j : Fin m, ∃ qj : ℚ, |((qj : ℝ) - z.val j)| < (r : ℝ) := by
      intro j
      obtain ⟨qj, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (z.val j) (by exact_mod_cast hr0 : (0 : ℝ) < r))
      refine ⟨qj, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    let q : Fin m → ℚ := fun j => Classical.choose (hq_ex j)
    have hq_dist : dist (qPt q) z.val < (r : ℝ) := by
      rw [dist_pi_lt_iff (by exact_mod_cast hr0)]
      intro j
      exact Classical.choose_spec (hq_ex j)
    let N : ℕ := Nat.ceil (K : ℝ)
    have hKN : (K : ℝ≥0) ≤ (N : ℝ≥0) := by
      exact_mod_cast Nat.le_ceil (K : ℝ)
    have hlip_good : LipschitzWith (N : ℝ≥0)
        (fun w : ↥(D i ∩ Metric.ball (qPt q) (r : ℝ)) => f i ⟨w.val, w.property.1⟩) := by
      intro a b
      have ha_ball : (⟨a.val, a.property.1⟩ : D i) ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, Subtype.dist_eq]
        have h1 : dist a.val (qPt q) < (r : ℝ) := a.property.2
        have h2 : dist (qPt q) z.val < (r : ℝ) := hq_dist
        linarith [dist_triangle a.val (qPt q) z.val, hrε]
      have hb_ball : (⟨b.val, b.property.1⟩ : D i) ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, Subtype.dist_eq]
        have h1 : dist b.val (qPt q) < (r : ℝ) := b.property.2
        have h2 : dist (qPt q) z.val < (r : ℝ) := hq_dist
        linarith [dist_triangle b.val (qPt q) z.val, hrε]
      exact (hK (hball ha_ball) (hball hb_ball)).trans (by gcongr; rfl)
    refine ⟨⟨(i, q, r, N), hlip_good⟩, ⟨z.val, z.property, ?_⟩, hfz⟩
    rw [Metric.mem_ball, dist_comm]
    exact hq_dist

end OMA.S_mo_323910

theorem OMA.solution : type_of% @OMA.S_mo_323910.main :=
  ⟨OMA.S_mo_323910.gluing_proof,
   fun _ S => ⟨OMA.S_mo_323910.map_reconstruction S,
     OMA.S_mo_323910.parametrized_iff_characterTest S⟩⟩
