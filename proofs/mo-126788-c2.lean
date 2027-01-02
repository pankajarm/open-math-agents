import OMAStatements.S_mo_126788_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

open OMA.S_mo_126788_c2 TopologicalSpace Topology Filter MeasureTheory
open scoped InnerProductSpace

namespace UBTopology

variable {G : Type} [Group G] [TopologicalSpace G] {ι : Type} (π : ι → Rep G)

lemma test_open (w : Window G) (f : G → ℂ) (ε : ℝ) (e : 0 < ε) :
    (compactTests π).IsOpen {i | test w f ε (π i)} :=
  isOpen_generateFrom_of_mem ⟨w,f,ε,e,rfl⟩

lemma omit_open (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (compactTests π).IsOpen {i | ¬ Admissible (π i) H} := by
  let w : Window G := ⟨H,hH,{1},Set.singleton_subset_iff.mpr H.one_mem,isCompact_singleton⟩
  have he : {i | ¬ Admissible (π i) H} = {i | test w (fun _ => 0) 1 (π i)} := by
    ext i
    constructor
    · exact fun hn h => (hn h).elim
    · intro h ha
      obtain ⟨a,ha',δ,hδ,hg⟩ := h ha
      have h1 := hg 1 (Set.mem_singleton 1)
      change dist (a 1) 0 ≤ δ at h1
      rw [ha'.1,dist_zero_right,norm_one] at h1
      exact (not_lt.mpr h1) hδ
  rw [he]
  exact test_open _ _ _ _ zero_lt_one

lemma pull (H : Subgroup G) (hH : IsClosed (H : Set G)) (V : Set (Set (G → ℂ)))
    (hV : (fell H).IsOpen V) :
    (compactTests π).IsOpen {i | Admissible (π i) H → coeffs (π i) H ∈ V} := by
  let : TopologicalSpace ι := compactTests π
  induction hV with
  | basic U h =>
    obtain ⟨K,sub,hK,f,ε,he,rfl⟩ := h
    exact test_open π ⟨H,hH,K,sub,hK⟩ f ε he
  | univ =>
    have eq : {i | Admissible (π i) H → coeffs (π i) H ∈ Set.univ} = Set.univ := by
      ext; simp
    rw [eq]
    exact isOpen_univ
  | inter U W _ _ ih jh =>
    have eq : {i | Admissible (π i) H → coeffs (π i) H ∈ U ∩ W} =
        {i | Admissible (π i) H → coeffs (π i) H ∈ U} ∩
        {i | Admissible (π i) H → coeffs (π i) H ∈ W} := by
      ext; simp [forall_and]
    rw [eq]
    exact IsOpen.inter ih jh
  | sUnion S _ ih =>
    apply isOpen_iff_forall_mem_open.mpr
    intro i hi
    by_cases ha : Admissible (π i) H
    · obtain ⟨U,hU,hc⟩ := Set.mem_sUnion.mp (hi ha)
      exact ⟨{j | Admissible (π j) H → coeffs (π j) H ∈ U}, fun _ hj h => Set.mem_sUnion.mpr ⟨U,hU,hj h⟩, ih U hU, fun _ => hc⟩
    · exact ⟨{j | ¬ Admissible (π j) H}, fun _ hj h => (hj h).elim, omit_open π H hH, ha⟩

lemma top_eq : cowling π = compactTests π := by
  apply le_antisymm
  · apply le_generateFrom_iff_subset_isOpen.mpr
    rintro U ⟨w,f,ε,he,rfl⟩
    exact isOpen_generateFrom_of_mem
      ⟨w.H,w.closed,{A | Hit w.K f ε A},
        isOpen_generateFrom_of_mem ⟨w.K,w.sub,w.compact,f,ε,he,rfl⟩,rfl⟩
  · apply le_generateFrom_iff_subset_isOpen.mpr
    rintro U ⟨H,hH,V,hV,rfl⟩
    exact pull π H hH V hV

lemma standard (ρ : Rep G) (H : Subgroup G)
    (h : ∀ g ∈ H, ∀ x y, ⟪ρ.act g x,ρ.act g y⟫_ℂ = ⟪x,y⟫_ℂ) :
    Admissible ρ H := by
  refine ⟨fun x => innerSL ℂ x, fun x y => inner_conj_symm x y, ⟨1,one_pos,?_⟩,h⟩
  intro v
  rw [innerSL_apply_apply,one_mul,one_mul]
  exact ⟨(inner_self_eq_norm_sq (𝕜 := ℂ) v).ge,(inner_self_eq_norm_sq (𝕜 := ℂ) v).le⟩

lemma positive (ρ : Rep G) {H : Subgroup G} (B : Form ρ) (h : Works ρ H B)
    {v : ρ.E} (hv : v ≠ 0) : B v v ≠ 0 := by
  obtain ⟨c,_,hc⟩ := h.2.1
  intro hz
  have hl := (hc v).1
  rw [hz, Complex.zero_re, mul_zero] at hl
  exact (pow_pos (norm_pos_iff.mpr hv) 2).not_ge hl

lemma fixed (ρ : Rep G) (v : ρ.E) (hv : v ≠ 0) (fix : ∀ g, ρ.act g v = v)
    (w : Window G) (ε : ℝ) (he : 0 < ε) :
    test w (fun _ => 1) ε ρ := by
  rintro ⟨B,hB⟩
  refine ⟨fun _ => 1, ⟨rfl,B,hB,1,fun _ => v,?_,?_⟩,0,he,fun g _ => le_of_eq (dist_self _)⟩
  · simpa using positive ρ B hB hv
  · intro g
    simp [fix]

lemma smaller (w : Window G) (ρ : Rep G) {ε δ : ℝ} (hle : ε ≤ δ)
    (h : test w (fun _ => 1) ε ρ) : test w (fun _ => 1) δ ρ := by
  intro ha
  obtain ⟨a,h,b,hb,e⟩ := h ha
  exact ⟨a,h,b,hb.trans_le hle,e⟩

lemma windows (W : List (Window G)) (ε : ℝ) (he : 0 < ε) :
    (compactTests π).IsOpen {i | ∀ w ∈ W, test w (fun _ => 1) ε (π i)} := by
  let : TopologicalSpace ι := compactTests π
  induction W with
  | nil =>
    simp
    exact isOpen_univ
  | cons w ws ih =>
    have eq : {i | ∀ u ∈ w::ws, test u (fun _ => 1) ε (π i)} =
        {i | test w (fun _ => 1) ε (π i)} ∩
        {i | ∀ u ∈ ws, test u (fun _ => 1) ε (π i)} := by ext; simp
    rw [eq]
    exact IsOpen.inter (test_open _ _ _ _ he) ih

lemma basis (t : ι) (ht : ∀ g v, (π t).act g v = v) (U : Set ι)
    (ho : (compactTests π).IsOpen U) (mem : t ∈ U) :
    ∃ W : List (Window G), ∃ ε : ℝ, 0 < ε ∧
      ∀ i, (∀ w ∈ W, test w (fun _ => 1) ε (π i)) → i ∈ U := by
  induction ho with
  | basic V h =>
    obtain ⟨w,f,ε,he,rfl⟩ := h
    have adm : Admissible (π t) w.H :=
      standard _ _ (fun g _ x y => by rw [ht,ht])
    obtain ⟨a,⟨_,B,_,n,v,ne,hv⟩,δ,lt,close⟩ := mem adm
    have ac (g : G) : a g = 1 := by
      apply mul_right_cancel₀ ne
      rw [hv,one_mul]
      simp_rw [ht]
    refine ⟨[w],ε-δ,sub_pos.mpr lt,?_⟩
    intro i hi hiadm
    obtain ⟨b,hb,d,hd,hbd⟩ := hi w (by simp) hiadm
    refine ⟨b,hb,d+δ,by linarith,?_⟩
    intro g hg
    apply (dist_triangle _ (1:ℂ) _).trans
    exact add_le_add (hbd g hg) (by simpa only [ac] using close g hg)
  | univ => exact ⟨[],1,zero_lt_one,fun _ _ => Set.mem_univ _⟩
  | inter A B _ _ ih jh =>
    obtain ⟨W,ε,he,hW⟩ := ih mem.1
    obtain ⟨V,δ,hd,hV⟩ := jh mem.2
    refine ⟨W++V,min ε δ,lt_min he hd,?_⟩
    intro i hi
    exact ⟨hW i (fun w hw => smaller _ _ (min_le_left _ _) (hi w (List.mem_append_left _ hw))),
      hV i (fun w hw => smaller _ _ (min_le_right _ _) (hi w (List.mem_append_right _ hw)))⟩
  | sUnion S _ ih =>
    obtain ⟨A,hA,ha⟩ := Set.mem_sUnion.mp mem
    obtain ⟨W,ε,he,hW⟩ := ih A hA ha
    exact ⟨W,ε,he,fun i hi => Set.mem_sUnion.mpr ⟨A,hA,hW i hi⟩⟩

lemma trivialTest (t : ι) (ht : ∀ g v, (π t).act g v = v)
    (w : Window G) (ε : ℝ) (he : 0 < ε) : test w (fun _ => 1) ε (π t) := by
  obtain ⟨v,hv⟩ := (π t).unitVec
  exact fixed _ v (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)) (fun g => ht g v) w ε he

lemma net (t : ι) (ht : ∀ g v, (π t).act g v = v)
    (J : Type) (l : Filter J) (a : J → ι) :
    Converges π a l t ↔ ∀ (w : Window G) (ε : ℝ), 0 < ε → ∀ᶠ j in l,
      Admissible (π (a j)) w.H → Hit w.K (fun _ => 1) ε (coeffs (π (a j)) w.H) := by
  unfold Converges
  rw [top_eq]
  let : TopologicalSpace ι := compactTests π
  rw [tendsto_nhds]
  constructor
  · intro h w ε he
    exact h _ (test_open π w _ ε he) (trivialTest π t ht w ε he)
  · intro h U ho hm
    obtain ⟨W,ε,he,hW⟩ := basis π t ht U ho hm
    have he' : ∀ᶠ j in l, ∀ w ∈ W, test w (fun _ => 1) ε (π (a j)) :=
      (eventually_all_finite W.finite_toSet).mpr (fun w _ => h w ε he)
    exact he'.mono (fun j hj => hW _ hj)

section Compact
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

include μ in
omit [T2Space G] in
lemma averageForm (ρ : Rep G) : Admissible ρ ⊤ := by
  obtain ⟨C,hC⟩ := ρ.bound
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  have hD (g : G) (v : ρ.E) : ‖ρ.act g v‖ ≤ D * ‖v‖ :=
    (ρ.act g).le_of_opNorm_le ((hC g).trans (le_max_left _ _)) v
  let a (x y : ρ.E) (g : G) := ⟪ρ.act g⁻¹ x,ρ.act g⁻¹ y⟫_ℂ
  have hi (x y : ρ.E) : Integrable (a x y) μ :=
    (((ρ.strong x).comp continuous_inv).inner ((ρ.strong y).comp continuous_inv)
      (𝕜 := ℂ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let L (x : ρ.E) : ρ.E →ₗ[ℂ] ℂ := {
    toFun := fun y => ∫ g, a x y g ∂μ
    map_add' := fun y z => by
      rw [← integral_add (hi x y) (hi x z)]
      simp only [a,map_add,inner_add_right]
    map_smul' := fun c y => by
      simp only [a,map_smul,inner_smul_right,RingHom.id_apply,smul_eq_mul,integral_const_mul] }
  have hb (x y : ρ.E) : ‖L x y‖ ≤ (D^2 * ‖x‖) * ‖y‖ := by
    have h (g : G) : ‖a x y g‖ ≤ (D^2 * ‖x‖) * ‖y‖ := by
      apply (norm_inner_le_norm _ _).trans
      have e := mul_le_mul (hD g⁻¹ x) (hD g⁻¹ y) (norm_nonneg _) (by positivity)
      exact e.trans_eq (by ring)
    change ‖∫ g, a x y g ∂μ‖ ≤ _
    simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := a x y) (Eventually.of_forall h))
  let B : Form ρ := fun x => (L x).mkContinuous _ (hb x)
  have eb (x y : ρ.E) : B x y = ∫ g, a x y g ∂μ := rfl
  refine ⟨B,?_,⟨D^2,by positivity,?_⟩,?_⟩
  · intro x y
    rw [eb,eb]
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    simp only [a,inner_conj_symm]
  · intro x
    change ‖x‖^2 ≤ D^2 * RCLike.re (B x x) ∧ RCLike.re (B x x) ≤ D^2 * ‖x‖^2
    rw [eb,← integral_re (hi x x)]
    simp only [a,inner_self_eq_norm_sq]
    have hc : Integrable (fun g : G => ‖ρ.act g⁻¹ x‖^2) μ :=
      (((ρ.strong x).comp continuous_inv).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    constructor
    · rw [← integral_const_mul]
      have e (g : G) : ‖x‖^2 ≤ D^2 * ‖ρ.act g⁻¹ x‖^2 := by
        have h := hD g (ρ.act g⁻¹ x)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h _
      simpa using integral_mono (integrable_const _) (hc.const_mul _) e
    · have e (g : G) : ‖ρ.act g⁻¹ x‖^2 ≤ D^2 * ‖x‖^2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hD _ _) _
      simpa using integral_mono hc (integrable_const _) e
  · intro g _ x y
    rw [eb,eb]
    have e : a (ρ.act g x) (ρ.act g y) = fun h => a x y (g⁻¹ * h) := by
      funext h
      simp only [a, mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    rw [e,integral_mul_left_eq_self]

include μ in
omit [T2Space G] in
lemma detect (ρ : Rep G) (h : Hit Set.univ (fun _ => 1) 1 (coeffs ρ ⊤)) : Fixed ρ := by
  let : NormedSpace ℝ ρ.E := NormedSpace.restrictScalars ℝ ℂ ρ.E
  obtain ⟨a,⟨_,B,_,n,v,ne,hv⟩,δ,hδ,hg⟩ := h
  by_contra hf
  have hi (x : ρ.E) : Integrable (fun g => ρ.act g x) μ :=
    (ρ.strong x).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz (x : ρ.E) : ∫ g, ρ.act g x ∂μ = 0 := by
    by_contra hn
    apply hf
    refine ⟨_,hn,?_⟩
    intro g
    rw [← (ρ.act g).integral_comp_comm (hi x)]
    simp_rw [← mul_apply_eq_comp,← map_mul]
    exact integral_mul_left_eq_self (fun h => ρ.act h x) g
  let c (j : Fin n) (g : G) := B (v j) (ρ.act g (v j))
  have hc (j : Fin n) : Continuous (c j) := (B _).continuous.comp (ρ.strong _)
  have ha : Continuous a := by
    have he : a = fun g => (∑ j, c j g) / (∑ j, B (v j) (v j)) :=
      funext fun g => (eq_div_iff ne).mpr (hv g)
    rw [he]
    exact (continuous_finsetSum _ (fun i _ => hc i)).div_const _
  have ha0 : ∫ g, a g ∂μ = 0 := by
    apply mul_right_cancel₀ ne
    rw [zero_mul,← integral_mul_const]
    simp_rw [hv]
    rw [integral_finsetSum _ (f := c)
      (fun j _ => (hc j).integrable_of_hasCompactSupport (.of_compactSpace _))]
    apply Finset.sum_eq_zero
    intro j _
    exact ((B (v j)).integral_comp_comm (hi (v j))).trans (by rw [hz,map_zero])
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => a x - 1)
    (C := δ) (Eventually.of_forall (fun g => by simpa [dist_eq_norm] using hg g (Set.mem_univ g)))
  rw [integral_sub (ha.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _),ha0] at hnorm
  exact hδ.not_ge (by simpa using hnorm)

end Compact

lemma compactIso (t : ι) (ht : ∀ g v, (π t).act g v = v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    (cowling π).IsOpen ({t} : Set ι) ↔ ∀ i, Fixed (π i) → i = t := by
  rw [top_eq]
  constructor
  · rintro ho i ⟨v,hv,h⟩
    obtain ⟨W,ε,he,hW⟩ := basis π t ht _ ho rfl
    exact hW i (fun w _ => fixed _ v hv h w ε he)
  · intro h
    let : MeasurableSpace G := borel G
    have : BorelSpace G := ⟨rfl⟩
    let μ := Measure.haarMeasure (⊤ : PositiveCompacts G)
    have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))⟩
    let w : Window G := ⟨⊤,isClosed_univ,Set.univ,Set.Subset.refl _,isCompact_univ⟩
    have eq : ({t} : Set ι) = {i | test w (fun _ => 1) 1 (π i)} := by
      ext i
      constructor
      · rintro (rfl : i = t)
        exact trivialTest π _ ht _ _ zero_lt_one
      · intro hi
        exact h i (detect μ _ (hi (averageForm μ (π i))))
    rw [eq]
    exact test_open _ _ _ _ zero_lt_one

lemma scalarTest (ρ : Rep G) (χ : C(G,ℂ)) (h : Scalar ρ χ) (w : Window G)
    (f : G → ℂ) (ε : ℝ) :
    test w f ε ρ ↔ ∃ δ : ℝ, δ < ε ∧ ∀ g ∈ w.K, dist (χ g) (f g) ≤ δ := by
  have ha : Admissible ρ w.H := by
    apply standard
    intro g _ x y
    rw [h.2,h.2,inner_smul_right,inner_smul_left, ← mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,h.1]
    simp
  constructor
  · intro ht
    obtain ⟨a,⟨_,B,_,n,v,ne,hv⟩,δ,hδ,hg⟩ := ht ha
    have hχ : a = χ := by
      funext g
      apply mul_right_cancel₀ ne
      rw [hv,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [h.2,map_smul,smul_eq_mul]
    exact ⟨δ,hδ,by rwa [hχ] at hg⟩
  · rintro ⟨δ,hδ,hg⟩ ⟨B,hB⟩
    obtain ⟨v,hv⟩ := ρ.unitVec
    have ne := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    refine ⟨χ,⟨?_,B,hB,1,fun _ => v,?_,?_⟩,δ,hδ,hg⟩
    · apply smul_left_injective ℂ ne
      change χ 1 • v = (1:ℂ) • v
      rw [← h.2,map_one,one_smul]
      rfl
    · simpa using positive ρ B hB ne
    · intro g
      simp only [h.2,map_smul,smul_eq_mul,Finset.mul_sum]

lemma characterTopology (t : ι) (J : Type) (l : Filter J) (a : J → ι)
    (χ : C(G,ℂ)) (u : J → C(G,ℂ)) (ht : Scalar (π t) χ)
    (hu : ∀ j, Scalar (π (a j)) (u j)) :
    Converges π a l t ↔ Tendsto u l (𝓝 χ) := by
  unfold Converges
  rw [top_eq]
  let : TopologicalSpace ι := compactTests π
  rw [tendsto_nhds,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    let w : Window G := ⟨⊤,isClosed_univ,K,Set.subset_univ _,hK⟩
    have hm : test w χ ε (π t) := (scalarTest _ _ ht _ _ _).mpr
      ⟨0,he,fun _ _ => le_of_eq (dist_self _)⟩
    have hh : ∀ᶠ j in l, test w χ ε (π (a j)) :=
      h _ (test_open π w _ ε he) hm
    filter_upwards [hh] with j hj g hg
    obtain ⟨δ,hδ,hg'⟩ := (scalarTest _ _ (hu j) _ _ _).mp hj
    rw [dist_comm]
    exact (hg' g hg).trans_lt hδ
  · intro h U ho hm
    induction ho with
    | basic U hb =>
      obtain ⟨w,f,ε,_,rfl⟩ := hb
      obtain ⟨δ,hδ,hg⟩ := (scalarTest _ _ ht _ _ _).mp hm
      have hclose := Metric.tendstoUniformlyOn_iff.mp (h w.K w.compact) ((ε-δ)/2) (by linarith)
      apply hclose.mono
      intro j hj
      refine (scalarTest _ _ (hu j) w f ε).mpr ⟨(ε-δ)/2 + δ, by linarith, ?_⟩
      intro g hg'
      apply (dist_triangle _ (χ g) _).trans
      rw [dist_comm (u j g)]
      exact add_le_add (hj g hg').le (hg g hg')
    | univ => exact univ_mem
    | inter _ _ _ _ ih jh => exact inter_mem (ih hm.1) (jh hm.2)
    | sUnion S _ ih =>
      obtain ⟨V,hV,hv⟩ := Set.mem_sUnion.mp hm
      exact mem_of_superset (ih V hV hv) (Set.preimage_mono (Set.subset_sUnion_of_mem hV))

noncomputable def tones (q : C(G,ℝ)) (hq : ∀ x y, q (x*y) = q x + q y)
    (s : ℝ) : Rep G where
  E := ℂ
  unitVec := ⟨1,norm_one⟩
  act := {
    toFun := fun g => ContinuousLinearMap.lsmul ℂ ℂ (tone q s g)
    map_one' := by
      have h := hq 1 1
      rw [one_mul] at h
      have he : q 1 = 0 := by linarith
      apply ContinuousLinearMap.ext
      intro z
      change tone q s 1 * z = z
      simp [tone,he]
    map_mul' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      change tone q s (x*y) * z = tone q s x * (tone q s y * z)
      change (Circle.exp (s * q (x*y)) : ℂ) * z =
        (Circle.exp (s * q x) : ℂ) * ((Circle.exp (s * q y) : ℂ) * z)
      rw [hq,mul_add,Circle.exp_add,Circle.coe_mul,mul_assoc] }
  strong := fun v => (tone q s).continuous.mul continuous_const
  bound := by
    refine ⟨1,fun g => ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
    intro z
    change ‖tone q s g * z‖ ≤ 1 * ‖z‖
    rw [norm_mul,show ‖tone q s g‖ = 1 from Circle.norm_coe _]

lemma tone_scalar (q : C(G,ℝ)) (hq : ∀ x y, q (x*y) = q x + q y)
    (s : ℝ) : Scalar (tones q hq s) (tone q s) :=
  ⟨fun _ => Circle.norm_coe _,fun _ _ => rfl⟩

lemma noFixed (q : C(G,ℝ)) (hq : ∀ x y, q (x*y) = q x + q y)
    (hg : ∃ g, q g = 1) : ∀ᶠ s in 𝓝[>] (0:ℝ), ¬Fixed (tones q hq s) := by
  obtain ⟨g,hg⟩ := hg
  have hp : 0 < 2 * Real.pi := by positivity
  filter_upwards [Ioo_mem_nhdsGT hp] with s hs
  rintro ⟨v,hv,h⟩
  have he : (Circle.exp s : ℂ) = 1 := by
    let w : ℂ := v
    have hw : w ≠ 0 := hv
    apply mul_right_cancel₀ hw
    rw [one_mul]
    have e : (Circle.exp (s * q g) : ℂ) * w = w := h g
    simpa only [hg,mul_one] using e
  have hc : Circle.exp s = 1 := Circle.coe_injective he
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp hc
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left (hn ▸ hs.1) hp.le
  have hn'' : 0 < n := by exact_mod_cast hn'
  have hl : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  exact hs.2.not_ge (by rw [hn]; exact le_mul_of_one_le_left hp.le hl)

end UBTopology
open UBTopology

theorem OMA.solution : type_of% @OMA.S_mo_126788_c2.main := by
  constructor
  · intro G _ _ ι π
    refine ⟨top_eq π, fun t ht => ⟨net π t ht, ?_⟩, characterTopology π⟩
    intro _ _ _
    exact compactIso π t ht
  · intro G _ _ q hq hg
    have ht : Continuous (tone q) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun x : ℝ × G => (Circle.exp (x.1 * q x.2) : ℂ))
      fun_prop
    have h : Converges (tones q hq) id (𝓝[>] 0) 0 :=
      (characterTopology _ _ _ _ _ _ _ (tone_scalar q hq 0) (tone_scalar q hq)).mpr
        ht.continuousWithinAt.tendsto
    have hn := noFixed q hq hg
    refine ⟨tones q hq,fun s => ⟨⟨ContinuousLinearEquiv.refl ℂ ℂ⟩, tone_scalar q hq s⟩,
      h,hn,?_⟩
    intro ho
    have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    let : TopologicalSpace ℝ := cowling (tones q hq)
    have ho' : IsOpen ({0} : Set ℝ) := ho
    have hs := h.eventually (show ∀ᶠ s in 𝓝 (0:ℝ), s = 0 from ho'.mem_nhds (Set.mem_singleton 0))
    obtain ⟨s,hs,hp⟩ := (hs.and hp).exists
    exact hp.ne (show s = 0 from hs).symm
