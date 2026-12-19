import OMAStatements.S_mo_262067
import Mathlib

namespace OMA.W3009.M262067

open Set Topology OMA.S_mo_262067

abbrev MB := OpenMobiusBand

abbrev qm : AddCircle (2 : ℝ) × ℝ → MB := @Quotient.mk' _ bandRel

instance factTwo : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩

lemma turn_turn (p : AddCircle (2 : ℝ) × ℝ) : turn (turn p) = p := by
  have h : ((1 : ℝ) : AddCircle (2 : ℝ)) + ((1 : ℝ) : AddCircle (2 : ℝ)) = 0 := by
    rw [← AddCircle.coe_add]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, AddCircle.coe_period]
  exact Prod.ext (by simp [turn, add_assoc, h]) (by simp [turn])

lemma turn_cont : Continuous turn := by
  show Continuous (fun p : AddCircle (2 : ℝ) × ℝ => (p.1 + ((1 : ℝ) : AddCircle (2 : ℝ)), -p.2))
  fun_prop

lemma qm_eq {p q : AddCircle (2 : ℝ) × ℝ} : qm p = qm q ↔ p = q ∨ turn p = q :=
  ⟨fun h => @Quotient.exact _ bandRel p q h, fun h => @Quotient.sound _ bandRel p q h⟩

lemma qm_cont : Continuous qm := continuous_quotient_mk' (s := bandRel)

lemma qm_open : IsOpenMap qm := by
  intro U hU
  rw [← (isQuotientMap_quotient_mk' (s := bandRel)).isOpen_preimage]
  have : qm ⁻¹' (qm '' U) = U ∪ turn ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      rcases qm_eq.mp hpq with h | h
      · left
        rw [← h]
        exact hp
      · right
        show turn q ∈ U
        rw [← h, turn_turn]
        exact hp
    · rintro (h | h)
      · exact ⟨q, h, rfl⟩
      · exact ⟨turn q, h, qm_eq.mpr (Or.inr (turn_turn q))⟩
  rw [this]
  exact hU.union (hU.preimage turn_cont)

instance : T2Space MB := by
  rw [t2Space_iff_of_isOpenQuotientMap (π := qm) ⟨Quotient.mk'_surjective (s := bandRel), qm_cont, qm_open⟩]
  have : {q : (AddCircle (2 : ℝ) × ℝ) × (AddCircle (2 : ℝ) × ℝ) | qm q.1 = qm q.2} =
      {q | q.1 = q.2} ∪ {q | turn q.1 = q.2} := by
    ext q
    exact qm_eq
  rw [this]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq (turn_cont.comp continuous_fst) continuous_snd)

instance : SecondCountableTopology MB := TopologicalSpace.Quotient.secondCountableTopology qm_open

noncomputable def cyl (θ0 : ℝ) (p : ℝ × ℝ) : MB := qm (((θ0 + p.1 : ℝ) : AddCircle (2 : ℝ)), p.2)

lemma cyl_cont (θ0 : ℝ) : Continuous (cyl θ0) := by
  unfold cyl
  apply qm_cont.comp
  fun_prop

lemma cyl_open (θ0 : ℝ) : IsOpenMap (cyl θ0) := by
  have h1 : IsOpenMap (fun x : ℝ => ((θ0 + x : ℝ) : AddCircle (2 : ℝ))) :=
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (2 : ℝ))).comp
      (Homeomorph.addLeft θ0).isOpenMap
  exact qm_open.comp (h1.prodMap IsOpenMap.id)

lemma cyl_inj (θ0 : ℝ) {p q : ℝ × ℝ} (hp : |p.1| < 1 / 2) (hq : |q.1| < 1 / 2)
    (h : cyl θ0 p = cyl θ0 q) : p = q := by
  have hp' := abs_lt.mp hp
  have hq' := abs_lt.mp hq
  rcases qm_eq.mp h with h | h
  · have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only at e1 e2
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ)) (a := θ0 - 1 / 2)
      (x := θ0 + p.1) (y := θ0 + q.1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp e1
    exact Prod.ext (by linarith) e2
  · exfalso
    have e1 := congrArg Prod.fst h
    simp only [turn] at e1
    rw [← AddCircle.coe_add] at e1
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (2 : ℝ)) (a := θ0 - 1 / 2)
      (x := θ0 + p.1 + 1) (y := θ0 + q.1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp e1
    linarith

lemma chart (x : MB) : HasSurfaceChart x := by
  obtain ⟨⟨θ, y⟩, rfl⟩ := Quotient.mk'_surjective (s := bandRel) x
  obtain ⟨θ0, rfl⟩ := QuotientAddGroup.mk_surjective θ
  left
  refine ⟨{p : ℝ × ℝ | |p.1| < 1 / 2}, ?_, fun p => cyl θ0 p.1, ?_, ?_⟩
  · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  · apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact (cyl_cont θ0).comp continuous_subtype_val
    · intro p q h
      exact Subtype.ext (cyl_inj θ0 p.2 q.2 h)
    · exact (cyl_open θ0).comp (IsOpen.isOpenMap_subtype_val
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const))
  · refine ⟨⟨(0, y), by norm_num⟩, ?_⟩
    simp [cyl]

lemma nonorient : IsNonorientableSurface MB :=
  ⟨inferInstance, inferInstance, chart, ⟨id, IsOpenEmbedding.id⟩⟩

noncomputable def circ2 (q : ℝ × Circle) : MB :=
  cyl 0 (q.1 + (1 / 10) * ((q.2 : ℂ)).re, (1 / 10) * ((q.2 : ℂ)).im)

noncomputable def circ (x0 : ℝ) (z : Circle) : MB := circ2 (x0, z)

lemma circ2_cont : Continuous circ2 := by
  unfold circ2
  apply (cyl_cont 0).comp
  have : Continuous (fun q : ℝ × Circle => ((q.2 : ℂ))) := continuous_subtype_val.comp continuous_snd
  fun_prop

lemma re_im (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

lemma re_bound (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
  have := re_im z
  constructor <;> nlinarith [sq_nonneg ((z : ℂ).im), sq_nonneg ((z : ℂ).re + 1), sq_nonneg ((z : ℂ).re - 1)]

lemma circ_eq {x0 x1 : ℝ} (h0 : |x0| ≤ 3 / 10) (h1 : |x1| ≤ 3 / 10) {z w : Circle}
    (h : circ x0 z = circ x1 w) :
    x0 + (1 / 10) * (z : ℂ).re = x1 + (1 / 10) * (w : ℂ).re ∧ (z : ℂ).im = (w : ℂ).im := by
  have bz := re_bound z
  have bw := re_bound w
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have := cyl_inj 0 (p := (x0 + (1 / 10) * (z : ℂ).re, (1 / 10) * (z : ℂ).im))
    (q := (x1 + (1 / 10) * (w : ℂ).re, (1 / 10) * (w : ℂ).im))
    (abs_lt.mpr ⟨by simp only; linarith, by simp only; linarith⟩)
    (abs_lt.mpr ⟨by simp only; linarith, by simp only; linarith⟩) h
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only at e1 e2
  exact ⟨e1, by linarith⟩

lemma circ_emb (x0 : ℝ) (h0 : |x0| ≤ 3 / 10) : IsEmbedding (circ x0) := by
  have hc : Continuous (circ x0) := circ2_cont.comp (Continuous.prodMk continuous_const continuous_id)
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro z w h
  obtain ⟨e1, e2⟩ := circ_eq h0 h0 h
  apply Circle.ext
  apply Complex.ext
  · linarith
  · exact e2

noncomputable def P0 : MB := cyl 0 (1 / 10, 0)

lemma I1_sub {x : MB} (hx : x ∈ range (circ 0) ∩ range (circ (1 / 5))) : x = P0 := by
  obtain ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩ := hx
  obtain ⟨e1, e2⟩ := circ_eq (x0 := 1 / 5) (x1 := 0) (by norm_num [abs_of_pos]) (by norm_num) hw
  have bz := re_bound z
  have bw := re_bound w
  have hz1 : (z : ℂ).re = 1 := by linarith
  have hzi : (z : ℂ).im = 0 := by
    have := re_im z
    rw [hz1] at this
    nlinarith
  show circ2 (0, z) = cyl 0 (1 / 10, 0)
  unfold circ2
  simp only [hz1, hzi]
  norm_num

lemma I1_ne : (range (circ 0) ∩ range (circ (1 / 5))).Nonempty := by
  refine ⟨circ 0 1, ⟨1, rfl⟩, ⟨-1, ?_⟩⟩
  show circ2 (1 / 5, -1) = circ2 (0, 1)
  unfold circ2
  simp only [Circle.coe_neg, Circle.coe_one]
  norm_num

lemma I2_empty : range (circ 0) ∩ range (circ (3 / 10)) = ∅ := by
  ext x
  refine ⟨?_, fun h => h.elim⟩
  rintro ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
  exfalso
  obtain ⟨e1, e2⟩ := circ_eq (x0 := 3 / 10) (x1 := 0) (by norm_num [abs_of_pos]) (by norm_num) hw
  have bz := re_bound z
  have bw := re_bound w
  linarith

lemma iso_a : Isotopic (circ 0) (circ 0) :=
  ⟨fun p => circ 0 p.2, (circ2_cont.comp (Continuous.prodMk continuous_const continuous_id)).comp
    continuous_snd, fun _ => circ_emb 0 (by norm_num), fun _ => rfl, fun _ => rfl⟩

lemma iso_b : Isotopic (circ (1 / 5)) (circ (3 / 10)) := by
  refine ⟨fun p => circ (1 / 5 + (p.1 : ℝ) / 10) p.2, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun p : unitInterval × Circle => circ2 (1 / 5 + (p.1 : ℝ) / 10, p.2))
    apply circ2_cont.comp
    have : Continuous (fun p : unitInterval × Circle => ((p.1 : ℝ))) :=
      continuous_subtype_val.comp continuous_fst
    fun_prop
  · intro t
    show IsEmbedding (circ (1 / 5 + (t : ℝ) / 10))
    apply circ_emb
    have := t.2.1
    have := t.2.2
    rw [abs_le]
    constructor <;> linarith
  · intro z
    simp
  · intro z
    show circ (1 / 5 + ((1 : unitInterval) : ℝ) / 10) z = circ (3 / 10) z
    norm_num

theorem disproofAux : ¬ (type_of% @OMA.S_mo_262067.main) := by
  intro H
  have h := H MB nonorient (circ 0) (circ (1 / 5)) (circ_emb 0 (by norm_num))
    (circ_emb (1 / 5) (by norm_num [abs_of_pos]))
  have hnb : ¬ CoboundBigon (circ 0) (circ (1 / 5)) := by
    rintro ⟨d, u, v, hd, hu, hv, hua, hvb, h0, h1, huv, -⟩
    have m0 : u 0 ∈ range u ∩ range v := by rw [huv]; simp
    have m1 : u 1 ∈ range u ∩ range v := by rw [huv]; simp
    have e0 := I1_sub ⟨hua m0.1, hvb m0.2⟩
    have e1 := I1_sub ⟨hua m1.1, hvb m1.2⟩
    have := congrArg Subtype.val (hu.injective (e0.trans e1.symm))
    norm_num at this
  have hmp := h.mpr hnb
  have := hmp (circ 0) (circ (3 / 10)) iso_a iso_b
  rw [I2_empty, Set.encard_empty, nonpos_iff_eq_zero, Set.encard_eq_zero] at this
  exact I1_ne.ne_empty this

end OMA.W3009.M262067

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262067.main) := OMA.W3009.M262067.disproofAux
