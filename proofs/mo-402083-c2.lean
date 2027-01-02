import OMAStatements.S_mo_402083_c2
import Mathlib

namespace P402083

open MeasureTheory OMA.S_mo_402083_c2
open scoped ENNReal Pointwise

variable {G X : Type} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
  {μ : Measure X} [SMulInvariantMeasure G X μ] {D : Set X}

omit [Countable G] in
lemma out_mul (S : Subgroup G) (g : G) : ∃ s : S, g = (QuotientGroup.mk g : G ⧸ S).out * s := by
  have : (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ S).out : G ⧸ S) = QuotientGroup.mk g := Quotient.out_eq _
  exact ⟨⟨_, QuotientGroup.eq.1 this⟩, by simp⟩

lemma cq (S : Subgroup G) : Countable (G ⧸ S) := (QuotientGroup.mk_surjective (s := S)).countable

lemma fund (hD : IsFundamentalDomain G D μ) (S : Subgroup G) :
    IsFundamentalDomain S (⋃ q : G ⧸ S, (q.out)⁻¹ • D) μ where
  nullMeasurableSet := haveI := cq S; NullMeasurableSet.iUnion fun q => hD.nullMeasurableSet_smul _
  ae_covers := by
    filter_upwards [hD.ae_covers] with x ⟨g, hg⟩
    obtain ⟨s, hs⟩ := out_mul S g
    refine ⟨s, Set.mem_iUnion.2 ⟨QuotientGroup.mk g, ?_⟩⟩
    rw [Set.mem_inv_smul_set_iff, Subgroup.smul_def, smul_smul, ← hs]
    exact hg
  aedisjoint := by
    intro s s' hs
    haveI := cq S
    change AEDisjoint μ (s • ⋃ q : G ⧸ S, (q.out)⁻¹ • D) (s' • ⋃ q : G ⧸ S, (q.out)⁻¹ • D)
    rw [Set.smul_set_iUnion, Set.smul_set_iUnion, AEDisjoint.iUnion_left_iff]
    intro q
    rw [AEDisjoint.iUnion_right_iff]
    intro q'
    have e1 : s • (q.out)⁻¹ • D = ((s : G) * (q.out)⁻¹) • D := by rw [Subgroup.smul_def, smul_smul]
    have e2 : s' • (q'.out)⁻¹ • D = ((s' : G) * (q'.out)⁻¹) • D := by rw [Subgroup.smul_def, smul_smul]
    rw [e1, e2]
    refine hD.aedisjoint ?_
    intro h
    have h1 : q.out * (s : G)⁻¹ = q'.out * (s' : G)⁻¹ := by
      have := congrArg (·⁻¹) h
      simpa using this
    have h2 : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      refine QuotientGroup.eq.2 ?_
      have : (q.out)⁻¹ * q'.out = (s : G)⁻¹ * s' := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1]; group
      rw [this]
      exact S.mul_mem (S.inv_mem s.2) s'.2
    subst h2
    exact hs (Subtype.ext (by simpa using h1))

omit [Countable G] in
lemma shift (g : G) (s : Set X) (H : X → ℝ≥0∞) : ∫⁻ x in g⁻¹ • s, H x ∂μ = ∫⁻ x in s, H (g⁻¹ • x) ∂μ := by
  rw [← Set.image_smul]
  exact ((measurePreserving_smul g⁻¹ μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) _ _).symm

variable {B : Type} [MulAction G B] [Countable B]

lemma unfold_sum (hD : IsFundamentalDomain G D μ) (H : B → X → ℝ≥0∞) (hm : ∀ b, Measurable (H b))
    (hi : ∀ (g : G) b x, H (g • b) (g • x) = H b x) (t : MulAction.orbitRel.Quotient G B → B)
    (ht : ∀ w, Quotient.mk'' (t w) = w) (E : MulAction.orbitRel.Quotient G B → Set X)
    (hE : ∀ w, IsFundamentalDomain (MulAction.stabilizer G (t w)) (E w) μ) :
    ∫⁻ x in D, ∑' b, H b x ∂μ = ∑' w, ∫⁻ x in E w, H (t w) x ∂μ := by
  have h1 : ∀ w, ∫⁻ x in E w, H (t w) x ∂μ =
      ∑' q : G ⧸ MulAction.stabilizer G (t w), ∫⁻ x in D, H (q.out • t w) x ∂μ := by
    intro w
    haveI := cq (MulAction.stabilizer G (t w))
    rw [(hE w).setLIntegral_eq (fund hD _) _ fun s x => ?_]
    · rw [lintegral_iUnion₀ (fun q => hD.nullMeasurableSet_smul _)]
      · refine tsum_congr fun q => ?_
        rw [shift]
        refine lintegral_congr fun x => ?_
        have := hi q.out (t w) (q.out⁻¹ • x)
        rw [smul_inv_smul] at this
        exact this.symm
      · intro q q' hq
        refine hD.aedisjoint ?_
        intro h
        exact hq (by rw [← Quotient.out_eq q, ← Quotient.out_eq q', inv_injective h])
    · have := hi s (t w) x
      rw [show (s : G) • t w = t w from s.2] at this
      exact this
  rw [lintegral_tsum fun b => (hm b).aemeasurable]
  simp_rw [h1]
  rw [← ENNReal.tsum_sigma (fun w (q : G ⧸ MulAction.stabilizer G (t w)) => ∫⁻ x in D, H (q.out • t w) x ∂μ)]
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G B ht
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun p => ?_
  have : e.symm p = p.2.out • t p.1 := by
    obtain ⟨w, q⟩ := p
    change e.symm ⟨w, q⟩ = q.out • t w
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [this]

lemma pow_tsum {A : Type} (φ : A → ℝ≥0∞) (n : ℕ) : (∑' a, φ a) ^ n = ∑' t : Fin n → A, ∏ i, φ (t i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).tsum_eq, ENNReal.tsum_prod', pow_succ', ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun t => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

end P402083

open P402083 MeasureTheory OMA.S_mo_402083_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_402083_c2.main := by
  intro G X A _ _ _ _ _ μ _ _ _ D len f hD hlen hinv hf
  refine ⟨fun n t => ⟨_, fund hD _⟩, fun t E ht hE => ?_⟩
  have h1 : ∀ n, ∫⁻ x in D, orbitSum len f x ^ n ∂μ = ∑' w, ∫⁻ x in E n w, ∏ i, f (len (t n w i) x) ∂μ := by
    intro n
    have := unfold_sum hD (fun (b : Fin n → A) x => ∏ i, f (len (b i) x))
      (fun b => Finset.measurable_prod _ fun i _ => hf.comp (hlen _))
      (fun g b x => by simp [hinv]) (t n) (ht n) (E n) (hE n)
    rw [← this]
    exact lintegral_congr fun x => pow_tsum _ n
  refine ⟨h1, fun c => ?_⟩
  have hm : Measurable (orbitSum len f) := Measurable.tsum fun a => hf.comp (hlen a)
  rw [lintegral_tsum fun n => ((hm.pow_const n).const_mul (c n)).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (hm.pow_const n), h1]
