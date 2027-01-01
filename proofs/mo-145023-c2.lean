import OMAStatements.S_mo_145023_c2
import Mathlib

namespace CT145023
open OMA.S_mo_145023_c2 Filter Topology

variable {L E : Type} [NontriviallyNormedField L] [Field E] [Algebra L E] {n : ℕ}

abbrev Mt (L : Type) (n : ℕ) : Type := Matrix (Fin n) (Fin n) L

/-- Evaluation point of a matrix. -/
def pt (E : Type) [Field E] [Algebra L E] (y : Mt L n) : Fin n × Fin n → E := fun p => algebraMap L E (y p.1 p.2)

lemma poly_zero (P : MvPolynomial (Fin n × Fin n) E) (y0 : Mt L n)
    (h : ∀ᶠ y in 𝓝 y0, MvPolynomial.eval (pt E y) P = 0) : P = 0 := by
  let c : (Fin n × Fin n → L) → Mt L n := fun z => Matrix.of fun i j => z (i, j)
  have hc : Continuous c := by
    apply continuous_matrix; intro i j; exact continuous_apply (i, j)
  have h2 : ∀ᶠ z in 𝓝 (fun p : Fin n × Fin n => y0 p.1 p.2), MvPolynomial.eval (pt E (c z)) P = 0 :=
    (hc.tendsto (fun p : Fin n × Fin n => y0 p.1 p.2)).eventually h
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at h2
  obtain ⟨I, -, t, ht, hs⟩ := h2
  refine MvPolynomial.funext_set (fun p => algebraMap L E '' t p) (fun p => ?_) ?_
  · exact (infinite_of_mem_nhds _ (ht p)).image (algebraMap L E).injective.injOn
  · intro x hx
    choose z hz hz' using fun p => hx p (Set.mem_univ p)
    have := hs (a := z) (fun p _ => hz p)
    have e : pt E (c z) = x := by ext p; exact hz' p
    rw [map_zero, ← e]; exact this

lemma lift_nhds (g0 : GL (Fin n) L) {U : Set (GL (Fin n) L)} (hU : U ∈ 𝓝 g0) :
    ∀ᶠ y in 𝓝 (g0 : Mt L n), ∃ g ∈ U, (g : Mt L n) = y := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  have hd : (g0 : Mt L n).det ≠ 0 := (Matrix.isUnits_det_units g0).ne_zero
  have hc : ContinuousAt (fun y : Mt L n => (y, MulOpposite.op (y.det⁻¹ • y.adjugate))) (g0 : Mt L n) := by
    refine continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp ?_)
    exact ((continuous_id.matrix_det.continuousAt).inv₀ hd).smul continuous_id.matrix_adjugate.continuousAt
  have hinv : ∀ g : GL (Fin n) L, ((g⁻¹ : GL (Fin n) L) : Mt L n) = (g : Mt L n).det⁻¹ • (g : Mt L n).adjugate := by
    intro g
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : ∀ᶠ y in 𝓝 (g0 : Mt L n), (y, MulOpposite.op (y.det⁻¹ • y.adjugate)) ∈ V := by
    apply hc
    convert hV using 2
    simp [Units.embedProduct_apply, hinv]
  have h2 : ∀ᶠ y in 𝓝 (g0 : Mt L n), y.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt).eventually_ne hd
  filter_upwards [h1, h2] with y hy hy'
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero y hy', hVU ?_, rfl⟩
  simp only [Set.mem_preimage, Units.embedProduct_apply, hinv]
  exact hy

/-- Algebraic functions are polynomials divided by a power of det. -/
lemma alg_poly {a : GL (Fin n) L → E} (ha : a ∈ alg L E n) :
    ∃ (P : MvPolynomial (Fin n × Fin n) E) (N : ℕ), ∀ g : GL (Fin n) L,
      a g * algebraMap L E (g : Mt L n).det ^ N = MvPolynomial.eval (pt E (g : Mt L n)) P := by
  let Dt : MvPolynomial (Fin n × Fin n) E := (Matrix.of fun i j => MvPolynomial.X (i, j)).det
  have hD : ∀ y : Mt L n, MvPolynomial.eval (pt E y) Dt = algebraMap L E y.det := by
    intro y
    simp only [Dt]
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j; simp [pt]
  have hd : ∀ g : GL (Fin n) L, algebraMap L E (g : Mt L n).det ≠ 0 := by
    intro g
    simpa using (Matrix.isUnits_det_units g).ne_zero
  change a ∈ Algebra.adjoin E _ at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, rfl⟩ | rfl
    · exact ⟨MvPolynomial.X (i, j), 0, fun g => by simp [pt]⟩
    · refine ⟨1, 1, fun g => ?_⟩
      have := hd g
      simp only [pow_one, map_one, map_inv₀]
      exact inv_mul_cancel₀ this
  | algebraMap r => exact ⟨MvPolynomial.C r, 0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, N, h1⟩ := hx
    obtain ⟨Q, M, h2⟩ := hy
    refine ⟨P * Dt ^ M + Q * Dt ^ N, N + M, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, hD, ← h1, ← h2, Pi.add_apply]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨P, N, h1⟩ := hx
    obtain ⟨Q, M, h2⟩ := hy
    refine ⟨P * Q, N + M, fun g => ?_⟩
    simp only [map_mul, ← h1, ← h2, Pi.mul_apply]; ring

lemma dens {a : GL (Fin n) L → E} (ha : a ∈ alg L E n) (g0 : GL (Fin n) L) (h : ∀ᶠ g in 𝓝 g0, a g = 0) :
    a = 0 := by
  obtain ⟨P, N, hP⟩ := alg_poly ha
  have : P = 0 := by
    apply poly_zero P (g0 : Mt L n)
    filter_upwards [lift_nhds g0 h] with y hy
    obtain ⟨g, hg, rfl⟩ := hy
    rw [← hP, show a g = 0 from hg, zero_mul]
  ext g
  have h1 := hP g
  rw [this, map_zero] at h1
  refine (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ ?_)
  simpa using (Matrix.isUnits_det_units g).ne_zero

lemma trans_mem {a : GL (Fin n) L → E} (ha : a ∈ alg L E n) (h x : GL (Fin n) L) :
    (fun g => a (h * g * x)) ∈ alg L E n := by
  let φ : (GL (Fin n) L → E) →ₐ[E] (GL (Fin n) L → E) :=
    { toFun := fun a g => a (h * g * x), map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let T : Subalgebra E (GL (Fin n) L → E) := Algebra.adjoin E
    ({f | ∃ i j, f = fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L) i j)} ∪
     {fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L).det)⁻¹})
  have gen1 : ∀ i j, (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L) i j)) ∈ T :=
    fun i j => Algebra.subset_adjoin (Or.inl ⟨i, j, rfl⟩)
  have gen2 : (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L).det)⁻¹) ∈ T :=
    Algebra.subset_adjoin (Or.inr rfl)
  have : T ≤ T.comap φ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨i, j, rfl⟩ | rfl)
    · have e : φ (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L) i j)) =
          ∑ l, ∑ k, (algebraMap L E ((h : Mt L n) i k) * algebraMap L E ((x : Mt L n) l j)) •
            (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L) k l)) := by
        ext g
        change algebraMap L E (((h * g * x : GL (Fin n) L) : Mt L n) i j) = _
        simp only [Units.val_mul,
          Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      change φ _ ∈ T
      rw [e]
      exact T.sum_mem fun l _ => T.sum_mem fun k _ => T.smul_mem (gen1 k l) _
    · have e : φ (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L).det)⁻¹) =
          (algebraMap L E ((h : Mt L n).det)⁻¹ * algebraMap L E ((x : Mt L n).det)⁻¹) •
            (fun g : GL (Fin n) L => algebraMap L E ((g : Matrix (Fin n) (Fin n) L).det)⁻¹) := by
        ext g
        change algebraMap L E (((h * g * x : GL (Fin n) L) : Mt L n).det)⁻¹ = _
        simp only [Units.val_mul,
          Matrix.det_mul, mul_inv, map_mul, Pi.smul_apply, smul_eq_mul]
        ring
      change φ _ ∈ T
      rw [e]
      exact T.smul_mem gen2 _
  exact this ha

abbrev IsUp (b : GL (Fin n) L) : Prop := ∀ i j, j < i → (b : Mt L n) i j = 0

lemma densB {a : GL (Fin n) L → E} (ha : a ∈ alg L E n) (c : E) (k : Fin n → ℤ)
    (h : ∀ᶠ b : GL (Fin n) L in 𝓝 (1 : GL (Fin n) L), IsUp b → ∀ t : Fin n → Lˣ, (∀ i, (b : Mt L n) i i = t i) →
      a b = weight E k t * c) (b : GL (Fin n) L) (hb : IsUp b) (t : Fin n → Lˣ)
    (ht : ∀ i, (b : Mt L n) i i = t i) : a b = weight E k t * c := by
  obtain ⟨P, N, hP⟩ := alg_poly ha
  let up : Mt L n → Mt L n := fun y => Matrix.of fun i j => if i ≤ j then y i j else 0
  have hup : Continuous up := by
    apply continuous_matrix; intro i j
    simp only [up, Matrix.of_apply]
    split_ifs
    · exact continuous_id.matrix_elem i j
    · exact continuous_const
  have up_eq : ∀ b : GL (Fin n) L, IsUp b → up b = b := by
    intro b hb; ext i j
    simp only [up, Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact (hb i j (not_le.1 hij)).symm
  let Pu : MvPolynomial (Fin n × Fin n) E :=
    MvPolynomial.bind₁ (fun p => if p.1 ≤ p.2 then MvPolynomial.X p else 0) P
  have hPu : ∀ y : Mt L n, MvPolynomial.eval (pt E y) Pu = MvPolynomial.eval (pt E (up y)) P := by
    intro y
    simp only [Pu]
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    simp only [RingHom.coe_coe, MvPolynomial.aeval_bind₁]
    congr 2
    ext p
    by_cases hp : p.1 ≤ p.2 <;> simp [hp, pt, up]
  -- cleared form of the covariance identity
  have clear : ∀ (b : GL (Fin n) L) (_ : IsUp b) (t : Fin n → Lˣ) (_ : ∀ i, (b : Mt L n) i i = t i),
      (a b = weight E k t * c ↔ MvPolynomial.eval (pt E (b : Mt L n))
        (Pu * ∏ i, MvPolynomial.X (i, i) ^ (k i).natAbs -
          MvPolynomial.C c * ∏ i, MvPolynomial.X (i, i) ^ (N + (k i + (k i).natAbs).toNat)) = 0) := by
    intro b hb t ht
    have hne : ∀ i, algebraMap L E (t i) ≠ 0 := fun i => by simp
    have hdet : (b : Mt L n).det = ∏ i, (t i : L) := by
      rw [Matrix.det_of_isUpperTriangular (fun i j hij => hb i j hij)]
      exact Finset.prod_congr rfl fun i _ => ht i
    have hw : weight E k t * ∏ i, algebraMap L E (t i) ^ (k i).natAbs =
        ∏ i, algebraMap L E (t i) ^ (k i + (k i).natAbs).toNat := by
      rw [weight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hne i), Int.toNat_of_nonneg (by omega)]
    have h1 : ∏ i, algebraMap L E (t i) ^ (k i).natAbs ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)
    have h2 : (∏ i, algebraMap L E (t i)) ^ N ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hne i)
    rw [map_sub, map_mul, map_mul, hPu, up_eq b hb, ← hP, hdet, MvPolynomial.eval_C, map_prod, map_prod, map_prod]
    simp only [pow_add, map_mul, map_pow, MvPolynomial.eval_X, pt, ht, Finset.prod_mul_distrib]
    rw [← hw, Finset.prod_pow, sub_eq_zero]
    constructor
    · intro h; rw [h]; ring
    · intro h
      apply mul_right_cancel₀ (mul_ne_zero h1 h2)
      linear_combination h
  rw [clear b hb t ht]
  have hz : (Pu * ∏ i, MvPolynomial.X (i, i) ^ (k i).natAbs -
      MvPolynomial.C c * ∏ i, MvPolynomial.X (i, i) ^ (N + (k i + (k i).natAbs).toNat)) = 0 := by
    apply poly_zero _ ((1 : GL (Fin n) L) : Mt L n)
    have h1 := lift_nhds 1 h
    have h2 : Tendsto up (𝓝 ((1 : GL (Fin n) L) : Mt L n)) (𝓝 ((1 : GL (Fin n) L) : Mt L n)) := by
      have := hup.tendsto ((1 : GL (Fin n) L) : Mt L n)
      rwa [up_eq 1 (fun i j hij => by simp [hij.ne'])] at this
    filter_upwards [h2.eventually h1] with y hy
    obtain ⟨b', hb', hy'⟩ := hy
    have hu : IsUp b' := by
      intro i j hij
      rw [hy']; simp [up, not_le.2 hij]
    have hd : ∀ i, (b' : Mt L n) i i ≠ 0 := by
      have h3 := (Matrix.isUnits_det_units b').ne_zero
      rw [Matrix.det_of_isUpperTriangular (fun i j hij => hu i j hij)] at h3
      exact fun i => Finset.prod_ne_zero_iff.1 h3 i (Finset.mem_univ i)
    have h4 := (clear b' hu (fun i => Units.mk0 _ (hd i)) (fun i => rfl)).1 (hb' hu _ fun i => rfl)
    have h5 : ∀ i, pt E y (i, i) = pt E (b' : Mt L n) (i, i) := by
      intro i; rw [hy']; simp [pt, up]
    rw [map_sub, map_mul, map_mul, hPu, map_prod, map_prod, MvPolynomial.eval_C] at h4 ⊢
    rw [up_eq b' hu, hy'] at h4
    simp only [map_pow, MvPolynomial.eval_X] at h4 ⊢
    rw [← hy'] at h4
    simp only [h5]
    rw [← hy']
    exact h4
  rw [hz, map_zero]

lemma mulMap_inj (A S : Submodule E (GL (Fin n) L → E)) (hA : A ≤ alg L E n) (hS : S ≤ smooth L E n) :
    Function.Injective (Submodule.mulMap A S) := by
  let m := Module.Basis.ofVectorSpace E A
  have hm := m.linearIndependent
  refine (Submodule.LinearDisjoint.of_basis_left A S m ?_).injective
  rw [LinearMap.ker_eq_bot']
  intro z hz
  ext i g
  have h1 : ∀ᶠ x in 𝓝 g, ∀ i ∈ z.support, (z i : GL (Fin n) L → E) x = (z i : GL (Fin n) L → E) g := by
    rw [Filter.eventually_all_finset]
    exact fun i _ => (hS (z i).2).eventually_eq g
  have h2 : ((∑ i ∈ z.support, (z i : GL (Fin n) L → E) g • m i : A) : GL (Fin n) L → E) = 0 := by
    refine dens (hA (Subtype.property _)) g ?_
    filter_upwards [h1] with x hx
    have h3 := congrFun hz x
    rw [Submodule.mulLeftMap_apply, Finsupp.sum, Finset.sum_apply] at h3
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h3
    simp [hx i hi, mul_comm]
  have h4 := linearIndependent_iff'.1 hm z.support (fun i => (z i : GL (Fin n) L → E) g) (Subtype.ext h2)
  by_cases hi : i ∈ z.support
  · exact h4 i hi
  · rw [Finsupp.notMem_support_iff.1 hi]; rfl

end CT145023

open OMA.S_mo_145023_c2 CT145023 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_145023_c2.main := by
  classical
  intro L E _ _ _ n χ k hχ
  refine ⟨mulMap_inj _ _ le_rfl le_rfl, mulMap_inj _ _ inf_le_left inf_le_left, ?_⟩
  rw [Submodule.mulMap_range]
  apply le_antisymm
  · rw [Submodule.mulMap_range]
    refine le_inf (mul_le_mul' inf_le_left inf_le_left) (Submodule.mul_le.2 ?_)
    rintro a ⟨-, ha⟩ s ⟨-, hs⟩ b x t h1 h2
    simp only [Pi.mul_apply, ha b x t h1 h2, hs b x t h1 h2]; ring
  · rintro _ ⟨⟨x, rfl⟩, hf⟩
    let m := Module.Basis.ofVectorSpace E (alg L E n)
    have hm := m.linearIndependent
    obtain ⟨z, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft (N := smooth L E n) m).symm.surjective x
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum] at hf ⊢
    simp only [Submodule.mulMap_tmul] at hf ⊢
    set f : GL (Fin n) L → E := ∑ i ∈ z.support, (m i : GL (Fin n) L → E) * (z i : GL (Fin n) L → E) with hfdef
    let a : GL (Fin n) L → alg L E n := fun g => ∑ i ∈ z.support, (z i : GL (Fin n) L → E) g • m i
    have ha : ∀ g x, (a g : GL (Fin n) L → E) x =
        ∑ i ∈ z.support, (z i : GL (Fin n) L → E) g * (m i : GL (Fin n) L → E) x := by
      intro g x; simp [a, Submodule.coe_sum, Finset.sum_apply]
    have hfx : ∀ x, f x = ∑ i ∈ z.support, (m i : GL (Fin n) L → E) x * (z i : GL (Fin n) L → E) x := by
      intro x; simp [hfdef, Finset.sum_apply]
    have hself : ∀ g, f g = (a g : GL (Fin n) L → E) g := by
      intro g; rw [ha, hfx]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hloc : ∀ g, ∀ᶠ x in 𝓝 g, f x = (a g : GL (Fin n) L → E) x := by
      intro g
      have h1 : ∀ᶠ x in 𝓝 g, ∀ i ∈ z.support, (z i : GL (Fin n) L → E) x = (z i : GL (Fin n) L → E) g := by
        rw [Filter.eventually_all_finset]
        exact fun i _ => (show IsLocallyConstant (z i : GL (Fin n) L → E) from (z i).2).eventually_eq g
      filter_upwards [h1] with x hx
      rw [ha, hfx]; exact Finset.sum_congr rfl fun i hi => by rw [hx i hi, mul_comm]
    -- χ is trivial near 1
    have hχ1 : ∀ᶠ b : GL (Fin n) L in 𝓝 (1 : GL (Fin n) L), ∀ t : Fin n → Lˣ, (∀ i, (b : Mt L n) i i = t i) → χ t = 1 := by
      have h1 := hχ.eventually_eq 1
      rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at h1
      obtain ⟨I, hI, T, hT, hs⟩ := h1
      have h2 : ∀ i, ∀ᶠ b : GL (Fin n) L in 𝓝 (1 : GL (Fin n) L), ∀ u : Lˣ, (b : Mt L n) i i = u → u ∈ T i := by
        intro i
        have h3 : Units.val '' T i ∈ 𝓝 (((1 : GL (Fin n) L) : Mt L n) i i) := by
          have h0 : Set.range (Units.val : Lˣ → L) ∈ 𝓝 (((1 : Lˣ) : L)) := by
            refine mem_of_superset (isOpen_ne.mem_nhds (by simp : ((1 : Lˣ) : L) ≠ 0)) fun x hx => ?_
            exact ⟨Units.mk0 x hx, rfl⟩
          have h5 := Units.isEmbedding_val₀.toIsInducing.map_nhds_of_mem (1 : Lˣ) h0
          have h6 := image_mem_map (m := (Units.val : Lˣ → L)) (hT i)
          rw [show (1 : Fin n → Lˣ) i = 1 from rfl, h5] at h6
          simpa using h6
        have h4 : Continuous fun b : GL (Fin n) L => (b : Mt L n) i i := Units.continuous_val.matrix_elem i i
        filter_upwards [h4.continuousAt h3] with b hb u hu
        obtain ⟨v, hv, hv'⟩ := hb
        have : v = u := Units.ext (hv'.trans hu)
        exact this ▸ hv
      filter_upwards [Filter.eventually_all.2 h2] with b hb t ht
      have := hs (a := t) fun i _ => hb i _ (ht i)
      simpa using this
    have hcov : ∀ g, (a g : GL (Fin n) L → E) ∈ cov (weight E k) := by
      intro g b x t h1 h2
      have key : ∀ᶠ x in 𝓝 g, (a g : GL (Fin n) L → E) (b * x) - weight E k t * (a g : GL (Fin n) L → E) x = 0 := by
        filter_upwards [eventually_eventually_nhds.2 (hloc g)] with x hx
        have hmem := trans_mem (a g).2 1 x
        simp only [one_mul] at hmem
        rw [sub_eq_zero]
        refine densB hmem _ k ?_ b h1 t h2
        have hx1 : Tendsto (fun b : GL (Fin n) L => b * x) (𝓝 1) (𝓝 x) := by
          have : Continuous fun b : GL (Fin n) L => b * x := continuous_id.mul continuous_const
          simpa using this.tendsto 1
        filter_upwards [hx1.eventually hx, hχ1] with b' hb' hb'' hu t' ht'
        rw [← hb', hf b' x t' hu ht', ← hx.self_of_nhds]; simp [hb'' t' ht']
      have hmem : (fun x => (a g : GL (Fin n) L → E) (b * x) - weight E k t * (a g : GL (Fin n) L → E) x)
          ∈ alg L E n := by
        have h3 := trans_mem (a g).2 b 1
        simp only [mul_one] at h3
        exact Submodule.sub_mem _ h3 (Submodule.smul_mem _ (weight E k t) (a g).2)
      exact sub_eq_zero.1 (congrFun (dens hmem g key) x)
    have hz : ∀ i ∈ z.support, (z i : GL (Fin n) L → E) ∈ cov fun t => (χ t : E) := by
      intro i hi b g t h1 h2
      have e : a (b * g) = (χ t : E) • a g := by
        have h3 : ((a (b * g) - (χ t : E) • a g : alg L E n) : GL (Fin n) L → E) = 0 := by
          refine dens (Subtype.property _) (b * g) ?_
          have h4 : Tendsto (fun y : GL (Fin n) L => b⁻¹ * y) (𝓝 (b * g)) (𝓝 g) := by
            have : Continuous fun y : GL (Fin n) L => b⁻¹ * y := continuous_const.mul continuous_id
            simpa using this.tendsto (b * g)
          filter_upwards [hloc (b * g), h4.eventually (hloc g)] with y hy hy'
          have h5 := hf b (b⁻¹ * y) t h1 h2
          have h6 := hcov g b (b⁻¹ * y) t h1 h2
          rw [mul_inv_cancel_left] at h5 h6
          simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hy, h5, h6, ← hy']; ring
        exact sub_eq_zero.1 (Subtype.ext h3)
      have h7 := linearIndependent_iff'.1 hm z.support
        (fun i => (z i : GL (Fin n) L → E) (b * g) - (χ t : E) * (z i : GL (Fin n) L → E) g) (by
          simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
          exact sub_eq_zero.2 e)
      exact sub_eq_zero.1 (h7 i hi)
    let J : Submodule E (alg L E n) := (cov (weight E k)).comap (alg L E n).subtype
    obtain ⟨J', hJ⟩ := J.exists_isCompl
    let π : alg L E n →ₗ[E] J := J.projectionOnto J' hJ
    have hπ : ∀ x : J, π x = x := fun x => Submodule.projectionOnto_apply_left hJ x
    have hfin : f = ∑ i ∈ z.support, ((π (m i) : alg L E n) : GL (Fin n) L → E) * (z i : GL (Fin n) L → E) := by
      ext g
      have h1 : ((π (a g) : J) : alg L E n) = a g := by
        exact congrArg Subtype.val (hπ ⟨a g, hcov g⟩)
      rw [hself, ← h1]
      simp only [a, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Pi.mul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hfin]
    exact Submodule.sum_mem _ fun i hi => Submodule.mul_mem_mul ⟨(π (m i) : alg L E n).2, (π (m i)).2⟩
      ⟨(z i).2, hz i hi⟩
