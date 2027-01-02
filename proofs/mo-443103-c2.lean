import OMAStatements.S_mo_443103_c2
import Mathlib

namespace QbreveProof
open OMA.S_mo_443103_c2
open scoped TensorProduct

section
variable (L G : Type) [Field L] [Group G] [MulSemiringAction G L]

lemma toF_tmul (a b : L) (σ : G) : toFunctions L G (a ⊗ₜ b) σ = a * σ • b := by
  exact Algebra.TensorProduct.lift_tmul (AlgHom.id (Fix L G) L)
    (MulSemiringAction.toAlgHom (Fix L G) L σ) (fun _ _ => Commute.all _ _) a b

lemma act_tmul (a b : L) (g h : G) : act L G g h (a ⊗ₜ b) = (g • a) ⊗ₜ (h • b) := by
  simp [act]

lemma indep {ι : Type} (b : ι → L) (hb : LinearIndependent (Fix L G) b) :
    LinearIndependent L (fun i => (fun g : G => g • b i)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have hinj := hb.injective
  have h1 : LinearIndepOn (Fix L G) id ((s.image b : Finset L) : Set L) := by
    have := hb.linearIndepOn_id
    exact this.mono (by intro x hx; simp at hx; obtain ⟨i, _, rfl⟩ := hx; exact ⟨i, rfl⟩)
  have h2 := FixedPoints.linearIndependent_smul_of_linearIndependent G L h1
  let e : s → ((s.image b : Finset L) : Set L) := fun i => ⟨b i, by simpa using ⟨i, i.2, rfl⟩⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (hinj (congrArg Subtype.val hij))
  exact LinearIndependent.comp h2 e he

lemma inj : Function.Injective (toFunctions L G) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace (Fix L G) L
  let B := b.baseChange L
  have hB : ∀ i, B i = (1 : L) ⊗ₜ b i := fun i => Module.Basis.baseChange_apply _ _ _
  have hli := indep L G b b.linearIndependent
  have hrep : t = ∑ i ∈ (B.repr t).support, (B.repr t i) • B i := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rfl
  have hz : ∑ i ∈ (B.repr t).support, (B.repr t i) • (fun g : G => g • b i) = 0 := by
    rw [← ht]
    conv_rhs => rw [hrep]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext g
    rw [hB, TensorProduct.smul_tmul', toF_tmul]
    simp
  have hc := linearIndependent_iff'.1 hli _ _ hz
  have : B.repr t = 0 := by
    ext i
    by_cases hi : i ∈ (B.repr t).support
    · simpa using hc i hi
    · simpa using hi
  simpa using this

lemma equivar (g h σ : G) (t : R2 L G) :
    toFunctions L G (act L G g h t) σ = g • toFunctions L G t (g⁻¹ * σ * h) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [act_tmul, toF_tmul, toF_tmul, smul_mul', smul_smul, smul_smul]
    congr 2
    group
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]

lemma invar (t : R2 L G) :
    (∀ g h, act L G g h t = t) ↔ ∃ c : Fix L G, algebraMap _ _ c = t := by
  constructor
  · intro ht
    have h1 : ∀ σ, toFunctions L G t σ = toFunctions L G t 1 := by
      intro σ
      have := equivar L G 1 σ 1 t
      rw [ht] at this
      simpa using this.symm
    have h2 : ∀ g : G, g • toFunctions L G t 1 = toFunctions L G t 1 := by
      intro g
      have := equivar L G g 1 1 t
      rw [ht, h1 (g⁻¹ * 1 * 1)] at this
      exact this.symm
    refine ⟨⟨toFunctions L G t 1, h2⟩, inj L G ?_⟩
    funext σ
    rw [AlgHom.commutes, h1 σ]
    rfl
  · rintro ⟨c, rfl⟩ g h
    exact AlgHom.commutes _ _

lemma invarGL (n : ℕ) (u : GL (Fin n) (R2 L G)) :
    (∀ g h, Matrix.GeneralLinearGroup.map (act L G g h : R2 L G →+* R2 L G) u = u) ↔
      ∃ v : GL (Fin n) (Fix L G),
        Matrix.GeneralLinearGroup.map (algebraMap (Fix L G) (R2 L G)) v = u := by
  constructor
  · intro hu
    have key : ∀ w : GL (Fin n) (R2 L G),
        (∀ g h, Matrix.GeneralLinearGroup.map (act L G g h : R2 L G →+* R2 L G) w = w) →
        ∃ M : Matrix (Fin n) (Fin n) (Fix L G), M.map (algebraMap (Fix L G) (R2 L G)) = w.1 := by
      intro w hw
      have : ∀ i j, ∃ c : Fix L G, algebraMap _ (R2 L G) c = w.1 i j := by
        intro i j
        rw [← invar]
        intro g h
        have := congrArg (fun z : GL (Fin n) (R2 L G) => z.1 i j) (hw g h)
        exact this
      choose M hM using this
      exact ⟨Matrix.of M, by ext i j; exact hM i j⟩
    obtain ⟨M, hM⟩ := key u hu
    obtain ⟨N, hN⟩ := key u⁻¹ (fun g h => by rw [map_inv, hu])
    have hi : Function.Injective (algebraMap (Fix L G) (R2 L G)) :=
      (algebraMap (Fix L G) (R2 L G)).injective
    have hi' : Function.Injective
        (fun M : Matrix (Fin n) (Fin n) (Fix L G) => M.map (algebraMap (Fix L G) (R2 L G))) :=
      Matrix.map_injective hi
    have h1 : M * N = 1 := by
      apply hi'
      change (M * N).map _ = (1 : Matrix (Fin n) (Fin n) (Fix L G)).map _
      rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero _) (map_one _)]
      exact u.mul_inv
    have h2 : N * M = 1 := by
      apply hi'
      change (N * M).map _ = (1 : Matrix (Fin n) (Fin n) (Fix L G)).map _
      rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero _) (map_one _)]
      exact u.inv_mul
    exact ⟨⟨M, N, h1, h2⟩, Units.ext hM⟩
  · rintro ⟨v, rfl⟩ g h
    apply Units.ext
    ext i j
    exact AlgHom.commutes (act L G g h) (v.1 i j)

end

section
variable (p : ℕ) [Fact p.Prime]


noncomputable def j : ℤ_[p] →+* (Qbreve p) :=
  (algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p)).comp
    ((WittVector.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).comp (WittVector.equiv p).symm.toRingHom)

lemma j_eq (z : ℤ_[p]) : j p z = algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p)
    (WittVector.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ((WittVector.equiv p).symm z)) := rfl

lemma j_inj : Function.Injective (j p) := by
  refine (IsFractionRing.injective (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p)).comp
    ((WittVector.map_injective _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).comp
      (WittVector.equiv p).symm.injective)

noncomputable def J : ℚ_[p] →+* (Qbreve p) := IsFractionRing.lift (j_inj p)

lemma J_coe (x : ℤ_[p]) : J p (algebraMap ℤ_[p] ℚ_[p] x) = j p x :=
  IsFractionRing.lift_algebraMap _ _

lemma frob_alg (x : WittVector p (AlgebraicClosure (ZMod p))) :
    WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) (algebraMap _ (Qbreve p) x) =
      algebraMap _ (Qbreve p) (WittVector.frobenius x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p (AlgebraicClosure (ZMod p))) x

lemma fixedW (x : WittVector p (AlgebraicClosure (ZMod p))) (hx : WittVector.frobenius x = x) :
    ∃ y : ℤ_[p], j p y = algebraMap _ (Qbreve p) x := by
  have h1 : ∀ n, ∃ c : ZMod p, algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c = x.coeff n := by
    intro n
    have h := congrArg (fun z => WittVector.coeff z n) hx
    simp only [WittVector.coeff_frobenius_charP] at h
    have : CharP (AlgebraicClosure (ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
    have h2 := (Subfield.mem_bot_iff_pow_eq_self (F := (AlgebraicClosure (ZMod p))) (p := p)).2 h
    have h3 : (⊥ : Subfield (AlgebraicClosure (ZMod p))) ≤ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).fieldRange := bot_le
    exact h3 h2
  choose c hc using h1
  refine ⟨WittVector.equiv p (WittVector.mk p c), ?_⟩
  rw [j_eq, RingEquiv.symm_apply_apply]
  refine congrArg (algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p)) ?_
  ext n
  rw [WittVector.map_coeff, WittVector.coeff_mk, hc]

lemma frob_J (y : ℚ_[p]) : WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) (J p y) = J p y := by
  have h0 : ∀ z : ℤ_[p], WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) (j p z) = j p z := by
    intro z
    rw [j_eq, frob_alg]
    refine congrArg (algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p)) ?_
    ext n
    rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff]
    rw [← map_pow, ZMod.pow_card]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) y
  rw [map_div₀, map_div₀, J_coe, J_coe, h0, h0]

lemma fixedL (x : (Qbreve p)) (hx : WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) x = x) : ∃ y, J p y = x := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (AlgebraicClosure (ZMod p))) x
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' a ha0
  obtain ⟨n, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' b hb0
  have hp : (p : (Qbreve p)) ≠ 0 := by
    have : ((p : WittVector p (AlgebraicClosure (ZMod p)))) ≠ 0 := WittVector.p_nonzero p (AlgebraicClosure (ZMod p))
    have h2 := (map_ne_zero_iff (algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p))
      (IsFractionRing.injective (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p))).2 this
    simpa using h2
  have hv : algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) v ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p))).2 v.ne_zero
  have huv : algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) (u * ((v⁻¹ : (WittVector p (AlgebraicClosure (ZMod p)))ˣ) : WittVector p (AlgebraicClosure (ZMod p)))) =
      algebraMap _ (Qbreve p) (u : WittVector p (AlgebraicClosure (ZMod p))) / algebraMap _ (Qbreve p) (v : WittVector p (AlgebraicClosure (ZMod p))) := by
    rw [eq_div_iff hv, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  have hform : algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) ((p : WittVector p (AlgebraicClosure (ZMod p))) ^ m * u) /
      algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) ((p : WittVector p (AlgebraicClosure (ZMod p))) ^ n * v) =
      ((p : (Qbreve p)) ^ m / (p : (Qbreve p)) ^ n) *
        algebraMap (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) (u * ((v⁻¹ : (WittVector p (AlgebraicClosure (ZMod p)))ˣ) : WittVector p (AlgebraicClosure (ZMod p)))) := by
    rw [huv]; simp only [map_mul, map_pow, map_natCast]; field_simp
  rw [hform] at hx ⊢
  have hq : ((p : (Qbreve p)) ^ m / (p : (Qbreve p)) ^ n) ≠ 0 := div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)
  rw [map_mul, map_div₀, map_pow, map_pow, map_natCast, frob_alg] at hx
  have h3 := IsFractionRing.injective (WittVector p (AlgebraicClosure (ZMod p))) (Qbreve p) (mul_left_cancel₀ hq hx)
  obtain ⟨y, hy⟩ := fixedW p _ h3
  refine ⟨(p : ℚ_[p]) ^ m / (p : ℚ_[p]) ^ n * algebraMap ℤ_[p] ℚ_[p] y, ?_⟩
  rw [map_mul, J_coe, hy, map_div₀, map_pow, map_pow, map_natCast]

lemma mem_fix (x : (Qbreve p)) : x ∈ Fix (Qbreve p) (FrobGroup p) ↔
    WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) x = x := by
  constructor
  · intro h
    exact h ⟨_, Subgroup.mem_zpowers _⟩
  · intro h g
    obtain ⟨g, hg⟩ := g
    have hs : (WittVector.FractionRing.frobenius p (AlgebraicClosure (ZMod p)) : RingAut (Qbreve p)) ∈
        MulAction.stabilizer (RingAut (Qbreve p)) x := h
    exact (Subgroup.zpowers_le.2 hs) hg

lemma fixQp : Nonempty (Fix (Qbreve p) (FrobGroup p) ≃+* ℚ_[p]) := by
  let f : ℚ_[p] →+* Fix (Qbreve p) (FrobGroup p) :=
    (J p).codRestrict (Fix (Qbreve p) (FrobGroup p)) fun y => (mem_fix p _).2 (frob_J p y)
  refine ⟨(RingEquiv.ofBijective f ⟨f.injective, ?_⟩).symm⟩
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := fixedL p x ((mem_fix p x).1 hx)
  exact ⟨y, Subtype.ext hy⟩

end

end QbreveProof

theorem OMA.solution : type_of% @OMA.S_mo_443103_c2.main := by
  refine ⟨fun L G _ _ _ => ⟨QbreveProof.inj L G, QbreveProof.equivar L G, QbreveProof.invar L G,
    QbreveProof.invarGL L G⟩, fun p _ => QbreveProof.fixQp p⟩
