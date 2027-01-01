import OMAStatements.S_mo_105478_c2
import Mathlib

namespace P105478
open FirstOrder FirstOrder.Language OMA.S_mo_105478_c2
open scoped Quaternion

/-- the bilinear product with given structure constants -/
noncomputable def prodOf {K : Type} [Field K] {n : ℕ} (c : Fin n × Fin n × Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.mk₂ K (fun x y k => ∑ i, ∑ j, c (i, j, k) * x i * y j)
    (fun x x' y => by
      funext k
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun a x y => by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun x y y' => by
      funext k
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun a x y => by
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma prodOf_apply {K : Type} [Field K] {n : ℕ} (c : Fin n × Fin n × Fin n → K) (x y : Fin n → K)
    (k : Fin n) : prodOf c x y k = ∑ i, ∑ j, c (i, j, k) * x i * y j := rfl

lemma eq_prodOf {K : Type} [Field K] {n : ℕ} (m : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) :
    prodOf (fun q => m (Pi.single q.1 1) (Pi.single q.2.1 1) q.2.2) = m := by
  refine LinearMap.ext_basis (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) fun a b => ?_
  funext k
  rw [prodOf_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi; simp [Pi.single_apply, hi]
  · simp

lemma realize_coord {K : Type} [Field K] [Ring.CompatibleRing K] (n : ℕ) (k : Fin n) (v : Var n → K) :
    (coord n k).realize v = prodOf (fun q => v (.inl (.inl (.inr q)))) (fun i => v (.inl (.inr i)))
      (fun j => v (.inr j)) k := by
  rw [coord, Ring.realize_termOfFreeCommRing, prodOf_apply]
  simp [map_sum]

lemma realize_phi (K : Type) [Field K] [Ring.CompatibleRing K] (n : ℕ) :
    K ⊨ phi n ↔ HasDivAlg K n := by
  unfold phi HasDivAlg
  by_cases hn : n = 0
  · rw [if_pos hn]
    simp [hn, Sentence.Realize, Formula.Realize]
  · rw [if_neg hn, Sentence.Realize, Formula.realize_iExs]
    simp only [Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf, Formula.realize_sup,
      Formula.realize_equal, realize_coord, Ring.realize_zero, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨hn, prodOf c, fun x y h => ?_⟩
      exact (hc x y fun k => congrFun h k).imp (fun h => funext h) (fun h => funext h)
    · rintro ⟨-, m, hm⟩
      refine ⟨fun q => m (Pi.single q.1 1) (Pi.single q.2.1 1) q.2.2, fun x y h => ?_⟩
      have h1 : m x y = 0 := by
        rw [← eq_prodOf m]
        exact funext h
      exact (hm x y h1).imp (fun h => congrFun h) (fun h => congrFun h)

/-- Transfer from any vector space of dimension `n`. -/
lemma transfer {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ)
    (hn : n ≠ 0) (hV : Module.finrank K V = n) (m : V →ₗ[K] V →ₗ[K] V)
    (hm : ∀ x y, m x y = 0 → x = 0 ∨ y = 0) : HasDivAlg K n := by
  have e : (Fin n → K) ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  refine ⟨hn, (m.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap, fun x y h => ?_⟩
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff] at h
  exact (hm _ _ h).imp (fun h => by simpa using h) (fun h => by simpa using h)

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma sum_zero {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : a = 0 ∧ b = 0 :=
  (add_eq_zero_iff_of_nonneg ha hb).1 h

lemma dim1 : HasDivAlg K 1 :=
  transfer (V := K) 1 one_ne_zero (by simp) (LinearMap.mul K K) fun x y h => by simpa using h

lemma dim2 : HasDivAlg K 2 := by
  refine transfer (V := K × K) 2 two_ne_zero (by simp)
    (LinearMap.mk₂ K (fun x y : K × K => (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1))
      (fun x x' y => by ext <;> simp <;> ring) (fun a x y => by ext <;> simp <;> ring)
      (fun x y y' => by ext <;> simp <;> ring) (fun a x y => by ext <;> simp <;> ring)) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [LinearMap.mk₂_apply, Prod.mk_eq_zero] at h ⊢
  have h1 : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = 0 := by
    have : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by ring
    rw [this, h.1, h.2]; ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := sum_zero (sq_nonneg a) (sq_nonneg b) h2
    exact Or.inl ⟨by simpa using this.1, by simpa using this.2⟩
  · have := sum_zero (sq_nonneg c) (sq_nonneg d) h2
    exact Or.inr ⟨by simpa using this.1, by simpa using this.2⟩

lemma dim4 : HasDivAlg K 4 :=
  transfer (V := ℍ[K]) 4 (by norm_num) Quaternion.finrank_eq_four (LinearMap.mul K ℍ[K])
    fun x y h => by simpa using h

/-- The Cayley-Dickson double of the quaternions. -/
lemma dim8 : HasDivAlg K 8 := by
  refine transfer (V := ℍ[K] × ℍ[K]) 8 (by norm_num)
    (by rw [Module.finrank_prod, Quaternion.finrank_eq_four])
    (LinearMap.mk₂ K (fun x y : ℍ[K] × ℍ[K] => (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1))
      (fun x x' y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add]; abel
        · simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add]; abel)
      (fun a x y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_sub]
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_add])
      (fun x y y' => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, star_add]; abel
        · simp only [Prod.fst_add, Prod.snd_add, add_mul, mul_add, star_add]; abel)
      (fun a x y => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_sub,
            Quaternion.star_smul]
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, mul_smul_comm, smul_add,
            Quaternion.star_smul])) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [LinearMap.mk₂_apply, Prod.mk_eq_zero] at h ⊢
  have h1 : (Quaternion.normSq a + Quaternion.normSq b) * (Quaternion.normSq c + Quaternion.normSq d)
      = 0 := by
    have : (Quaternion.normSq a + Quaternion.normSq b) * (Quaternion.normSq c + Quaternion.normSq d) =
        Quaternion.normSq (a * c - star d * b) + Quaternion.normSq (d * a + b * star c) := by
      simp only [Quaternion.normSq_def']
      simp
      ring
    rw [this, h.1, h.2]; simp
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := sum_zero Quaternion.normSq_nonneg Quaternion.normSq_nonneg h2
    exact Or.inl ⟨Quaternion.normSq_eq_zero.1 this.1, Quaternion.normSq_eq_zero.1 this.2⟩
  · have := sum_zero Quaternion.normSq_nonneg Quaternion.normSq_nonneg h2
    exact Or.inr ⟨Quaternion.normSq_eq_zero.1 this.1, Quaternion.normSq_eq_zero.1 this.2⟩

end

/-- In odd dimension `n > 1` over a real closed field there are always zero divisors. -/
lemma odd_dim {R : Type} [Field R] [IsRealClosed R] (n : ℕ) (hn : Odd n) (h : HasDivAlg R n) :
    n = 1 := by
  obtain ⟨h0, m, hm⟩ := h
  by_contra h1
  have h2 : 1 < n := by omega
  set a : Fin n → R := Pi.single ⟨0, by omega⟩ 1 with ha
  set b : Fin n → R := Pi.single ⟨1, h2⟩ 1 with hb
  have ha0 : a ≠ 0 := by simp [ha]
  have hinj : Function.Injective (m a) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => (hm a x hx).resolve_left ha0
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofInjectiveEndo (m a) hinj
  have he : ∀ x, e x = m a x := fun x => rfl
  set T : Module.End R (Fin n → R) := e.symm.toLinearMap ∘ₗ m b with hT
  have hdeg : Odd T.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]; simpa using hn
  obtain ⟨l, hl⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
  obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T l).2 hl).exists_hasEigenvector
  have h3 : e.symm (m b x) = l • x := hx.apply_eq_smul
  have h4 : m b x = l • m a x := by
    rw [LinearEquiv.symm_apply_eq, map_smul, he] at h3
    exact h3
  have h5 : m (b - l • a) x = 0 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h4, sub_self]
  rcases hm _ _ h5 with h6 | h6
  · have h7 := congrFun h6 ⟨1, h2⟩
    simp [ha, hb] at h7
  · exact hx.2 h6

end P105478

theorem OMA.solution : type_of% @OMA.S_mo_105478_c2.main := by
  refine ⟨fun K _ _ n => P105478.realize_phi K n, fun K _ _ _ _ n hn => ?_, fun R _ _ _ n hn => ?_⟩
  · rw [P105478.realize_phi]
    rcases hn with rfl | rfl | rfl | rfl
    exacts [P105478.dim1, P105478.dim2, P105478.dim4, P105478.dim8]
  · rw [P105478.realize_phi]
    refine ⟨P105478.odd_dim n hn, ?_⟩
    rintro rfl
    exact P105478.transfer (V := R) 1 one_ne_zero (by simp) (LinearMap.mul R R)
      fun x y h => by simpa using h
