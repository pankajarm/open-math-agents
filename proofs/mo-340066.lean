import OMAStatements.S_mo_340066

namespace OMA.S_mo_340066.Sol

open OMA.S_mo_340066
open Set Function Matrix
open scoped Classical ComplexConjugate BigOperators Matrix Topology

noncomputable section


theorem rows_facts (m : ℕ) (hm : 2 ≤ m) :
    3 + rows m ≤ Fintype.card (Index m) ∧ rows m * m = Fintype.card (Index m) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  unfold rows
  split_ifs with h2 h3
  · subst h2; norm_num
  · subst h3; norm_num
  · constructor
    · omega
    · ring

theorem A5_simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

theorem A5_not_cyclic : ¬ IsCyclic A5 := by
  intro h
  have : IsMulCommutative A5 := inferInstance
  have hp := Group.is_simple_iff_prime_card.mp A5_simple
  have h2 : 2 * Nat.card A5 = 120 := by
    rw [two_mul_nat_card_alternatingGroup]; simp; rfl
  have h60 : Nat.card A5 = 60 := by omega
  rw [h60] at hp
  have h2d : (2 : ℕ) ∣ 60 := ⟨30, rfl⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega

theorem simplyConnected_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, SimplyConnectedSpace (X i)] : SimplyConnectedSpace (∀ i, X i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

/-- Covering-space input: a free continuous action of a finite group on a compact Hausdorff
space gives a quotient covering map onto the orbit space. -/
theorem covering_of_free {G E : Type*} [Group G] [Finite G] [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] [T2Space E] [CompactSpace E]
    (hfree : ∀ a : G, ∀ f : E, a • f = f → a = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G := by
  have : IsCancelSMul G E := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    exact fun a f h => hfree a f h
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- Fundamental group of the base of a simply connected Galois cover is the deck group. -/
theorem pi1_of_covering {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G E)) G)
    (x : Quotient (MulAction.orbitRel G E)) :
    Nonempty (FundamentalGroup (Quotient (MulAction.orbitRel G E)) x ≃* G) := by
  obtain ⟨e, rfl⟩ := Quotient.mk_surjective x
  exact ⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' G).symm⟩


/-- Generalized Vandermonde: a nonzero vector killed by the first `k` power sums of distinct nodes
has more than `k` nonzero entries. -/
theorem vandermonde_support {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (hv : Function.Injective v) (w : ι → ℂ) (k : ℕ) (h : ∀ a < k, ∑ i, v i ^ a * w i = 0)
    (hw : w ≠ 0) : k < (Finset.univ.filter (fun i => w i ≠ 0)).card := by
  by_contra hk
  push Not at hk
  set S := Finset.univ.filter (fun i => w i ≠ 0) with hS
  let e : Fin S.card ≃ S := S.equivFin.symm
  let u : Fin S.card → ℂ := fun j => v (e j)
  have hu : Function.Injective u := hv.comp (Subtype.val_injective.comp e.injective)
  have hdet : (Matrix.vandermonde u).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hu
  have hmul : (Matrix.vandermonde u).transpose *ᵥ (fun j => w (e j)) = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have h1 : ∑ j : Fin S.card, u j ^ (a : ℕ) * w (e j) = ∑ s : S, v s ^ (a : ℕ) * w s :=
      e.sum_comp (fun s : S => v s ^ (a : ℕ) * w s)
    rw [h1, Finset.sum_coe_sort S (fun i => v i ^ (a : ℕ) * w i)]
    rw [Finset.sum_filter_of_ne (fun i _ hne => by
      intro hw0; apply hne; rw [hw0, mul_zero])]
    exact h a (lt_of_lt_of_le a.isLt hk)
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  apply hw
  funext i
  by_contra hi
  have hi' : w i ≠ 0 := hi
  have hiS : i ∈ S := by simp [hS, hi']
  have := congr_fun h0 (e.symm ⟨i, hiS⟩)
  simp at this
  exact hi' this

theorem node_injective (m : ℕ) : Function.Injective (node (m := m)) := by
  intro i j h
  unfold node at h
  exact (Fintype.equivFin (Index m)).injective (Fin.val_injective (Nat.cast_injective h))

theorem support_gt {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (z : Coord m) (hz : z ≠ 0)
    (heq : equations k z) : k < (Finset.univ.filter (fun i => z i ≠ 0)).card := by
  have hw : (fun i => z i ^ m) ≠ 0 := by
    intro h0
    apply hz
    funext i
    have := congr_fun h0 i
    simp only [Pi.zero_apply] at this
    exact pow_eq_zero_iff (by omega) |>.mp this
  have := vandermonde_support node (node_injective m) (fun i => z i ^ m) k
    (fun a ha => heq ⟨a, ha⟩) hw
  convert this using 3 with i
  simp [pow_eq_zero_iff (show m ≠ 0 by omega)]

theorem minor_det_ne_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (z : Coord m) (hz : z ≠ 0)
    (heq : equations k z) : ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0 := by
  set S := Finset.univ.filter (fun i => z i ≠ 0) with hS
  have hk := support_gt hm k z hz heq
  let s : Fin k ↪ Index m :=
    (Fin.castLEEmb hk.le).trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have hs : ∀ b, z (s b) ≠ 0 := by
    intro b
    have := (S.equivFin.symm (Fin.castLE hk.le b)).2
    exact (Finset.mem_filter.mp this).2
  refine ⟨s, ?_⟩
  have hM : minor k z s = (Matrix.vandermonde (fun b => node (s b))).transpose *
      Matrix.diagonal (fun b => (m : ℂ) * z (s b) ^ (m - 1)) := by
    ext a b
    simp [minor, Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero ?_ ?_
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr ((node_injective m).comp s.injective)
  · rw [Finset.prod_ne_zero_iff]
    intro b _
    refine mul_ne_zero ?_ (pow_ne_zero _ (hs b))
    exact_mod_cast (show m ≠ 0 by omega)

theorem root_prim {m : ℕ} (hm : 1 ≤ m) : IsPrimitiveRoot (root m) m :=
  Complex.isPrimitiveRoot_exp m (by omega)

theorem weight_pow {m : ℕ} (hm : 1 ≤ m) (i : Index m) : weight i ^ m = 1 := by
  unfold weight
  rw [← pow_mul, mul_comm, pow_mul, (root_prim hm).pow_eq_one, one_pow]

theorem norm_weight {m : ℕ} (hm : 1 ≤ m) (i : Index m) : ‖weight i‖ = 1 := by
  unfold weight
  rw [norm_pow, (root_prim hm).norm'_eq_one (by omega), one_pow]

theorem rotate_rankOne {m : ℕ} (z : Coord m) :
    rotate (rankOne z) = rankOne (fun i => weight i * z i) := by
  funext i j
  simp only [rotate, rankOne, map_mul]
  ring

theorem norm_weight_mul {m : ℕ} (hm : 1 ≤ m) (z : Coord m) :
    ‖(fun i => weight i * z i : Coord m)‖ = ‖z‖ := by
  have h : ∀ i, ‖weight i * z i‖₊ = ‖z i‖₊ := by
    intro i
    rw [nnnorm_mul]
    have : ‖weight i‖₊ = 1 := by
      rw [← NNReal.coe_eq_one, coe_nnnorm]; exact norm_weight hm i
    rw [this, one_mul]
  simp only [Pi.norm_def, h]


theorem rotate_mem_locus {m : ℕ} (hm : 1 ≤ m) (z : Coord m) (hz1 : ‖z‖ = 1)
    (heq : equations (rows m) z) : rotate (rankOne z) ∈ locus m := by
  refine ⟨fun i => weight i * z i, by rw [norm_weight_mul hm]; exact hz1, ?_, rotate_rankOne z⟩
  intro a
  have := heq a
  simpa [mul_pow, weight_pow hm] using this

theorem same_block {m : ℕ} (hm : 1 ≤ m) (z : Coord m) (h : rotate (rankOne z) = rankOne z)
    (i j : Index m) (hi : z i ≠ 0) (hj : z j ≠ 0) : i.1 = j.1 := by
  have hij := congr_fun (congr_fun h i) j
  simp only [rotate, rankOne] at hij
  have hne : z i * conj (z j) ≠ 0 := mul_ne_zero hi (by simpa using hj)
  have h1 : weight i * conj (weight j) = 1 := by
    have := mul_right_cancel₀ hne (hij.trans (one_mul _).symm)
    exact this
  have h2 : weight i = weight j := by
    rw [← Complex.inv_eq_conj (norm_weight hm j)] at h1
    have hwj : weight j ≠ 0 := by
      intro h0; have := norm_weight hm j; rw [h0, norm_zero] at this; exact zero_ne_one this
    field_simp at h1
    exact h1
  unfold weight at h2
  exact Fin.ext ((root_prim hm).pow_inj i.1.isLt j.1.isLt h2)

theorem rotate_ne {m : ℕ} (hm : 1 ≤ m) (z : Coord m) (hz : z ≠ 0)
    (heq : equations (rows m) z) : rotate (rankOne z) ≠ rankOne z := by
  intro h
  have hk := support_gt hm (rows m) z hz heq
  set S := Finset.univ.filter (fun i => z i ≠ 0) with hS
  obtain ⟨i0, hi0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hle : S.card ≤ (Finset.univ : Finset (Fin (rows m))).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.2)
    · intro i _; simp
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have h0 := (Finset.mem_filter.mp hi0).2
      exact Prod.ext ((same_block hm z h i i0 hi' h0).trans (same_block hm z h j i0 hj' h0).symm) hij
  simp at hle
  omega

theorem rotate_locus {m : ℕ} (hm : 1 ≤ m) (p : ArrayC m) (hp : p ∈ locus m) :
    rotate p ∈ locus m ∧ rotate p ≠ p := by
  obtain ⟨z, hz1, heq, rfl⟩ := hp
  have hz : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
  exact ⟨rotate_mem_locus hm z hz1 heq, rotate_ne hm z hz heq⟩

theorem exists_point {m : ℕ} (hm : 2 ≤ m) :
    ∃ z : Coord m, ‖z‖ = 1 ∧ equations (rows m) z := by
  let A : (Index m → ℂ) →ₗ[ℂ] (Fin (rows m) → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun (a : Fin (rows m)) (i : Index m) => node i ^ a.val)
  have hlt : Module.finrank ℂ (Fin (rows m) → ℂ) < Module.finrank ℂ (Index m → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have := (rows_facts m hm).1
    omega
  obtain ⟨w, hwk, hw0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := A) hlt)
  have hm0 : m ≠ 0 := by omega
  let z : Coord m := fun i => w i ^ ((m : ℂ)⁻¹)
  have hzw : ∀ i, z i ^ m = w i := fun i => Complex.cpow_nat_inv_pow (w i) hm0
  have hz : z ≠ 0 := by
    intro h0
    apply hw0
    funext i
    rw [← hzw i, h0]
    simp [hm0]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
  refine ⟨c • z, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnz]
  · intro a
    have hA := congr_fun (LinearMap.mem_ker.mp hwk) a
    simp only [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at hA
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hzw]
    have : ∑ i, node i ^ a.val * (c ^ m * w i) = c ^ m * ∑ i, node i ^ a.val * w i := by
      rw [Finset.mul_sum]; congr 1; funext i; ring
    rw [this, hA, mul_zero]

theorem piece_nonempty {m : ℕ} (hm : 2 ≤ m) : Nonempty (Piece m) := by
  obtain ⟨z, hz1, heq⟩ := exists_point hm
  exact ⟨⟨rankOne z, z, hz1, heq, rfl⟩⟩

theorem rankOne_continuous (m : ℕ) : Continuous (rankOne (m := m)) := by
  unfold rankOne
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))

theorem locus_compact (m : ℕ) : IsCompact (locus m) := by
  have hK : IsCompact {z : Coord m | ‖z‖ = 1 ∧ equations (rows m) z} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter (isClosed_eq continuous_norm continuous_const)
      have hset : {z : Coord m | equations (rows m) z} =
          ⋂ a : Fin (rows m), {z : Coord m | ∑ i, node i ^ a.val * z i ^ m = 0} := by
        ext z; simp [equations]
      show IsClosed {z : Coord m | equations (rows m) z}
      rw [hset]
      exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Coord m)) (r := 1)).subset ?_
      intro z hz
      simp [hz.1]
  have : locus m = rankOne '' {z : Coord m | ‖z‖ = 1 ∧ equations (rows m) z} := by
    ext p
    constructor
    · rintro ⟨z, h1, h2, rfl⟩; exact ⟨z, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨z, h1, h2, rfl⟩
  rw [this]
  exact hK.image (rankOne_continuous m)

instance piece_compact (m : ℕ) : CompactSpace (Piece m) :=
  isCompact_iff_compactSpace.mp (locus_compact m)

theorem piece_facts (m : ℕ) (hm : 2 ≤ m) :
    3 + rows m ≤ Fintype.card (Index m) ∧
      rows m * m = Fintype.card (Index m) ∧
      Nonempty (Piece m) ∧ CompactSpace (Piece m) ∧
      (∀ k, 1 ≤ k → k ≤ rows m → ∀ z : Coord m, z ≠ 0 → equations k z →
        ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0) ∧
      (∀ p ∈ locus m, rotate p ∈ locus m ∧ rotate p ≠ p) :=
  ⟨(rows_facts m hm).1, (rows_facts m hm).2, piece_nonempty hm, piece_compact m,
    fun k _ _ z hz heq => minor_det_ne_zero (by omega) k z hz heq,
    fun p hp => rotate_locus (by omega) p hp⟩

theorem rotate_iterate {m : ℕ} (n : ℕ) (p : ArrayC m) :
    rotate^[n] p = fun i j => (weight i * conj (weight j)) ^ n * p i j := by
  induction n with
  | zero => funext i j; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i j
    simp only [rotate]
    ring

theorem rotate_iterate_period {m : ℕ} (hm : 1 ≤ m) (p : ArrayC m) : rotate^[m] p = p := by
  rw [rotate_iterate]
  funext i j
  rw [mul_pow, ← map_pow, weight_pow hm, weight_pow hm, map_one, one_mul, one_mul]

theorem rotate_iterate_mod {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p : ArrayC m) :
    rotate^[n] p = rotate^[n % m] p := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  rw [Function.iterate_add_apply]
  congr 1
  induction n / m with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, rotate_iterate_period hm, ih]

theorem rotate_iterate_mem {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (p : ArrayC m) (hp : p ∈ locus m) :
    rotate^[n] p ∈ locus m := by
  induction n with
  | zero => simpa using hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (rotate_locus hm _ ih).1

theorem rotate_continuous (m : ℕ) : Continuous (rotate (m := m)) := by
  unfold rotate
  exact continuous_pi fun i => continuous_pi fun j =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

section Construction

variable {G : Type} [Group G] [Finite G]

theorem one_le_order (g : Letter G) : 1 ≤ orderOf g.val := orderOf_pos g.val

theorem two_le_order (g : Letter G) : 2 ≤ orderOf g.val := by
  have h1 := orderOf_pos g.val
  have h2 : orderOf g.val ≠ 1 := fun h => g.2 (orderOf_eq_one_iff.mp h)
  omega

omit [Finite G] in
theorem total_iter (f : Total G) (g : Letter G) (x : G) (k : ℕ) :
    (f.val g (x * g.val ^ k)).val = rotate^[k] (f.val g x).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, f.2 g (x * g.val ^ k), ih, Function.iterate_succ_apply']

theorem exists_k (g : Letter G) (x : G) :
    ∃ k : ℕ, (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val).out * g.val ^ k = x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g.val) x
  have hmem : (h : G)⁻¹ ∈ Subgroup.zpowers g.val := inv_mem h.2
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hmem
  have hk' : g.val ^ k = (h : G)⁻¹ := hk
  refine ⟨k, ?_⟩
  rw [hk']
  rw [hh, mul_assoc, mul_inv_cancel, mul_one]

noncomputable def kk (g : Letter G) (x : G) : ℕ := Classical.choose (exists_k g x)

theorem kk_spec (g : Letter G) (x : G) :
    (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val).out * g.val ^ kk g x = x :=
  Classical.choose_spec (exists_k g x)

/-- The inverse of the restriction map. -/
noncomputable def extend (P : Pieces G) : Total G :=
  ⟨fun g x => ⟨rotate^[kk g x] (P g (QuotientGroup.mk x)).val,
      rotate_iterate_mem (one_le_order g) _ _ (P g _).2⟩, by
    intro g x
    have hq : (QuotientGroup.mk (x * g.val) : G ⧸ Subgroup.zpowers g.val) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      simp
    show rotate^[kk g (x * g.val)] (P g (QuotientGroup.mk (x * g.val))).val =
      rotate (rotate^[kk g x] (P g (QuotientGroup.mk x)).val)
    rw [← Function.iterate_succ_apply' rotate, hq]
    have hpow : g.val ^ kk g (x * g.val) = g.val ^ (kk g x).succ := by
      have h1 := kk_spec g (x * g.val)
      have h2 := kk_spec g x
      rw [hq] at h1
      rw [pow_succ]
      have h3 : (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val).out * g.val ^ kk g (x * g.val)
          = (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val).out * (g.val ^ kk g x * g.val) := by
        rw [h1, ← mul_assoc, h2]
      exact mul_left_cancel h3
    have hmod := (pow_eq_pow_iff_modEq).mp hpow
    rw [rotate_iterate_mod (one_le_order g) (kk g (x * g.val)),
      rotate_iterate_mod (one_le_order g) (kk g x).succ, hmod]⟩

noncomputable def restrictEquiv : Total G ≃ₜ Pieces G where
  toFun f := fun g q => f.val g q.out
  invFun P := extend P
  left_inv f := by
    apply Subtype.ext
    funext g x
    apply Subtype.ext
    show rotate^[kk g x] (f.val g (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val).out).val
      = (f.val g x).val
    rw [← total_iter f g _ (kk g x), kk_spec]
  right_inv P := by
    funext g q
    apply Subtype.ext
    show rotate^[kk g q.out] (P g (QuotientGroup.mk q.out)).val = (P g q).val
    have hq : (QuotientGroup.mk q.out : G ⧸ Subgroup.zpowers g.val) = q := QuotientGroup.out_eq' q
    have h1 := kk_spec g q.out
    rw [hq] at h1
    have h2 : g.val ^ kk g q.out = 1 := by
      have h3 : q.out * g.val ^ kk g q.out = q.out * 1 := by rw [h1, mul_one]
      exact mul_left_cancel h3
    rw [rotate_iterate_mod (one_le_order g),
      Nat.mod_eq_zero_of_dvd (orderOf_dvd_of_pow_eq_one h2), Function.iterate_zero_apply, hq]
  continuous_toFun := by
    exact continuous_pi fun g => continuous_pi fun q =>
      (continuous_apply q.out).comp ((continuous_apply g).comp continuous_subtype_val)
  continuous_invFun := by
    apply continuous_induced_rng.2
    refine continuous_pi fun g => continuous_pi fun x => ?_
    apply continuous_induced_rng.2
    show Continuous fun P : Pieces G =>
      rotate^[kk g x] (P g (QuotientGroup.mk x : G ⧸ Subgroup.zpowers g.val)).val
    exact (((rotate_continuous _).iterate _).comp
        (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply g))))


theorem total_free (a : G) (f : Total G) (h : a • f = f) : a = 1 := by
  by_contra ha
  let g : Letter G := ⟨a⁻¹, inv_ne_one.mpr ha⟩
  have h1 : (f.val g (a⁻¹ * 1)) = f.val g 1 := by
    have := congr_arg (fun F : Total G => F.val g 1) h
    exact this
  have h2 := f.2 g 1
  have h3 : (1 : G) * g.val = a⁻¹ * 1 := by simp [g]
  rw [h3, h1] at h2
  exact (rotate_locus (one_le_order g) _ (f.val g 1).2).2 h2.symm

instance total_contSMul : ContinuousConstSMul G (Total G) where
  continuous_const_smul a := by
    apply continuous_induced_rng.2
    show Continuous fun f : Total G => fun (g : Letter G) (x : G) => f.val g (a⁻¹ * x)
    exact continuous_pi fun g => continuous_pi fun x =>
      (continuous_apply _).comp ((continuous_apply g).comp continuous_subtype_val)

theorem pieces_nonempty : Nonempty (Pieces G) :=
  ⟨fun g _ => (piece_nonempty (two_le_order g)).some⟩

theorem construction_holds : construction G := by
  have e := restrictEquiv (G := G)
  have hne : Nonempty (Total G) := by
    obtain ⟨P⟩ := pieces_nonempty (G := G)
    exact ⟨e.symm P⟩
  have hc : CompactSpace (Total G) := e.symm.compactSpace
  have hcov : IsQuotientCoveringMap (projection G) G :=
    covering_of_free (G := G) (E := Total G) total_free
  refine ⟨hne, hc, ⟨e⟩, total_free, hcov, ?_⟩
  intro hsc x
  have : ∀ g : Letter G, SimplyConnectedSpace (G ⧸ Subgroup.zpowers g.val → Piece (orderOf g.val)) :=
    fun g => by
      have := hsc _ (two_le_order g)
      exact simplyConnected_pi
  have : SimplyConnectedSpace (Pieces G) := simplyConnected_pi
  have : SimplyConnectedSpace (Total G) := e.toHomotopyEquiv.simplyConnectedSpace
  exact pi1_of_covering hcov x

end Construction

theorem main_kit :
    (∀ m : ℕ, 2 ≤ m →
      3 + rows m ≤ Fintype.card (Index m) ∧
      rows m * m = Fintype.card (Index m) ∧
      Nonempty (Piece m) ∧ CompactSpace (Piece m) ∧
      (∀ k, 1 ≤ k → k ≤ rows m → ∀ z : Coord m, z ≠ 0 → equations k z →
        ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0) ∧
      (∀ p ∈ locus m, rotate p ∈ locus m ∧ rotate p ≠ p)) ∧
    IsSimpleGroup A5 ∧ ¬ IsCyclic A5 ∧ construction A5 ∧
    (∀ (D : Type) [Group D] [Finite D], construction D) :=
  ⟨piece_facts, A5_simple, A5_not_cyclic, construction_holds,
    fun _ _ _ => construction_holds⟩

end

end OMA.S_mo_340066.Sol

theorem OMA.solution : type_of% @OMA.S_mo_340066.main :=
  OMA.S_mo_340066.Sol.main_kit
