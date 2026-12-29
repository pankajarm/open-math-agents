import OMAStatements.S_mo_437070_c2
import Mathlib

/-!
Proof of the classification of topologically finitely generated profinite abelian groups
(corrected edition of mo-437070).

Existence. Let Zhat be the product of all rings of p-adic integers. The integers are dense in
Zhat (Chinese remainder theorem). For g in G the map n ↦ n • g on the integers is uniformly
continuous for the topology induced from Zhat, because G has a basis of open subgroups of finite
index, so it extends to a continuous additive map Zhat → G. Summing over the d generators gives a
continuous surjection Φ from Zhat ^ d onto G. Its kernel is closed, hence stable under
multiplication by Zhat, hence it is the product over the primes p of submodules K_p of ℤ_p ^ d.
The Smith normal form of K_p gives a basis of ℤ_p ^ d in which K_p is a product of ideals; sorting
the exponents and passing to the quotient gives a continuous bijection from the model onto G,
which is a homeomorphism because the model is compact and G is Hausdorff.

Uniqueness. For a prime p and k ≥ 0 the subgroup of all t with p ^ k • t in p ^ (k + 1) • A has
index p ^ N in the model A, where N is the number of i with e p i ≥ k + 1. This number is
therefore the same for isomorphic models, and non-increasing exponents are determined by these
numbers.

Converse. Each factor is compact and Hausdorff, and it is either discrete or homeomorphic to
ℤ_p, so it is totally disconnected. The d elements with a 1 in one column generate a dense
subgroup because the integers are dense in Zhat.
-/

namespace P437070
open OMA.S_mo_437070_c2 Topology

abbrev Zhat : Type := ∀ p : Nat.Primes, ℤ_[p]

theorem dense_nat : DenseRange (fun n : ℕ => (n : Zhat)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, u, hu, hsub⟩ := ht
  have h1 : ∀ p : Nat.Primes, ∃ k : ℕ, ∀ y : ℤ_[p],
      y - x p ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ k} → y ∈ u p := by
    intro p
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hu p)
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt (p := (p : ℕ)) hε
    refine ⟨k, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hy) hk
  choose k hk using h1
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset (fun p : Nat.Primes => (x p).appr (k p))
    (fun p : Nat.Primes => (p : ℕ) ^ k p) hI.toFinset
    (fun p _ => pow_ne_zero _ p.2.ne_zero)
    (fun p _ q _ hpq => Nat.Coprime.pow _ _
      ((Nat.coprime_primes p.2 q.2).2 (fun h => hpq (Subtype.ext h))))
  refine ⟨(n : Zhat), hsub ?_, ⟨n, rfl⟩⟩
  intro p hp
  apply hk
  have h2 := hn p (hI.mem_toFinset.2 hp)
  have h3 : (((p : ℕ) ^ k p : ℕ) : ℤ) ∣ ((x p).appr (k p) : ℤ) - (n : ℤ) :=
    (Nat.modEq_iff_dvd).1 h2
  obtain ⟨c, hc⟩ := h3
  have h4 : ((n : ℕ) : ℤ_[p]) - x p
      = -(x p - ((x p).appr (k p) : ℤ_[p])) - ((p : ℕ) : ℤ_[p]) ^ k p * (c : ℤ_[p]) := by
    have := congrArg (fun z : ℤ => (z : ℤ_[p])) hc
    push_cast at this
    linear_combination -this
  show ((n : ℕ) : ℤ_[p]) - x p ∈ _
  rw [h4]
  exact sub_mem (neg_mem (PadicInt.appr_spec (k p) (x p)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

theorem dense_int : DenseRange (fun n : ℤ => (n : Zhat)) := by
  intro x
  have := dense_nat x
  refine closure_mono ?_ this
  rintro _ ⟨n, rfl⟩
  exact ⟨(n : ℤ), by simp⟩


theorem intCast_injective : Function.Injective (fun n : ℤ => (n : Zhat)) := by
  intro a b h
  have := congrFun h ⟨2, Nat.prime_two⟩
  change ((a : ℤ) : ℤ_[((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)]) = (b : ℤ) at this
  exact Int.cast_injective this

theorem exists_hom (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (g : G) :
    ∃ φ : Zhat →+ G, Continuous φ ∧ φ 1 = g := by
  classical
  let D : AddSubgroup Zhat := (Int.castAddHom Zhat).range
  have hDmem : ∀ x : D, ∃ n : ℤ, (n : Zhat) = x := fun x => x.2
  choose N hN using hDmem
  have hNcast : ∀ (n : ℤ) (x : D), (n : Zhat) = x → N x = n := fun n x h =>
    intCast_injective ((hN x).trans h.symm)
  let f : D →+ G := AddMonoidHom.mk' (fun x => N x • g) (by
    intro a b
    have : N (a + b) = N a + N b := by
      apply hNcast
      push_cast
      rw [hN a, hN b]
    show N (a + b) • g = N a • g + N b • g
    rw [this, add_zsmul])
  have hf : ∀ x : D, f x = N x • g := fun _ => rfl
  -- continuity at zero
  have hcont : ContinuousAt f 0 := by
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨U', hU'sub, hU'open, h0U'⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hWclopen, h0W, hWsub⟩ := compact_exists_isClopen_in_isOpen hU'open h0U'
    obtain ⟨V, hV⟩ := IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero
      hWclopen h0W
    have : Finite (G ⧸ V.toAddSubgroup) := AddSubgroup.quotient_finite_of_isOpen _ V.isOpen
    set m : ℕ := Nat.card (G ⧸ V.toAddSubgroup) with hm
    have hmpos : 0 < m := Nat.card_pos
    have hmV : ∀ h : G, m • h ∈ V.toAddSubgroup := by
      intro h
      have h1 : m • (h : G ⧸ V.toAddSubgroup) = 0 := card_nsmul_eq_zero'
      rw [← QuotientAddGroup.mk_nsmul] at h1
      exact (QuotientAddGroup.eq_zero_iff _).1 h1
    let S : Set Nat.Primes := (fun p : Nat.Primes => (p : ℕ)) ⁻¹' {q : ℕ | q ∣ m}
    have hS : S.Finite := by
      refine Set.Finite.preimage (Nat.Primes.coe_nat_injective.injOn) ?_
      exact (Set.finite_le_nat m).subset (fun q hq => Nat.le_of_dvd hmpos hq)
    let T : Set Zhat := S.pi (fun p => {y : ℤ_[p] | y ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ m}})
    have hTopen : IsOpen T := by
      refine isOpen_set_pi hS (fun p _ => ?_)
      have : {y : ℤ_[p] | y ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ m}}
          = Metric.ball (0 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ) + 1)) := by
        ext y
        change y ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ m} ↔ _
        rw [← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_ball,
          dist_zero_right, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
      rw [this]
      exact Metric.isOpen_ball
    have h0T : (0 : Zhat) ∈ T := fun p _ => (Ideal.zero_mem _ : (0 : ℤ_[p]) ∈ Ideal.span _)
    have hpre : (Subtype.val : D → Zhat) ⁻¹' T ∈ 𝓝 (0 : D) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hTopen.mem_nhds h0T)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset hpre ?_
    intro x hx
    apply hU'sub; apply hWsub; apply hV
    show f x ∈ V.toAddSubgroup
    rw [hf]
    have hdvd : (m : ℤ) ∣ N x := by
      rw [Int.natCast_dvd]
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro q k hq hqk
      obtain ⟨P, rfl⟩ : ∃ P : Nat.Primes, (P : ℕ) = q := ⟨⟨q, hq⟩, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      have hqm : (P : ℕ) ∣ m := dvd_trans (dvd_pow_self _ hkpos.ne') hqk
      have hx' : (x : Zhat) P ∈ Ideal.span {((P : ℕ) : ℤ_[P]) ^ m} := hx P hqm
      rw [Ideal.mem_span_singleton, ← hN x] at hx'
      have hx2 : ((P : ℕ) : ℤ_[P]) ^ m ∣ ((N x : ℤ) : ℤ_[P]) := hx'
      have hx3 : (((P : ℕ) : ℤ) ^ m) ∣ N x := (PadicInt.pow_p_dvd_int_iff m (N x)).1 hx2
      have hkm : k ≤ m := by
        have := Nat.le_of_dvd hmpos hqk
        exact le_trans (Nat.lt_pow_self hq.one_lt).le this
      have : ((((P : ℕ) ^ k : ℕ)) : ℤ) ∣ N x := by
        push_cast
        exact dvd_trans (pow_dvd_pow _ hkm) hx3
      exact Int.natCast_dvd.1 this
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_comm, mul_zsmul, natCast_zsmul]
    exact V.toAddSubgroup.zsmul_mem (hmV g) c
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have huc : UniformContinuous f := uniformContinuous_of_continuousAt_zero f hcont
  have hui : IsUniformInducing (Subtype.val : D → Zhat) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange (Subtype.val : D → Zhat) := by
    intro x
    rw [Subtype.range_coe]
    refine closure_mono ?_ (dense_int x)
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  let ψ : Zhat → G := (hui.isDenseInducing hd).extend f
  have hψc : Continuous ψ := (uniformContinuous_uniformly_extend hui hd huc).continuous
  have hψ : ∀ x : D, ψ x = f x := uniformly_extend_of_ind hui hd huc
  have hadd : ∀ x y : Zhat, ψ (x + y) = ψ x + ψ y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => ψ (x + y) = ψ x + ψ y) ?_ ?_ x y
    · exact isClosed_eq (hψc.comp continuous_add)
        ((hψc.comp continuous_fst).add (hψc.comp continuous_snd))
    · intro a b
      have : ψ ((a + b : D) : Zhat) = ψ a + ψ b := by rw [hψ, hψ, hψ, map_add]
      exact this
  refine ⟨AddMonoidHom.mk' ψ hadd, hψc, ?_⟩
  have h1 : (1 : Zhat) ∈ D := ⟨1, by simp⟩
  show ψ ((⟨1, h1⟩ : D) : Zhat) = g
  rw [hψ, hf, hNcast 1 ⟨1, h1⟩ (by simp), one_zsmul]


theorem exists_Phi (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) (g : Fin d → G)
    (hg : Dense (AddSubgroup.closure (Set.range g) : Set G)) :
    ∃ Φ : (Fin d → Zhat) →+ G, Continuous Φ ∧ Function.Surjective Φ := by
  classical
  choose φ hφc hφ1 using fun i => exists_hom G (g i)
  let Φ : (Fin d → Zhat) →+ G := ∑ i, (φ i).comp (Pi.evalAddMonoidHom _ i)
  have hΦ : ∀ x, Φ x = ∑ i, φ i (x i) := by
    intro x
    simp [Φ]
  have hΦc : Continuous Φ := by
    have : (Φ : (Fin d → Zhat) → G) = fun x => ∑ i, φ i (x i) := funext hΦ
    rw [this]
    exact continuous_finsetSum _ (fun i _ => (hφc i).comp (continuous_apply i))
  refine ⟨Φ, hΦc, ?_⟩
  have hclosed : IsClosed (Set.range Φ) := (isCompact_range hΦc).isClosed
  have hsub : (AddSubgroup.closure (Set.range g) : Set G) ⊆ Set.range Φ := by
    have : AddSubgroup.closure (Set.range g) ≤ Φ.range := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      rw [hΦ, Finset.sum_eq_single i]
      · simp [hφ1]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    exact this
  have : Set.range Φ = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hg.closure_eq]
    exact closure_minimal hsub hclosed
  exact Set.range_eq_univ.1 this

theorem snf_mem {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {d : ℕ}
    (N : Submodule R (Fin d → R)) :
    ∃ (B : (Fin d → R) ≃ₗ[R] (Fin d → R)) (a : Fin d → R),
      ∀ c, B c ∈ N ↔ ∀ j, c j ∈ Ideal.span {a j} := by
  classical
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun R (Fin d))
  let a' : Fin d → R := fun j => if h : ∃ i, snf.f i = j then snf.a h.choose else 0
  have ha'f : ∀ i, a' (snf.f i) = snf.a i := by
    intro i
    have h : ∃ i', snf.f i' = snf.f i := ⟨i, rfl⟩
    simp only [a', dif_pos h]
    rw [snf.f.injective h.choose_spec]
  have ha'0 : ∀ j, j ∉ Set.range snf.f → a' j = 0 := by
    intro j hj
    have h : ¬ ∃ i, snf.f i = j := fun ⟨i, hi⟩ => hj ⟨i, hi⟩
    simp only [a', dif_neg h]
  refine ⟨snf.bM.equivFun.symm, a', fun c => ⟨fun hc j => ?_, fun hc => ?_⟩⟩
  · have hrepr : snf.bM.repr (snf.bM.equivFun.symm c) j = c j := by
      have := snf.bM.equivFun.apply_symm_apply c
      exact congrFun this j
    rw [← hrepr]
    by_cases hj : j ∈ Set.range snf.f
    · obtain ⟨i, rfl⟩ := hj
      have := snf.repr_apply_embedding_eq_repr_smul ⟨_, hc⟩ (i := i)
      rw [ha'f]
      change snf.bM.repr (snf.bM.equivFun.symm c) (snf.f i) = _ at this
      rw [this, Ideal.mem_span_singleton]
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Dvd.intro _ rfl
    · have := snf.repr_eq_zero_of_notMem_range ⟨_, hc⟩ hj
      change snf.bM.repr (snf.bM.equivFun.symm c) j = 0 at this
      rw [this]
      exact Ideal.zero_mem _
  · have ht : ∀ j, ∃ t, c j = a' j * t := fun j => Ideal.mem_span_singleton'.1 (hc j) |>.imp
      fun t ht => by rw [← ht, mul_comm]
    choose t ht using ht
    have h1 : snf.bM.equivFun.symm c = ∑ j, c j • snf.bM j := snf.bM.equivFun_symm_apply c
    have h2 : ∑ j, c j • snf.bM j = ∑ i, t (snf.f i) • (snf.bN i : Fin d → R) := by
      symm
      apply Fintype.sum_of_injective snf.f snf.f.injective
      · intro j hj
        rw [ht j, ha'0 j hj, zero_mul, zero_smul]
      · intro i
        rw [snf.snf i, ht (snf.f i), ha'f, smul_smul, mul_comm]
    rw [h1, h2]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (snf.bN i).2)


theorem exists_Psi (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (d : ℕ) (g : Fin d → G)
    (hg : Dense (AddSubgroup.closure (Set.range g) : Set G)) :
    ∃ (e : Nat.Primes → Fin d → ℕ∞) (Ψ : (∀ p : Nat.Primes, Fin d → ℤ_[p]) →+ G),
      (∀ p, Antitone (e p)) ∧ Continuous Ψ ∧ Function.Surjective Ψ ∧
      ∀ y, Ψ y = 0 ↔ ∀ p i, y p i ∈ Ideal.span {gen p (e p i)} := by
  classical
  obtain ⟨Φ, hΦc, hΦs⟩ := exists_Phi G d g hg
  have hA : ∀ (r : Zhat) (x : Fin d → Zhat), Φ x = 0 → Φ (fun i => r * x i) = 0 := by
    intro r x hx
    refine dense_int.induction_on (p := fun r => Φ (fun i => r * x i) = 0) r ?_ ?_
    · exact isClosed_eq
        (hΦc.comp (continuous_pi fun i => continuous_id.mul continuous_const)) continuous_const
    · intro n
      have : (fun i => (n : Zhat) * x i) = n • x := by
        funext i
        simp
      show Φ (fun i => (n : Zhat) * x i) = 0
      rw [this, map_zsmul, hx, smul_zero]
  let K : ∀ p : Nat.Primes, Submodule ℤ_[p] (Fin d → ℤ_[p]) := fun p =>
    { carrier := {y | Φ (fun i => Pi.single p (y i)) = 0}
      add_mem' := by
        intro y z hy hz
        have : (fun i => (Pi.single p ((y + z) i) : Zhat))
            = (fun i => Pi.single p (y i)) + (fun i => Pi.single p (z i)) := by
          funext i
          simp [Pi.single_add]
        show Φ _ = 0
        rw [this, map_add]
        change Φ _ = 0 at hy
        change Φ _ = 0 at hz
        rw [hy, hz, add_zero]
      zero_mem' := by
        show Φ _ = 0
        have : (fun i => (Pi.single p ((0 : Fin d → ℤ_[p]) i) : Zhat)) = 0 := by
          funext i
          simp
        rw [this, map_zero]
      smul_mem' := by
        intro c y hy
        show Φ _ = 0
        have : (fun i => (Pi.single p ((c • y) i) : Zhat))
            = fun i => (Pi.single p c : Zhat) * Pi.single p (y i) := by
          funext i q
          by_cases h : q = p
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        rw [this]
        exact hA _ _ hy }
  have hKmem : ∀ (p : Nat.Primes) (y : Fin d → ℤ_[p]), y ∈ K p ↔ Φ (fun i => Pi.single p (y i)) = 0 :=
    fun p y => Iff.rfl
  have hK : ∀ x : Fin d → Zhat, Φ x = 0 ↔ ∀ p, (fun i => x i p) ∈ K p := by
    intro x
    constructor
    · intro hx p
      rw [hKmem]
      have : (fun i => (Pi.single p (x i p) : Zhat)) = fun i => (Pi.single p 1 : Zhat) * x i := by
        funext i q
        by_cases h : q = p
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      rw [this]
      exact hA _ _ hx
    · intro h
      have hs : HasSum (fun p : Nat.Primes => (fun i => (Pi.single p (x i p) : Zhat))) x := by
        refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun q => ?_
        have := hasSum_single (f := fun p : Nat.Primes => (Pi.single p (x i p) : Zhat) q) q
          (fun p hp => by simp [Pi.single_eq_of_ne' hp])
        simpa using this
      have hs2 := hs.map Φ hΦc
      have h0 : (Φ ∘ fun p : Nat.Primes => (fun i => (Pi.single p (x i p) : Zhat)))
          = fun _ => 0 := by
        funext p
        exact (hKmem p _).1 (h p)
      rw [h0] at hs2
      exact hs2.unique hasSum_zero
  choose B a hBa using fun p : Nat.Primes => snf_mem (K p)
  let v : ∀ p : Nat.Primes, Fin d → ℕ∞ := fun p j =>
    if a p j = 0 then ⊤ else ((a p j).valuation : ℕ∞)
  have hspan : ∀ (p : Nat.Primes) (j : Fin d), Ideal.span {a p j} = Ideal.span {gen p (v p j)} := by
    intro p j
    by_cases h : a p j = 0
    · have hv : v p j = ⊤ := if_pos h
      have hg : gen p (v p j) = 0 := by rw [hv]; exact if_pos rfl
      rw [hg, h]
    · have hv : v p j = ((a p j).valuation : ℕ∞) := if_neg h
      have hg : gen p (v p j) = ((p : ℕ) : ℤ_[p]) ^ (a p j).valuation := by
        rw [hv]
        unfold gen
        rw [if_neg (ENat.natCast_ne_top _), ENat.toNat_natCast]
      rw [hg, Ideal.span_singleton_eq_span_singleton]
      refine ⟨(PadicInt.unitCoeff h)⁻¹, ?_⟩
      rw [Units.mul_inv_eq_iff_eq_mul, mul_comm]
      exact PadicInt.unitCoeff_spec h
  let σ : ∀ p : Nat.Primes, Equiv.Perm (Fin d) := fun p =>
    Tuple.sort (fun j => OrderDual.toDual (v p j))
  have hBc : ∀ q : Nat.Primes, Continuous (B q) := fun q =>
    LinearMap.continuous_on_pi (B q : (Fin d → ℤ_[q]) →ₗ[ℤ_[q]] (Fin d → ℤ_[q]))
  let Ψf : (∀ p : Nat.Primes, Fin d → ℤ_[p]) → G := fun y =>
    Φ (fun i q => B q (fun j => y q ((σ q).symm j)) i)
  have hΨadd : ∀ y z, Ψf (y + z) = Ψf y + Ψf z := by
    intro y z
    show Φ _ = Φ _ + Φ _
    rw [← map_add]
    congr 1
    funext i q
    exact congrFun ((B q).map_add (fun j => y q ((σ q).symm j)) (fun j => z q ((σ q).symm j))) i
  refine ⟨fun p i => v p (σ p i), AddMonoidHom.mk' Ψf hΨadd, ?_, ?_, ?_, ?_⟩
  · intro p i j hij
    have := Tuple.monotone_sort (fun j => OrderDual.toDual (v p j)) hij
    exact this
  · exact hΦc.comp (continuous_pi fun i => continuous_pi fun q => (continuous_apply i).comp
      ((hBc q).comp (continuous_pi fun j => (continuous_apply _).comp (continuous_apply q))))
  · intro h
    obtain ⟨x, rfl⟩ := hΦs h
    refine ⟨fun q i => (B q).symm (fun j => x j q) (σ q i), ?_⟩
    show Φ _ = Φ x
    congr 1
    funext i q
    have : (fun j => (B q).symm (fun j => x j q) (σ q ((σ q).symm j)))
        = (B q).symm (fun j => x j q) := by
      funext j
      rw [Equiv.apply_symm_apply]
    rw [this, LinearEquiv.apply_symm_apply]
  · intro y
    show Φ _ = 0 ↔ _
    rw [hK]
    constructor
    · intro h p i
      have h1 : y p ((σ p).symm (σ p i)) ∈ Ideal.span {a p (σ p i)} := (hBa p _).1 (h p) (σ p i)
      rw [Equiv.symm_apply_apply, hspan] at h1
      exact h1
    · intro h p
      refine (hBa p _).2 (fun j => ?_)
      have h1 : y p ((σ p).symm j) ∈ Ideal.span {gen p (v p (σ p ((σ p).symm j)))} := h p _
      rw [Equiv.apply_symm_apply, ← hspan] at h1
      exact h1


/-- the quotient map onto the model -/
noncomputable def proj (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) :
    (∀ p : Nat.Primes, Fin d → ℤ_[p]) → Model d e :=
  fun y p i => Ideal.Quotient.mk _ (y p i)

theorem proj_surjective (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) :
    Function.Surjective (proj d e) := by
  intro t
  choose y hy using fun (p : Nat.Primes) (i : Fin d) => Ideal.Quotient.mk_surjective (t p i)
  exact ⟨y, funext fun p => funext fun i => hy p i⟩

theorem proj_add (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) (y z : ∀ p : Nat.Primes, Fin d → ℤ_[p]) :
    proj d e (y + z) = proj d e y + proj d e z :=
  funext fun p => funext fun i => map_add (Ideal.Quotient.mk _) (y p i) (z p i)

theorem proj_continuous (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) : Continuous (proj d e) :=
  continuous_pi fun p => continuous_pi fun i =>
    (continuous_quot_mk).comp ((continuous_apply i).comp (continuous_apply p))

theorem proj_isOpenMap (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) : IsOpenMap (proj d e) := by
  have : proj d e = Pi.map (fun p : Nat.Primes => Pi.map (fun i : Fin d =>
      (Ideal.Quotient.mk (Ideal.span {gen p (e p i)}) : ℤ_[p] → _))) := rfl
  rw [this]
  exact IsOpenMap.piMap (fun p => IsOpenMap.piMap (fun i => QuotientRing.isOpenMap_coe _)
    (Filter.Eventually.of_forall fun i => Ideal.Quotient.mk_surjective))
    (Filter.Eventually.of_forall fun p => Function.Surjective.piMap
      fun i => Ideal.Quotient.mk_surjective)

theorem iso_of_Psi (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞)
    (Ψ : (∀ p : Nat.Primes, Fin d → ℤ_[p]) →+ G) (hc : Continuous Ψ)
    (hs : Function.Surjective Ψ)
    (hk : ∀ y, Ψ y = 0 ↔ ∀ p i, y p i ∈ Ideal.span {gen p (e p i)}) :
    Nonempty (G ≃ₜ+ Model d e) := by
  classical
  have hπs := proj_surjective d e
  have hπeq : ∀ y z, proj d e y = proj d e z ↔ Ψ y = Ψ z := by
    intro y z
    rw [← sub_eq_zero (a := Ψ y), ← map_sub, hk]
    constructor
    · intro h p i
      exact Ideal.Quotient.eq.1 (congrFun (congrFun h p) i)
    · intro h
      exact funext fun p => funext fun i => Ideal.Quotient.eq.2 (h p i)
  let s := Function.surjInv hπs
  have hs' : ∀ t, proj d e (s t) = t := Function.surjInv_eq hπs
  let θ : Model d e → G := fun t => Ψ (s t)
  have hθπ : ∀ y, θ (proj d e y) = Ψ y := fun y => (hπeq _ _).1 (hs' _)
  have hθadd : ∀ t t', θ (t + t') = θ t + θ t' := by
    intro t t'
    have : θ (t + t') = θ (proj d e (s t + s t')) := by rw [proj_add, hs', hs']
    rw [this, hθπ, map_add]
  have hθinj : Function.Injective θ := by
    intro t t' h
    have := (hπeq _ _).2 h
    rwa [hs', hs'] at this
  have hθsurj : Function.Surjective θ := by
    intro h
    obtain ⟨y, rfl⟩ := hs h
    exact ⟨proj d e y, hθπ y⟩
  have hq : IsQuotientMap (proj d e) :=
    (proj_isOpenMap d e).isQuotientMap (proj_continuous d e) hπs
  have hθc : Continuous θ := by
    rw [hq.continuous_iff]
    have : θ ∘ proj d e = Ψ := funext hθπ
    rw [this]
    exact hc
  let E : Model d e ≃+ G := AddEquiv.ofBijective (AddMonoidHom.mk' θ hθadd) ⟨hθinj, hθsurj⟩
  have hEc : Continuous E := hθc
  let H : Model d e ≃ₜ G := hEc.homeoOfEquivCompactToT2 (f := E.toEquiv)
  have hEi : Continuous E.invFun := H.symm.continuous
  let F : Model d e ≃ₜ+ G := { E with continuous_toFun := hEc, continuous_invFun := hEi }
  exact ⟨F.symm⟩


/-! ### Uniqueness of the exponents -/

/-- The elements `t` with `q ^ k • t` in `q ^ (k + 1) • A`: a subgroup defined by the group
structure alone. -/
def Hsub (A : Type) [AddCommGroup A] (q k : ℕ) : AddSubgroup A where
  carrier := {t | ∃ z, q ^ k • t = q ^ (k + 1) • z}
  add_mem' := by
    rintro a b ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z + w, by rw [smul_add, smul_add, hz, hw]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨z, hz⟩
    exact ⟨-z, by rw [smul_neg, smul_neg, hz]⟩

theorem Hsub_map {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (φ : A ≃+ A') (q k : ℕ) :
    (Hsub A q k).map (φ : A →+ A') = Hsub A' q k := by
  ext t'
  constructor
  · rintro ⟨t, ⟨z, hz⟩, rfl⟩
    refine ⟨φ z, ?_⟩
    show q ^ k • φ t = q ^ (k + 1) • φ z
    rw [← map_nsmul, ← map_nsmul, hz]
  · rintro ⟨z, hz⟩
    refine ⟨φ.symm t', ⟨φ.symm z, ?_⟩, φ.apply_symm_apply t'⟩
    rw [← map_nsmul, ← map_nsmul, hz]

theorem gen_dvd_of_le (p : Nat.Primes) (n : ℕ) (c : ℕ∞) (h : (n : ℕ∞) ≤ c) :
    ((p : ℕ) : ℤ_[p]) ^ n ∣ gen p c := by
  unfold gen
  split_ifs with hc
  · exact dvd_zero _
  · apply pow_dvd_pow
    rw [← ENat.natCast_toNat hc] at h
    exact_mod_cast h

theorem gen_dvd_of_not_le (p : Nat.Primes) (n : ℕ) (c : ℕ∞) (h : ¬ ((n + 1 : ℕ) : ℕ∞) ≤ c) :
    gen p c ∣ ((p : ℕ) : ℤ_[p]) ^ n := by
  have hc : c ≠ ⊤ := fun hc => h (hc ▸ le_top)
  unfold gen
  rw [if_neg hc]
  apply pow_dvd_pow
  rw [← ENat.natCast_toNat hc] at h
  have h2 : ¬ (n + 1 ≤ c.toNat) := by exact_mod_cast h
  omega

theorem isUnit_other (p q : Nat.Primes) (hqp : q ≠ p) : IsUnit (((p : ℕ) : ℤ_[q])) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun hlt => hqp ?_)
  have h1 : ‖(((p : ℕ) : ℤ) : ℤ_[q])‖ < 1 := by exact_mod_cast hlt
  rw [PadicInt.norm_int_lt_one_iff_dvd] at h1
  have h2 : (q : ℕ) ∣ (p : ℕ) := by exact_mod_cast h1
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 h2)

theorem quot_nsmul (p : Nat.Primes) (I : Ideal ℤ_[p]) (n : ℕ) (a : ℤ_[p]) :
    n • (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I ((n : ℤ_[p]) * a) := by
  rw [nsmul_eq_mul, map_mul, map_natCast]

theorem index_Hsub (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) (p : Nat.Primes) (k : ℕ) :
    (Hsub (Model d e) (p : ℕ) k).index
      = (p : ℕ) ^ (Finset.univ.filter (fun i : Fin d => ((k + 1 : ℕ) : ℕ∞) ≤ e p i)).card := by
  classical
  let S : Type := {i : Fin d // ((k + 1 : ℕ) : ℕ∞) ≤ e p i}
  have hker : ∀ i : S, ∀ a ∈ Ideal.span {gen p (e p i.1)},
      (PadicInt.toZMod : ℤ_[p] →+* ZMod p) a = 0 := by
    intro i a ha
    have h1 : ((p : ℕ) : ℤ_[p]) ∣ a :=
      dvd_trans (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) (gen_dvd_of_le p (k + 1) _ i.2))
        (Ideal.mem_span_singleton.1 ha)
    have : a ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact h1
    exact this
  let F : Model d e →+ (S → ZMod p) := AddMonoidHom.mk'
    (fun t i => Ideal.Quotient.lift _ (PadicInt.toZMod : ℤ_[p] →+* ZMod p) (hker i) (t p i.1))
    (by
      intro t t'
      funext i
      exact map_add _ _ _)
  have hF : ∀ (y : ∀ p : Nat.Primes, Fin d → ℤ_[p]) (i : S),
      F (proj d e y) i = PadicInt.toZMod (y p i.1) := fun y i => rfl
  have hmemker : ∀ a : ℤ_[p], PadicInt.toZMod a = 0 ↔ ((p : ℕ) : ℤ_[p]) ∣ a := by
    intro a
    have : a ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) ↔ ((p : ℕ) : ℤ_[p]) ∣ a := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    exact this
  have hFs : Function.Surjective F := by
    intro f
    refine ⟨proj d e (Pi.single p (fun i =>
      if hi : ((k + 1 : ℕ) : ℕ∞) ≤ e p i then (((f ⟨i, hi⟩).val : ℕ) : ℤ_[p]) else 0)), ?_⟩
    funext i
    rw [hF, Pi.single_eq_same, dif_pos i.2, map_natCast, ZMod.natCast_zmod_val]
  have hHk : Hsub (Model d e) (p : ℕ) k = F.ker := by
    ext t
    obtain ⟨y, rfl⟩ := proj_surjective d e t
    rw [AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := proj_surjective d e z
      funext i
      rw [hF]
      have h1 := congrFun (congrFun hz p) i.1
      have h2 : ((p : ℕ) ^ k) • Ideal.Quotient.mk (Ideal.span {gen p (e p i.1)}) (y p i.1)
          = ((p : ℕ) ^ (k + 1)) • Ideal.Quotient.mk (Ideal.span {gen p (e p i.1)}) (w p i.1) := h1
      rw [quot_nsmul, quot_nsmul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
      have h3 : ((p : ℕ) : ℤ_[p]) ^ (k + 1) ∣ ((p : ℕ) : ℤ_[p]) ^ k * y p i.1 := by
        have h4 := dvd_trans (gen_dvd_of_le p (k + 1) _ i.2) h2
        have h5 : ((p : ℕ) : ℤ_[p]) ^ k * y p i.1
            = ((((p : ℕ) ^ k : ℕ) : ℤ_[p]) * y p i.1 - (((p : ℕ) ^ (k + 1) : ℕ) : ℤ_[p]) * w p i.1)
              + ((p : ℕ) : ℤ_[p]) ^ (k + 1) * w p i.1 := by
          push_cast; ring
        rw [h5]
        exact dvd_add h4 (dvd_mul_right _ _)
      rw [pow_succ] at h3
      have hp0 : ((p : ℕ) : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
      exact (hmemker _).2 ((mul_dvd_mul_iff_left hp0).1 h3)
    · intro h
      have hw : ∀ (q : Nat.Primes) (i : Fin d), ∃ w : ℤ_[q],
          (((p : ℕ) ^ k : ℕ) : ℤ_[q]) * y q i - (((p : ℕ) ^ (k + 1) : ℕ) : ℤ_[q]) * w
            ∈ Ideal.span {gen q (e q i)} := by
        intro q i
        by_cases hq : q = p
        · subst hq
          by_cases hi : ((k + 1 : ℕ) : ℕ∞) ≤ e q i
          · have h1 := congrFun h ⟨i, hi⟩
            rw [hF] at h1
            obtain ⟨w, hw⟩ := (hmemker _).1 h1
            refine ⟨w, ?_⟩
            have : (((q : ℕ) ^ k : ℕ) : ℤ_[q]) * y q i - (((q : ℕ) ^ (k + 1) : ℕ) : ℤ_[q]) * w = 0 := by
              have hw' : y q i = ((q : ℕ) : ℤ_[q]) * w := hw
              rw [hw']; push_cast; ring
            rw [this]
            exact Ideal.zero_mem _
          · refine ⟨0, ?_⟩
            rw [mul_zero, sub_zero, Ideal.mem_span_singleton]
            push_cast
            exact dvd_mul_of_dvd_left (gen_dvd_of_not_le q k _ hi) _
        · obtain ⟨u, hu⟩ := isUnit_other p q hq
          refine ⟨(↑u⁻¹ : ℤ_[q]) * y q i, ?_⟩
          have : (((p : ℕ) ^ k : ℕ) : ℤ_[q]) * y q i
              - (((p : ℕ) ^ (k + 1) : ℕ) : ℤ_[q]) * ((↑u⁻¹ : ℤ_[q]) * y q i) = 0 := by
            push_cast
            rw [← hu]
            have h1 : (u : ℤ_[q]) * (↑u⁻¹ : ℤ_[q]) = 1 := Units.mul_inv u
            linear_combination (-(u : ℤ_[q]) ^ k * y q i) * h1
          rw [this]
          exact Ideal.zero_mem _
      choose w hw using hw
      refine ⟨proj d e w, ?_⟩
      funext q i
      show ((p : ℕ) ^ k) • Ideal.Quotient.mk (Ideal.span {gen q (e q i)}) (y q i)
          = ((p : ℕ) ^ (k + 1)) • Ideal.Quotient.mk (Ideal.span {gen q (e q i)}) (w q i)
      rw [quot_nsmul, quot_nsmul, Ideal.Quotient.eq]
      exact hw q i
  rw [hHk, AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective F hFs).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem exp_le_of_iso (d : ℕ) (e e' : Nat.Primes → Fin d → ℕ∞) (he : ∀ p, Antitone (e p))
    (he' : ∀ p, Antitone (e' p)) (φ : Model d e ≃+ Model d e') (p : Nat.Primes) (i : Fin d) :
    e p i ≤ e' p i := by
  classical
  rw [← ENat.forall_natCast_le_iff_le]
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_contra hcon
  have hidx : (Hsub (Model d e) (p : ℕ) k).index = (Hsub (Model d e') (p : ℕ) k).index := by
    rw [← Hsub_map φ, AddSubgroup.index_map_equiv]
  rw [index_Hsub, index_Hsub] at hidx
  have hcard := Nat.pow_right_injective p.2.two_le hidx
  have h1 : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin d => ((k + 1 : ℕ) : ℕ∞) ≤ e p j) := by
    intro j hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, le_trans hn (he p (Finset.mem_Iic.1 hj))⟩
  have h2 : Finset.univ.filter (fun j : Fin d => ((k + 1 : ℕ) : ℕ∞) ≤ e' p j) ⊆ Finset.Iio i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Iio]
    by_contra hji
    exact hcon (le_trans hj.2 (he' p (not_lt.1 hji)))
  have h3 := Finset.card_le_card h1
  have h4 := Finset.card_le_card h2
  rw [Fin.card_Iic] at h3
  rw [Fin.card_Iio] at h4
  omega

theorem exp_unique (d : ℕ) (e e' : Nat.Primes → Fin d → ℕ∞) (he : ∀ p, Antitone (e p))
    (he' : ∀ p, Antitone (e' p)) (φ : Model d e ≃+ Model d e') : e = e' :=
  funext fun p => funext fun i =>
    le_antisymm (exp_le_of_iso d e e' he he' φ p i) (exp_le_of_iso d e' e he' he φ.symm p i)

/-! ### The converse -/

theorem isOpen_span_pow (p : Nat.Primes) (n : ℕ) :
    IsOpen ((Ideal.span {((p : ℕ) : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
  have : ((Ideal.span {((p : ℕ) : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p])
      = Metric.ball (0 : ℤ_[p]) ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
    ext y
    change y ∈ Ideal.span {((p : ℕ) : ℤ_[p]) ^ n} ↔ _
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_ball,
      dist_zero_right, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  rw [this]
  exact Metric.isOpen_ball

theorem isClosed_ideal (p : Nat.Primes) (x : ℤ_[p]) :
    IsClosed ((Ideal.span {x} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
  have : ((Ideal.span {x} : Ideal ℤ_[p]) : Set ℤ_[p]) = Set.range (fun y : ℤ_[p] => x * y) := by
    ext z
    change z ∈ Ideal.span {x} ↔ _
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  rw [this]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

theorem factor_t2 (p : Nat.Primes) (c : ℕ∞) : T2Space (ℤ_[p] ⧸ Ideal.span {gen p c}) := by
  have : IsClosed ((Ideal.span {gen p c} : Ideal ℤ_[p]) : Set ℤ_[p]) := isClosed_ideal p _
  infer_instance

theorem factor_td (p : Nat.Primes) (c : ℕ∞) :
    TotallyDisconnectedSpace (ℤ_[p] ⧸ Ideal.span {gen p c}) := by
  by_cases hc : c = ⊤
  · have hT2 := factor_t2 p c
    have hbij : Function.Bijective
        (Ideal.Quotient.mk (Ideal.span {gen p c}) : ℤ_[p] → ℤ_[p] ⧸ Ideal.span {gen p c}) := by
      refine ⟨fun a b hab => ?_, Ideal.Quotient.mk_surjective⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab
      have h0 : gen p c = 0 := if_pos hc
      rw [h0, zero_dvd_iff] at hab
      exact sub_eq_zero.1 hab
    have hcont : Continuous (Equiv.ofBijective _ hbij) := continuous_quot_mk
    exact (hcont.homeoOfEquivCompactToT2).totallyDisconnectedSpace
  · have hg : gen p c = ((p : ℕ) : ℤ_[p]) ^ c.toNat := if_neg hc
    have hopen : IsOpen ((Ideal.span {gen p c} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
      rw [hg]
      exact isOpen_span_pow p _
    have : DiscreteTopology (ℤ_[p] ⧸ Ideal.span {gen p c}) :=
      QuotientAddGroup.discreteTopology (N := (Ideal.span {gen p c}).toAddSubgroup) hopen
    infer_instance

theorem converse (d : ℕ) (e : Nat.Primes → Fin d → ℕ∞) :
    CompactSpace (Model d e) ∧ T2Space (Model d e) ∧ TotallyDisconnectedSpace (Model d e) ∧
      ∃ g : Fin d → Model d e, Dense (AddSubgroup.closure (Set.range g) : Set (Model d e)) := by
  classical
  have hT2 : ∀ (p : Nat.Primes) (i : Fin d), T2Space (ℤ_[p] ⧸ Ideal.span {gen p (e p i)}) :=
    fun p i => factor_t2 p _
  have hTD : ∀ (p : Nat.Primes) (i : Fin d),
      TotallyDisconnectedSpace (ℤ_[p] ⧸ Ideal.span {gen p (e p i)}) := fun p i => factor_td p _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let g : Fin d → Model d e := fun i => proj d e (fun p j => if j = i then 1 else 0)
  refine ⟨g, ?_⟩
  let ι : (Fin d → ℤ) → (Fin d → Zhat) := Pi.map (fun _ (n : ℤ) => (n : Zhat))
  have hι : DenseRange ι := DenseRange.piMap (fun _ => dense_int)
  let c : (Fin d → Zhat) → (∀ p : Nat.Primes, Fin d → ℤ_[p]) := fun x p j => x j p
  have hcc : Continuous c := continuous_pi fun p => continuous_pi fun j =>
    (continuous_apply p).comp (continuous_apply j)
  have hcs : Function.Surjective c := fun y => ⟨fun j p => y p j, rfl⟩
  have h1 : DenseRange (c ∘ ι) := hcs.denseRange.comp hι hcc
  have h2 : DenseRange (proj d e ∘ (c ∘ ι)) :=
    (proj_surjective d e).denseRange.comp h1 (proj_continuous d e)
  refine Dense.mono ?_ h2
  rintro _ ⟨n, rfl⟩
  have : (proj d e ∘ (c ∘ ι)) n = ∑ j, n j • g j := by
    funext p i
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i]
    · show Ideal.Quotient.mk _ ((n i : ℤ) : ℤ_[p])
        = n i • Ideal.Quotient.mk (Ideal.span {gen p (e p i)}) (if i = i then 1 else 0)
      rw [if_pos rfl, zsmul_eq_mul, map_one, mul_one, map_intCast]
    · intro j _ hji
      show n j • Ideal.Quotient.mk (Ideal.span {gen p (e p i)}) (if i = j then 1 else 0) = 0
      rw [if_neg (Ne.symm hji), map_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [this]
  exact AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (Set.mem_range_self j)) _)

end P437070

open P437070 in
theorem OMA.solution : type_of% @OMA.S_mo_437070_c2.main := by
  refine ⟨?_, converse⟩
  intro G _ _ _ _ _ _ d g hg
  obtain ⟨e, Ψ, he, hc, hs, hk⟩ := exists_Psi G d g hg
  obtain ⟨F⟩ := iso_of_Psi G d e Ψ hc hs hk
  refine ⟨e, ⟨he, ⟨F⟩⟩, ?_⟩
  rintro e' ⟨he', ⟨F'⟩⟩
  exact exp_unique d e' e he' he (F'.symm.trans F).toAddEquiv
