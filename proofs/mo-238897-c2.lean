import OMAStatements.S_mo_238897_c2

/-!
# Proof of `OMA.S_mo_238897_c2.main`

Credit: @pankajarm (corrected edition); parent statement `mo-238897` (PR #20468) by
@caa1982, first disproof (PR #26071) by @ivillar, and shorter disproofs by @596050
(PR #42540) and @NathanNT (PR #124161, current proof on upstream main).
-/

open OMA.S_mo_238897_c2
open scoped BigOperators

namespace OMA.S_mo_238897_c2_Proof

/-!
## Part 1. Parent disproof `mo-238897` preserved verbatim
Adapted from `@ivillar` (PR #26071), `@596050` (PR #42540), and `@NathanNT` (PR #124161).
-/

private lemma part1_parent_disproof :
    ¬ ∀ N : ℕ, ∀ k : ℝ, 0 < k →
      ∃ d : ℕ, ∃ D : Equiv.Perm (Fin N) →* Matrix.GeneralLinearGroup (Fin d) ℂ,
        ∀ g : Equiv.Perm (Fin N),
          Matrix.trace (D g : Matrix (Fin d) (Fin d) ℂ) = (k : ℂ) ^ numCycles g := by
  intro h
  obtain ⟨d, D, e⟩ := h 1 (1 / 3) (by norm_num)
  have t := congrArg Complex.re (e 1)
  cases d <;> norm_num [numCycles, Equiv.Perm.parts_partition] at t
  linarith

/-!
## Part 3 (proved first, used in Part 2). Explicit permutation matrix representation
-/

private lemma baseMEncode_sum_lt (N m : ℕ) (f : Fin N → Fin m) :
    ∑ a : Fin N, (f a).1 * m ^ a.1 < m ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      have h1 := ih (fun a => f a.castSucc)
      have h2 : (f (Fin.last n)).1 + 1 ≤ m := (f (Fin.last n)).isLt
      have h3 : (f (Fin.last n)).1 * m ^ n + m ^ n ≤ m ^ n * m := by
        calc (f (Fin.last n)).1 * m ^ n + m ^ n
            = ((f (Fin.last n)).1 + 1) * m ^ n := by ring
          _ ≤ m * m ^ n := Nat.mul_le_mul_right _ h2
          _ = m ^ n * m := mul_comm _ _
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      omega

private def baseMEncode (N m : ℕ) (hm : 1 ≤ m) : (Fin N → Fin m) ≃ Fin (m ^ N) where
  toFun f := ⟨∑ a : Fin N, (f a).1 * m ^ a.1, baseMEncode_sum_lt N m f⟩
  invFun i a := ⟨baseMDigit m i.1 a.1, Nat.mod_lt _ (by omega)⟩
  left_inv f := by
    funext a
    apply Fin.ext
    dsimp only [baseMDigit]
    induction N with
    | zero => exact Fin.elim0 a
    | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        refine Fin.lastCases ?_ ?_ a
        · dsimp only [Fin.val_last]
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
          have hbound : ∑ x : Fin n, (f x.castSucc).1 * m ^ x.1 < m ^ n :=
            baseMEncode_sum_lt n m (fun x => f x.castSucc)
          rw [Nat.div_eq_of_lt hbound, zero_add, Nat.mod_eq_of_lt (f (Fin.last n)).isLt]
        · intro b
          dsimp only [Fin.val_castSucc]
          have hpow : m ^ n = m ^ b.1 * m ^ (n - b.1) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt b.isLt)]
          have hmul : (f (Fin.last n)).1 * m ^ n = ((f (Fin.last n)).1 * m ^ (n - b.1)) * m ^ b.1 := by
            rw [hpow]; ring
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
          have hdvd : m ∣ m ^ (n - b.1) := dvd_pow_self m (by omega)
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, show (f (Fin.last n)).1 * (m * q) = m * ((f (Fin.last n)).1 * q) by ring,
            Nat.add_mul_mod_self_left]
          exact ih (fun x => f x.castSucc) b
  right_inv i := by
    apply Fin.ext
    dsimp only [baseMDigit]
    have hi := i.isLt
    revert i
    induction N with
    | zero =>
        intro i hi
        simp at hi ⊢
        omega
    | succ n ih =>
        intro i hi
        rw [Fin.sum_univ_castSucc]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        have hlt_mod : i.1 % m ^ n < m ^ n := Nat.mod_lt _ (Nat.pow_pos (by omega))
        have hih := ih ⟨i.1 % m ^ n, hlt_mod⟩ hlt_mod
        have hsum_eq : ∑ x : Fin n, (i.1 / m ^ x.1) % m * m ^ x.1 =
            ∑ x : Fin n, ((i.1 % m ^ n) / m ^ x.1) % m * m ^ x.1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          have hpow : m ^ n = m ^ x.1 * m ^ (n - x.1) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt x.isLt)]
          have hdiv : i.1 = i.1 % m ^ n + ((i.1 / m ^ n) * m ^ (n - x.1)) * m ^ x.1 := by
            calc i.1 = i.1 % m ^ n + (i.1 / m ^ n) * m ^ n := (Nat.mod_add_div' i.1 (m ^ n)).symm
              _ = i.1 % m ^ n + (i.1 / m ^ n) * (m ^ x.1 * m ^ (n - x.1)) := by rw [hpow]
              _ = i.1 % m ^ n + ((i.1 / m ^ n) * m ^ (n - x.1)) * m ^ x.1 := by ring
          have hdiv' : i.1 / m ^ x.1 = (i.1 % m ^ n) / m ^ x.1 + (i.1 / m ^ n) * m ^ (n - x.1) := by
            conv_lhs => rw [hdiv]
            rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
          rw [hdiv']
          obtain ⟨q, hq⟩ := dvd_pow_self m (show n - x.1 ≠ 0 by omega)
          rw [hq, show (i.1 / m ^ n) * (m * q) = m * ((i.1 / m ^ n) * q) by ring,
            Nat.add_mul_mod_self_left]
        rw [hsum_eq, hih]
        have hdiv_lt : i.1 / m ^ n < m := by
          rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), mul_comm]
          simpa [pow_succ] using hi
        rw [Nat.mod_eq_of_lt hdiv_lt, mul_comm (i.1 / m ^ n) (m ^ n), Nat.mod_add_div]

private lemma markovMatrix_eq_encode (N m : ℕ) (hm : 1 ≤ m) (g : Equiv.Perm (Fin N))
    (i j : Fin (m ^ N)) :
    markovMatrix N m g i j =
      if ∀ a : Fin N, (baseMEncode N m hm).symm i a = (baseMEncode N m hm).symm j (g⁻¹ a) then 1
      else 0 := by
  dsimp only [markovMatrix, Matrix.of_apply]
  congr 1
  refine propext ⟨fun h a => Fin.ext (h a), fun h a => congrArg Fin.val (h a)⟩

private lemma markovMatrix_one (N m : ℕ) (hm : 1 ≤ m) :
    markovMatrix N m 1 = 1 := by
  ext i j
  rw [markovMatrix_eq_encode N m hm 1 i j, Matrix.one_apply]
  have hiff : (∀ a : Fin N, (baseMEncode N m hm).symm i a = (baseMEncode N m hm).symm j ((1 : Equiv.Perm (Fin N))⁻¹ a)) ↔ i = j := by
    constructor
    · intro h
      have heq : (baseMEncode N m hm).symm i = (baseMEncode N m hm).symm j := funext h
      exact (baseMEncode N m hm).symm.injective heq
    · rintro rfl a
      rfl
  by_cases hij : i = j
  · rw [if_pos (hiff.mpr hij), if_pos hij]
  · rw [if_neg (mt hiff.mp hij), if_neg hij]

private lemma markovMatrix_mul (N m : ℕ) (hm : 1 ≤ m) (g₁ g₂ : Equiv.Perm (Fin N)) :
    markovMatrix N m (g₁ * g₂) = markovMatrix N m g₁ * markovMatrix N m g₂ := by
  ext i k
  rw [Matrix.mul_apply]
  let e := baseMEncode N m hm
  let j₀ : Fin (m ^ N) := e (fun a => e.symm i (g₁ a))
  have hsum : ∑ j : Fin (m ^ N), markovMatrix N m g₁ i j * markovMatrix N m g₂ j k =
      markovMatrix N m g₁ i j₀ * markovMatrix N m g₂ j₀ k := by
    refine Finset.sum_eq_single j₀ ?_ (fun h => False.elim (h (Finset.mem_univ j₀)))
    intro j _ hne
    have hnot : ¬ ∀ a : Fin N, e.symm i a = e.symm j (g₁⁻¹ a) := by
      intro hall
      apply hne
      apply e.symm.injective
      funext a
      have h1 := hall (g₁ a)
      change e.symm i (g₁ a) = e.symm j (g₁.symm (g₁ a)) at h1
      rw [g₁.symm_apply_apply] at h1
      dsimp only [j₀]
      rw [e.symm_apply_apply]
      exact h1.symm
    rw [markovMatrix_eq_encode N m hm g₁ i j, if_neg hnot, zero_mul]
  rw [hsum]
  have h1 : markovMatrix N m g₁ i j₀ = 1 := by
    rw [markovMatrix_eq_encode N m hm g₁ i j₀, if_pos]
    intro a
    dsimp only [j₀]
    rw [e.symm_apply_apply]
    simp
    rfl
  rw [h1, one_mul, markovMatrix_eq_encode N m hm (g₁ * g₂) i k, markovMatrix_eq_encode N m hm g₂ j₀ k]
  have hiff : (∀ a : Fin N, e.symm i a = e.symm k ((g₁ * g₂)⁻¹ a)) ↔
      (∀ a : Fin N, e.symm j₀ a = e.symm k (g₂⁻¹ a)) := by
    dsimp only [j₀]
    simp only [e.symm_apply_apply, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · intro h a
      have h' := h (g₁ a)
      simpa using h'
    · intro h a
      have h' := h (g₁⁻¹ a)
      simpa using h'
  by_cases hcond : ∀ a : Fin N, e.symm i a = e.symm k ((g₁ * g₂)⁻¹ a)
  · rw [if_pos hcond, if_pos (hiff.mp hcond)]
  · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]

private def markovRep (N m : ℕ) (hm : 1 ≤ m) :
    Equiv.Perm (Fin N) →* Matrix.GeneralLinearGroup (Fin (m ^ N)) ℂ where
  toFun g :=
    { val := markovMatrix N m g
      inv := markovMatrix N m g⁻¹
      val_inv := by rw [← markovMatrix_mul N m hm, mul_inv_cancel, markovMatrix_one N m hm]
      inv_val := by rw [← markovMatrix_mul N m hm, inv_mul_cancel, markovMatrix_one N m hm] }
  map_one' := Units.ext (markovMatrix_one N m hm)
  map_mul' g₁ g₂ := Units.ext (markovMatrix_mul N m hm g₁ g₂)

private lemma card_fixed_funcs_eq_pow_numCycles (N m : ℕ) (g : Equiv.Perm (Fin N)) :
    Fintype.card { f : Fin N → Fin m // ∀ a : Fin N, f a = f (g⁻¹ a) } = m ^ numCycles g := by
  classical
  have hinv_iff : ∀ f : Fin N → Fin m,
      (∀ a : Fin N, f a = f (g⁻¹ a)) ↔ (∀ a : Fin N, f (g a) = f a) := by
    intro f
    constructor
    · intro h a
      have := h (g a)
      simpa using this
    · intro h a
      have := h (g⁻¹ a)
      simpa using this
  have hconst_cycle : ∀ (f : Fin N → Fin m), (∀ a, f (g a) = f a) →
      ∀ c ∈ g.cycleFactorsFinset, ∀ x ∈ c.support, ∀ y ∈ c.support, f x = f y := by
    intro f hf c hc x hx y hy
    have hcyc : c.IsCycle := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc |>.1
    obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
    have hcz : ∀ z : ℤ, ∀ u ∈ c.support, f ((c ^ z) u) = f u := by
      have hc1 : ∀ u ∈ c.support, f (c u) = f u := by
        intro u hu
        have hcg : c u = g u :=
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu
        rw [hcg, hf u]
      have hc_inv : ∀ u ∈ c.support, f (c⁻¹ u) = f u := by
        intro u hu
        have hmem : c⁻¹ u ∈ c.support := by
          rw [Equiv.Perm.mem_support] at hu ⊢
          intro h0
          apply hu
          have := congrArg c h0
          simpa using this
        have := hc1 (c⁻¹ u) hmem
        simpa using this.symm
      intro z
      refine Int.induction_on z ?_ ?_ ?_
      · intro u _; simp
      · intro n ih u hu
        have hmem : (c ^ (n : ℤ)) u ∈ c.support := by
          rw [Equiv.Perm.mem_support] at hu ⊢
          intro h0
          have hcomm : c ((c ^ (n : ℤ)) u) = (c ^ (n : ℤ)) (c u) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, ← zpow_add_one,
              add_comm]
          rw [h0] at hcomm
          exact hu ((c ^ (n : ℤ)).injective hcomm.symm)
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
          hc1 _ hmem, ih u hu]
      · intro n ih u hu
        have hmem : (c ^ (-(n : ℤ))) u ∈ c.support := by
          rw [Equiv.Perm.mem_support] at hu ⊢
          intro h0
          have hcomm : c ((c ^ (-(n : ℤ))) u) = (c ^ (-(n : ℤ))) (c u) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, ← zpow_add_one,
              add_comm]
          rw [h0] at hcomm
          exact hu ((c ^ (-(n : ℤ))).injective hcomm.symm)
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          hc_inv _ hmem, ih u hu]
    exact (hcz k x hx).symm
  have hcard_numCycles : g.cycleFactorsFinset.card + (Finset.univ \ g.support).card = numCycles g := by
    rw [numCycles, Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
      Fintype.card_fin, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]
    rfl
  have hcyc_ne : ∀ c ∈ g.cycleFactorsFinset, c.support.Nonempty := fun c hc =>
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  let e : { f : Fin N → Fin m // ∀ a : Fin N, f a = f (g⁻¹ a) } ≃
      ((c : g.cycleFactorsFinset) → Fin m) × ((a : (Finset.univ \ g.support : Finset (Fin N))) → Fin m) :=
    { toFun := fun f =>
        (fun c => f.1 (hcyc_ne c.1 c.2).choose, fun a => f.1 a.1)
      invFun := fun φ =>
        ⟨fun a =>
          if ha : a ∈ g.support then
            φ.1 ⟨g.cycleOf a, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha⟩
          else
            φ.2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩,
          by
            rw [hinv_iff]
            intro a
            by_cases ha : a ∈ g.support
            · have hga : g a ∈ g.support := by
                rwa [Equiv.Perm.mem_support, ne_eq, EmbeddingLike.apply_eq_iff_eq,
                  ← ne_eq, ← Equiv.Perm.mem_support]
              rw [dif_pos hga, dif_pos ha]
              exact congrArg φ.1 (Subtype.ext (Equiv.Perm.SameCycle.cycleOf_eq ⟨-1, by simp⟩))
            · have hga_eq : g a = a := by
                by_contra hne
                exact ha (Equiv.Perm.mem_support.mpr hne)
              rw [hga_eq]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext a
        dsimp only
        by_cases ha : a ∈ g.support
        · rw [dif_pos ha]
          have hc : g.cycleOf a ∈ g.cycleFactorsFinset :=
            Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
          have hmem_a : a ∈ (g.cycleOf a).support := by
            rw [Equiv.Perm.mem_support_cycleOf_iff]
            exact ⟨Equiv.Perm.SameCycle.refl g a, ha⟩
          exact hconst_cycle f.1 ((hinv_iff f.1).mp f.2) (g.cycleOf a) hc _
            (hcyc_ne _ hc).choose_spec a hmem_a
        · rw [dif_neg ha]
      right_inv := fun φ => by
        ext c
        · dsimp only
          have hx : (hcyc_ne c.1 c.2).choose ∈ c.1.support := (hcyc_ne c.1 c.2).choose_spec
          have hxg : (hcyc_ne c.1 c.2).choose ∈ g.support :=
            Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 hx
          rw [dif_pos hxg]
          have hcyc_eq : g.cycleOf (hcyc_ne c.1 c.2).choose = c.1 :=
            ((g.eq_cycleOf_of_mem_cycleFactorsFinset_iff c.1 c.2 _).mpr hx).symm
          apply congrArg (fun x => (φ.1 x : ℕ))
          apply Subtype.ext
          exact hcyc_eq
        · dsimp only
          have hna : c.1 ∉ g.support := (Finset.mem_sdiff.mp c.2).2
          rw [dif_neg hna] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, ← pow_add, hcard_numCycles]

private lemma part3_explicit :
    ∀ N m : ℕ, 1 ≤ m →
      ∃ D : Equiv.Perm (Fin N) →* Matrix.GeneralLinearGroup (Fin (m ^ N)) ℂ,
        (∀ g : Equiv.Perm (Fin N),
          (D g : Matrix (Fin (m ^ N)) (Fin (m ^ N)) ℂ) = markovMatrix N m g) ∧
        (∀ g : Equiv.Perm (Fin N),
          Matrix.trace (D g : Matrix (Fin (m ^ N)) (Fin (m ^ N)) ℂ) = (m : ℂ) ^ numCycles g) := by
  intro N m hm
  refine ⟨markovRep N m hm, fun _ => rfl, fun g => ?_⟩
  change Matrix.trace (markovMatrix N m g) = (m : ℂ) ^ numCycles g
  rw [Matrix.trace]
  dsimp only [Matrix.diag]
  simp_rw [markovMatrix_eq_encode N m hm g]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun i : Fin (m ^ N) =>
      ∀ a : Fin N, (baseMEncode N m hm).symm i a = (baseMEncode N m hm).symm i (g⁻¹ a))).card =
      Fintype.card { f : Fin N → Fin m // ∀ a : Fin N, f a = f (g⁻¹ a) } := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ => ⟨(baseMEncode N m hm).symm i, hi⟩
        invFun := fun ⟨f, hf⟩ => ⟨baseMEncode N m hm f, by simpa using hf⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext ((baseMEncode N m hm).apply_symm_apply i)
        right_inv := fun ⟨f, _⟩ => Subtype.ext ((baseMEncode N m hm).symm_apply_apply f) }
  rw [hcard, card_fixed_funcs_eq_pow_numCycles N m g, Nat.cast_pow]

/-!
## Part 2. Exact characterization for every N ≥ 1 and every real k > 0
-/

private lemma trace_involution_int {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A * A = 1) :
    ∃ z : ℤ, Matrix.trace A = (z : ℂ) := by
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := Matrix.toLin' A
  have hT2 : T.comp T = LinearMap.id := by
    rw [← Matrix.toLin'_mul, hA, Matrix.toLin'_one]
  let P : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := ((1 : ℂ) / 2) • (LinearMap.id + T)
  have hP2 : ∀ v : Fin d → ℂ, P (P v) = P v := by
    intro v
    have hTv : T (T v) = v := congrArg (fun f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => f v) hT2
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      hTv]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hT_eq : T = (2 : ℂ) • P - LinearMap.id := by
    apply LinearMap.ext
    intro v
    ext i
    simp only [P, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro v ⟨u, rfl⟩ hker
      rw [LinearMap.mem_ker] at hker
      rw [← hP2 u, hker]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, hP2 v, sub_self]
  let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range P)
  let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker P)
  let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have htraceP : LinearMap.trace ℂ (Fin d → ℂ) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b P, Matrix.trace]
    dsimp only [Matrix.diag]
    have hdiag : ∀ x, LinearMap.toMatrix b b P x x = if Sum.isLeft x then 1 else 0 := by
      intro x
      cases x with
      | inl i =>
          have hPi : P (b (Sum.inl i)) = b (Sum.inl i) := by
            have hbi : b (Sum.inl i) = (b1 i : Fin d → ℂ) := by
              simp only [b, Module.Basis.map_apply]
              change ((b1.prod b2 (Sum.inl i)).1 : Fin d → ℂ) +
                  ((b1.prod b2 (Sum.inl i)).2 : Fin d → ℂ) = (b1 i : Fin d → ℂ)
              rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
              simp
            have hmem : b (Sum.inl i) ∈ LinearMap.range P := hbi ▸ (b1 i).2
            obtain ⟨u, hu⟩ := hmem
            rw [← hu, hP2 u]
          rw [LinearMap.toMatrix_apply, hPi, b.repr_self, Finsupp.single_eq_same]
          rfl
      | inr j =>
          have hPj : P (b (Sum.inr j)) = 0 := by
            have hbj : b (Sum.inr j) = (b2 j : Fin d → ℂ) := by
              simp only [b, Module.Basis.map_apply]
              change ((b1.prod b2 (Sum.inr j)).1 : Fin d → ℂ) +
                  ((b1.prod b2 (Sum.inr j)).2 : Fin d → ℂ) = (b2 j : Fin d → ℂ)
              rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
              simp
            have hmem : b (Sum.inr j) ∈ LinearMap.ker P := hbj ▸ (b2 j).2
            exact LinearMap.mem_ker.mp hmem
          rw [LinearMap.toMatrix_apply, hPj, map_zero, Finsupp.zero_apply]
          rfl
    simp_rw [hdiag]
    rw [Fintype.sum_sum_type]
    simp only [Sum.isLeft_inl, ↓reduceIte, Sum.isLeft_inr, Bool.false_eq_true, Finset.sum_const_zero,
      add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range P)) =
        Module.finrank ℂ (LinearMap.range P) := by
      rw [← Module.finrank_eq_card_basis b1]
    exact_mod_cast hcard
  have htraceA : Matrix.trace A = LinearMap.trace ℂ (Fin d → ℂ) T := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)) T]
    simp [T]
  rw [htraceA, hT_eq, map_sub, map_smul, htraceP, LinearMap.trace_id, Module.finrank_fin_fun]
  refine ⟨2 * (Module.finrank ℂ (LinearMap.range P) : ℤ) - (d : ℤ), ?_⟩
  push_cast
  simp [smul_eq_mul]

private lemma numCycles_one (N : ℕ) : numCycles (1 : Equiv.Perm (Fin N)) = N := by
  simp [numCycles, Equiv.Perm.parts_partition]

private lemma numCycles_swap {N : ℕ} (hN : 2 ≤ N) :
    numCycles (Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩) = N - 1 := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hct : (Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩).cycleType = {2} := by
    rw [(Equiv.Perm.isCycle_swap hne).cycleType, Equiv.Perm.support_swap hne, Finset.card_pair hne]
  rw [numCycles, Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate,
    Fintype.card_fin, hct, Equiv.Perm.support_swap hne,
    Finset.card_pair hne, Multiset.card_singleton]
  omega

private lemma part2_characterization :
    ∀ N : ℕ, 1 ≤ N → ∀ k : ℝ, 0 < k →
      ((∃ d : ℕ, ∃ D : Equiv.Perm (Fin N) →* Matrix.GeneralLinearGroup (Fin d) ℂ,
          ∀ g : Equiv.Perm (Fin N),
            Matrix.trace (D g : Matrix (Fin d) (Fin d) ℂ) = (k : ℂ) ^ numCycles g) ↔
        ∃ m : ℕ, 1 ≤ m ∧ k = (m : ℝ)) := by
  intro N hN k hk
  constructor
  · rintro ⟨d, D, hD⟩
    have htr1 : (d : ℂ) = (k : ℂ) ^ N := by
      have h1 := hD 1
      rw [map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin, numCycles_one] at h1
      exact h1
    have hpow_d : k ^ N = (d : ℝ) := by
      have := congrArg Complex.re htr1
      simpa [← Complex.ofReal_pow] using this.symm
    by_cases hN1 : N = 1
    · subst hN1
      rw [pow_one] at hpow_d
      have hdpos : 1 ≤ d := by
        by_contra h0
        have : d = 0 := by omega
        subst this
        simp at hpow_d
        linarith
      exact ⟨d, hdpos, hpow_d⟩
    · have hN2 : 2 ≤ N := by omega
      let s : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hs2 : (D s : Matrix (Fin d) (Fin d) ℂ) * (D s : Matrix (Fin d) (Fin d) ℂ) = 1 := by
        have hmul : D s * D s = 1 := by
          rw [← map_mul, Equiv.swap_mul_self, map_one]
        exact congrArg Units.val hmul
      obtain ⟨z, hz⟩ := trace_involution_int (D s : Matrix (Fin d) (Fin d) ℂ) hs2
      have htrs := hD s
      rw [hz, numCycles_swap hN2] at htrs
      have hpow_z : k ^ (N - 1) = (z : ℝ) := by
        have := congrArg Complex.re htrs
        simpa [← Complex.ofReal_pow] using this.symm
      have hz_ne : (z : ℝ) ≠ 0 := by
        rw [← hpow_z]
        exact (pow_pos hk _).ne'
      have hk_rat : ∃ q : ℚ, k = (q : ℝ) := by
        refine ⟨(d : ℚ) / (z : ℚ), ?_⟩
        push_cast
        rw [eq_div_iff hz_ne, ← hpow_z, ← hpow_d, ← pow_succ', Nat.sub_add_cancel hN]
      obtain ⟨q, rfl⟩ := hk_rat
      have hq_pow : q ^ N = (d : ℚ) := by
        exact_mod_cast hpow_d
      have hq_int : IsIntegral ℤ q := by
        refine ⟨Polynomial.X ^ N - Polynomial.C (d : ℤ),
          Polynomial.monic_X_pow_sub_C (d : ℤ) (by omega), ?_⟩
        simp [hq_pow]
      obtain ⟨mZ, hmZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
      have hmZ_pos : 0 < mZ := by
        have h1 : (0 : ℝ) < (mZ : ℝ) := by
          have : (q : ℝ) = (mZ : ℝ) := by exact_mod_cast hmZ.symm
          linarith
        exact_mod_cast h1
      refine ⟨mZ.toNat, by omega, ?_⟩
      have h1 : (q : ℝ) = (mZ : ℝ) := by exact_mod_cast hmZ.symm
      rw [h1]
      have h2 : (mZ.toNat : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2.symm
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨D, _, htr⟩ := part3_explicit N m hm
    exact ⟨m ^ N, D, fun g => by simpa using htr g⟩

end OMA.S_mo_238897_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_238897_c2.main :=
  ⟨OMA.S_mo_238897_c2_Proof.part1_parent_disproof,
   OMA.S_mo_238897_c2_Proof.part2_characterization,
   OMA.S_mo_238897_c2_Proof.part3_explicit⟩
