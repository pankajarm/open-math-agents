import OMAStatements.S_mo_200286_c2
import Mathlib

namespace BT200286
open OMA.S_mo_200286_c2 Matrix

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {n : ℕ}

lemma mem_act (g : GL (Fin n) K) (M : Submodule O (Fin n → K)) (v : Fin n → K) :
    v ∈ act g M ↔ (g⁻¹).1 *ᵥ v ∈ M := by
  have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (g⁻¹).1 *ᵥ (g.1 *ᵥ w) ∈ M
    rw [mulVec_mulVec, h2, one_mulVec]; exact hw
  · intro h
    refine ⟨_, h, ?_⟩
    change g.1 *ᵥ ((g⁻¹).1 *ᵥ v) = v
    rw [mulVec_mulVec, h1, one_mulVec]

lemma mem_scale {c : K} (hc : c ≠ 0) (M : Submodule O (Fin n → K)) (v : Fin n → K) :
    v ∈ scale c M ↔ c⁻¹ • v ∈ M := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change c⁻¹ • (c • w) ∈ M
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]; exact hw
  · intro h
    refine ⟨_, h, ?_⟩
    change c • (c⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma act_mul (g h : GL (Fin n) K) (M : Submodule O (Fin n → K)) :
    act (g * h) M = act g (act h M) := by
  ext v
  rw [mem_act, mem_act, mem_act, mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev]

lemma act_one (M : Submodule O (Fin n → K)) : act 1 M = M := by
  ext v
  rw [mem_act]; simp

lemma act_eq_iff (g h : GL (Fin n) K) (M : Submodule O (Fin n → K)) :
    act g M = act h M ↔ act (g⁻¹ * h) M = M := by
  constructor
  · intro e
    rw [act_mul, ← e, ← act_mul, inv_mul_cancel, act_one]
  · intro e
    have h1 := congrArg (act g) e
    rw [← act_mul, mul_inv_cancel_left] at h1
    exact h1.symm

lemma act_scale (g : GL (Fin n) K) {c : K} (hc : c ≠ 0) (M : Submodule O (Fin n → K)) :
    act g (scale c M) = scale c (act g M) := by
  ext v
  rw [mem_act, mem_scale hc, mem_scale hc, mem_act, mulVec_smul]

lemma act_mono (g : GL (Fin n) K) {M N : Submodule O (Fin n → K)} (h : M ≤ N) :
    act g M ≤ act g N := Submodule.map_mono h

lemma act_inj (g : GL (Fin n) K) {M N : Submodule O (Fin n → K)} (h : act g M = act g N) :
    M = N := by
  rw [← act_one M, ← act_one N, ← inv_mul_cancel g, act_mul, act_mul, h]

lemma mem_std (v : Fin n → K) : v ∈ std O K n ↔ ∀ j, ∃ a : O, v j = algebraMap O K a := by
  constructor
  · intro hv
    have : std O K n ≤ chain K n (1 : O) n := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩ j
      refine ⟨if j = i then 1 else 0, ?_, fun _ => one_dvd _⟩
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    intro j
    obtain ⟨a, ha, -⟩ := this hv j
    exact ⟨a, ha⟩
  · intro h
    choose a ha using h
    have : v = ∑ j, a j • (Pi.single j 1 : Fin n → K) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply, ha, Algebra.smul_def]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma chain_top (t : O) : chain K n t n = std O K n := by
  ext v
  rw [mem_std]
  constructor
  · intro h j
    obtain ⟨a, ha, -⟩ := h j
    exact ⟨a, ha⟩
  · intro h j
    obtain ⟨a, ha⟩ := h j
    exact ⟨a, ha, fun h => absurd j.2 (by omega)⟩

lemma act_std (g : GL (Fin n) K) :
    act g (std O K n) = Submodule.span O (Set.range fun j => g.1.col j) := by
  unfold act std
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j
  change g.1 *ᵥ (Pi.single j 1) = _
  rw [mulVec_single_one]

lemma mul_inv' (g : GL (Fin n) K) : g.1 * (g⁻¹).1 = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
lemma inv_mul' (g : GL (Fin n) K) : (g⁻¹).1 * g.1 = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

section dvr
variable [IsDomain O] [IsFractionRing O K]

lemma inj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K

lemma lat1 (g : GL (Fin n) K) : Submodule.IsLattice K (act g (std O K n)) := by
  rw [act_std]
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  rw [Submodule.span_span_of_tower, eq_top_iff]
  intro v _
  have : v = ∑ j, ((g⁻¹).1 *ᵥ v) j • g.1.col j := by
    have h : g.1 *ᵥ ((g⁻¹).1 *ᵥ v) = v := by rw [mulVec_mulVec, mul_inv', one_mulVec]
    conv_lhs => rw [← h]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma lat2 [IsPrincipalIdealRing O] (M : Submodule O (Fin n → K)) (hM : Submodule.IsLattice K M) :
    ∃ g : GL (Fin n) K, M = act g (std O K n) := by
  have : Module.IsTorsionFree O K := inferInstance
  have : Module.Free O M := Submodule.IsLattice.free K M
  have hr : Module.finrank O M = n := by
    rw [Submodule.IsLattice.finrank_of_pi K M, Fintype.card_fin]
  let b : Module.Basis (Fin n) O M := Module.finBasisOfFinrankEq O M hr
  let b' := b.extendOfIsLattice K
  let e := Pi.basisFun K (Fin n)
  refine ⟨⟨e.toMatrix b', b'.toMatrix e, e.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip e⟩, ?_⟩
  rw [act_std]
  have h1 : (fun j => (e.toMatrix b').col j) = fun j => M.subtype (b j) := by
    funext j i
    simp [e, b', Module.Basis.toMatrix_apply]
  change M = Submodule.span O (Set.range fun j => (e.toMatrix b').col j)
  rw [h1]
  change M = Submodule.span O (Set.range (M.subtype ∘ b))
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma integral_of (g : GL (Fin n) K) (h : act g (std O K n) ≤ std O K n) :
    ∃ A : Matrix (Fin n) (Fin n) O, A.map (algebraMap O K) = g.1 := by
  have h1 : ∀ i j, ∃ a : O, g.1 i j = algebraMap O K a := by
    intro i j
    have : g.1.col j ∈ std O K n := h (by
      rw [act_std]; exact Submodule.subset_span ⟨j, rfl⟩)
    exact (mem_std _).1 this i
  choose A hA using h1
  exact ⟨Matrix.of A, by ext i j; simp [hA]⟩

lemma act_le {M N : Submodule O (Fin n → K)} (g : GL (Fin n) K)
    (h : ∀ v ∈ M, g.1 *ᵥ v ∈ N) : act g M ≤ N := by
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

lemma map_val (u : GL (Fin n) O) :
    (Matrix.GeneralLinearGroup.map (algebraMap O K) u).1 = u.1.map (algebraMap O K) := rfl

/-- a matrix of the Iwahori type preserves the chain -/
lemma iw_le (t : O) (u : GL (Fin n) O) (i : ℕ) (hu : ∀ l j : Fin n, i ≤ l → (j : ℕ) < i → t ∣ u.1 l j) :
    act (Matrix.GeneralLinearGroup.map (algebraMap O K) u) (chain K n t i) ≤ chain K n t i := by
  apply act_le
  intro v hv l
  choose a ha ha' using hv
  refine ⟨∑ j, u.1 l j * a j, ?_, ?_⟩
  · rw [map_val]
    simp [mulVec, dotProduct, ha]
  · intro hl
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : i ≤ j
    · exact dvd_mul_of_dvd_right (ha' j hj) _
    · exact dvd_mul_of_dvd_left (hu l j hl (by omega)) _

lemma iw_inv (t : O) (u : GL (Fin n) O) (hu : ∀ i j : Fin n, j < i → t ∣ u.1 i j) :
    ∀ i j : Fin n, j < i → t ∣ (u⁻¹).1 i j := by
  let π := Ideal.Quotient.mk (Ideal.span {t})
  have hπ : ∀ a, π a = 0 ↔ t ∣ a := fun a => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let w := Matrix.GeneralLinearGroup.map π u
  have hw : BlockTriangular w.1 (id : Fin n → Fin n) := fun i j h => (hπ _).2 (hu i j h)
  let _ : Invertible w.1 := Units.invertible w
  have h2 := blockTriangular_inv_of_blockTriangular hw
  intro i j h
  rw [← hπ]
  have h3 := h2 h
  rw [← Matrix.coe_units_inv] at h3
  rw [← h3]
  change _ = ((Matrix.GeneralLinearGroup.map π u)⁻¹).1 i j
  rw [← map_inv]
  rfl

lemma eq_of_le {M : Submodule O (Fin n → K)} (g : GL (Fin n) K) (h1 : act g M ≤ M)
    (h2 : act g⁻¹ M ≤ M) : act g M = M := by
  refine le_antisymm h1 ?_
  have := act_mono g h2
  rwa [← act_mul, mul_inv_cancel, act_one] at this

lemma std_fix (g : GL (Fin n) K) : act g (std O K n) = std O K n ↔
    ∃ u : GL (Fin n) O, g = Matrix.GeneralLinearGroup.map (algebraMap O K) u := by
  constructor
  · intro h
    obtain ⟨A, hA⟩ := integral_of g h.le
    have h' : act g⁻¹ (std O K n) = std O K n := by
      conv_lhs => rw [← h]
      rw [← act_mul, inv_mul_cancel, act_one]
    obtain ⟨B, hB⟩ := integral_of g⁻¹ h'.le
    have hi : Function.Injective fun M : Matrix (Fin n) (Fin n) O => M.map (algebraMap O K) :=
      Matrix.map_injective inj
    refine ⟨⟨A, B, hi ?_, hi ?_⟩, Units.ext hA.symm⟩
    · change (A * B).map (algebraMap O K) = (1 : Matrix _ _ O).map _
      rw [Matrix.map_mul, hA, hB, mul_inv', Matrix.map_one _ (map_zero _) (map_one _)]
    · change (B * A).map (algebraMap O K) = (1 : Matrix _ _ O).map _
      rw [Matrix.map_mul, hA, hB, inv_mul', Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro ⟨u, rfl⟩
    rw [← chain_top (1 : O)]
    refine eq_of_le _ (iw_le _ _ _ fun _ _ _ _ => one_dvd _) ?_
    rw [← map_inv]
    exact iw_le _ _ _ fun _ _ _ _ => one_dvd _

lemma chain_fix (t : O) (g : GL (Fin n) K) :
    (∀ i ≤ n, act g (chain K n t i) = chain K n t i) ↔
    ∃ u : GL (Fin n) O, (∀ i j : Fin n, j < i → t ∣ u.1 i j) ∧
      g = Matrix.GeneralLinearGroup.map (algebraMap O K) u := by
  constructor
  · intro h
    have h1 := h n le_rfl
    rw [chain_top, std_fix] at h1
    obtain ⟨u, rfl⟩ := h1
    refine ⟨u, fun i j hij => ?_, rfl⟩
    have h2 : (Pi.single j 1 : Fin n → K) ∈ chain K n t (j + 1) := by
      intro l
      by_cases hl : l = j
      · subst hl
        exact ⟨1, by simp, fun h => by omega⟩
      · exact ⟨0, by simp [hl], fun _ => dvd_zero _⟩
    have h3 : (Matrix.GeneralLinearGroup.map (algebraMap O K) u).1 *ᵥ (Pi.single j 1) ∈
        chain K n t (j + 1) := by
      rw [← h (j + 1) (by omega)]
      exact ⟨_, h2, rfl⟩
    obtain ⟨a, ha, hd⟩ := h3 i
    rw [mulVec_single_one, map_val] at ha
    have : u.1 i j = a := inj (K := K) ha
    rw [this]
    exact hd (by have := Fin.lt_def.1 hij; omega)
  · rintro ⟨u, hu, rfl⟩ i _
    refine eq_of_le _ (iw_le _ _ _ fun l j h1 h2 => hu l j (Fin.lt_def.2 (by omega))) ?_
    rw [← map_inv]
    exact iw_le _ _ _ fun l j h1 h2 => iw_inv t u hu l j (Fin.lt_def.2 (by omega))

lemma scale_scale {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) (M : Submodule O (Fin n → K)) :
    scale c (scale d M) = scale (c * d) M := by
  ext v
  rw [mem_scale hc, mem_scale hd, mem_scale (mul_ne_zero hc hd), smul_smul, _root_.mul_inv_rev]

lemma scale_unit (u : Oˣ) (M : Submodule O (Fin n → K)) : scale (algebraMap O K u) M = M := by
  have h0 : algebraMap O K u ≠ 0 := (u.isUnit.map (algebraMap O K)).ne_zero
  have key : ∀ (w : Oˣ) v, v ∈ M → algebraMap O K w • v ∈ M := fun w v hv => by
    rw [algebraMap_smul]; exact M.smul_mem _ hv
  ext v
  rw [mem_scale h0]
  constructor
  · intro h
    have := key u _ h
    rwa [smul_smul, mul_inv_cancel₀ h0, one_smul] at this
  · intro h
    have h2 : (algebraMap O K u)⁻¹ = algebraMap O K (u⁻¹ : Oˣ) := by
      rw [inv_eq_iff_eq_inv]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h2]; exact key _ _ h

lemma pow_form [IsDiscreteValuationRing O] {t : O} (ht : Irreducible t) {c : K} (hc : c ≠ 0) :
    ∃ (m : ℤ) (u : Oˣ), c = algebraMap O K t ^ m * algebraMap O K u := by
  have t0 : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ inj).2 ht.ne_zero
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 ht
  obtain ⟨j, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 ht
  refine ⟨(i : ℤ) - j, u * v⁻¹, ?_⟩
  have hv : algebraMap O K v ≠ 0 := (v.isUnit.map (algebraMap O K)).ne_zero
  have hv' : algebraMap O K v * algebraMap O K (v⁻¹ : Oˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [zpow_sub₀ t0, zpow_natCast, zpow_natCast, Units.val_mul, map_mul, map_mul, map_mul, map_pow,
    map_pow]
  field_simp
  linear_combination -hv'

lemma pow_uniq {t : O} (ht : Irreducible t) (hn : 0 < n) {m m' : ℤ}
    (h : scale (algebraMap O K t ^ m) (std O K n) = scale (algebraMap O K t ^ m') (std O K n)) :
    m' ≤ m := by
  by_contra hlt
  have t0 : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ inj).2 ht.ne_zero
  have h1 : (algebraMap O K t ^ m) • (Pi.single ⟨0, hn⟩ 1 : Fin n → K) ∈
      scale (algebraMap O K t ^ m') (std O K n) := by
    rw [← h]
    exact ⟨_, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, rfl⟩
  rw [mem_scale (zpow_ne_zero _ t0), mem_std] at h1
  obtain ⟨a, ha⟩ := h1 ⟨0, hn⟩
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at ha
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m' = m + (k + 1 : ℕ) := ⟨(m' - m - 1).toNat, by omega⟩
  rw [hk, zpow_add₀ t0, zpow_natCast] at ha
  have h2 : algebraMap O K (t ^ (k + 1) * a) = algebraMap O K 1 := by
    rw [map_mul, map_pow, ← ha, map_one]
    have := zpow_ne_zero m t0
    field_simp
  have h3 := inj h2
  exact ht.not_isUnit (IsUnit.of_mul_eq_one (t ^ k * a) (by rw [← h3]; ring))

end dvr

theorem all (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] (t : O) (n : ℕ) (ht : Irreducible t) :
    (∀ M : Submodule O (Fin n → K),
      Submodule.IsLattice K M ↔ ∃ g : GL (Fin n) K, M = act g (std O K n)) ∧
    (∀ g h : GL (Fin n) K, act g (std O K n) = act h (std O K n) ↔
      ∃ u : GL (Fin n) O, h = g * Matrix.GeneralLinearGroup.map (algebraMap O K) u) ∧
    (0 < n → ∀ g h : GL (Fin n) K,
      (∃ c : K, c ≠ 0 ∧ act h (std O K n) = scale c (act g (std O K n))) ↔
      ∃! m : ℤ, act h (std O K n) = scale (algebraMap O K t ^ m) (act g (std O K n))) ∧
    (chain K n t n = std O K n ∧ chain K n t 0 = scale (algebraMap O K t) (std O K n) ∧
      ∀ (g : GL (Fin n) K) (i j : ℕ), i < j → j ≤ n →
        act g (chain K n t i) < act g (chain K n t j)) ∧
    (∀ g h : GL (Fin n) K, (∀ i ≤ n, act g (chain K n t i) = act h (chain K n t i)) ↔
      ∃ u : GL (Fin n) O, (∀ i j : Fin n, j < i → t ∣ u.1 i j) ∧
        h = g * Matrix.GeneralLinearGroup.map (algebraMap O K) u) := by
  have t0 : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ inj).2 ht.ne_zero
  refine ⟨fun M => ⟨lat2 M, ?_⟩, fun g h => ?_, fun hn g h => ⟨?_, ?_⟩,
    ⟨chain_top t, ?_, fun g i j hij hj => ?_⟩, fun g h => ?_⟩
  · rintro ⟨g, rfl⟩; exact lat1 g
  · rw [act_eq_iff, std_fix]
    simp only [inv_mul_eq_iff_eq_mul]
  · rintro ⟨c, hc, h1⟩
    obtain ⟨m, u, rfl⟩ := pow_form (K := K) ht hc
    rw [← scale_scale (zpow_ne_zero _ t0) (right_ne_zero_of_mul hc), scale_unit] at h1
    refine ⟨m, h1, fun m' h2 => ?_⟩
    change act h _ = _ at h2
    rw [h1, ← act_scale _ (zpow_ne_zero _ t0), ← act_scale _ (zpow_ne_zero _ t0)] at h2
    have h3 := act_inj g h2
    exact le_antisymm (pow_uniq ht hn h3) (pow_uniq ht hn h3.symm)
  · rintro ⟨m, hm, -⟩
    exact ⟨_, zpow_ne_zero m t0, hm⟩
  · ext v
    rw [mem_scale t0, mem_std]
    refine forall_congr' fun j => ?_
    simp only [Nat.zero_le, forall_const, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨_, ha, ⟨b, rfl⟩⟩
      exact ⟨b, by rw [ha, map_mul, inv_mul_cancel_left₀ t0]⟩
    · rintro ⟨b, hb⟩
      exact ⟨t * b, by rw [map_mul, ← hb, mul_inv_cancel_left₀ t0], dvd_mul_right _ _⟩
  · refine lt_of_le_of_ne (act_mono g fun v hv l => ?_) fun h => ?_
    · obtain ⟨a, ha, hd⟩ := hv l
      exact ⟨a, ha, fun h => hd (by omega)⟩
    · have h1 := act_inj g h
      have h2 : (Pi.single ⟨i, by omega⟩ 1 : Fin n → K) ∈ chain K n t j := by
        intro l
        by_cases hl : l = ⟨i, by omega⟩
        · subst hl
          exact ⟨1, by simp, fun h => absurd h (by simp; omega)⟩
        · exact ⟨0, by simp [hl], fun _ => dvd_zero _⟩
      rw [← h1] at h2
      obtain ⟨a, ha, hd⟩ := h2 ⟨i, by omega⟩
      rw [Pi.single_eq_same, ← map_one (algebraMap O K)] at ha
      have := inj ha
      subst this
      exact ht.not_isUnit (isUnit_of_dvd_one (hd le_rfl))
  · simp only [act_eq_iff]
    rw [chain_fix]
    simp only [inv_mul_eq_iff_eq_mul]

end BT200286

theorem OMA.solution : type_of% @OMA.S_mo_200286_c2.main := BT200286.all
