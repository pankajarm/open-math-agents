import OMAStatements.S_mo_513303

open OMA.S_mo_513303
open scoped Classical

namespace OMA.P_mo_513303

/-! ### Section 1: Finite group permutation characters and cyclic-conjugacy-invariant functions -/

private def IsCyclicConjInv {G : Type} [Group G] (f : G → ℂ) : Prop :=
  ∀ g h : G, (∃ x : G, (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers h) →
    f g = f h

private lemma zpowers_map_conj {G : Type} [Group G] (g x : G) :
    (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers (x * g * x⁻¹) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by rw [conj_zpow]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨g ^ k, ⟨k, rfl⟩, by rw [conj_zpow]⟩

private lemma conj_mem_iff_zpowers_le {G : Type} [Group G] (H : Subgroup G) (g x : G) :
    x⁻¹ * g * x ∈ H ↔ (Subgroup.zpowers g).map (MulAut.conj x⁻¹).toMonoidHom ≤ H := by
  rw [zpowers_map_conj, inv_inv, Subgroup.zpowers_le]

private lemma permCharacter_eq_sum {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    permCharacter H g = (∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) / (Nat.card H : ℂ) := by
  rw [permCharacter, tsum_fintype]

private lemma permCharacter_cyclicConjInv {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    IsCyclicConjInv (permCharacter H) := by
  intro g h ⟨y, hy⟩
  rw [permCharacter_eq_sum, permCharacter_eq_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
  change (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) = if (y * x)⁻¹ * h * (y * x) ∈ H then (1 : ℂ) else 0
  congr 1
  rw [conj_mem_iff_zpowers_le, conj_mem_iff_zpowers_le]
  have hmap : (Subgroup.zpowers h).map (MulAut.conj (y * x)⁻¹).toMonoidHom =
      (Subgroup.zpowers g).map (MulAut.conj x⁻¹).toMonoidHom := by
    rw [← hy, Subgroup.map_map]
    congr 1
    ext z
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_inv_rev, inv_inv]
    group
  rw [hmap]

private lemma permCharacter_eq_zero_of_not_conj_le {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (g : G)
    (h : ¬ ∃ x : G, (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom ≤ H) :
    permCharacter H g = 0 := by
  rw [permCharacter_eq_sum]
  have hsum : ∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    intro hmem
    exact h ⟨x⁻¹, (conj_mem_iff_zpowers_le H g x).mp hmem⟩
  rw [hsum, zero_div]

private lemma permCharacter_ne_zero_of_mem {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (g : G) (hg : g ∈ H) :
    permCharacter H g ≠ 0 := by
  rw [permCharacter_eq_sum]
  have hcard : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  refine div_ne_zero ?_ hcard
  have hsum : ∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) =
      ((Finset.univ.filter (fun x : G => x⁻¹ * g * x ∈ H)).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  rw [hsum]
  refine Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, ?_⟩).ne'
  simp [hg]

private lemma permCharacter_norm_le {G : Type} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    ‖permCharacter H g‖ ≤ (Nat.card G : ℝ) := by
  rw [permCharacter_eq_sum, norm_div]
  have hcardH : (1 : ℝ) ≤ (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos (α := H)
  have hnormH : ‖(Nat.card H : ℂ)‖ = (Nat.card H : ℝ) := by simp
  rw [hnormH]
  calc ‖∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0)‖ / (Nat.card H : ℝ)
    _ ≤ ‖∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0)‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hcardH
    _ = ‖∑ x : G, (if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0)‖ := div_one _
    _ ≤ ∑ x : G, ‖if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _x : G, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> simp
    _ = (Nat.card G : ℝ) := by simp [Nat.card_eq_fintype_card]

private lemma exists_permCharacter_combo {G : Type} [Group G] [Fintype G]
    (f : G → ℂ) (hf : IsCyclicConjInv f) :
    ∃ a : Subgroup G → ℂ, ∀ g : G, ∑ H : Subgroup G, a H * permCharacter H g = f g := by
  suffices h : ∀ (d : ℕ) (f : G → ℂ), IsCyclicConjInv f →
      (∀ g : G, d < Nat.card (Subgroup.zpowers g) → f g = 0) →
      ∃ a : Subgroup G → ℂ, ∀ g : G, ∑ H : Subgroup G, a H * permCharacter H g = f g by
    refine h (Nat.card G) f hf fun g hgt => ?_
    have hle : Nat.card (Subgroup.zpowers g) ≤ Nat.card G := Subgroup.card_le_card_group _
    omega
  intro d
  induction d with
  | zero =>
    intro f _ hf0
    refine ⟨fun _ => 0, fun g => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero]
    exact (hf0 g (Nat.card_pos (α := Subgroup.zpowers g))).symm
  | succ d ih =>
    intro f hf hf0
    -- For each cyclic subgroup `K` of order `d + 1`, its conjugacy class has `n_K > 0` elements.
    -- Putting weight `f(g_K) / (n_K * permCharacter K g_K)` on every conjugate of `K`
    -- cancels `f` on all elements of order `d + 1`!
    let isCycOfOrder (K : Subgroup G) : Prop :=
      (∃ g : G, Subgroup.zpowers g = K) ∧ Nat.card K = d + 1
    let conjCount (K : Subgroup G) : ℕ :=
      (Finset.univ.filter (fun K' : Subgroup G =>
        ∃ x : G, K.map (MulAut.conj x).toMonoidHom = K')).card
    have hconjCount_pos : ∀ K : Subgroup G, 0 < conjCount K := fun K =>
      Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by
        ext z; simp⟩⟩
    let b : Subgroup G → ℂ := fun K =>
      if hK : isCycOfOrder K then
        let gK := Classical.choose hK.1
        f gK / ((conjCount K : ℂ) * permCharacter K gK)
      else 0
    let f' : G → ℂ := fun g => f g - ∑ K : Subgroup G, b K * permCharacter K g
    have hf'_inv : IsCyclicConjInv f' := by
      intro g h hgh
      dsimp only [f']
      rw [hf g h hgh]
      congr 1
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [permCharacter_cyclicConjInv K g h hgh]
    have hf'_zero : ∀ g : G, d < Nat.card (Subgroup.zpowers g) → f' g = 0 := by
      intro g hgt
      by_cases hgt' : d + 1 < Nat.card (Subgroup.zpowers g)
      · dsimp only [f']
        rw [hf0 g hgt', zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun K _ => ?_
        by_cases hK : isCycOfOrder K
        · have hnot : ¬ ∃ x : G, (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom ≤ K := by
            rintro ⟨x, hx⟩
            have hcard_map : Nat.card ((Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom) =
                Nat.card (Subgroup.zpowers g) :=
              (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj x).injective).toEquiv).symm
            have hle : Nat.card ((Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom) ≤ Nat.card K :=
              Subgroup.card_le_of_le hx
            rw [hcard_map, hK.2] at hle
            omega
          rw [permCharacter_eq_zero_of_not_conj_le K g hnot, mul_zero]
        · simp [b, hK]
      · have hord : Nat.card (Subgroup.zpowers g) = d + 1 := by omega
        dsimp only [f']
        rw [sub_eq_zero]
        let S : Finset (Subgroup G) := Finset.univ.filter (fun K : Subgroup G =>
          ∃ x : G, (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom = K)
        have hsum_eq : ∑ K : Subgroup G, b K * permCharacter K g = ∑ K ∈ S, b K * permCharacter K g := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun K _ hK_not => ?_
          by_cases hK : isCycOfOrder K
          · have hnot : ¬ ∃ x : G, (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom ≤ K := by
              rintro ⟨x, hx⟩
              have hcard_map : Nat.card ((Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom) =
                  Nat.card K := by
                have h1 : Nat.card ((Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom) =
                    Nat.card (Subgroup.zpowers g) :=
                  (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj x).injective).toEquiv).symm
                rw [h1, hord, hK.2]
              have heq : (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom = K :=
                Subgroup.eq_of_le_of_card_ge hx (le_of_eq hcard_map.symm)
              exact hK_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, heq⟩)
            rw [permCharacter_eq_zero_of_not_conj_le K g hnot, mul_zero]
          · simp [b, hK]
        rw [hsum_eq]
        have hterm : ∀ K ∈ S, b K * permCharacter K g = f g / (S.card : ℂ) := by
          intro K hK
          rcases (Finset.mem_filter.mp hK).2 with ⟨x, hx⟩
          have hK_cyc : isCycOfOrder K := by
            refine ⟨⟨x * g * x⁻¹, by rw [← zpowers_map_conj, hx]⟩, ?_⟩
            rw [← hx]
            have h1 : Nat.card ((Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom) =
                Nat.card (Subgroup.zpowers g) :=
              (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj x).injective).toEquiv).symm
            rw [h1, hord]
          dsimp only [b]
          rw [dif_pos hK_cyc]
          set gK := Classical.choose hK_cyc.1
          have hgK : Subgroup.zpowers gK = K := Classical.choose_spec hK_cyc.1
          have hconj : ∃ y : G, (Subgroup.zpowers g).map (MulAut.conj y).toMonoidHom = Subgroup.zpowers gK :=
            ⟨x, hx.trans hgK.symm⟩
          have hfgK : f gK = f g := (hf g gK hconj).symm
          have hperm_eq : permCharacter K g = permCharacter K gK :=
            permCharacter_cyclicConjInv K g gK hconj
          have hperm_ne : permCharacter K gK ≠ 0 :=
            permCharacter_ne_zero_of_mem K gK (hgK ▸ Subgroup.mem_zpowers gK)
          have hcount : conjCount K = S.card := by
            dsimp only [conjCount, S]
            congr 1; ext K'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, rfl⟩
              refine ⟨y * x, ?_⟩
              rw [← hx, Subgroup.map_map]
              congr 1; ext z; simp [MulAut.conj_apply, mul_assoc]
            · rintro ⟨y, rfl⟩
              refine ⟨y * x⁻¹, ?_⟩
              rw [← hx, Subgroup.map_map]
              congr 1; ext z; simp [MulAut.conj_apply, mul_assoc]
          rw [hfgK, hperm_eq, hcount]
          field_simp [hperm_ne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨Subgroup.zpowers g,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by
              ext z; simp⟩⟩).ne'
        rw [mul_div_cancel₀ _ hScard]
    rcases ih f' hf'_inv hf'_zero with ⟨a', ha'⟩
    refine ⟨fun H => a' H + b H, fun g => ?_⟩
    have h1 : ∑ H : Subgroup G, (a' H + b H) * permCharacter H g =
        (∑ H : Subgroup G, a' H * permCharacter H g) + ∑ H : Subgroup G, b H * permCharacter H g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun H _ => add_mul _ _ _
    rw [h1, ha' g]
    dsimp only [f']
    ring

/-! ### Section 2: Splitting weight invariance and periodicity -/

private lemma zpowers_pow_conj_eq {G : Type} [Group G] (g h x : G) (r : ℕ)
    (hgh : (Subgroup.zpowers g).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers h) :
    (Subgroup.zpowers (g ^ r)).map (MulAut.conj x).toMonoidHom = Subgroup.zpowers (h ^ r) := by
  rw [zpowers_map_conj] at hgh ⊢
  have h1 : x * g * x⁻¹ ∈ Subgroup.zpowers h := by rw [← hgh]; exact Subgroup.mem_zpowers _
  have h2 : h ∈ Subgroup.zpowers (x * g * x⁻¹) := by rw [hgh]; exact Subgroup.mem_zpowers _
  rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨k, hk⟩
  rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨l, hl⟩
  have hpow1 : x * g ^ r * x⁻¹ = (h ^ r) ^ k := by
    rw [← conj_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hpow2 : h ^ r = (x * g ^ r * x⁻¹) ^ l := by
    rw [← conj_pow, ← hl, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  apply le_antisymm
  · rw [Subgroup.zpowers_le, hpow1]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
  · rw [Subgroup.zpowers_le, hpow2]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) l

private lemma splittingWeight_pow_cyclicConjInv {G : Type} [Group G]
    (C : Set (Subgroup G))
    (hC : ∀ (x : G) (H : Subgroup G), H.map (MulAut.conj x).toMonoidHom ∈ C ↔ H ∈ C)
    (r : ℕ) :
    IsCyclicConjInv (fun g : G => splittingWeight C (g ^ r)) := by
  intro g h ⟨x, hx⟩
  dsimp only [splittingWeight]
  have hpow := zpowers_pow_conj_eq g h x r hx
  have hiff : Subgroup.zpowers (g ^ r) ∈ C ↔ Subgroup.zpowers (h ^ r) ∈ C := by
    rw [← hpow, hC x]
  simp [hiff]

private lemma pow_mod_card_eq {G : Type} [Group G] [Fintype G] (g : G) (m : ℕ) :
    g ^ (m % Nat.card G) = g ^ m := by
  have hcard : g ^ Nat.card G = 1 := by rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
  conv_rhs => rw [← Nat.div_add_mod m (Nat.card G), pow_add, pow_mul, hcard, one_pow, one_mul]

/-! ### Section 3: Summability bounds and Möbius inversion -/

private lemma summable_prime_inv_rpow {bad : Finset Nat.Primes} {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : GoodPrime bad => (p.val.val : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  have hinj : Function.Injective (fun p : GoodPrime bad => p.val.val) := by
    intro p q h
    exact Subtype.ext (Subtype.ext h)
  have hcomp : Summable (fun p : GoodPrime bad => ((p.val.val : ℝ) ^ σ)⁻¹) :=
    hnat.comp_injective hinj
  refine hcomp.congr fun p => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma summable_triple_bound {bad : Finset Nat.Primes} {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun t : ℕ × (ℕ × GoodPrime bad) =>
      (t.2.2.val.val : ℝ) ^ (-(((t.1 + 1) * (t.2.1 + 1) : ℕ) : ℝ) * σ)) := by
  -- Use `(i + 1) * (k + 1) ≥ i + k + 1` so the term is bounded by `r * r^i * r^k` where `r = p^(-σ) ≤ 2^(-σ) < 1/2`
  have hgeom : ∀ p : GoodPrime bad,
      Summable (fun ik : ℕ × ℕ => (p.val.val : ℝ) ^ (-(((ik.1 + 1) + ik.2 : ℕ) : ℝ) * σ)) := by
    intro p
    have hr_nonneg : 0 ≤ (p.val.val : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hp2 : (2 : ℝ) ≤ (p.val.val : ℝ) := by exact_mod_cast p.val.prop.two_le
    have hr_lt_one : (p.val.val : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    have hs1 : Summable (fun i : ℕ => ((p.val.val : ℝ) ^ (-σ)) ^ i) :=
      summable_geometric_of_lt_one hr_nonneg hr_lt_one
    have hs2 : Summable (fun ik : ℕ × ℕ =>
        (p.val.val : ℝ) ^ (-σ) * (((p.val.val : ℝ) ^ (-σ)) ^ ik.1 * ((p.val.val : ℝ) ^ (-σ)) ^ ik.2)) :=
      (hs1.mul_of_nonneg hs1 (fun _ => pow_nonneg hr_nonneg _) (fun _ => pow_nonneg hr_nonneg _)).mul_left _
    refine hs2.congr fun ⟨i, k⟩ => ?_
    have hpos : (0 : ℝ) < (p.val.val : ℝ) := by linarith
    dsimp only
    rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le,
      ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1; push_cast; ring
  have hsum_p : Summable (fun p : GoodPrime bad =>
      ∑' ik : ℕ × ℕ, (p.val.val : ℝ) ^ (-(((ik.1 + 1) + ik.2 : ℕ) : ℝ) * σ)) := by
    have hbound : ∀ p : GoodPrime bad,
        ∑' ik : ℕ × ℕ, (p.val.val : ℝ) ^ (-(((ik.1 + 1) + ik.2 : ℕ) : ℝ) * σ) ≤
        4 * (p.val.val : ℝ) ^ (-σ) := by
      intro p
      have hpos : (0 : ℝ) < (p.val.val : ℝ) := by exact_mod_cast p.val.prop.pos
      have hp2 : (2 : ℝ) ≤ (p.val.val : ℝ) := by exact_mod_cast p.val.prop.two_le
      have hr_nonneg : 0 ≤ (p.val.val : ℝ) ^ (-σ) := Real.rpow_nonneg hpos.le _
      have hr_le_half : (p.val.val : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [Real.rpow_neg hpos.le, one_div]
        refine inv_anti₀ (by norm_num) ?_
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ.le
          _ ≤ (p.val.val : ℝ) ^ σ := Real.rpow_le_rpow (by norm_num) hp2 (by linarith)
      have hr_lt_one : (p.val.val : ℝ) ^ (-σ) < 1 := lt_of_le_of_lt hr_le_half (by norm_num)
      have heq : (fun ik : ℕ × ℕ => (p.val.val : ℝ) ^ (-(((ik.1 + 1) + ik.2 : ℕ) : ℝ) * σ)) =
          (fun ik : ℕ × ℕ => (p.val.val : ℝ) ^ (-σ) *
            (((p.val.val : ℝ) ^ (-σ)) ^ ik.1 * ((p.val.val : ℝ) ^ (-σ)) ^ ik.2)) := by
        funext ⟨i, k⟩
        dsimp only
        rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le,
          ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1; push_cast; ring
      rw [heq, tsum_mul_left]
      have hs1 : Summable (fun i : ℕ => ((p.val.val : ℝ) ^ (-σ)) ^ i) :=
        summable_geometric_of_lt_one hr_nonneg hr_lt_one
      have hs_prod : Summable (fun ik : ℕ × ℕ => ((p.val.val : ℝ) ^ (-σ)) ^ ik.1 * ((p.val.val : ℝ) ^ (-σ)) ^ ik.2) :=
        hs1.mul_of_nonneg hs1 (fun _ => pow_nonneg hr_nonneg _) (fun _ => pow_nonneg hr_nonneg _)
      rw [hs_prod.tsum_prod]
      dsimp only
      rw [tsum_congr (fun i => tsum_mul_left), tsum_mul_right,
        tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
      have h1r : (1 - (p.val.val : ℝ) ^ (-σ))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      have hsq : (1 - (p.val.val : ℝ) ^ (-σ))⁻¹ * (1 - (p.val.val : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 - (p.val.val : ℝ) ^ (-σ))]
      nlinarith
    exact Summable.of_nonneg_of_le (fun p => tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      hbound ((summable_prime_inv_rpow hσ).mul_left 4)
  -- Reindex `ℕ × (ℕ × GoodPrime bad) ≃ GoodPrime bad × (ℕ × ℕ)`
  let e : ℕ × (ℕ × GoodPrime bad) ≃ GoodPrime bad × (ℕ × ℕ) :=
    { toFun := fun t => (t.2.2, (t.1, t.2.1))
      invFun := fun u => (u.2.1, (u.2.2, u.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_big : Summable (fun u : GoodPrime bad × (ℕ × ℕ) =>
      (u.1.val.val : ℝ) ^ (-(((u.2.1 + 1) + u.2.2 : ℕ) : ℝ) * σ)) := by
    rw [summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact ⟨hgeom, hsum_p⟩
  have hsum_big' : Summable (fun t : ℕ × (ℕ × GoodPrime bad) =>
      (t.2.2.val.val : ℝ) ^ (-(((t.1 + 1) + t.2.1 : ℕ) : ℝ) * σ)) :=
    (e.summable_iff).mpr hsum_big
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_ hsum_big'
  intro ⟨i, k, p⟩
  have hp1 : (1 : ℝ) ≤ (p.val.val : ℝ) := by exact_mod_cast p.val.prop.one_le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hle : (i + 1) + k ≤ (i + 1) * (k + 1) := by nlinarith
  have hleR : (((i + 1) + k : ℕ) : ℝ) ≤ (((i + 1) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hle
  nlinarith

private lemma norm_cpow_neg_mul {p : ℕ} (hp : 0 < p) (s : ℂ) (N : ℕ) :
    ‖((p : ℂ) ^ (-s)) ^ N‖ = (p : ℝ) ^ (-(N : ℝ) * s.re) := by
  rw [norm_pow, Complex.norm_natCast_cpow_of_pos hp]
  simp only [Complex.neg_re, ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  congr 1; ring

private lemma cpow_neg_mul_pow {p : ℕ} (hp : 0 < p) (s : ℂ) (a b : ℕ) :
    ((p : ℂ) ^ (-((a : ℂ) * s))) ^ b = (p : ℂ) ^ (-(((a * b : ℕ) : ℂ) * s)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

private lemma moebius_divisor_sum_complex (N : ℕ) (hN : 0 < N) :
    ∑ d ∈ N.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if N = 1 then 1 else 0 := by
  have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) N =
      if N = 1 then 1 else 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ArithmeticFunction.one_apply]
  rw [ArithmeticFunction.mul_apply] at h1
  have h2 : ∑ x ∈ N.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun d e => (ArithmeticFunction.moebius d : ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : N / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd hN (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hd_pos]
  rw [h2] at h1
  have hcast := congrArg (Int.cast (R := ℂ)) h1
  simpa using hcast

private lemma main_of_finite_group {G : Type} [Group G] [Fintype G]
    (C : Set (Subgroup G))
    (hC : ∀ (x : G) (H : Subgroup G), H.map (MulAut.conj x).toMonoidHom ∈ C ↔ H ∈ C) :
    ∃ c : ℕ → Subgroup G → ℂ,
      ∀ (bad : Finset Nat.Primes) (F : GoodPrime bad → G) (s : ℂ), 1 < s.re →
        Summable (fun i => ‖formulaTerm F c s i‖) ∧
        primeZeta F C s = ∑' i, formulaTerm F c s i := by
  -- Construct `c : ℕ → Subgroup G → ℂ` via Artin-type induction on cyclic subgroups
  have hc_exists : ∀ r : ℕ, ∃ a : Subgroup G → ℂ,
      ∀ g : G, ∑ H : Subgroup G, a H * permCharacter H g = splittingWeight C (g ^ r) :=
    fun r => exists_permCharacter_combo _ (splittingWeight_pow_cyclicConjInv C hC r)
  let c : ℕ → Subgroup G → ℂ := fun r => Classical.choose (hc_exists r)
  have hc_spec : ∀ (m : ℕ) (g : G),
      ∑ H : Subgroup G, c (m % Nat.card G) H * permCharacter H g = splittingWeight C (g ^ m) := by
    intro m g
    rw [Classical.choose_spec (hc_exists (m % Nat.card G)) g, pow_mod_card_eq]
  refine ⟨c, fun bad F s hs => ?_⟩
  -- For each `H`, `logArtin F H (((i + 1 : ℕ) : ℂ) * s)` is a summable series
  have hlog_summable : ∀ (H : Subgroup G) (i : ℕ),
      Summable (fun q : ℕ × GoodPrime bad =>
        permCharacter H (F q.2 ^ (q.1 + 1)) *
          ((q.2.val.val : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) * s))) ^ (q.1 + 1) / ((q.1 + 1 : ℕ) : ℂ)) := by
    intro H i
    have htriple := OMA.P_mo_513303.summable_triple_bound (bad := bad) hs
    have hslice : Summable (fun q : ℕ × GoodPrime bad =>
        (q.2.val.val : ℝ) ^ (-(((i + 1) * (q.1 + 1) : ℕ) : ℝ) * s.re)) :=
      htriple.prod_factor i
    refine Summable.of_norm_bounded (g := fun q : ℕ × GoodPrime bad =>
        (Nat.card G : ℝ) * (q.2.val.val : ℝ) ^ (-(((i + 1) * (q.1 + 1) : ℕ) : ℝ) * s.re))
      (hslice.mul_left _) fun ⟨k, p⟩ => ?_
    dsimp only
    rw [norm_div, norm_mul, OMA.P_mo_513303.cpow_neg_mul_pow p.val.prop.pos,
      Complex.norm_natCast_cpow_of_pos p.val.prop.pos]
    have hre : (-((((i + 1) * (k + 1) : ℕ) : ℂ) * s)).re = -(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re := by simp
    rw [hre]
    have hnorm_k : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos k
    calc ‖permCharacter H (F p ^ (k + 1))‖ * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) /
          ‖((k + 1 : ℕ) : ℂ)‖
      _ ≤ ‖permCharacter H (F p ^ (k + 1))‖ * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            zero_lt_one hnorm_k
      _ = ‖permCharacter H (F p ^ (k + 1))‖ * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) := div_one _
      _ ≤ (Nat.card G : ℝ) * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) :=
          mul_le_mul_of_nonneg_right (OMA.P_mo_513303.permCharacter_norm_le H _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- Define the combined triple-sum term `term i (k, p)`
  let term : ℕ → ℕ × GoodPrime bad → ℂ := fun i q =>
    ((ArithmeticFunction.moebius (i + 1) : ℤ) : ℂ) / ((i + 1 : ℕ) : ℂ) *
      (splittingWeight C (F q.2 ^ ((i + 1) * (q.1 + 1))) *
        ((q.2.val.val : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) * s))) ^ (q.1 + 1) / ((q.1 + 1 : ℕ) : ℂ))
  -- Rewrite `formulaTerm F c s i` as `∑' q, term i q`
  have hformula_eq : ∀ i : ℕ, formulaTerm F c s i = ∑' q : ℕ × GoodPrime bad, term i q := by
    intro i
    dsimp only [formulaTerm]
    rw [tsum_fintype]
    have hsum_log : ∑ H : Subgroup G, c ((i + 1) % Nat.card G) H * logArtin F H (((i + 1 : ℕ) : ℂ) * s) =
        ∑' q : ℕ × GoodPrime bad,
          (∑ H : Subgroup G, c ((i + 1) % Nat.card G) H * permCharacter H (F q.2 ^ (q.1 + 1))) *
            ((q.2.val.val : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) * s))) ^ (q.1 + 1) / ((q.1 + 1 : ℕ) : ℂ) := by
      have h1 : ∀ H : Subgroup G,
          c ((i + 1) % Nat.card G) H * logArtin F H (((i + 1 : ℕ) : ℂ) * s) =
          ∑' q : ℕ × GoodPrime bad,
            c ((i + 1) % Nat.card G) H * (permCharacter H (F q.2 ^ (q.1 + 1)) *
              ((q.2.val.val : ℂ) ^ (-(((i + 1 : ℕ) : ℂ) * s))) ^ (q.1 + 1) / ((q.1 + 1 : ℕ) : ℂ)) :=
        fun H => (tsum_mul_left).symm
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum (fun H _ => (hlog_summable H i).mul_left _)]
      congr 1; funext q
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun H _ => ?_
      ring
    rw [hsum_log, ← tsum_mul_left]
    congr 1; funext ⟨k, p⟩
    rw [hc_spec (i + 1) (F p ^ (k + 1)), ← pow_mul, mul_comm (k + 1) (i + 1)]
  -- Show `term` is jointly summable on `ℕ × (ℕ × GoodPrime bad)`
  have hterm_summable : Summable (fun t : ℕ × (ℕ × GoodPrime bad) => term t.1 t.2) := by
    have htriple := OMA.P_mo_513303.summable_triple_bound (bad := bad) hs
    refine Summable.of_norm_bounded (g := fun t : ℕ × (ℕ × GoodPrime bad) =>
        (t.2.2.val.val : ℝ) ^ (-(((t.1 + 1) * (t.2.1 + 1) : ℕ) : ℝ) * s.re)) htriple fun ⟨i, k, p⟩ => ?_
    dsimp only [term]
    rw [norm_mul, norm_div, norm_div, norm_mul, OMA.P_mo_513303.cpow_neg_mul_pow p.val.prop.pos,
      Complex.norm_natCast_cpow_of_pos p.val.prop.pos]
    have hre : (-((((i + 1) * (k + 1) : ℕ) : ℂ) * s)).re = -(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re := by simp
    rw [hre]
    have hmu : ‖((ArithmeticFunction.moebius (i + 1) : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree (i + 1)
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    have hsw : ‖splittingWeight C (F p ^ ((i + 1) * (k + 1)))‖ ≤ 1 := by
      dsimp only [splittingWeight]; split_ifs <;> simp
    have hi1 : (1 : ℝ) ≤ ‖((i + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos i
    have hk1 : (1 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos k
    have hmu_div : ‖((ArithmeticFunction.moebius (i + 1) : ℤ) : ℂ)‖ / ‖((i + 1 : ℕ) : ℂ)‖ ≤ 1 := by
      calc ‖((ArithmeticFunction.moebius (i + 1) : ℤ) : ℂ)‖ / ‖((i + 1 : ℕ) : ℂ)‖
        _ ≤ 1 / 1 := div_le_div₀ zero_le_one hmu zero_lt_one hi1
        _ = 1 := div_one 1
    have hsw_div : ‖splittingWeight C (F p ^ ((i + 1) * (k + 1)))‖ *
          (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) / ‖((k + 1 : ℕ) : ℂ)‖ ≤
        (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) := by
      calc ‖splittingWeight C (F p ^ ((i + 1) * (k + 1)))‖ *
            (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) / ‖((k + 1 : ℕ) : ℂ)‖
        _ ≤ 1 * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hsw (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              zero_lt_one hk1
        _ = (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) := by ring
    calc ‖((ArithmeticFunction.moebius (i + 1) : ℤ) : ℂ)‖ / ‖((i + 1 : ℕ) : ℂ)‖ *
          (‖splittingWeight C (F p ^ ((i + 1) * (k + 1)))‖ *
            (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) / ‖((k + 1 : ℕ) : ℂ)‖)
      _ ≤ 1 * (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) :=
          mul_le_mul hmu_div hsw_div (by positivity) zero_le_one
      _ = (p.val.val : ℝ) ^ (-(((i + 1) * (k + 1) : ℕ) : ℝ) * s.re) := one_mul _
  constructor
  · -- Part A: `Summable (fun i => ‖formulaTerm F c s i‖)`
    have hnorm_sum : Summable (fun t : ℕ × (ℕ × GoodPrime bad) => ‖term t.1 t.2‖) := hterm_summable.norm
    have houter : Summable (fun i : ℕ => ∑' q : ℕ × GoodPrime bad, ‖term i q‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hnorm_sum |>.2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) houter
    rw [hformula_eq i]
    exact norm_tsum_le_tsum_norm (hterm_summable.prod_factor i).norm
  · -- Part B: `primeZeta F C s = ∑' i, formulaTerm F c s i`
    simp_rw [hformula_eq]
    rw [← hterm_summable.tsum_prod]
    let e : ℕ × (ℕ × GoodPrime bad) ≃ GoodPrime bad × (ℕ × ℕ) :=
      { toFun := fun t => (t.2.2, (t.1, t.2.1))
        invFun := fun u => (u.2.1, (u.2.2, u.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_e : Summable (fun u : GoodPrime bad × (ℕ × ℕ) => term u.2.1 (u.2.2, u.1)) :=
      (e.summable_iff).mp hterm_summable
    have htsum_e : (∑' t : ℕ × (ℕ × GoodPrime bad), term t.1 t.2) =
        ∑' u : GoodPrime bad × (ℕ × ℕ), term u.2.1 (u.2.2, u.1) :=
      e.tsum_eq (fun u => term u.2.1 (u.2.2, u.1))
    rw [htsum_e]
    rw [hsum_e.tsum_prod]
    dsimp only [primeZeta]
    congr 1; funext p
    -- For fixed `p`, group `(i, k) : ℕ × ℕ` by `N = (i + 1) * (k + 1)`
    have hp_sum : Summable (fun ik : ℕ × ℕ => term ik.1 (ik.2, p)) := hsum_e.prod_factor p
    have hp_sigma : Summable (fun x : Σ N : ℕ, {ik : ℕ × ℕ // (ik.1 + 1) * (ik.2 + 1) = N} =>
        term x.2.1.1 (x.2.1.2, p)) :=
      ((Equiv.sigmaFiberEquiv (fun ik : ℕ × ℕ => (ik.1 + 1) * (ik.2 + 1))).summable_iff).mpr hp_sum
    have hp_eq_sigma : (∑' ik : ℕ × ℕ, term ik.1 (ik.2, p)) =
        ∑' N : ℕ, ∑' x : {ik : ℕ × ℕ // (ik.1 + 1) * (ik.2 + 1) = N}, term x.1.1 (x.1.2, p) := by
      rw [← (Equiv.sigmaFiberEquiv (fun ik : ℕ × ℕ => (ik.1 + 1) * (ik.2 + 1))).tsum_eq
        (fun ik : ℕ × ℕ => term ik.1 (ik.2, p))]
      exact hp_sigma.tsum_sigma' (fun N => hp_sigma.sigma_factor N)
    rw [hp_eq_sigma]
    rw [tsum_eq_single 1]
    · -- Fiber `N = 1`: only `(0, 0)`
      have hfib1 : ∑' x : {ik : ℕ × ℕ // (ik.1 + 1) * (ik.2 + 1) = 1}, term x.1.1 (x.1.2, p) =
          term 0 (0, p) := by
        rw [tsum_eq_single ⟨(0, 0), rfl⟩]
        rintro ⟨⟨i, k⟩, hik⟩ hne
        exfalso
        have hi0 : i = 0 := by nlinarith
        have hk0 : k = 0 := by nlinarith
        exact hne (Subtype.ext (Prod.ext hi0 hk0))
      rw [hfib1]
      dsimp only [term]
      simp
    · -- Fiber `N ≠ 1`: sum is `0`
      intro N hN1
      by_cases hN0 : N = 0
      · subst hN0
        have hemp : IsEmpty {ik : ℕ × ℕ // (ik.1 + 1) * (ik.2 + 1) = 0} :=
          ⟨fun ⟨⟨i, k⟩, h⟩ => by simp at h⟩
        exact tsum_empty
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
        -- Bijection between `{ik | (ik.1 + 1) * (ik.2 + 1) = N}` and `N.divisors`
        let eDiv : {d : ℕ // d ∈ N.divisors} ≃ {ik : ℕ × ℕ // (ik.1 + 1) * (ik.2 + 1) = N} :=
          { toFun := fun ⟨d, hd⟩ =>
              ⟨(d - 1, N / d - 1), by
                have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
                have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
                have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdvd) hdpos
                rw [Nat.sub_add_cancel hdpos, Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' hdvd]⟩
            invFun := fun ⟨⟨i, k⟩, hik⟩ =>
              ⟨i + 1, Nat.mem_divisors.mpr ⟨⟨k + 1, hik.symm⟩, hN0⟩⟩
            left_inv := fun ⟨d, hd⟩ => by
              apply Subtype.ext
              exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hd)
            right_inv := fun ⟨⟨i, k⟩, hik⟩ => by
              apply Subtype.ext
              apply Prod.ext
              · simp
              · dsimp only
                have hdiv : N / (i + 1) = k + 1 := by
                  rw [← hik, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
                rw [hdiv]; simp }
        rw [← eDiv.tsum_eq, tsum_fintype]
        change ∑ b : ↥N.divisors, term (b.1 - 1) (N / b.1 - 1, p) = 0
        rw [Finset.sum_coe_sort N.divisors (fun d => term (d - 1) (N / d - 1, p))]
        have hterm_eq : ∀ d ∈ N.divisors,
            term (d - 1) (N / d - 1, p) =
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
                (splittingWeight C (F p ^ N) * (p.val.val : ℂ) ^ (-(N : ℂ) * s) / (N : ℂ)) := by
          intro d hd
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
          have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hNpos hdvd) hdpos
          dsimp only [term]
          rw [Nat.sub_add_cancel hdpos, Nat.sub_add_cancel hqpos,
            OMA.P_mo_513303.cpow_neg_mul_pow p.val.prop.pos,
            Nat.mul_div_cancel' hdvd]
          have hNcast : (d : ℂ) * ((N / d : ℕ) : ℂ) = (N : ℂ) := by
            exact_mod_cast Nat.mul_div_cancel' hdvd
          rw [← hNcast]
          ring
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul,
          OMA.P_mo_513303.moebius_divisor_sum_complex N hNpos, if_neg hN1, zero_mul]

end OMA.P_mo_513303

theorem OMA.solution : type_of% @OMA.S_mo_513303.main := by
  intro L _ _ _ C hC
  have := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  rcases OMA.P_mo_513303.main_of_finite_group C hC with ⟨c, hc⟩
  exact ⟨c, fun bad D s hs => hc bad D.frobenius s hs⟩
