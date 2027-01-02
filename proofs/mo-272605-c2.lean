import OMAStatements.S_mo_272605_c2
import Mathlib

open NumberField

namespace HasseIdx

open OMA.S_mo_272605_c2

theorem act_val {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    (((act g u : (𝓞 K)ˣ) : 𝓞 K) : K) = g ((u : 𝓞 K) : K) := rfl

theorem act_mul {K : Type} [Field K] [NumberField K] (g h : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    act (g * h) u = act g (act h u) := by
  apply Units.ext; apply RingOfIntegers.ext
  rw [act_val, act_val, act_val, AlgEquiv.mul_apply]

theorem act_invol {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K) (hg : g * g = 1)
    (u : (𝓞 K)ˣ) : act g (act g u) = u := by
  rw [← act_mul, hg]
  apply Units.ext; apply RingOfIntegers.ext
  rw [act_val, AlgEquiv.one_apply]

theorem mem_fixed {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    u ∈ fixedUnits g ↔ act g u = u := Iff.rfl

theorem sq_mem {K : Type} [Field K] [NumberField K] (σ τ : K ≃ₐ[ℚ] K)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hc : σ * τ = τ * σ) (u : (𝓞 K)ˣ) :
    u ^ 2 ∈ fixedUnits σ ⊔ fixedUnits τ ⊔ fixedUnits (σ * τ) := by
  have hστ : (σ * τ) * (σ * τ) = 1 := by
    calc (σ * τ) * (σ * τ) = σ * (τ * σ) * τ := by simp only [mul_assoc]
      _ = σ * (σ * τ) * τ := by rw [hc]
      _ = (σ * σ) * (τ * τ) := by simp only [mul_assoc]
      _ = 1 := by rw [hσ, hτ, one_mul]
  set a := u * act σ u with ha
  set b := u * act τ u with hb
  set c := u * act (σ * τ) u with hcdef
  set N := u * act σ u * act τ u * act (σ * τ) u with hN
  have haf : a ∈ fixedUnits σ := by
    rw [mem_fixed, ha, map_mul, act_invol σ hσ, mul_comm]
  have hbf : b ∈ fixedUnits τ := by
    rw [mem_fixed, hb, map_mul, act_invol τ hτ, mul_comm]
  have hcf : c ∈ fixedUnits (σ * τ) := by
    rw [mem_fixed, hcdef, map_mul, act_invol (σ * τ) hστ, mul_comm]
  have hNf : N ∈ fixedUnits σ := by
    rw [mem_fixed, hN, map_mul, map_mul, map_mul, act_invol σ hσ, act_mul σ τ,
      act_invol σ hσ, ← act_mul σ τ]
    simp only [mul_comm, mul_left_comm]
  have habc : a * b * c = u ^ 2 * N := by
    rw [ha, hb, hcdef, hN, pow_two]
    ac_rfl
  have hkey : u ^ 2 = (a * N⁻¹) * b * c := by
    rw [mul_right_comm a, mul_right_comm (a * b), habc, mul_inv_cancel_right]
  rw [hkey]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact Subgroup.mem_sup_left (Subgroup.mem_sup_left
      (Subgroup.mul_mem _ haf (Subgroup.inv_mem _ hNf)))
  · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right hbf)
  · exact Subgroup.mem_sup_right hcf

theorem torsion_pm {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (h4 : Module.finrank ℚ K = 4) (x : NumberField.Units.torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  have hr : NumberField.InfinitePlace.nrRealPlaces K = 4 := by
    rw [← IsTotallyReal.finrank K, h4]
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · let f : (𝓞 K)ˣ →* K := (algebraMap (𝓞 K) K : 𝓞 K →* K).comp (Units.coeHom (𝓞 K))
    have hf : Function.Injective f := by
      intro a b hab
      apply Units.ext
      exact RingOfIntegers.coe_injective hab
    have ho : orderOf (f (x : (𝓞 K)ˣ)) = orderOf (x : (𝓞 K)ˣ) := orderOf_injective f hf _
    rw [← ho] at hc
    have := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc
      (IsPrimitiveRoot.orderOf (f (x : (𝓞 K)ˣ)))
    omega
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, ← Units.val_inj, Units.val_neg, Units.val_one, hi]

theorem neg_one_fixed {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K) :
    (-1 : (𝓞 K)ˣ) ∈ fixedUnits g := by
  rw [mem_fixed]
  apply Units.ext; apply RingOfIntegers.ext
  rw [act_val]
  simp

theorem zpow_two_red {Q : Type} [Group Q] (x : Q) (hx : x ^ 2 = 1) (z : ℤ) :
    ∃ n : Fin 2, x ^ z = x ^ (n : ℕ) := by
  have h2 : x ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact hx
  have hnn : 0 ≤ z % 2 := Int.emod_nonneg z (by norm_num)
  have hlt : z % 2 < 2 := Int.emod_lt_of_pos z (by norm_num)
  refine ⟨⟨(z % 2).toNat, by omega⟩, ?_⟩
  have hz : z = z % 2 + 2 * (z / 2) := by omega
  calc x ^ z = x ^ (z % 2 + 2 * (z / 2)) := by rw [← hz]
    _ = x ^ (z % 2) := by rw [zpow_add, zpow_mul, h2, one_zpow, mul_one]
    _ = x ^ (((z % 2).toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hnn]
    _ = x ^ ((z % 2).toNat) := zpow_natCast x _

end HasseIdx
theorem OMA.solution : type_of% @OMA.S_mo_272605_c2.main := by
  intro K _ _ σ τ h4 _ _ _ hσ hτ hc
  have h1 := HasseIdx.sq_mem σ τ hσ hτ hc
  set V := OMA.S_mo_272605_c2.fixedUnits σ ⊔ OMA.S_mo_272605_c2.fixedUnits τ ⊔
    OMA.S_mo_272605_c2.fixedUnits (σ * τ) with hV
  have : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have htor : ∀ q : (𝓞 K)ˣ ⧸ V, q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact h1 u
  have hfin : Finite ((𝓞 K)ˣ ⧸ V) :=
    CommGroup.finite_of_fg_isMulTorsion _ (fun q => (isOfFinOrder_iff_pow_eq_one).mpr
      ⟨2, by norm_num, htor q⟩)
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact Subgroup.index_ne_zero_of_finite
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 ((𝓞 K)ˣ ⧸ V) := fun q => ⟨1, by simpa using htor q⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hp
    exact ⟨n, by rw [Subgroup.index]; exact hn⟩
  · intro hTR
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 ((𝓞 K)ˣ ⧸ V) := fun q => ⟨1, by simpa using htor q⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hp
    have hrank : NumberField.Units.rank K = 3 := by
      have hr : NumberField.InfinitePlace.nrRealPlaces K = 4 := by
        rw [← IsTotallyReal.finrank K, h4]
      rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        hr, IsTotallyReal.nrComplexPlaces_eq_zero]
    let g : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ ⧸ V :=
      fun i => (NumberField.Units.fundSystem K i : (𝓞 K)ˣ ⧸ V)
    let F : (Fin (NumberField.Units.rank K) → Fin 2) → (𝓞 K)ˣ ⧸ V :=
      fun e => ∏ i, g i ^ ((e i : ℕ))
    have hsurj : Function.Surjective F := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H u =>
        obtain ⟨⟨ζ, e⟩, hu, -⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
        have hζV : (ζ : (𝓞 K)ˣ) ∈ V := by
          rcases HasseIdx.torsion_pm h4 ζ with h | h
          · rw [h]; exact V.one_mem
          · rw [h]; exact Subgroup.mem_sup_left (Subgroup.mem_sup_left (HasseIdx.neg_one_fixed σ))
        have hu' : (u : (𝓞 K)ˣ ⧸ V) =
            ((∏ i, (NumberField.Units.fundSystem K i) ^ (e i) : (𝓞 K)ˣ) : (𝓞 K)ˣ ⧸ V) := by
          apply QuotientGroup.eq.mpr
          dsimp only at hu
          rw [hu, mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
          exact V.inv_mem hζV
        choose r hr using fun i => HasseIdx.zpow_two_red (g i) (htor (g i)) (e i)
        refine ⟨r, ?_⟩
        rw [hu', QuotientGroup.mk_prod]
        simp only [QuotientGroup.mk_zpow, F]
        exact Finset.prod_congr rfl (fun i _ => (hr i).symm)
    have hle : Nat.card ((𝓞 K)ˣ ⧸ V) ≤ 2 ^ 3 := by
      calc Nat.card ((𝓞 K)ˣ ⧸ V) ≤ Nat.card (Fin (NumberField.Units.rank K) → Fin 2) :=
            Nat.card_le_card_of_surjective F hsurj
        _ = 2 ^ 3 := by rw [Nat.card_fun, hrank]; simp
    rw [Subgroup.index, hn]
    rw [hn] at hle
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp hle)
