import OMAStatements.S_mo_300954_c2
import Mathlib

namespace P3h
open OMA.S_mo_300954_c2

/-- finite on the kernel and finite order on a generator gives finite image -/
theorem finrange {W M : Type} [Group W] [Monoid M] (v : W →* Multiplicative ℤ) (τ : W →* M) (Φ : W)
    (hΦ : v Φ = Multiplicative.ofAdd 1) (hI : (τ '' (v.ker : Set W)).Finite) (m : ℕ) (hm : 0 < m)
    (h : τ Φ ^ m = 1) : (Set.range τ).Finite := by
  refine ((Finset.range m).finite_toSet.image2 (fun (j : ℕ) y => τ Φ ^ j * y) hI).subset ?_
  rintro _ ⟨w, rfl⟩
  have hm' : (m : ℤ) ≠ 0 := by omega
  set k := (v w).toAdd with hk
  have h0 := Int.emod_nonneg k hm'
  have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < m)
  refine ⟨(k % m).toNat, by simp; omega, τ (Φ ^ (-k) * w), ⟨_, ?_, rfl⟩, ?_⟩
  · change v (Φ ^ (-k) * w) = 1
    rw [map_mul, map_zpow, hΦ]
    apply Multiplicative.toAdd.injective
    simp [hk]
  · have e1 : τ (Φ ^ k) = τ Φ ^ (k % m).toNat := by
      have : k = ((k % m).toNat : ℤ) + m * (k / m) := by
        rw [Int.toNat_of_nonneg h0]; exact (Int.emod_add_mul_ediv k m).symm
      have h2 : τ ((Φ ^ m) ^ (k / m)) = 1 := by
        have h3 : τ (Φ ^ m) = 1 := by rw [map_pow, h]
        have h4 : Φ ^ m ∈ τ.ker := h3
        exact (τ.ker.zpow_mem h4 (k / m))
      conv_lhs => rw [this]
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, map_mul, h2, mul_one, map_pow]
    change τ Φ ^ (k % m).toNat * τ (Φ ^ (-k) * w) = τ w
    rw [← e1, ← map_mul]; congr 1; group

/-- a power of the generator commutes with the image of the kernel -/
theorem power {W M : Type} [Group W] [Monoid M] (I : Subgroup W) [I.Normal] (τ : W →* M) (Φ : W)
    (hI : (τ '' (I : Set W)).Finite) : ∃ m : ℕ, 0 < m ∧ ∀ i ∈ I, Commute (τ (Φ ^ m)) (τ i) := by
  have : Finite (τ '' (I : Set W)) := hI
  let N := τ '' (I : Set W)
  let c : ℕ → (N → N) := fun k y => ⟨τ (Φ ^ k) * y * τ (Φ ^ k)⁻¹, by
    obtain ⟨_, i, hi, rfl⟩ := y
    exact ⟨Φ ^ k * i * (Φ ^ k)⁻¹, ‹I.Normal›.conj_mem i hi _, by simp only [map_mul]⟩⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite c
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  refine ⟨b - a, by omega, fun i hi => ?_⟩
  have hinv : ∀ x : W, τ x * τ x⁻¹ = 1 := fun x => by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : ∀ x : W, τ x⁻¹ * τ x = 1 := fun x => by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 := congrArg Subtype.val (congrFun he ⟨τ i, i, hi, rfl⟩)
  change τ (Φ ^ a) * τ i * τ (Φ ^ a)⁻¹ = τ (Φ ^ b) * τ i * τ (Φ ^ b)⁻¹ at h1
  have h2 : Φ ^ b = Φ ^ a * Φ ^ (b - a) := by rw [← pow_add]; congr 1; omega
  have h3 : τ (Φ ^ a)⁻¹ * (τ (Φ ^ a) * τ i * τ (Φ ^ a)⁻¹) * τ (Φ ^ b) =
      τ (Φ ^ a)⁻¹ * (τ (Φ ^ b) * τ i * τ (Φ ^ b)⁻¹) * τ (Φ ^ b) := by rw [h1]
  simp only [← map_mul] at h3
  rw [h2] at h3
  change τ (Φ ^ (b - a)) * τ i = τ i * τ (Φ ^ (b - a))
  rw [← map_mul, ← map_mul]
  convert h3.symm using 2 <;> group

theorem schur {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : W →* (V →ₗ[ℂ] V)) (h : Irred ρ) (T : V →ₗ[ℂ] V) (hT : ∀ w, Commute T (ρ w)) :
    ∃ z : ℂ, T = z • (1 : V →ₗ[ℂ] V) := by
  obtain ⟨hn, h⟩ := h
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue T
  refine ⟨z, ?_⟩
  have h1 := (h (Module.End.eigenspace T z) (fun w x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have := congrArg (fun S : V →ₗ[ℂ] V => S x) (hT w)
    change T (ρ w x) = ρ w (T x) at this
    rw [this, hx, map_smul])).resolve_left hz
  ext x
  have : x ∈ Module.End.eigenspace T z := by rw [h1]; trivial
  rw [Module.End.mem_eigenspace_iff] at this
  simpa using this

/-- the twist -/
noncomputable def tw {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]
    (v : W →* Multiplicative ℤ) (ρ : W →* (V →ₗ[ℂ] V)) (z : ℂ) (hz : z ≠ 0) : W →* (V →ₗ[ℂ] V) where
  toFun w := z ^ (v w).toAdd • ρ w
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul v, map_mul ρ, toAdd_mul, zpow_add₀ hz, smul_mul_smul_comm]

end P3h

theorem OMA.solution : type_of% @OMA.S_mo_300954_c2.main := by
  intro W V _ _ _ _ v ρ hv hirr hI
  have hnt := hirr.1
  obtain ⟨Φ, hΦ⟩ := hv (Multiplicative.ofAdd 1)
  obtain ⟨m, hm, hc⟩ := P3h.power v.ker ρ Φ hI
  have hcw : ∀ w, Commute (ρ (Φ ^ m)) (ρ w) := by
    intro w
    set k := (v w).toAdd with hk
    have hi : Φ ^ (-k) * w ∈ v.ker := by
      change v (Φ ^ (-k) * w) = 1
      rw [map_mul, map_zpow, hΦ]
      apply Multiplicative.toAdd.injective
      simp [hk]
    have h1 := hc _ hi
    have h2 : Commute (ρ (Φ ^ m)) (ρ (Φ ^ k)) := by
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul]; congr 1; group
    have h3 := h2.mul_right h1
    rw [← map_mul] at h3
    have e : Φ ^ k * (Φ ^ (-k) * w) = w := by group
    rwa [e] at h3
  obtain ⟨z, hz⟩ := P3h.schur ρ hirr _ hcw
  have hdet : LinearMap.det (ρ (Φ ^ m)) = z ^ Module.finrank ℂ V := by
    rw [hz, LinearMap.det_smul]; simp
  have hz0 : z ≠ 0 := by
    rintro rfl
    have h1 : ρ (Φ ^ m) * ρ (Φ ^ m)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hz, zero_smul, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨⟨fun hfin => ?_, ?_⟩, ?_⟩
  · have : Finite (Set.range ρ) := hfin
    let R : W →* (V →ₗ[ℂ] V)ˣ := ρ.toHomUnits
    have hRf : Finite R.range := by
      have : Function.Injective (fun x : R.range => (⟨((x : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V), by
          obtain ⟨_, w, rfl⟩ := x; exact ⟨w, rfl⟩⟩ : Set.range ρ)) := by
        intro x y h
        exact Subtype.ext (Units.ext (congrArg Subtype.val h))
      exact Finite.of_injective _ this
    refine ⟨Nat.card R.range, Nat.card_pos, fun w => ?_⟩
    have h1 : (⟨R w, w, rfl⟩ : R.range) ^ Nat.card R.range = 1 := pow_card_eq_one'
    have h2 : ρ w ^ Nat.card R.range = 1 := by
      have := congrArg (fun x : R.range => ((x : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V)) h1
      simpa [R] using this
    rw [← map_pow, h2, map_one]
  · rintro ⟨k, hk, h⟩
    have h1 := h (Φ ^ m)
    rw [hdet, ← pow_mul] at h1
    have hp : 0 < Module.finrank ℂ V * k := Nat.mul_pos Module.finrank_pos hk
    refine P3h.finrange v ρ Φ hΦ hI (m * (Module.finrank ℂ V * k)) (Nat.mul_pos hm hp) ?_
    rw [pow_mul, ← map_pow, hz, smul_pow, h1, one_pow, one_smul]
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hm
    have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hy; exact hz0 hy.symm
    refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
    refine P3h.finrange v (P3h.tw v ρ y⁻¹ (inv_ne_zero hy0)) Φ hΦ ?_ m hm ?_
    · convert hI using 1
      apply Set.image_congr
      intro i hi
      have : v i = 1 := hi
      simp [P3h.tw, this]
    · change (y⁻¹ ^ (v Φ).toAdd • ρ Φ) ^ m = 1
      rw [hΦ, toAdd_ofAdd, zpow_one, smul_pow, ← map_pow, hz, smul_smul, inv_pow, hy,
        inv_mul_cancel₀ hz0, one_smul]
