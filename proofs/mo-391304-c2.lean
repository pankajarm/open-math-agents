import OMAStatements.S_mo_391304_c2
import Mathlib

namespace TiltPt
open OMA.S_mo_391304_c2

section gen
variable {F E : Type} [Field F] [Field E] [Algebra F E] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP E p]

/-- if every element of `M` is a `p`-power root from the base, scalars restrict isomorphically -/
lemma galois_iso [IsAlgClosed E] [Algebra.IsAlgebraic F E] (M : IntermediateField F E) [PerfectField M]
    (h : ∀ x ∈ M, ∃ n : ℕ, ∃ y : F, x ^ p ^ n = algebraMap F E y) :
    ∃ e : (E ≃ₐ[M] E) ≃ₜ* (E ≃ₐ[F] E), ∀ σ x, e σ x = σ x := by
  have : Algebra.IsAlgebraic M E := Algebra.IsAlgebraic.tower_top (K := F) M
  have : IsAlgClosure M E := ⟨inferInstance, inferInstance⟩
  have : Normal M E := IsAlgClosure.normal M E
  have : IsGalois M E := IsGalois.mk
  have : ExpChar E p := ExpChar.prime Fact.out
  let φ : (E ≃ₐ[M] E) →* (E ≃ₐ[F] E) :=
    { toFun := fun σ => σ.restrictScalars F, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have fixM : ∀ (σ : E ≃ₐ[F] E), ∀ x ∈ M, σ x = x := by
    intro σ x hx
    obtain ⟨n, y, hy⟩ := h x hx
    apply iterateFrobenius_inj E p n
    simp only [iterateFrobenius_def]
    rw [← map_pow, hy, AlgEquiv.commutes]
  have hbij : Function.Bijective φ := by
    constructor
    · intro σ τ hst
      ext x
      exact DFunLike.congr_fun hst x
    · intro σ
      refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun x => fixM σ x x.2), ?_⟩
      ext x; rfl
  have hcont : Continuous φ := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    intro s hs
    rw [krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨L, hL, hLs⟩ := hs
    let b := Module.finBasis F L
    have ho : IsOpen (⋂ i, (MulAction.stabilizer (E ≃ₐ[M] E) ((b i : L) : E) : Set (E ≃ₐ[M] E))) :=
      isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _ 
    refine Filter.mem_map.mpr (Filter.mem_of_superset (ho.mem_nhds ?_) ?_)
    · simp
    · intro σ hσ
      apply hLs
      simp only [Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hσ
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have : ((φ σ).toLinearMap ∘ₗ L.val.toLinearMap) = L.val.toLinearMap :=
        b.ext fun i => hσ i
      exact LinearMap.congr_fun this ⟨x, hx⟩
  let e0 : (E ≃ₐ[M] E) ≃* (E ≃ₐ[F] E) := MulEquiv.ofBijective φ hbij
  let h0 : (E ≃ₐ[M] E) ≃ₜ (E ≃ₐ[F] E) :=
    Continuous.homeoOfEquivCompactToT2 (f := e0.toEquiv) hcont
  exact ⟨{ e0 with continuous_toFun := h0.continuous, continuous_invFun := h0.symm.continuous },
    fun σ x => rfl⟩
end gen

variable (p : ℕ) [Fact p.Prime]

lemma ps_split (f : PowerSeries (ZMod p)) :
    ∃ h : ℕ → PowerSeries (ZMod p), f = ∑ r ∈ Finset.range p, PowerSeries.X ^ r * h r ^ p := by
  have hp : p.Prime := Fact.out
  refine ⟨fun r => PowerSeries.mk fun k => PowerSeries.coeff (r + p * k) f, ?_⟩
  have hfr : ∀ g : PowerSeries (ZMod p), g ^ p = PowerSeries.expand p hp.ne_zero g := by
    intro g
    have := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p) p hp.ne_zero (f := g)
    rw [ZMod.frobenius_zmod] at this
    have h2 : MvPowerSeries.map (RingHom.id (ZMod p)) (MvPowerSeries.expand p hp.ne_zero g)
      = MvPowerSeries.expand p hp.ne_zero g := by simp
    rw [h2] at this
    exact this.symm
  ext n
  simp only [map_sum, hfr, PowerSeries.coeff_X_pow_mul']
  rw [Finset.sum_eq_single (n % p)]
  · rw [if_pos (Nat.mod_le _ _)]
    have : n - n % p = p * (n / p) := by have := Nat.mod_add_div n p; omega
    rw [this, PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, Nat.mod_add_div]
  · intro r hr hne
    split_ifs with hle
    · apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨c, hc⟩
      apply hne
      have : n = r + p * c := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)) h

lemma ls_split (f : K p) :
    ∃ h : ℕ → K p, f = ∑ r ∈ Finset.range p, t p ^ r * h r ^ p := by
  have hp : p.Prime := Fact.out
  have ht0 : t p ≠ 0 := by unfold t; simp
  have hX : ((PowerSeries.X : PowerSeries (ZMod p)) : K p) = t p := PowerSeries.coe_X
  obtain ⟨⟨g, ⟨_, N, rfl⟩⟩, hg⟩ := IsLocalization.surj
    (M := Submonoid.powers (PowerSeries.X : PowerSeries (ZMod p))) f
  have hg' : f * t p ^ N = (g : K p) := by
    rw [← hX]; simpa using hg
  obtain ⟨h, hh⟩ := ps_split p (PowerSeries.X ^ ((p-1) * N) * g)
  refine ⟨fun r => (h r : K p) / t p ^ N, ?_⟩
  have h1 : f * (t p ^ N) ^ p = ∑ r ∈ Finset.range p, t p ^ r * (h r : K p) ^ p := by
    have h2 := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod p)) hh
    simp only [map_mul, map_sum, map_pow] at h2
    rw [hX] at h2
    rw [← h2, ← hg']
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h3 : (t p ^ N) ^ p ≠ 0 := by positivity
  rw [eq_comm, ← mul_left_inj' h3, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [div_pow]; field_simp

lemma charK : CharP (K p) p := by
  exact charP_of_injective_algebraMap (algebraMap (ZMod p) (K p)).injective p

lemma root_mem [CharP (Kbar p) p] (n : ℕ) : ∀ (x : Kbar p) (f : K p),
    x ^ p ^ n = algebraMap (K p) (Kbar p) f → x ∈ P p := by
  have hp : p.Prime := Fact.out
  have : ExpChar (Kbar p) p := ExpChar.prime hp
  induction n with
  | zero => intro x f h; rw [pow_zero, pow_one] at h; rw [h]; exact (P p).algebraMap_mem f
  | succ n ih =>
    intro x f hx
    obtain ⟨h, hh⟩ := ls_split p f
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (K p) (Kbar p) (t p))
      (pow_pos hp.pos (n+1))
    choose y hy using fun r => IsAlgClosed.exists_pow_nat_eq (algebraMap (K p) (Kbar p) (h r))
      (pow_pos hp.pos n)
    have hx2 : x = ∑ r ∈ Finset.range p, v ^ r * y r := by
      apply iterateFrobenius_inj (Kbar p) p (n+1)
      rw [map_sum]
      simp only [iterateFrobenius_def, mul_pow]
      rw [hx, hh, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, map_pow, ← hv, ← hy r, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_succ]
      ring
    rw [hx2]
    have hvm : v ∈ P p := IntermediateField.subset_adjoin _ _ ⟨n+1, hv⟩
    exact sum_mem fun r _ => mul_mem (pow_mem hvm r) (ih _ _ (hy r))

lemma P_eq [CharP (Kbar p) p] [CharP (K p) p] : P p = perfectClosure (K p) (Kbar p) := by
  have : ExpChar (K p) p := ExpChar.prime Fact.out
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x ⟨n, hn⟩
    exact (mem_perfectClosure_iff_pow_mem p).mpr ⟨n, ⟨_, hn.symm⟩⟩
  · intro x hx
    obtain ⟨n, ⟨f, hf⟩⟩ := (mem_perfectClosure_iff_pow_mem p).mp hx
    exact root_mem p n x f hf.symm

end TiltPt

open TiltPt in
theorem OMA.solution : type_of% @OMA.S_mo_391304_c2.main := by
  intro p _
  have := charK p
  have : CharP (OMA.S_mo_391304_c2.Kbar p) p :=
    charP_of_injective_algebraMap (algebraMap (OMA.S_mo_391304_c2.K p) _).injective p
  have : ExpChar (OMA.S_mo_391304_c2.K p) p := ExpChar.prime Fact.out
  have hP : PerfectField (OMA.S_mo_391304_c2.P p) := by rw [P_eq p]; infer_instance
  refine ⟨hP, galois_iso p _ fun x hx => ?_⟩
  rw [P_eq p] at hx
  obtain ⟨n, ⟨f, hf⟩⟩ := (mem_perfectClosure_iff_pow_mem p).mp hx
  exact ⟨n, f, hf.symm⟩
