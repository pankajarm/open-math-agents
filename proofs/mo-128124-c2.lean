import OMAStatements.S_mo_128124_c2
open OMA.S_mo_128124_c2

variable {K : Type} [Field K] (R : Type) [CommRing R] [Algebra R K]

private lemma positive (t : K) (i : ℤ) (hi : 0 ≤ i) : t^i ∈ chart R t := by
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [zpow_natCast]
  exact (chart R t).pow_mem (Algebra.self_mem_adjoin_singleton R t) _

private lemma overlapPowers (t : K) (i : ℤ) : t^i ∈ overlap R t := by
  have h : t ∈ overlap R t := Algebra.subset_adjoin (by simp)
  have k : t⁻¹ ∈ overlap R t := Algebra.subset_adjoin (by simp)
  rcases le_total 0 i with hi | hi
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [zpow_natCast]
    exact (overlap R t).pow_mem h m
  · have e : t^i = (t⁻¹)^(-i) := by simp
    rw [e]
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hi)
    rw [hm,zpow_natCast]
    exact (overlap R t).pow_mem k m

private lemma monomial {t z : K} (ht : t ≠ 0)
    (hz : z ∈ Submonoid.closure ({t,t⁻¹} : Set K)) : ∃ i : ℤ, z = t^i := by
  induction hz using Submonoid.closure_induction with
  | mem w hw =>
    simp at hw
    rcases hw with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact ⟨i+j,(zpow_add₀ ht _ _).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_128124_c2.main := by
  intro R K _ _ _ t ht n
  have hu : chart R t ≤ overlap R t := Algebra.adjoin_mono (by simp)
  have hv : chart R t⁻¹ ≤ overlap R t := Algebra.adjoin_mono (by simp)
  let D : (chart R t × chart R t⁻¹) →ₗ[R] overlap R t :=
    { toFun := fun p => ⟨(p.1:K) - t^n * (p.2:K), (overlap R t).sub_mem (hu p.1.2)
        ((overlap R t).mul_mem (overlapPowers R t n) (hv p.2.2))⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        change (p.1:K) + q.1 - t^n * ((p.2:K) + q.2) =
          ((p.1:K) - t^n * (p.2:K)) + ((q.1:K) - t^n * (q.2:K))
        ring
      map_smul' := by
        intro r p
        apply Subtype.ext
        change r • (p.1:K) - t^n * (r • (p.2:K)) = r • ((p.1:K) - t^n * (p.2:K))
        simp only [Algebra.smul_def]
        ring }
  have red (w : K) (hw : w ∈ overlap R t) :
      ∃ p, w - (D p : K) ∈ remnant R t n := by
    change w ∈ (Algebra.adjoin R ({t,t⁻¹} : Set K)).toSubmodule at hw
    rw [Algebra.adjoin_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := monomial ht hz
      by_cases hi : 0 ≤ i
      · refine ⟨(⟨_,positive R t i hi⟩,0),?_⟩
        change t^i - (t^i - t^n*0) ∈ _
        simp
      by_cases hni : i ≤ n
      · have hpow : (t⁻¹)^(n-i) ∈ chart R t⁻¹ := positive R t⁻¹ _ (by omega)
        refine ⟨(0, -⟨_,hpow⟩),?_⟩
        change t^i - (0 - t^n * (-((t⁻¹)^(n-i)))) ∈ _
        have eq : t^n * (t⁻¹)^(n-i) = t^i := by
          rw [inv_zpow, ← zpow_neg, ← zpow_add₀ ht, show n + -(n-i) = i by omega]
        rw [mul_neg,zero_sub,neg_neg,eq,sub_self]
        exact (remnant R t n).zero_mem
      · refine ⟨0,?_⟩
        simp only [map_zero,ZeroMemClass.coe_zero,sub_zero]
        exact Submodule.subset_span ⟨i,⟨by omega,by omega⟩,rfl⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p,hp⟩ := ha
      obtain ⟨q,hq⟩ := hb
      refine ⟨p+q,?_⟩
      rw [map_add]
      change a + b - ((D p:K) + (D q:K)) ∈ _
      rw [add_sub_add_comm]
      exact (remnant R t n).add_mem hp hq
    | smul r a _ ha =>
      obtain ⟨p,hp⟩ := ha
      refine ⟨r • p,?_⟩
      rw [map_smul]
      change r • a - r • (D p:K) ∈ _
      rw [← smul_sub]
      exact (remnant R t n).smul_mem r hp
  refine ⟨D,fun _ => rfl,fun w => red w w.2,?_⟩
  intro hn w
  obtain ⟨p,hp⟩ := red w w.2
  have emp : Set.Ioo n (0:ℤ) = ∅ := by
    ext i
    simp only [Set.mem_Ioo,Set.notMem_empty,iff_false]
    omega
  simp [remnant,emp,sub_eq_zero] at hp
  exact ⟨p,hp.symm⟩
