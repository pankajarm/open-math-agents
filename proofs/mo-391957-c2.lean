import OMAStatements.S_mo_391957_c2
import Mathlib

namespace P5_391957

open OMA.S_mo_391957_c2
open Polynomial

variable {k : Type} [Field k]

theorem par_of (p : k[X]) : param k (AdjoinRoot.of _ p) = expand k 2 p := by
  simp [param]
theorem par_root : param k (AdjoinRoot.root _) = X ^ 3 := by
  simp [param]

theorem nf (z : Cusp k) : ∃ p q : k[X], z = AdjoinRoot.of _ p + AdjoinRoot.of _ q * AdjoinRoot.root _ := by
  have hm : (cuspEq k).Monic := monic_X_pow_sub_C _ two_ne_zero
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    have hd : (f %ₘ cuspEq k).natDegree ≤ 1 := by
      have h1 : (cuspEq k).natDegree = 2 := natDegree_X_pow_sub_C
      have := natDegree_modByMonic_lt f hm (fun h => by rw [h] at h1; simp at h1)
      omega
    obtain ⟨a, b, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
    refine ⟨b, a, ?_⟩
    have h2 := modByMonic_add_div f (cuspEq k)
    conv_lhs => rw [← h2, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, h]
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]

theorem inj : Function.Injective (param k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, q, rfl⟩ := nf z
  rw [map_add, map_mul, par_of, par_of, par_root] at hz
  have c1 : ∀ n, p.coeff n = 0 := fun n => by
    have := congrArg (fun f => f.coeff (2 * n)) hz
    simp only [coeff_add, coeff_mul_X_pow', coeff_expand two_pos, coeff_zero] at this
    rw [if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos] at this
    split_ifs at this with h1 h2
    · omega
    · simpa using this
    · simpa using this
  have hp : p = 0 := ext fun n => by simpa using c1 n
  have hq : expand k 2 q = 0 := by
    rw [hp, map_zero, zero_add] at hz
    exact (mul_eq_zero.1 hz).resolve_right (pow_ne_zero _ X_ne_zero)
  have hq' : q = 0 := by rwa [expand_eq_zero two_pos] at hq
  rw [hp, hq']; simp

theorem integ : (param k).toRingHom.IsIntegral := by
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add _ hq
  | monomial n a =>
    have hX : (param k).toRingHom.IsIntegralElem (X : k[X]) := by
      refine ⟨X ^ 2 - C (AdjoinRoot.of _ X), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      have : (param k).toRingHom (AdjoinRoot.of _ X) = X ^ 2 := by
        change param k _ = _; rw [par_of]; simp
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, this, sub_self]
    have hC : (param k).toRingHom.IsIntegralElem (C a : k[X]) := by
      have : (param k).toRingHom (AdjoinRoot.of _ (C a)) = C a := by
        change param k _ = _; rw [par_of]; simp
      rw [← this]; exact RingHom.isIntegralElem_map _
    rw [← C_mul_X_pow_eq_monomial]
    refine hC.mul _ ?_
    induction n with
    | zero => simpa using RingHom.isIntegralElem_one _
    | succ n ih => rw [pow_succ]; exact ih.mul _ hX

theorem im (f : k[X]) : (∃ z, param k z = X ^ 2 * f) ∧ ∃ z, param k z = X ^ 3 * f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hp
    obtain ⟨⟨c, hc⟩, d, hd⟩ := hq
    exact ⟨⟨a + c, by rw [map_add, ha, hc]; ring⟩, b + d, by rw [map_add, hb, hd]; ring⟩
  | monomial n a =>
    have key : ∀ m, 2 ≤ m → ∃ z, param k z = C a * X ^ m := fun m hm => by
      rcases Nat.even_or_odd' m with ⟨r, h | h⟩
      · refine ⟨AdjoinRoot.of _ (C a * X ^ r), ?_⟩
        rw [par_of, h]; simp [← pow_mul]
      · obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        refine ⟨AdjoinRoot.of _ (C a * X ^ r) * AdjoinRoot.root _, ?_⟩
        rw [map_mul, par_of, par_root, h]; simp [← pow_mul]; ring
    rw [← C_mul_X_pow_eq_monomial]
    obtain ⟨z, hz⟩ := key (n + 2) (by omega)
    obtain ⟨y, hy⟩ := key (n + 3) (by omega)
    exact ⟨⟨z, by rw [hz]; ring⟩, y, by rw [hy]; ring⟩

theorem specinj : Function.Injective (PrimeSpectrum.comap (param k).toRingHom) := by
  have mem : ∀ P Q : PrimeSpectrum k[X],
      PrimeSpectrum.comap (param k).toRingHom P = PrimeSpectrum.comap (param k).toRingHom Q →
      P.asIdeal ≤ Q.asIdeal := by
    intro P Q h f hf
    have tr : ∀ z, param k z ∈ P.asIdeal ↔ param k z ∈ Q.asIdeal := fun z => by
      have := congrArg (fun R => z ∈ R.asIdeal) h
      simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using this
    obtain ⟨⟨z, hz⟩, -⟩ := im f
    have h1 : X ^ 2 * f ∈ Q.asIdeal := by
      rw [← hz, ← tr, hz]; exact Ideal.mul_mem_left _ _ hf
    rcases Q.isPrime.mem_or_mem h1 with h2 | h2
    · have hX : (X : k[X]) ∈ Q.asIdeal := Q.isPrime.mem_of_pow_mem _ h2
      have hXP : (X : k[X]) ∈ P.asIdeal := by
        have e : param k (AdjoinRoot.of _ X) = X ^ 2 := by rw [par_of]; simp
        have := (tr (AdjoinRoot.of _ X)).2 (by rw [e]; exact h2)
        rw [e] at this
        exact P.isPrime.mem_of_pow_mem _ this
      have c : f = X * f.divX + C (f.coeff 0) := (X_mul_divX_add f).symm
      have h0 : C (f.coeff 0) ∈ P.asIdeal := by
        have : C (f.coeff 0) = f - X * f.divX := by nth_rewrite 2 [c]; ring
        rw [this]; exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hXP)
      have h00 : f.coeff 0 = 0 := by
        by_contra hne
        exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 (isUnit_C.2 (isUnit_iff_ne_zero.2 hne)))
      rw [c, h00, C_0, add_zero]
      exact Ideal.mul_mem_right _ _ hX
    · exact h2
  intro P Q h
  exact PrimeSpectrum.ext (le_antisymm (mem P Q h) (mem Q P h.symm))

theorem notSmooth : ¬ Algebra.FormallySmooth k (Cusp k) := by
  intro hs
  let I4 : Ideal k[X] := Ideal.span {X ^ 4}
  let I3 : Ideal k[X] := Ideal.span {X ^ 3}
  have hle : I4 ≤ I3 := by
    rw [Ideal.span_singleton_le_span_singleton]; exact pow_dvd_pow _ (by norm_num)
  let g : (k[X] ⧸ I4) →ₐ[k] (k[X] ⧸ I3) := Ideal.Quotient.factorₐ k hle
  have hgm : ∀ f, g (Ideal.Quotient.mk I4 f) = Ideal.Quotient.mk I3 f := fun f => rfl
  have hg : Function.Surjective g := fun y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I4 f, rfl⟩
  have hn : IsNilpotent (RingHom.ker (g : (k[X] ⧸ I4) →+* (k[X] ⧸ I3))) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff, sq (RingHom.ker (g : (k[X] ⧸ I4) →+* (k[X] ⧸ I3))), Ideal.mul_le]
    intro a ha b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : X ^ 3 ∣ a := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    have hb' : X ^ 3 ∣ b := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hb)
    rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact (pow_dvd_pow X (by norm_num : 4 ≤ 3 + 3)).trans (by rw [pow_add]; exact mul_dvd_mul ha' hb')
  let φ : Cusp k →ₐ[k] (k[X] ⧸ I3) :=
    AdjoinRoot.liftAlgHom (cuspEq k) (Ideal.Quotient.mkₐ k I3) 0 (by
      simp only [cuspEq, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      have : Ideal.Quotient.mk I3 (X ^ 3) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      change 0 ^ 2 - Ideal.Quotient.mk I3 (X ^ 3) = 0
      rw [this]; simp)
  let ψ := Algebra.FormallySmooth.liftOfSurjective φ g hg hn
  have hψ : ∀ x, g (ψ x) = φ x := Algebra.FormallySmooth.liftOfSurjective_apply φ g hg hn
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (ψ (AdjoinRoot.of _ X))
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective (ψ (AdjoinRoot.root _))
  have rel : (AdjoinRoot.root (cuspEq k)) ^ 2 = (AdjoinRoot.of _ X) ^ 3 := by
    have h : AdjoinRoot.mk (cuspEq k) (X ^ 2 - C (X ^ 3)) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_pow] at h
    exact sub_eq_zero.1 h
  have r1 : X ^ 4 ∣ Q ^ 2 - P ^ 3 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow]
    change (Ideal.Quotient.mk I4 Q) ^ 2 - (Ideal.Quotient.mk I4 P) ^ 3 = 0
    rw [hP, hQ, ← map_pow, ← map_pow, rel, sub_self]
  have r2 : X ^ 3 ∣ P - X := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change (Ideal.Quotient.mk I3 P) - (Ideal.Quotient.mk I3 X) = 0
    rw [← hgm, hP, hψ]
    simp [φ]
  have r3 : X ^ 3 ∣ Q := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mk I3 Q) = 0
    rw [← hgm, hQ, hψ]
    simp [φ]
  obtain ⟨r, hr⟩ := r2
  obtain ⟨s, rfl⟩ := r3
  obtain ⟨u, hu⟩ := r1
  have hP' : P = X + X ^ 3 * r := by rw [← hr]; ring
  rw [hP'] at hu
  have h3 : X ^ 3 * (X ^ 3 * s ^ 2 - (1 + X ^ 2 * r) ^ 3) = X ^ 3 * (X * u) := by
    linear_combination hu
  have h4 := mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) h3
  have := congrArg (eval 0) h4
  simp at this

theorem final : ∀ (k : Type) [Field k],
    Function.Injective (param k) ∧ (param k).toRingHom.IsIntegral ∧
    IsHomeomorph (PrimeSpectrum.comap (param k).toRingHom) ∧
    Algebra.Smooth k k[X] ∧ ¬ Algebra.Smooth k (Cusp k) := by
  intro k _
  refine ⟨inj, integ, ?_, ⟨inferInstance, inferInstance⟩, fun h => notSmooth h.formallySmooth⟩
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨PrimeSpectrum.continuous_comap _, PrimeSpectrum.isClosedMap_comap_of_isIntegral _ integ, specinj, ?_⟩
  exact integ.comap_surjective inj

end P5_391957

theorem OMA.solution : type_of% @OMA.S_mo_391957_c2.main := P5_391957.final
