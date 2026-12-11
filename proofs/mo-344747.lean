import OMAStatements.S_mo_344747
import Mathlib

namespace OMA.P344747
open Polynomial OMA.S_mo_344747

lemma ker_rho (p : ℕ) (u : ℤ[X]) (hu : u.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ r : ℤ[X], u = C (p : ℤ) * r := by
  have : u ∈ RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    simpa [RingHom.mem_ker] using hu
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at this
  obtain ⟨r, hr⟩ := this
  exact ⟨r, hr⟩

lemma mk_Cp (f : ℤ[X]) (p : ℕ) : AdjoinRoot.mk f (C (p : ℤ)) = (p : Order f) := by
  rw [AdjoinRoot.mk_C]; simp

lemma lift_poly (p : ℕ) (y : (ZMod p)[X]) : ∃ Y : ℤ[X], Y.map (Int.castRingHom (ZMod p)) = y :=
  Polynomial.map_surjective _ (ZMod.ringHom_surjective _) y

lemma memA (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (g h : ℤ[X]) :
    AdjoinRoot.mk f h ∈ primeAt f p g ↔
      GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) ∣
        h.map (Int.castRingHom (ZMod p)) := by
  constructor
  · intro hm
    unfold primeAt at hm
    rw [Ideal.mem_span_pair] at hm
    obtain ⟨a, b, hab⟩ := hm
    obtain ⟨a', rfl⟩ := AdjoinRoot.mk_surjective a
    obtain ⟨b', rfl⟩ := AdjoinRoot.mk_surjective b
    have h1 : AdjoinRoot.mk f (a' * C (p:ℤ) + b' * g - h) = 0 := by
      rw [map_sub, map_add, map_mul, map_mul, mk_Cp, hab, sub_self]
    rw [AdjoinRoot.mk_eq_zero] at h1
    obtain ⟨k, hk⟩ := h1
    have h2 : h = a' * C (p:ℤ) + b' * g - f * k := by linear_combination -hk
    have hp0 : (C (p:ℤ)).map (Int.castRingHom (ZMod p)) = 0 := by simp
    rw [h2, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, hp0, mul_zero, zero_add]
    exact dvd_sub (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_left (gcd_dvd_left _ _) _)
  · intro hd
    rw [gcd_dvd_iff_exists] at hd
    obtain ⟨x, y, hxy⟩ := hd
    obtain ⟨X', rfl⟩ := lift_poly p x
    obtain ⟨Y', rfl⟩ := lift_poly p y
    obtain ⟨r, hr⟩ := ker_rho p (h - f * X' - g * Y') (by
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hxy]
      ring)
    have : h = C (p:ℤ) * r + f * X' + g * Y' := by linear_combination hr
    rw [this, map_add, map_add, map_mul, map_mul, map_mul, mk_Cp, AdjoinRoot.mk_self, zero_mul,
      add_zero]
    unfold primeAt
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))


lemma maxB (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    (primeAt f p g).IsMaximal ↔
      Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
        (g.map (Int.castRingHom (ZMod p)))) := by
  set d := GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p)))
    with hd
  let mkd := Ideal.Quotient.mk (Ideal.span {d})
  have hev : ∀ u : ℤ[X], u.eval₂ (mkd.comp (C.comp (Int.castRingHom (ZMod p)))) (mkd X)
      = mkd (u.map (Int.castRingHom (ZMod p))) := by
    intro u
    rw [← Polynomial.hom_eval₂]; rfl
  have hfd : f.eval₂ (mkd.comp (C.comp (Int.castRingHom (ZMod p)))) (mkd X) = 0 := by
    rw [hev, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact gcd_dvd_left _ _
  let Φ := AdjoinRoot.lift _ _ hfd
  have hΦ : ∀ u, Φ (AdjoinRoot.mk f u) = mkd (u.map (Int.castRingHom (ZMod p))) := by
    intro u; simp only [Φ, AdjoinRoot.lift_mk]; exact hev u
  have hker : RingHom.ker Φ = primeAt f p g := by
    ext x
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [RingHom.mem_ker, hΦ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, memA]
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨Y, rfl⟩ := lift_poly p y
    exact ⟨AdjoinRoot.mk f Y, hΦ Y⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [hd, gcd_eq_zero_iff] at h0
    exact (hf.map (Int.castRingHom (ZMod p))).ne_zero h0.1
  rw [← hker, Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField_congr,
    ← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  constructor
  · intro hm
    have := hm.isPrime
    rw [Ideal.span_singleton_prime hd0] at this
    exact this.irreducible
  · intro hi
    exact PrincipalIdealRing.isMaximal_of_irreducible hi


lemma intg (f : ℤ[X]) (hf : f.Monic) : Algebra.IsIntegral ℤ (Order f) := by
  have := (AdjoinRoot.powerBasis' hf).finite
  exact Algebra.IsIntegral.of_finite ℤ _

lemma primeL (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f) (P : Ideal (Order f))
    [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧ P = primeAt f p g := by
  have := AdjoinRoot.isDomain_of_prime hirr.prime
  haveI := intg f hf
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hc := Ideal.comap_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral (R := ℤ) x)
  set I := P.comap (algebraMap ℤ (Order f)) with hI
  have hIp : I.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha' : I = Ideal.span {a} := by rw [ha]
  have ha0 : a ≠ 0 := by rintro rfl; apply hc; rw [ha']; simp
  have hpa : Prime a := (Ideal.span_singleton_prime ha0).mp (ha' ▸ hIp)
  set p := a.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.mp hpa
  haveI : Fact p.Prime := ⟨hp⟩
  have hIp' : I = Ideal.span {(p : ℤ)} := by rw [ha', Int.span_natAbs]
  have hpP : (p : Order f) ∈ P := by
    have : (p : ℤ) ∈ I := by rw [hIp']; exact Ideal.mem_span_singleton_self _
    rw [hI, Ideal.mem_comap] at this
    simpa using this
  set P' := P.comap (AdjoinRoot.mk f)
  have hsurj : Function.Surjective (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) :=
    Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  obtain ⟨gb, hgb⟩ := (IsPrincipalIdealRing.principal
    (P'.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))).principal
  have hgbm : gb ∈ P'.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [hgb]; exact Ideal.mem_span_singleton_self _
  obtain ⟨g, hgP', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hgbm
  have heq : P = primeAt f p g := by
    apply le_antisymm
    · intro x hx
      obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
      have hh : Polynomial.mapRingHom (Int.castRingHom (ZMod p)) h ∈
          P'.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) :=
        Ideal.mem_map_of_mem _ (show h ∈ P' from hx)
      rw [hgb] at hh
      change _ ∈ Ideal.span {_} at hh
      rw [Ideal.mem_span_singleton] at hh
      obtain ⟨kb, hkb⟩ := hh
      obtain ⟨k, rfl⟩ := lift_poly p kb
      obtain ⟨r, hr⟩ := ker_rho p (h - g * k) (by
        rw [Polynomial.map_sub, Polynomial.map_mul]
        rw [sub_eq_zero]; exact hkb)
      have : h = C (p:ℤ) * r + g * k := by linear_combination hr
      rw [this, map_add, map_mul, map_mul, mk_Cp]
      unfold primeAt
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · unfold primeAt
      rw [Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact hpP
      · exact hgP'
  refine ⟨p, hp, g, ?_, heq⟩
  rw [← heq]
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ)
  rw [← hI, hIp']
  exact PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible


lemma decomp (f : ℤ[X]) (hf : f.Monic) (p e : ℕ) (hp : 0 < p) (x : Order f) :
    ∃ v : Fin f.natDegree → Fin (p ^ e), ∃ y : Order f,
      x = residue f hf (p ^ e) v + (p : Order f) ^ e * y := by
  set B := (AdjoinRoot.powerBasis' hf).basis
  set N : ℤ := ((p ^ e : ℕ) : ℤ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast pow_pos hp e
  let c := fun i => B.repr x i
  refine ⟨fun i => ⟨(c i % N).toNat, ?_⟩, ∑ i, (c i / N) • B i, ?_⟩
  · have h1 := Int.emod_nonneg (c i) hN0.ne'
    have h2 := Int.emod_lt_of_pos (c i) hN0
    omega
  · unfold residue
    conv_lhs => rw [← B.sum_repr x]
    rw [Finset.mul_sum]
    show ∑ i, (B.repr x) i • B i = (∑ i : Fin (AdjoinRoot.powerBasis' hf).dim,
      (((c i % N).toNat : ℕ) : ℤ) • B i) + ∑ i, (p : Order f) ^ e * ((c i / N) • B i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 := Int.emod_nonneg (c i) hN0.ne'
    rw [Int.toNat_of_nonneg h1]
    have hpN : (p : Order f) ^ e = ((N : ℤ) : Order f) := by rw [hN]; push_cast; rfl
    rw [hpN, ← zsmul_eq_mul, smul_smul, ← add_smul, mul_comm N, Int.emod_add_ediv_mul]

open Classical in
lemma genL (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (g : ℤ[X]) (e : ℕ) (Q : Ideal (Order f))
    (hpe : (p : Order f) ^ e ∈ Q) (hge : (AdjoinRoot.mk f g) ^ e ∈ Q) :
    Q = generated f hf p g e (Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, y, rfl⟩ := decomp f hf p e hp x
    have hv : residue f hf (p ^ e) v ∈ Q := by
      have := Q.sub_mem hx (Q.mul_mem_right y hpe)
      simpa using this
    unfold generated
    apply Ideal.add_mem
    · apply Ideal.subset_span
      right
      exact ⟨v, by simp [hv], rfl⟩
    · apply Ideal.mul_mem_right
      apply Ideal.subset_span
      left; simp
  · unfold generated
    rw [Ideal.span_le]
    rintro z (hz | ⟨v, hv, rfl⟩)
    · rcases hz with rfl | rfl
      · exact hpe
      · exact hge
    · simp at hv
      exact hv


lemma radG (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (g : ℤ[X]) (hM : (primeAt f p g).IsMaximal)
    (e : ℕ) (he : 0 < e) (S : Finset (Fin f.natDegree → Fin (p ^ e)))
    (hS : ∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) :
    (generated f hf p g e S).IsPrimary ∧ (generated f hf p g e S).radical = primeAt f p g := by
  have hle : generated f hf p g e S ≤ primeAt f p g := by
    unfold generated
    rw [Ideal.span_le]
    rintro z (hz | ⟨v, hv, rfl⟩)
    · rcases hz with rfl | rfl
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) e he
      · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) e he
    · exact hS v hv
  have hrad : (generated f hf p g e S).radical = primeAt f p g := by
    apply le_antisymm
    · exact (Ideal.radical_mono hle).trans_eq hM.isPrime.radical
    · conv_lhs => unfold primeAt
      rw [Ideal.span_le]
      rintro z hz
      rcases hz with rfl | rfl
      · exact ⟨e, Ideal.subset_span (Or.inl (by simp))⟩
      · exact ⟨e, Ideal.subset_span (Or.inl (by simp))⟩
  refine ⟨Ideal.isPrimary_of_isMaximal_radical (hrad ▸ hM), hrad⟩

lemma finL (f : ℤ[X]) (hf : f.Monic) (p e : ℕ) (hp : 0 < p) (Q : Ideal (Order f))
    (hpe : (p : Order f) ^ e ∈ Q) : Finite (Order f ⧸ Q) := by
  apply Finite.of_surjective (fun v : Fin f.natDegree → Fin (p ^ e) =>
    Ideal.Quotient.mk Q (residue f hf (p ^ e) v))
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨v, y, rfl⟩ := decomp f hf p e hp x
  refine ⟨v, ?_⟩
  have h0 : Ideal.Quotient.mk Q ((p : Order f) ^ e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpe
  simp only [map_add, map_mul, h0, zero_mul, add_zero]

lemma nilL {R : Type*} [CommRing R] (Q : Ideal R) [Finite (R ⧸ Q)] (x : R) (k : ℕ)
    (hk : x ^ k ∈ Q) : x ^ (Nat.card (R ⧸ Q)) ∈ Q := by
  classical
  haveI := Fintype.ofFinite (R ⧸ Q)
  set y := Ideal.Quotient.mk Q x
  have hyk : y ^ k = 0 := by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hk
  suffices y ^ Nat.card (R ⧸ Q) = 0 by
    rw [← map_pow] at this; exact Ideal.Quotient.eq_zero_iff_mem.mp this
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.card (R ⧸ Q) + 1) => y ^ (i : ℕ)) (by simp [Nat.card_eq_fintype_card])
  have key : ∀ a b : ℕ, a < b → b ≤ Nat.card (R ⧸ Q) → y ^ a = y ^ b → y ^ a = 0 := by
    intro a b hab _ he
    have hrep : ∀ m : ℕ, y ^ a = y ^ a * y ^ ((b - a) * m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [mul_add, mul_one, pow_add, ← mul_assoc, ← ih, ← pow_add,
          show a + (b - a) = b by omega, ← he]
    rw [hrep k, mul_comm (b - a) k, pow_mul, hyk, zero_pow (by omega), mul_zero]
  have hle : ∀ a : ℕ, a ≤ Nat.card (R ⧸ Q) → y ^ a = 0 → y ^ Nat.card (R ⧸ Q) = 0 := by
    intro a ha h0
    rw [show Nat.card (R ⧸ Q) = a + (Nat.card (R ⧸ Q) - a) by omega, pow_add, h0, zero_mul]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hle _ (by omega) (key _ _ h (by omega) heq)
  · exact hle _ (by omega) (key _ _ h (by omega) heq.symm)

lemma c3 {R : Type*} [CommRing R] [IsDomain R] (Q : Ideal R) (a : R) (hQ : Q.IsPrimary)
    (hr : Q.radical = Ideal.span {a}) : ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a}) ^ n := by
  classical
  have hQr : Q ≤ Ideal.span {a} := hr ▸ Ideal.le_radical
  by_cases ha : a = 0
  · subst ha
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one]
    exact le_antisymm hQr (by simp)
  have hamem : a ∈ Q.radical := by rw [hr]; exact Ideal.mem_span_singleton_self a
  obtain ⟨m, hm⟩ := hamem
  have hex : ∃ k, ¬ Q ≤ Ideal.span {a ^ (k + 1)} := by
    refine ⟨m, fun h => ?_⟩
    have := h hm
    rw [Ideal.mem_span_singleton, pow_succ] at this
    obtain ⟨c, hc⟩ := this
    have hu : a * c = 1 := by
      have : a ^ m * 1 = a ^ m * (a * c) := by linear_combination hc
      exact (mul_left_cancel₀ (pow_ne_zero m ha) this).symm
    apply (Ideal.isPrimary_iff.mp hQ).1
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : R) ∈ Q.radical := by
      rw [hr, ← hu]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)
    obtain ⟨n, hn⟩ := h1
    simpa using hn
  set k := Nat.find hex with hk
  have hk1 : ¬ Q ≤ Ideal.span {a ^ (k + 1)} := Nat.find_spec hex
  have hk2 : Q ≤ Ideal.span {a ^ k} := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso; apply hk1; rw [h0, zero_add, pow_one]; exact hQr
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [not_not, show k - 1 + 1 = k by omega] at this
      exact this
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exfalso; apply hk1; rw [h0, zero_add, pow_one]; exact hQr
    · exact hpos
  obtain ⟨q, hqQ, hq⟩ := Set.not_subset.mp hk1
  obtain ⟨j, hj⟩ := Ideal.mem_span_singleton.mp (hk2 hqQ)
  have hjn : j ∉ Q.radical := by
    rw [hr, Ideal.mem_span_singleton]
    rintro ⟨c, rfl⟩
    apply hq
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, hj]
    exact ⟨c, by ring⟩
  have hak : a ^ k ∈ Q := by
    rcases (Ideal.isPrimary_iff.mp hQ).2 (hj ▸ hqQ) with h | h
    · exact h
    · exact absurd h hjn
  refine ⟨k, hkpos, ?_⟩
  rw [Ideal.span_singleton_pow]
  exact le_antisymm hk2 ((Ideal.span_singleton_le_iff_mem _).mpr hak)

end OMA.P344747

open Polynomial OMA.S_mo_344747 OMA.P344747 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_344747.main := by
  intro f hf hirr
  have := AdjoinRoot.isDomain_of_prime hirr.prime
  have radmem : ∀ p : ℕ, ∀ g : ℤ[X], ∀ Q : Ideal (Order f), Q.radical = primeAt f p g →
      (∃ k1, (p : Order f) ^ k1 ∈ Q) ∧ (∃ k2, (AdjoinRoot.mk f g) ^ k2 ∈ Q) := by
    intro p g Q hr
    have hpr : (p : Order f) ∈ Q.radical := hr ▸ Ideal.subset_span (by simp)
    have hgr : AdjoinRoot.mk f g ∈ Q.radical := hr ▸ Ideal.subset_span (by simp)
    exact ⟨hpr, hgr⟩
  have keyQ : ∀ p : ℕ, p.Prime → ∀ g : ℤ[X], (primeAt f p g).IsMaximal →
      ∀ Q : Ideal (Order f), Q.IsPrimary → Q.radical = primeAt f p g →
      ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p ^ e)),
        (∀ v ∈ S, residue f hf (p ^ e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S := by
    intro p hp g hM Q hQ hr
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := radmem p g Q hr
    have hpe : (p : Order f) ^ (k1 + k2 + 1) ∈ Q := Q.pow_mem_of_pow_mem hk1 (by omega)
    have hge : (AdjoinRoot.mk f g) ^ (k1 + k2 + 1) ∈ Q := Q.pow_mem_of_pow_mem hk2 (by omega)
    refine ⟨k1 + k2 + 1, by omega, _, ?_, genL f hf p hp.pos g _ Q hpe hge⟩
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [← hr]; exact Ideal.le_radical hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    constructor
    · intro hQ
      by_cases hb : Q = ⊥
      · left; exact hb
      right
      haveI hP := Ideal.isPrime_radical hQ
      have hrad0 : Q.radical ≠ ⊥ := fun h => hb (le_bot_iff.mp (h ▸ Ideal.le_radical))
      obtain ⟨p, hp, g, hM, hPe⟩ := primeL f hf hirr Q.radical hrad0
      exact ⟨p, hp, g, hM, keyQ p hp g hM Q hQ hPe⟩
    · rintro (rfl | ⟨p, hp, g, hM, e, he, S, hS, rfl⟩)
      · exact Ideal.isPrime_bot.isPrimary
      · exact (radG f hf p g hM e he S hS).1
  · intro p hp g hM Q
    constructor
    · rintro ⟨hQ, hr⟩; exact keyQ p hp g hM Q hQ hr
    · rintro ⟨e, he, S, hS, rfl⟩; exact radG f hf p g hM e he S hS
  · intro Q a hQ hr
    exact c3 Q a hQ hr
  · intro p _ g
    exact ⟨maxB f hf p g, fun h => memA f p g h⟩
  · intro p hp g hM Q hQ hr
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := radmem p g Q hr
    haveI : Finite (Order f ⧸ Q) := finL f hf p k1 hp.pos Q hk1
    have hne : Nonempty (Order f ⧸ Q) := ⟨0⟩
    show 0 < Nat.card (Order f ⧸ Q) ∧ ∃ S : Finset (Fin f.natDegree → Fin (p ^ Nat.card (Order f ⧸ Q))),
      (∀ v, v ∈ S ↔ residue f hf (p ^ Nat.card (Order f ⧸ Q)) v ∈ Q) ∧
        Q = generated f hf p g (Nat.card (Order f ⧸ Q)) S
    refine ⟨Nat.card_pos, _, fun v => by simp,
      genL f hf p hp.pos g _ Q (nilL Q _ k1 hk1) (nilL Q _ k2 hk2)⟩

