import OMAStatements.S_mo_286423_c2

namespace OMA.S_mo_286423_c2.Sol6

open NumberField Polynomial

lemma cubic_rel {R : Type*} [CommRing R] (a b c d : ℤ) (w t : R)
    (h1 : w * t = -((a : R) * d)) (h2 : w * w = -((a : R) * c) + b * w - a * t) :
    w ^ 3 - b * w ^ 2 + a * c * w - a ^ 2 * d = 0 := by
  linear_combination w * h2 - (a : R) * h1

lemma table {R : Type*} [CommRing R] {a b c d : ℤ} {B : Module.Basis (Fin 3) ℤ R}
    (h : IsDeloneFaddeevBasis a b c d B) :
    B 0 = 1 ∧ B 1 * B 2 = -((a : R) * d) ∧ B 1 * B 1 = -((a : R) * c) + b * B 1 - a * B 2 ∧
      B 2 * B 2 = -((b : R) * d) + d * B 1 - c * B 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_mul] at h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

lemma no_root {p : ℕ} [Fact p.Prime] {a b c d : ℤ} (han : AnisotropicMod a b c d p) :
    ∀ r : ZMod p, r ^ 3 - b * r ^ 2 + a * c * r - a ^ 2 * d ≠ 0 := by
  intro r hr
  have h1 := han r (-(a : ZMod p))
    (by unfold binaryCubic; linear_combination (a : ZMod p) * hr)
  have ha : (a : ZMod p) = 0 := by simpa using h1.2
  have h2 := han 1 0 (by unfold binaryCubic; simp [ha])
  exact one_ne_zero h2.1

noncomputable def gpoly (p : ℕ) (a b c d : ℤ) : (ZMod p)[X] :=
  X ^ 3 - C (b : ZMod p) * X ^ 2 + C ((a : ZMod p) * c) * X - C ((a : ZMod p) ^ 2 * d)

lemma gdeg (p : ℕ) [Fact p.Prime] (a b c d : ℤ) : (gpoly p a b c d).natDegree = 3 := by
  unfold gpoly; compute_degree!

lemma gmonic (p : ℕ) [Fact p.Prime] (a b c d : ℤ) : (gpoly p a b c d).Monic := by
  unfold gpoly; monicity!

lemma norm_p {K : Type} [Field K] [NumberField K] (B : Module.Basis (Fin 3) ℤ (𝓞 K)) (p : ℕ) :
    Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 K)}) = p ^ 3 := by
  rw [Ideal.absNorm_span_singleton]
  have hn : Algebra.norm ℤ ((p : ℕ) : 𝓞 K) = (p : ℤ) ^ 3 := by
    have := Algebra.norm_algebraMap_of_basis B (p : ℤ)
    simpa using this
  rw [hn, Int.natAbs_pow, Int.natAbs_natCast]

lemma prime_norm {K : Type} [Field K] [NumberField K] {a b c d : ℤ}
    {B : Module.Basis (Fin 3) ℤ (𝓞 K)} (hB : IsDeloneFaddeevBasis a b c d B)
    {p : ℕ} (hp : p.Prime) (han : AnisotropicMod a b c d p)
    (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime) (hne : Q ≠ ⊥) :
    3 ∣ (Ideal.absNorm Q).factorization p := by
  by_cases hdvd : p ∣ Ideal.absNorm Q
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]; exact dvd_zero 3
  have : Fact p.Prime := ⟨hp⟩
  have hmax : Q.IsMaximal := hQ.isMaximal hne
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  have hN0 : Ideal.absNorm Q ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hne
  have : Finite (𝓞 K ⧸ Q) := (Ideal.absNorm_ne_zero_iff Q).1 hN0
  let : Fintype (𝓞 K ⧸ Q) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 K ⧸ Q) = Ideal.absNorm Q := by
    rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (hcard ▸ hdvd)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.ne_one hx.symm
  have hpx : (p : 𝓞 K ⧸ Q) * x = 0 := by
    have := addOrderOf_nsmul_eq_zero x
    rw [hx, nsmul_eq_mul] at this; exact this
  have hp0 : (p : 𝓞 K ⧸ Q) = 0 := (mul_eq_zero.1 hpx).resolve_right hx0
  have : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  let : Algebra (ZMod p) (𝓞 K ⧸ Q) := ZMod.algebra _ p
  have hpQ : ((p : ℕ) : 𝓞 K) ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using hp0
  have hle : Ideal.span {((p : ℕ) : 𝓞 K)} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hpQ
  have hd3 : Ideal.absNorm Q ∣ p ^ 3 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [norm_p B p] at h
  obtain ⟨n, hn3, hn⟩ := (Nat.dvd_prime_pow hp).1 hd3
  have hrel : aeval (Ideal.Quotient.mk Q (B 1)) (gpoly p a b c d) = 0 := by
    obtain ⟨-, h1, h2, -⟩ := table hB
    have h := cubic_rel a b c d (B 1) (B 2) h1 h2
    have h' := congrArg (Ideal.Quotient.mk Q) h
    simp only [map_sub, map_add, map_mul, map_pow, map_intCast, map_zero] at h'
    unfold gpoly
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_intCast]
    exact h'
  have hirr : Irreducible (gpoly p a b c d) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [gdeg]; simp
    · intro r hr
      apply no_root han r
      unfold gpoly at hr
      simpa using hr
  have hmin : gpoly p a b c d = minpoly (ZMod p) (Ideal.Quotient.mk Q (B 1)) :=
    minpoly.eq_of_irreducible_of_monic hirr hrel (gmonic p a b c d)
  have h3 : 3 ≤ Module.finrank (ZMod p) (𝓞 K ⧸ Q) := by
    have := minpoly.natDegree_le (A := ZMod p) (Ideal.Quotient.mk Q (B 1))
    rw [← hmin, gdeg] at this; exact this
  have hc : Fintype.card (𝓞 K ⧸ Q) = p ^ Module.finrank (ZMod p) (𝓞 K ⧸ Q) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rw [hcard, hn] at hc
  have hfr : n = Module.finrank (ZMod p) (𝓞 K ⧸ Q) := Nat.pow_right_injective hp.two_le hc
  have hn3' : n = 3 := by omega
  rw [hn, hn3', Nat.Prime.factorization_pow hp]; simp

lemma exists_hom {R S : Type*} [CommRing R] [CommRing S] {a b c d : ℤ}
    {B : Module.Basis (Fin 3) ℤ R} (hB : IsDeloneFaddeevBasis a b c d B) (w t : S)
    (h1 : w * t = -((a : S) * d)) (h2 : w * w = -((a : S) * c) + b * w - a * t)
    (h3 : t * t = -((b : S) * d) + d * w - c * t) : Nonempty (R →+* S) := by
  obtain ⟨t0, t1, t2, t3⟩ := hB
  let f : R →ₗ[ℤ] S := B.constr ℤ ![1, w, t]
  have f0 : f (B 0) = 1 := by simp [f]
  have f1 : f (B 1) = w := by simp [f]
  have f2 : f (B 2) = t := by simp [f]
  have fone : f 1 = 1 := by rw [← t0]; exact f0
  have fint : ∀ n : ℤ, f (n : R) = (n : S) := by
    intro n
    have : (n : R) = n • (1 : R) := by simp
    rw [this, map_zsmul, fone]; simp
  have c0 : ∀ x, f (B 0 * x) = f (B 0) * f x := by
    intro x; rw [t0, one_mul, fone, one_mul]
  have c0' : ∀ x, f (x * B 0) = f x * f (B 0) := by
    intro x; rw [t0, mul_one, fone, mul_one]
  have c12 : f (B 1 * B 2) = f (B 1) * f (B 2) := by
    rw [t1, fint, f1, f2, h1]; push_cast; ring
  have c21 : f (B 2 * B 1) = f (B 2) * f (B 1) := by rw [mul_comm, c12, mul_comm]
  have c11 : f (B 1 * B 1) = f (B 1) * f (B 1) := by
    rw [t2, map_sub, map_add, map_zsmul, map_zsmul, fint, f1, f2, h2]
    simp only [zsmul_eq_mul]; push_cast; ring
  have c22 : f (B 2 * B 2) = f (B 2) * f (B 2) := by
    rw [t3, map_sub, map_add, map_zsmul, map_zsmul, fint, f1, f2, h3]
    simp only [zsmul_eq_mul]; push_cast; ring
  have fb : ∀ i j, f (B i * B j) = f (B i) * f (B j) := by
    intro i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact c0 _
    · exact c0 _
    · exact c0 _
    · exact c0' _
    · exact c11
    · exact c12
    · exact c0' _
    · exact c21
    · exact c22
  have fmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    have hr : ∀ j, f ∘ₗ LinearMap.mulRight ℤ (B j) = LinearMap.mulRight ℤ (f (B j)) ∘ₗ f := by
      intro j; apply B.ext; intro i; simp [fb]
    have hl : f ∘ₗ LinearMap.mulLeft ℤ x = LinearMap.mulLeft ℤ (f x) ∘ₗ f := by
      apply B.ext; intro j
      have := LinearMap.congr_fun (hr j) x
      simpa using this
    have := LinearMap.congr_fun hl y
    simpa using this
  exact ⟨{ toFun := f, map_one' := fone, map_mul' := fmul, map_zero' := map_zero f,
           map_add' := map_add f }⟩

lemma exists_norm_p {K : Type} [Field K] [NumberField K] {a b c d : ℤ}
    {B : Module.Basis (Fin 3) ℤ (𝓞 K)} (hB : IsDeloneFaddeevBasis a b c d B)
    {p : ℕ} (hp : p.Prime) (hnan : ¬ AnisotropicMod a b c d p) :
    ∃ J : Ideal (𝓞 K), Ideal.absNorm J = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hex : ∃ w t : ZMod p, w * t = -((a : ZMod p) * d) ∧
      w * w = -((a : ZMod p) * c) + b * w - a * t ∧
      t * t = -((b : ZMod p) * d) + d * w - c * t := by
    unfold AnisotropicMod at hnan
    push_neg at hnan
    obtain ⟨x, y, hF, hxy⟩ := hnan
    unfold binaryCubic at hF
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun h => hxy h hy
      subst hy
      have ha : (a : ZMod p) = 0 := by
        have : (a : ZMod p) * x ^ 3 = 0 := by simpa using hF
        exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 3 hx)
      refine ⟨b, 0, ?_, ?_, ?_⟩
      · simp [ha]
      · rw [ha]; ring
      · ring
    · have hE : (a : ZMod p) * (x / y) ^ 3 + b * (x / y) ^ 2 + c * (x / y) + d = 0 := by
        have h3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
        apply mul_right_cancel₀ h3
        rw [zero_mul]
        have : (a * (x / y) ^ 3 + b * (x / y) ^ 2 + c * (x / y) + d) * y ^ 3 =
            a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3 := by
          field_simp
        rw [this]; exact hF
      refine ⟨-(a * (x / y)), -(a * (x / y) ^ 2 + b * (x / y) + c), ?_, ?_, ?_⟩
      · linear_combination (a : ZMod p) * hE
      · ring
      · linear_combination ((b : ZMod p) + a * (x / y)) * hE
  obtain ⟨w, t, h1, h2, h3⟩ := hex
  obtain ⟨φ⟩ := exists_hom hB w t h1 h2 h3
  have hs : Function.Surjective φ := ZMod.ringHom_surjective φ
  refine ⟨RingHom.ker φ, ?_⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

end OMA.S_mo_286423_c2.Sol6

open OMA.S_mo_286423_c2 OMA.S_mo_286423_c2.Sol6 NumberField

theorem OMA.solution : type_of% @OMA.S_mo_286423_c2.main := by
  intro K _ _ hK a b c d B hB m
  constructor
  · rintro ⟨I, rfl⟩ p hp han
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx =>
      rw [Ideal.isUnit_iff] at hx; subst hx; simp
    | h₃ I Q hI hQ ih =>
      have hQ0 : Q ≠ ⊥ := hQ.ne_zero
      rw [map_mul, Nat.factorization_mul (Ideal.absNorm_eq_zero_iff.not.2 hQ0)
        (Ideal.absNorm_eq_zero_iff.not.2 hI), Finsupp.add_apply]
      exact dvd_add (prime_norm hB hp han Q (Ideal.isPrime_of_prime hQ) hQ0) ih
  · intro h
    rcases eq_or_ne m 0 with rfl | hm
    · exact ⟨⊥, by simp⟩
    have key : ∀ p : ℕ, ∃ J : Ideal (𝓞 K),
        p.Prime → Ideal.absNorm J = p ^ m.factorization p := by
      intro p
      by_cases hp : p.Prime
      · by_cases han : AnisotropicMod a b c d p
        · obtain ⟨e, he⟩ := h p hp han
          refine ⟨Ideal.span {((p : ℕ) : 𝓞 K)} ^ e, fun _ => ?_⟩
          rw [map_pow, norm_p B p, he, pow_mul]
        · obtain ⟨J, hJ⟩ := exists_norm_p hB hp han
          exact ⟨J ^ m.factorization p, fun _ => by rw [map_pow, hJ]⟩
      · exact ⟨⊥, fun h => absurd h hp⟩
    choose J hJ using key
    refine ⟨∏ p ∈ m.primeFactors, J p, ?_⟩
    rw [map_prod, Finset.prod_congr rfl (fun p hp => hJ p (Nat.prime_of_mem_primeFactors hp))]
    exact (Nat.prod_primeFactors_pow_factorization hm).symm
