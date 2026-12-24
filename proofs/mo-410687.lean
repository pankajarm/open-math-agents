import OMAStatements.S_mo_410687
import Mathlib

namespace OMA_H_S
open OMA.S_mo_410687 Polynomial

lemma aug_single (n : ℕ) [NeZero n] (a : ZMod n) (b : ℤ) : cycAug n (AddMonoidAlgebra.single a b) = b := by
  change ∑ i, (AddMonoidAlgebra.single a b).coeff i = b
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma decomp (n : ℕ) [NeZero n] (p : AddMonoidAlgebra ℤ (ZMod n)) :
    p = ∑ i, AddMonoidAlgebra.single i (p.coeff i) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext j
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]

lemma part1 (n : ℕ) [NeZero n] : (Function.Surjective (cycAug n) ∧ cycAug n (cycT n - 1) = 0 ∧ (cycT n - 1) * cycN n = 0 ∧ cycN n * (cycT n - 1) = 0 ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), cycAug n p = 0 ↔ ∃ q, (cycT n - 1) * q = p) ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), cycN n * p = 0 ↔ ∃ q, (cycT n - 1) * q = p) ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), (cycT n - 1) * p = 0 ↔ ∃ q, cycN n * q = p)) := by
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have haT : cycAug n (cycT n - 1) = 0 := by
    rw [map_sub, map_one, cycT, aug_single, sub_self]
  have hsN : ∀ a : ZMod n, AddMonoidAlgebra.single a (1:ℤ) * cycN n = cycN n := by
    intro a
    unfold cycN
    rw [Finset.mul_sum]
    simp only [AddMonoidAlgebra.single_mul_single, mul_one]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have hTN : (cycT n - 1) * cycN n = 0 := by
    rw [sub_mul, one_mul, cycT, hsN, sub_self]
  have hNT : cycN n * (cycT n - 1) = 0 := by rw [mul_comm, hTN]
  have haN : cycAug n (cycN n) = n := by
    unfold cycN
    rw [map_sum]
    simp [aug_single]
  have hpow : ∀ a : ZMod n, AddMonoidAlgebra.single a (1:ℤ) = cycT n ^ a.val := by
    intro a
    rw [cycT, AddMonoidAlgebra.single_pow]
    simp
  have hker : ∀ p : AddMonoidAlgebra ℤ (ZMod n), cycAug n p = 0 ↔ ∃ q, (cycT n - 1) * q = p := by
    intro p
    constructor
    · intro h
      refine ⟨∑ i : ZMod n, p.coeff i • ∑ k ∈ Finset.range i.val, cycT n ^ k, ?_⟩
      rw [Finset.mul_sum]
      have : ∀ i : ZMod n, (cycT n - 1) * (p.coeff i • ∑ k ∈ Finset.range i.val, cycT n ^ k)
          = AddMonoidAlgebra.single i (p.coeff i) - p.coeff i • 1 := by
        intro i
        rw [mul_smul_comm, mul_geom_sum, ← hpow, smul_sub, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      simp only [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← decomp n p]
      change p - cycAug n p • (1 : AddMonoidAlgebra ℤ (ZMod n)) = p
      rw [h, zero_smul, sub_zero]
    · rintro ⟨q, rfl⟩
      rw [map_mul, haT, zero_mul]
  have hNp : ∀ p, cycN n * p = cycAug n p • cycN n := by
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [mul_add, hf, hg, map_add, add_smul]
    | single a b =>
      have : AddMonoidAlgebra.single a b = b • AddMonoidAlgebra.single a (1:ℤ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [aug_single, this, mul_smul_comm, mul_comm, hsN]
  refine ⟨fun z => ⟨AddMonoidAlgebra.single 0 z, aug_single n 0 z⟩, haT, hTN, hNT, hker, ?_, ?_⟩
  · intro p
    rw [← hker]
    constructor
    · intro h
      have := congrArg (cycAug n) h
      rw [map_mul, haN, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hn
    · intro h
      rw [hNp, h, zero_smul]
  · intro p
    constructor
    · intro h
      have h1 : cycT n * p = p := by
        rwa [sub_mul, one_mul, sub_eq_zero] at h
      have h2 : ∀ k : ℕ, cycT n ^ k * p = p := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, h1, ih]
      have h3 : cycN n * p = (n:ℤ) • p := by
        unfold cycN
        rw [Finset.sum_mul]
        simp only [hpow, h2]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, natCast_zsmul]
      have h4 : ∀ i, (cycN n).coeff i = 1 := by
        classical
        intro i
        simp [cycN, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
      have h5 : ∀ i, (n:ℤ) * p.coeff i = cycAug n p := by
        intro i
        have := congrArg (fun x : AddMonoidAlgebra ℤ (ZMod n) => x.coeff i) (h3.symm.trans (hNp p))
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, h4, mul_one] at this
        exact this
      have h6 : ∀ i, p.coeff i = p.coeff 0 := fun i =>
        mul_left_cancel₀ hn ((h5 i).trans (h5 0).symm)
      refine ⟨AddMonoidAlgebra.single 0 (p.coeff 0), ?_⟩
      conv_rhs => rw [decomp n p]
      unfold cycN
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, add_zero, one_mul, h6 i]
    · rintro ⟨q, rfl⟩
      rw [← mul_assoc, hTN, zero_mul]

lemma absQ (n : ℕ) [NeZero n] (Q : Type) [CommRing Q] (mk : Polynomial ℤ →+* Q) (hsur : Function.Surjective mk)
    (h0 : ∀ x, mk x = 0 ↔ x ∈ Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}) :
    ∃ (e : Q ≃+ ℤ × (ℕ →₀ ZMod n)), e (mk 1) = (1, 0) ∧ (∀ j : ℕ, e (mk (Polynomial.X ^ (j + 1))) = (0, Finsupp.single j 1)) ∧ (∀ j : ℕ, addOrderOf (mk (Polynomial.X ^ (j + 1))) = n) := by
  let f : ℕ → ℤ →ₗ[ℤ] ℤ × (ℕ →₀ ZMod n) := fun k =>
    Nat.casesOn k (LinearMap.inl ℤ ℤ (ℕ →₀ ZMod n)) (fun j =>
      (LinearMap.inr ℤ ℤ (ℕ →₀ ZMod n)) ∘ₗ (Finsupp.lsingle j) ∘ₗ (Int.castAddHom (ZMod n)).toIntLinearMap)
  obtain ⟨φ, hφ⟩ : ∃ φ : Polynomial ℤ →ₗ[ℤ] ℤ × (ℕ →₀ ZMod n), ∀ k a, φ (monomial k a) = f k a := by
    refine ⟨Polynomial.lsum f, fun k a => ?_⟩
    rw [Polynomial.lsum_apply]
    exact Polynomial.sum_monomial_index a _ (map_zero _)
  have hI : ∀ x ∈ Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}, φ x = 0 := by
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_mul, map_add, hp (Ideal.mem_span_singleton'.2 ⟨p, rfl⟩), hq (Ideal.mem_span_singleton'.2 ⟨q, rfl⟩), add_zero]
    | monomial k a =>
      rw [C_mul_X_eq_monomial, monomial_mul_monomial, hφ]
      simp [f]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Q →+ ℤ × (ℕ →₀ ZMod n), ∀ p, Φ (mk p) = φ p := by
    have hr : Function.RightInverse (Function.surjInv hsur) mk.toAddMonoidHom := Function.surjInv_eq hsur
    refine ⟨mk.toAddMonoidHom.liftOfRightInverse _ hr ⟨φ.toAddMonoidHom, fun x hx => hI x ((h0 x).1 hx)⟩, fun p => ?_⟩
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ hr _ p
  have hz : ∀ j : ℕ, (zmultiplesHom Q (mk (X ^ (j+1)))) (n:ℤ) = 0 := by
    intro j
    rw [zmultiplesHom_apply, ← map_zsmul]
    apply (h0 _).2
    refine Ideal.mem_span_singleton'.2 ⟨X ^ j, ?_⟩
    rw [zsmul_eq_mul, pow_succ]
    simp
    ring
  let g : ℕ → ZMod n →+ Q := fun j => ZMod.lift n ⟨zmultiplesHom Q (mk (X ^ (j+1))), hz j⟩
  let Ψ : ℤ × (ℕ →₀ ZMod n) →+ Q := (zmultiplesHom Q (mk 1)).coprod (Finsupp.liftAddHom g)
  have hg : ∀ j (m : ℤ), g j (m : ZMod n) = m • mk (X ^ (j+1)) := by
    intro j m
    simp [g]
  have h1 : ∀ x, Ψ (Φ x) = x := by
    intro x
    obtain ⟨p, rfl⟩ := hsur x
    change Ψ (Φ (mk p)) = mk p
    rw [hΦ]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial k a =>
      rw [hφ]
      cases k with
      | zero =>
        simp only [f, Ψ, LinearMap.inl_apply, AddMonoidHom.coprod_apply, map_zero, add_zero, zmultiplesHom_apply]
        rw [← map_zsmul]
        congr 1
        simp
      | succ j =>
        have : f (j+1) a = (0, Finsupp.single j (a : ZMod n)) := rfl
        rw [this]
        simp only [Ψ, AddMonoidHom.coprod_apply, map_zero, zero_add, Finsupp.liftAddHom_apply_single, hg]
        rw [← map_zsmul]
        congr 1
        rw [← C_mul_X_pow_eq_monomial, zsmul_eq_mul]
        simp
  have h2 : Φ.comp Ψ = AddMonoidHom.id _ := by
    have key : (Φ.comp Ψ).comp (AddMonoidHom.inl ℤ (ℕ →₀ ZMod n)) = AddMonoidHom.inl ℤ (ℕ →₀ ZMod n) ∧
        (Φ.comp Ψ).comp (AddMonoidHom.inr ℤ (ℕ →₀ ZMod n)) = AddMonoidHom.inr ℤ (ℕ →₀ ZMod n) := by
      refine ⟨?_, ?_⟩
      swap
      · apply Finsupp.addHom_ext
        intro j c
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
        change Φ (Ψ (0, Finsupp.single j (m : ZMod n))) = (0, Finsupp.single j (m : ZMod n))
        have : Ψ (0, Finsupp.single j (m : ZMod n)) = mk (monomial (j+1) m) := by
          simp only [Ψ, AddMonoidHom.coprod_apply, map_zero, zero_add, Finsupp.liftAddHom_apply_single, hg]
          rw [← map_zsmul]
          congr 1
          rw [← C_mul_X_pow_eq_monomial, zsmul_eq_mul]
          simp
        rw [this, hΦ, hφ]
        rfl
      · apply AddMonoidHom.ext_int
        change Φ (Ψ (1, 0)) = (1, 0)
        have : Ψ (1, 0) = mk 1 := by simp [Ψ]
        rw [this, hΦ, ← monomial_zero_one, hφ]
        rfl
    apply AddMonoidHom.ext
    intro y
    have hy : y = AddMonoidHom.inl ℤ (ℕ →₀ ZMod n) y.1 + AddMonoidHom.inr ℤ (ℕ →₀ ZMod n) y.2 := by simp
    rw [hy, map_add]
    exact congrArg₂ (· + ·) (DFunLike.congr_fun key.1 y.1) (DFunLike.congr_fun key.2 y.2)
  let e : Q ≃+ ℤ × (ℕ →₀ ZMod n) :=
    { Φ with invFun := Ψ, left_inv := h1, right_inv := fun y => DFunLike.congr_fun h2 y }
  have e1 : e (mk 1) = (1, 0) := by
    change Φ (mk 1) = (1, 0)
    rw [hΦ]
    rw [← monomial_zero_one, hφ]
    rfl
  have e2 : ∀ j : ℕ, e (mk (X ^ (j + 1))) = (0, Finsupp.single j 1) := by
    intro j
    change Φ (mk (X ^ (j+1))) = _
    rw [hΦ]
    rw [← monomial_one_right_eq_X_pow, hφ]
    change ((0:ℤ), Finsupp.single j ((1:ℤ) : ZMod n)) = _
    rw [Int.cast_one]
  refine ⟨e, e1, e2, fun j => ?_⟩
  have := addOrderOf_injective e.toAddMonoidHom e.injective (mk (X ^ (j+1)))
  change addOrderOf (mk (X ^ (j+1))) = n
  rw [← this]
  change addOrderOf (e (mk (X ^ (j+1)))) = n
  rw [e2]
  have := addOrderOf_injective ((AddMonoidHom.inr ℤ (ℕ →₀ ZMod n)).comp (Finsupp.singleAddHom j))
    (fun a b h => Finsupp.single_injective j (congrArg Prod.snd h)) (1 : ZMod n)
  exact this.trans (ZMod.addOrderOf_one n)

lemma partQ (n : ℕ) [NeZero n] : (let Q := Polynomial ℤ ⧸ Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}; ∃ (e : Q ≃+ ℤ × (ℕ →₀ ZMod n)), e (Ideal.Quotient.mk _ 1) = (1, 0) ∧ (∀ j : ℕ, e (Ideal.Quotient.mk _ (Polynomial.X ^ (j + 1))) = (0, Finsupp.single j 1)) ∧ (∀ j : ℕ, addOrderOf (Ideal.Quotient.mk (Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}) (Polynomial.X ^ (j + 1))) = n)) :=
  absQ n _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective (fun _ => Ideal.Quotient.eq_zero_iff_mem)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_410687.main := by
  intro n _
  open OMA.S_mo_410687 in
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have even0 : ∀ k, k % 2 = 0 → OMA.S_mo_410687.cycCobound n k = 0 := fun k hk => by
    simp [OMA.S_mo_410687.cycCobound, hk]
  have odd1 : ∀ k, k % 2 = 1 → OMA.S_mo_410687.cycCobound n k = (n:ℤ) • LinearMap.id := fun k hk => by
    simp [OMA.S_mo_410687.cycCobound, hk]
  refine ⟨OMA_H_S.part1 n, ?_, ?_, ?_, ?_, OMA_H_S.partQ n⟩
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [even0 k h, LinearMap.comp_zero]
    · rw [even0 (k+1) (by omega), LinearMap.zero_comp]
  · rw [even0 0 rfl, LinearMap.ker_zero]
    exact ⟨(Submodule.topEquiv : (⊤ : Submodule ℤ ℤ) ≃ₗ[ℤ] ℤ).toAddEquiv⟩
  · intro j
    have : Subsingleton (LinearMap.ker (OMA.S_mo_410687.cycCobound n (2*j+1))) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have key : ∀ x ∈ LinearMap.ker (OMA.S_mo_410687.cycCobound n (2*j+1)), x = 0 := by
        intro x hx
        rw [odd1 _ (by omega), LinearMap.mem_ker] at hx
        simp at hx
        exact hx.resolve_left (NeZero.ne n)
      rw [key _ a.2, key _ b.2]
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  · intro j
    let f : LinearMap.ker (OMA.S_mo_410687.cycCobound n (2*j+2)) →ₗ[ℤ] ZMod n :=
      (Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (LinearMap.ker _).subtype
    have hs : Function.Surjective f := by
      intro c
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
      exact ⟨⟨m, by rw [even0 _ (by omega)]; simp⟩, rfl⟩
    have hk : (LinearMap.range (OMA.S_mo_410687.cycCobound n (2 * j + 1))).comap (LinearMap.ker (OMA.S_mo_410687.cycCobound n (2 * j + 2))).subtype = LinearMap.ker f := by
      ext x
      rw [Submodule.mem_comap, LinearMap.mem_ker, odd1 _ (by omega)]
      change _ ↔ ((x.1 : ℤ) : ZMod n) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, by simpa using hy.symm⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, by simpa using hy.symm⟩
    exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)).toAddEquiv⟩
