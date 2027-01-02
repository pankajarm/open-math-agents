import OMAStatements.S_mo_448747_c2
import Mathlib

namespace OMA.S_mo_448747_c2

open MvPolynomial


/-- `∑ (-1)^a e_a z^a`. -/
noncomputable def SS (N : ℕ) : Polynomial (Sym N) :=
  ∑ a ∈ Finset.range (N + 1), Polynomial.monomial a ((-1) ^ a * lam N a)

theorem prod_form (N : ℕ) (R : Type) [CommRing R] (t : Fin N → R) :
    ∏ j, (1 - Polynomial.C (t j) * Polynomial.X) = ∑ a ∈ Finset.range (N + 1),
      Polynomial.monomial a ((-1) ^ a * ∑ s ∈ Finset.powersetCard a Finset.univ, ∏ j ∈ s, t j) := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp [map_prod, mul_assoc]

theorem SS_map (N : ℕ) : (SS N).map (symmetricSubalgebra (Fin N) ℂ).val.toRingHom =
    ∏ j, (1 - Polynomial.C (X j : MvPolynomial (Fin N) ℂ) * Polynomial.X) := by
  rw [prod_form, SS, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.map_monomial]
  simp [lam, esymm]

theorem SS_dim (N : ℕ) : (SS N).map (dimHom N).toRingHom = (1 - Polynomial.X) ^ N := by
  have : dimHom N = (aeval fun _ => (1 : ℂ)).comp (symmetricSubalgebra (Fin N) ℂ).val := rfl
  have h : (SS N).map (dimHom N).toRingHom =
      ((SS N).map (symmetricSubalgebra (Fin N) ℂ).val.toRingHom).map (aeval fun _ => (1 : ℂ) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ).toRingHom := by
    rw [Polynomial.map_map]; rfl
  rw [h, SS_map, Polynomial.map_prod]
  simp

theorem roots_prod {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ k) (y : A) :
    ∏ ω ∈ Polynomial.nthRootsFinset k (1 : ℂ), (1 - algebraMap ℂ A ω * y) = 1 - y ^ k := by
  classical
  have inj : Function.Injective (algebraMap ℂ A) := (algebraMap ℂ A).injective
  have hz' : IsPrimitiveRoot (algebraMap ℂ A ζ) k := hz.map_of_injective inj
  have e : Polynomial.nthRootsFinset k (1 : A) = (Polynomial.nthRootsFinset k (1 : ℂ)).image (algebraMap ℂ A) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
      rw [Polynomial.mem_nthRootsFinset (by omega)] at hw ⊢
      rw [← map_pow, hw, map_one]
    · rw [Finset.card_image_of_injective _ inj, hz.card_nthRootsFinset, hz'.card_nthRootsFinset]
  have := hz'.pow_sub_pow_eq_prod_sub_mul 1 y (by omega)
  rw [one_pow, e, Finset.prod_image (fun _ _ _ _ h => inj h)] at this
  exact this.symm

theorem SS_comp (N : ℕ) (w : ℂ) :
    ((SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) w) * Polynomial.X)).map (symmetricSubalgebra (Fin N) ℂ).val.toRingHom =
      ∏ j, (1 - algebraMap ℂ (Polynomial (MvPolynomial (Fin N) ℂ)) w * (Polynomial.C (X j : MvPolynomial (Fin N) ℂ) * Polynomial.X)) := by
  rw [Polynomial.map_comp, SS_map, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h0 : (symmetricSubalgebra (Fin N) ℂ).val.toRingHom (algebraMap ℂ (Sym N) w) = C w := rfl
  have h' : algebraMap ℂ (Polynomial (MvPolynomial (Fin N) ℂ)) w = Polynomial.C (C w) := rfl
  rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, h0, h']
  ring

theorem psi_val (N k i : ℕ) : (symmetricSubalgebra (Fin N) ℂ).val.toRingHom ((-1) ^ i * psi N k (lam N i)) =
    (-1) ^ i * ∑ s ∈ Finset.powersetCard i Finset.univ, ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℂ) ^ k := by
  rw [map_mul, map_pow, map_neg, map_one]
  congr 1
  change expand k (esymm (Fin N) ℂ i) = _
  rw [esymm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => expand_X _ _

theorem prod_expand (N k : ℕ) : ∏ j : Fin N, (1 - (Polynomial.C (X j : MvPolynomial (Fin N) ℂ) * Polynomial.X) ^ k) =
    ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (k * i) ((-1) ^ i *
      ∑ s ∈ Finset.powersetCard i Finset.univ, ∏ j ∈ s, (X j : MvPolynomial (Fin N) ℂ) ^ k) := by
  have h3 := congrArg (Polynomial.expand _ k) (prod_form N _ (fun j => (X j : MvPolynomial (Fin N) ℂ) ^ k))
  rw [map_prod, map_sum] at h3
  refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) (h3.trans (Finset.sum_congr rfl fun i _ => ?_))
  · rw [map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X, mul_pow, map_pow]
  · rw [Polynomial.expand_monomial, mul_comm i k]

theorem SS_prod (N k : ℕ) (hk : 1 ≤ k) {ζ : ℂ} (hz : IsPrimitiveRoot ζ k) :
    ∏ ω ∈ Polynomial.nthRootsFinset k (1 : ℂ), (SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) ω) * Polynomial.X) =
      ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (k * i) ((-1) ^ i * psi N k (lam N i)) := by
  apply Polynomial.map_injective (symmetricSubalgebra (Fin N) ℂ).val.toRingHom Subtype.val_injective
  rw [Polynomial.map_prod, Polynomial.map_sum, Finset.prod_congr rfl fun w _ => SS_comp N w, Finset.prod_comm,
    Finset.prod_congr rfl fun j _ => roots_prod hk hz _, prod_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial, psi_val]

section
variable {N : ℕ} (β : Sym N →ₗ[ℂ] ℂ)

noncomputable def BB (p : Polynomial (Sym N)) : Polynomial ℂ :=
  ∑ n ∈ p.support, Polynomial.monomial n (β (p.coeff n))

theorem BB_coeff (p : Polynomial (Sym N)) (n : ℕ) : (BB β p).coeff n = β (p.coeff n) := by
  rw [BB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

variable (hβ : ∀ p q, β (p * q) = dimHom N p • β q + dimHom N q • β p)
include hβ

theorem BB_mul (p q : Polynomial (Sym N)) : BB β (p * q) =
    p.map (dimHom N).toRingHom * BB β q + q.map (dimHom N).toRingHom * BB β p := by
  ext n
  rw [BB_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul,
    map_sum, ← Finset.Nat.sum_antidiagonal_swap (f := fun x : ℕ × ℕ => (q.map (dimHom N).toRingHom).coeff x.1 * (BB β p).coeff x.2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hβ, BB_coeff]
  simp [BB_coeff]

theorem BB_one : BB β 1 = 0 := by
  have := BB_mul β hβ 1 1
  simp only [mul_one, Polynomial.map_one, one_mul] at this
  simpa using this

theorem BB_prod (s : Finset ℂ) (f : ℂ → Polynomial (Sym N)) : BB β (∏ w ∈ s, f w) =
    ∑ w ∈ s, BB β (f w) * ∏ v ∈ s.erase w, (f v).map (dimHom N).toRingHom := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BB_one β hβ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, BB_mul β hβ, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Polynomial.map_prod, Finset.mul_sum, add_comm, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have : w ≠ a := fun h => ha (h ▸ hw)
    rw [Finset.erase_insert_of_ne this.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

theorem key (k i : ℕ) (hk : 1 ≤ k) (hi : i ≤ N) : β (psi N k (lam N i)) =
        ∑ a ∈ Finset.range (N + 1), (if a ≤ k * i then
          (-1 : ℂ) ^ (i + a) * k * polyCoeff k N (k * i - a) else 0) * β (lam N a) := by
  classical
  have hz := Complex.isPrimitiveRoot_exp k (by omega)
  have h := congrArg (fun p => (BB β p).coeff (k * i)) (SS_prod N k hk hz)
  simp only [BB_prod β hβ, Polynomial.finsetSum_coeff] at h
  rw [BB_coeff, Polynomial.finsetSum_coeff] at h
  simp only [Polynomial.coeff_monomial] at h
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg (fun h => hb (Nat.eq_of_mul_eq_mul_left hk h)))
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl] at h
  have sgn : ∀ (a : ℕ) (x : Sym N), β ((-1) ^ a * x) = (-1) ^ a * β x := fun a x => by
    have e : (-1) ^ a * x = ((-1 : ℂ) ^ a) • x := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    rw [e, map_smul, smul_eq_mul]
  rw [sgn] at h
  let G : Polynomial ℂ := (∑ j ∈ Finset.range k, Polynomial.X ^ j) ^ N
  have hE : ∀ w : ℂ, ((SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) w) * Polynomial.X)).map (dimHom N).toRingHom =
      (1 - Polynomial.C w * Polynomial.X) ^ N := fun w => by
    rw [Polynomial.map_comp, SS_dim]
    have : (dimHom N).toRingHom (algebraMap ℂ (Sym N) w) = w := (dimHom N).commutes w
    simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, this]
  have hB : ∀ w : ℂ, BB β ((SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) w) * Polynomial.X)) =
      (BB β (SS N)).comp (Polynomial.C w * Polynomial.X) := fun w => by
    ext n
    rw [BB_coeff, Polynomial.comp_C_mul_X_coeff, Polynomial.comp_C_mul_X_coeff, BB_coeff, ← map_pow,
      mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hG : ∀ w ∈ Polynomial.nthRootsFinset k (1 : ℂ), ∏ v ∈ (Polynomial.nthRootsFinset k (1 : ℂ)).erase w,
      (1 - Polynomial.C v * Polynomial.X) ^ N = G.comp (Polynomial.C w * Polynomial.X) := fun w hw => by
    have hwk : w ^ k = 1 := (Polynomial.mem_nthRootsFinset (by omega) _).1 hw
    have hne : (1 - Polynomial.C w * Polynomial.X : Polynomial ℂ) ^ N ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    apply mul_left_cancel₀ hne
    rw [Finset.mul_prod_erase _ (fun v => (1 - Polynomial.C v * Polynomial.X : Polynomial ℂ) ^ N) hw,
      Finset.prod_pow, ]
    have h5 := roots_prod (A := Polynomial ℂ) hk hz Polynomial.X
    have h6 : ∀ v : ℂ, algebraMap ℂ (Polynomial ℂ) v = Polynomial.C v := fun _ => rfl
    simp only [h6] at h5
    rw [h5]
    simp only [G, Polynomial.pow_comp, ← mul_pow]
    congr 1
    have hc : (∑ j ∈ Finset.range k, (Polynomial.X : Polynomial ℂ) ^ j).comp (Polynomial.C w * Polynomial.X) =
        ∑ j ∈ Finset.range k, (Polynomial.C w * Polynomial.X) ^ j := by
      rw [← Polynomial.coe_compRingHom_apply, map_sum]; simp
    rw [hc]
    rw [mul_neg_geom_sum, mul_pow, ← map_pow, hwk]; simp
  have h7 : ∀ w ∈ Polynomial.nthRootsFinset k (1 : ℂ),
      (BB β ((SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) w) * Polynomial.X)) *
        ∏ v ∈ (Polynomial.nthRootsFinset k (1 : ℂ)).erase w,
          ((SS N).comp (Polynomial.C (algebraMap ℂ (Sym N) v) * Polynomial.X)).map (dimHom N).toRingHom).coeff (k * i) =
      (BB β (SS N) * G).coeff (k * i) := fun w hw => by
    have hwk : w ^ k = 1 := (Polynomial.mem_nthRootsFinset (by omega) _).1 hw
    simp only [hE]
    rw [hG w hw, hB, ← Polynomial.mul_comp, Polynomial.comp_C_mul_X_coeff, pow_mul, hwk, one_pow, mul_one]
  rw [Finset.sum_congr rfl h7, Finset.sum_const, hz.card_nthRootsFinset, nsmul_eq_mul] at h
  have h8 : BB β (SS N) = ∑ a ∈ Finset.range (N + 1), Polynomial.monomial a ((-1) ^ a * β (lam N a)) := by
    ext n
    rw [BB_coeff, SS, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs
    · exact sgn _ _
    · simp
  have h9 : ∀ m, G.coeff m = polyCoeff k N m := fun m => by
    have : G = ((∑ j ∈ Finset.range k, (Polynomial.X : Polynomial ℕ) ^ j) ^ N).map (Nat.castRingHom ℂ) := by
      simp [G, Polynomial.map_sum]
    rw [this, Polynomial.coeff_map]; rfl
  rw [h8, Finset.sum_mul, Polynomial.finsetSum_coeff] at h
  have h10 : β (psi N k (lam N i)) = (-1) ^ i * ((-1) ^ i * β (psi N k (lam N i))) := by
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul]
  rw [h10, ← h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', h9]
  split_ifs
  · rw [pow_add]; ring
  · simp
end

theorem sol : type_of% @OMA.S_mo_448747_c2.main := by
  intro N k i hk hi M _ _ β hβ
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have := key (φ.comp β) (fun p q => by simp [hβ]) k i hk hi
  rw [map_sub, sub_eq_zero, map_sum]
  simpa only [map_smul, smul_eq_mul, LinearMap.comp_apply] using this

end OMA.S_mo_448747_c2

theorem OMA.solution : type_of% @OMA.S_mo_448747_c2.main := OMA.S_mo_448747_c2.sol
