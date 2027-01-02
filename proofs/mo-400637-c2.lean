import OMAStatements.S_mo_400637_c2
import Mathlib

namespace P400637
open OMA.S_mo_400637_c2

theorem quad_smul {K : Type} [Field K] (a b c t : K) (v : Fin 3 → K) : quad a b c (t • v) = t ^ 2 * quad a b c v := by
  simp [quad]; ring

theorem cubic_smul {K : Type} [Field K] (a b c d e f g t : K) (v : Fin 3 → K) :
    cubic a b c d e f g (t • v) = t ^ 3 * cubic a b c d e f g v := by
  simp [cubic, quad]; ring

theorem H_smul {K : Type} [Field K] (H : MvPolynomial (Fin 3) K) (hH : H.IsHomogeneous 3) (t : K) (v : Fin 3 → K) :
    MvPolynomial.eval (t • v) H = t ^ 3 * MvPolynomial.eval v H := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = 3 := by
    have h := hH (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- the other coefficients -/
def rr {K : Type} [Field K] (d e f g x y : K) : K := d * x ^ 3 + e * x ^ 2 * y + f * x * y ^ 2 + g * y ^ 3

def pt {K : Type} [Field K] (a b c d e f g x y : K) : Fin 3 → K :=
  ![x * quad a b c ![x, y, 0], y * quad a b c ![x, y, 0], -rr d e f g x y]

theorem pt_cubic {K : Type} [Field K] (a b c d e f g x y : K) : cubic a b c d e f g (pt a b c d e f g x y) = 0 := by
  simp [cubic, quad, pt, rr]; ring

theorem dir {K : Type} [Field K] (x y : K) (h : x ≠ 0 ∨ y ≠ 0) : ∃ w z : K, x * z - y * w ≠ 0 := by
  rcases h with h | h
  · exact ⟨0, 1, by simpa using h⟩
  · exact ⟨1, 0, by simpa using h⟩

theorem polyG {K : Type} [Field K] (a b c d e f g x y w z : K) (H : MvPolynomial (Fin 3) K) :
    ∃ R : Polynomial K, ∀ t, R.eval t =
      quad a b c ![x + t * w, y + t * z, 0] * MvPolynomial.eval (pt a b c d e f g (x + t * w) (y + t * z)) H := by
  let X' : Polynomial K := Polynomial.C x + Polynomial.X * Polynomial.C w
  let Y' : Polynomial K := Polynomial.C y + Polynomial.X * Polynomial.C z
  let q : Polynomial K := Polynomial.C a * X' ^ 2 + Polynomial.C b * X' * Y' + Polynomial.C c * Y' ^ 2
  let r : Polynomial K := Polynomial.C d * X' ^ 3 + Polynomial.C e * X' ^ 2 * Y' + Polynomial.C f * X' * Y' ^ 2 + Polynomial.C g * Y' ^ 3
  refine ⟨q * MvPolynomial.aeval ![X' * q, Y' * q, -r] H, fun t => ?_⟩
  rw [Polynomial.eval_mul]
  congr 1
  · simp [q, quad, X', Y']
    try ring
  · rw [← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have h1 : (Polynomial.evalRingHom t).comp (algebraMap K (Polynomial K)) = RingHom.id K := by ext; simp
    rw [h1, MvPolynomial.eval₂_id]
    congr 2
    ext i
    fin_cases i <;> simp [pt, quad, rr, q, r, X', Y'] <;> ring

theorem inf (K : Type) [Field K] [Infinite K] (a b c d e f g : K) (H : MvPolynomial (Fin 3) K)
    (hH : H.IsHomogeneous 3)
    (hv : ∃ v, cubic a b c d e f g v = 0 ∧ quad a b c v ≠ 0 ∧ MvPolynomial.eval v H ≠ 0) :
    {P : Projectivization K (Fin 3 → K) | cubic a b c d e f g P.rep = 0 ∧ MvPolynomial.eval P.rep H ≠ 0}.Infinite := by
  obtain ⟨v, h1, h2, h3⟩ := hv
  have hxy : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply h2; simp [quad, h.1, h.2]
  obtain ⟨w, z, hwz⟩ := dir _ _ hxy
  obtain ⟨R, hR⟩ := polyG a b c d e f g (v 0) (v 1) w z H
  have hR0 : R ≠ 0 := by
    intro h
    have h4 := hR 0
    rw [h] at h4
    simp only [Polynomial.eval_zero, zero_mul, add_zero] at h4
    have h5 : quad a b c ![v 0, v 1, 0] = quad a b c v := by simp [quad]
    have h6 : pt a b c d e f g (v 0) (v 1) = quad a b c v • v := by
      have h7 : -rr d e f g (v 0) (v 1) = quad a b c v * v 2 := by
        unfold cubic at h1; unfold rr; linear_combination -h1
      ext i
      fin_cases i
      · simp [pt, h5, mul_comm]
      · simp [pt, h5, mul_comm]
      · simpa [pt] using h7
    rw [h5, h6, H_smul H hH] at h4
    exact mul_ne_zero h2 (mul_ne_zero (pow_ne_zero 3 h2) h3) h4.symm
  have hT : {t : K | R.eval t ≠ 0}.Infinite := by
    have : {t : K | R.eval t ≠ 0} = {t : K | R.IsRoot t}ᶜ := rfl
    rw [this]
    exact (Polynomial.finite_setOfPred_isRoot hR0).infinite_compl
  have := hT.to_subtype
  let p : {t : K | R.eval t ≠ 0} → Fin 3 → K := fun t => pt a b c d e f g (v 0 + t.1 * w) (v 1 + t.1 * z)
  have hq : ∀ t : {t : K | R.eval t ≠ 0}, quad a b c ![v 0 + t.1 * w, v 1 + t.1 * z, 0] ≠ 0 ∧ MvPolynomial.eval (p t) H ≠ 0 := by
    intro t
    have := t.2
    rw [Set.mem_ofPred_eq, hR] at this
    exact mul_ne_zero_iff.1 this
  have hp : ∀ t, p t ≠ 0 := by
    intro t h
    have h4 := (hq t).2
    have h5 := H_smul H hH 0 0
    rw [h] at h4
    rw [smul_zero, zero_pow three_ne_zero, zero_mul] at h5
    exact h4 h5
  refine (Set.infinite_range_of_injective (f := fun t => Projectivization.mk K (p t) (hp t)) ?_).mono ?_
  · intro s t h
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    simp only [p, pt, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have hs := (hq s).1
    have ht := (hq t).1
    generalize quad a b c ![v 0 + s.1 * w, v 1 + s.1 * z, 0] = A at *
    generalize quad a b c ![v 0 + t.1 * w, v 1 + t.1 * z, 0] = B at *
    have key : A * (u * B) * ((s.1 - t.1) * (v 0 * z - v 1 * w)) = 0 := by
      linear_combination ((v 1 + s.1 * z) * A) * e0 - ((v 0 + s.1 * w) * A) * e1
    have hu0 : u ≠ 0 := by
      rintro rfl
      have a1 : v 0 + s.1 * w = 0 := (mul_eq_zero.1 (by linear_combination -e0)).resolve_right hs
      have a2 : v 1 + s.1 * z = 0 := (mul_eq_zero.1 (by linear_combination -e1)).resolve_right hs
      have a3 := (hq s).1
      rw [a1, a2] at a3
      exact a3 (by simp [quad])
    have h6 := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hs (mul_ne_zero hu0 ht))
    exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hwz))
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (p t) (hp t)
    have hu' : (Projectivization.mk K (p t) (hp t)).rep = (u : K) • p t := hu.symm
    constructor
    · show cubic a b c d e f g (Projectivization.mk K (p t) (hp t)).rep = 0
      rw [hu', cubic_smul, pt_cubic, mul_zero]
    · show MvPolynomial.eval (Projectivization.mk K (p t) (hp t)).rep H ≠ 0
      rw [hu', H_smul H hH]
      exact mul_ne_zero (pow_ne_zero 3 u.ne_zero) (hq t).2

theorem ht (K : Type) [Field K] [NumberField K] (x : K) : Height.logHeight ![0, x] = 0 := by
  rw [Height.logHeight_cons_zero]
  exact Height.logHeight_eq_zero_of_subsingleton _

end P400637

theorem OMA.solution : type_of% @OMA.S_mo_400637_c2.main := by
  intro K _ _ a b c d e f g H hH hv
  have : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  refine ⟨P400637.inf K a b c d e f g H hH hv, fun P h1 _ => ?_⟩
  rw [h1]
  exact P400637.ht K _
