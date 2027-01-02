import OMAStatements.S_mo_261593_c2
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_261593_c2

namespace Incidence
variable {R : Type} [CommRing R]

private lemma clear (x y : R) (f : R[X]) :
    ∃ (n : ℕ) (a : R) (q : R[X]), C x ^ n * f = C a + rel x y * q := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨0,a,0, by simp⟩
  | add f g hf hg =>
    obtain ⟨n,a,p,hp⟩ := hf
    obtain ⟨m,b,q,hq⟩ := hg
    refine ⟨n+m, x^m * a + x^n * b, C x^m * p + C x^n * q, ?_⟩
    simp only [map_add, map_mul, map_pow, pow_add]
    calc
      _ = C x ^ m * (C x ^ n * f) + C x ^ n * (C x ^ m * g) := by ring
      _ = _ := by rw [hp,hq]; ring
  | monomial k b h =>
    obtain ⟨n,a,p,hp⟩ := h
    refine ⟨n+1, y*a, C x * X * p + C a, ?_⟩
    rw [map_mul, pow_succ, pow_succ]
    calc
      _ = C x * X * (C x ^ n * (C b * X ^ k)) := by ring
      _ = _ := by rw [hp]; unfold rel; ring

variable [IsDomain R]

private lemma saturate (x y : R) (hx : x ≠ 0) (hr : ∀ a : R, x ∣ y*a → x ∣ a)
    (f : R[X]) (h : rel x y ∣ C x * f) : rel x y ∣ f := by
  obtain ⟨q,hq⟩ := h
  have div : C x ∣ C y * q := by
    refine ⟨X*q - f, ?_⟩
    rw [mul_sub, hq]
    unfold rel
    ring
  have sq : C x ∣ q := by
    rw [C_dvd_iff_dvd_coeff] at div ⊢
    intro i
    apply hr
    simpa only [coeff_C_mul] using div i
  obtain ⟨r,rfl⟩ := sq
  refine ⟨r, mul_left_cancel₀ (show C x ≠ 0 from by simpa using hx) ?_⟩
  rw [hq]
  ring

end Incidence

theorem OMA.solution : type_of% @OMA.S_mo_261593_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro R inst x y t
    simp only [rel, eval_sub, eval_mul, eval_C, eval_X]
    rw [neg_mul, mul_sub, ← mul_assoc, mul_comm (t:R) y, mul_assoc y, Units.mul_inv]
    ring
  · intro R K inst dom fld alg inj x y hx hr
    constructor
    · have nz : rel x y ≠ 0 := by
        intro e
        have := congrArg (fun f : R[X] => f.coeff 1) e
        simp [rel, hx] at this
      apply bot_unique
      intro f hf
      change rel x y * f = 0 at hf
      exact (mul_eq_zero.mp hf).resolve_left nz
    let z := algebraMap R K y / algebraMap R K x
    let E : R[X] →ₐ[R] K := aeval z
    have hx' : algebraMap R K x ≠ 0 := fun e => hx (inj (e.trans (map_zero _).symm))
    have er : E (rel x y) = 0 := by simp [E, rel, z, mul_div_cancel₀ _ hx']
    have eq : Ideal.span {rel x y} = RingHom.ker E := by
      ext f
      rw [Ideal.mem_span_singleton, RingHom.mem_ker]
      constructor
      · rintro ⟨q,rfl⟩
        rw [map_mul,er,zero_mul]
      intro hf
      obtain ⟨n,a,q,hq⟩ := Incidence.clear x y f
      have ha := congrArg (fun g => E g) hq
      simp only [map_mul, map_add, hf, er, zero_mul, mul_zero, add_zero] at ha
      have az : a = 0 := by
        apply inj
        rw [map_zero]
        simpa [E] using ha.symm
      rw [az,map_zero,zero_add] at hq
      have hdiv : rel x y ∣ C x ^ n * f := ⟨q,hq⟩
      clear hq
      induction n with
      | zero => simpa using hdiv
      | succ n ih =>
        rw [pow_succ', mul_assoc] at hdiv
        exact ih (Incidence.saturate x y hx hr _ hdiv)
    rw [eq, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨Ideal.quotientKerEquivRange E⟩
  · intro R S instR instS φ x y
    refine ⟨by simp [rel], ?_⟩
    intro hx hy
    rw [hx,hy]
    apply top_unique
    intro f _
    change rel (0:S) 0 * f = 0
    simp [rel]
