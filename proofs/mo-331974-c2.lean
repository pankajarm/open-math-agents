import OMAStatements.S_mo_331974_c2
import Mathlib

namespace P4L
open OMA.S_mo_331974_c2 Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem px : (p : A p) * x p = 0 := by
  have : (p : A p) = Ideal.Quotient.mk _ (C (p : ℤ_[p])) := by simp
  rw [this, x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem tors (B : Type) [CommRing B] (hB : ∀ b : B, (p : B) * b = 0 → b = 0) (φ : A p →+* B) : φ (x p) = 0 := by
  apply hB
  have := congrArg φ (px p)
  rwa [map_mul, map_natCast, map_zero] at this

noncomputable def psiP : ℤ_[p][X] →+* PowerSeries (ZMod p) :=
  eval₂RingHom ((PowerSeries.C).comp PadicInt.toZMod) PowerSeries.X

theorem psiP_ker : ∀ a ∈ Ideal.span {C (p : ℤ_[p]) * X}, psiP p a = 0 := by
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  simp only [psiP, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply, map_natCast]
  simp only [mul_eq_zero]
  left; left
  rw [← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_self, map_zero]

noncomputable def psi : A p →+* PowerSeries (ZMod p) := Ideal.Quotient.lift _ (psiP p) (psiP_ker p)

noncomputable def psi0P : ℤ_[p][X] →+* ℤ_[p] := eval₂RingHom (RingHom.id _) 0

noncomputable def psi0 : A p →+* ℤ_[p] := Ideal.Quotient.lift _ (psi0P p) (by
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  simp [psi0P])

theorem part1 : ∃ ψ : A p →+* PowerSeries (ZMod p), ψ (x p) = PowerSeries.X ∧
      ∃ ψ₀ : A p →+* ℤ_[p], ψ₀ (x p) = 0 ∧
        ∀ y, PadicInt.toZMod (ψ₀ y) = PowerSeries.constantCoeff (ψ y) := by
  refine ⟨psi p, by simp [psi, x, psiP], psi0 p, by simp [psi0, x, psi0P], ?_⟩
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [psi, psi0, Ideal.Quotient.lift_mk, psiP, psi0P, coe_eval₂RingHom]
  induction f using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [eval₂_add, eval₂_add, map_add, map_add, hf, hg]
  | monomial n a _ => simp [eval₂_mul, eval₂_X_pow]

theorem part3 (ψ : A p →+* PowerSeries (ZMod p)) (hψ : ψ (x p) = PowerSeries.X) :
    ¬ ∃ φ : A p →+* PowerSeries ℤ_[p], (PowerSeries.map PadicInt.toZMod).comp φ = ψ := by
  rintro ⟨φ, hφ⟩
  have h0 : φ (x p) = 0 := by
    refine tors p _ (fun b hb => ?_) φ
    have hp : (p : PowerSeries ℤ_[p]) = PowerSeries.C (p : ℤ_[p]) := by simp
    rw [hp] at hb
    ext n
    have := congrArg (PowerSeries.coeff n) hb
    rw [PowerSeries.coeff_C_mul, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    · simpa using h
  have := congrArg (fun g => g (x p)) hφ
  simp only [RingHom.comp_apply, h0, map_zero, hψ] at this
  exact PowerSeries.X_ne_zero this.symm

end P4L

theorem OMA.solution : type_of% @OMA.S_mo_331974_c2.main :=
  fun p _ => ⟨P4L.part1 p, fun B _ hB φ => P4L.tors p B hB φ, P4L.part3 p⟩
