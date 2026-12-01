import OMAStatements.S_mo_158312
import Mathlib

noncomputable section
namespace OMA.W207b

open MvPolynomial

variable {k : Type*} [CommRing k]

abbrev Id2 (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}

def s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem memI (n : ℕ) (p : MvPolynomial (Fin 2) k) :
    p ∈ (Id2 k ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) ↔
      ∀ t ∈ p.support, n • s0 ≤ t := by
  have h1 : (Id2 k ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)) =
      Ideal.span ((fun s => monomial s (1 : k)) '' {n • s0}) := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Set.image_singleton]
    congr 2
    rw [show (X 0 * X 1 : MvPolynomial (Fin 2) k) = monomial s0 1 by
      simp [s0, X, monomial_mul], monomial_pow, one_pow]
  rw [h1, mem_ideal_span_monomial_image]
  simp

theorem coeff_zero_of_mem {n : ℕ} {p : MvPolynomial (Fin 2) k}
    (hp : p ∈ (Id2 k ^ n • ⊤ : Submodule (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)))
    (t : Fin 2 →₀ ℕ) (ht : t 0 < n) : coeff t p = 0 := by
  by_contra h
  have := (memI n p).1 hp t (mem_support_iff.2 h)
  have h0 := this 0
  simp [s0] at h0
  omega

abbrev P2 (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

abbrev AC (k : Type*) [CommRing k] := AdicCompletion (Id2 k) (P2 k)

def rep (x : AC k) (n : ℕ) : P2 k := (Submodule.Quotient.mk_surjective _ (x.val n)).choose

theorem rep_spec (x : AC k) (n : ℕ) : Submodule.Quotient.mk (rep x n) = x.val n :=
  (Submodule.Quotient.mk_surjective _ (x.val n)).choose_spec

theorem compat (x : AC k) {m n : ℕ} (h : m ≤ n) :
    rep x m - rep x n ∈ (Id2 k ^ m • ⊤ : Submodule (P2 k) (P2 k)) := by
  rw [← Submodule.Quotient.eq, rep_spec]
  have := x.property h
  rw [← this, ← rep_spec x n]
  rfl

def cf (x : AC k) (t : Fin 2 →₀ ℕ) : k := coeff t (rep x (t 0 + t 1 + 1))

theorem stab (x : AC k) (t : Fin 2 →₀ ℕ) (n : ℕ) (h : t 0 + t 1 < n) :
    coeff t (rep x n) = cf x t := by
  have := coeff_zero_of_mem (compat x (show t 0 + t 1 + 1 ≤ n by omega)) t (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this.symm

def Phi (x : AC k) : MvPowerSeries (Fin 2) k := fun t => cf x t

theorem coeff_Phi (x : AC k) (t : Fin 2 →₀ ℕ) : MvPowerSeries.coeff t (Phi x) = cf x t := rfl

theorem Phi_mul (x y : AC k) : Phi (x * y) = Phi x * Phi y := by
  ext t
  rw [coeff_Phi, MvPowerSeries.coeff_mul]
  have hm : rep (x * y) (t 0 + t 1 + 1) - rep x (t 0 + t 1 + 1) * rep y (t 0 + t 1 + 1) ∈
      (Id2 k ^ (t 0 + t 1 + 1) • ⊤ : Submodule (P2 k) (P2 k)) := by
    rw [← Submodule.Quotient.eq, rep_spec, AdicCompletion.val_mul, ← rep_spec x, ← rep_spec y]
    rfl
  have h2 := coeff_zero_of_mem hm t (by omega)
  rw [coeff_sub, sub_eq_zero] at h2
  rw [cf, h2, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e0 := congrArg (fun f => f 0) hp
  have e1 := congrArg (fun f => f 1) hp
  simp only [Finsupp.add_apply] at e0 e1
  rw [coeff_Phi, coeff_Phi, stab x p.1 _ (by omega), stab y p.2 _ (by omega)]

theorem Phi_one : Phi (1 : AC k) = 1 := by
  ext t
  rw [coeff_Phi]
  have hm : rep (1 : AC k) (t 0 + t 1 + 1) - 1 ∈
      (Id2 k ^ (t 0 + t 1 + 1) • ⊤ : Submodule (P2 k) (P2 k)) := by
    rw [← Submodule.Quotient.eq, rep_spec, AdicCompletion.val_one]
    rfl
  have h2 := coeff_zero_of_mem hm t (by omega)
  rw [coeff_sub, sub_eq_zero] at h2
  rw [cf, h2, coeff_one, MvPowerSeries.coeff_one]
  clear hm h2
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simp [ht, Ne.symm ht]

theorem Phi_zero : Phi (0 : AC k) = 0 := by
  ext t
  rw [coeff_Phi]
  have hm : rep (0 : AC k) (t 0 + t 1 + 1) - 0 ∈
      (Id2 k ^ (t 0 + t 1 + 1) • ⊤ : Submodule (P2 k) (P2 k)) := by
    rw [← Submodule.Quotient.eq, rep_spec]
    rfl
  have h2 := coeff_zero_of_mem hm t (by omega)
  rw [coeff_sub, sub_eq_zero] at h2
  rw [cf, h2]
  simp

theorem Phi_inj (x y : AC k) (h : Phi x = Phi y) : x = y := by
  apply AdicCompletion.ext
  intro n
  rw [← rep_spec x n, ← rep_spec y n, Submodule.Quotient.eq, memI]
  intro t ht
  set a := rep x n - rep y n with ha
  set m := n + 1 + a.support.sup (fun t => t 0 + t 1) with hmdef
  have hle0 : t 0 + t 1 ≤ a.support.sup (fun t => t 0 + t 1) :=
    Finset.le_sup (f := fun t : Fin 2 →₀ ℕ => t 0 + t 1) ht
  have hle : t 0 + t 1 < m := by omega
  have hx := compat x (show n ≤ m by omega)
  have hy := compat y (show n ≤ m by omega)
  have hd : a - (rep x m - rep y m) ∈ (Id2 k ^ n • ⊤ : Submodule (P2 k) (P2 k)) := by
    have := sub_mem hx hy
    convert this using 1
    rw [ha]
    ring
  have hcoef : coeff t (rep x m - rep y m) = 0 := by
    rw [coeff_sub, stab x t m hle, stab y t m hle, ← coeff_Phi, ← coeff_Phi, h, sub_self]
  apply (memI n _).1 hd t
  rw [mem_support_iff, coeff_sub, hcoef, sub_zero]
  exact mem_support_iff.1 ht

end OMA.W207b
end

open OMA.W207b in
theorem OMA.solution : type_of% @OMA.S_mo_158312.main := by
  intro k _ _
  have : NoZeroDivisors (AC k) := ⟨fun {x y} hxy => by
    have := congrArg Phi hxy
    rw [Phi_mul, Phi_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (Phi_inj _ _ (h.trans Phi_zero.symm))
    · exact Or.inr (Phi_inj _ _ (h.trans Phi_zero.symm))⟩
  have : Nontrivial (AC k) := ⟨⟨1, 0, fun h => by
    have := congrArg Phi h
    rw [Phi_one, Phi_zero] at this
    exact one_ne_zero this⟩⟩
  exact NoZeroDivisors.to_isDomain _
