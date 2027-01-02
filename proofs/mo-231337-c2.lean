import OMAStatements.S_mo_231337_c2
import Mathlib

open Polynomial

namespace W4

open Polynomial OMA.S_mo_231337_c2

def T (f : Quartic) (p q r s : ℤ) : Quartic where
  a := f.a*p^4 + f.b*p^3*r + f.c*p^2*r^2 + f.d*p*r^3 + f.e*r^4
  b := 4*f.a*p^3*q + f.b*p^3*s + 3*f.b*p^2*q*r + 2*f.c*p^2*r*s + 2*f.c*p*q*r^2 + 3*f.d*p*r^2*s + f.d*q*r^3 + 4*f.e*r^3*s
  c := 6*f.a*p^2*q^2 + 3*f.b*p^2*q*s + 3*f.b*p*q^2*r + f.c*p^2*s^2 + 4*f.c*p*q*r*s + f.c*q^2*r^2 + 3*f.d*p*r*s^2 + 3*f.d*q*r^2*s + 6*f.e*r^2*s^2
  d := 4*f.a*p*q^3 + 3*f.b*p*q^2*s + f.b*q^3*r + 2*f.c*p*q*s^2 + 2*f.c*q^2*r*s + f.d*p*s^3 + 3*f.d*q*r*s^2 + 4*f.e*r*s^3
  e := f.a*q^4 + f.b*q^3*s + f.c*q^2*s^2 + f.d*q*s^3 + f.e*s^4

theorem T_eval (f : Quartic) (p q r s x y : ℤ) :
    f.eval (p * x + q * y) (r * x + s * y) = (T f p q r s).eval x y := by
  simp only [Quartic.eval, T]; ring

theorem eval_ext (f g : Quartic) (h : ∀ x y, f.eval x y = g.eval x y) : f = g := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  have h5 := h 1 2
  simp only [Quartic.eval] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  cases f; cases g
  simp only [Quartic.mk.injEq]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem T_I (f : Quartic) (p q r s : ℤ) :
    (T f p q r s).invariantI = (p * s - q * r) ^ 4 * f.invariantI := by
  simp only [Quartic.invariantI, T]; ring

theorem T_J (f : Quartic) (p q r s : ℤ) :
    (T f p q r s).invariantJ = (p * s - q * r) ^ 6 * f.invariantJ := by
  simp only [Quartic.invariantJ, T]; ring

theorem equiv_inv (f g : Quartic) (h : f.equivalent g) :
    f.invariantI = g.invariantI ∧ f.invariantJ = g.invariantJ := by
  obtain ⟨p, q, r, s, hu, hfg⟩ := h
  have hg : g = T f p q r s := eval_ext _ _ (fun x y => by rw [← hfg, T_eval])
  have hd : (p * s - q * r) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  subst hg
  constructor
  · rw [T_I]
    have : (p * s - q * r) ^ 4 = ((p * s - q * r) ^ 2) ^ 2 := by ring
    rw [this, hd]; ring
  · rw [T_J]
    have : (p * s - q * r) ^ 6 = ((p * s - q * r) ^ 2) ^ 3 := by ring
    rw [this, hd]; ring

def form (m k : ℤ) : Quartic where
  a := -(k + 1) * (m + 1)
  b := 3 * k * m + 2 * k + 2 * m + 1
  c := -3 * k * m - k - m
  d := k * m
  e := 0

theorem form_I (m k : ℤ) : (form m k).invariantI = k ^ 2 - k * m + m ^ 2 := by
  simp only [Quartic.invariantI, form]; ring

theorem form_J (m k : ℤ) : (form m k).invariantJ = (k - 2 * m) * (k + m) * (2 * k - m) := by
  simp only [Quartic.invariantJ, form]; ring

theorem form_disc (m k : ℤ) : (form m k).disc27 = 27 * k ^ 2 * m ^ 2 * (k - m) ^ 2 := by
  simp only [Quartic.disc27, form_I, form_J]; ring

theorem form_dehom (m k : ℤ) : (form m k).dehomogenize =
    X * (C (-1 : ℚ) * X + C 1) * (C ((m : ℚ) + 1) * X - C (m : ℚ)) *
      (C ((k : ℚ) + 1) * X - C (k : ℚ)) := by
  simp only [Quartic.dehomogenize, form]
  push_cast
  simp only [map_add, map_mul, map_neg, map_sub, map_one, map_ofNat, map_zero]
  ring

theorem lin_splits (u v : ℚ) : (C u * X + C v).Splits :=
  Splits.of_degree_le_one (by compute_degree)

theorem form_splits (m k : ℤ) : (form m k).dehomogenize.Splits := by
  rw [form_dehom]
  refine ((Splits.X.mul (lin_splits _ _)).mul ?_).mul ?_
  · simpa [sub_eq_add_neg] using lin_splits ((m : ℚ) + 1) (-(m : ℚ))
  · simpa [sub_eq_add_neg] using lin_splits ((k : ℚ) + 1) (-(k : ℚ))

theorem form_deg (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) : (form m k).dehomogenize.natDegree = 4 := by
  simp only [Quartic.dehomogenize]
  have hz : (form m k).a ≠ 0 := by
    simp only [form]
    have : 0 < (k + 1) * (m + 1) := by positivity
    linarith
  have : ((form m k).a : ℚ) ≠ 0 := by exact_mod_cast hz
  compute_degree!

theorem inj (m k m' k' : ℤ) (hm : 1 ≤ m) (hmk : m < k) (hm' : 1 ≤ m') (hmk' : m' < k')
    (hI : k ^ 2 - k * m + m ^ 2 = k' ^ 2 - k' * m' + m' ^ 2)
    (hJ : (k - 2 * m) * (k + m) * (2 * k - m) = (k' - 2 * m') * (k' + m') * (2 * k' - m')) :
    m = m' ∧ k = k' := by
  set I := k ^ 2 - k * m + m ^ 2 with hIdef
  have hs1 : I < (m + k) ^ 2 := by nlinarith
  have hs2 : I < (m' + k') ^ 2 := by nlinarith
  have hIpos : 0 < I := by nlinarith
  have hss : I < (m + k) * (m' + k') := by
    by_contra hc
    push Not at hc
    have h0 : 0 < (m + k) * (m' + k') := by
      have : 0 < m + k := by linarith
      have : 0 < m' + k' := by linarith
      positivity
    have e1 : ((m + k) * (m' + k')) * ((m + k) * (m' + k')) ≤ I * I :=
      mul_le_mul hc hc h0.le hIpos.le
    have e2 : I * I < (m + k) ^ 2 * (m' + k') ^ 2 :=
      mul_lt_mul'' hs1 hs2 hIpos.le hIpos.le
    nlinarith
  have hJ1 : (k - 2 * m) * (k + m) * (2 * k - m) = 3 * I * (m + k) - (m + k) ^ 3 := by
    rw [hIdef]; ring
  have hJ2 : (k' - 2 * m') * (k' + m') * (2 * k' - m') = 3 * I * (m' + k') - (m' + k') ^ 3 := by
    rw [hI]; ring
  have hfac : ((m + k) - (m' + k')) * (3 * I - ((m + k) ^ 2 + (m + k) * (m' + k') + (m' + k') ^ 2)) = 0 := by
    linear_combination hJ1.symm.trans (hJ.trans hJ2)
  have hne : 3 * I - ((m + k) ^ 2 + (m + k) * (m' + k') + (m' + k') ^ 2) ≠ 0 := by linarith
  have hs : m + k = m' + k' := by
    have := (mul_eq_zero.mp hfac).resolve_right hne
    linarith
  have hp : m * k = m' * k' := by
    rw [hIdef] at hI
    have h3 : 3 * (m * k) = 3 * (m' * k') := by
      linear_combination (m + k + m' + k') * hs - hI
    linarith
  have hq : (m - m') * (m - k') = 0 := by
    have : k = m' + k' - m := by linarith
    subst this; linear_combination (-1 : ℤ) * hp
  rcases mul_eq_zero.mp hq with h | h
  · constructor <;> linarith
  · exfalso; have : k = m' := by linarith
    linarith

end W4

namespace W4
open OMA.S_mo_231337_c2

theorem form_height (K m k : ℤ) (hm : 1 ≤ m) (hmK : m ≤ K) (hk : K + 1 ≤ k) (hkK : k ≤ 2 * K) :
    (form m k).height < 145 * (K : ℝ) ^ 6 := by
  have hK : 1 ≤ K := le_trans hm hmK
  have hI0 : 0 ≤ k ^ 2 - k * m + m ^ 2 := by nlinarith
  have hI1 : k ^ 2 - k * m + m ^ 2 ≤ 4 * K ^ 2 := by nlinarith
  have hI3 : (k ^ 2 - k * m + m ^ 2) ^ 3 < 145 * K ^ 6 := by
    have := pow_le_pow_left₀ hI0 hI1 3
    have : 0 < K ^ 6 := by positivity
    nlinarith
  have ha : |k - 2 * m| ≤ 2 * K := by rw [abs_le]; constructor <;> linarith
  have hb : |k + m| ≤ 3 * K := by rw [abs_le]; constructor <;> linarith
  have hc : |2 * k - m| ≤ 4 * K := by rw [abs_le]; constructor <;> linarith
  have hJ : |(k - 2 * m) * (k + m) * (2 * k - m)| ≤ 24 * K ^ 3 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha hb (abs_nonneg _) (by linarith)
    have h2 := mul_le_mul h1 hc (abs_nonneg _) (by positivity)
    nlinarith
  have hJ2 : ((k - 2 * m) * (k + m) * (2 * k - m)) ^ 2 < 4 * (145 * K ^ 6) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hJ 2
    rw [sq_abs] at this
    have : 0 < K ^ 6 := by positivity
    nlinarith
  unfold Quartic.height
  rw [form_I, form_J]
  have r1 : ((k ^ 2 - k * m + m ^ 2 : ℤ) : ℝ) ^ 3 < 145 * (K : ℝ) ^ 6 := by exact_mod_cast hI3
  have r2 : (((k - 2 * m) * (k + m) * (2 * k - m) : ℤ) : ℝ) ^ 2 < 4 * (145 * (K : ℝ) ^ 6) := by
    exact_mod_cast hJ2
  have r0 : (0 : ℝ) ≤ ((k ^ 2 - k * m + m ^ 2 : ℤ) : ℝ) := by exact_mod_cast hI0
  rw [abs_of_nonneg r0]
  apply max_lt r1
  linarith

end W4

theorem OMA.solution : type_of% @OMA.S_mo_231337_c2.main := by
  intro K
  classical
  let P : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc (K + 1) (2 * K)
  let F : ℕ × ℕ → OMA.S_mo_231337_c2.Quartic := fun p => W4.form (p.1 : ℤ) (p.2 : ℤ)
  have memP : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 ≤ K ∧ K + 1 ≤ p.2 ∧ p.2 ≤ 2 * K := by
    intro p hp
    simp only [P, Finset.mem_product, Finset.mem_Icc] at hp
    omega
  have key : ∀ p ∈ P, ∀ q ∈ P, (F p).equivalent (F q) → p = q := by
    intro p hp q hq h
    obtain ⟨hI, hJ⟩ := W4.equiv_inv _ _ h
    simp only [F, W4.form_I, W4.form_J] at hI hJ
    have a := memP p hp
    have b := memP q hq
    have := W4.inj (p.1 : ℤ) (p.2 : ℤ) (q.1 : ℤ) (q.2 : ℤ) (by exact_mod_cast a.1)
      (by have : p.1 < p.2 := by omega
          exact_mod_cast this) (by exact_mod_cast b.1)
      (by have : q.1 < q.2 := by omega
          exact_mod_cast this) hI hJ
    obtain ⟨h1, h2⟩ := this
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨P.image F, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · simp only [P, Finset.card_product, Nat.card_Icc]
      rw [show 2 * K + 1 - (K + 1) = K by omega, show K + 1 - 1 = K by omega, sq]
    · intro p hp q hq hpq
      exact key p hp q hq ⟨1, 0, 0, 1, by simp, fun x y => by simp [hpq]⟩
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
    have a := memP p hp
    have hs := W4.form_splits (p.1 : ℤ) (p.2 : ℤ)
    have := Polynomial.Gal.uniqueGalOfSplits _ hs
    refine ⟨W4.form_deg _ _ (by exact_mod_cast a.1) (by have : 1 ≤ p.2 := by omega
                                                        exact_mod_cast this), ?_, ?_, ?_, ?_⟩
    · simp only [F]
      rw [W4.form_disc]
      have h1 : (p.1 : ℤ) ≠ 0 := by have := a.1; omega
      have h2 : (p.2 : ℤ) ≠ 0 := by have := a.2.2.1; omega
      have h3 : (p.2 : ℤ) - p.1 ≠ 0 := by have := a.2.2.1; have := a.2.1; omega
      positivity
    · have := W4.form_height (K : ℤ) (p.1 : ℤ) (p.2 : ℤ) (by exact_mod_cast a.1)
        (by exact_mod_cast a.2.1) (by exact_mod_cast a.2.2.1) (by exact_mod_cast a.2.2.2)
      simpa [F] using this
    · infer_instance
    · exact ⟨1, fun x y _ => Subsingleton.elim x y⟩
  · intro f hf g hg h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
    rw [key p hp q hq h]
