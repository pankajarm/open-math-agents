import OMAStatements.S_mo_425596_c2
import Mathlib

namespace K67w7_425596
open OMA.S_mo_425596_c2

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)

private lemma form_add_left (x y z : Fin n → ℝ) : form B (x + y) z = form B x z + form B y z := by
  simp only [form, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma form_add_right (x y z : Fin n → ℝ) : form B x (y + z) = form B x y + form B x z := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma form_smul_left (c : ℝ) (x z : Fin n → ℝ) : form B (c • x) z = c * form B x z := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma form_smul_right (c : ℝ) (x z : Fin n → ℝ) : form B x (c • z) = c * form B x z := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma form_symm (hB : B.PosDef) (x y : Fin n → ℝ) : form B x y = form B y x := by
  rw [form, form, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : B j i = B i j := by simpa using hB.isHermitian.apply i j
  rw [h]; ring

private lemma transl_fin (a : Fin n → ℝ) (L : AffWeight n) :
    (transl B a L).fin = L.fin + L.level • a := rfl

private lemma transl_add (hB : B.PosDef) (a b : Fin n → ℝ) (L : AffWeight n) :
    transl B (a + b) L = transl B a (transl B b L) := by
  have h1 : (transl B (a + b) L).fin = (transl B a (transl B b L)).fin := by
    funext i; simp only [transl, Pi.add_apply]; ring
  have h3 : (transl B (a + b) L).del = (transl B a (transl B b L)).del := by
    change L.del - (form B L.fin (a + b) + L.level * form B (a + b) (a + b) / 2) =
      (L.del - (form B L.fin b + L.level * form B b b / 2)) -
        (form B (L.fin + L.level • b) a + L.level * form B a a / 2)
    simp only [form_add_left, form_add_right, form_smul_left]
    rw [form_symm B hB b a]; ring
  cases h : transl B (a + b) L
  cases h' : transl B a (transl B b L)
  rw [h, h'] at h1 h3
  have h2 : (transl B (a + b) L).level = (transl B a (transl B b L)).level := rfl
  rw [h, h'] at h2
  simp only at h1 h2 h3
  rw [h1, h2, h3]

private lemma transl_zero (L : AffWeight n) : transl B 0 L = L := by
  cases L; simp [transl, form]

private lemma normSq_transl (hB : B.PosDef) (a : Fin n → ℝ) (L : AffWeight n) :
    normSq B (transl B a L) = normSq B L := by
  rw [normSq, transl_fin, normSq]
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, transl]
  rw [form_symm B hB a L.fin]; ring

private lemma term_eq (hB : B.PosDef) (L : AffWeight n) (hk : 0 < L.level) (τ : ℂ) (z : Fin n → ℂ) (u : ℂ)
    (a : Fin n → ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * τ * (normSq B L / (2 * L.level) : ℝ)) *
      expAt τ z u (transl B a L) = Complex.exp (2 * Real.pi * Complex.I * (L.level * u)) *
      thetaTerm B (L.level * τ) (fun i => L.level * z i) (a + fun i => L.fin i / L.level) := by
  have hk' : (L.level : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hv : (fun i => L.fin i / L.level) = L.level⁻¹ • L.fin := by
    funext i; simp [div_eq_inv_mul]
  have hq : L.level * (form B (a + fun i => L.fin i / L.level) (a + fun i => L.fin i / L.level) / 2) =
      normSq B L / (2 * L.level) - (transl B a L).del := by
    rw [hv]
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, transl, normSq]
    rw [form_symm B hB a L.fin]
    field_simp
    ring
  have hs : ∑ i, 2 * Real.pi * Complex.I * (L.level * z i) *
      (((a + fun i => L.fin i / L.level) i : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ∑ i, ((transl B a L).fin i : ℂ) * z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transl, Pi.add_apply]
    push_cast
    field_simp
    ring
  rw [expAt, thetaTerm, ← Complex.exp_sum, hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hq' := congrArg (fun r : ℝ => (r : ℂ)) hq
  simp only [Complex.ofReal_mul, Complex.ofReal_sub] at hq'
  have hl : (transl B a L).level = L.level := rfl
  rw [hl]
  linear_combination (-(2 * Real.pi * Complex.I * τ)) * hq'

private lemma kp_eq (hB : B.PosDef) (L : AffWeight n) (hk : 0 < L.level) (τ : ℂ) (z : Fin n → ℂ) (u : ℂ) :
    kpTheta B L τ z u = Complex.exp (2 * Real.pi * Complex.I * (L.level * u)) *
      shiftedTheta B (fun i => L.fin i / L.level) (L.level * τ) (fun i => L.level * z i) := by
  rw [kpTheta, shiftedTheta, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun a => term_eq B hB L hk τ z u (latt a)

private lemma kp_transl (hB : B.PosDef) (L : AffWeight n) (a : Fin n → ℤ) (τ : ℂ) (z : Fin n → ℂ) (u : ℂ) :
    kpTheta B (transl B (latt a) L) τ z u = kpTheta B L τ z u := by
  rw [kpTheta, kpTheta, normSq_transl B hB]
  have hl : (transl B (latt a) L).level = L.level := rfl
  rw [hl]
  congr 1
  rw [← (Equiv.addRight a).tsum_eq (fun b : Fin n → ℤ => expAt τ z u (transl B (latt b) L))]
  refine tsum_congr fun b => ?_
  rw [← transl_add B hB]
  congr 2
  funext i
  simp [latt]

end K67w7_425596

open OMA.S_mo_425596_c2 K67w7_425596 in
theorem OMA.solution : type_of% @OMA.S_mo_425596_c2.main := by
  intro n B hB
  refine ⟨fun L => ⟨transl_zero B L, fun a b => transl_add B hB a b L, fun a => normSq_transl B hB a L,
    fun a τ z u => kp_transl B hB L a τ z u⟩, fun L hk τ z u _ => ⟨?_, kp_eq B hB L hk τ z u⟩, ?_⟩
  · rw [← summable_mul_left_iff (Complex.exp_ne_zero
      (2 * Real.pi * Complex.I * τ * (normSq B L / (2 * L.level) : ℝ))),
      ← summable_mul_left_iff (Complex.exp_ne_zero (2 * Real.pi * Complex.I * (L.level * u)))
        (f := fun a : Fin n → ℤ => thetaTerm B (L.level * τ) (fun i => L.level * z i)
          (latt a + fun i => L.fin i / L.level))]
    rw [funext fun a : Fin n → ℤ => term_eq B hB L hk τ z u (latt a)]
  · intro μ c τ z u _
    have := kp_eq B hB ⟨μ, 1, c⟩ one_pos τ z u
    simpa using this
