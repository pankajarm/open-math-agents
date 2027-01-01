import OMAStatements.S_arxiv_2611_08796_c2
import Mathlib

namespace Mk
open OMA.S_arxiv_2611_08796_c2

section alg
variable (s : ℂ)

lemma xz : gen s 0 * gen s 2 = (s ^ 2)⁻¹ • (gen s 2 * gen s 0) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • gen s 1 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.r12_23 (s := s))
  simp only [map_mul, map_add, map_smul] at h
  exact h
lemma yx : gen s 1 * gen s 0 = (s ^ 2)⁻¹ • (gen s 0 * gen s 1) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • gen s 2 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.r13_12 (s := s))
  simp only [map_mul, map_add, map_smul] at h
  exact h
lemma zy : gen s 2 * gen s 1 = (s ^ 2)⁻¹ • (gen s 1 * gen s 2) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • gen s 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.r23_13 (s := s))
  simp only [map_mul, map_add, map_smul] at h
  exact h

variable {s} (hs : s ≠ 0)
include hs

lemma zx : gen s 2 * gen s 0 = (s ^ 2) • (gen s 0 * gen s 2) +
    (-(s * (s ^ 2 - (s ^ 2)⁻¹))) • gen s 1 := by
  rw [xz]
  match_scalars <;> field_simp <;> ring

omit hs in
lemma yx' (t : T s) : gen s 1 * (gen s 0 * t) = (s ^ 2)⁻¹ • (gen s 0 * (gen s 1 * t)) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • (gen s 2 * t) := by
  rw [← mul_assoc, yx, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
omit hs in
lemma zy' (t : T s) : gen s 2 * (gen s 1 * t) = (s ^ 2)⁻¹ • (gen s 1 * (gen s 2 * t)) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • (gen s 0 * t) := by
  rw [← mul_assoc, zy, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
lemma zx' (t : T s) : gen s 2 * (gen s 0 * t) = (s ^ 2) • (gen s 0 * (gen s 2 * t)) +
    (-(s * (s ^ 2 - (s ^ 2)⁻¹))) • (gen s 1 * t) := by
  rw [← mul_assoc, zx hs, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]

lemma zyx : gen s 2 * gen s 1 * gen s 0 = (s ^ 2)⁻¹ • (gen s 0 * gen s 1 * gen s 2) +
    (s⁻¹ * (s ^ 2 - (s ^ 2)⁻¹)) • (gen s 0 ^ 2 - gen s 1 ^ 2 + gen s 2 ^ 2) := by
  simp only [mul_assoc, pow_two, yx, yx', zy, zy', zx hs, zx' hs, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> field_simp <;> ring

noncomputable def cas (s : ℂ) : T s := s⁻¹ • (gen s 0 * gen s 1 * gen s 2) - (s ^ 2)⁻¹ • gen s 0 ^ 2 -
    s ^ 2 • gen s 1 ^ 2 - (s ^ 2)⁻¹ • gen s 2 ^ 2

lemma cas_gen (i : Fin 3) : cas s * gen s i = gen s i * cas s := by
  fin_cases i <;>
  · simp only [cas, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_assoc, pow_two, yx, yx', zy, zy',
      zx hs, zx' hs, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp <;> ring

end alg

lemma ind {s : ℂ} (P : T s → Prop) (hc : ∀ c : ℂ, P (algebraMap ℂ _ c)) (hg : ∀ i, P (gen s i))
    (ha : ∀ t u, P t → P u → P (t + u)) (hm : ∀ t u, P t → P u → P (t * u)) : ∀ t, P t := by
  intro t
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel s) t
  induction f using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact hc c
  | grade1 i => exact hg i
  | mul a b h1 h2 => rw [map_mul]; exact hm _ _ h1 h2
  | add a b h1 h2 => rw [map_add]; exact ha _ _ h1 h2

lemma cas_central {s : ℂ} (hs : s ≠ 0) (t : T s) : cas s * t = t * cas s := by
  induction t using ind with
  | hc c => exact (Algebra.commutes c _).symm
  | hg i => exact cas_gen hs i
  | ha t u h1 h2 => rw [mul_add, add_mul, h1, h2]
  | hm t u h1 h2 => rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]

/-! The opposite algebra with conjugated scalars, which carries the adjoint. -/
def Tw (s : ℂ) : Type := (T s)ᵐᵒᵖ
noncomputable instance (s : ℂ) : Ring (Tw s) := inferInstanceAs (Ring (T s)ᵐᵒᵖ)
noncomputable instance (s : ℂ) : Algebra ℂ (Tw s) :=
  ((algebraMap ℂ (T s)ᵐᵒᵖ).comp (starRingEnd ℂ)).toAlgebra' fun c x =>
    Algebra.commutes (R := ℂ) (A := (T s)ᵐᵒᵖ) (starRingEnd ℂ c) x

noncomputable def toTw {s : ℂ} (t : T s) : Tw s := MulOpposite.op t
noncomputable def ofTw {s : ℂ} (t : Tw s) : T s := MulOpposite.unop t
lemma toTw_mul {s : ℂ} (t u : T s) : toTw t * toTw u = toTw (u * t) := rfl
lemma toTw_add {s : ℂ} (t u : T s) : toTw t + toTw u = toTw (t + u) := rfl
lemma toTw_smul {s : ℂ} (c : ℂ) (t : T s) : c • toTw t = toTw ((starRingEnd ℂ c) • t) := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes (starRingEnd ℂ c) t]
  rfl

lemma exists_adj {s : ℂ} (hs : s ≠ 0) (hc : starRingEnd ℂ s = s⁻¹) : ∃ σ : T s → T s, IsAdjoint σ := by
  let f : FreeAlgebra ℂ (Fin 3) →ₐ[ℂ] Tw s := FreeAlgebra.lift ℂ fun i => toTw (gen s i)
  have hf : ∀ i, f (FreeAlgebra.ι ℂ i) = toTw (gen s i) := fun i => FreeAlgebra.lift_ι_apply _ _
  have hrel : ∀ ⦃a b⦄, Rel s a b → f a = f b := by
    intro a b h
    cases h with
    | r12_23 =>
      simp only [map_mul, map_add, map_smul, hf, toTw_mul, toTw_smul, toTw_add]
      congr 1
      simp only [map_mul, map_sub, map_inv₀, map_pow, hc]
      rw [zx hs]
      match_scalars <;> field_simp <;> ring
    | r13_12 =>
      simp only [map_mul, map_add, map_smul, hf, toTw_mul, toTw_smul, toTw_add]
      congr 1
      simp only [map_mul, map_sub, map_inv₀, map_pow, hc]
      rw [yx]
      match_scalars <;> field_simp <;> ring
    | r23_13 =>
      simp only [map_mul, map_add, map_smul, hf, toTw_mul, toTw_smul, toTw_add]
      congr 1
      simp only [map_mul, map_sub, map_inv₀, map_pow, hc]
      rw [zy]
      match_scalars <;> field_simp <;> ring
  let g : T s →ₐ[ℂ] Tw s := RingQuot.liftAlgHom ℂ ⟨f, hrel⟩
  refine ⟨fun t => ofTw (g t), ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_one]; rfl
  · intro t u; rw [map_add]; rfl
  · intro c t
    rw [map_smul]
    exact congrArg ofTw (toTw_smul c (ofTw (g t)))
  · intro t u; rw [map_mul]; rfl
  · intro i
    have : g (gen s i) = toTw (gen s i) := by
      rw [← hf]; exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _
    change ofTw (g (gen s i)) = _
    rw [this]; rfl

lemma adj_unique {s : ℂ} {σ τ : T s → T s} (h1 : IsAdjoint σ) (h2 : IsAdjoint τ) : σ = τ := by
  funext t
  induction t using ind with
  | hc c => rw [Algebra.algebraMap_eq_smul_one, h1.map_smul, h2.map_smul, h1.map_one, h2.map_one]
  | hg i => rw [h1.map_gen, h2.map_gen]
  | ha t u e1 e2 => rw [h1.map_add, h2.map_add, e1, e2]
  | hm t u e1 e2 => rw [h1.map_mul, h2.map_mul, e1, e2]

/-! A representation on functions on `ℤ²` that separates the four monomials. -/
abbrev Fn := ℤ × ℤ → ℂ

noncomputable def shift (w : ℂ) (a b : ℤ) : Module.End ℂ Fn where
  toFun f p := w ^ (a * p.2 - b * p.1) * f (p.1 + a, p.2 + b) +
    w ^ (-(a * p.2 - b * p.1)) * f (p.1 - a, p.2 - b)
  map_add' f g := by funext p; simp; ring
  map_smul' c f := by funext p; simp; ring

lemma shift_apply (w : ℂ) (a b : ℤ) (f : Fn) (p : ℤ × ℤ) : shift w a b f p =
    w ^ (a * p.2 - b * p.1) * f (p.1 + a, p.2 + b) +
    w ^ (-(a * p.2 - b * p.1)) * f (p.1 - a, p.2 - b) := rfl

noncomputable def ops (s : ℂ) : Fin 3 → Module.End ℂ Fn :=
  ![shift s⁻¹ 1 0, shift s⁻¹ 1 1, shift s⁻¹ 0 1]

lemma exists_rep {s : ℂ} (hs : s ≠ 0) :
    ∃ ρ : T s →ₐ[ℂ] Module.End ℂ Fn, ∀ i, ρ (gen s i) = ops s i := by
  let f : FreeAlgebra ℂ (Fin 3) →ₐ[ℂ] Module.End ℂ Fn := FreeAlgebra.lift ℂ (ops s)
  have hf : ∀ i, f (FreeAlgebra.ι ℂ i) = ops s i := fun i => FreeAlgebra.lift_ι_apply _ _
  have hrel : ∀ ⦃a b⦄, Rel s a b → f a = f b := by
    intro a b h
    cases h <;>
    · simp only [map_mul, map_add, map_smul, hf]
      refine LinearMap.ext fun g => funext fun ⟨m, n⟩ => ?_
      simp only [ops, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift_apply]
      ring_nf
      simp only [zpow_add₀ (inv_ne_zero hs), zpow_sub₀ (inv_ne_zero hs), zpow_neg, zpow_one, inv_zpow,
        inv_inv]
      have h1 := zpow_ne_zero m hs
      have h2 := zpow_ne_zero n hs
      field_simp
      ring
  refine ⟨RingQuot.liftAlgHom ℂ ⟨f, hrel⟩, fun i => ?_⟩
  rw [← hf]; exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

lemma indep {s : ℂ} (hs : s ≠ 0) (h4 : s ^ 4 + 1 ≠ 0) (r1 r2 r3 r4 : ℂ)
    (h : r1 • (gen s 0 * gen s 1 * gen s 2) + r2 • gen s 0 ^ 2 + r3 • gen s 1 ^ 2 + r4 • gen s 2 ^ 2 = 0) :
    r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_rep hs
  have h' := congrArg ρ h
  simp only [map_add, map_smul, map_mul, map_pow, hρ, map_zero] at h'
  have key : ∀ f : Fn, r1 * (s ^ 3 * (f (2, 2) + f (-2, -2)) +
      s⁻¹ * (f (2, 0) + f (-2, 0) + f (0, 2) + f (0, -2) + 2 * f (0, 0))) +
      r2 * (f (2, 0) + f (-2, 0) + 2 * f (0, 0)) + r3 * (f (2, 2) + f (-2, -2) + 2 * f (0, 0)) +
      r4 * (f (0, 2) + f (0, -2) + 2 * f (0, 0)) = 0 := by
    intro f
    have e := congrFun (LinearMap.congr_fun h' f) (0, 0)
    simp only [ops, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, Module.End.mul_apply, LinearMap.add_apply, pow_two,
      LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift_apply,
      LinearMap.zero_apply, Pi.zero_apply] at e
    norm_num at e
    rw [← e]
    have e2 : ∀ k : ℕ, s ^ (k : ℤ) = s ^ k := fun k => zpow_natCast s k
    field_simp
    ring
  have k1 := key (Pi.single (2, 0) 1)
  have k2 := key (Pi.single (2, 2) 1)
  have k3 := key (Pi.single (0, 2) 1)
  have k4 := key (Pi.single (0, 0) 1)
  simp [Pi.single_apply] at k1 k2 k3 k4
  have h1 : r1 * (s ^ 4 + 1) = 0 := by
    field_simp at k1 k3 k4
    linear_combination (-1/2 : ℂ) * k4 + k1 + k3 + s * k2
  have h2 : r1 = 0 := (mul_eq_zero.1 h1).resolve_right h4
  subst h2
  simp at k1 k2 k3
  exact ⟨rfl, k1, k2, k3⟩

/-! Scalars. -/
lemma qpow_ne (θ b : ℝ) : qpow θ b ≠ 0 := Complex.exp_ne_zero _
lemma qpow_conj (θ b : ℝ) : starRingEnd ℂ (qpow θ b) = (qpow θ b)⁻¹ := by
  unfold qpow
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_neg]
  congr 1; ring
lemma qpow_add (θ a b : ℝ) : qpow θ (a + b) = qpow θ a * qpow θ b := by
  unfold qpow
  rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma qpow_neg (θ a : ℝ) : qpow θ (-a) = (qpow θ a)⁻¹ := by
  unfold qpow
  rw [← Complex.exp_neg]; congr 1; push_cast; ring
lemma qpow_half_sq (θ : ℝ) : qpow θ (1 / 2) ^ 2 = qpow θ 1 := by
  rw [pow_two, ← qpow_add]; norm_num
lemma qpow_sub_inv (θ b : ℝ) : qpow θ b - (qpow θ b)⁻¹ = 2 * (Real.sin (b * θ) : ℝ) * Complex.I := by
  rw [← qpow_neg]
  unfold qpow
  rw [Complex.exp_mul_I, Complex.exp_mul_I, neg_mul, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_sin]
  ring

lemma sin_case {θ b : ℝ} (e : ℝ) (he : e = 1 ∨ e = -1) (hθ : θ ≠ 0) (h1 : |θ| < Real.pi / 2)
    (h2 : |b * θ| < Real.pi / 2)
    (h : qpow θ b - (qpow θ b)⁻¹ = qpow θ e - (qpow θ e)⁻¹) : b = e := by
  rw [qpow_sub_inv, qpow_sub_inv] at h
  have h3 : Real.sin (b * θ) = Real.sin (e * θ) := by
    have := mul_right_cancel₀ Complex.I_ne_zero h
    have := mul_left_cancel₀ two_ne_zero this
    exact_mod_cast this
  rw [abs_lt] at h1 h2
  have h4 : b * θ = e * θ := by
    apply Real.injOn_sin _ _ h3
    · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rcases he with rfl | rfl
      · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  exact mul_right_cancel₀ hθ h4

lemma half_case {θ b : ℝ} (hθ : θ ≠ 0) (h1 : |θ| < Real.pi / 2) (h2 : |b * θ| < Real.pi / 2)
    (h : (qpow θ b)⁻¹ * (qpow θ 1)⁻¹ = qpow θ b) : b = -1 / 2 := by
  have h3 : qpow θ (2 * b + 1) = 1 := by
    have h5 : qpow θ (2 * b + 1) = qpow θ b * (qpow θ b * qpow θ 1) := by
      rw [← qpow_add, ← qpow_add]; congr 1; ring
    rw [h5]
    nth_rewrite 1 [← h]
    have := qpow_ne θ b
    have := qpow_ne θ 1
    field_simp
  unfold qpow at h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
  have h4 : (2 * b + 1) * θ = n * (2 * Real.pi) := by
    have : (((2 * b + 1) * θ : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
  rw [abs_lt] at h1 h2
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    have h5 : (n : ℝ) < 1 := by nlinarith [h1.2, h2.2]
    have h6 : (-1 : ℝ) < n := by nlinarith [h1.1, h2.1]
    have h7 : n < 1 := by exact_mod_cast h5
    have h8 : -1 < n := by exact_mod_cast h6
    omega
  rw [hn0] at h4
  simp at h4
  rcases h4 with h4 | h4
  · linarith
  · exact absurd h4 hθ

lemma adj_markov {θ : ℝ} (β : Fin 4 → ℝ) {σ : T (qpow θ (1 / 2)) → T (qpow θ (1 / 2))}
    (hσ : IsAdjoint σ) (r1 r2 r3 r4 k : ℂ)
    (hk : k = (qpow θ (1 / 2))⁻¹ * (qpow θ (1 / 2) ^ 2 - (qpow θ (1 / 2) ^ 2)⁻¹))
    (h1 : r1 = (qpow θ (β 0))⁻¹ * (qpow θ (1 / 2) ^ 2)⁻¹ - qpow θ (β 0))
    (h2 : r2 = (qpow θ (β 0))⁻¹ * k + (qpow θ (β 1) - (qpow θ (β 1))⁻¹))
    (h3 : r3 = -((qpow θ (β 0))⁻¹ * k) + (qpow θ (β 2) - (qpow θ (β 2))⁻¹))
    (h4 : r4 = (qpow θ (β 0))⁻¹ * k + (qpow θ (β 3) - (qpow θ (β 3))⁻¹)) :
    σ (markov θ β) - markov θ β =
      r1 • (gen (qpow θ (1 / 2)) 0 * gen (qpow θ (1 / 2)) 1 * gen (qpow θ (1 / 2)) 2) +
      r2 • gen (qpow θ (1 / 2)) 0 ^ 2 + r3 • gen (qpow θ (1 / 2)) 1 ^ 2 +
      r4 • gen (qpow θ (1 / 2)) 2 ^ 2 := by
  have hsub : ∀ t u, σ (t - u) = σ t - σ u := by
    intro t u
    have : t - u = t + (-1 : ℂ) • u := by module
    rw [this, hσ.map_add, hσ.map_smul]
    simp only [map_neg, map_one]
    module
  have hσm : σ (markov θ β) = (qpow θ (β 0))⁻¹ • (gen (qpow θ (1 / 2)) 2 * gen (qpow θ (1 / 2)) 1 *
      gen (qpow θ (1 / 2)) 0) - (qpow θ (β 1))⁻¹ • gen (qpow θ (1 / 2)) 0 ^ 2 -
      (qpow θ (β 2))⁻¹ • gen (qpow θ (1 / 2)) 1 ^ 2 - (qpow θ (β 3))⁻¹ • gen (qpow θ (1 / 2)) 2 ^ 2 := by
    simp only [markov, hsub, hσ.map_smul, hσ.map_mul, hσ.map_gen, pow_two, qpow_conj, mul_assoc]
  rw [hσm, zyx (qpow_ne θ (1 / 2)), ← hk, h1, h2, h3, h4]
  unfold markov
  module

lemma markov_eq (θ : ℝ) : markov θ ![-1 / 2, -1, 1, -1] = cas (qpow θ (1 / 2)) := by
  have e1 : qpow θ (-1 / 2) = (qpow θ (1 / 2))⁻¹ := by rw [← qpow_neg]; congr 1; ring
  have e2 : qpow θ (-1) = (qpow θ (1 / 2) ^ 2)⁻¹ := by rw [qpow_neg, qpow_half_sq]
  unfold markov cas
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, e2, qpow_half_sq]

lemma self_iff {θ : ℝ} (hθ : θ ≠ 0) (h1 : |θ| < Real.pi / 2) (β : Fin 4 → ℝ)
    (h2 : ∀ j, |β j * θ| < Real.pi / 2) {σ : T (qpow θ (1 / 2)) → T (qpow θ (1 / 2))}
    (hσ : IsAdjoint σ) : σ (markov θ β) = markov θ β ↔ β = ![-1 / 2, -1, 1, -1] := by
  have hs := qpow_ne θ (1 / 2)
  have hq := qpow_ne θ 1
  have hk : qpow θ (1 / 2) * ((qpow θ (1 / 2))⁻¹ * (qpow θ (1 / 2) ^ 2 - (qpow θ (1 / 2) ^ 2)⁻¹)) =
      qpow θ 1 - (qpow θ 1)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, qpow_half_sq]
  have hhalf : (qpow θ (-1 / 2))⁻¹ = qpow θ (1 / 2) := by rw [← qpow_neg]; congr 1; ring
  constructor
  · intro h
    have h3 := adj_markov β hσ _ _ _ _ _ rfl rfl rfl rfl rfl
    rw [h, sub_self] at h3
    have h4 : qpow θ (1 / 2) ^ 4 + 1 ≠ 0 := by
      intro h5
      have h6 : qpow θ 1 * qpow θ 1 = -1 := by
        rw [← qpow_half_sq]; linear_combination h5
      have h7 := congrArg Complex.re h6
      rw [← qpow_add] at h7
      unfold qpow at h7
      rw [Complex.exp_ofReal_mul_I_re] at h7
      have h8 : Real.cos ((1 + 1) * θ) = 2 * Real.cos θ ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      rw [h8] at h7
      have h9 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.1 h1 |> fun h => ⟨by linarith [h.1], h.2⟩)
      simp at h7
      nlinarith
    obtain ⟨e1, e2, e3, e4⟩ := indep hs h4 _ _ _ _ h3.symm
    rw [qpow_half_sq] at e1
    have b0 := half_case hθ h1 (h2 0) (sub_eq_zero.1 e1)
    rw [b0, hhalf, hk] at e2 e3 e4
    have hm : qpow θ (-1) - (qpow θ (-1))⁻¹ = -(qpow θ 1 - (qpow θ 1)⁻¹) := by
      rw [qpow_neg, inv_inv]; ring
    have b1 := sin_case (-1) (Or.inr rfl) hθ h1 (h2 1) (by rw [hm]; linear_combination e2)
    have b2 := sin_case 1 (Or.inl rfl) hθ h1 (h2 2) (by linear_combination e3)
    have b3 := sin_case (-1) (Or.inr rfl) hθ h1 (h2 3) (by rw [hm]; linear_combination e4)
    funext j
    fin_cases j
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  · rintro rfl
    rw [← sub_eq_zero, adj_markov _ hσ 0 0 0 0 _ rfl]
    · simp
    · simp only [Matrix.cons_val_zero]
      rw [hhalf, qpow_half_sq, ← qpow_neg, ← qpow_add]
      rw [sub_eq_zero.2]; congr 1; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hhalf, hk, qpow_neg, inv_inv]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      rw [hhalf, hk]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      rw [hhalf, hk, qpow_neg, inv_inv]; ring

end Mk

open Mk OMA.S_arxiv_2611_08796_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_08796_c2.main := by
  refine ⟨fun θ => ?_, fun θ hθ h1 β h2 σ hσ => ⟨self_iff hθ h1 β h2 hσ, fun h t => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := exists_adj (qpow_ne θ (1 / 2)) (qpow_conj θ (1 / 2))
    exact ⟨σ, hσ, fun τ hτ => adj_unique hτ hσ⟩
  · rw [(self_iff hθ h1 β h2 hσ).1 h, markov_eq]
    exact cas_central (qpow_ne θ (1 / 2)) t
