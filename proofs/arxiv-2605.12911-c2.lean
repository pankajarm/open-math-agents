import OMAStatements.S_arxiv_2605_12911_c2
import Mathlib

namespace VogelCl

open OMA.S_arxiv_2605_12911_c2 Finset

variable {N : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- The data that determine the relations: `π r s ∈ 𝔤` represents the functional `y ↦ y r s`. -/
structure Rep (𝔤 : LieSubalgebra ℂ (Mat N)) (c : ℂ) (π : Fin N → Fin N → Mat N) : Prop where
  mem : ∀ r s, π r s ∈ 𝔤
  rep : ∀ y ∈ 𝔤, ∀ r s, c * (y * π r s).trace = y r s

theorem bilin_exists {𝔤 : LieSubalgebra ℂ (Mat N)} {c : ℂ} {π} (h : Rep 𝔤 c π) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : Module.Basis ι ℂ 𝔤) (e' : ι → 𝔤), DualBases 𝔤 c e e' := by
  let B : LinearMap.BilinForm ℂ 𝔤 := LinearMap.mk₂ ℂ (fun x y => c * (x.1 * y.1).trace)
    (by intro x y z; simp [add_mul, mul_add]) (by intro a x y; simp; ring)
    (by intro x y z; simp [mul_add]) (by intro a x y; simp; ring)
  have hs : ∀ x y, B x y = B y x := fun x y => by
    change c * (x.1 * y.1).trace = c * (y.1 * x.1).trace
    rw [Matrix.trace_mul_comm]
  have hl : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    ext r s
    exact (h.rep x.1 x.2 r s).symm.trans (hx ⟨π r s, h.mem r s⟩)
  have hB : B.Nondegenerate := ⟨hl, fun y hy => hl y fun x => (hs y x).trans (hy x)⟩
  let b := Module.finBasis ℂ 𝔤
  refine ⟨_, inferInstance, inferInstance, b, B.dualBasis hB b, fun i j => ?_⟩
  refine (LinearMap.BilinForm.apply_dualBasis_left hB b i j).trans ?_
  simp [eq_comm]

section
variable {𝔤 : LieSubalgebra ℂ (Mat N)} {c : ℂ} {π : Fin N → Fin N → Mat N} (h : Rep 𝔤 c π)
  {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℂ 𝔤) (e' : ι → 𝔤) (hd : DualBases 𝔤 c e e')
include h hd

omit h hd [DecidableEq ι] in
theorem srepr (x : 𝔤) : ∑ j, e.repr x j • (e j).1 = x.1 := by
  have := congrArg 𝔤.toSubmodule.subtype (e.sum_repr x)
  rw [map_sum] at this
  exact this

omit h in
theorem expand (x : 𝔤) : ∑ k, (c * ((e' k).1 * x.1).trace) • (e k).1 = x.1 := by
  have h1 : ∀ k, c * ((e' k).1 * x.1).trace = e.repr x k := by
    intro k
    rw [← srepr e x, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    have : ∀ j, c * ((e' k).1 * (e.repr x j • (e j).1)).trace = e.repr x j * (if k = j then 1 else 0) := by
      intro j; rw [← hd k j]; simp; ring
    rw [sum_congr rfl fun j _ => this j]
    simp
  simp only [h1]
  exact srepr e x

theorem tensor (p q r s : Fin N) : ∑ k, (e k).1 p q * (e' k).1 r s = π r s p q := by
  have : _ = π r s p q := congrFun (congrFun (expand e e' hd ⟨π r s, h.mem r s⟩) p) q
  rw [← this, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [h.rep (e' k).1 (e' k).2 r s, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem dim : (Module.finrank ℂ 𝔤 : ℂ) = c * ∑ r, ∑ s, π r s s r := by
  rw [Module.finrank_eq_card_basis e]
  have h1 : (Fintype.card ι : ℂ) = ∑ k, c * ((e' k).1 * (e k).1).trace := by
    rw [sum_congr rfl (fun k _ => (hd k k).trans (if_pos rfl))]; simp
  rw [h1, ← mul_sum]
  congr 1
  simp only [← tensor h e e' hd, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun k _ => mul_comm _ _

theorem split (T : Ten N) (a b c' d : Fin N) :
    splitCasimir (fun k => (e k).1) (fun k => (e' k).1) T a b c' d =
      ∑ p, ∑ r, (π c' r a p * T p b r d - π r d a p * T p b c' r - π c' r p b * T a p r d + π r d p b * T a p c' r) := by
  simp only [← tensor h e e' hd, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  unfold splitCasimir
  simp only [Finset.sum_apply]
  rw [sum_congr rfl (fun p _ => sum_comm), sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [adAd, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, mul_sub, sub_mul, mul_sum, sum_mul,
    sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun x i => (e' k).1 c' x * ((e k).1 a i * T i b x d)),
    sum_comm (f := fun x i => (e' k).1 c' x * (T a i x d * (e k).1 i b)),
    sum_comm (f := fun x i => (e k).1 a i * T i b c' x * (e' k).1 x d),
    sum_comm (f := fun x i => T a i c' x * (e k).1 i b * (e' k).1 x d)]
  have e1 : ∀ i x, (e' k).1 c' x * ((e k).1 a i * T i b x d) = (e k).1 a i * (e' k).1 c' x * T i b x d := by intros; ring
  have e2 : ∀ i x, (e' k).1 c' x * (T a i x d * (e k).1 i b) = (e k).1 i b * (e' k).1 c' x * T a i x d := by intros; ring
  have e3 : ∀ i x, (e k).1 a i * T i b c' x * (e' k).1 x d = (e k).1 a i * (e' k).1 x d * T i b c' x := by intros; ring
  have e4 : ∀ i x, T a i c' x * (e k).1 i b * (e' k).1 x d = (e k).1 i b * (e' k).1 x d * T a i c' x := by intros; ring
  simp only [e1, e2, e3, e4]
  ring

theorem cas (x : 𝔤) (a b : Fin N) : (∑ k, ⁅e k, ⁅e' k, x⁆⁆ : 𝔤).1 a b =
    ∑ p, ∑ q, (π p q a p * x.1 q b - π q b a p * x.1 p q - π a p q b * x.1 p q + π p q q b * x.1 a p) := by
  simp only [← tensor h e e' hd, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  have : (∑ k, ⁅e k, ⁅e' k, x⁆⁆ : 𝔤).1 a b = ∑ k, (⁅(e k).1, ⁅(e' k).1, x.1⁆⁆ : Mat N) a b := by
    rw [← Matrix.sum_apply]
    congr 2
    simp
  rw [this, sum_congr rfl (fun p _ => sum_comm), sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, mul_sub, sub_mul, mul_sum, sum_mul,
    sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun x_1 i => x.1 a i * (e' k).1 i x_1 * (e k).1 x_1 b),
    sum_comm (f := fun x_1 i => (e' k).1 a i * x.1 i x_1 * (e k).1 x_1 b)]
  have e1 : ∀ i j, (e k).1 a i * ((e' k).1 i j * x.1 j b) = (e k).1 a i * (e' k).1 i j * x.1 j b := by intros; ring
  have e2 : ∀ i j, (e k).1 a i * (x.1 i j * (e' k).1 j b) = (e k).1 a i * (e' k).1 j b * x.1 i j := by intros; ring
  have e3 : ∀ i j, (e' k).1 a i * x.1 i j * (e k).1 j b = (e k).1 j b * (e' k).1 a i * x.1 i j := by intros; ring
  have e4 : ∀ i j, x.1 a i * (e' k).1 i j * (e k).1 j b = (e k).1 j b * (e' k).1 i j * x.1 a i := by intros; ring
  simp only [e1, e2, e3, e4]
  ring

end

/-! ### `sl N` -/

noncomputable def dl (i j : Fin N) : ℂ := if i = j then 1 else 0

theorem dl_comm (i j : Fin N) : dl i j = dl j i := by unfold dl; simp [eq_comm]
theorem dl_self (i : Fin N) : dl i i = 1 := if_pos rfl
theorem sdl (i : Fin N) (f : Fin N → ℂ) : ∑ j, dl i j * f j = f i := by simp [dl]
theorem sdl' (i : Fin N) (f : Fin N → ℂ) : ∑ j, dl j i * f j = f i := by simp [dl]
theorem dl_sum : ∑ j : Fin N, dl j j = (N : ℂ) := by simp [dl]

noncomputable def psl (r s : Fin N) : Mat N := fun p q => dl p s * dl q r - (N : ℂ)⁻¹ * dl p q * dl r s
noncomputable def pso (r s : Fin N) : Mat N := fun p q => dl p s * dl q r - dl p r * dl q s

theorem mem_sl (x : Mat N) : x ∈ LieAlgebra.SpecialLinear.sl (Fin N) ℂ ↔ x.trace = 0 := Iff.rfl

theorem rep_sl (hN : 2 ≤ N) : Rep (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) 1 psl where
  mem r s := by
    have : (N : ℂ) ≠ 0 := by norm_cast; omega
    rw [mem_sl]
    simp only [Matrix.trace, Matrix.diag, psl, sum_sub_distrib, sdl', ← sum_mul, ← mul_sum, dl_sum]
    rw [inv_mul_cancel₀ this, dl_comm s r]; ring
  rep y hy r s := by
    rw [mem_sl] at hy
    have h1 : ∀ i, ∑ j, y i j * psl r s j i = (∑ j, dl j s * y i j) * dl i r - (∑ j, dl j i * y i j) * ((N : ℂ)⁻¹ * dl r s) := by
      intro i
      simp only [psl, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, h1, sdl', sum_sub_distrib, ← sum_mul]
    have h2 : ∑ i, y i i = 0 := hy
    rw [h2]
    have : ∀ i, y i s * dl i r = dl i r * y i s := fun i => mul_comm _ _
    simp [this, sdl']

theorem rep_so : Rep (LieAlgebra.Orthogonal.so (Fin N) ℂ) (1 / 2) pso where
  mem r s := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext p q
    simp only [Matrix.transpose_apply, Matrix.neg_apply, pso]; ring
  rep y hy r s := by
    rw [LieAlgebra.Orthogonal.mem_so] at hy
    have h1 : ∀ i, ∑ j, y i j * pso r s j i = (∑ j, dl j s * y i j) * dl i r - (∑ j, dl j r * y i j) * dl i s := by
      intro i
      simp only [pso, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h2 : ∀ i, y i s * dl i r = dl i r * y i s := fun i => mul_comm _ _
    have h3 : ∀ i, y i r * dl i s = dl i s * y i r := fun i => mul_comm _ _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, h1, sdl', sum_sub_distrib, h2, h3]
    have := congrFun (congrFun hy r) s
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this]; ring

/-- `Ψ` for `sl N`. -/
noncomputable def L1 (T : Ten N) : Ten N := fun a b c d =>
  T c b a d + T a d c b - dl a d * ∑ j, T j b c j - dl b c * ∑ j, T a j j d
/-- `Ψ` for `so N`. -/
noncomputable def L2 (T : Ten N) : Ten N := fun a b c d =>
  L1 T a b c d + T d b c a + T a c b d - dl a c * ∑ j, T j b j d - dl b d * ∑ j, T a j c j

theorem split_sl (T : Ten N) (a b c d : Fin N) :
    ∑ p, ∑ r, (psl c r a p * T p b r d - psl r d a p * T p b c r - psl c r p b * T a p r d + psl r d p b * T a p c r)
      = L1 T a b c d := by
  have h1 : ∀ p r, (psl c r a p * T p b r d - psl r d a p * T p b c r - psl c r p b * T a p r d + psl r d p b * T a p c r)
    = dl a r * (dl p c * T p b r d) - dl a d * (dl p r * T p b c r) - dl b c * (dl p r * T a p r d) + dl b r * (dl p d * T a p c r)
     - (N:ℂ)⁻¹ * (dl a p * (dl c r * T p b r d)) + (N:ℂ)⁻¹ * (dl a p * (dl r d * T p b c r))
     + (N:ℂ)⁻¹ * (dl p b * (dl c r * T a p r d)) - (N:ℂ)⁻¹ * (dl p b * (dl r d * T a p c r)) := by
    intro p r; simp only [psl]; ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sdl, sdl']
  unfold L1; ring

theorem split_so (T : Ten N) (a b c d : Fin N) :
    ∑ p, ∑ r, (pso c r a p * T p b r d - pso r d a p * T p b c r - pso c r p b * T a p r d + pso r d p b * T a p c r)
      = L2 T a b c d := by
  have h1 : ∀ p r, (pso c r a p * T p b r d - pso r d a p * T p b c r - pso c r p b * T a p r d + pso r d p b * T a p c r)
    = dl a r * (dl p c * T p b r d) - dl a d * (dl p r * T p b c r) - dl b c * (dl p r * T a p r d) + dl b r * (dl p d * T a p c r)
     - dl a c * (dl p r * T p b r d) + dl a r * (dl p d * T p b c r) + dl b r * (dl p c * T a p r d)
     - dl b d * (dl p r * T a p c r) := by
    intro p r; simp only [pso]; ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sdl]
  simp only [sdl']
  unfold L2 L1; ring

theorem L1_add (S T : Ten N) : L1 (S + T) = L1 S + L1 T := by
  funext a b c d; simp only [L1, Pi.add_apply, sum_add_distrib]; ring
theorem L1_smul (x : ℂ) (T : Ten N) : L1 (x • T) = x • L1 T := by
  funext a b c d; simp only [L1, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring
theorem L2_add (S T : Ten N) : L2 (S + T) = L2 S + L2 T := by
  funext a b c d; simp only [L2, L1, Pi.add_apply, sum_add_distrib]; ring
theorem L2_smul (x : ℂ) (T : Ten N) : L2 (x • T) = x • L2 T := by
  funext a b c d; simp only [L2, L1, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring

theorem L1_zero : L1 (0 : Ten N) = 0 := by
  funext a b c d; simp [L1]

theorem quart_sl (T : Ten N) (h1 : ∀ c d, ∑ a, T a a c d = 0) (h2 : ∀ a b c d, T a b c d = T c d a b) (t : ℂ) (ht : t = N)
    (T₁ T₂ T₃ : Ten N) (e1 : T₁ = L1 T + (2 * t) • T) (e2 : T₂ = L1 T₁ + t • T₁) (e3 : T₃ = L1 T₂ + (2:ℂ) • T₂) :
    L1 T₃ + (-2 : ℂ) • T₃ = 0 := by
  let M : Fin N → Fin N → ℂ := fun b c => ∑ j, T j b c j
  let m : ℂ := ∑ j, M j j
  have hM : ∀ a d, ∑ j, T a j j d = M d a := fun a d => sum_congr rfl fun j _ => h2 _ _ _ _
  have h1' : ∀ a b, ∑ c, T a b c c = 0 := fun a b => by rw [← h1 a b]; exact sum_congr rfl fun j _ => h2 _ _ _ _
  let Q : Ten N := fun a b c d => T c b a d
  let K : Ten N := fun a b c d => dl a d * M b c + dl b c * M d a
  let K' : Ten N := fun a b c d => dl a b * M d c + dl c d * M b a
  let G : Ten N := fun a b c d => m * (dl a d * dl b c)
  let G' : Ten N := fun a b c d => m * (dl a b * dl c d)
  have t0 : L1 T = (2:ℂ) • Q + (-1:ℂ) • K := by
    funext a b c d
    have : T a d c b = T c b a d := h2 _ _ _ _
    simp only [L1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Q, K, hM, this]
    change _ - dl a d * M b c - _ = _
    ring
  have t1 : L1 Q = (2:ℂ) • T := by
    funext a b c d
    have : T c d a b = T a b c d := (h2 _ _ _ _).symm
    simp only [L1, Pi.smul_apply, smul_eq_mul, Q, this, h1, h1']
    ring
  have t2 : L1 K = (2:ℂ) • K' + (-t) • K + (-2:ℂ) • G := by
    funext a b c d
    have s1 : ∑ j, (dl j j * M b c + dl b c * M j j) = t * M b c + dl b c * m := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, dl_sum, ht]
    have s2 : ∑ j, (dl a d * M j j + dl j j * M d a) = t * M d a + dl a d * m := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, dl_sum, ht]; ring
    simp only [L1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, K, K', G, s1, s2, dl_comm b a, dl_comm d c, dl_comm c b, dl_comm d a]
    ring
  have t3 : L1 K' = 0 := by
    funext a b c d
    have s1 : ∑ j, (dl j b * M j c + dl c j * M b j) = 2 * M b c := by
      rw [sum_add_distrib, sdl', sdl]; ring
    have s2 : ∑ j, (dl a j * M d j + dl j d * M j a) = 2 * M d a := by
      rw [sum_add_distrib, sdl', sdl]; ring
    simp only [L1, K', s1, s2, dl_comm c b, dl_comm d a, Pi.zero_apply]
    ring
  have t4 : L1 G = (2:ℂ) • G' + (-2 * t) • G := by
    funext a b c d
    have s1 : ∑ j : Fin N, m * (dl j j * dl b c) = m * (t * dl b c) := by
      rw [← mul_sum, ← sum_mul, dl_sum, ht]
    have s2 : ∑ j : Fin N, m * (dl a d * dl j j) = m * (t * dl a d) := by
      rw [← mul_sum, ← mul_sum, dl_sum, ht]; ring
    simp only [L1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, G, G', s1, s2, dl_comm b a, dl_comm d c, dl_comm c b, dl_comm d a]
    ring
  have t5 : L1 G' = 0 := by
    funext a b c d
    have s1 : ∑ j, m * (dl j b * dl c j) = m * dl c b := by rw [← mul_sum, sdl']
    have s2 : ∑ j, m * (dl a j * dl j d) = m * dl a d := by rw [← mul_sum, sdl]
    simp only [L1, G', s1, s2, dl_comm c b, Pi.zero_apply]
    ring
  subst e1 e2 e3
  simp only [L1_add, L1_smul, t0, t1, t2, t3, t4, t5, smul_zero, add_zero, L1_zero]
  module

theorem quart_so (T : Ten N) (h1 : ∀ a b c d, T a b c d = - T b a c d) (h2 : ∀ a b c d, T a b c d = T c d a b) (n : ℂ) (hn : n = N)
    (T₁ T₂ T₃ : Ten N) (e1 : T₁ = L2 T + (2 * (n - 2)) • T) (e2 : T₂ = L2 T₁ + (n - 4) • T₁) (e3 : T₃ = L2 T₂ + (4:ℂ) • T₂) :
    L2 T₃ + (-2 : ℂ) • T₃ = 0 := by
  have h1' : ∀ a b c d, T a b c d = - T a b d c := fun a b c d => by rw [h2, h1, h2 d c]
  let R : Fin N → Fin N → ℂ := fun b d => ∑ j, T j b j d
  let s : ℂ := ∑ j, R j j
  have hR : ∀ b d, R b d = R d b := fun b d => sum_congr rfl fun j _ => h2 _ _ _ _
  have r1 : ∀ b c, ∑ j, T j b c j = - R b c := fun b c => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => h1' _ _ _ _
  have r2 : ∀ a d, ∑ j, T a j j d = - R a d := fun b c => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => h1 _ _ _ _
  have r3 : ∀ a c, ∑ j, T a j c j = R a c := fun b c => sum_congr rfl fun j _ => by rw [h1, h1', neg_neg]
  let E : Ten N := fun a b c d => T a c b d - T a d b c
  let K : Ten N := fun a b c d => dl a c * R b d - dl a d * R b c + dl b d * R a c - dl b c * R a d
  let G : Ten N := fun a b c d => s * (dl a c * dl b d - dl a d * dl b c)
  have t0 : L2 T = (2:ℂ) • E + (-1:ℂ) • K := by
    funext a b c d
    have a1 : T c b a d = - T a d b c := by rw [h2, h1']
    have a2 : T a d c b = - T a d b c := h1' _ _ _ _
    have a3 : T d b c a = T a c b d := by rw [h1, h1', neg_neg, h2]; 
    simp only [L2, L1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, E, K, r1, r2, r3, a1, a2, a3]
    change _ - dl a c * R b d - _ = _
    ring
  have t1 : L2 E = (4:ℂ) • T + (-2:ℂ) • E + (-1:ℂ) • K := by
    funext a b c d
    have z2 : ∀ i j, ∑ k, T k k i j = 0 := fun i j => sum_eq_zero fun k _ => by linear_combination (1/2) * h1 k k i j
    have z3 : ∀ i j, ∑ k, T i j k k = 0 := fun i j => sum_eq_zero fun k _ => by linear_combination (1/2) * h1' i j k k
    have s1 : ∑ j, E j b c j = - R b c := by
      simp only [E, sum_sub_distrib, r1, z2, hR c b]; ring
    have s2 : ∑ j, E a j j d = - R a d := by
      simp only [E, sum_sub_distrib, r2, z3]; ring
    have s3 : ∑ j, E j b j d = R b d := by
      simp only [E, sum_sub_distrib, r1, z2, hR d b]; ring
    have s4 : ∑ j, E a j c j = R a c := by
      simp only [E, sum_sub_distrib, r2, z3]; ring
    have f1 : T c a b d = - T a c b d := h1 _ _ _ _
    have f2 : T c d b a = - T a b c d := by rw [h1', h2]
    have f3 : T a c d b = - T a c b d := h1' _ _ _ _
    have f4 : T a b d c = - T a b c d := h1' _ _ _ _
    have f5 : T d c b a = T a b c d := by rw [h1, f2, neg_neg]
    have f6 : T d a b c = - T a d b c := h1 _ _ _ _
    have f7 : T a d c b = - T a d b c := h1' _ _ _ _
    simp only [L2, L1, s1, s2, s3, s4]
    simp only [E, K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f1, f2, f3, f4, f5, f6, f7]
    ring
  have t2 : L2 K = (-(n - 4)) • K + (-2:ℂ) • G := by
    funext a b c d
    have s1 : ∑ j, K j b c j = (2 - n) * R b c - s * dl b c := by
      simp only [K, sum_add_distrib, sum_sub_distrib, sdl, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
      change _ - _ + _ - dl b c * s = _
      ring
    have s2 : ∑ j, K a j j d = (2 - n) * R a d - s * dl a d := by
      simp only [K, sum_add_distrib, sum_sub_distrib, sdl, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
      change _ - dl a d * s + _ - _ = _
      ring
    have s3 : ∑ j, K j b j d = (n - 2) * R b d + s * dl b d := by
      simp only [K, sum_add_distrib, sum_sub_distrib, sdl, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
      change _ - _ + dl b d * s - _ = _
      ring
    have s4 : ∑ j, K a j c j = (n - 2) * R a c + s * dl a c := by
      simp only [K, sum_add_distrib, sum_sub_distrib, sdl, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
      change dl a c * s - _ + _ - _ = _
      ring
    simp only [L2, L1, s1, s2, s3, s4]
    simp only [K, G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dl_comm c a, dl_comm d a, dl_comm d b, dl_comm c b,
      dl_comm b a, dl_comm d c, hR c a, hR d a, hR d b, hR c b, hR b a, hR d c]
    ring
  have t3 : L2 G = (-2 * (n - 2)) • G := by
    funext a b c d
    have s1 : ∑ j, G j b c j = s * (dl b c - n * dl b c) := by
      simp only [G, sum_sub_distrib, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
    have s2 : ∑ j, G a j j d = s * (dl a d - n * dl a d) := by
      simp only [G, sum_sub_distrib, sdl, ← mul_sum, dl_sum, ← hn]; ring
    have s3 : ∑ j, G j b j d = s * (n * dl b d - dl b d) := by
      simp only [G, sum_sub_distrib, sdl', ← sum_mul, ← mul_sum, dl_sum, ← hn]
    have s4 : ∑ j, G a j c j = s * (n * dl a c - dl a c) := by
      simp only [G, sum_sub_distrib, sdl, ← mul_sum, dl_sum, ← hn]; ring
    simp only [L2, L1, s1, s2, s3, s4]
    simp only [G, Pi.smul_apply, smul_eq_mul, dl_comm c a, dl_comm d a, dl_comm d b, dl_comm c b,
      dl_comm b a, dl_comm d c]
    ring
  subst e1 e2 e3
  simp only [L2_add, L2_smul, t0, t1, t2, t3]
  module

theorem all_sl (hN : 2 ≤ N) : VogelRelations (LieAlgebra.SpecialLinear.sl (Fin N) ℂ) 1 (-2) 2 N := by
  have h := rep_sl hN
  have hN0 : (N : ℂ) ≠ 0 := by norm_cast; omega
  refine ⟨bilin_exists h, ?_, ?_⟩
  · obtain ⟨ι, _, _, e, e', hd⟩ := bilin_exists h
    rw [dim h e e' hd]
    have : ∑ r : Fin N, ∑ s, psl r s s r = (N:ℂ) ^ 2 - 1 := by
      have h1 : ∀ r s : Fin N, psl r s s r = 1 - (N:ℂ)⁻¹ * (dl r s * dl s r) := fun r s => by
        simp only [psl, dl_self]; ring
      simp only [h1, sum_sub_distrib, ← mul_sum, sdl, dl_self]
      simp [hN0]; ring
    rw [this]; ring
  · intro ι _ _ e e' hd
    refine ⟨fun x => Subtype.ext ?_, fun T hT => ?_⟩
    · ext a b
      rw [cas h e e' hd]
      have hx : ∑ i, x.1 i i = 0 := (mem_sl x.1).mp x.2
      have h1 : ∀ p q, (psl p q a p * x.1 q b - psl q b a p * x.1 p q - psl a p q b * x.1 p q + psl p q q b * x.1 a p) =
          dl a q * (dl p p * x.1 q b) - dl a b * (dl p q * x.1 p q) - dl a b * (dl p q * x.1 p q)
          + dl q q * (dl p b * x.1 a p) - (N:ℂ)⁻¹ * (dl a p * (dl p q * x.1 q b)) + (N:ℂ)⁻¹ * (dl a p * (dl q b * x.1 p q))
          + (N:ℂ)⁻¹ * (dl a p * (dl q b * x.1 p q)) - (N:ℂ)⁻¹ * (dl p q * (dl q b * x.1 a p)) := by
        intro p q; simp only [psl, dl_comm b p, dl_comm q p, dl_comm q a, dl_comm b a, dl_comm p a]; ring
      simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sdl, sdl', hx, ← sum_mul, dl_sum]
      change _ = (2 * (-2 + 2 + (N:ℂ))) * x.1 a b
      ring
    · have hs : ∀ S, splitCasimir (fun k => (e k).1) (fun k => (e' k).1) S = L1 S := fun S => by
        funext a b c d; rw [split h e e' hd, split_sl]
      simp only [hs]
      refine quart_sl T (fun c d => (mem_sl _).mp (hT.1 c d)) hT.2 N rfl _ _ _ ?_ rfl rfl
      congr 2; ring

theorem all_so : VogelRelations (LieAlgebra.Orthogonal.so (Fin N) ℂ) (1 / 2) (-2) 4 (N - 4) := by
  have h := rep_so (N := N)
  refine ⟨bilin_exists h, ?_, ?_⟩
  · obtain ⟨ι, _, _, e, e', hd⟩ := bilin_exists h
    rw [dim h e e' hd]
    have : ∑ r : Fin N, ∑ s, pso r s s r = (N:ℂ) ^ 2 - N := by
      have h1 : ∀ r s : Fin N, pso r s s r = 1 - (dl r s * dl s r) := fun r s => by
        simp only [pso, dl_self, dl_comm s r]; ring
      simp only [h1, sum_sub_distrib, sdl, dl_self]
      simp; ring
    rw [this]; ring
  · intro ι _ _ e e' hd
    refine ⟨fun x => Subtype.ext ?_, fun T hT => ?_⟩
    · ext a b
      rw [cas h e e' hd]
      have hy : ∀ i j, x.1 j i = - x.1 i j := fun i j =>
        congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ x.1).mp x.2) i) j
      have hx : ∀ i, x.1 i i = 0 := fun i => by linear_combination (1/2) * hy i i
      have h1 : ∀ p q, (pso p q a p * x.1 q b - pso q b a p * x.1 p q - pso a p q b * x.1 p q + pso p q q b * x.1 a p) =
          dl a q * (dl p p * x.1 q b) - dl a b * (dl p q * x.1 p q) - dl a b * (dl p q * x.1 p q)
          + dl q q * (dl p b * x.1 a p) - dl a p * (dl p q * x.1 q b) + dl a q * (dl p b * x.1 p q)
          + dl a q * (dl p b * x.1 p q) - dl p q * (dl q b * x.1 a p) := by
        intro p q; simp only [pso, dl_comm b p, dl_comm q p, dl_comm q a, dl_comm b a, dl_comm p a, dl_comm b q]; ring
      simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sdl, sdl', hx, ← sum_mul, dl_sum, sum_const_zero]
      change _ = (2 * (-2 + 4 + ((N:ℂ) - 4))) * x.1 a b
      simp only [hy a b]
      ring
    · have hs : ∀ S, splitCasimir (fun k => (e k).1) (fun k => (e' k).1) S = L2 S := fun S => by
        funext a b c d; rw [split h e e' hd, split_so]
      simp only [hs]
      refine quart_so T (fun a b c d => ?_) hT.2 N rfl _ _ _ ?_ rfl rfl
      · exact congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ _).mp (hT.1 c d)) b) a
      · congr 2; ring

end VogelCl

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911_c2.main :=
  ⟨fun _ hN => VogelCl.all_sl hN, fun _ => VogelCl.all_so⟩
