import OMAStatements.S_arxiv_2009_07614_c2
import Mathlib

namespace Triang

section formal
variable {V M G : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] [AddCommGroup G]
  (K : V →ₗ[ℚ] V →ₗ[ℚ] M)

/-- alternating form -/
def E (v w : V) : M := K v w - K w v

def phi (xy xz yz : V) : M := E K xz xy + E K xy yz + E K yz xz

def D (ab ac ad bc bd cd : V) : M := E K (ac + bd - (bc + ad)) (ab + cd - (bc + ad))

lemma D_phi (ab ac ad bc bd cd : V) :
    D K ab ac ad bc bd cd = phi K ab ac bc - phi K cd ad ac - phi K ad bd ab + phi K cd bd bc := by
  simp only [D, phi, E, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; abel

lemma five (ab ac ad ae bc bd be cd ce de : V) :
    D K bc bd be cd ce de - D K ac ad ae cd ce de + D K ab ad ae bd be de - D K ab ac ae bc be ce
      + D K ab ac ad bc bd cd = 0 := by
  simp only [D_phi]; simp only [phi, E]; abel

lemma D_swap (ab ac ad bc bd cd : V) : D K ab bc bd ac ad cd = - D K ab ac ad bc bd cd := by
  simp only [D, E, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]; abel

variable (γ : G → V)

def p (x y : G) : V := γ (x + y) + γ (x - y)

variable {γ} (hγ : ∀ x, γ (-x) = γ x)
include hγ

lemma p_symm (x y : G) : p γ x y = p γ y x := by
  unfold p; rw [add_comm x y, ← neg_sub y x, hγ]

lemma p_neg_right (x y : G) : p γ x (-y) = p γ x y := by
  unfold p; rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm]

lemma p_neg_left (x y : G) : p γ (-x) y = p γ x y := by
  rw [p_symm hγ, p_neg_right hγ, p_symm hγ]

variable [Fintype G]

omit hγ in
lemma anti {s t : G → V} (e : G ≃ G) (h1 : ∀ x, s (e x) = t x) (h2 : ∀ x, t (e x) = s x) :
    ∑ x, E K (s x) (t x) = 0 := by
  have h : ∑ x, E K (s x) (t x) = - ∑ x, E K (s x) (t x) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h1, h2]; simp [E]
  have h2' : (2 : ℚ) • ∑ x, E K (s x) (t x) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.1 h2').resolve_left (by norm_num)

omit hγ in
lemma sum_E_left (f : G → V) (v : V) : ∑ x, E K (f x) v = E K (∑ x, f x) v := by
  simp [E, Finset.sum_sub_distrib]

omit hγ in
lemma sum_E_right (f : G → V) (v : V) : ∑ x, E K v (f x) = E K v (∑ x, f x) := by
  simp [E, Finset.sum_sub_distrib]

omit hγ in
lemma E_add_left (a b c : V) : E K (a + b) c = E K a c + E K b c := by simp [E]; abel

omit hγ in
lemma E_add_right (a b c : V) : E K a (b + c) = E K a b + E K a c := by simp [E]; abel

omit hγ in
lemma E_swap (a b : V) : E K a b + E K b a = 0 := by simp [E]

omit hγ in
lemma sum_shift (y : G) : ∑ x, γ (x + y) = ∑ x, γ x := Equiv.sum_comp (Equiv.addRight y) γ

omit hγ in
lemma sum_refl (y : G) : ∑ x, γ (y - x) = ∑ x, γ x := Equiv.sum_comp (Equiv.subLeft y) γ

omit hγ in
lemma sum_p (y : G) : ∑ x, p γ x y = ∑ x, γ x + ∑ x, γ x := by
  unfold p
  rw [Finset.sum_add_distrib, sum_shift]
  congr 1
  simpa [sub_eq_add_neg] using sum_shift (γ := γ) (-y)

lemma sum_phi (y z : G) : ∑ x, phi K (p γ x y) (p γ x z) (p γ y z) = 0 := by
  unfold phi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_E_left, sum_E_right, sum_p, sum_p, add_assoc, E_swap, add_zero]
  have e : ∀ x, E K (p γ x z) (p γ x y) = E K (γ (x + z)) (γ (x + y)) + E K (γ (x + z)) (γ (x - y))
      + (E K (γ (x - z)) (γ (x + y)) + E K (γ (x - z)) (γ (x - y))) := fun x => by
    unfold p; rw [E_add_left, E_add_right, E_add_right]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have k : ∀ a b : G, ∑ x, E K (γ (x + a)) (γ (x + b)) = 0 := fun a b =>
    anti K (Equiv.subLeft (-a - b)) (fun x => by
      rw [← hγ]; congr 1; simp only [Equiv.subLeft_apply]; abel) (fun x => by
      rw [← hγ]; congr 1; simp only [Equiv.subLeft_apply]; abel)
  have k1 := k z y
  have k2 := k z (-y)
  have k3 := k (-z) y
  have k4 := k (-z) (-y)
  simp only [← sub_eq_add_neg] at k2 k3 k4
  rw [k1, k2, k3, k4]; simp

/-- `D` of four group elements -/
def DG (γ : G → V) (a b c d : G) : M := D K (p γ a b) (p γ a c) (p γ a d) (p γ b c) (p γ b d) (p γ c d)

lemma sum_DG_last (a b c : G) :
    ∑ d, DG K γ a b c d = (Fintype.card G : ℚ) • phi K (p γ a b) (p γ a c) (p γ b c) := by
  unfold DG
  simp only [D_phi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1' : ∑ d, phi K (p γ c d) (p γ a d) (p γ a c) = 0 := by
    rw [← sum_phi K hγ c a]
    exact Finset.sum_congr rfl fun d _ => by rw [p_symm hγ c d, p_symm hγ a d, p_symm hγ a c]
  have h2' : ∑ d, phi K (p γ a d) (p γ b d) (p γ a b) = 0 := by
    rw [← sum_phi K hγ a b]
    exact Finset.sum_congr rfl fun d _ => by rw [p_symm hγ a d, p_symm hγ b d]
  have h3' : ∑ d, phi K (p γ c d) (p γ b d) (p γ b c) = 0 := by
    rw [← sum_phi K hγ c b]
    exact Finset.sum_congr rfl fun d _ => by rw [p_symm hγ c d, p_symm hγ b d, p_symm hγ b c]
  rw [h1', h2', h3']
  simp [Nat.cast_smul_eq_nsmul]

lemma sum_DG_pair (α β z t : G) : ∑ x, DG K γ (α + x) (β + x) z t = 0 := by
  have h : ∑ x, DG K γ (α + x) (β + x) z t = - ∑ x, DG K γ (α + x) (β + x) z t := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft (-α - β))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : α + (Equiv.subLeft (-α - β)) x = -(β + x) := by simp only [Equiv.subLeft_apply]; abel
    have e2 : β + (Equiv.subLeft (-α - β)) x = -(α + x) := by simp only [Equiv.subLeft_apply]; abel
    rw [e1, e2]
    unfold DG
    simp only [p_neg_left hγ, p_neg_right hγ]
    rw [p_symm hγ (β + x) (α + x), D_swap]
  have h2' : (2 : ℚ) • ∑ x, DG K γ (α + x) (β + x) z t = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
  exact (smul_eq_zero.1 h2').resolve_left (by norm_num)

def psi (A B C : V) : M := E K A B + E K B C + E K C A

lemma sum_phi_line (hodd : Odd (Fintype.card G)) (a b : G) :
    ∑ x, phi K (p γ x (b + x)) (p γ x (a - x)) (p γ (b + x) (a - x)) =
      (Fintype.card G : ℚ) • psi K (γ a) (γ b) (γ (a + b)) := by
  have hco : (Nat.card G).Coprime 2 := by rw [Nat.card_eq_fintype_card]; exact hodd.coprime_two_right
  let dbl : G ≃ G := nsmulCoprime hco
  have hdbl : ∀ x, dbl x = x + x := fun x => by simp [dbl, two_nsmul]
  have e : ∀ x, phi K (p γ x (b + x)) (p γ x (a - x)) (p γ (b + x) (a - x)) =
      psi K (γ a) (γ b) (γ (a + b)) +
      ((E K (γ a) (γ (dbl x + b)) + E K (γ (dbl x + b)) (γ (a - (dbl x + b))) + E K (γ (a - (dbl x + b))) (γ a)) +
       (E K (γ (a - dbl x)) (γ b) + E K (γ b) (γ ((a - dbl x) - b)) + E K (γ ((a - dbl x) - b)) (γ (a - dbl x))) +
       (E K (γ (a - dbl x)) (γ (a + b - (a - dbl x))) + E K (γ (a + b - (a - dbl x))) (γ (a + b))
         + E K (γ (a + b)) (γ (a - dbl x)))) := by
    intro x
    have q1 : p γ x (b + x) = γ b + γ (dbl x + b) := by
      unfold p; rw [hdbl, show x - (b + x) = -b by abel, hγ, add_comm]; congr 2; abel
    have q2 : p γ x (a - x) = γ a + γ (a - dbl x) := by
      unfold p; rw [hdbl, show x - (a - x) = -(a - (x + x)) by abel, hγ]; congr 2; abel
    have q3 : p γ (b + x) (a - x) = γ (a + b) + γ (a - (dbl x + b)) := by
      unfold p; rw [hdbl, show (b + x) - (a - x) = -(a - (x + x + b)) by abel, hγ]; congr 2; abel
    rw [q1, q2, q3, show a - dbl x - b = a - (dbl x + b) by abel, show a + b - (a - dbl x) = dbl x + b by abel]
    unfold phi psi
    simp only [E_add_left, E_add_right]; abel
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have z1 : ∑ x, (E K (γ a) (γ (dbl x + b)) + E K (γ (dbl x + b)) (γ (a - (dbl x + b))) + E K (γ (a - (dbl x + b))) (γ a)) = 0 := by
    refine (Equiv.sum_comp (dbl.trans (Equiv.addRight b))
      (fun s => E K (γ a) (γ s) + E K (γ s) (γ (a - s)) + E K (γ (a - s)) (γ a))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_E_right, sum_E_left, sum_refl,
      anti K (s := γ) (t := fun x => γ (a - x)) (Equiv.subLeft a) (fun x => rfl) (fun x => by simp), add_zero, E_swap]
  have z2 : ∑ x, (E K (γ (a - dbl x)) (γ b) + E K (γ b) (γ ((a - dbl x) - b)) + E K (γ ((a - dbl x) - b)) (γ (a - dbl x))) = 0 := by
    refine (Equiv.sum_comp (dbl.trans (Equiv.subLeft a))
      (fun s => E K (γ s) (γ b) + E K (γ b) (γ (s - b)) + E K (γ (s - b)) (γ s))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_E_right, sum_E_left]
    have h1 : ∑ x, γ (x - b) = ∑ x, γ x := by simpa [sub_eq_add_neg] using sum_shift (γ := γ) (-b)
    rw [h1, E_swap, zero_add]
    exact anti K (Equiv.subLeft b) (fun x => by rw [← hγ]; congr 1; simp) (fun x => by rw [← hγ]; congr 1; simp)
  have z3 : ∑ x, (E K (γ (a - dbl x)) (γ (a + b - (a - dbl x))) + E K (γ (a + b - (a - dbl x))) (γ (a + b))
         + E K (γ (a + b)) (γ (a - dbl x))) = 0 := by
    refine (Equiv.sum_comp (dbl.trans (Equiv.subLeft a))
      (fun s => E K (γ s) (γ (a + b - s)) + E K (γ (a + b - s)) (γ (a + b)) + E K (γ (a + b)) (γ s))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_E_right, sum_E_left, sum_refl,
      anti K (s := γ) (t := fun x => γ (a + b - x)) (Equiv.subLeft (a + b)) (fun x => rfl) (fun x => by simp), zero_add, E_swap]
  rw [z1, z2, z3]
  simp [Nat.cast_smul_eq_nsmul]

theorem triangulation (hodd : Odd (Fintype.card G)) (a b : G) :
    (Fintype.card G : ℚ) • psi K (γ a) (γ b) (γ (a + b)) = ∑ x, DG K γ 0 x (a - x) (b + x) := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity
  have h1 : ∑ x, ∑ y, DG K γ x (b + x) (a - x) y =
      (Fintype.card G : ℚ) • (Fintype.card G : ℚ) • psi K (γ a) (γ b) (γ (a + b)) := by
    rw [← sum_phi_line K hγ hodd, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => sum_DG_last K hγ _ _ _
  have h2 : ∀ y, ∑ x, DG K γ x (b + x) (a - x) y = ∑ x, DG K γ 0 x (a - x) (b + x) := by
    intro y
    have f5 : ∀ x, DG K γ x (b + x) (a - x) y = DG K γ 0 x (a - x) (b + x)
        + (DG K γ (b + x) (-a + x) 0 y - DG K γ (0 + x) (-a + x) 0 y + DG K γ (0 + x) (b + x) 0 y) := by
      intro x
      have f := five K (p γ 0 x) (p γ 0 (b + x)) (p γ 0 (a - x)) (p γ 0 y) (p γ x (b + x)) (p γ x (a - x)) (p γ x y)
        (p γ (b + x) (a - x)) (p γ (b + x) y) (p γ (a - x) y)
      have e0 : -a + x = -(a - x) := by abel
      unfold DG
      rw [e0]
      simp only [p_neg_left hγ, p_neg_right hγ, zero_add]
      rw [p_symm hγ (b + x) 0, p_symm hγ (a - x) 0, p_symm hγ x 0, p_symm hγ (a - x) (b + x)]
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at f
      rw [← f]
      simp only [D, E, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      abel
    simp only [f5]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_DG_pair K hγ, sum_DG_pair K hγ,
      sum_DG_pair K hγ]
    simp
  rw [Finset.sum_comm] at h1
  simp only [h2, Finset.sum_const, Finset.card_univ] at h1
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h1
  exact (smul_right_injective M hn h1).symm

end formal

open OMA.S_arxiv_2009_07614_c2 TensorProduct

section field
variable {F : Type} [Field F]

/-- class of a unit -/
noncomputable def cl (x : Fˣ) : UnitsQ F := (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul x

lemma sym_unit (x : Fˣ) : sym (x : F) = ExteriorAlgebra.ι ℚ (cl x) := by
  unfold sym cl; rw [dif_neg x.ne_zero]; simp

lemma cl_mul (x y : Fˣ) : cl (x * y) = cl x + cl y := by unfold cl; rw [ofMul_mul, tmul_add]

lemma cl_pow (x : Fˣ) (n : ℕ) : cl (x ^ n) = (n : ℚ) • cl x := by
  induction n with
  | zero => simp [cl]
  | succ k ih => rw [pow_succ, cl_mul, ih]; push_cast; rw [add_smul, one_smul]

lemma cl_div (x y : Fˣ) : cl (x / y) = cl x - cl y := by
  have := cl_mul (x / y) y
  rw [div_mul_cancel] at this; rw [this]; abel

lemma cl_of_pow {x y : Fˣ} {m : ℕ} (hm : 0 < m) (h : x ^ m = y ^ m) : cl x = cl y := by
  have := congrArg cl h
  rw [cl_pow, cl_pow] at this
  exact smul_right_injective _ (show (m : ℚ) ≠ 0 by positivity) this

end field

lemma ιanti {V : Type*} [AddCommGroup V] [Module ℚ V] (v w : V) :
    ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w = - (ExteriorAlgebra.ι ℚ w * ExteriorAlgebra.ι ℚ v) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)

/-- half the wedge product -/
noncomputable def Kw (V : Type*) [AddCommGroup V] [Module ℚ V] : V →ₗ[ℚ] V →ₗ[ℚ] ExteriorAlgebra ℚ V :=
  (1 / 2 : ℚ) • (LinearMap.mul ℚ (ExteriorAlgebra ℚ V)).compl₁₂ (ExteriorAlgebra.ι ℚ) (ExteriorAlgebra.ι ℚ)

lemma E_Kw {V : Type*} [AddCommGroup V] [Module ℚ V] (v w : V) :
    E (Kw V) v w = ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w := by
  unfold E Kw
  simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  rw [ιanti w v, smul_neg, sub_neg_eq_add, ← add_smul]; norm_num

lemma delta_eq {F G : Type} [Field F] [AddCommGroup G] {w : G → F} {g : G → Fˣ} (h : IsDivisionValueSystem w g)
    (b c d : G) : δ w b c d = DG (Kw (UnitsQ F)) (fun x => cl (g x)) 0 b c d := by
  obtain ⟨-, hinj, m, hm, hev, hu⟩ := h
  have hγ : ∀ x, cl (g (-x)) = cl (g x) := fun x => cl_of_pow hm (hev x)
  have hw : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y ∧ x ≠ -y → w x - w y ≠ 0 := fun x y hx hy hxy h0 => by
    rcases hinj x y hx hy (sub_eq_zero.1 h0) with e | e
    · exact hxy.1 e
    · exact hxy.2 e
  have hcl : ∀ b c d : G, Distinct4 b c d → ∃ U : Fˣ, (U : F) = u w b c d ∧
      cl U = cl (g c) + cl (g c) + (cl (g (d + b)) + cl (g (d - b))) - (cl (g (c + b)) + cl (g (c - b)) + (cl (g d) + cl (g d))) := by
    intro b c d hD
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hD
    have n1 : w d - w b ≠ 0 := fun e => hw b d h1 h3 h5 (by linear_combination -e)
    have n2 : w c - w b ≠ 0 := fun e => hw b c h1 h2 h4 (by linear_combination -e)
    obtain ⟨U, hU⟩ : ∃ U : Fˣ, (U : F) = u w b c d := ⟨Units.mk0 _ (show u w b c d ≠ 0 from div_ne_zero n1 n2), rfl⟩
    refine ⟨U, hU, ?_⟩
    have e := cl_of_pow (x := U) (y := (g c ^ 2 * g (d + b) * g (d - b)) / (g (c + b) * g (c - b) * g d ^ 2)) hm
      (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hU]; exact hu b c d hD))
    rw [e, cl_div, cl_mul, cl_mul, cl_mul, cl_mul, cl_pow, cl_pow]
    push_cast
    rw [two_smul, two_smul]; abel
  by_cases hD : Distinct4 b c d
  · unfold δ
    rw [if_pos hD]
    obtain ⟨U, hU, cU⟩ := hcl b c d hD
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hD
    have hD' : Distinct4 c b d := ⟨h2, h1, h3, ⟨h4.1.symm, fun e => h4.2 (by rw [e, neg_neg])⟩, h6, h5⟩
    obtain ⟨U', hU', cU'⟩ := hcl c b d hD'
    have hone : 1 - u w b c d = u w c b d := by
      have n2 : w c - w b ≠ 0 := fun e => hw b c h1 h2 h4 (by linear_combination -e)
      have n3 : w b - w c ≠ 0 := fun e => n2 (by linear_combination -e)
      unfold u; field_simp; ring
    rw [hone, ← hU, ← hU', sym_unit, sym_unit, ← E_Kw]
    unfold DG D p
    congr 1
    · rw [cU]
      simp only [zero_add, zero_sub, hγ]
      rw [add_comm b d, ← neg_sub d b, hγ, add_comm b c, ← neg_sub c b, hγ]
    · rw [cU']
      simp only [zero_add, zero_sub, hγ]
      rw [add_comm c d, ← neg_sub d c, hγ]
  · unfold δ
    rw [if_neg hD]
    symm
    have pn := p_neg_right (γ := fun x => cl (g x)) hγ
    have pnl := p_neg_left (γ := fun x => cl (g x)) hγ
    have ps := p_symm (γ := fun x => cl (g x)) hγ
    unfold Distinct4 at hD
    have hc : b = 0 ∨ c = 0 ∨ d = 0 ∨ b = c ∨ b = -c ∨ b = d ∨ b = -d ∨ c = d ∨ c = -d := by tauto
    have z : ∀ x y : UnitsQ F, (x = 0 ∨ y = 0 ∨ x = y) → E (Kw (UnitsQ F)) x y = 0 := by
      rintro x y (rfl | rfl | rfl) <;> simp [E]
    unfold DG D
    apply z
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; abel
    · right; left; rw [ps b 0]; abel
    · right; right; rw [ps b 0, ps c 0]; abel
    · right; right; rfl
    · right; right; rw [pn, pnl]
    · right; left; rw [ps c b]; abel
    · right; left; rw [pn, pnl, ps c d]; abel
    · left; abel
    · left; rw [pn, pn]; abel

end Triang

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07614_c2.main := by
  intro F G _ _ _ hodd w g h a b c habc
  have hn : (Fintype.card G : ℚ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    positivity
  obtain ⟨m, hm, hev, -⟩ := h.2.2
  have hγ : ∀ x, Triang.cl (g (-x)) = Triang.cl (g x) := fun x => Triang.cl_of_pow hm (hev x)
  have hc : Triang.cl (g (a + b)) = Triang.cl (g c) := by
    rw [← hγ]; congr 2; rw [← sub_eq_zero, ← neg_eq_zero, ← habc]; abel
  have ht := Triang.triangulation (Triang.Kw _) (γ := fun x => Triang.cl (g x)) hγ hodd a b
  simp only [← Triang.delta_eq h] at ht
  have key : OMA.S_arxiv_2009_07614_c2.sym (g a : F) * OMA.S_arxiv_2009_07614_c2.sym (g b : F)
      + OMA.S_arxiv_2009_07614_c2.sym (g b : F) * OMA.S_arxiv_2009_07614_c2.sym (g c : F)
      + OMA.S_arxiv_2009_07614_c2.sym (g c : F) * OMA.S_arxiv_2009_07614_c2.sym (g a : F) =
        (1 / (Fintype.card G : ℚ)) • ∑ x : G, OMA.S_arxiv_2009_07614_c2.δ w x (a - x) (b + x) := by
    rw [← ht, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
    unfold Triang.psi
    simp only [Triang.E_Kw, Triang.sym_unit, hc]
  refine ⟨key, ?_⟩
  rw [← key]
  simp only [Triang.sym_unit, Triang.cl_div, map_sub]
  generalize Triang.cl (g a) = A
  generalize Triang.cl (g b) = B
  generalize Triang.cl (g c) = C
  have sA := ExteriorAlgebra.ι_sq_zero (R := ℚ) A
  have sB := ExteriorAlgebra.ι_sq_zero (R := ℚ) B
  have ab := Triang.ιanti A B
  have bc := Triang.ιanti B C
  have ca := Triang.ιanti C A
  generalize ExteriorAlgebra.ι ℚ A = x at *
  generalize ExteriorAlgebra.ι ℚ B = y at *
  generalize ExteriorAlgebra.ι ℚ C = z at *
  have e1 : x * y * y = 0 := by rw [mul_assoc, sB, mul_zero]
  have e2 : x * y * x = 0 := by rw [ab, neg_mul, mul_assoc, sA, mul_zero, neg_zero]
  have e3 : y * z * y = 0 := by rw [bc, neg_mul, mul_assoc, sB, mul_zero, neg_zero]
  have e4 : z * x * x = 0 := by rw [mul_assoc, sA, mul_zero]
  have e5 : y * z * x = z * x * y := by
    rw [bc, neg_mul, mul_assoc, mul_assoc, ab, mul_neg]
  rw [mul_sub, add_mul, add_mul, add_mul, add_mul, e1, e2, e3, e4, e5]; abel
