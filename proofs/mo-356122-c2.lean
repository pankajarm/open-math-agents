import OMAStatements.S_mo_356122_c2
import Mathlib

namespace W3_356122
open OMA.S_mo_356122_c2 DihedralGroup

abbrev D := DihedralGroup 4

/-- The affine map `i ↦ ε i + k` data, acting on `D`: rotations `r i ↦ r (ε i)`,
reflections `sr i ↦ sr (ε i + k)`. -/
def act (ε k : ZMod 4) : D → D
  | r i => r (ε * i)
  | sr i => sr (ε * i + k)

/-- `x ∈ D` as an automorphism: `r k ↦ (1, k)`, `sr k ↦ (-1, -k)`. -/
def f : D → D → D
  | r k => act 1 k
  | sr k => act (-1) (-k)

lemma f_mul : ∀ x a b : D, f x (a * b) = f x a * f x b := by decide
lemma f_comp : ∀ x y a : D, f (x * y) a = f x (f y a) := by decide
lemma f_inv : ∀ x a : D, f x⁻¹ (f x a) = a := by decide
lemma f_inv' : ∀ x a : D, f x (f x⁻¹ a) = a := by decide
lemma f_inj : ∀ x y : D, f x (r 1) = f y (r 1) → f x (sr 0) = f y (sr 0) → x = y := by decide
lemma f_surj : ∀ a b : D, a ^ 2 ≠ 1 → a ^ 4 = 1 → b * b = 1 → b * a * b = a⁻¹ →
    ∃ x, f x (r 1) = a ∧ f x (sr 0) = b := by decide
lemma gen : ∀ a : D, ∃ n < 4, a = r 1 ^ n ∨ a = sr 0 * r 1 ^ n := by decide

def Fe (x : D) : MulAut D where
  toFun := f x
  invFun := f x⁻¹
  left_inv := f_inv x
  right_inv := f_inv' x
  map_mul' := f_mul x

def Φ : D →* MulAut D where
  toFun := Fe
  map_one' := by ext a; exact (show ∀ a : D, f 1 a = a by decide) a
  map_mul' x y := by ext a; exact f_comp x y a

lemma aut_ext (σ τ : MulAut D) (h1 : σ (r 1) = τ (r 1)) (h2 : σ (sr 0) = τ (sr 0)) :
    σ = τ := by
  ext a
  obtain ⟨n, -, rfl | rfl⟩ := gen a
  · rw [map_pow, map_pow, h1]
  · rw [map_mul, map_mul, map_pow, map_pow, h1, h2]

lemma Φ_bij : Function.Bijective Φ := by
  refine ⟨fun x y h => f_inj x y ?_ ?_, fun σ => ?_⟩
  · exact DFunLike.congr_fun h (r 1)
  · exact DFunLike.congr_fun h (sr 0)
  · have hr4 : (r 1 : D) ^ 4 = 1 := by decide
    have hr2 : (r 1 : D) ^ 2 ≠ 1 := by decide
    have hs2 : (sr 0 : D) * sr 0 = 1 := by decide
    have hsr : (sr 0 : D) * r 1 * sr 0 = (r 1)⁻¹ := by decide
    obtain ⟨x, hx1, hx2⟩ := f_surj (σ (r 1)) (σ (sr 0))
      (by rw [← map_pow]; exact fun h => hr2 (σ.injective (by rw [h, map_one])))
      (by rw [← map_pow, hr4, map_one])
      (by rw [← map_mul, hs2, map_one])
      (by rw [← map_mul, ← map_mul, hsr, map_inv])
    exact ⟨x, aut_ext _ _ hx1 hx2⟩

/-- Upper unitriangular `3 × 3` matrix over `ZMod 2` with entries `a, c / b` above the diagonal. -/
def mk (a b c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, a, c; 0, 1, b; 0, 0, 1]

lemma mk_mul (a b c a' b' c' : ZMod 2) :
    mk a b c * mk a' b' c' = mk (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma mk_mem (a b c : ZMod 2) :
    ∀ i j : Fin 3, j ≤ i → mk a b c i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mk] at hij ⊢

abbrev T := ZMod 2 × ZMod 2 × ZMod 2

def op (u v : T) : T := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2 + u.1 * v.2.1)

def tr : D → T
  | r k => ![(0, 0, 0), (1, 1, 0), (0, 0, 1), (1, 1, 1)] k
  | sr k => ![(1, 0, 0), (0, 1, 1), (1, 0, 1), (0, 1, 0)] k

lemma tr_mul : ∀ x y : D, tr (x * y) = op (tr x) (tr y) := by decide
lemma tr_one : tr 1 = (0, 0, 0) := by decide
lemma tr_inj : ∀ x y : D, tr x = tr y → x = y := by decide
lemma tr_surj : ∀ u : T, ∃ x : D, tr x = u := by decide

def g (x : D) : Matrix (Fin 3) (Fin 3) (ZMod 2) := mk (tr x).1 (tr x).2.1 (tr x).2.2

lemma g_mul (x y : D) : g (x * y) = g x * g y := by
  unfold g; rw [tr_mul, mk_mul]; rfl

lemma mk_eq {a b c a' b' c' : ZMod 2} (h : mk a b c = mk a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [mk] using congrFun (congrFun h 0) 1
  · simpa [mk] using congrFun (congrFun h 1) 2
  · simpa [mk] using congrFun (congrFun h 0) 2

noncomputable def ψ : D ≃* U 3 2 :=
  MulEquiv.ofBijective
    ({ toFun := fun x => ⟨g x, mk_mem _ _ _⟩
       map_one' := Subtype.ext (by
         change mk (tr 1).1 (tr 1).2.1 (tr 1).2.2 = 1
         rw [tr_one]; ext i j; fin_cases i <;> fin_cases j <;> simp [mk])
       map_mul' := fun x y => Subtype.ext (g_mul x y) } : D →* U 3 2)
    ⟨fun x y h => by
      have h' := mk_eq (congrArg Subtype.val h)
      exact tr_inj x y (Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)), fun M => by
      obtain ⟨x, hx⟩ := tr_surj (M.1 0 1, M.1 1 2, M.1 0 2)
      refine ⟨x, Subtype.ext ?_⟩
      change g x = M.1
      unfold g
      rw [hx]
      have h : ∀ i j : Fin 3, j ≤ i → M.1 i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j := M.2
      ext i j
      by_cases hij : j ≤ i
      · rw [h i j hij]; fin_cases i <;> fin_cases j <;> simp [mk] at hij ⊢
      · fin_cases i <;> fin_cases j <;> simp [mk] at hij ⊢⟩

end W3_356122

open W3_356122 in
theorem OMA.solution : type_of% @OMA.S_mo_356122_c2.main := by
  have e : MulAut (DihedralGroup 4) ≃* OMA.S_mo_356122_c2.U 3 2 :=
    (MulEquiv.ofBijective Φ Φ_bij).symm.trans ψ
  exact ⟨⟨e⟩, ⟨ψ⟩, DihedralGroup 4, inferInstance, ⟨e⟩⟩
