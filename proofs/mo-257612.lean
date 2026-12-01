import OMAStatements.S_mo_257612
import Mathlib

namespace OMA.W267B
open OMA.S_mo_257612

variable {R : Type} [Ring R]

lemma fexp {m : ℕ} (f : ((Fin m → R) × R) →ₗ[R] R) (y : Fin m → R) (s : R) :
    f (y, s) = ∑ i, y i * f (Pi.single i 1, 0) + s * f (0, 1) := by
  have hv : (y, s) = ∑ i, y i • ((Pi.single i 1 : Fin m → R), (0 : R)) + s • ((0 : Fin m → R), (1 : R)) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hv, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]


/-- shear 1 -/
def g1 {m : ℕ} (t : Fin m → R) : ((Fin m → R) × R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun v := (v.1, v.2 + ∑ i, v.1 i * t i)
  invFun v := (v.1, v.2 - ∑ i, v.1 i * t i)
  map_add' v w := by
    ext <;> simp [add_mul, Finset.sum_add_distrib] ; abel
  map_smul' r v := by
    ext <;> simp [mul_add, Finset.mul_sum, mul_assoc]
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

def g2 {m : ℕ} (u : Fin m → R) : ((Fin m → R) × R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun v := (fun i => v.1 i + v.2 * u i, v.2)
  invFun v := (fun i => v.1 i - v.2 * u i, v.2)
  map_add' v w := by
    ext <;> simp [add_mul] ; abel
  map_smul' r v := by
    ext <;> simp [mul_add, mul_assoc]
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

lemma g3aux {m : ℕ} (a c : Fin m → R) (hc : ∑ i, c i * a i = 1) (y : Fin m → R) (w : R) :
    ∑ i, (y i + w * c i) * a i = ∑ i, y i * a i + w := by
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hc, mul_one]

def g3 {m : ℕ} (a c : Fin m → R) (hc : ∑ i, c i * a i = 1) :
    ((Fin m → R) × R) ≃ₗ[R] ((Fin m → R) × R) where
  toFun v := (fun i => v.1 i + (v.2 - ∑ j, v.1 j * a j) * c i, ∑ j, v.1 j * a j)
  invFun v := (fun i => v.1 i + (v.2 - ∑ j, v.1 j * a j) * c i, ∑ j, v.1 j * a j)
  map_add' v w := by
    ext <;> simp [add_mul, sub_mul, Finset.sum_add_distrib] <;> abel
  map_smul' r v := by
    ext
    · simp [mul_add, Finset.mul_sum, mul_assoc]
      rw [← Finset.mul_sum, ← mul_sub, mul_assoc]
    · simp [Finset.mul_sum, mul_assoc]
  left_inv v := by
    ext i
    · simp only [g3aux a c hc]; simp
      rw [add_assoc, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, add_zero]
    · simp only [g3aux a c hc]; simp
  right_inv v := by
    ext i
    · simp only [g3aux a c hc]; simp
      rw [add_assoc, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, add_zero]
    · simp only [g3aux a c hc]; simp


lemma cancel (hsr : HasLeftStableRangeLe R 2) {Q : Type} [AddCommGroup Q] [Module R Q]
    (m : ℕ) (hm : 2 ≤ m) (e : (Q × R) ≃ₗ[R] ((Fin m → R) × R)) :
    Nonempty (Q ≃ₗ[R] (Fin m → R)) := by
  set f : ((Fin m → R) × R) →ₗ[R] R := (LinearMap.snd R Q R).comp e.symm.toLinearMap with hfdef
  set a : Fin m → R := fun i => f (Pi.single i 1, 0) with ha
  set b : R := f (0, 1) with hb
  have hf : ∀ y s, f (y, s) = ∑ i, y i * a i + s * b := fexp f
  have hU : IsLeftUnimodular (Fin.snoc a b : Fin (m + 1) → R) := by
    refine ⟨Fin.snoc (e (0, 1)).1 (e (0, 1)).2, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hf]
    simp [hfdef]
  obtain ⟨t, c, hc⟩ := hsr m hm _ hU
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  set a' : Fin m → R := fun i => a i + t i * b with ha'
  have hc' : ∑ i, c i * a' i = 1 := hc
  let u : Fin m → R := fun i => -(b * c i)
  let G := (g3 a' c hc').trans ((g2 u).trans (g1 t))
  have L1 : ∀ y s, f (g1 t (y, s)) = ∑ i, y i * a' i + s * b := by
    intro y s
    rw [show g1 t (y, s) = (y, s + ∑ i, y i * t i) from rfl, hf]
    simp only [ha', mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    abel
  have L2 : ∀ y s, ∑ i, (g2 u (y, s)).1 i * a' i + (g2 u (y, s)).2 * b = ∑ i, y i * a' i := by
    intro y s
    show ∑ i, (y i + s * -(b * c i)) * a' i + s * b = ∑ i, y i * a' i
    simp only [add_mul, Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib,
      mul_assoc, ← Finset.mul_sum, hc', mul_one]
    abel
  have L3 : ∀ v, ∑ i, (g3 a' c hc' v).1 i * a' i = v.2 := by
    intro v
    show ∑ i, (v.1 i + (v.2 - ∑ j, v.1 j * a' j) * c i) * a' i = v.2
    rw [g3aux a' c hc']
    abel
  have hG : ∀ v, f (G v) = v.2 := by
    intro v
    show f (g1 t (g2 u (g3 a' c hc' v))) = v.2
    rw [← Prod.mk.eta (p := g2 u (g3 a' c hc' v)), L1, L2, ← L3 v]
  let φ : (Fin m → R) →ₗ[R] Q := (LinearMap.fst R Q R) ∘ₗ e.symm.toLinearMap ∘ₗ
    G.toLinearMap ∘ₗ LinearMap.inl R (Fin m → R) R
  let ψ : Q →ₗ[R] (Fin m → R) := (LinearMap.fst R (Fin m → R) R) ∘ₗ G.symm.toLinearMap ∘ₗ
    e.toLinearMap ∘ₗ LinearMap.inl R Q R
  refine ⟨LinearEquiv.ofLinear ψ φ ?_ ?_⟩
  · refine LinearMap.ext fun y => ?_
    have hw : (e.symm (G (y, 0))).2 = 0 := by
      have := hG (y, 0)
      simpa [hfdef] using this
    have hw2 : ((e.symm (G (y, 0))).1, (0 : R)) = e.symm (G (y, 0)) := Prod.ext rfl hw.symm
    show (G.symm (e ((e.symm (G (y, 0))).1, 0))).1 = y
    rw [hw2, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  · refine LinearMap.ext fun q => ?_
    have hw : (G.symm (e (q, 0))).2 = 0 := by
      have := hG (G.symm (e (q, 0)))
      rw [LinearEquiv.apply_symm_apply] at this
      rw [← this]
      simp [hfdef]
    have hw2 : ((G.symm (e (q, 0))).1, (0 : R)) = G.symm (e (q, 0)) := Prod.ext rfl hw.symm
    show (e.symm (G ((G.symm (e (q, 0))).1, 0))).1 = q
    rw [hw2, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

def consE (k : ℕ) : ((Fin k → R) × R) ≃ₗ[R] (Fin (k + 1) → R) :=
  (LinearEquiv.prodComm R (Fin k → R) R).trans (Fin.consLinearEquiv R (fun _ : Fin (k + 1) => R))

lemma aux (hsr : HasLeftStableRangeLe R 2) : ∀ k : ℕ, ∀ (P : Type) [AddCommGroup P] [Module R P]
    (n : ℕ), 2 ≤ n → Nonempty ((P × (Fin k → R)) ≃ₗ[R] (Fin (k + n) → R)) →
    Nonempty (P ≃ₗ[R] (Fin n → R)) := by
  intro k
  induction k with
  | zero =>
    intro P _ _ n _ he
    obtain ⟨e⟩ := he
    exact ⟨(LinearEquiv.prodUnique (R := R) (M := P) (M₂ := Fin 0 → R)).symm.trans
      (e.trans (LinearEquiv.funCongrLeft R R (finCongr (by omega))))⟩
  | succ k ih =>
    intro P _ _ n hn he
    obtain ⟨e⟩ := he
    let eL : (P × (Fin (k + 1) → R)) ≃ₗ[R] ((P × (Fin k → R)) × R) :=
      (LinearEquiv.prodCongr (LinearEquiv.refl R P) (consE k).symm).trans
        (LinearEquiv.prodAssoc R P (Fin k → R) R).symm
    let eR : (Fin (k + 1 + n) → R) ≃ₗ[R] ((Fin (k + n) → R) × R) :=
      (LinearEquiv.funCongrLeft R R (finCongr (by omega))).trans (consE (k + n)).symm
    obtain ⟨e'⟩ := cancel hsr (k + n) (by omega) (eL.symm.trans (e.trans eR))
    exact ih P n hn ⟨e'⟩

end OMA.W267B

theorem OMA.solution : type_of% @OMA.S_mo_257612.main := by
  intro R _ hR P _ _ k he
  exact OMA.W267B.aux hR.1 k P 2 le_rfl he
