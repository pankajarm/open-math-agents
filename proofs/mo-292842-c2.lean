import OMAStatements.S_mo_292842_c2
import Mathlib

namespace W4a292842

open Matrix OMA.S_mo_292842_c2

variable {K : Type} [Field K] {n : ℕ}

theorem mem_levi {b : Fin n → ℕ} {g : GL (Fin n) K} :
    g ∈ levi K b ↔ ∀ i j, b i ≠ b j → (g : Matrix (Fin n) (Fin n) K) i j = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact h2 (show OrderDual.toDual (b j) < OrderDual.toDual (b i) from h)
    · exact h1 h
  · intro h
    exact ⟨fun i j hij => h i j (ne_of_gt hij), fun i j hij => h i j (ne_of_lt hij)⟩

/-- An element of the parabolic conjugating the torus into the block diagonal group is block diagonal. -/
theorem key {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1) {b : Fin n → ℕ} {p : GL (Fin n) K}
    (hp : p ∈ parabolic K b)
    (h : ∀ d ∈ levi K (fun i : Fin n => (i : ℕ)), p⁻¹ * d * p ∈ levi K b) : p ∈ levi K b := by
  classical
  let D : Matrix (Fin n) (Fin n) K := fun i j => if b i = b j then p.1 i j else 0
  let E : Matrix (Fin n) (Fin n) K := D * (p⁻¹).1
  have hpi : (p⁻¹).1.BlockTriangular b := (parabolic K b).inv_mem hp
  have hppi : p.1 * (p⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hpip : (p⁻¹).1 * p.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hEp : E * p.1 = D := by
    change D * (p⁻¹).1 * p.1 = D
    rw [Matrix.mul_assoc, hpip, Matrix.mul_one]
  -- `E` commutes with every diagonal matrix having one entry `t` and the others `1`
  have hcomm : ∀ a : Fin n, diagonal (Function.update 1 a t) * E = E * diagonal (Function.update 1 a t) := by
    intro a
    let u : Fin n → K := Function.update 1 a t
    have hu : ∀ i, u i ≠ 0 := by
      intro i
      by_cases hi : i = a
      · subst hi; simpa [u] using h0
      · simp [u, hi]
    let d : GL (Fin n) K := GeneralLinearGroup.mkOfDetNeZero (diagonal u)
      (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
    have hd : d ∈ levi K (fun i : Fin n => (i : ℕ)) := mem_levi.mpr fun i j hij => by
      change diagonal u i j = 0
      exact diagonal_apply_ne _ (fun h => hij (by rw [h]))
    have hm := mem_levi.mp (h d hd)
    set m : GL (Fin n) K := p⁻¹ * d * p with hmdef
    have hpm : diagonal u * p.1 = p.1 * m.1 := by
      have : d * p = p * m := by rw [hmdef]; group
      exact congrArg Units.val this
    have hDm : diagonal u * D = D * m.1 := by
      ext i j
      rw [diagonal_mul, Matrix.mul_apply]
      by_cases hij : b i = b j
      · have := congrFun (congrFun hpm i) j
        rw [diagonal_mul, Matrix.mul_apply] at this
        simp only [D, hij, if_true]
        rw [this]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : b j = b k
        · simp [hk]
        · simp [hk, hm k j (Ne.symm hk)]
      · simp only [D, hij, if_false, mul_zero]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : b i = b k
        · rw [hm k j (fun h => hij (hk.trans h)), mul_zero]
        · simp [hk]
    have hmp : m.1 * (p⁻¹).1 = (p⁻¹).1 * diagonal u := by
      have : m * p⁻¹ = p⁻¹ * d := by rw [hmdef]; group
      exact congrArg Units.val this
    change diagonal u * (D * (p⁻¹).1) = D * (p⁻¹).1 * diagonal u
    rw [← Matrix.mul_assoc, hDm, Matrix.mul_assoc, hmp, Matrix.mul_assoc]
  have hE : E = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, ← congrFun (congrFun hppi i) i |>.trans (one_apply_eq i)]
      change ∑ k, D i k * (p⁻¹).1 k i = ∑ k, p.1 i k * (p⁻¹).1 k i
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : b i = b k
      · simp [D, hk]
      · rcases lt_or_gt_of_ne hk with h' | h'
        · rw [hpi h', mul_zero, mul_zero]
        · simp only [D, hk, if_false]
          rw [show p.1 i k = 0 from hp h']
    · have := congrFun (congrFun (hcomm i) i) j
      rw [diagonal_mul, mul_diagonal, Function.update_self, Function.update_of_ne (Ne.symm hij),
        Pi.one_apply, mul_one] at this
      rw [one_apply_ne hij]
      have h2 : (t - 1) * E i j = 0 := by rw [sub_mul, this, one_mul, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)
  rw [hE, Matrix.one_mul] at hEp
  refine mem_levi.mpr fun i j hij => ?_
  rw [hEp]
  simp [D, hij]

theorem conj_self {b : Fin n → ℕ} {p : GL (Fin n) K} (hp : p ∈ levi K b) :
    (levi K b).map (MulAut.conj p).toMonoidHom = levi K b := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mul_mem (mul_mem hp hy) (inv_mem hp)
  · intro hx
    refine ⟨p⁻¹ * x * p, mul_mem (mul_mem (inv_mem hp) hx) hp, ?_⟩
    change p * (p⁻¹ * x * p) * p⁻¹ = x
    group

theorem isLevi_self (b : Fin n → ℕ) : IsLevi K b (levi K b) :=
  ⟨1, one_mem _, (conj_self (one_mem _)).symm⟩

/-- Over `F_2`: the unipotent element `1 + e_{02}`. -/
def u2 : GL (Fin 3) (ZMod 2) :=
  ⟨!![1, 0, 1; 0, 1, 0; 0, 0, 1], !![1, 0, 1; 0, 1, 0; 0, 0, 1], by decide, by decide⟩

/-- Over `F_2`: the transvection `1 + e_{10}` in the Levi subgroup. -/
def m2 : GL (Fin 3) (ZMod 2) :=
  ⟨!![1, 0, 0; 1, 1, 0; 0, 0, 1], !![1, 0, 0; 1, 1, 0; 0, 0, 1], by decide, by decide⟩

theorem torus2 (b : Fin 3 → ℕ) (p : GL (Fin 3) (ZMod 2)) :
    levi (ZMod 2) (fun i : Fin 3 => (i : ℕ)) ≤ (levi (ZMod 2) b).map (MulAut.conj p).toMonoidHom := by
  intro g hg
  have hg' := mem_levi.mp hg
  have : g = 1 := by
    have hdiag : g.1 = diagonal (fun i => g.1 i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [diagonal_apply_ne _ hij, hg' i j (fun h => hij (Fin.ext h))]
    have hdet : IsUnit g.1.det := (isUnit_iff_isUnit_det _).mp g.isUnit
    rw [hdiag, det_diagonal] at hdet
    have hne := Finset.prod_ne_zero_iff.mp hdet.ne_zero
    apply Units.ext
    rw [hdiag, Units.val_one, ← diagonal_one]
    congr 1
    funext i
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h2 _ (hne i (Finset.mem_univ i))
  rw [this]
  exact one_mem _

end W4a292842

open W4a292842 Matrix OMA.S_mo_292842_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292842_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro K _ ⟨t, h0, h1⟩ n b hb
    have hT : levi K (fun i : Fin n => (i : ℕ)) ≤ levi K b := fun g hg =>
      mem_levi.mpr fun i j hij => mem_levi.mp hg i j fun h => hij (by rw [Fin.ext h])
    refine ⟨?_, inf_le_left, levi K b, ⟨isLevi_self b, hT⟩, ?_⟩
    · intro g hg i j hij
      exact hg (show (j : ℕ) < i from hb.reflect_lt hij)
    · rintro L ⟨⟨p, hp, rfl⟩, hL⟩
      refine conj_self (key h0 h1 hp fun d hd => ?_)
      obtain ⟨y, hy, hyd⟩ := Subgroup.mem_map.mp (hL hd)
      have : p * y * p⁻¹ = d := hyd
      rw [← this]
      simpa [mul_assoc] using hy
  · intro h
    have hu : u2 ∈ parabolic (ZMod 2) ![0, 0, 1] := by
      have : ∀ i j : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) j < (![0, 0, 1] : Fin 3 → ℕ) i →
          (u2.1 i j : ZMod 2) = 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [u2]
      exact fun i j => this i j
    have h1 := h.unique (y₁ := levi (ZMod 2) ![0, 0, 1])
      (y₂ := (levi (ZMod 2) ![0, 0, 1]).map (MulAut.conj u2).toMonoidHom)
      ⟨isLevi_self _, (torus2 ![0, 0, 1] 1).trans (conj_self (one_mem _)).le⟩ ⟨⟨u2, hu, rfl⟩, torus2 _ _⟩
    have hm : m2 ∈ levi (ZMod 2) ![0, 0, 1] := by
      have : ∀ i j : Fin 3, (![0, 0, 1] : Fin 3 → ℕ) i ≠ (![0, 0, 1] : Fin 3 → ℕ) j →
          (m2.1 i j : ZMod 2) = 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> simp [m2]
      exact mem_levi.mpr this
    rw [h1] at hm
    obtain ⟨y, hy, hyd⟩ := Subgroup.mem_map.mp hm
    have hy' : y = u2⁻¹ * m2 * u2 := by
      have : u2 * y * u2⁻¹ = m2 := hyd
      rw [← this]; group
    have h3 := mem_levi.mp hy 1 2 (by decide)
    rw [hy'] at h3
    revert h3
    decide
