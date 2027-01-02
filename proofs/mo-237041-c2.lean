import OMAStatements.S_mo_237041_c2
import Mathlib

namespace W237041

open OMA.S_mo_237041_c2 Module

variable {K : Type*} [Field K]

omit [Field K] in
theorem transpose_hankel (c : ℕ → K) (n ℓ : ℕ) : (hankel c n ℓ).transpose = hankel c ℓ n := by
  ext i j
  simp [hankel, Matrix.transpose_apply, add_comm]

theorem rank_swap (c : ℕ → K) (n ℓ : ℕ) : (hankel c n ℓ).rank = (hankel c ℓ n).rank := by
  rw [← transpose_hankel c ℓ n, Matrix.rank_transpose]

theorem rank_add_ker (c : ℕ → K) (n ℓ : ℕ) :
    (hankel c n ℓ).rank + finrank K (LinearMap.ker (hankel c n ℓ).mulVecLin) = ℓ := by
  have h := LinearMap.finrank_range_add_finrank_ker (hankel c n ℓ).mulVecLin
  rw [Module.finrank_fin_fun] at h
  exact h

theorem mem_ker_iff (c : ℕ → K) (n ℓ : ℕ) (u : Fin ℓ → K) :
    u ∈ LinearMap.ker (hankel c n ℓ).mulVecLin ↔
      ∀ i : ℕ, i < n → ∑ j : Fin ℓ, c (i + j.val) * u j = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [Matrix.mulVec, dotProduct, hankel] using this
  · intro h
    ext i
    have := h i.val i.isLt
    simpa [Matrix.mulVec, dotProduct, hankel] using this

/-- Append a zero at the end. -/
def iota0 (e : ℕ) : (Fin e → K) →ₗ[K] (Fin (e + 1) → K) where
  toFun u := Fin.snoc (α := fun _ => K) u 0
  map_add' u v := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  map_smul' t u := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

/-- Put a zero in front. -/
def iota1 (e : ℕ) : (Fin e → K) →ₗ[K] (Fin (e + 1) → K) where
  toFun u := Fin.cons (α := fun _ => K) 0 u
  map_add' u v := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' t u := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

theorem iota1_injective (e : ℕ) : Function.Injective (iota1 (K := K) e) := by
  intro u v h
  ext i
  have := congrFun h i.succ
  simpa [iota1] using this

/-- The key step: a Hankel matrix with dependent columns does not gain rank when a row is moved
to a column. -/
theorem step (c : ℕ → K) (m e : ℕ) (h : (hankel c (m + 1) e).rank < e) :
    (hankel c m (e + 1)).rank ≤ (hankel c (m + 1) e).rank := by
  set V := LinearMap.ker (hankel c (m + 1) e).mulVecLin with hV
  set W := LinearMap.ker (hankel c m (e + 1)).mulVecLin with hW
  have h1 := rank_add_ker c (m + 1) e
  have h2 := rank_add_ker c m (e + 1)
  rw [← hV] at h1
  rw [← hW] at h2
  have hVne : V ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at h1
    omega
  have le0 : V.map (iota0 e) ≤ W := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hW, mem_ker_iff]
    rw [SetLike.mem_coe, hV, mem_ker_iff] at hu
    intro i hi
    have := hu i (by omega)
    rw [Fin.sum_univ_castSucc]
    simpa [iota0] using this
  have le1 : V.map (iota1 e) ≤ W := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hW, mem_ker_iff]
    rw [SetLike.mem_coe, hV, mem_ker_iff] at hu
    intro i hi
    have := hu (i + 1) (by omega)
    rw [Fin.sum_univ_succ]
    simp only [iota1, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, mul_zero, zero_add,
      Fin.cons_succ, Fin.val_succ]
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 2
    omega
  have hnot : ¬ W ≤ V.map (iota1 e) := by
    intro hle
    have h01 : V.map (iota0 e) ≤ V.map (iota1 e) := le0.trans hle
    have key : ∀ i : ℕ, ∀ w ∈ V, ∀ hi : i < e, w ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero =>
        intro w hw hi
        obtain ⟨w', hw', hw'e⟩ := h01 (Submodule.mem_map_of_mem hw)
        have := congrFun hw'e (Fin.castSucc ⟨0, hi⟩)
        simp only [iota0, iota1, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] at this
        rw [← this]
        rfl
      | succ i ih =>
        intro w hw hi
        obtain ⟨w', hw', hw'e⟩ := h01 (Submodule.mem_map_of_mem hw)
        have := congrFun hw'e (Fin.castSucc ⟨i + 1, hi⟩)
        simp only [iota0, iota1, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] at this
        rw [← this]
        have e2 : (Fin.castSucc ⟨i + 1, hi⟩ : Fin (e + 1)) = Fin.succ ⟨i, by omega⟩ := by
          ext; simp
        rw [e2, Fin.cons_succ]
        exact ih w' hw' (by omega)
    apply hVne
    rw [Submodule.eq_bot_iff]
    intro w hw
    ext i
    exact key i.val w hw i.isLt
  have hlt : finrank K (V.map (iota1 e)) < finrank K W :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le1 hnot)
  have heq : finrank K (V.map (iota1 e)) = finrank K V :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (iota1 e) (iota1_injective e) V)).symm
  omega

/-- Moving rows to columns, iterated. -/
theorem down (c : ℕ → K) (r : ℕ) : ∀ (k m e : ℕ), r < e → (hankel c (m + k) e).rank ≤ r →
    (hankel c m (e + k)).rank ≤ r := by
  intro k
  induction k with
  | zero => intro m e _ h; simpa using h
  | succ k ih =>
    intro m e he h
    have h' : (hankel c (m + k + 1) e).rank ≤ r := h
    have hs := step c (m + k) e (by omega)
    have := ih m (e + 1) (by omega) (by omega)
    rw [show e + (k + 1) = e + 1 + k by omega]
    exact this

/-- Moving columns to rows, iterated. -/
theorem up (c : ℕ → K) (r : ℕ) (k n e : ℕ) (hn : r < n) (h : (hankel c n (e + k)).rank ≤ r) :
    (hankel c (n + k) e).rank ≤ r := by
  rw [rank_swap] at h ⊢
  exact down c r k e n hn h

theorem sol : ∀ (K : Type*) [Field K] (c : ℕ → K) (n ℓ r : ℕ), r < n → r < ℓ →
    ((hankel c n ℓ).rank ≤ r ↔
      ∃ a : Fin (r + 1) → K, a ≠ 0 ∧
        ∀ i : ℕ, i + r + 2 ≤ n + ℓ → ∑ j : Fin (r + 1), a j * c (i + j.val) = 0) := by
  intro K _ c n ℓ r hn hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = r + 1 + k := ⟨ℓ - (r + 1), by omega⟩
  have hker := rank_add_ker c (n + k) (r + 1)
  constructor
  · intro h
    have h1 := up c r k n (r + 1) hn h
    have hne : LinearMap.ker (hankel c (n + k) (r + 1)).mulVecLin ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hker
      omega
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [mem_ker_iff] at ha
    refine ⟨a, ha0, fun i hi => ?_⟩
    have := ha i (by omega)
    rw [← this]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  · rintro ⟨a, ha0, ha⟩
    have hmem : a ∈ LinearMap.ker (hankel c (n + k) (r + 1)).mulVecLin := by
      rw [mem_ker_iff]
      intro i hi
      have := ha i (by omega)
      rw [← this]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hpos : 0 < finrank K (LinearMap.ker (hankel c (n + k) (r + 1)).mulVecLin) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨a, hmem⟩, fun h => ha0 (congrArg Subtype.val h)⟩
    exact down c r k n (r + 1) (by omega) (by omega)

end W237041

theorem OMA.solution : type_of% @OMA.S_mo_237041_c2.main := by
  exact W237041.sol
