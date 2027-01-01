import OMAStatements.S_mo_331319_c2
import Mathlib

namespace W4P331319

open OMA.S_mo_331319_c2

lemma finRotate_apply_lt (n : ℕ) (j : Fin n) (hj : j.val + 1 < n) :
    finRotate n j = ⟨j.val + 1, hj⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj'⟩ := j
  exact finRotate_of_lt (by simpa using hj)

variable {p n : ℕ} [Fact (Nat.Prime p)]

/-- Rotate an oriented chamber one step to the left. -/
def rot (t : OrientedChamber p n) : OrientedChamber p n :=
  ⟨fun j => t.val (finRotate n j), by
    have : Set.range (fun j => t.val (finRotate n j)) = Set.range t.val :=
      (finRotate n).surjective.range_comp t.val
    rw [this]; exact t.property⟩

lemma rot_range (t : OrientedChamber p n) : Set.range (rot t).val = Set.range t.val :=
  (finRotate n).surjective.range_comp t.val

lemma rot_injective (t : OrientedChamber p n) (ht : Function.Injective t.val) :
    Function.Injective (rot t).val :=
  ht.comp (finRotate n).injective

lemma rot_ne (hn : 2 ≤ n) (t : OrientedChamber p n) (ht : Function.Injective t.val) : t ≠ rot t := by
  intro h
  have h0 := congrArg (fun u : OrientedChamber p n => u.val ⟨0, by omega⟩) h
  simp only [rot] at h0
  rw [finRotate_apply_lt n ⟨0, by omega⟩ (by simp; omega)] at h0
  have := ht h0
  simp [Fin.ext_iff] at this

/-- The `k`-fold rotation. -/
def rotN (s : OrientedChamber p n) : ℕ → OrientedChamber p n
  | 0 => s
  | k + 1 => rot (rotN s k)

lemma rotN_injective (s : OrientedChamber p n) (hs : Function.Injective s.val) (k : ℕ) :
    Function.Injective (rotN s k).val := by
  induction k with
  | zero => exact hs
  | succ k ih => exact rot_injective _ ih

lemma rotN_range (s : OrientedChamber p n) (k : ℕ) :
    Set.range (rotN s k).val = Set.range s.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rotN, rot_range, ih]

/-! ### A chamber with `n` distinct vertices -/

open scoped Pointwise

/-- The standard lattice `ℤ_p^n`. -/
noncomputable def stdL (p n : ℕ) [Fact (Nat.Prime p)] : Submodule (PadicInt p) (Fin n → Padic p) :=
  LinearMap.range (LinearMap.compLeft (Algebra.linearMap (PadicInt p) (Padic p)) (Fin n))

lemma mem_stdL (v : Fin n → Padic p) : v ∈ stdL p n ↔ ∀ j, ‖v j‖ ≤ 1 := by
  constructor
  · rintro ⟨w, rfl⟩ j
    exact (w j).2
  · intro h
    exact ⟨fun j => ⟨v j, h j⟩, rfl⟩

/-- Integral vectors whose first `i` coordinates are divisible by `p`. -/
def chainL (p n : ℕ) [Fact (Nat.Prime p)] (i : ℕ) : Submodule (PadicInt p) (Fin n → Padic p) where
  carrier := {v | ∀ j, ‖v j‖ ≤ 1 ∧ (j.val < i → ‖v j‖ < 1)}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro a b ha hb j
    exact ⟨(Padic.nonarchimedean _ _).trans (max_le (ha j).1 (hb j).1),
      fun h => (Padic.nonarchimedean _ _).trans_lt (max_lt ((ha j).2 h) ((hb j).2 h))⟩
  smul_mem' := by
    intro c v hv j
    have e : ‖(c • v) j‖ = ‖c‖ * ‖v j‖ := by
      rw [Pi.smul_apply, Algebra.smul_def, norm_mul]; rfl
    have hc := PadicInt.norm_le_one c
    have h1 : ‖(c • v) j‖ ≤ ‖v j‖ := by
      rw [e]; exact mul_le_of_le_one_left (norm_nonneg _) hc
    exact ⟨h1.trans (hv j).1, fun h => h1.trans_lt ((hv j).2 h)⟩

lemma mem_chainL {i : ℕ} {v : Fin n → Padic p} :
    v ∈ chainL p n i ↔ ∀ j, ‖v j‖ ≤ 1 ∧ (j.val < i → ‖v j‖ < 1) := Iff.rfl

lemma chainL_fg (i : ℕ) : (chainL p n i).FG := by
  have hle : chainL p n i ≤ stdL p n := fun v hv => (mem_stdL v).2 fun j => (hv j).1
  have : IsNoetherian (PadicInt p) (stdL p n) :=
    isNoetherian_of_surjective (LinearMap.rangeRestrict _) (LinearMap.range_rangeRestrict _)
  exact (isNoetherian_submodule.1 this) _ hle

lemma norm_p_lt : ‖(p : Padic p)‖ < 1 := Padic.norm_p_lt_one

lemma p_ne : (p : Padic p) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero

lemma single_p_mem (i : ℕ) (j : Fin n) : Pi.single j (p : Padic p) ∈ chainL p n i := by
  intro l
  rcases eq_or_ne l j with rfl | h
  · rw [Pi.single_eq_same]
    exact ⟨(norm_p_lt (p := p)).le, fun _ => norm_p_lt (p := p)⟩
  · simp [Pi.single_eq_of_ne h]

lemma single_one_mem {i : ℕ} {j : Fin n} : Pi.single j (1 : Padic p) ∈ chainL p n i ↔ i ≤ j.val := by
  constructor
  · intro h
    by_contra hlt
    have := (h j).2 (by omega)
    simp at this
  · intro h l
    rcases eq_or_ne l j with rfl | hl
    · simpa using h
    · simp [Pi.single_eq_of_ne hl]

lemma chainL_span (i : ℕ) :
    Submodule.span (Padic p) (chainL p n i : Set (Fin n → Padic p)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun (Padic p) (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have h := Submodule.smul_mem _ (p : Padic p)⁻¹ (Submodule.subset_span (single_p_mem (p := p) i j))
  have e : (p : Padic p)⁻¹ • (Pi.single j (p : Padic p) : Fin n → Padic p) = Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ p_ne]
  rw [e] at h
  simpa using h

/-- The chain as full lattices. -/
def chain (p n : ℕ) [Fact (Nat.Prime p)] (i : Fin n) : Lattice p n :=
  ⟨chainL p n i.val, chainL_fg _, chainL_span _⟩

lemma homothetic_equiv : Equivalence (Homothetic (p := p) (n := n)) where
  refl L := ⟨1, one_ne_zero, one_smul _ _⟩
  symm := by
    rintro L M ⟨a, ha, h⟩
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [← h, inv_smul_smul₀ ha]⟩
  trans := by
    rintro L M N ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨b * a, mul_ne_zero hb ha, by rw [mul_smul, h, h']⟩

/-- If `a • L_i = L_j` for some `a ≠ 0`, then `j ≤ i`. -/
lemma chain_le {i j : Fin n} (h : Homothetic (chain p n i) (chain p n j)) : j ≤ i := by
  obtain ⟨a, ha, h⟩ := h
  have hmem : ∀ v, v ∈ chainL p n i.val → a • v ∈ chainL p n j.val := fun v hv => by
    have : a • v ∈ a • ((chain p n i).val : Set (Fin n → Padic p)) := Set.smul_mem_smul_set hv
    rw [h] at this; exact this
  by_contra hlt
  have hij : i.val < j.val := by simpa using hlt
  -- the vector `e_i` forces `‖a‖ < 1`
  have h1 := (hmem _ (single_one_mem.2 le_rfl) i).2 hij
  have ha1 : ‖a‖ < 1 := by simpa using h1
  -- the vector `e_j` of the target is then `a` times an integral vector, which is impossible
  have h2 : (Pi.single j (1 : Padic p) : Fin n → Padic p) ∈
      a • ((chain p n i).val : Set (Fin n → Padic p)) := by
    rw [h]; exact single_one_mem.2 le_rfl
  obtain ⟨v, hv, hv'⟩ := h2
  have h3 := congrFun hv' j
  have h4 : ‖a‖ * ‖v j‖ = 1 := by
    rw [← norm_mul]
    have : a * v j = 1 := by simpa using h3
    rw [this, norm_one]
  have h5 : ‖v j‖ ≤ 1 := (hv j).1
  nlinarith [norm_nonneg a, norm_nonneg (v j)]

lemma exists_injective (hn : 0 < n) : ∃ s : OrientedChamber p n, Function.Injective s.val := by
  refine ⟨⟨fun i => vertexOf (chain p n i), hn, chain p n, ?_, ?_, rfl⟩, ?_⟩
  · intro i j hij
    refine lt_of_le_of_ne (fun v hv l => ⟨(hv l).1, fun hl => (hv l).2 (hl.trans hij)⟩) fun h => ?_
    have h1 : Pi.single i (1 : Padic p) ∈ chainL p n j.val := by
      have h0 : Pi.single i (1 : Padic p) ∈ chainL p n i.val := single_one_mem.2 le_rfl
      have h' : chainL p n j.val = chainL p n i.val := h
      rwa [h']
    exact absurd (single_one_mem.1 h1) (by simpa using hij)
  · refine ⟨?_, fun h => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ l
      have h1 : ‖((p : Padic p) • v) l‖ < 1 := by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p_lt (hv l).1
      exact ⟨h1.le, fun _ => h1⟩
    · have h0 : Pi.single (Fin.rev ⟨0, hn⟩) (1 : Padic p) ∈ chainL p n (Fin.rev ⟨0, hn⟩).val :=
        single_one_mem.2 le_rfl
      obtain ⟨v, hv, hv'⟩ := h h0
      have h3 := congrFun hv' (Fin.rev ⟨0, hn⟩)
      have h4 : ‖(p : Padic p)‖ * ‖v (Fin.rev ⟨0, hn⟩)‖ = 1 := by
        rw [← norm_mul]
        have : (p : Padic p) * v (Fin.rev ⟨0, hn⟩) = 1 := by simpa using h3
        rw [this, norm_one]
      have h5 : ‖v (Fin.rev ⟨0, hn⟩)‖ ≤ 1 := (hv _).1
      nlinarith [norm_nonneg (p : Padic p), norm_p_lt (p := p), norm_nonneg (v (Fin.rev ⟨0, hn⟩))]
  · intro i j hij
    have h : Homothetic (chain p n i) (chain p n j) :=
      (homothetic_equiv.eqvGen_iff).1 (Quot.eqvGen_exact hij)
    exact le_antisymm (chain_le (homothetic_equiv.symm h)) (chain_le h)

end W4P331319

open OMA.S_mo_331319_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_331319_c2.main := by
  intro p n _ hn
  refine ⟨W4P331319.exists_injective (by omega), fun s hs m => ?_⟩
  refine ⟨fun i => W4P331319.rotN s i.val, rfl, fun i => ⟨?_, ?_⟩, fun i => ?_, ?_⟩
  · intro j hj
    simp only [Fin.val_succ, Fin.val_castSucc, W4P331319.rotN, W4P331319.rot]
    rw [W4P331319.finRotate_apply_lt n j hj]
  · simp only [Fin.val_succ, Fin.val_castSucc, W4P331319.rotN]
    exact W4P331319.rot_ne hn _ (W4P331319.rotN_injective s hs _)
  · exact Subtype.ext (W4P331319.rotN_range s i.val)
  · have h0 : underlyingChamber (W4P331319.rotN s (Fin.last m).val) = underlyingChamber s :=
      Subtype.ext (W4P331319.rotN_range s _)
    simp only [Fin.val_zero]
    rw [h0]
    exact SimpleGraph.dist_self
