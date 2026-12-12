import OMAStatements.S_mo_302657
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_302657

namespace OMA.X172w5

lemma core_small {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) (c : Fin n → ℝ)
    (hc0 : ∑ j, c j • Z j = 0) (S : Finset (Fin n)) (hS : ∀ j, c j ≠ 0 → j ∈ S)
    (hSc : S.card ≤ m + 1) : c = 0 := by
  classical
  obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hSc
    (by simpa using hZ.1)
  by_contra hne
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
  set e := T.orderEmbOfFin hT
  have hpos := hZ.2 e
  have hdet : (Z.submatrix e id).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun k => c (e k), ?_, ?_⟩
    · intro h0
      have hj : j0 ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hST (hS j0 hj0)
      obtain ⟨k, hk⟩ := hj
      exact hj0 (by rw [← hk]; exact congrFun h0 k)
    · rw [← hc0]
      ext l
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ x : Fin (m+1), c (e x) * Z (e x) l = ∑ j ∈ T, c j * Z j l := by
        rw [← Finset.image_orderEmbOfFin_univ T hT, Finset.sum_image]
        intro a _ b _ h; exact e.injective h
      rw [h1]
      apply Finset.sum_subset (Finset.subset_univ T)
      intro j _ hj
      by_cases hcj : c j = 0
      · simp [hcj]
      · exact absurd (hST (hS j hcj)) hj
  linarith

lemma core_large {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hc0 : ∑ j, c j • Z j = 0) (S : Finset (Fin n))
    (hS : ∀ j, c j ≠ 0 ↔ j ∈ S) (hSc : m + 1 ≤ S.card) : False := by
  classical
  set ψ := S.orderEmbOfFin rfl
  let f : Fin S.card → Fin (m+1) → Fin n := fun t k =>
    ψ (if h : k.val < m then ⟨k.val, by omega⟩ else t)
  have fmono : ∀ t : Fin S.card, m ≤ t.val → StrictMono (f t) := by
    intro t ht a b hab
    apply ψ.strictMono
    rw [Fin.lt_def] at hab
    have := b.isLt
    split_ifs with h1 h2 h2 <;> simp only [Fin.lt_def] <;> omega
  let M0 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Z.submatrix (f ⟨m, by omega⟩) id
  let g := (Matrix.detRowAlternating (R := ℝ) (n := Fin (m+1))).toMultilinearMap.toLinearMap
    M0 (Fin.last m)
  have hg : ∀ x, g x = (M0.updateRow (Fin.last m) x).det := fun x => rfl
  have hsum : ∑ j, c j * g (Z j) = 0 := by
    have : g (∑ j, c j • Z j) = 0 := by rw [hc0, map_zero]
    rw [map_sum] at this
    simpa [map_smul] using this
  have hrow : ∀ t : Fin S.card, m ≤ t.val →
      M0.updateRow (Fin.last m) (Z (ψ t)) = Z.submatrix (f t) id := by
    intro t ht
    ext k l
    by_cases hk : k = Fin.last m
    · subst hk; simp [f, Matrix.updateRow_self]
    · have hk' : k.val < m := by
        have := k.isLt; have : k.val ≠ m := fun h => hk (Fin.ext h); omega
      simp [Matrix.updateRow_ne hk, M0, f, hk']
  have hterm : ∀ j, 0 ≤ c j * g (Z j) := by
    intro j
    by_cases hcj : c j = 0
    · simp [hcj]
    have hjS := (hS j).1 hcj
    obtain ⟨t, rfl⟩ : j ∈ Set.range ψ := by rw [Finset.range_orderEmbOfFin]; exact hjS
    apply mul_nonneg (hc _)
    by_cases ht : m ≤ t.val
    · rw [hg, hrow t ht]
      exact (hZ.2 (OrderEmbedding.ofStrictMono _ (fmono t ht))).le
    · rw [hg, Matrix.det_zero_of_row_eq (i := ⟨t.val, by omega⟩) (j := Fin.last m)]
      · intro h; rw [Fin.ext_iff] at h; simp at h; omega
      · have : (⟨t.val, by omega⟩ : Fin (m+1)) ≠ Fin.last m := by
          intro h; rw [Fin.ext_iff] at h; simp at h; omega
        rw [Matrix.updateRow_ne this, Matrix.updateRow_self]
        simp only [M0, f]
        ext l
        simp [show t.val < m by omega]
  set t0 : Fin S.card := ⟨m, by omega⟩
  have hpos : 0 < c (ψ t0) * g (Z (ψ t0)) := by
    apply mul_pos
    · exact lt_of_le_of_ne (hc _) (fun h => ((hS _).2 (Finset.orderEmbOfFin_mem S rfl t0)) h.symm)
    · rw [hg, hrow t0 le_rfl]
      exact hZ.2 (OrderEmbedding.ofStrictMono _ (fmono t0 le_rfl))
  have : 0 < ∑ j, c j * g (Z j) :=
    Finset.sum_pos' (fun j _ => hterm j) ⟨_, Finset.mem_univ _, hpos⟩
  linarith


def pyr : Lifts 3 5 := !![1, 1, 0, 1; 1, -1, 0, 1; -1, -1, 0, 1; -1, 1, 0, 1; 0, 0, 1, 1]

lemma pyr_vert : VertexLifts pyr := by
  intro i c hc hci h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [Fin.sum_univ_five, pyr] at h0 h1 h2 h3
  have := hc 0; have := hc 1; have := hc 2; have := hc 3; have := hc 4
  fin_cases i <;> simp at hci h0 h1 h2 h3 ⊢ <;> nlinarith

lemma pyr_chart : AdmitsChart pyr := by
  refine ⟨LinearMap.proj 3, ?_⟩
  intro i; fin_cases i <;> simp [pyr]

lemma pyr_det : ∃ e : Fin 4 ↪o Fin 5, (pyr.submatrix e id).det ≠ 0 := by
  refine ⟨Fin.succAboveOrderEmb 3, ?_⟩
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, pyr, Fin.succAbove, Matrix.submatrix]
  norm_num

lemma pyr_not_cyclic : ¬ Cyclic pyr := by
  rintro ⟨_, order, scale, _, _, hpos⟩
  obtain ⟨p, hp⟩ : ∃ p, order p = 4 := ⟨order.symm 4, by simp⟩
  have := hpos (Fin.succAboveOrderEmb p)
  rw [Matrix.det_eq_zero_of_column_eq_zero 2] at this
  · exact lt_irrefl _ this
  intro k
  change scale _ * pyr (order ((Fin.succAboveOrderEmb p) k)) 2 = 0
  have hne : order ((Fin.succAboveOrderEmb p) k) ≠ 4 := by
    intro h
    have : (Fin.succAboveOrderEmb p) k = p := order.injective (h.trans hp.symm)
    exact Fin.succAbove_ne p k this
  generalize order ((Fin.succAboveOrderEmb p) k) = j at hne ⊢
  fin_cases j <;> simp [pyr] at hne ⊢


lemma core {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hc0 : ∑ j, c j • Z j = 0) : c = 0 := by
  classical
  let S := Finset.univ.filter (fun j => c j ≠ 0)
  have hS : ∀ j, c j ≠ 0 ↔ j ∈ S := by intro j; simp [S]
  by_cases h : S.card ≤ m + 1
  · exact core_small Z hZ c hc0 S (fun j hj => (hS j).1 hj) h
  · exact (core_large Z hZ c hc hc0 S hS (by omega)).elim

lemma pos_chart {m n : ℕ} (Z : Lifts m n) (hZ : Positive Z) : AdmitsChart Z := by
  classical
  let Z' : Fin n → (Fin (m+1) → ℝ) := fun i => Z i
  set K := convexHull ℝ (Set.range Z')
  have hK : IsCompact K := (Set.finite_range Z').isCompact_convexHull (𝕜 := ℝ)
  have h0 : (0 : Fin (m+1) → ℝ) ∉ K := by
    intro h
    simp only [K] at h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, w, hw0, hw1, hw⟩ := h
    rw [Finset.affineCombination_eq_linear_combination s Z' w hw1] at hw
    let c : Fin n → ℝ := fun j => if j ∈ s then w j else 0
    have hc := core Z hZ c (fun j => by by_cases hj : j ∈ s <;> simp [c, hj, hw0]) (by
      rw [← hw, ← Finset.sum_subset (Finset.subset_univ s)]
      · apply Finset.sum_congr rfl; intro j hj; simp [c, hj, Z']
      · intro j _ hj; simp [c, hj])
    have : ∑ j ∈ s, c j = 1 := by rw [← hw1]; apply Finset.sum_congr rfl; intro j hj; simp [c, hj]
    rw [hc] at this; simp at this
  obtain ⟨f, u, hf0, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hK.isClosed h0
  refine ⟨f.toLinearMap, fun i => ?_⟩
  have := hfK (Z' i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  simp at hf0
  simp only [ContinuousLinearMap.coe_coe]
  linarith

lemma cyc_conv {m n : ℕ} (Z : Lifts m n) (hZ : Cyclic Z) : ConvexProjective Z := by
  obtain ⟨hv, order, scale, hs, hp⟩ := hZ
  refine ⟨hv, ?_⟩
  obtain ⟨f, hf⟩ := pos_chart _ hp
  refine ⟨f, fun i => ?_⟩
  have := hf (order.symm i)
  simp only [Equiv.apply_symm_apply, map_smul, smul_eq_mul] at this
  exact pos_of_mul_pos_right this (hs _).le

end OMA.X172w5

theorem OMA.solution : type_of% @OMA.S_mo_302657.main :=
  ⟨fun Z hZ => OMA.X172w5.pos_chart Z hZ, fun Z hZ => OMA.X172w5.cyc_conv Z hZ,
    ⟨OMA.X172w5.pyr, ⟨OMA.X172w5.pyr_vert, OMA.X172w5.pyr_chart⟩, OMA.X172w5.pyr_det,
      OMA.X172w5.pyr_not_cyclic⟩⟩
