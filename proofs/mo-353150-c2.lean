import OMAStatements.S_mo_353150_c2
import Mathlib

namespace BorderStrip

open OMA.S_mo_353150_c2

private lemma content_swap (c : ℕ × ℕ) : content c.swap = -content c := by
  simp [content]

private lemma strip_transpose {nu la : YoungDiagram} (h : IsBorderStrip nu la) :
    IsBorderStrip nu.transpose la.transpose := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨YoungDiagram.transpose_mono h1, fun x hx y hy hxy => ?_, ⟨?_⟩⟩
  · simp only [Set.mem_ofPred_eq, YoungDiagram.mem_transpose] at hx hy
    have := h2 hx hy (by rw [content_swap, content_swap, hxy])
    exact Prod.swap_injective this
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    simp only [Set.mem_ofPred_eq, YoungDiagram.mem_transpose] at hx hy
    obtain ⟨w, hw, hwz⟩ := h3.out (Set.mem_image_of_mem content hy)
      (Set.mem_image_of_mem content hx) (show -z ∈ _ by
        rw [content_swap, content_swap]
        exact ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩)
    refine ⟨w.swap, ?_, by rw [content_swap, hwz, neg_neg]⟩
    simpa only [Set.mem_ofPred_eq, YoungDiagram.mem_transpose, Prod.swap_swap] using hw

private lemma card_transpose (la : YoungDiagram) : la.transpose.card = la.card := by
  refine Finset.card_bij (fun c _ => c.swap) (fun c hc => ?_)
    (fun a _ b _ h => Prod.swap_injective h) (fun b hb => ⟨b.swap, ?_, Prod.swap_swap b⟩)
  · exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mp
      ((YoungDiagram.mem_cells _).mp hc))
  · exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_transpose.mpr
      (by rw [Prod.swap_swap]; exact (YoungDiagram.mem_cells _).mp hb))

private lemma bst_transpose {la : YoungDiagram} {mu : List ℕ}
    {c : Fin (mu.length + 1) → YoungDiagram} (h : c ∈ BST la mu) :
    (fun i => (c i).transpose) ∈ BST la.transpose mu := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by simp only [h2], fun i => ⟨strip_transpose (h3 i).1, ?_⟩⟩
  · simp only [h1]
    ext x
    simp [YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  · simp only [card_transpose]
    exact (h3 i).2

private lemma ncard_transpose (la : YoungDiagram) (mu : List ℕ) :
    (BST la.transpose mu).ncard = (BST la mu).ncard := by
  have : BST la.transpose mu = (fun c i => (c i).transpose) '' BST la mu := by
    ext c
    constructor
    · intro h
      refine ⟨fun i => (c i).transpose, ?_, by funext i; simp⟩
      simpa using bst_transpose h
    · rintro ⟨d, hd, rfl⟩
      exact bst_transpose hd
  rw [this]
  refine Set.ncard_image_of_injective _ fun c d h => funext fun i => ?_
  exact YoungDiagram.transpose_eq_iff.mp (congrFun h i)

/-- The one-row diagram with `m` cells. -/
private def rowD (m : ℕ) : YoungDiagram where
  cells := {0} ×ˢ Finset.range m
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_singleton,
      Finset.mem_range] at h ⊢
    simp only at h1 h2
    omega

private lemma mem_rowD {m : ℕ} {c : ℕ × ℕ} : c ∈ rowD m ↔ c.1 = 0 ∧ c.2 < m := by
  rw [← YoungDiagram.mem_cells, rowD, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

private lemma card_rowD (m : ℕ) : (rowD m).card = m := by
  simp [YoungDiagram.card, rowD]

private lemma eq_rowD {la : YoungDiagram} (h : ∀ c ∈ la, c.1 = 0) : la = rowD la.card := by
  have h1 : la = rowD (la.rowLen 0) := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_rowD]
    constructor
    · intro hc
      have h0 : i = 0 := h _ hc
      subst h0
      exact ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩
    · rintro ⟨h0, hc⟩
      simp only at h0 hc
      subst h0
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hc
  have h2 := congrArg YoungDiagram.card h1
  rw [card_rowD] at h2
  rw [h2]; exact h1

private lemma strip_rowD (a b : ℕ) : IsBorderStrip (rowD a) (rowD (a + b)) := by
  refine ⟨fun c hc => ?_, fun x hx y hy hxy => ?_, ⟨?_⟩⟩
  · have := mem_rowD.mp hc
    exact mem_rowD.mpr ⟨this.1, by omega⟩
  · have h1 := (mem_rowD.mp hx.1).1
    have h2 := (mem_rowD.mp hy.1).1
    simp only [content, h1, h2] at hxy
    exact Prod.ext (h1.trans h2.symm) (by omega)
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ z hz
    rw [mem_rowD] at hx hx' hy hy'
    simp only [content, hx.1, hy.1, Set.mem_Icc] at hz
    refine ⟨(0, z.toNat), ⟨mem_rowD.mpr ⟨rfl, ?_⟩, fun h => ?_⟩, ?_⟩
    · simp only; omega
    · have := (mem_rowD.mp h).2
      simp only at this; omega
    · simp only [content]; omega

/-- A one-row shape has exactly one border-strip tableau of each type. -/
private lemma ncard_row {la : YoungDiagram} (h : ∀ c ∈ la, c.1 = 0) {mu : List ℕ}
    (hs : mu.sum = la.card) : (BST la mu).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨fun i => rowD (mu.take i.val).sum, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, fun i => ?_⟩
    · ext c
      rw [YoungDiagram.mem_cells, mem_rowD]
      simp
    · simp only [Fin.val_last, List.take_length, hs]
      exact (eq_rowD h).symm
    · have e : (mu.take i.succ.val).sum = (mu.take i.castSucc.val).sum + mu.get i := by
        simp [List.sum_take_succ]
      simp only [e, card_rowD]
      exact ⟨strip_rowD _ _, trivial⟩
  · rintro c ⟨h0, h1, h2⟩
    have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun i => (h2 i).1.1
    have hc : ∀ i, (c i).card = (mu.take i.val).sum := by
      intro i
      induction i using Fin.induction with
      | zero => rw [h0]; simp [YoungDiagram.card]
      | succ i ih => rw [(h2 i).2, ih]; simp [List.sum_take_succ]
    funext i
    rw [← hc i]
    exact eq_rowD fun x hx => h x (h1 ▸ hm (Fin.le_last i) hx)

private lemma ncard_row_col {la : YoungDiagram}
    (h : (∀ c ∈ la, c.1 = 0) ∨ (∀ c ∈ la, c.2 = 0)) {mu : List ℕ}
    (hs : mu.sum = la.card) : (BST la mu).ncard = 1 := by
  rcases h with h | h
  · exact ncard_row h hs
  · rw [← ncard_transpose]
    refine ncard_row (fun c hc => ?_) (by rw [card_transpose, hs])
    exact h _ (YoungDiagram.mem_transpose.mp hc)

section ClassSum

variable {G : Type} [Group G] [Fintype G]

/-- The permutation representation of `G` on functions on `G`, by conjugation. -/
private noncomputable def conjRep (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x => g⁻¹ * x * g
  map_one' := by ext; simp [LinearMap.funLeft]
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp [LinearMap.funLeft_apply, mul_assoc]

open scoped Classical in
private lemma char_conjRep (g : G) :
    (conjRep G).character g = ((Finset.univ.filter fun x : G => g * x * g⁻¹ = x).card : ℂ) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G),
    Matrix.trace, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single x (1 : ℂ) : G → ℂ) (g⁻¹ * x * g) = _
  rw [Pi.single_apply]
  have : g⁻¹ * x * g = x ↔ g * x * g⁻¹ = x := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]
  simp only [this, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

open scoped Classical in
private lemma class_count (g : G) :
    (Finset.univ.filter fun h : G => ConjClasses.mk h = ConjClasses.mk g).card
      * (Finset.univ.filter fun x : G => g * x * g⁻¹ = x).card = Fintype.card G := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  rw [ConjAct.card] at h
  rw [← h]
  congr 1
  · rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [ConjAct.mem_orbit_conjAct, ConjClasses.mk_eq_mk_iff_isConj]
  · rw [Fintype.card_subtype]
    refine Finset.card_bij (fun x _ => ConjAct.toConjAct x) (fun x hx => ?_)
      (fun a _ b _ hab => by simpa using hab) (fun b hb => ⟨ConjAct.ofConjAct b, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff,
        ConjAct.toConjAct_smul] at hx ⊢
      rw [mul_inv_eq_iff_eq_mul] at hx ⊢
      exact hx.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff,
        ConjAct.smul_def] at hb ⊢
      rw [mul_inv_eq_iff_eq_mul] at hb ⊢
      exact hb.symm

open scoped Classical in
/-- The sum of a character over the conjugacy classes is the dimension of the invariants of the
tensor product with the conjugation representation. -/
private lemma class_sum {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [Fintype (ConjClasses G)] (ρ : Representation ℂ G W) (σ : ConjClasses G → G)
    (hσ : ∀ C, ConjClasses.mk (σ C) = C) :
    ∃ m : ℕ, ∑ C : ConjClasses G, ρ.character (σ C) = m := by
  refine ⟨Module.finrank ℂ ((conjRep G).tprod ρ).invariants, ?_⟩
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := ((conjRep G).tprod ρ).card_inv_mul_sum_char_eq_finrank
  rw [← h]
  rw [Nat.card_eq_fintype_card, eq_inv_mul_iff_mul_eq₀ hG, Finset.mul_sum,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := fun g : G => ConjClasses.mk g)]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hC := hσ C
  have hcl : ∀ g ∈ Finset.univ.filter fun g : G => ConjClasses.mk g = C,
      ((conjRep G).tprod ρ).character g
        = (conjRep G).character (σ C) * ρ.character (σ C) := by
    intro g hg
    have hg' : IsConj (σ C) g := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, hC]
      exact (Finset.mem_filter.mp hg).2.symm
    obtain ⟨k, rfl⟩ := isConj_iff.mp hg'
    rw [Representation.char_tensor, Pi.mul_apply, Representation.char_conj,
      Representation.char_conj]
  rw [Finset.sum_congr rfl hcl, Finset.sum_const, nsmul_eq_mul, char_conjRep, ← mul_assoc]
  congr 1
  have := class_count (σ C)
  rw [hC] at this
  exact_mod_cast this.symm

end ClassSum

end BorderStrip

open BorderStrip in
theorem OMA.solution : type_of% @OMA.S_mo_353150_c2.main := by
  classical
  refine ⟨fun n la hn hla W _ _ _ ρ σ hσ => ?_, ncard_transpose⟩
  obtain ⟨m, hm⟩ := class_sum ρ σ hσ
  refine ⟨m, ?_⟩
  rw [← hm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [ncard_row_col hla, Nat.cast_one, one_mul]
  rw [Multiset.sum_toList, (σ C).partition.parts_sum, hn, Fintype.card_fin]
