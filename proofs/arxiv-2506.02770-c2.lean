import OMAStatements.S_arxiv_2506_02770_c2
import Mathlib

namespace FloorDiagram

open OMA.S_arxiv_2506_02770_c2 Module

variable {V E L : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype L] {G : Diagram V E L} {g₀ d : ℕ}

lemma sum_div (G : Diagram V E L) : ∑ v, G.div v = ∑ l, (G.legWeight l : ℤ) := by
  unfold Diagram.div
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, Finset.sum_fiberwise, Fintype.sum_sum_type]
  simp [Diagram.weight]

lemma card_split (h : G.IsFloor g₀ d) :
    Fintype.card {v // G.div v = 2} + Fintype.card {v // G.div v = 4} = Fintype.card V := by
  have : ∀ v, G.div v = 4 ↔ ¬ G.div v = 2 := fun v => by rcases h.div_eq v with h | h <;> rw [h] <;> norm_num
  rw [Fintype.card_congr (Equiv.subtypeEquivRight this), Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun v => G.div v = 2)
  omega

lemma lemma47 (h : G.IsFloor g₀ d) :
    Fintype.card {v // G.div v = 2} + 2 * Fintype.card {v // G.div v = 4} = d := by
  have h1 := sum_div G
  have h2 : ∀ v, G.div v = 2 + 2 * (if G.div v = 4 then 1 else 0) := fun v => by
    rcases h.div_eq v with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h1
  have h3 := h.legs
  have h4 := card_split h
  rw [← Fintype.card_subtype] at h1
  have h5 : ∑ l, (G.legWeight l : ℤ) = 2 * d := by exact_mod_cast h3
  rw [h5] at h1
  simp at h1
  omega

/-- Euler's formula for a connected graph, from the rank of the boundary matrix and of its transpose. -/
lemma euler (h : G.IsFloor g₀ d) : Fintype.card E + 1 = Fintype.card V + g₀ := by
  obtain ⟨v₀⟩ := h.nonempty
  have h1 := LinearMap.finrank_range_add_finrank_ker G.boundary.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker G.boundary.transpose.mulVecLin
  have h3 : finrank ℚ (LinearMap.range G.boundary.transpose.mulVecLin) =
      finrank ℚ (LinearMap.range G.boundary.mulVecLin) := Matrix.rank_transpose G.boundary
  have h4 : ∀ f : V → ℚ, f ∈ LinearMap.ker G.boundary.transpose.mulVecLin ↔ ∀ e, f (G.target e) = f (G.source e) := by
    intro f
    rw [LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun e => ?_
    have h6 : G.boundary.transpose.mulVecLin f e = f (G.target e) - f (G.source e) := by
      change ∑ v, G.boundary v e * f v = _
      simp [Diagram.boundary, sub_mul, Finset.sum_sub_distrib]
    rw [h6, Pi.zero_apply, sub_eq_zero]
  have h5 : LinearMap.ker G.boundary.transpose.mulVecLin = Submodule.span ℚ {fun _ : V => (1 : ℚ)} := by
    ext f
    rw [h4, Submodule.mem_span_singleton]
    constructor
    · intro hf
      refine ⟨f v₀, ?_⟩
      ext v
      have : ∀ a b, Relation.EqvGen (fun a b => ∃ e, G.source e = a ∧ G.target e = b) a b → f a = f b := by
        intro a b hab
        induction hab with
        | rel a b h => obtain ⟨e, rfl, rfl⟩ := h; exact (hf e).symm
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      simpa using this _ _ (h.connected v₀ v)
    · rintro ⟨c, rfl⟩ e; rfl
  rw [h5, finrank_span_singleton (by intro h; have := congrFun h v₀; simp at this), h3] at h2
  have h6 := h.genus
  unfold Diagram.betti at h6
  rw [h6] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- what a strictly increasing chain starting at a vertex can reach -/
lemma reach (G : Diagram V E L) (u : V) (y : V ⊕ E ⊕ L) (h : Relation.TransGen G.step (.inl u) y) :
    match y with
    | .inl w => Relation.TransGen (fun a b => ∃ e, G.source e = a ∧ G.target e = b) u w
    | .inr (.inl e) => Relation.ReflTransGen (fun a b => ∃ e, G.source e = a ∧ G.target e = b) u (G.source e)
    | .inr (.inr _) => False := by
  induction h with
  | @single y h =>
    rcases y with w | e | l
    · exact h.elim
    · have h' : G.source e = u := h
      simp only [h']; exact .refl
    · exact h
  | @tail y z _ h ih =>
    rcases y with w | e | l <;> rcases z with w' | e' | l' <;> try exact h.elim
    · have h' : G.source e' = w := h
      simp only [h']; exact ih.to_reflTransGen
    · have h' : G.target e = w' := h
      exact Relation.TransGen.tail' ih ⟨e, rfl, h'⟩
    · exact ih.elim

lemma step_acyclic (h : G.IsFloor g₀ d) (x : V ⊕ E ⊕ L) : ¬ Relation.TransGen G.step x x := by
  intro hx
  rcases x with u | e | l
  · exact h.acyclic u (reach G u _ hx)
  · rw [Relation.TransGen.head'_iff] at hx
    obtain ⟨y, h1, h2⟩ := hx
    rcases y with w | e' | l'
    · have h1' : G.target e = w := h1
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with h3 | h3
      · simp at h3
      · exact h.acyclic _ (Relation.TransGen.tail' (reach G w _ h3) ⟨e, rfl, h1'⟩)
    · exact h1
    · exact h1
  · rw [Relation.TransGen.tail'_iff] at hx
    obtain ⟨y, _, h2⟩ := hx
    rcases y with w | e' | l' <;> exact h2

lemma incl_inj (G : Diagram V E L) (N : Finset L) : Function.Injective (G.incl N) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩⟩

lemma marking (h : G.IsFloor 0 d) (N : Finset L) : ∃ φ : Fin (d - 1 + N.card) ≃ G.Marked N,
      ∀ i j, Relation.TransGen G.step (G.incl N (φ j)) (G.incl N (φ i)) → j < i := by
  classical
  let r : G.Marked N → G.Marked N → Prop := fun x y => Relation.ReflTransGen G.step (G.incl N x) (G.incl N y)
  have hr : IsPartialOrder (G.Marked N) r :=
    { refl := fun _ => .refl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      antisymm := fun x y h1 h2 => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h3 | h3
        · exact (incl_inj G N h3).symm
        · exact absurd (h3.trans_left h2) (step_acyclic h _) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  letI : LinearOrder (G.Marked N) :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel _ }
  have hc : Fintype.card (G.Marked N) = d - 1 + N.card := by
    have h1 := lemma47 h
    have h2 := card_split h
    have h3 := euler h
    have h4 := h.degree_pos
    simp only [Diagram.Marked, Fintype.card_sum, Fintype.card_coe]
    omega
  let φ := Fintype.orderIsoFinOfCardEq (G.Marked N) hc
  refine ⟨φ.toEquiv, fun i j hij => ?_⟩
  have h1 : φ j ≤ φ i := hrs _ _ hij.to_reflTransGen
  refine lt_of_le_of_ne (φ.le_iff_le.1 h1) ?_
  rintro rfl
  exact step_acyclic h _ hij

lemma two (h : G.IsFloor g₀ d) (v : V) (hv : G.div v = 2) :
      (∃ x, (∀ y, G.head y = v ↔ y = x) ∧ G.weight x = 2) ∨
      (∃ x x', x ≠ x' ∧ (∀ y, G.head y = v ↔ y = x ∨ y = x') ∧ G.weight x = 1 ∧ G.weight x' = 1) := by
  classical
  have h0 : (Finset.univ.filter fun e => G.source e = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact fun e _ => h.sink v hv e
  unfold Diagram.div at hv
  rw [h0, Finset.sum_empty, sub_zero] at hv
  have hv' : ∑ x with G.head x = v, G.weight x = 2 := by exact_mod_cast hv
  have hm : ∀ y, G.head y = v ↔ y ∈ (Finset.univ.filter fun x => G.head x = v) := by simp
  generalize (Finset.univ.filter fun x => G.head x = v) = S at hm hv'
  simp only [hm]
  have hc : S.card ≤ 2 := by
    rw [← hv', Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x _ => h.weight_pos x
  interval_cases hS : S.card
  · rw [Finset.card_eq_zero] at hS; subst hS; simp at hv'
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
    exact Or.inl ⟨x, by simp, by simpa using hv'⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hS
    rw [Finset.sum_pair hxy] at hv'
    have := h.weight_pos x
    have := h.weight_pos y
    exact Or.inr ⟨x, y, hxy, by simp, by omega, by omega⟩

lemma qIntSq_odd {w : ℕ} (h : Odd w) : qIntSq (-1) w = 1 := by
  obtain ⟨k, rfl⟩ := h
  have e : Even (-(((2 * k + 1 : ℕ) : ℤ) - 1)) := ⟨-k, by push_cast; ring⟩
  rw [qIntSq, e.neg_one_zpow, neg_one_geom_sum, if_neg (by simp [parity_simps])]
  norm_num

lemma qIntSq_even {w : ℕ} (h : Even w) : qIntSq (-1) w = 0 := by
  rw [qIntSq, neg_one_geom_sum, if_pos h]; simp

lemma refined (G : Diagram V E L) (N : Finset L) :
    ((∀ e, Odd (G.edgeWeight e)) → G.refinedMult N (-1) = ∏ l ∈ N, (G.legWeight l : ℚ)) ∧
      ((∃ e, Even (G.edgeWeight e)) → G.refinedMult N (-1) = 0) ∧
      G.refinedMult N 1 = (∏ l ∈ N, (G.legWeight l : ℚ)) * ∏ e, (G.edgeWeight e : ℚ) ^ 2 := by
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_, ?_⟩
  · rw [Diagram.refinedMult, Finset.prod_eq_one fun e _ => qIntSq_odd (h e), mul_one]
  · rw [Diagram.refinedMult, Finset.prod_eq_zero (Finset.mem_univ e) (qIntSq_even he), mul_zero]
  · simp [Diagram.refinedMult, qIntSq]

end FloorDiagram

open FloorDiagram in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_02770_c2.main := by
  intro V E L _ _ _ _ G g₀ d h
  refine ⟨⟨lemma47 h, ?_⟩, ?_, two h, refined G⟩
  · have h1 := lemma47 h
    have h2 := card_split h
    have h3 := euler h
    have h4 := h.degree_pos
    omega
  · rintro rfl; exact marking h
