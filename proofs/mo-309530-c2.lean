import OMAStatements.S_mo_309530_c2

open OMA.S_mo_309530_c2 CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DiscreteSpectra

variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasCoproducts.{0} C]
    {I J : Type}

/-- Projecting a finite sum into a summand recovers the appropriate entry. -/
private lemma recover [DecidableEq J] {T : C} (X : J → C)
    (s : Finset J) (u : ∀ j, T ⟶ X j) (j : J) (hu : j ∉ s → u j = 0) :
    (∑ k ∈ s, u k ≫ Sigma.ι X k) ≫ Sigma.π X j = u j := by
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    rw [Category.assoc, Sigma.ι_π_of_ne X h, comp_zero]
  · intro h
    rw [hu h, zero_comp, zero_comp]

private lemma single_injective (T : C) (X : J → C) :
    Function.Injective (singleMap T X) := by
  classical
  intro u v h
  apply DFinsupp.ext
  intro j
  have e (d : Π₀ j, T ⟶ X j) : singleMap T X d ≫ Sigma.π X j = d j :=
    recover X d.support d j DFinsupp.notMem_support_iff.mp
  rw [← e u, h, e v]

open scoped Classical in
private lemma diagram_entry (T : I → C) (X : J → I → C)
    (u : Π₀ j, ∀ i, T i ⟶ X j i) (i : I) (j : J) :
    diagramMap T X u i ≫ Sigma.π (fun k => X k i) j = u j i := by
  classical
  apply recover _ u.support (fun k => u k i) j
  intro h
  rw [DFinsupp.notMem_support_iff.mp h]
  rfl

private lemma diagram_injective (T : I → C) (X : J → I → C) :
    Function.Injective (diagramMap T X) := by
  intro u v h
  apply DFinsupp.ext
  intro j
  funext i
  rw [← diagram_entry T X u i j, h, diagram_entry]

/-- Use one copy of the entire diagram per coordinate. Map the i-th spectrum
into the i-th summand. A shared finite support for this map detects every
nonzero coordinate. -/
private lemma support_finite {T : I → C} (hT : DiagramCompact T) :
    {i | ¬ IsZero (T i)}.Finite := by
  classical
  let X : I → I → C := fun _ => T
  let g : ∀ i, T i ⟶ ∐ (fun k => X k i) := fun i => Sigma.ι (fun k => X k i) i
  obtain ⟨u, hu⟩ := (hT I X).2 g
  refine u.support.finite_toSet.subset ?_
  intro i hi
  by_contra h
  have hv : u i = 0 := DFinsupp.notMem_support_iff.mp h
  have e := diagram_entry T X u i i
  rw [hu, hv] at e
  apply hi
  rw [IsZero.iff_id_eq_zero]
  simpa [g, X] using e

/-- Test compactness at i by extending the target family constantly and a
single map by zero in the other coordinates. -/
private lemma compact_coordinate {T : I → C} (hT : DiagramCompact T) (i : I) :
    SingleCompact (T i) := by
  classical
  intro J X
  refine ⟨single_injective _ _, ?_⟩
  intro g
  let Y : J → I → C := fun j _ => X j
  let h : ∀ k, T k ⟶ ∐ X := Function.update (fun _ => 0) i g
  obtain ⟨u, hu⟩ := (hT J Y).2 h
  let v : Π₀ j, T i ⟶ X j := DFinsupp.mk u.support (fun j => u j.val i)
  refine ⟨v, ?_⟩
  have hv : v.support ⊆ u.support := DFinsupp.support_mk_subset
  have h0 : h i = g := Function.update_self _ _ _
  refine Eq.trans ?_ ((congrFun hu i).trans h0)
  unfold singleMap
  rw [DFinsupp.sum_of_support_subset hv (by intros; simp)]
  unfold diagramMap DFinsupp.sum
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [v, DFinsupp.mk_apply, hj, ↓reduceDIte]
  rfl

private lemma compact_of_support {T : I → C} (hs : {i | ¬ IsZero (T i)}.Finite)
    (hc : ∀ i, SingleCompact (T i)) : DiagramCompact T := by
  classical
  intro J X
  refine ⟨diagram_injective _ _, ?_⟩
  intro g
  have he (i : I) : ∃ u : Π₀ j, T i ⟶ X j i,
      singleMap (T i) (fun j => X j i) u = g i :=
    (hc i J (fun j => X j i)).2 (g i)
  choose u hu using he
  let s := hs.toFinset.biUnion (fun i => (u i).support)
  let v : Π₀ j, ∀ i, T i ⟶ X j i := DFinsupp.mk s (fun j i => u i j.val)
  have hv : v.support ⊆ s := DFinsupp.support_mk_subset
  refine ⟨v, ?_⟩
  funext i
  by_cases hi : IsZero (T i)
  · exact hi.eq_of_src _ _
  have hsub : (u i).support ⊆ s := fun j hj =>
    Finset.mem_biUnion.mpr ⟨i, hs.mem_toFinset.mpr hi, hj⟩
  refine Eq.trans ?_ (hu i)
  unfold diagramMap singleMap
  rw [DFinsupp.sum_of_support_subset hv (by intros; simp),
    DFinsupp.sum_of_support_subset hsub (by intros; simp)]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [v, DFinsupp.mk_apply, hj, ↓reduceDIte]

/-- Supply the trivial based space outside the support. -/
private abbrev ptCW : Topology.RelCWComplex (Set.univ : Set Unit) {()} where
  cell _ := Empty
  map _ j := nomatch j
  source_eq _ j := nomatch j
  continuousOn _ j := nomatch j
  continuousOn_symm _ j := nomatch j
  pairwiseDisjoint' := by
    intro x
    exact isEmptyElim x.2
  disjointBase' _ j := nomatch j
  mapsTo _ j := nomatch j
  closed' _ _ _ := isClosed_discrete _
  isClosedBase := isClosed_singleton
  union' := by ext x; cases x; simp

private def pt : FiniteCW where
  space := Unit
  base := ()
  cw := ptCW
  finite := by
    apply (@Topology.RelCWComplex.finite_iff_finite_cells Unit _ _ _ ptCW).mpr
    change Finite (Σ _ : ℕ, Empty)
    exact Finite.of_injective (fun p : Σ _ : ℕ, Empty => p.2) (fun p => isEmptyElim p.2)

private lemma point_of_empty (A : FiniteCW) (h : IsEmpty A.cells) :
    Subsingleton A.space := by
  have e (x : A.space) : x = A.base := by
    have hx : x ∈ (Set.univ : Set A.space) := Set.mem_univ _
    rw [← A.cw.union'] at hx
    rcases hx with hbase | hcell
    · exact hbase
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hcell
      obtain ⟨j, _⟩ := Set.mem_iUnion.mp hn
      exact (h.false ⟨n, j⟩).elim
  exact ⟨fun x y => (e x).trans (e y).symm⟩

private lemma cells_finite (S : Set I) (hs : S.Finite) (A : I → FiniteCW)
    (hz : ∀ i, i ∉ S → A i = pt) : Finite (Σ i, (A i).cells) := by
  have hS : Finite S := hs.to_subtype
  have hA (i : S) : Finite (A i.val).cells :=
    (@Topology.RelCWComplex.finite_iff_finite_cells _ (A i.val).top _ _ (A i.val).cw).mp (A i.val).finite
  let f : (Σ i : S, (A i.val).cells) → (Σ i, (A i).cells) :=
    fun p => ⟨p.1.val, p.2⟩
  apply Finite.of_surjective f
  rintro ⟨i, c⟩
  have hi : i ∈ S := by
    by_contra h
    rw [hz i h] at c
    exact isEmptyElim (show Empty from c.2)
  exact ⟨⟨⟨i, hi⟩, c⟩, rfl⟩

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    {E : FiniteCW → C}

omit [HasCoproducts C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Preadditive C] in
/-- Iterating reduced suspension produces a finite space realizing any
nonnegative shift of an ordinary suspension spectrum. -/
private lemma raise (hw : ∀ A, ∃ B, Suspends A B)
    (hsusp : ∀ A B, Suspends A B → Nonempty ((E A)⟦(1 : ℤ)⟧ ≅ E B))
    (A : FiniteCW) (n : ℕ) : ∃ B, Nonempty ((E A)⟦(n : ℤ)⟧ ≅ E B) := by
  induction n with
  | zero => exact ⟨A, ⟨(shiftFunctorZero C ℤ).app _⟩⟩
  | succ m ih =>
    obtain ⟨B, ⟨e⟩⟩ := ih
    obtain ⟨D, hBD⟩ := hw B
    obtain ⟨d⟩ := hsusp B D hBD
    refine ⟨D, ⟨?_⟩⟩
    exact ((shiftFunctorAdd' C (m : ℤ) 1 ((m + 1 : ℕ) : ℤ) (by simp)).app (E A)) ≪≫
      (shiftFunctor C (1 : ℤ)).mapIso e ≪≫ d

private lemma simultaneous {T : I → C}
    (hpt : ∀ A : FiniteCW, Subsingleton A.space → IsZero (E A))
    (hw : ∀ A, ∃ B, Suspends A B)
    (hsusp : ∀ A B, Suspends A B → Nonempty ((E A)⟦(1 : ℤ)⟧ ≅ E B))
    (hclass : ∀ X : C, SingleCompact X ↔
      ∃ (a : ℤ) (A : FiniteCW), Nonempty (X ≅ (E A)⟦a⟧))
    (hT : DiagramCompact T) : ∃ n, ∀ m ≥ n, Presentation E T m := by
  classical
  let S := {i | ¬ IsZero (T i)}
  have hs : S.Finite := support_finite hT
  have e (i : I) : ∃ (a : ℤ) (A : FiniteCW), Nonempty (T i ≅ (E A)⟦a⟧) :=
    (hclass _).mp (compact_coordinate hT i)
  choose a Y he using e
  let N := fun i => (-a i).toNat
  refine ⟨hs.toFinset.sup N, ?_⟩
  intro m hm
  have lift (i : S) : ∃ A, Nonempty ((T i)⟦(m : ℤ)⟧ ≅ E A) := by
    have hi : (-a i.val).toNat ≤ m :=
      (Finset.le_sup (f := N) (hs.mem_toFinset.mpr i.property)).trans hm
    let k := (a i + (m : ℤ)).toNat
    have hk : a i + (m : ℤ) = (k : ℤ) := by unfold k; omega
    obtain ⟨B, ⟨f⟩⟩ := raise hw hsusp (Y i) k
    obtain ⟨d⟩ := he i
    refine ⟨B, ⟨?_⟩⟩
    exact (shiftFunctor C (m : ℤ)).mapIso d ≪≫
      ((shiftFunctorAdd' C (a i) (m : ℤ) (k : ℤ) hk).app (E (Y i))).symm ≪≫ f
  choose B hB using lift
  let A (i : I) := if h : i ∈ S then B ⟨i, h⟩ else pt
  refine ⟨A, cells_finite S hs A (fun i hi => dif_neg hi), ?_⟩
  intro i
  by_cases hi : i ∈ S
  · rw [show A i = B ⟨i, hi⟩ from dif_pos hi]
    exact hB ⟨i, hi⟩
  · have hz : IsZero (T i) := not_not.mp hi
    rw [show A i = pt from dif_neg hi]
    exact ⟨((shiftFunctor C (m : ℤ)).map_isZero hz).iso (hpt pt (inferInstanceAs (Subsingleton Unit)))⟩

private lemma compact_presentation {T : I → C}
    (hpt : ∀ A : FiniteCW, Subsingleton A.space → IsZero (E A))
    (hclass : ∀ X : C, SingleCompact X ↔
      ∃ (a : ℤ) (A : FiniteCW), Nonempty (X ≅ (E A)⟦a⟧))
    (hm : FiniteDiagram E T) : DiagramCompact T := by
  classical
  obtain ⟨a, A, hA, h⟩ := hm
  apply compact_of_support
  · let p : (Σ i, (A i).cells) → I := fun x => x.1
    refine (Set.finite_range p).subset ?_
    intro i hi
    by_contra he
    have hc : IsEmpty (A i).cells := ⟨fun c => he ⟨⟨i, c⟩, rfl⟩⟩
    obtain ⟨e⟩ := h i
    have hz : IsZero (E (A i)) := hpt _ (point_of_empty _ hc)
    exact hi (((shiftFunctor C a).map_isZero hz).of_iso e)
  · exact fun i => (hclass _).mpr ⟨a, A i, h i⟩

omit [HasCoproducts C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Preadditive C] in
private lemma desuspend {T : I → C} {m : ℕ} (h : Presentation E T m) :
    FiniteDiagram E T := by
  obtain ⟨A, hA, he⟩ := h
  refine ⟨-(m : ℤ), A, hA, ?_⟩
  intro i
  obtain ⟨e⟩ := he i
  exact ⟨((shiftFunctorCompIsoId C (m : ℤ) (-(m : ℤ)) (add_neg_cancel _)).app (T i)).symm ≪≫
    (shiftFunctor C (-(m : ℤ))).mapIso e⟩

end DiscreteSpectra
open DiscreteSpectra

theorem OMA.solution : type_of% @OMA.S_mo_309530_c2.main := by
  intro C _ _ _ I T
  refine ⟨⟨fun h => ⟨support_finite h, compact_coordinate h⟩,
    fun h => compact_of_support h.1 h.2⟩, ?_⟩
  intro _ _ E hpt hw hsusp hclass
  have forward : DiagramCompact T → ∃ n, ∀ m ≥ n, Presentation E T m :=
    simultaneous hpt hw hsusp hclass
  have back : FiniteDiagram E T → DiagramCompact T := compact_presentation hpt hclass
  have pick : (∃ n, ∀ m ≥ n, Presentation E T m) → FiniteDiagram E T := by
    rintro ⟨n, h⟩
    exact desuspend (h n le_rfl)
  exact ⟨⟨fun h => pick (forward h), back⟩, ⟨forward, fun h => back (pick h)⟩⟩

end
