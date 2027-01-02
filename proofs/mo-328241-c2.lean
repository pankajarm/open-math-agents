import OMAStatements.S_mo_328241_c2

open OMA.S_mo_328241_c2
open scoped Classical DirectSum TensorProduct
variable {R C : Type} [CommRing R] (S : Signature R C)
variable {L : List C} {y : C}

private lemma oneTree (t : Tree C L y) (v : (eval S t).src.V) :
    (eval S t).fn v ∈ generated S L y := by
  refine ⟨DirectSum.lof R (Tree C L y) (fun i => (eval S i).src.V) t v, ?_⟩
  simp only [phi, DirectSum.toModule_lof]

private lemma byTrees (P : (S.O L y).V → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (t : Tree C L y) v, P ((eval S t).fn v))
    {z} (h : z ∈ generated S L y) : P z := by
  rcases h with ⟨w, rfl⟩
  induction w using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb
  | of t v =>
    change P (phi S L y (DirectSum.lof R (Tree C L y) (fun i => (eval S i).src.V) t v))
    rw [phi, DirectSum.toModule_lof]
    exact single _ _

private lemma inside (U) (h : Closed S U) {L y} (t : Tree C L y) :
    ∀ v, (eval S t).fn v ∈ U L y := by
  induction t with
  | edge x =>
    change ∀ v : R, v • S.unit x ∈ U [x] x
    intro v
    exact (U [x] x).smul_mem _ (h.1 x)
  | vertex L y => exact h.2.1 L y
  | graft l m r x y p q hp hq =>
    change ∀ v, TensorProduct.lift ((S.plug l m r x y).compl₁₂
      (eval S p).fn (eval S q).fn) v ∈ U (l ++ m ++ r) y
    intro v
    induction v using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | tmul a b =>
      rw [TensorProduct.lift.tmul]
      exact h.2.2 l m r x y _ (hp a) _ (hq b)

private lemma stable : Closed S (generated S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h := oneTree S (.edge x) (1 : R)
    change (1 : R) • S.unit x ∈ generated S [x] x at h
    rwa [one_smul] at h
  · intro L y a
    exact oneTree S (.vertex L y) a
  · intro l m r x y a ha b hb
    let D := generated S (l ++ m ++ r) y
    refine byTrees S (L := l ++ x :: r) (y := y)
      (fun u => S.plug l m r x y u b ∈ D) ?_ ?_ ?_ ha
    · rw [map_zero, LinearMap.zero_apply]
      exact D.zero_mem
    · intro u v hu hv
      rw [map_add, LinearMap.add_apply]
      exact D.add_mem hu hv
    · intro p u
      refine byTrees S (L := m) (y := x)
        (fun v => S.plug l m r x y ((eval S p).fn u) v ∈ D) ?_ ?_ ?_ hb
      · rw [map_zero]
        exact D.zero_mem
      · intro v w hv hw
        rw [map_add]
        exact D.add_mem hv hw
      · intro q v
        exact oneTree S (.graft l m r x y p q) (u ⊗ₜ[R] v)

theorem OMA.solution : type_of% @OMA.S_mo_328241_c2.main := by
  intro R C _ S
  have least : ∀ U, Closed S U → ∀ L y, generated S L y ≤ U L y := by
    intro U h L y z hz
    exact byTrees S (L := L) (y := y) (fun w => w ∈ U L y) (U L y).zero_mem
      (fun _ _ => (U L y).add_mem) (inside S U h) hz
  refine ⟨stable S, least, ?_, ?_⟩
  · intro h U hU L y
    exact top_unique (by
      intro z _
      exact least U hU L y (show z ∈ generated S L y from h L y z))
  · intro h L y z
    change z ∈ generated S L y
    rw [h (generated S) (stable S)]
    exact Submodule.mem_top


