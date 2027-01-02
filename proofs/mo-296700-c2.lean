import OMAStatements.S_mo_296700_c2
import Mathlib.Topology.Constructions
import Mathlib.Data.Nat.Find
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order

open OMA.S_mo_296700_c2

variable {X : Type} [PartialOrder X] [TopologicalSpace X]

private theorem monoOfCont (h : alex X) {f : X → X} (hf : Continuous f) :
    Monotone f := by
  intro x y xy
  have hc : IsClosed {z | z ≤ f y} :=
    (h _).mpr fun _ _ e hz => e.trans hz
  exact (h _).mp (hc.preimage hf) xy (show f y ≤ f y from le_rfl)

private theorem inducedAlex (h : alex X) (C : Set X) : alex C := by
  intro D
  constructor
  · intro hc
    obtain ⟨A,hA,rfl⟩ := isClosed_induced_iff.mp hc
    exact fun x y e hy => (h A).mp hA (show x.val ≤ y.val from e) hy
  · intro hl
    let T : Set X := {x | ∃ y ∈ D, x ≤ y.val}
    have ht : IsClosed T := by
      apply (h T).mpr
      rintro x z xz ⟨y,hy,zy⟩
      exact ⟨y,hy,xz.trans zy⟩
    refine isClosed_induced_iff.mpr ⟨T,ht,?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,xy⟩
      exact hl (show x ≤ y from xy) hy
    · exact fun hx => ⟨x,hx,le_rfl⟩

private theorem contOfMono (h : alex X) {f : X → X} (hf : Monotone f) :
    Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro D hd
  exact (h _).mpr fun x y e hy => (h D).mp hd (hf e) hy

private theorem forkClosed (h : alex X) (a b : X) :
    IsClosed (fork a b) := by
  apply (h _).mpr
  rintro x y xy (e|e)
  · exact Or.inl (xy.trans e)
  · exact Or.inr (xy.trans e)

private theorem filtered (h : alex X) (hs : star X) (a b : X) :
    ∃ c, c ≤ a ∧ c ≤ b := by
  classical
  by_contra hn
  have noboth (c : X) (e : c ≤ a) (d : c ≤ b) : False := hn ⟨c,e,d⟩
  let A : ↥(fork a b) := ⟨a,Or.inl le_rfl⟩
  let B : ↥(fork a b) := ⟨b,Or.inr le_rfl⟩
  let f (x : ↥(fork a b)) := if x.val ≤ a then B else A
  have hm : Monotone f := by
    intro x y xy
    have he : x.val ≤ a ↔ y.val ≤ a := by
      refine ⟨fun hx => ?_,fun hy => le_trans xy hy⟩
      exact (show y.val ≤ a ∨ y.val ≤ b from y.property).resolve_right
        (fun hy => noboth _ hx (le_trans xy hy))
    simp [f,he]
  obtain ⟨x,hx⟩ := hs _ (forkClosed h a b) ⟨a,A.property⟩ f
    (contOfMono (inducedAlex h _) hm)
  dsimp [f] at hx
  split at hx
  · rename_i e
    subst x
    exact noboth b e le_rfl
  · rename_i e
    subst x
    exact e le_rfl

private theorem least (h : alex X) (hs : star X) [Nonempty X] :
    ∃ b : X, ∀ x, b ≤ x := by
  classical
  have bound (C : Set Xᵒᵈ) (hc : IsChain (· ≤ ·) C) : BddAbove C := by
    by_contra hn
    let T (x : X) : Set X := {z | OrderDual.toDual z ∈ C ∧ ¬ x ≤ z}
    have nt (x : X) : (T x).Nonempty := by
      by_contra h0
      apply hn
      refine ⟨OrderDual.toDual x,?_⟩
      intro z hz
      by_contra hz'
      exact h0 ⟨OrderDual.ofDual z,hz,hz'⟩
    let w : WellFounded (@WellOrderingRel X) := IsWellFounded.wf
    let f (x : X) := w.min (T x) (nt x)
    have spec (x : X) : OrderDual.toDual (f x) ∈ C ∧ ¬ x ≤ f x :=
      w.min_mem _ (nt x)
    have hm : Monotone f := by
      intro x y xy
      rcases hc.total (spec x).1 (spec y).1 with hyx|hxy
      · have e : f y ≤ f x := hyx
        have a : f y ∈ T x := ⟨(spec y).1,fun h0 => (spec x).2 (h0.trans e)⟩
        have b : f x ∈ T y := ⟨(spec x).1,fun h0 => (spec x).2 (xy.trans h0)⟩
        rcases trichotomous_of WellOrderingRel (f x) (f y) with r|r|r
        · exact False.elim ((w.not_lt_min (T y) b) r)
        · exact le_of_eq r
        · exact False.elim ((w.not_lt_min (T x) a) r)
      · exact hxy
    let F (x : ↥(Set.univ : Set X)) : ↥(Set.univ : Set X) := ⟨f x.val,trivial⟩
    have Fm : Monotone F := fun _ _ e => hm e
    obtain ⟨x,hx⟩ := hs _ isClosed_univ Set.univ_nonempty F
      (contOfMono (inducedAlex h _) Fm)
    exact (spec x.val).2 (le_of_eq (congrArg Subtype.val hx).symm)
  obtain ⟨m,hmin⟩ := zorn_le bound
  refine ⟨OrderDual.ofDual m, fun x => ?_⟩
  obtain ⟨c,cm,cx⟩ := filtered h hs (OrderDual.ofDual m) x
  have mc : m ≥ OrderDual.toDual c := hmin (show m ≤ OrderDual.toDual c from cm)
  exact le_trans (show OrderDual.ofDual m ≤ c from mc) cx

private theorem stationary (h : alex X) (hs : star X) (a : ℕ → X)
    (ha : Monotone a) : ∃ n, a n = a (n+1) := by
  classical
  let C : Set X := {x | ∃ n, x ≤ a n}
  have hc : IsClosed C := by
    apply (h _).mpr
    rintro x y xy ⟨n,hn⟩
    exact ⟨n,xy.trans hn⟩
  have ex (x : C) : ∃ n, x.val ≤ a n := x.property
  let k (x : C) := Nat.find (ex x)
  let f (x : C) : C := ⟨a (k x+1), k x+1, le_rfl⟩
  have hm : Monotone f := by
    intro x y xy
    have e : k x ≤ k y := Nat.find_min' (ex x)
      (le_trans (show x.val ≤ y.val from xy) (Nat.find_spec (ex y)))
    exact ha (Nat.succ_le_succ e)
  obtain ⟨x,hx⟩ := hs C hc ⟨a 0,0,le_rfl⟩ f (contOfMono (inducedAlex h C) hm)
  have e : a (k x+1) = x.val := congrArg Subtype.val hx
  exact ⟨k x,le_antisymm (ha (Nat.le_succ _)) (e.le.trans (Nat.find_spec (ex x)))⟩

theorem OMA.solution : type_of% @OMA.S_mo_296700_c2.main := by
  intro X _ _ _ h
  constructor
  · constructor
    · exact fun hs => ⟨least h hs,stationary h hs⟩
    · rintro ⟨⟨b,hb⟩,hs⟩ C hc ⟨y,hy⟩ f hf
      let a : ↥C := ⟨b,(h _).mp hc (hb y) hy⟩
      have hm := monoOfCont (inducedAlex h C) hf
      have chain (n : ℕ) : f^[n] a ≤ f^[n+1] a := by
        induction n with
        | zero => exact hb _
        | succ n ih =>
          rw [Function.iterate_succ_apply' f (n+1),Function.iterate_succ_apply' f n]
          rw [Function.iterate_succ_apply' f n] at ih
          exact hm ih
      obtain ⟨n,hn⟩ := hs (fun n => (f^[n] a).val)
        (monotone_nat_of_le_succ (fun n => chain n))
      refine ⟨f^[n] a,?_⟩
      rw [← Function.iterate_succ_apply' f n a]
      exact Subtype.ext hn.symm
  · intro a b u ab ba au bu
    refine ⟨forkClosed h a b,⟨a,Or.inl le_rfl⟩,?_⟩
    rintro ⟨r,hr,mem,fix⟩
    have m := monoOfCont h hr
    have A := (fix a (Or.inl le_rfl)).symm.le.trans (m au)
    have B := (fix b (Or.inr le_rfl)).symm.le.trans (m bu)
    rcases mem u with e|e
    · exact ba (B.trans e)
    · exact ab (A.trans e)

