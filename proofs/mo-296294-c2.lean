import OMAStatements.S_mo_296294_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_296294_c2

private theorem twoColumns {A B C D E : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (u : A →+ B) (a : B →+ C) (b : C →+ D) (v : D →+ E)
    (hu : Function.Exact u a) (ha : Function.Exact a b) (hb : Function.Exact b v) :
    ∃ (i : (B ⧸ u.range) →+ C) (p : C →+ v.ker),
      (∀ x, i (QuotientAddGroup.mk x) = a x) ∧
      (∀ y, (p y).val = b y) ∧
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p := by
  have he : u.range = a.ker := (AddMonoidHom.exact_iff.mp hu).symm
  let i := QuotientAddGroup.lift u.range a he.le
  let p := b.codRestrict v.ker (fun x => hb.apply_apply_eq_zero x)
  refine ⟨i, p, fun _ => rfl, fun _ => rfl,
    (QuotientAddGroup.injective_lift_iff u.range a he.le).mpr he, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (ha y).mp (congrArg Subtype.val hy)
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective u.range x
      exact Subtype.ext (ha.apply_apply_eq_zero z)
  · intro z
    obtain ⟨y, hy⟩ := (hb z.val).mp z.property
    exact ⟨y, Subtype.ext hy⟩

private theorem reflected (I : Type) (R : Coeff) :
    Nonempty ((d (bouquet I) R).ker ≃+ (R.O × (I → R.c.ker))) ∧
    ∀ y : C1 (bouquet I) R, y ∈ (d (bouquet I) R).range ↔
      ∀ i : I, y.2 i ∈ R.c.range := by
  have eq (x : C0 (bouquet I) R) (i : I) :
      (d (bouquet I) R x).2 i = R.c (x.1 (some i) - x.1 none) := by
    rw [map_sub]
    rfl
  have zero (x : (d (bouquet I) R).ker) (i : I) :
      R.c (x.val.1 (some i) - x.val.1 none) = 0 := by
    rw [← eq]
    exact congrArg (fun z : C1 (bouquet I) R => z.2 i) x.property
  let make (p : R.O × (I → R.c.ker)) : C0 (bouquet I) R :=
    (fun v : Option I => match v with
      | none => p.1
      | some j => p.1 + (p.2 j).val, 0)
  have hmake (p : R.O × (I → R.c.ker)) : make p ∈ (d (bouquet I) R).ker := by
    apply Prod.ext
    · exact funext fun e => Empty.elim e
    · funext i
      exact (eq (make p) i).trans (by
        change R.c (p.1 + (p.2 i).val - p.1) = 0
        rw [add_sub_cancel_left]
        exact (p.2 i).property)
  constructor
  · refine ⟨{ toFun := fun x => (x.val.1 none, fun i =>
                ⟨x.val.1 (some i) - x.val.1 none, zero x i⟩)
              invFun := fun p => ⟨make p, hmake p⟩
              left_inv := ?_
              right_inv := ?_
              map_add' := ?_ }⟩
    · intro x
      apply Subtype.ext
      apply Prod.ext
      · funext v
        change Option I at v
        cases v with
        | none => rfl
        | some j => exact add_sub_cancel _ _
      · exact funext fun e => Empty.elim e
    · intro p
      refine Prod.ext rfl ?_
      funext i
      exact Subtype.ext (add_sub_cancel_left _ _)
    · intro x y
      refine Prod.ext rfl ?_
      funext i
      apply Subtype.ext
      change x.val.1 (some i) + y.val.1 (some i) - (x.val.1 none + y.val.1 none) =
        (x.val.1 (some i) - x.val.1 none) + (y.val.1 (some i) - y.val.1 none)
      abel
  intro y
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨_, (eq x i).symm⟩
  · intro hy
    choose f hf using fun i => (show ∃ z, R.c z = y.2 i from hy i)
    let x : C0 (bouquet I) R := (fun v : Option I => v.elim 0 f, 0)
    refine ⟨x, Prod.ext (funext fun e => Empty.elim e) ?_⟩
    funext i
    refine (eq x i).trans ?_
    change R.c (f i - 0) = y.2 i
    rw [sub_zero, hf]

theorem OMA.solution : type_of% @OMA.S_mo_296294_c2.main := by
  refine ⟨?_, reflected⟩
  intro G R KR δ a b hd hn D hb ha hm q
  have formula (t : ℤ) (x : C0 G (R t)) : D t x = d G (R t) x := by
    let y := ends G (R t) false x
    let z := ends G (R t) true x
    have h : (y,z) = (y,y) + (0,z-y) := Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
    change δ t (y,z) = z-y
    rw [h, map_add, hd, hn, zero_add]
  refine ⟨formula q, twoColumns _ (a q) (b (q+1)) _ ?_ (hm q) ?_⟩
  · rw [← funext (formula q)]
    exact ha q
  · rw [← funext (formula (q+1))]
    exact hb (q+1)
