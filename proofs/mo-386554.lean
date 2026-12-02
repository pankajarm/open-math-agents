import OMAStatements.S_mo_386554
import Mathlib

namespace OMA.W279b

open CategoryTheory Opposite

universe u

abbrev K := AlgebraicClosure (ZMod 2)

section gen

variable {I : Type} (S : I → Subfield K)

noncomputable def F : CommRingCat.{u}ᵒᵖ ⥤ Type u where
  obj X := {φ : X.unop →+* K // ∃ i, ∀ a, φ a ∈ S i}
  map f := ↾(fun x => ⟨x.1.comp f.unop.hom, by obtain ⟨i, hi⟩ := x.2; exact ⟨i, fun a => hi _⟩⟩)
  map_id := by intros; rfl
  map_comp := by intros; rfl

noncomputable def cr {A : Type u} [CommRing A] (φ : A →+* K) (i : I) (h : ∀ a, φ a ∈ S i) :
    A →+* ULift.{u} (S i) :=
  ULift.ringEquiv.symm.toRingHom.comp (φ.codRestrict (S i) h)

noncomputable def ob (i : I) : (F.{u} S).Elements :=
  ⟨op (CommRingCat.of (ULift.{u} (S i))),
    ⟨(S i).subtype.comp ULift.ringEquiv.toRingHom, ⟨i, fun a => (ULift.ringEquiv a).2⟩⟩⟩

noncomputable def toOb (X : (F.{u} S).Elements) (i : I) (h : ∀ a, X.2.1 a ∈ S i) :
    ob S i ⟶ X :=
  ⟨(CommRingCat.ofHom (cr S X.2.1 i h)).op, by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    rfl⟩

variable (hS : ∀ i j, ∃ k, S i ≤ S k ∧ S j ≤ S k)

include hS in
theorem cof : IsCofilteredOrEmpty (F.{u} S).Elements where
  cone_objs X Y := by
    obtain ⟨i, hi⟩ := X.2.2
    obtain ⟨j, hj⟩ := Y.2.2
    obtain ⟨k, hik, hjk⟩ := hS i j
    exact ⟨ob S k, toOb S X k (fun a => hik (hi a)), toOb S Y k (fun a => hjk (hj a)), trivial⟩
  cone_maps X Y f g := by
    obtain ⟨i, hi⟩ := X.2.2
    refine ⟨ob S i, toOb S X i hi, ?_⟩
    apply CategoryOfElements.ext
    rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h1 := congrArg (fun x => x.1 a) f.2
    have h2 := congrArg (fun x => x.1 a) g.2
    simp only [F] at h1 h2
    apply ULift.ext
    apply Subtype.ext
    exact h1.trans h2.symm

include hS in
theorem insm [Nonempty I] : InitiallySmall.{u} (F.{u} S).Elements := by
  have := cof S hS
  refine initiallySmall_of_small_weakly_initial_set (Set.range (ob.{u} S)) ?_
  intro X
  obtain ⟨i, hi⟩ := X.2.2
  exact ⟨ob S i, Set.mem_range_self i, ⟨toOb S X i hi⟩⟩

include hS in
theorem cof' [Nonempty I] : IsCofiltered (F.{u} S).Elements := by
  have := cof S hS
  have : Nonempty (F.{u} S).Elements := ⟨ob S (Classical.arbitrary I)⟩
  exact {}

end gen

def topOf {C : Type*} [Category C] (G : C ⥤ Type u) [IsCofilteredOrEmpty G.Elements] :
    GrothendieckTopology C where
  sieves X := {R | ∀ x : G.obj X, ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : G.obj Y), G.map f y = x}
  top_mem' X := fun x => ⟨X, 𝟙 X, trivial, x, by simp⟩
  pullback_stable' := by
    intro X Y R f hR x
    obtain ⟨Z, g, hg, y, hy⟩ := hR (G.map f x)
    let e1 : G.Elements := ⟨Y, x⟩
    let e2 : G.Elements := ⟨Z, y⟩
    let t : G.Elements := ⟨X, G.map f x⟩
    let m1 : e1 ⟶ t := ⟨f, rfl⟩
    let m2 : e2 ⟶ t := ⟨g, hy⟩
    obtain ⟨W, i, j, hij⟩ := IsCofilteredOrEmpty.cone_objs e1 e2
    obtain ⟨W', k, hk⟩ := IsCofilteredOrEmpty.cone_maps (i ≫ m1) (j ≫ m2)
    refine ⟨W'.1, (k ≫ i).1, ?_, W'.2, (k ≫ i).2⟩
    have h := congrArg Subtype.val hk
    simp only [CategoryOfElements.comp_val] at h
    show R ((k ≫ i).1 ≫ f)
    have : (k ≫ i).1 ≫ f = (k.1 ≫ j.1) ≫ g := by
      simp only [CategoryOfElements.comp_val, Category.assoc]
      exact h
    rw [this]
    exact R.downward_closed hg _
  transitive' := by
    intro X R hR T hT x
    obtain ⟨Y, f, hf, y, hy⟩ := hR x
    obtain ⟨Z, g, hg, z, hz⟩ := hT hf y
    exact ⟨Z, g ≫ f, hg, z, by rw [G.map_comp]; simp [hz, hy]⟩

section pt

variable {I : Type} (S : I → Subfield K) (hS : ∀ i j, ∃ k, S i ≤ S k ∧ S j ≤ S k)

include hS in
theorem zar_le : OMA.S_mo_386554.zariski.{u} ≤ @topOf _ _ (F.{u} S) (cof S hS) := by
  apply sInf_le
  intro A ι f hf x
  obtain ⟨φ, i, hi⟩ := x
  have hex : ∃ j, φ (f j) ≠ 0 := by
    by_contra hne
    push Not at hne
    have hle : Ideal.span (Set.range f) ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hne j
    rw [hf] at hle
    have : (1 : A) ∈ RingHom.ker φ := hle Submodule.mem_top
    simp at this
  obtain ⟨j, hj⟩ := hex
  let φ' : A →+* S i := φ.codRestrict (S i) hi
  have hu : IsUnit (φ' (f j)) := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply hj
    have := congrArg Subtype.val h
    simpa [φ'] using this
  let y' := IsLocalization.Away.lift (S := Localization.Away (f j)) (f j) hu
  refine ⟨op (CommRingCat.of (Localization.Away (f j))),
    (CommRingCat.ofHom (algebraMap A (Localization.Away (f j)))).op, ?_,
    ⟨(S i).subtype.comp y', ⟨i, fun a => (y' a).2⟩⟩, ?_⟩
  · exact Sieve.le_generate _ _ _ (Presieve.ofArrows.mk j)
  · apply Subtype.ext
    apply RingHom.ext
    intro a
    show ((S i).subtype.comp y') (algebraMap A (Localization.Away (f j)) a) = φ a
    simp [y', φ']

noncomputable def pt [Nonempty I] : GrothendieckTopology.Point.{u} OMA.S_mo_386554.zariski.{u} where
  fiber := F.{u} S
  isCofiltered := cof' S hS
  initiallySmall := insm S hS
  jointly_surjective R hR x := by
    have := zar_le S hS _ hR
    exact this x

end pt

noncomputable def S₂ (n : ℕ) : Subfield K :=
  (iterateFrobenius K 2 n.factorial).eqLocusField (RingHom.id K)

theorem memS2 {n : ℕ} {x : K} : x ∈ S₂ n ↔ x ^ (2 ^ n.factorial) = x := by
  simp [S₂, RingHom.mem_eqLocusField, iterateFrobenius_def]

theorem pow_iter (x : K) (a : ℕ) (h : x ^ (2 ^ a) = x) (k : ℕ) : x ^ (2 ^ (a * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem S2_mono {n m : ℕ} (h : n ≤ m) : S₂ n ≤ S₂ m := by
  intro x hx
  rw [memS2] at hx ⊢
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  rw [hc]
  exact pow_iter x _ hx c

theorem S2_dir (i j : ℕ) : ∃ k, S₂ i ≤ S₂ k ∧ S₂ j ≤ S₂ k :=
  ⟨max i j, S2_mono (le_max_left _ _), S2_mono (le_max_right _ _)⟩

theorem elem (x : K) : ∃ n, x ∈ S₂ n := by
  let L := IntermediateField.adjoin (ZMod 2) ({x} : Set K)
  have hint : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional (ZMod 2) L := IntermediateField.adjoin.finiteDimensional hint
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = 2 ^ Module.finrank (ZMod 2) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := L), ZMod.card]
  have hd : 0 < Module.finrank (ZMod 2) L := Module.finrank_pos
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self (ZMod 2) x
  have hpow := FiniteField.pow_card (⟨x, hx⟩ : L)
  rw [hcard] at hpow
  have hpow' : x ^ (2 ^ Module.finrank (ZMod 2) L) = x := congrArg Subtype.val hpow
  refine ⟨Module.finrank (ZMod 2) L, ?_⟩
  rw [memS2]
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hd le_rfl
  rw [hc]
  exact pow_iter x _ hpow' c

theorem fp (A : Type u) [CommRing A] [Algebra.FinitePresentation ℤ A] (φ : A →+* K) :
    ∃ n, ∀ a, φ a ∈ S₂ n := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  choose N hN using fun a : A => elem (φ a)
  refine ⟨s.sup N, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin ℤ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact S2_mono (Finset.le_sup hx) (hN x)
  | algebraMap r => simp only [algebraMap_int_eq, eq_intCast, map_intCast]; exact intCast_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem noinj (ψ : ULift.{u} K →+* K) (n : ℕ) : ¬ ∀ a, ψ a ∈ S₂ n := by
  classical
  intro h
  set q := 2 ^ n.factorial with hq
  have hq1 : 1 < q := Nat.one_lt_pow (Nat.factorial_ne_zero n) (by norm_num)
  have hne := FiniteField.X_pow_card_sub_X_ne_zero K hq1
  set P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hmem : ∀ a, ψ a ∈ P.roots.toFinset := by
    intro a
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    have := memS2.mp (h a)
    simp only [P, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hq, this, sub_self]
  have : Finite (ULift.{u} K) :=
    Finite.of_injective (fun a => (⟨ψ a, hmem a⟩ : P.roots.toFinset)) (by
      intro a b hab
      exact ψ.injective (congrArg Subtype.val hab))
  have : Finite K := Finite.of_equiv _ Equiv.ulift
  exact not_finite K

noncomputable def S₁ (_ : Unit) : Subfield K := ⊤

theorem S1_dir (i j : Unit) : ∃ k, S₁ i ≤ S₁ k ∧ S₁ j ≤ S₁ k := ⟨(), le_rfl, le_rfl⟩

end OMA.W279b

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_386554.main := by
  refine ⟨OMA.W279b.pt OMA.W279b.S₁ OMA.W279b.S1_dir,
    OMA.W279b.pt OMA.W279b.S₂ OMA.W279b.S2_dir, ⟨?_⟩, ⟨fun e => ?_⟩⟩
  · refine NatIso.ofComponents (fun X => Equiv.toIso
      { toFun := fun x => ⟨x.1, @OMA.W279b.fp _ _ X.property x.1⟩
        invFun := fun y => ⟨y.1, ⟨(), fun _ => Subfield.mem_top _⟩⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }) ?_
    intros
    rfl
  · let x : (OMA.W279b.F.{_} OMA.W279b.S₁).obj
        (op (CommRingCat.of (ULift OMA.W279b.K))) :=
      ⟨ULift.ringEquiv.toRingHom, ⟨(), fun _ => Subfield.mem_top _⟩⟩
    obtain ⟨ψ, n, hn⟩ := e.inv.hom.app _ x
    exact OMA.W279b.noinj ψ n hn

