import Mathlib

/-!
# Components of a Fiber Product

Source: https://mathoverflow.net/questions/177983
Credit: @pankajarm

What is stated:
We refute the asker's proposed weaker differential criterion: it is NOT true that for every
algebraically closed field k of characteristic zero, every triple of smooth irreducible
schemes X, Y, Z of finite type over Spec k, every pair of dominant k-morphisms f : X -> Z
and g : Y -> Z, and every k-rational point p = (x, y) of the fiber product X x_Z Y over
z = f(x) = g(y) at which df|_x + dg|_y : T_x X + T_y Y -> T_z Z is surjective, the point p
must lie in an irreducible component of X x_Z Y that dominates Z.

Reading choices:
- Smooth irreducible schemes of finite type over Spec k are represented using Mathlib's
  AlgebraicGeometry.Scheme.{0} with structure morphisms to Spec (CommRingCat.of k) that
  satisfy Smooth, LocallyOfFiniteType, and QuasiCompact, together with IrreducibleSpace.
- Dominant morphisms f : X -> Z and g : Y -> Z are expressed via DenseRange f.base and
  DenseRange g.base (standard topological dominance of schemes).
- A k-rational point p of X x_Z Y is a section p : Spec k -> pullback f g of the structure
  morphism to Spec k, with projections x = p >> pullback.fst f g, y = p >> pullback.snd f g,
  and z = x >> f = y >> g.
- The Zariski tangent space T_x X at a k-rational point x : Spec k -> X is represented via
  k-linear derivations O_{X, x} -> O_{Spec k, bot} (where O_{Spec k, bot} is canonically
  isomorphic to k), and the differential df|_x : T_x X -> T_z Z is precomposition with the
  stalk map f.stalkMap (x bot).
- An irreducible component C of pullback f g dominating Z is an element
  C in irreducibleComponents (pullback f g) containing p (pt0 k) whose image under
  pullback.fst f g >> f is dense in Z.

Asks left out:
- The open-ended part asking what other weaker conditions on differentials (or local
  coordinates) might suffice is not formalized; we settle the explicit yes/no question
  asked about surjectivity of df|_x + dg|_y in the negative.

How the source settles it:
The source notes that surjectivity of df|_x + dg|_y is not sufficient, using blowups along
a codimension-2 subspace. We give an explicit affine counterexample over C (using the two
standard affine charts of the blowup of A^2 at the origin): X = Y = Z = Spec C[x, y],
f(u, v) = (u, u*v), g(s, t) = (s*t, t), and p = ((0, 0), (0, 0)). Both f and g are dominant,
df|_(0,0) + dg|_(0,0) is surjective onto T_(0,0) A^2, yet in the coordinate ring
C[u, v] tensor_{C[x, y]} C[s, t] we have (1 tensor t) * (v tensor s - 1 tensor 1) = 0, so
every prime ideal contained in the maximal ideal of p contains 1 tensor t; hence every
irreducible component through p maps into V(y) and fails to dominate Z.
-/

namespace OMA.S_mo_177983

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- The unique point of `Spec k` for a field `k`. -/
def pt0 (k : Type) [Field k] : Spec (CommRingCat.of k) :=
  ⟨⊥, Ideal.isPrime_bot⟩

/-- A Zariski tangent vector to a `k`-scheme `(X, sX)` at a `k`-rational point
`x : Spec k ⟶ X`, represented as a `k`-linear derivation from the stalk `O_{X, x}` to
`O_{Spec k, ⊥}` (which is canonically isomorphic to `k`). -/
structure TangentVec {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of k)) (x : Spec (CommRingCat.of k) ⟶ X) where
  toFun : X.presheaf.stalk (x (pt0 k)) →
    (Spec (CommRingCat.of k)).presheaf.stalk (pt0 k)
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) =
    (x.stalkMap (pt0 k)).hom a * toFun b +
    (x.stalkMap (pt0 k)).hom b * toFun a
  map_const : ∀ c : k,
    toFun (X.presheaf.germ ⊤ (x (pt0 k)) trivial
      (sX.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) = 0

/-- The differential `df|_x : T_x X → T_{f(x)} Z` induced by a `k`-morphism `f : X ⟶ Z`. -/
noncomputable def differential {k : Type} [Field k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sZ : Z ⟶ Spec (CommRingCat.of k)}
    (f : X ⟶ Z) (hf : f ≫ sZ = sX) (x : Spec (CommRingCat.of k) ⟶ X)
    (v : TangentVec sX x) : TangentVec sZ (x ≫ f) where
  toFun a := v.toFun ((f.stalkMap (x (pt0 k))).hom a)
  map_add a b := by
    have h : (f.stalkMap (x (pt0 k))).hom (a + b) =
        (f.stalkMap (x (pt0 k))).hom a + (f.stalkMap (x (pt0 k))).hom b :=
      map_add (f.stalkMap (x (pt0 k))).hom a b
    rw [h, v.map_add]
  map_mul a b := by
    have h : (f.stalkMap (x (pt0 k))).hom (a * b) =
        (f.stalkMap (x (pt0 k))).hom a * (f.stalkMap (x (pt0 k))).hom b :=
      map_mul (f.stalkMap (x (pt0 k))).hom a b
    have hcomp : ∀ t : Z.presheaf.stalk ((x ≫ f) (pt0 k)),
        (x.stalkMap (pt0 k)).hom ((f.stalkMap (x (pt0 k))).hom t) =
        ((x ≫ f).stalkMap (pt0 k)).hom t := by
      intro t
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    rw [h, v.map_mul, hcomp a, hcomp b]
  map_const c := by
    have hg := Scheme.Hom.germ_stalkMap_apply f ⊤ (x (pt0 k)) trivial
      (sZ.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
    have h1 : (f.stalkMap (x (pt0 k))).hom
        (Z.presheaf.germ ⊤ ((x ≫ f) (pt0 k)) trivial
          (sZ.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) =
        X.presheaf.germ ⊤ (x (pt0 k)) trivial
          (sX.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
      change (f.stalkMap (x (pt0 k)))
        (Z.presheaf.germ ⊤ (f (x (pt0 k))) trivial
          (sZ.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) = _
      rw [hg, ← hf]
      rfl
    rw [h1]
    exact v.map_const c

/-- Transport a Zariski tangent vector along an equality of `k`-rational points `z₁ = z₂`. -/
noncomputable def castTangentVec {k : Type} [Field k] {Z : Scheme.{0}}
    {sZ : Z ⟶ Spec (CommRingCat.of k)} {z₁ z₂ : Spec (CommRingCat.of k) ⟶ Z}
    (h : z₁ = z₂) (v : TangentVec sZ z₁) : TangentVec sZ z₂ where
  toFun a := v.toFun ((Z.presheaf.stalkCongr (.of_eq (congrArg (fun m => m (pt0 k)) h.symm))).hom a)
  map_add a b := by
    rw [map_add, v.map_add]
  map_mul a b := by
    subst h
    simpa using v.map_mul a b
  map_const c := by
    subst h
    simpa using v.map_const c

theorem main :
    ¬ (∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
        (X Y Z : Scheme.{0})
        (sX : X ⟶ Spec (CommRingCat.of k))
        (sY : Y ⟶ Spec (CommRingCat.of k))
        (sZ : Z ⟶ Spec (CommRingCat.of k))
        [Smooth sX] [Smooth sY] [Smooth sZ]
        [LocallyOfFiniteType sX] [LocallyOfFiniteType sY] [LocallyOfFiniteType sZ]
        [QuasiCompact sX] [QuasiCompact sY] [QuasiCompact sZ]
        [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]
        (f : X ⟶ Z) (g : Y ⟶ Z)
        (hf : f ≫ sZ = sX) (hg : g ≫ sZ = sY)
        (_ : DenseRange f.base) (_ : DenseRange g.base)
        (p : Spec (CommRingCat.of k) ⟶ pullback f g)
        (_ : p ≫ pullback.fst f g ≫ sX = 𝟙 (Spec (CommRingCat.of k)))
        (_ : ∀ (v : TangentVec sZ ((p ≫ pullback.fst f g) ≫ f)),
          ∃ (u : TangentVec sX (p ≫ pullback.fst f g))
            (w : TangentVec sY (p ≫ pullback.snd f g)),
            ∀ (a : Z.presheaf.stalk (((p ≫ pullback.fst f g) ≫ f) (pt0 k))),
              (differential f hf (p ≫ pullback.fst f g) u).toFun a +
              (castTangentVec (by rw [Category.assoc, Category.assoc, pullback.condition])
                (differential g hg (p ≫ pullback.snd f g) w)).toFun a = v.toFun a),
        ∃ C ∈ irreducibleComponents (↥(pullback f g)),
          p (pt0 k) ∈ C ∧ Dense ((pullback.fst f g ≫ f).base '' C)) := by
  sorry

end OMA.S_mo_177983
