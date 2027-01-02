import OMAStatements.S_mo_444137_c2
import Mathlib

namespace P444137
open OMA.S_mo_444137_c2

variable {k : Type} [Field k] {X : Space k}

theorem nat {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : X.obj R) :
    toDeRham X (X.map f x) = (deRham X).map f (toDeRham X x) := by
  change X.map _ (X.map f x) = X.map (redMap f) (X.map _ x)
  rw [← X.map_comp, ← X.map_comp]; rfl

section
variable (s : ∀ (R : Type) [CommRing R] [Algebra k R], (deRham X).obj R → X.obj R)
  (hs : ∀ (R : Type) [CommRing R] [Algebra k R] (y : (deRham X).obj R), toDeRham X (s R y) = y)
  (E : Equivariant X)

include hs in
theorem lift_eq {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    {y : (deRham X).obj R} {z : (deRham X).obj S} (h : (deRham X).map f y = z) :
    toDeRham X (X.map f (s R y)) = toDeRham X (s S z) := by
  rw [nat, hs, hs, h]

/-- the descended sheaf -/
def desc : QCoh (deRham X) where
  M {R} _ _ y := E.M (s R y)
  ab y := E.ab _
  mod y := E.mod _
  res {R S} _ _ _ _ f y z h := (E.θ (lift_eq s hs f h)).toAddMonoidHom.comp (E.res f rfl)
  res_smul {R S} _ _ _ _ f y z h r m := by
    change E.θ _ (E.res f rfl (r • m)) = f r • E.θ _ (E.res f rfl m)
    rw [E.res_smul, map_smul]
  res_id {R} _ _ y h m := by
    change E.θ _ (E.res (AlgHom.id k R) rfl m) = m
    have h1 := E.θ_res (AlgHom.id k R) (x := s R y) (y := s R y) rfl (X.map_id _) rfl
      (lift_eq s hs (AlgHom.id k R) h) m
    rw [h1, E.θ_id, E.res_id]
  res_comp {R S T} _ _ _ _ _ _ g f y z w hf hg hgf m := by
    change E.θ _ (E.res (g.comp f) rfl m) = E.θ _ (E.res g rfl (E.θ _ (E.res f rfl m)))
    have e1 : X.map g (X.map f (s R y)) = X.map (g.comp f) (s R y) := (X.map_comp _ _ _).symm
    rw [E.res_comp g f rfl e1 rfl m]
    have q : toDeRham X (X.map (g.comp f) (s R y)) = toDeRham X (X.map g (s S z)) := by
      rw [← e1, nat, nat g, lift_eq s hs f hf]
    rw [← E.θ_res g e1 rfl (lift_eq s hs f hf) q, ← E.θ_comp]
  baseChange {R S} _ _ _ _ f y z h N _ _ φ hφ := by
    obtain ⟨ψ, h1, h2⟩ := E.baseChange f (x := s R y) rfl N φ hφ
    have q := lift_eq s hs f h
    refine ⟨ψ.comp (E.θ q.symm), fun m => ?_, fun χ hχ => ?_⟩
    · change ψ (E.θ q.symm (E.θ q (E.res f rfl m))) = φ m
      rw [← E.θ_comp q q.symm rfl, E.θ_id, h1]
    · have := h2 (χ.comp (E.θ q)) fun m => hχ m
      ext m
      change χ m = ψ (E.θ q.symm m)
      rw [← this]
      change χ m = χ (E.θ q (E.θ q.symm m))
      rw [← E.θ_comp q.symm q rfl, E.θ_id]

def descIso : Hom (pullback (desc s hs E)).toQCoh E.toQCoh where
  app {R} _ _ x := E.θ (hs R (toDeRham X x))
  comm {R S} _ _ _ _ f x y h m := by
    change E.M (s R (toDeRham X x)) at m
    have q : (deRham X).map f (toDeRham X x) = toDeRham X y := by rw [← h, nat]
    change E.θ _ (E.θ (lift_eq s hs f q) (E.res f rfl m)) = E.res f h (E.θ _ m)
    have q2 : toDeRham X (X.map f (s R (toDeRham X x))) = toDeRham X y := by rw [nat, hs, q]
    rw [← E.θ_comp _ _ q2, E.θ_res f rfl h (hs R _) q2]

end
end P444137

open OMA.S_mo_444137_c2 P444137

theorem OMA.solution : type_of% @OMA.S_mo_444137_c2.main := by
  intro k _ X hX
  choose s hs using hX
  constructor
  · intro E
    refine ⟨desc s hs E, descIso s hs E, ?_, ?_⟩
    · intro R _ _ x y h m
      change E.M (s R (toDeRham X x)) at m
      have q : (deRham X).map (AlgHom.id k R) (toDeRham X x) = toDeRham X y := by rw [(deRham X).map_id, h]
      change E.θ _ (E.θ (lift_eq s hs (AlgHom.id k R) q) (E.res (AlgHom.id k R) rfl m)) = E.θ h (E.θ _ m)
      have q2 : toDeRham X (s R (toDeRham X x)) = toDeRham X y := by rw [hs, h]
      have q3 : toDeRham X (X.map (AlgHom.id k R) (s R (toDeRham X x))) = toDeRham X y := by rw [X.map_id, q2]
      rw [← E.θ_comp _ _ q3, ← E.θ_comp _ _ q2, E.θ_res (AlgHom.id k R) rfl (X.map_id y) q2 q3, E.res_id]
    · intro R _ _ x
      have q := hs R (toDeRham X x)
      change Function.Bijective (E.θ q)
      refine Function.bijective_iff_has_inverse.2 ⟨E.θ q.symm, fun m => ?_, fun m => ?_⟩
      · rw [← E.θ_comp q q.symm rfl, E.θ_id]
      · rw [← E.θ_comp q.symm q rfl, E.θ_id]
  · intro G G' a ha
    have key : ∀ (R : Type) [CommRing R] [Algebra k R] (y : (deRham X).obj R), ∃ b : G.M y →ₗ[R] G'.M y,
        ∀ (x : X.obj R) (h : toDeRham X x = y) (m : G.M (toDeRham X x)),
          b (G.res (AlgHom.id k R) (((deRham X).map_id _).trans h) m)
            = G'.res (AlgHom.id k R) (((deRham X).map_id _).trans h) (a.app x m) := by
      intro R _ _ y
      obtain ⟨x0, rfl⟩ : ∃ x, toDeRham X x = y := ⟨s R y, hs R y⟩
      exact ⟨a.app x0, fun x h m => ha h m⟩
    choose b hb using key
    have hb' : ∀ (R : Type) [CommRing R] [Algebra k R] (x : X.obj R) (m : G.M (toDeRham X x)),
        b R (toDeRham X x) m = a.app x m := by
      intro R _ _ x m
      have := hb R (toDeRham X x) x rfl m
      rw [G.res_id] at this
      exact this.trans (G'.res_id _ _)
    refine ⟨⟨fun {R} _ _ y => b R y, ?_⟩, hb', ?_⟩
    · intro R S _ _ _ _ f y z h m
      obtain ⟨x, rfl⟩ : ∃ x, toDeRham X x = y := ⟨s R y, hs R y⟩
      obtain rfl : toDeRham X (X.map f x) = z := by rw [nat, h]
      rw [hb', hb']
      exact a.comm f rfl m
    · rintro ⟨c, hc⟩ hc'
      have : @c = fun R i1 i2 y => @b R i1 i2 y := by
        funext R i1 i2 y
        obtain ⟨x, rfl⟩ : ∃ x, toDeRham X x = y := ⟨s R y, hs R y⟩
        ext m
        exact (hc' R x m).trans (hb' R x m).symm
      subst this
      rfl
