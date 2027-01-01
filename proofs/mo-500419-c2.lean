import OMAStatements.S_mo_500419_c2
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_500419_c2

private lemma nonemptyWord {G : Type} [Group G] {K : Subgroup G} {S : Set G}
    (w : Word K S) : S.Nonempty := by
  induction w with
  | single g => exact ⟨g, 1, K.one_mem, mul_one g⟩
  | join _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    exact ⟨x*y, x, hx, y, hy, rfl⟩

private lemma constantWord {G H : Type} [Group G] [Group H] {K : Subgroup G}
    (f : G →* H) (h : ∀ k ∈ K, f k = 1) {S : Set G} (w : Word K S) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  induction w with
  | single g =>
    rintro _ ⟨k,hk,rfl⟩ _ ⟨l,hl,rfl⟩
    rw [map_mul, map_mul, h k hk, h l hl]
  | join _ _ ih jh =>
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨a,ha,b,hb,rfl⟩
    rw [map_mul, map_mul, ih x hx a ha, jh y hy b hb]

theorem OMA.solution : type_of% @OMA.S_mo_500419_c2.main := by
  intro G _ K
  constructor
  · intro S T U
    apply Subtype.ext
    apply Set.ext
    intro x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
      exact ⟨a,ha,b*c,⟨b,hb,c,hc,rfl⟩,(mul_assoc a b c).symm⟩
    · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
      exact ⟨a*b,⟨a,ha,b,hb,rfl⟩,c,hc,mul_assoc a b c⟩
  intro H _ f
  constructor
  · intro h
    let rep : Words K → G := fun S => Classical.choose (nonemptyWord S.property)
    have mem (S : Words K) : rep S ∈ S.val := Classical.choose_spec (nonemptyWord S.property)
    let φ : Words K → H := fun S => f (rep S)
    have val (S : Words K) (x : G) (hx : x ∈ S.val) : φ S = f x :=
      constantWord f h S.property _ (mem S) x hx
    have gen (g : G) : φ (generator K g) = f g :=
      val _ g ⟨1, K.one_mem, mul_one g⟩
    have mul (S T : Words K) : φ (joinWords S T) = φ S * φ T :=
      (val (joinWords S T) (rep S * rep T) ⟨rep S, mem S, rep T, mem T, rfl⟩).trans (map_mul f _ _)
    refine ⟨φ, ⟨gen, mul⟩, ?_⟩
    rintro ψ ⟨hg,hm⟩
    funext S
    obtain ⟨S,w⟩ := S
    induction w with
    | single g => exact (hg g).trans (gen g).symm
    | @join S T u v ih jh =>
      exact (hm ⟨S,u⟩ ⟨T,v⟩).trans ((congrArg₂ (· * ·) ih jh).trans (mul _ _).symm)
  · rintro ⟨φ,⟨hg,_⟩,_⟩ k hk
    have e : generator K k = generator K 1 := by
      apply Subtype.ext
      apply Set.ext
      intro x
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨k*a,K.mul_mem hk ha,one_mul _⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨k⁻¹*a,K.mul_mem (K.inv_mem hk) ha,
          (mul_inv_cancel_left k a).trans (one_mul _).symm⟩
    rw [← hg, e, hg, map_one]
