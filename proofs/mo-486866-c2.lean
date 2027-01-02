import OMAStatements.S_mo_486866_c2
import Mathlib

/-!
# Proof of `mo-486866-c2` (MathOverflow 486866)

Complete proof of all four conjuncts:
1. Parent `mo-486866` unary non-cancellation counterexample on `Bool`.
2. Lovász's 1967 Hom-Count Isomorphism Theorem for arbitrary finite universal algebras in any
   signature `(Op, arity)`, proved by partitioning `AlgHom T A` by kernel congruences, factoring
   each fiber bijectively through `AlgEmb (algQuot T θ) A`, and applying strong induction on
   `Nat.card T.carrier`.
3. Lovász's 1967 Cancellation Theorem: if `C` is finite and has a 1-element subalgebra, then
   `AlgHom T C` is nonempty for every `T`, so `|Hom(T, A)| = |Hom(T, B)|` follows from
   `A × C ≅ B × C` by dividing by `|Hom(T, C)| > 0`, giving `A ≅ B`.
4. Corollaries and sharpness: finite group cancellation (as a direct corollary of Lovász's
   theorem), Keith Kearnes's group-expanded counterexample on `ZMod 2` via `(x, y) ↦ (x + y, y)`,
   and infinite abelian-group non-cancellation `PUnit × (ℕ → ℤ) ≃+ ℤ × (ℕ → ℤ)`.
-/

namespace OMA.P_mo_486866_c2

open OMA.S_mo_486866_c2

/-! ### Section 1: Parent `mo-486866` unary non-cancellation counterexample -/

private theorem part1 :
    ∃ (f g : Bool → Bool),
      UnaryIsomorphic (UnaryProduct f g) (UnaryProduct g g) ∧
      ¬ UnaryIsomorphic f g := by
  refine ⟨id, not, ⟨?_, ?_⟩⟩
  · refine ⟨⟨fun p => (xor p.1 p.2, p.2), fun p => (xor p.1 p.2, p.2), ?_, ?_⟩, ?_⟩
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have h : e true = !(e true) := he true
    cases heq : e true <;> rw [heq] at h <;> exact Bool.noConfusion h

/-! ### Section 2: Lovász's 1967 Hom-Count Isomorphism Theorem -/

private theorem algHom_ext {Op : Type} {arity : Op → Type} {A B : Alg Op arity}
    {f g : AlgHom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private theorem algHom_finite {Op : Type} {arity : Op → Type} (A B : Alg Op arity)
    [Finite A.carrier] [Finite B.carrier] : Finite (AlgHom A B) :=
  Finite.of_injective AlgHom.toFun (fun _ _ h => algHom_ext h)

/-- An injective homomorphism (embedding) between universal algebras. -/
private abbrev AlgEmb {Op : Type} {arity : Op → Type} (A B : Alg Op arity) : Type :=
  {f : AlgHom A B // Function.Injective f.toFun}

private theorem algEmb_finite {Op : Type} {arity : Op → Type} (A B : Alg Op arity)
    [Finite A.carrier] [Finite B.carrier] : Finite (AlgEmb A B) := by
  have := algHom_finite A B
  infer_instance

/-- A congruence relation on a universal algebra `T`. -/
private structure AlgCon {Op : Type} {arity : Op → Type} (T : Alg Op arity) where
  rel : T.carrier → T.carrier → Prop
  iseqv : Equivalence rel
  respects : ∀ (op : Op) (x y : arity op → T.carrier),
    (∀ i, rel (x i) (y i)) → rel (T.eval op x) (T.eval op y)

private theorem algCon_ext {Op : Type} {arity : Op → Type} {T : Alg Op arity}
    {θ₁ θ₂ : AlgCon T} (h : θ₁.rel = θ₂.rel) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; simp only [AlgCon.mk.injEq]; exact h

private theorem algCon_finite {Op : Type} {arity : Op → Type} (T : Alg Op arity)
    [Finite T.carrier] : Finite (AlgCon T) :=
  Finite.of_injective AlgCon.rel (fun _ _ h => algCon_ext h)

private abbrev AlgCon.toSetoid {Op : Type} {arity : Op → Type} {T : Alg Op arity}
    (θ : AlgCon T) : Setoid T.carrier :=
  ⟨θ.rel, θ.iseqv⟩

/-- Quotient of an algebra `T` by a congruence `θ`. -/
private noncomputable abbrev algQuot {Op : Type} {arity : Op → Type}
    (T : Alg Op arity) (θ : AlgCon T) : Alg Op arity where
  carrier := Quotient θ.toSetoid
  eval op q := Quotient.mk θ.toSetoid (T.eval op (fun i => Quotient.out (q i)))

private theorem algQuot_finite {Op : Type} {arity : Op → Type}
    (T : Alg Op arity) (θ : AlgCon T) [Finite T.carrier] : Finite (algQuot T θ).carrier :=
  Finite.of_surjective (Quotient.mk θ.toSetoid) Quotient.mk_surjective

/-- The kernel congruence of an algebra homomorphism. -/
private abbrev homKer {Op : Type} {arity : Op → Type} {T A : Alg Op arity}
    (f : AlgHom T A) : AlgCon T where
  rel x y := f.toFun x = f.toFun y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  respects op x y h := by
    rw [f.map_eval, f.map_eval]
    congr 1
    funext i
    exact h i

private theorem algHom_out_mk {Op : Type} {arity : Op → Type} {T A : Alg Op arity}
    (f : AlgHom T A) (x : T.carrier) :
    f.toFun (Quotient.out (Quotient.mk (homKer f).toSetoid x)) = f.toFun x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (homKer f).toSetoid x))

/-- Kernel factorization bijection: `AlgHom T A ≃ Σ θ : AlgCon T, AlgEmb (algQuot T θ) A`. -/
private noncomputable def kerEquiv {Op : Type} {arity : Op → Type} (T A : Alg Op arity) :
    AlgHom T A ≃ Σ θ : AlgCon T, AlgEmb (algQuot T θ) A where
  toFun f :=
    ⟨homKer f,
      ⟨{ toFun := fun q => f.toFun (Quotient.out q)
         map_eval := fun op q => by
           change f.toFun (Quotient.out (Quotient.mk (homKer f).toSetoid
             (T.eval op (fun i => Quotient.out (q i))))) =
             A.eval op (fun i => f.toFun (Quotient.out (q i)))
           rw [algHom_out_mk, f.map_eval] },
       fun q₁ q₂ h => by
         have hrel : (homKer f).rel (Quotient.out q₁) (Quotient.out q₂) := h
         have hmk : Quotient.mk (homKer f).toSetoid (Quotient.out q₁) =
             Quotient.mk (homKer f).toSetoid (Quotient.out q₂) := Quotient.sound hrel
         simpa only [Quotient.out_eq] using hmk⟩⟩
  invFun p :=
    { toFun := fun x => p.2.1.toFun (Quotient.mk p.1.toSetoid x)
      map_eval := fun op args => by
        have hrel : p.1.rel (T.eval op args)
            (T.eval op (fun i => Quotient.out (Quotient.mk p.1.toSetoid (args i)))) := by
          apply p.1.respects
          intro i
          exact p.1.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk p.1.toSetoid (args i))))
        have hmk : Quotient.mk p.1.toSetoid (T.eval op args) =
            (algQuot T p.1).eval op (fun i => Quotient.mk p.1.toSetoid (args i)) :=
          Quotient.sound hrel
        rw [hmk, p.2.1.map_eval] }
  left_inv f := by
    apply algHom_ext
    funext x
    exact algHom_out_mk f x
  right_inv := fun ⟨θ, g⟩ => by
    have hθ : homKer (⟨fun x => g.1.toFun (Quotient.mk θ.toSetoid x), fun op args => by
        have hrel : θ.rel (T.eval op args)
            (T.eval op (fun i => Quotient.out (Quotient.mk θ.toSetoid (args i)))) := by
          apply θ.respects
          intro i
          exact θ.iseqv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk θ.toSetoid (args i))))
        have hmk : Quotient.mk θ.toSetoid (T.eval op args) =
            (algQuot T θ).eval op (fun i => Quotient.mk θ.toSetoid (args i)) :=
          Quotient.sound hrel
        rw [hmk, g.1.map_eval]⟩ : AlgHom T A) = θ := by
      apply algCon_ext
      funext x y
      exact propext (g.2.eq_iff.trans Quotient.eq')
    refine Sigma.ext hθ ?_
    have hcast : ∀ (θ' : AlgCon T) (h : θ' = θ) (g' : AlgEmb (algQuot T θ') A),
        (∀ q : (algQuot T θ).carrier,
          g'.1.toFun (h ▸ q) = g.1.toFun q) →
        HEq g' g := by
      rintro θ' rfl g' hg'
      apply heq_of_eq
      apply Subtype.ext
      apply algHom_ext
      funext q
      exact hg' q
    refine hcast _ hθ _ (fun q => ?_)
    have hmk : ∀ (θ' : AlgCon T) (h : θ' = θ) (q : (algQuot T θ).carrier),
        Quotient.mk θ.toSetoid (Quotient.out (h ▸ q : Quotient θ'.toSetoid)) = q := by
      rintro θ' rfl q
      exact Quotient.out_eq q
    change g.1.toFun (Quotient.mk θ.toSetoid (Quotient.out (hθ ▸ q : Quotient _))) = g.1.toFun q
    rw [hmk _ hθ q]

/-- The diagonal (equality) congruence on `T`. -/
private abbrev eqCon {Op : Type} {arity : Op → Type} (T : Alg Op arity) : AlgCon T where
  rel x y := x = y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  respects op x y h := by congr 1; funext i; exact h i

private noncomputable def algEmbEqConEquiv {Op : Type} {arity : Op → Type}
    (T A : Alg Op arity) : AlgEmb (algQuot T (eqCon T)) A ≃ AlgEmb T A where
  toFun g :=
    ⟨{ toFun := fun x => g.1.toFun (Quotient.mk (eqCon T).toSetoid x)
       map_eval := fun op args => by
         have hrel : (eqCon T).rel (T.eval op args)
             (T.eval op (fun i => Quotient.out (Quotient.mk (eqCon T).toSetoid (args i)))) := by
           apply (eqCon T).respects
           intro i
           exact (eqCon T).iseqv.symm
             (Quotient.exact (Quotient.out_eq (Quotient.mk (eqCon T).toSetoid (args i))))
         have hmk : Quotient.mk (eqCon T).toSetoid (T.eval op args) =
             (algQuot T (eqCon T)).eval op (fun i => Quotient.mk (eqCon T).toSetoid (args i)) :=
           Quotient.sound hrel
         rw [hmk, g.1.map_eval] },
     fun x y h => Quotient.exact (g.2 h)⟩
  invFun f :=
    ⟨{ toFun := fun q => f.1.toFun (Quotient.out q)
       map_eval := fun op q => by
         have hout : Quotient.out (Quotient.mk (eqCon T).toSetoid
             (T.eval op (fun i => Quotient.out (q i)))) =
             T.eval op (fun i => Quotient.out (q i)) :=
           Quotient.exact (Quotient.out_eq (Quotient.mk (eqCon T).toSetoid
             (T.eval op (fun i => Quotient.out (q i)))))
         change f.1.toFun (Quotient.out (Quotient.mk (eqCon T).toSetoid
           (T.eval op (fun i => Quotient.out (q i))))) = _
         rw [hout, f.1.map_eval] },
     fun q₁ q₂ h => by
       have heq : Quotient.out q₁ = Quotient.out q₂ := f.2 h
       have hmk : Quotient.mk (eqCon T).toSetoid (Quotient.out q₁) =
           Quotient.mk (eqCon T).toSetoid (Quotient.out q₂) := congrArg _ heq
       simpa only [Quotient.out_eq] using hmk⟩
  left_inv g := by
    apply Subtype.ext
    apply algHom_ext
    funext q
    change g.1.toFun (Quotient.mk (eqCon T).toSetoid (Quotient.out q)) = g.1.toFun q
    rw [Quotient.out_eq]
  right_inv f := by
    apply Subtype.ext
    apply algHom_ext
    funext x
    have hout : Quotient.out (Quotient.mk (eqCon T).toSetoid x) = x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (eqCon T).toSetoid x))
    change f.1.toFun (Quotient.out (Quotient.mk (eqCon T).toSetoid x)) = f.1.toFun x
    rw [hout]

private theorem card_algQuot_lt_of_ne_eqCon {Op : Type} {arity : Op → Type}
    {T : Alg Op arity} [Finite T.carrier] {θ : AlgCon T} (hne : θ ≠ eqCon T) :
    Nat.card (algQuot T θ).carrier < Nat.card T.carrier := by
  have hxy : ∃ x y : T.carrier, θ.rel x y ∧ x ≠ y := by
    by_contra hall
    push Not at hall
    apply hne
    apply algCon_ext
    funext x y
    exact propext ⟨fun h => hall x y h, fun h => h ▸ θ.iseqv.refl x⟩
  rcases hxy with ⟨x, y, hrel, hne_xy⟩
  have : Finite (Quotient θ.toSetoid) := algQuot_finite T θ
  have : Fintype T.carrier := Fintype.ofFinite T.carrier
  have : Fintype (Quotient θ.toSetoid) := Fintype.ofFinite (Quotient θ.toSetoid)
  change Nat.card (Quotient θ.toSetoid) < Nat.card T.carrier
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card (Quotient θ.toSetoid) ≤ Fintype.card T.carrier :=
    Fintype.card_le_of_surjective (Quotient.mk θ.toSetoid) Quotient.mk_surjective
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hinj : Function.Injective (Quotient.mk θ.toSetoid) :=
    (Fintype.bijective_iff_surjective_and_card (Quotient.mk θ.toSetoid)).2
      ⟨Quotient.mk_surjective, heq.symm⟩ |>.1
  exact hne_xy (hinj (Quotient.sound hrel))

private theorem card_algEmb_eq_of_card_algHom_eq {Op : Type} {arity : Op → Type}
    (A B : Alg Op arity) [Finite A.carrier] [Finite B.carrier]
    (hhom : ∀ (T : Alg Op arity) [Finite T.carrier],
      Nat.card (AlgHom T A) = Nat.card (AlgHom T B)) :
    ∀ n : ℕ, ∀ (T : Alg Op arity) [Finite T.carrier], Nat.card T.carrier = n →
      Nat.card (AlgEmb T A) = Nat.card (AlgEmb T B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ hcardT
    classical
    have := algCon_finite T
    have : Fintype (AlgCon T) := Fintype.ofFinite (AlgCon T)
    have hsplit : ∀ (X : Alg Op arity) [Finite X.carrier],
        Nat.card (AlgHom T X) =
          Nat.card (AlgEmb T X) +
            ∑ θ ∈ Finset.univ.erase (eqCon T), Nat.card (AlgEmb (algQuot T θ) X) := by
      intro X _
      have : ∀ θ : AlgCon T, Finite (AlgEmb (algQuot T θ) X) := fun θ => by
        have := algQuot_finite T θ
        exact algEmb_finite (algQuot T θ) X
      calc Nat.card (AlgHom T X)
          = Nat.card (Σ θ : AlgCon T, AlgEmb (algQuot T θ) X) :=
              Nat.card_congr (kerEquiv T X)
        _ = ∑ θ : AlgCon T, Nat.card (AlgEmb (algQuot T θ) X) := Nat.card_sigma
        _ = Nat.card (AlgEmb (algQuot T (eqCon T)) X) +
              ∑ θ ∈ Finset.univ.erase (eqCon T), Nat.card (AlgEmb (algQuot T θ) X) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (eqCon T))]
        _ = Nat.card (AlgEmb T X) +
              ∑ θ ∈ Finset.univ.erase (eqCon T), Nat.card (AlgEmb (algQuot T θ) X) := by
              rw [Nat.card_congr (algEmbEqConEquiv T X)]
    have hA := hsplit A
    have hB := hsplit B
    have hsum_eq :
        ∑ θ ∈ Finset.univ.erase (eqCon T), Nat.card (AlgEmb (algQuot T θ) A) =
        ∑ θ ∈ Finset.univ.erase (eqCon T), Nat.card (AlgEmb (algQuot T θ) B) := by
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hne : θ ≠ eqCon T := (Finset.mem_erase.1 hθ).1
      have := algQuot_finite T θ
      have hlt : Nat.card (algQuot T θ).carrier < n := by
        rw [← hcardT]; exact card_algQuot_lt_of_ne_eqCon hne
      exact ih _ hlt (algQuot T θ) rfl
    have hhomT := hhom T
    omega

/-- Lovász's 1967 Hom-Count Isomorphism Theorem for finite universal algebras. -/
private theorem lovasz_hom_count {Op : Type} {arity : Op → Type}
    (A B : Alg Op arity) [Finite A.carrier] [Finite B.carrier]
    (hhom : ∀ (T : Alg Op arity) [Finite T.carrier],
      Nat.card (AlgHom T A) = Nat.card (AlgHom T B)) :
    AlgIso A B := by
  have hembAB : Nat.card (AlgEmb A A) = Nat.card (AlgEmb A B) :=
    card_algEmb_eq_of_card_algHom_eq A B hhom (Nat.card A.carrier) A rfl
  have hembBA : Nat.card (AlgEmb B A) = Nat.card (AlgEmb B B) :=
    card_algEmb_eq_of_card_algHom_eq A B hhom (Nat.card B.carrier) B rfl
  have idEmb : ∀ (X : Alg Op arity), AlgEmb X X := fun X =>
    ⟨⟨id, fun _ _ => rfl⟩, Function.injective_id⟩
  have hposA : 0 < Nat.card (AlgEmb A B) := by
    rw [← hembAB]
    have := algEmb_finite A A
    have : Nonempty (AlgEmb A A) := ⟨idEmb A⟩
    exact Nat.card_pos
  have hposB : 0 < Nat.card (AlgEmb B A) := by
    rw [hembBA]
    have := algEmb_finite B B
    have : Nonempty (AlgEmb B B) := ⟨idEmb B⟩
    exact Nat.card_pos
  obtain ⟨f⟩ : Nonempty (AlgEmb A B) := Nat.card_pos_iff.1 hposA |>.1
  obtain ⟨g⟩ : Nonempty (AlgEmb B A) := Nat.card_pos_iff.1 hposB |>.1
  have : Fintype A.carrier := Fintype.ofFinite A.carrier
  have : Fintype B.carrier := Fintype.ofFinite B.carrier
  have hle1 : Fintype.card A.carrier ≤ Fintype.card B.carrier :=
    Fintype.card_le_of_injective f.1.toFun f.2
  have hle2 : Fintype.card B.carrier ≤ Fintype.card A.carrier :=
    Fintype.card_le_of_injective g.1.toFun g.2
  have hcard : Fintype.card A.carrier = Fintype.card B.carrier := le_antisymm hle1 hle2
  have hbij : Function.Bijective f.1.toFun :=
    (Fintype.bijective_iff_injective_and_card f.1.toFun).2 ⟨f.2, hcard⟩
  exact ⟨Equiv.ofBijective f.1.toFun hbij, f.1.map_eval⟩

/-! ### Section 3: Lovász's 1967 Cancellation Theorem -/

private def algHomProdEquiv {Op : Type} {arity : Op → Type} (T A C : Alg Op arity) :
    AlgHom T (algProd A C) ≃ AlgHom T A × AlgHom T C where
  toFun f :=
    (⟨fun x => (f.toFun x).1, fun op args => congrArg Prod.fst (f.map_eval op args)⟩,
     ⟨fun x => (f.toFun x).2, fun op args => congrArg Prod.snd (f.map_eval op args)⟩)
  invFun p :=
    ⟨fun x => (p.1.toFun x, p.2.toFun x), fun op args =>
      Prod.ext (p.1.map_eval op args) (p.2.map_eval op args)⟩
  left_inv f := by apply algHom_ext; funext x; exact Prod.eta (f.toFun x)
  right_inv p := by
    cases p with
    | mk f g =>
      ext <;> rfl

private theorem card_algHom_congr {Op : Type} {arity : Op → Type}
    {T X Y : Alg Op arity} (hiso : AlgIso X Y) :
    Nat.card (AlgHom T X) = Nat.card (AlgHom T Y) := by
  rcases hiso with ⟨e, he⟩
  have he_symm : ∀ (op : Op) (args : arity op → Y.carrier),
      e.symm (Y.eval op args) = X.eval op (fun i => e.symm (args i)) := by
    intro op args
    apply e.injective
    rw [e.apply_symm_apply, he]
    congr 1
    funext i
    rw [e.apply_symm_apply]
  refine Nat.card_congr
    { toFun := fun f =>
        ⟨fun x => e (f.toFun x), fun op args => by rw [f.map_eval, he]⟩
      invFun := fun g =>
        ⟨fun x => e.symm (g.toFun x), fun op args => by rw [g.map_eval, he_symm]⟩
      left_inv := fun f => by apply algHom_ext; funext x; exact e.symm_apply_apply _
      right_inv := fun g => by apply algHom_ext; funext x; exact e.apply_symm_apply _ }

/-- Lovász's 1967 Cancellation Theorem for finite universal algebras. -/
private theorem lovasz_cancel {Op : Type} {arity : Op → Type}
    (A B C : Alg Op arity) [Finite A.carrier] [Finite B.carrier] [Finite C.carrier]
    (hsub : HasSingletonSubalg C) (hiso : AlgIso (algProd A C) (algProd B C)) :
    AlgIso A B := by
  apply lovasz_hom_count A B
  intro T _
  have h1 : Nat.card (AlgHom T (algProd A C)) =
      Nat.card (AlgHom T A) * Nat.card (AlgHom T C) := by
    rw [Nat.card_congr (algHomProdEquiv T A C), Nat.card_prod]
  have h2 : Nat.card (AlgHom T (algProd B C)) =
      Nat.card (AlgHom T B) * Nat.card (AlgHom T C) := by
    rw [Nat.card_congr (algHomProdEquiv T B C), Nat.card_prod]
  have heq : Nat.card (AlgHom T A) * Nat.card (AlgHom T C) =
      Nat.card (AlgHom T B) * Nat.card (AlgHom T C) := by
    rw [← h1, ← h2]
    exact card_algHom_congr hiso
  rcases hsub with ⟨c₀, hc₀⟩
  have := algHom_finite T C
  have : Nonempty (AlgHom T C) := ⟨⟨fun _ => c₀, fun op _ => (hc₀ op).symm⟩⟩
  have hpos : 0 < Nat.card (AlgHom T C) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-! ### Section 4: Corollaries and sharpness counterexamples -/

private inductive GroupOp : Type
  | mul | one | inv

private abbrev groupArity : GroupOp → Type
  | .mul => Fin 2
  | .one => Fin 0
  | .inv => Fin 1

private abbrev ofGroup (G : Type) [Group G] : Alg GroupOp groupArity where
  carrier := G
  eval
    | .mul, args => args 0 * args 1
    | .one, _ => 1
    | .inv, args => (args 0)⁻¹

private theorem finite_group_cancel
    (G H K : Type) [Group G] [Group H] [Group K] [Finite G] [Finite H] [Finite K]
    (h : Nonempty (G × H ≃* G × K)) : Nonempty (H ≃* K) := by
  rcases h with ⟨e⟩
  have hsub : HasSingletonSubalg (ofGroup G) := by
    refine ⟨1, fun op => ?_⟩
    cases op <;> simp [ofGroup]
  have hiso : AlgIso (algProd (ofGroup H) (ofGroup G)) (algProd (ofGroup K) (ofGroup G)) := by
    let swap1 : H × G ≃ G × H := Equiv.prodComm H G
    let swap2 : G × K ≃ K × G := Equiv.prodComm G K
    refine ⟨(swap1.trans e.toEquiv).trans swap2, fun op args => ?_⟩
    cases op with
    | mul =>
      have hmul := e.map_mul ((args 0).2, (args 0).1) ((args 1).2, (args 1).1)
      exact Prod.ext (congrArg Prod.snd hmul) (congrArg Prod.fst hmul)
    | one =>
      have hone := e.map_one
      exact Prod.ext (congrArg Prod.snd hone) (congrArg Prod.fst hone)
    | inv =>
      have hinv := e.map_inv ((args 0).2, (args 0).1)
      exact Prod.ext (congrArg Prod.snd hinv) (congrArg Prod.fst hinv)
  obtain ⟨eHK, heHK⟩ := lovasz_cancel (ofGroup H) (ofGroup K) (ofGroup G) hsub hiso
  refine ⟨⟨eHK, fun x y => ?_⟩⟩
  have hmul := heHK .mul ![x, y]
  simpa [ofGroup] using hmul

private theorem kearnes_group_unary_counterexample :
    ∃ (f g : ZMod 2 → ZMod 2),
      AddGroupUnaryIso (UnaryProduct f g) (UnaryProduct g g) ∧
      ¬ AddGroupUnaryIso f g := by
  refine ⟨id, fun x => x + 1, ⟨?_, ?_⟩⟩
  · have h2 : (2 : ZMod 2) = 0 := by decide
    let e : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2 :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 + p.2, p.2)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · dsimp; linear_combination b * h2
          · rfl
        right_inv := fun ⟨a, b⟩ => by
          ext
          · dsimp; linear_combination b * h2
          · rfl
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
          Prod.ext (by dsimp; ring) rfl }
    refine ⟨e, fun ⟨a, b⟩ => ?_⟩
    ext
    · dsimp [e, UnaryProduct]; ring
    · rfl
  · rintro ⟨e, he⟩
    have h := he 0
    simp only [id_eq, map_zero, zero_add] at h
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    exact h01 h

private theorem infinite_abelian_noncancel :
    Nonempty (PUnit × (ℕ → ℤ) ≃+ ℤ × (ℕ → ℤ)) ∧ IsEmpty (PUnit ≃+ ℤ) := by
  constructor
  · refine ⟨
      { toFun := fun p => (p.2 0, fun n => p.2 (n + 1))
        invFun := fun q => (PUnit.unit, fun n => match n with | 0 => q.1 | k + 1 => q.2 k)
        left_inv := fun ⟨u, s⟩ => by
          cases u
          ext n
          cases n <;> rfl
        right_inv := fun ⟨a, s⟩ => by
          ext n <;> rfl
        map_add' := fun ⟨_, s₁⟩ ⟨_, s₂⟩ => by
          ext n <;> rfl }⟩
  · refine ⟨fun e => ?_⟩
    have h : e.symm 0 = e.symm 1 := Subsingleton.elim _ _
    have h01 : (0 : ℤ) = 1 := e.symm.injective h
    omega

end OMA.P_mo_486866_c2

open OMA.S_mo_486866_c2 OMA.P_mo_486866_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_486866_c2.main :=
  ⟨part1, lovasz_cancel, lovasz_hom_count,
    ⟨finite_group_cancel, kearnes_group_unary_counterexample, infinite_abelian_noncancel⟩⟩
