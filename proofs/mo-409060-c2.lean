import OMAStatements.S_mo_409060_c2
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_409060_c2
namespace Sol

abbrev Pt : ZSet.{u} := ⟨{∅}⟩

def pt : (Pt.{u}).set := ⟨∅, ZFSet.mem_singleton.2 rfl⟩

theorem comp_apply' {X Y Z : ZSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.set) : (f ≫ g) x = g (f x) := rfl

section
variable (A : InternalGroup ZSet.{u})

theorem fst_lift {T : ZSet.{u}} (a b : T ⟶ A.X) (t : T.set) :
    A.fst (A.isProduct.lift (BinaryFan.mk a b) t) = a t :=
  congrFun (A.isProduct.fac (BinaryFan.mk a b) ⟨WalkingPair.left⟩) t

theorem snd_lift {T : ZSet.{u}} (a b : T ⟶ A.X) (t : T.set) :
    A.snd (A.isProduct.lift (BinaryFan.mk a b) t) = b t :=
  congrFun (A.isProduct.fac (BinaryFan.mk a b) ⟨WalkingPair.right⟩) t

theorem P_ext (p q : A.P.set) (h1 : A.fst p = A.fst q) (h2 : A.snd p = A.snd q) : p = q :=
  congrFun (BinaryFan.IsLimit.hom_ext A.isProduct (W := Pt) (f := fun _ => p) (g := fun _ => q)
    (funext fun _ => h1) (funext fun _ => h2)) pt

noncomputable def pr (x y : A.X.set) : A.P.set :=
  A.isProduct.lift (BinaryFan.mk (P := Pt) (fun _ => x) (fun _ => y)) pt

theorem fst_pr (x y : A.X.set) : A.fst (pr A x y) = x := fst_lift A _ _ pt
theorem snd_pr (x y : A.X.set) : A.snd (pr A x y) = y := snd_lift A _ _ pt

theorem lift_apply {T : ZSet.{u}} (a b : T ⟶ A.X) (t : T.set) :
    A.isProduct.lift (BinaryFan.mk a b) t = pr A (a t) (b t) :=
  P_ext A _ _ ((fst_lift A a b t).trans (fst_pr A _ _).symm)
    ((snd_lift A a b t).trans (snd_pr A _ _).symm)

theorem pr_eta (p : A.P.set) : pr A (A.fst p) (A.snd p) = p :=
  P_ext A _ _ (fst_pr A _ _) (snd_pr A _ _)

theorem I_sub (i j : A.I.set) : i = j :=
  congrFun (A.isTerminal.hom_ext (fun _ : Pt.set => i) (fun _ => j)) pt

noncomputable def e1 : A.X.set := A.one (A.isTerminal.from Pt pt)

theorem assoc' (x y z : A.X.set) :
    A.mul (pr A (A.mul (pr A x y)) z) = A.mul (pr A x (A.mul (pr A y z))) := by
  have h := congrFun (A.mul_assoc (T := Pt) (fun _ => x) (fun _ => y) (fun _ => z)) pt
  simp only [comp_apply', lift_apply] at h
  exact h

theorem one_mul' (x : A.X.set) : A.mul (pr A (e1 A) x) = x := by
  have h := congrFun (A.one_mul (T := Pt) (fun _ => x)) pt
  simp only [comp_apply', lift_apply] at h
  exact h

theorem inv_mul' (x : A.X.set) : A.mul (pr A (A.inv x) x) = e1 A := by
  have h := congrFun (A.inv_mul (T := Pt) (fun _ => x)) pt
  simp only [comp_apply', lift_apply] at h
  exact h

noncomputable def grp : Group A.X.set :=
  @Group.ofLeftAxioms _ ⟨fun x y => A.mul (pr A x y)⟩ ⟨A.inv⟩ ⟨e1 A⟩ (assoc' A) (one_mul' A)
    (inv_mul' A)

noncomputable def back : ZGroup.{u} := ⟨A.X.set, grp A⟩

noncomputable def backIso : ofGroup.obj (back A) ≅ A where
  hom := ⟨fun x => x, funext fun p => by
    have h := lift_apply A
      ((ofGroup.obj (back A)).fst ≫ (fun x => x : (ofGroup.obj (back A)).X ⟶ A.X))
      ((ofGroup.obj (back A)).snd ≫ (fun x => x : (ofGroup.obj (back A)).X ⟶ A.X)) p
    exact (congrArg A.mul h).symm⟩
  inv := ⟨fun x => x, funext fun p => by
    show A.mul p = A.mul (pr A (pairs A.X.set ((pairs A.X.set).symm (A.fst p, A.snd p))).1
      (pairs A.X.set ((pairs A.X.set).symm (A.fst p, A.snd p))).2)
    rw [Equiv.apply_symm_apply, pr_eta]⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end

theorem ofGroup_mul (G : ZGroup.{u}) (p : (ofGroup.obj G).P.set) :
    (ofGroup.obj G).mul p = (pairs G.set p).1 * (pairs G.set p).2 := rfl
theorem ofGroup_fst (G : ZGroup.{u}) (p : (ofGroup.obj G).P.set) :
    (ofGroup.obj G).fst p = (pairs G.set p).1 := rfl
theorem ofGroup_snd (G : ZGroup.{u}) (p : (ofGroup.obj G).P.set) :
    (ofGroup.obj G).snd p = (pairs G.set p).2 := rfl
theorem ofGroup_lift (G : ZGroup.{u}) {T : ZSet.{u}} (a b : T ⟶ (ofGroup.obj G).X) (t : T.set) :
    (ofGroup.obj G).isProduct.lift (BinaryFan.mk a b) t = (pairs G.set).symm (a t, b t) := rfl

instance faithful : ofGroup.{u}.Faithful where
  map_injective {G H} := fun (f g : G.set →* H.set) h => by
    have h' : (fun x => f x) = (fun x => g x) := congrArg InternalGroup.Hom.hom h
    exact MonoidHom.ext (fun x => congrFun h' x)

instance full : ofGroup.{u}.Full where
  map_surjective {G H} φ := by
    let f : G.set → H.set := φ.hom
    have key0 : ∀ p : (G.set.prod G.set : ZFSet.{u}), f ((pairs G.set p).1 * (pairs G.set p).2) =
        (pairs H.set ((pairs H.set).symm (f (pairs G.set p).1, f (pairs G.set p).2))).1 *
        (pairs H.set ((pairs H.set).symm (f (pairs G.set p).1, f (pairs G.set p).2))).2 :=
      fun p => congrFun φ.mul_hom p
    have key : ∀ a b : G.set, f (a * b) = f a * f b := fun a b => by
      have h := key0 ((pairs G.set).symm (a, b))
      simp only [Equiv.apply_symm_apply] at h
      exact h
    exact ⟨MonoidHom.mk' f key, rfl⟩

instance essSurj : ofGroup.{u}.EssSurj := ⟨fun A => ⟨back A, ⟨backIso A⟩⟩⟩

theorem part1 : ofGroup.{u}.IsEquivalence := {}

theorem back_ofGroup (G : ZGroup.{u}) : back (ofGroup.obj G) = G := by
  obtain ⟨s, g⟩ := G
  show (⟨s, grp (ofGroup.obj ⟨s, g⟩)⟩ : ZGroup) = ⟨s, g⟩
  congr 1
  refine Group.ext ?_
  refine funext fun (x : s) => funext fun (y : s) => ?_
  show (pairs s ((pairs s).symm (x, y))).1 * (pairs s ((pairs s).symm (x, y))).2 = x * y
  rw [Equiv.apply_symm_apply]

theorem IG_ext (A B : InternalGroup ZSet.{u}) (hX : A.X.set = B.X.set) (hP : A.P.set = B.P.set)
    (hI : A.I.set = B.I.set)
    (hfst : ∀ (p : A.P.set) (q : B.P.set), p.1 = q.1 → (A.fst p).1 = (B.fst q).1)
    (hsnd : ∀ (p : A.P.set) (q : B.P.set), p.1 = q.1 → (A.snd p).1 = (B.snd q).1)
    (hmul : ∀ (p : A.P.set) (q : B.P.set), p.1 = q.1 → (A.mul p).1 = (B.mul q).1)
    (hone : ∀ (p : A.I.set) (q : B.I.set), p.1 = q.1 → (A.one p).1 = (B.one q).1)
    (hinv : ∀ (p : A.X.set) (q : B.X.set), p.1 = q.1 → (A.inv p).1 = (B.inv q).1) : A = B := by
  obtain ⟨⟨X⟩, ⟨P⟩, ⟨I⟩, fst, snd, isP, isT, mul, one, inv, h1, h2, h3, h4, h5⟩ := A
  obtain ⟨⟨X'⟩, ⟨P'⟩, ⟨I'⟩, fst', snd', isP', isT', mul', one', inv', h1', h2', h3', h4', h5'⟩ := B
  dsimp only at hX hP hI
  subst hX hP hI
  obtain rfl : fst = fst' := funext fun p => Subtype.ext (hfst p p rfl)
  obtain rfl : snd = snd' := funext fun p => Subtype.ext (hsnd p p rfl)
  obtain rfl : mul = mul' := funext fun p => Subtype.ext (hmul p p rfl)
  obtain rfl : one = one' := funext fun p => Subtype.ext (hone p p rfl)
  obtain rfl : inv = inv' := funext fun p => Subtype.ext (hinv p p rfl)
  obtain rfl : isP = isP' := Subsingleton.elim _ _
  obtain rfl : isT = isT' := Subsingleton.elim _ _
  rfl

theorem pairs_val (x : ZFSet.{u}) (p : (x.prod x : ZFSet.{u})) :
    (p : ZFSet) = ZFSet.pair (pairs x p).1 (pairs x p).2 :=
  congrArg Subtype.val ((pairs x).symm_apply_apply p).symm

theorem std_range (A : InternalGroup ZSet.{u}) (h : IsStandard A) : ofGroup.obj (back A) = A := by
  obtain ⟨hP, hp, hI⟩ := h
  have hf : ∀ (p : (ofGroup.obj (back A)).P.set) (q : A.P.set), p.1 = q.1 →
      (pairs A.X.set p).1 = A.fst q ∧ (pairs A.X.set p).2 = A.snd q := fun p q hpq => by
    have h1 := pairs_val A.X.set p
    rw [hpq, hp q] at h1
    exact ⟨Subtype.ext (ZFSet.pair_injective h1).1.symm, Subtype.ext (ZFSet.pair_injective h1).2.symm⟩
  refine IG_ext _ _ rfl hP.symm hI.symm (fun p q hpq => congrArg Subtype.val (hf p q hpq).1)
    (fun p q hpq => congrArg Subtype.val (hf p q hpq).2) (fun p q hpq => ?_) (fun p q _ => ?_)
    (fun p q hpq => ?_)
  · show (A.mul (pr A (pairs A.X.set p).1 (pairs A.X.set p).2)).1 = (A.mul q).1
    rw [(hf p q hpq).1, (hf p q hpq).2, pr_eta]
  · show (A.one _).1 = (A.one q).1
    rw [I_sub A q]
  · show (A.inv p).1 = (A.inv q).1
    rw [Subtype.ext hpq]

theorem part2b (A : InternalGroup ZSet.{u}) : A ∈ Set.range ofGroup.{u}.obj ↔ IsStandard A := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨rfl, fun p => pairs_val G.set p, rfl⟩
  · exact fun h => ⟨back A, std_range A h⟩

theorem part2d (A : InternalGroup ZSet.{u}) (hX : A.X.set = two) (hP : A.P.set = four) :
    A ∉ Set.range ofGroup.{u}.obj := by
  rintro ⟨G, rfl⟩
  have h0 : (∅ : ZFSet.{u}) ∈ four := by simp [four]
  rw [← hP] at h0
  obtain ⟨a, -, b, -, h⟩ := ZFSet.mem_prod.1 h0
  have h2 : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  rw [← h] at h2
  exact ZFSet.notMem_empty _ h2

theorem part2a : Function.Injective ofGroup.{u}.obj := Function.LeftInverse.injective back_ofGroup

noncomputable def gr {s t : ZFSet.{u}} (f : s → t) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ a : s, z = ZFSet.pair a (f a)) (s.prod t)

theorem gr_inj {s t s' t' : ZFSet.{u}} (f : s → t) (g : s' → t') (h : gr f = gr g) (p : s) (q : s')
    (hpq : p.1 = q.1) : (f p).1 = (g q).1 := by
  have h1 : ZFSet.pair p.1 (f p).1 ∈ gr f :=
    ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨p.2, (f p).2⟩, p, rfl⟩
  rw [h] at h1
  obtain ⟨_, q', hq'⟩ := ZFSet.mem_sep.1 h1
  obtain ⟨h2, h3⟩ := ZFSet.pair_injective hq'
  obtain rfl : q' = q := Subtype.ext (h2.symm.trans hpq)
  exact h3

noncomputable def code (A : InternalGroup ZSet.{u}) : ZFSet.{u} :=
  ZFSet.pair A.X.set (ZFSet.pair A.P.set (ZFSet.pair A.I.set
    (ZFSet.pair (gr (s := A.P.set) (t := A.X.set) A.fst)
    (ZFSet.pair (gr (s := A.P.set) (t := A.X.set) A.snd)
    (ZFSet.pair (gr (s := A.P.set) (t := A.X.set) A.mul)
    (ZFSet.pair (gr (s := A.I.set) (t := A.X.set) A.one)
      (gr (s := A.X.set) (t := A.X.set) A.inv)))))))

theorem code_inj : Function.Injective code.{u} := fun A B h => by
  obtain ⟨hX, h⟩ := ZFSet.pair_injective h
  obtain ⟨hP, h⟩ := ZFSet.pair_injective h
  obtain ⟨hI, h⟩ := ZFSet.pair_injective h
  obtain ⟨h1, h⟩ := ZFSet.pair_injective h
  obtain ⟨h2, h⟩ := ZFSet.pair_injective h
  obtain ⟨h3, h⟩ := ZFSet.pair_injective h
  obtain ⟨h4, h5⟩ := ZFSet.pair_injective h
  exact IG_ext A B hX hP hI (gr_inj _ _ h1) (gr_inj _ _ h2) (gr_inj _ _ h3) (gr_inj _ _ h4)
    (gr_inj _ _ h5)

noncomputable def tagE (s z : ZFSet.{u}) : ((({z} : ZFSet.{u}).prod s : ZFSet.{u})) ≃ s :=
  (Equiv.ofBijective
    (fun g : s => (⟨ZFSet.pair z g.1, ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, g.2⟩⟩ :
      ((({z} : ZFSet.{u}).prod s : ZFSet.{u}))))
    ⟨fun _ _ h => Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val h)).2,
      fun p => by
        obtain ⟨a, ha, b, hb, h⟩ := ZFSet.mem_prod.1 p.2
        obtain rfl := ZFSet.mem_singleton.1 ha
        exact ⟨⟨b, hb⟩, Subtype.ext h.symm⟩⟩).symm

noncomputable def tag (G : ZGroup.{u}) (z : ZFSet.{u}) : ZGroup.{u} :=
  ⟨({z} : ZFSet.{u}).prod G.set, (tagE G.set z).group⟩

noncomputable def tagIso (G : ZGroup.{u}) (z : ZFSet.{u}) : tag G z ≅ G where
  hom := MonoidHom.mk' (fun x : (tag G z).set => tagE G.set z x)
    (fun a b => (tagE G.set z).apply_symm_apply _)
  inv := MonoidHom.mk' (fun x : G.set => ((tagE G.set z).symm x : (tag G z).set)) (fun a b => by
    show (tagE G.set z).symm (a * b) = (tagE G.set z).symm
      ((tagE G.set z) ((tagE G.set z).symm a) * (tagE G.set z) ((tagE G.set z).symm b))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  hom_inv_id := MonoidHom.ext fun x => (tagE G.set z).symm_apply_apply x
  inv_hom_id := MonoidHom.ext fun x => (tagE G.set z).apply_symm_apply x

theorem tag_inj (G : ZGroup.{u}) : Function.Injective (tag G) := fun z z' h => by
  have h1 : ZFSet.pair z (1 : G.set).1 ∈ (tag G z).set :=
    ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, (1 : G.set).2⟩
  rw [h] at h1
  exact ZFSet.mem_singleton.1 (ZFSet.pair_mem_prod.1 h1).1

theorem fib (q : Quotient (isIsomorphicSetoid ZGroup.{u})) :
    Nonempty ({H : ZGroup.{u} // Quotient.mk (isIsomorphicSetoid ZGroup.{u}) H = q} ≃
      {A : InternalGroup ZSet.{u} //
        Quotient.mk (isIsomorphicSetoid ZGroup.{u}) (back A) = q}) := by
  refine Function.Embedding.antisymm
    ⟨fun H => ⟨ofGroup.obj H.1, by rw [back_ofGroup]; exact H.2⟩,
      fun H H' h => Subtype.ext (part2a (congrArg Subtype.val h))⟩
    ⟨fun A => ⟨tag q.out (code A.1),
        (Quotient.sound (Nonempty.intro (tagIso q.out (code A.1)))).trans q.out_eq⟩,
      fun A A' h => Subtype.ext (code_inj (tag_inj q.out (congrArg Subtype.val h)))⟩

noncomputable def mkE {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
    (φ : C ≃ D) (h1 : ∀ d, F.obj (φ.symm d) = d) : D ⥤ C where
  obj := φ.symm
  map := fun {d d'} g => F.preimage (eqToHom (h1 d) ≫ g ≫ eqToHom (h1 d').symm)
  map_id := fun d => F.map_injective (by simp)
  map_comp := fun f g => F.map_injective (by simp)

theorem iso_of_ff {C D : Type*} [Category C] [Category D] (F : C ⥤ D) [F.Full] [F.Faithful]
    (φ : C ≃ D) (hφ : ∀ c, F.obj c = φ c) : ∃ E : D ⥤ C, F ⋙ E = 𝟭 C ∧ E ⋙ F = 𝟭 D := by
  have h1 : ∀ d, F.obj (φ.symm d) = d := fun d => (hφ _).trans (φ.apply_symm_apply d)
  have h2 : ∀ c, φ.symm (F.obj c) = c := fun c => by rw [hφ]; exact φ.symm_apply_apply c
  refine ⟨mkE F φ h1, CategoryTheory.Functor.ext (fun c => h2 c) (fun c c' f => F.map_injective ?_),
    CategoryTheory.Functor.ext (fun d => h1 d) (fun d d' g => ?_)⟩
  · show F.map (F.preimage (eqToHom (h1 (F.obj c)) ≫ F.map f ≫ eqToHom (h1 (F.obj c')).symm)) =
      F.map (eqToHom (h2 c) ≫ f ≫ eqToHom (h2 c').symm)
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  · simp [mkE]

noncomputable def mkF (φ : ZGroup.{u} ≃ InternalGroup ZSet.{u}) (α : ∀ H, φ H ≅ ofGroup.obj H) :
    ZGroup.{u} ⥤ InternalGroup ZSet.{u} where
  obj := φ
  map := fun {c c'} f => (α c).hom ≫ ofGroup.map f ≫ (α c').inv
  map_id := fun c => by simp
  map_comp := fun f g => by simp

noncomputable def mkFIso (φ : ZGroup.{u} ≃ InternalGroup ZSet.{u})
    (α : ∀ H, φ H ≅ ofGroup.obj H) : ofGroup ≅ mkF φ α :=
  (NatIso.ofComponents α (fun f => by simp [mkF])).symm

theorem part3 : ∃ (F : ZGroup.{u} ⥤ InternalGroup ZSet.{u})
    (E : InternalGroup ZSet.{u} ⥤ ZGroup.{u}),
      F ⋙ E = 𝟭 ZGroup.{u} ∧ E ⋙ F = 𝟭 (InternalGroup ZSet.{u}) := by
  let φ : ZGroup.{u} ≃ InternalGroup ZSet.{u} :=
    (Equiv.sigmaFiberEquiv (Quotient.mk (isIsomorphicSetoid ZGroup.{u}))).symm.trans
      ((Equiv.sigmaCongrRight fun q => (fib q).some).trans
        (Equiv.sigmaFiberEquiv fun A => Quotient.mk (isIsomorphicSetoid ZGroup.{u}) (back A)))
  have hφ : ∀ H, Nonempty (φ H ≅ ofGroup.obj H) := fun H => by
    have h1 : Quotient.mk (isIsomorphicSetoid ZGroup.{u}) (back (φ H)) = Quotient.mk _ H :=
      ((fib (Quotient.mk _ H)).some ⟨H, rfl⟩).2
    obtain ⟨i⟩ := Quotient.exact h1
    exact ⟨(backIso (φ H)).symm ≪≫ ofGroup.mapIso i⟩
  haveI : (mkF φ fun H => (hφ H).some).Full := Functor.Full.of_iso (mkFIso φ _)
  haveI : (mkF φ fun H => (hφ H).some).Faithful := Functor.Faithful.of_iso (mkFIso φ _)
  obtain ⟨E, hE⟩ := iso_of_ff (mkF φ fun H => (hφ H).some) φ (fun _ => rfl)
  exact ⟨_, E, hE⟩

noncomputable def mkIG (X P I : ZFSet.{u}) [Group X] (e : P ≃ X × X) (i0 : I)
    (hI : ∀ i : I, i = i0) : InternalGroup ZSet.{u} where
  X := ⟨X⟩
  P := ⟨P⟩
  I := ⟨I⟩
  fst := fun p => (e p).1
  snd := fun p => (e p).2
  isProduct := BinaryFan.IsLimit.mk _ (fun f g t => e.symm (f t, g t))
    (fun f g => funext fun t => congrArg Prod.fst (e.apply_symm_apply (f t, g t)))
    (fun f g => funext fun t => congrArg Prod.snd (e.apply_symm_apply (f t, g t)))
    (fun f g m hf hg => funext fun t => e.injective (by
      subst hf hg
      exact (e.apply_symm_apply _).symm))
  isTerminal := IsTerminal.ofUniqueHom (fun _ _ => i0) (fun _ _ => funext fun _ => hI _)
  mul := fun p => (e p).1 * (e p).2
  one := fun _ => 1
  inv := fun x => x⁻¹
  mul_assoc := fun a b c => funext fun t => by
    have h := e.apply_symm_apply
    change (e (e.symm ((e (e.symm (a t, b t))).1 * (e (e.symm (a t, b t))).2, c t))).1 *
      (e (e.symm (_, c t))).2 = (e (e.symm (a t, _))).1 *
      (e (e.symm (a t, (e (e.symm (b t, c t))).1 * (e (e.symm (b t, c t))).2))).2
    simp only [h, _root_.mul_assoc]
  one_mul := fun a => funext fun t => by
    change (e (e.symm (1, a t))).1 * (e (e.symm (1, a t))).2 = a t
    simp only [Equiv.apply_symm_apply, _root_.one_mul]
  mul_one := fun a => funext fun t => by
    change (e (e.symm (a t, 1))).1 * (e (e.symm (a t, 1))).2 = a t
    simp only [Equiv.apply_symm_apply, _root_.mul_one]
  inv_mul := fun a => funext fun t => by
    change (e (e.symm ((a t)⁻¹, a t))).1 * (e (e.symm ((a t)⁻¹, a t))).2 = 1
    simp only [Equiv.apply_symm_apply, inv_mul_cancel]
  mul_inv := fun a => funext fun t => by
    change (e (e.symm (a t, (a t)⁻¹))).1 * (e (e.symm (a t, (a t)⁻¹))).2 = 1
    simp only [Equiv.apply_symm_apply, mul_inv_cancel]

theorem nz {x : ZFSet.{u}} (h : (∅ : ZFSet.{u}) ∈ x) : (∅ : ZFSet.{u}) ≠ x := fun e => by
  rw [← e] at h; exact ZFSet.notMem_empty _ h

theorem h01 : (∅ : ZFSet.{u}) ≠ {∅} := nz (ZFSet.mem_singleton.2 rfl)

theorem ns {x : ZFSet.{u}} (h : ({∅} : ZFSet.{u}) ∈ x) : ({∅} : ZFSet.{u}) ≠ x := fun e => by
  rw [← e] at h; exact h01 (ZFSet.mem_singleton.1 h).symm

theorem n1 : (∅ : ZFSet.{u}) ∉ ({{∅}, two, {∅, {∅}, two}} : Set ZFSet.{u}) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨nz (ZFSet.mem_singleton.2 rfl), nz (by simp [two]), nz (by simp)⟩

theorem n2 : ({∅} : ZFSet.{u}) ∉ ({two, {∅, {∅}, two}} : Set ZFSet.{u}) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨ns (by simp [two]), ns (by simp)⟩

theorem n3 : (two.{u} : ZFSet.{u}) ≠ {∅, {∅}, two} := fun e => by
  have h : (two.{u} : ZFSet.{u}) ∈ ({∅, {∅}, two} : ZFSet.{u}) := by simp
  rw [← e] at h
  exact ZFSet.mem_irrefl _ h

theorem card_two : Nat.card ↥(two.{u} : ZFSet.{u}) = 2 := by
  have e : ↥(two.{u} : ZFSet.{u}) ≃ ↥({∅, {∅}} : Set ZFSet.{u}) :=
    Equiv.subtypeEquivRight (fun x => by simp [two])
  rw [Nat.card_congr e, _root_.Nat.card_coe_set_eq, Set.ncard_pair h01]

theorem card_four : Nat.card ↥(four.{u} : ZFSet.{u}) = 4 := by
  have e : ↥(four.{u} : ZFSet.{u}) ≃ ↥({∅, {∅}, two, {∅, {∅}, two}} : Set ZFSet.{u}) :=
    Equiv.subtypeEquivRight (fun x => by simp [four])
  rw [Nat.card_congr e, _root_.Nat.card_coe_set_eq, Set.ncard_insert_of_notMem n1,
    Set.ncard_insert_of_notMem n2, Set.ncard_pair n3]

theorem part2c : ∃ A : InternalGroup ZSet.{u}, A.X.set = two ∧ A.P.set = four := by
  haveI : Finite ↥(two.{u} : ZFSet.{u}) := Nat.finite_of_card_ne_zero (by rw [card_two]; norm_num)
  haveI : Finite ↥(four.{u} : ZFSet.{u}) :=
    Nat.finite_of_card_ne_zero (by rw [card_four]; norm_num)
  let e2 : ↥(two.{u} : ZFSet.{u}) ≃ Fin 2 := Finite.equivFinOfCardEq card_two
  let e4 : ↥(four.{u} : ZFSet.{u}) ≃ Fin 4 := Finite.equivFinOfCardEq card_four
  letI : Group ↥(two.{u} : ZFSet.{u}) :=
    (e2.trans (Multiplicative.ofAdd : ZMod 2 ≃ Multiplicative (ZMod 2))).group
  exact ⟨mkIG two four {∅} (e4.trans ((finProdFinEquiv (m := 2) (n := 2)).symm.trans
    (Equiv.prodCongr e2.symm e2.symm))) pt (fun i => Subtype.ext (ZFSet.mem_singleton.1 i.2)),
    rfl, rfl⟩

end Sol
end OMA.S_mo_409060_c2

theorem OMA.solution : type_of% @OMA.S_mo_409060_c2.main :=
  ⟨OMA.S_mo_409060_c2.Sol.part1, ⟨OMA.S_mo_409060_c2.Sol.part2a, OMA.S_mo_409060_c2.Sol.part2b,
    OMA.S_mo_409060_c2.Sol.part2c, OMA.S_mo_409060_c2.Sol.part2d⟩, OMA.S_mo_409060_c2.Sol.part3⟩
