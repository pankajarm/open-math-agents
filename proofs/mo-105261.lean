import OMAStatements.S_mo_105261
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.S_mo_105261_Proof

open CategoryTheory Opposite SimplexCategory OMA.S_mo_105261

universe u

private def strictMonoidalSingleObj (G : Type u) [Group G] (hcomm : ∀ g h : G, g * h = h * g) :
    MonoidalCategory (SingleObj G) where
  tensorObj _ _ := SingleObj.star G
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (f : G) * (g : G)
  tensorUnit := SingleObj.star G
  associator _ _ _ := Iso.refl (SingleObj.star G)
  leftUnitor _ := Iso.refl (SingleObj.star G)
  rightUnitor _ := Iso.refl (SingleObj.star G)
  tensorHom_def f g := by
    change (f : G) * (g : G) = (g : G) * (f : G)
    exact hcomm f g
  id_tensorHom_id _ _ := mul_one (1 : G)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change ((g₁ : G) * (g₂ : G)) * ((f₁ : G) * (f₂ : G)) =
      ((g₁ : G) * (f₁ : G)) * ((g₂ : G) * (f₂ : G))
    rw [mul_assoc, ← mul_assoc (g₂ : G), hcomm (g₂ : G) (f₁ : G), mul_assoc (f₁ : G), ← mul_assoc]
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (1 : G) * (((f₁ : G) * (f₂ : G)) * (f₃ : G)) =
      ((f₁ : G) * ((f₂ : G) * (f₃ : G))) * (1 : G)
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor_naturality f := by
    change (1 : G) * (f : G) = (f : G) * (1 : G)
    rw [one_mul, mul_one]
  rightUnitor_naturality f := by
    change (1 : G) * (f : G) = (f : G) * (1 : G)
    rw [one_mul, mul_one]
  pentagon _ _ _ _ := by simp
  triangle _ _ := by simp

private lemma strictMonoidalSingleObj_associator (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (X Y Z : SingleObj G) :
    (@MonoidalCategoryStruct.associator _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct X Y Z).hom = 𝟙 _ :=
  rfl

private lemma strictMonoidalSingleObj_associator_inv (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (X Y Z : SingleObj G) :
    (@MonoidalCategoryStruct.associator _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct X Y Z).inv = 𝟙 _ :=
  rfl

private lemma strictMonoidalSingleObj_whiskerLeft (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (X : SingleObj G) (f : SingleObj.star G ⟶ SingleObj.star G) :
    @MonoidalCategoryStruct.whiskerLeft _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct X _ _ f = f :=
  rfl

private lemma strictMonoidalSingleObj_whiskerRight (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (f : SingleObj.star G ⟶ SingleObj.star G) (X : SingleObj G) :
    @MonoidalCategoryStruct.whiskerRight _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct _ _ f X = f :=
  rfl

private lemma strictMonoidalSingleObj_leftUnitor (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (X : SingleObj G) :
    (@MonoidalCategoryStruct.leftUnitor _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct X).hom = 𝟙 _ :=
  rfl

private lemma strictMonoidalSingleObj_rightUnitor (G : Type u) [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (X : SingleObj G) :
    (@MonoidalCategoryStruct.rightUnitor _ _ (strictMonoidalSingleObj G hcomm).toMonoidalCategoryStruct X).hom = 𝟙 _ := by
  cases X
  rfl

private lemma part1 (G : Type u) [Group G] :
    Nonempty (MonoidalCategory (SingleObj G)) ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · rintro ⟨M⟩ g h
    letI : MonoidalCategory (SingleObj G) := M
    let s : SingleObj G := SingleObj.star G
    let l : G := (MonoidalCategoryStruct.leftUnitor s).hom
    let r : G := (MonoidalCategoryStruct.rightUnitor s).hom
    have hwl : ∀ x : G, MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (x : s ⟶ s) = l⁻¹ * x * l := by
      intro x
      have hnat := MonoidalCategory.leftUnitor_naturality (X := s) (Y := s) (f := (x : s ⟶ s))
      change l * MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (x : s ⟶ s) = x * l at hnat
      calc
        MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (x : s ⟶ s)
            = l⁻¹ * (l * MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (x : s ⟶ s)) := (inv_mul_cancel_left l _).symm
        _ = l⁻¹ * (x * l) := by rw [hnat]
        _ = l⁻¹ * x * l := (mul_assoc _ _ _).symm
    have hwr : ∀ x : G, MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (x : s ⟶ s) s = r⁻¹ * x * r := by
      intro x
      have hnat := MonoidalCategory.rightUnitor_naturality (X := s) (Y := s) (f := (x : s ⟶ s))
      change r * MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (x : s ⟶ s) s = x * r at hnat
      calc
        MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (x : s ⟶ s) s
            = r⁻¹ * (r * MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (x : s ⟶ s) s) := (inv_mul_cancel_left r _).symm
        _ = r⁻¹ * (x * r) := by rw [hnat]
        _ = r⁻¹ * x * r := (mul_assoc _ _ _).symm
    have heh : ∀ a b : G, (l⁻¹ * b * l) * (r⁻¹ * a * r) = (r⁻¹ * a * r) * (l⁻¹ * b * l) := by
      intro a b
      have h1 := MonoidalCategory.whisker_exchange (W := s) (X := s) (Y := s) (Z := s)
        (f := (a : s ⟶ s)) (g := (b : s ⟶ s))
      change MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (a : s ⟶ s) s *
          MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (b : s ⟶ s) =
        MonoidalCategoryStruct.whiskerLeft s (Y₁ := s) (Y₂ := s) (b : s ⟶ s) *
          MonoidalCategoryStruct.whiskerRight (X₁ := s) (X₂ := s) (a : s ⟶ s) s at h1
      rw [hwl, hwr] at h1
      exact h1.symm
    have hgh := heh (r * g * r⁻¹) (l * h * l⁻¹)
    simpa [mul_assoc] using hgh.symm
  · intro hcomm
    exact ⟨strictMonoidalSingleObj G hcomm⟩

private lemma part2 (G : Type u) [CommGroup G] :
    (∃ (M : MonoidalCategory (SingleObj G)) (S : @SymmetricCategory (SingleObj G) _ M),
      @IsPermutativeSingleObj G _ M S) ∧
    (∀ (M : MonoidalCategory (SingleObj G)) (S : @SymmetricCategory (SingleObj G) _ M),
      @IsPermutativeSingleObj G _ M S →
      (∀ (f g : SingleObj.star G ⟶ SingleObj.star G),
        @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct _ _ _ _ f g = f * g) ∧
      (∀ X Y : SingleObj G, (@BraidedCategory.braiding _ _ M S.toBraidedCategory X Y).hom = 𝟙 _)) := by
  constructor
  · let M : MonoidalCategory (SingleObj G) := strictMonoidalSingleObj G mul_comm
    letI : MonoidalCategory (SingleObj G) := M
    let B : BraidedCategory (SingleObj G) :=
      { braiding := fun _ _ => Iso.refl (SingleObj.star G)
        braiding_naturality_right := fun X {Y₁ Y₂} f => by
          cases X; cases Y₁; cases Y₂
          simp only [Iso.refl_hom, strictMonoidalSingleObj_whiskerLeft G mul_comm,
            strictMonoidalSingleObj_whiskerRight G mul_comm]
          change (1 : G) * (f : G) = (f : G) * 1
          rw [one_mul, mul_one]
        braiding_naturality_left := fun {X₁ X₂} f Y => by
          cases X₁; cases X₂; cases Y
          simp only [Iso.refl_hom, strictMonoidalSingleObj_whiskerLeft G mul_comm,
            strictMonoidalSingleObj_whiskerRight G mul_comm]
          change (1 : G) * (f : G) = (f : G) * 1
          rw [one_mul, mul_one]
        hexagon_forward := fun X Y Z => by
          cases X; cases Y; cases Z
          simp only [Iso.refl_hom, strictMonoidalSingleObj_associator G mul_comm,
            strictMonoidalSingleObj_whiskerLeft G mul_comm,
            strictMonoidalSingleObj_whiskerRight G mul_comm,
            Category.id_comp, Category.comp_id]
          change (1 : G) = 1 * 1
          exact (mul_one 1).symm
        hexagon_reverse := fun X Y Z => by
          cases X; cases Y; cases Z
          simp only [Iso.refl_hom, strictMonoidalSingleObj_associator_inv G mul_comm,
            strictMonoidalSingleObj_whiskerLeft G mul_comm,
            strictMonoidalSingleObj_whiskerRight G mul_comm,
            Category.id_comp, Category.comp_id]
          change (1 : G) = 1 * 1
          exact (mul_one 1).symm }
    letI : BraidedCategory (SingleObj G) := B
    let S : SymmetricCategory (SingleObj G) :=
      { symmetry := fun X Y => by
          cases X; cases Y
          exact Category.id_comp _ }
    exact ⟨M, S, ⟨strictMonoidalSingleObj_associator G mul_comm,
      strictMonoidalSingleObj_leftUnitor G mul_comm,
      strictMonoidalSingleObj_rightUnitor G mul_comm⟩⟩
  · intro M S hperm
    letI : MonoidalCategory (SingleObj G) := M
    letI : SymmetricCategory (SingleObj G) := S
    have hA : ∀ X Y Z : SingleObj G, (MonoidalCategoryStruct.associator X Y Z).hom = 𝟙 _ := hperm.1
    have hL : ∀ X : SingleObj G, (MonoidalCategoryStruct.leftUnitor X).hom = 𝟙 _ := hperm.2.1
    have hR : ∀ X : SingleObj G, (MonoidalCategoryStruct.rightUnitor X).hom = 𝟙 _ := hperm.2.2
    have hwl : ∀ (g : SingleObj.star G ⟶ SingleObj.star G),
        MonoidalCategoryStruct.whiskerLeft (SingleObj.star G) g = g := by
      intro g
      have hnat := MonoidalCategory.leftUnitor_naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
      rw [hL] at hnat
      simp only [Category.comp_id, Category.id_comp] at hnat
      exact hnat
    have hwr : ∀ (f : SingleObj.star G ⟶ SingleObj.star G),
        MonoidalCategoryStruct.whiskerRight f (SingleObj.star G) = f := by
      intro f
      have hnat := MonoidalCategory.rightUnitor_naturality (X := SingleObj.star G) (Y := SingleObj.star G) f
      rw [hR] at hnat
      simp only [Category.comp_id, Category.id_comp] at hnat
      exact hnat
    have hten : ∀ (f g : SingleObj.star G ⟶ SingleObj.star G),
        MonoidalCategoryStruct.tensorHom f g = f * g := by
      intro f g
      rw [MonoidalCategory.tensorHom_def, hwr, hwl]
      exact mul_comm g f
    refine ⟨hten, fun X Y => ?_⟩
    cases X; cases Y
    have hhex := BraidedCategory.hexagon_forward (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
    have hwr' : MonoidalCategoryStruct.whiskerRight
        (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom (SingleObj.star G) =
        (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom := hwr _
    have hwl' : MonoidalCategoryStruct.whiskerLeft (SingleObj.star G)
        (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom =
        (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom := hwl _
    have hhex' : ((BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom : G) =
        ((BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom : G) *
        ((BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom : G) := by
      have h1 : (BraidedCategory.braiding (SingleObj.star G) (MonoidalCategoryStruct.tensorObj (SingleObj.star G) (SingleObj.star G))).hom =
          (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom ≫
          (BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom := by
        simpa only [hA, hwr', hwl', Category.id_comp, Category.comp_id] using hhex
      exact h1
    exact mul_right_cancel
      (b := ((BraidedCategory.braiding (SingleObj.star G) (SingleObj.star G)).hom : G))
      (by change _ * _ = (1 : G) * _; rw [one_mul]; exact hhex'.symm)

private lemma part3 : IsEmpty (MonoidalCategory (SingleObj (Equiv.Perm (Fin 3)))) := by
  constructor
  intro M
  have hcomm := (part1 (Equiv.Perm (Fin 3))).mp ⟨M⟩
  have h := hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  revert h0
  decide

private lemma moore0_subsingleton (G : Type u) [CommGroup G] :
    Subsingleton (mooreSubgroup G 0) := by
  constructor
  intro ⟨x, _⟩ ⟨y, _⟩
  apply Subtype.ext
  apply CategoryTheory.Functor.ext
  · intro i j f
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    have hf : f = 𝟙 0 := Subsingleton.elim f (𝟙 0)
    subst hf
    simp [x.map_id, y.map_id]
  · intro _; rfl

private def moore1Equiv (G : Type u) [CommGroup G] : mooreSubgroup G 1 ≃* G where
  toFun x := x.1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  map_mul' _ _ := rfl
  invFun g :=
    ⟨{ obj := fun _ => SingleObj.star G
       map := fun {i j} _ => if i = j then (1 : G) else g
       map_id := fun i => by simp; rfl
       map_comp := fun {i j k} f₁ f₂ => by
         have h1 : i ≤ j := leOfHom f₁
         have h2 : j ≤ k := leOfHom f₂
         fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [SingleObj.comp_as_mul] at h1 h2 ⊢ },
     fun i => by
       have hi : i = 0 := Fin.eq_zero i
       subst hi
       apply CategoryTheory.Functor.ext
       · intro a b f
         have ha : a = 0 := Fin.eq_zero a
         have hb : b = 0 := Fin.eq_zero b
         subst ha; subst hb
         have hf : f = 𝟙 0 := Subsingleton.elim f (𝟙 0)
         subst hf
         simp; rfl
       · intro _; rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply CategoryTheory.Functor.ext
    · intro i j f
      have hle : i ≤ j := leOfHom f
      fin_cases i <;> fin_cases j
      · have hf : f = 𝟙 0 := Subsingleton.elim _ _
        subst hf; simp [x.1.map_id]; rfl
      · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
        subst hf; simp
      · exfalso; revert hle; decide
      · have hf : f = 𝟙 1 := Subsingleton.elim _ _
        subst hf; simp [x.1.map_id]; rfl
    · intro _; rfl
  right_inv g := by simp

private lemma moore_ge2_subsingleton (G : Type u) [CommGroup G] (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (mooreSubgroup G n) := by
  cases n with
  | zero => omega
  | succ m =>
      have hm : 1 ≤ m := by omega
      constructor
      intro ⟨x, hx⟩ ⟨y, hy⟩
      have htriv : ∀ (z : (nerve (SingleObj G)).obj (op (SimplexCategory.mk (m + 1)))),
          (∀ k : Fin (m + 1), nerveFace G k.succ z = 1) →
          ∀ (i j : Fin (m + 2)) (f : i ⟶ j), z.map f = (1 : G) := by
        intro z hz
        have h0j : ∀ (j : Fin (m + 2)) (f : (0 : Fin (m + 2)) ⟶ j), z.map f = (1 : G) := by
          intro j f
          by_cases hj0 : j = 0
          · subst hj0
            have hf : f = 𝟙 0 := Subsingleton.elim _ _
            subst hf
            exact z.map_id 0
          · obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), k.succ ≠ j := by
              by_cases hj1 : j.1 = 1
              · refine ⟨⟨1, by omega⟩, ?_⟩
                intro heq
                have : (2 : ℕ) = 1 := by
                  have h1 := congrArg Fin.val heq
                  simpa [hj1] using h1
                omega
              · refine ⟨⟨0, by omega⟩, ?_⟩
                intro heq
                have h1 := congrArg Fin.val heq
                simp at h1
                exact hj1 h1.symm
            have hface := hz k
            have h0_im : (SimplexCategory.δ k.succ).toOrderHom 0 = 0 := by
              simp [SimplexCategory.δ, Fin.succAbove_zero]
            obtain ⟨j', hj'⟩ : ∃ j' : Fin (m + 1), (SimplexCategory.δ k.succ).toOrderHom j' = j := by
              have hmem : j ∈ Set.range (Fin.succAbove k.succ) := by
                rw [Fin.range_succAbove]
                exact hk.symm
              rcases hmem with ⟨j', hj'⟩
              exact ⟨j', hj'⟩
            have hle' : (0 : Fin (m + 1)) ≤ j' := Fin.zero_le j'
            have hmap := congrArg (fun F => F.map (homOfLE hle')) hface
            have heq_f : ∀ {a b : Fin (m + 2)} (ha : a = 0) (hb : b = j) (g : a ⟶ b),
                z.map g = z.map f := by
              rintro a b rfl rfl g
              congr 1
              exact Subsingleton.elim g f
            rw [← heq_f h0_im hj' _]
            exact hmap
        intro i j f
        have hcomp := z.map_comp (homOfLE (Fin.zero_le i)) f
        have h1 : z.map (homOfLE (Fin.zero_le i) ≫ f) = (1 : G) := h0j j _
        have h2 : z.map (homOfLE (Fin.zero_le i)) = (1 : G) := h0j i _
        rw [h1, SingleObj.comp_as_mul, h2, mul_one] at hcomp
        exact hcomp.symm
      apply Subtype.ext
      apply CategoryTheory.Functor.ext
      · intro i j f
        rw [htriv x hx i j f, htriv y hy i j f]
        simp
      · intro _; rfl

private lemma part4 (G : Type u) [CommGroup G] :
    (∀ {m n : ℕ} (φ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
        (x y : (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))),
      (nerve (SingleObj G)).map φ.op (x * y) =
        (nerve (SingleObj G)).map φ.op x * (nerve (SingleObj G)).map φ.op y) ∧
    Subsingleton (mooreSubgroup G 0) ∧
    Nonempty (mooreSubgroup G 1 ≃* G) ∧
    (∀ n : ℕ, 2 ≤ n → Subsingleton (mooreSubgroup G n)) :=
  ⟨fun φ x y => by
    apply CategoryTheory.Functor.ext
    · intro _ _ _; simp; rfl
    · intro _; rfl,
   moore0_subsingleton G,
   ⟨moore1Equiv G⟩,
   moore_ge2_subsingleton G⟩

private lemma mooreZ_subsingleton (G : Type u) [CommGroup G] (m : ℤ) (hm : m ≠ 1) :
    Subsingleton (mooreZ G m) := by
  cases m with
  | ofNat k =>
      cases k with
      | zero =>
          change Subsingleton (Additive (mooreSubgroup G 0))
          have := moore0_subsingleton G
          exact Equiv.subsingleton Additive.toMul
      | succ k =>
          cases k with
          | zero => exact absurd rfl hm
          | succ k =>
              change Subsingleton (Additive (mooreSubgroup G (k + 2)))
              have := moore_ge2_subsingleton G (k + 2) (by omega)
              exact Equiv.subsingleton Additive.toMul
  | negSucc k =>
      change Subsingleton PUnit.{u + 1}
      infer_instance

private lemma mooreZBoundary_eq_zero (G : Type u) [CommGroup G] (m : ℤ) :
    mooreZBoundary G m = 0 := by
  ext x
  by_cases hm : m = 1
  · subst hm
    have : Subsingleton (mooreZ G (1 - 1)) := mooreZ_subsingleton G 0 (by omega)
    exact Subsingleton.elim _ _
  · have : Subsingleton (mooreZ G m) := mooreZ_subsingleton G m hm
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp

private lemma cochainSign_sq (n : ℤ) : cochainSign n * cochainSign n = 1 := by
  unfold cochainSign
  split_ifs <;> norm_num

private lemma mooreZCast_comp {G : Type u} [CommGroup G] {a b c : ℤ}
    (hab : a = b) (hbc : b = c) (y : mooreZ G a) :
    mooreZCast hbc (mooreZCast hab y) = mooreZCast (hab.trans hbc) y := by
  subst hab; subst hbc; rfl

private lemma mooreZCast_rfl {G : Type u} [CommGroup G] {a : ℤ} (h : a = a) (y : mooreZ G a) :
    mooreZCast h y = y := rfl

private def moore1AddEquiv (G : Type u) [CommGroup G] : mooreZ G 1 ≃+ Additive G where
  toFun x := Additive.ofMul (moore1Equiv G (Additive.toMul x))
  invFun g := Additive.ofMul ((moore1Equiv G).symm (Additive.toMul g))
  left_inv x := congrArg Additive.ofMul ((moore1Equiv G).left_inv (Additive.toMul x))
  right_inv g := congrArg Additive.ofMul ((moore1Equiv G).right_inv (Additive.toMul g))
  map_add' x y := congrArg Additive.ofMul ((moore1Equiv G).map_mul (Additive.toMul x) (Additive.toMul y))

private def homCochainsEquiv (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G] (m : ℕ) :
    homCochains C G ((m : ℤ) - 1) ≃+ (C.obj m →+ Additive G) where
  toFun φ :=
    (moore1AddEquiv G).toAddMonoidHom.comp
      ((mooreZCast (by omega : ((m : ℤ) - ((m : ℤ) - 1)) = 1)).comp (φ m))
  map_add' φ ψ := by ext x; simp
  invFun f k :=
    if hk : k = m then
      (mooreZCast (by omega : (1 : ℤ) = (k : ℤ) - ((m : ℤ) - 1))).comp
        (((moore1AddEquiv G).symm.toAddMonoidHom).comp (hk ▸ f))
    else 0
  left_inv φ := by
    funext k
    ext x
    by_cases hk : k = m
    · subst hk
      simp only [↓reduceDIte, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply]
      rw [mooreZCast_comp, mooreZCast_rfl]
    · have : Subsingleton (mooreZ G ((k : ℤ) - ((m : ℤ) - 1))) :=
        mooreZ_subsingleton G _ (by omega)
      exact Subsingleton.elim _ _
  right_inv f := by
    ext x
    simp only [AddMonoidHom.comp_apply, ↓reduceDIte, AddEquiv.coe_toAddMonoidHom]
    rw [mooreZCast_comp, mooreZCast_rfl, AddEquiv.apply_symm_apply]

private lemma homCoboundary_eq_neg_sign (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G]
    (m : ℕ) (φ : homCochains C G ((m : ℤ) - 1)) :
    homCochainsEquiv C G (m + 1)
      (homCochainsCast (by omega : ((m : ℤ) - 1) + 1 = ((m + 1 : ℕ) : ℤ) - 1)
        (homCoboundary C G ((m : ℤ) - 1) φ)) =
      (-cochainSign ((m : ℤ) - 1)) • ordinaryCoboundary C G m (homCochainsEquiv C G m φ) := by
  ext x
  have hcast_eq :
      ∀ {a b : ℤ} (h : a = b) (ψ : homCochains C G a) (k : ℕ) (x : C.obj k),
        homCochainsCast h ψ k x = mooreZCast (by omega : (k : ℤ) - a = (k : ℤ) - b) (ψ k x) := by
    intro a b h ψ k x
    subst h
    rfl
  simp only [homCochainsEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.comp_apply,
    AddMonoidHom.zsmul_apply, ordinaryCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    AddEquiv.coe_toAddMonoidHom]
  rw [hcast_eq]
  change (moore1AddEquiv G)
      (mooreZCast _ (mooreZCast _
        ((mooreZCast _ (mooreZBoundary G _ (φ (m + 1) x))) -
          cochainSign ((m : ℤ) - 1) • mooreZCast _ (φ m (C.d m x))))) = _
  rw [mooreZBoundary_eq_zero, AddMonoidHom.zero_apply, map_zero, zero_sub,
    map_neg, map_neg, map_neg, map_zsmul, map_zsmul, map_zsmul, ← neg_zsmul]
  congr 2
  rw [mooreZCast_comp, mooreZCast_comp]

private lemma homCochainsCast_injective {C : NonnegChainComplex.{u}} {G : Type u} [CommGroup G]
    {a b : ℤ} (h : a = b) :
    Function.Injective (homCochainsCast (C := C) (G := G) h) := by
  subst h
  exact fun _ _ hab => hab

private lemma homCochainsCast_coboundary {C : NonnegChainComplex.{u}} {G : Type u} [CommGroup G]
    {a b c : ℤ} (hab : a = b) (hac : a + 1 = c) (hbc : b + 1 = c)
    (ψ : homCochains C G a) :
    homCochainsCast hbc (homCoboundary C G b (homCochainsCast hab ψ)) =
      homCochainsCast hac (homCoboundary C G a ψ) := by
  subst hab
  rfl

private lemma spectrumCohomology_iso_succ (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G]
    (n : ℤ) :
    Nonempty (spectrumCohomology C G n ≃+ ordinaryCohomology C G (n + 1)) := by
  by_cases hn : n + 1 < 0
  · have hsub1 : Subsingleton (spectrumCohomology C G n) := by
      have : Subsingleton (homCochains C G n) := by
        constructor
        intro φ ψ
        funext k
        ext x
        have := mooreZ_subsingleton G ((k : ℤ) - n) (by omega)
        exact Subsingleton.elim _ _
      constructor
      intro a b
      induction a using QuotientAddGroup.induction_on with
      | _ x =>
        induction b using QuotientAddGroup.induction_on with
        | _ y =>
          congr 1
          exact Subtype.ext (Subsingleton.elim x.1 y.1)
    have hsub2 : Subsingleton (ordinaryCohomology C G (n + 1)) := by
      cases h : n + 1 with
      | ofNat k =>
          have : (0 : ℤ) ≤ Int.ofNat k := Int.ofNat_nonneg k
          omega
      | negSucc k =>
          change Subsingleton PUnit.{u + 1}
          infer_instance
    exact ⟨{
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun y => Subsingleton.elim _ _
      map_add' := fun _ _ => (add_zero 0).symm }⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 1 = (m : ℤ) := ⟨(n + 1).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hn_eq : n = (m : ℤ) - 1 := by omega
    subst hn_eq
    have hm1 : ((m : ℤ) - 1) + 1 = (m : ℤ) := by omega
    rw [hm1]
    change Nonempty (((homCocycles C G ((m : ℤ) - 1)) ⧸ (homCoboundaries C G ((m : ℤ) - 1))) ≃+
      ((ordinaryCocycles C G m) ⧸ (ordinaryCoboundaries C G m)))
    let eC : homCochains C G ((m : ℤ) - 1) ≃+ (C.obj m →+ Additive G) := homCochainsEquiv C G m
    have hcocycle : ∀ φ : homCochains C G ((m : ℤ) - 1),
        φ ∈ homCocycles C G ((m : ℤ) - 1) ↔ eC φ ∈ ordinaryCocycles C G m := by
      intro φ
      rw [homCocycles, ordinaryCocycles, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      constructor
      · intro hφ
        have h1 := homCoboundary_eq_neg_sign C G m φ
        rw [hφ, map_zero, map_zero] at h1
        have h2 := congrArg (fun f => (-cochainSign ((m : ℤ) - 1)) • f) h1.symm
        rw [zsmul_zero, ← mul_zsmul, neg_mul_neg, cochainSign_sq, one_zsmul] at h2
        exact h2
      · intro hφ
        have h1 := homCoboundary_eq_neg_sign C G m φ
        rw [hφ, zsmul_zero] at h1
        have h2 : homCochainsCast (by omega : ((m : ℤ) - 1) + 1 = ((m + 1 : ℕ) : ℤ) - 1)
            (homCoboundary C G ((m : ℤ) - 1) φ) = 0 :=
          (homCochainsEquiv C G (m + 1)).injective (by rw [map_zero]; exact h1)
        exact homCochainsCast_injective _ (by rw [map_zero]; exact h2)
    let eZ : homCocycles C G ((m : ℤ) - 1) ≃+ ordinaryCocycles C G m :=
      { toFun := fun ⟨φ, hφ⟩ => ⟨eC φ, (hcocycle φ).mp hφ⟩
        invFun := fun ⟨f, hf⟩ => ⟨eC.symm f, (hcocycle (eC.symm f)).mpr (by simpa using hf)⟩
        left_inv := fun ⟨φ, _⟩ => Subtype.ext (eC.left_inv φ)
        right_inv := fun ⟨f, _⟩ => Subtype.ext (eC.right_inv f)
        map_add' := fun _ _ => Subtype.ext (map_add eC _ _) }
    have hB : AddSubgroup.map eZ.toAddMonoidHom (homCoboundaries C G ((m : ℤ) - 1)) =
        ordinaryCoboundaries C G m := by
      cases m with
      | zero =>
          rw [ordinaryCoboundaries, eq_bot_iff]
          rintro ⟨f, hf⟩ ⟨⟨φ, hφ⟩, hmem, heq⟩
          rw [AddSubgroup.mem_bot, ← heq]
          apply Subtype.ext
          change eC φ = 0
          rcases hmem with ⟨ψ, hψ⟩
          have : Subsingleton (homCochains C G (((0 : ℕ) : ℤ) - 1 - 1)) := by
            constructor; intro a b; funext k; ext x
            have := mooreZ_subsingleton G ((k : ℤ) - (((0 : ℕ) : ℤ) - 1 - 1)) (by omega)
            exact Subsingleton.elim _ _
          have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
          subst hψ0
          simp only [AddMonoidHom.comp_apply, map_zero] at hψ
          have hφ0 : φ = 0 := hψ.symm
          rw [hφ0, map_zero]
      | succ k =>
          ext ⟨f, hf⟩
          simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, ordinaryCoboundaries,
            AddSubgroup.mem_comap, AddSubgroup.coe_subtype, AddMonoidHom.mem_range]
          constructor
          · rintro ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩, heq⟩
            have hf_eq : f = eC φ := congrArg Subtype.val heq.symm
            rw [hf_eq]
            have h1 := homCoboundary_eq_neg_sign C G k (homCochainsCast (by omega : (((k + 1 : ℕ) : ℤ) - 1 - 1) = (k : ℤ) - 1) ψ)
            have hcast_id :
                homCochainsCast (by omega : ((k : ℤ) - 1) + 1 = ((k + 1 : ℕ) : ℤ) - 1)
                  (homCoboundary C G ((k : ℤ) - 1)
                    (homCochainsCast (by omega : (((k + 1 : ℕ) : ℤ) - 1 - 1) = (k : ℤ) - 1) ψ)) = φ := by
              rw [homCochainsCast_coboundary]
              exact hψ
            rw [hcast_id] at h1
            refine ⟨(-cochainSign ((k : ℤ) - 1)) • homCochainsEquiv C G k
              (homCochainsCast (by omega : (((k + 1 : ℕ) : ℤ) - 1 - 1) = (k : ℤ) - 1) ψ), ?_⟩
            rw [map_zsmul, ← h1]
          · rintro ⟨g, hg⟩
            let ψ : homCochains C G (((k + 1 : ℕ) : ℤ) - 1 - 1) :=
              homCochainsCast (by omega : (k : ℤ) - 1 = (((k + 1 : ℕ) : ℤ) - 1 - 1))
                ((homCochainsEquiv C G k).symm ((-cochainSign ((k : ℤ) - 1)) • g))
            refine ⟨eZ.symm ⟨f, hf⟩, ?_, eZ.apply_symm_apply _⟩
            refine ⟨ψ, ?_⟩
            apply eC.injective
            rw [show (homCocycles C G _).subtype (eZ.symm ⟨f, hf⟩) = eC.symm f from rfl,
              eC.apply_symm_apply]
            change eC (homCochainsCast _ (homCoboundary C G _ ψ)) = f
            have h1 := homCoboundary_eq_neg_sign C G k
              ((homCochainsEquiv C G k).symm ((-cochainSign ((k : ℤ) - 1)) • g))
            rw [AddEquiv.apply_symm_apply, map_zsmul (ordinaryCoboundary C G k), ← mul_zsmul,
              neg_mul_neg, cochainSign_sq, one_zsmul, hg] at h1
            rw [← h1]
            congr 1
            exact homCochainsCast_coboundary (by omega) (by omega) (by omega) _
    exact ⟨{
      toFun := QuotientAddGroup.lift (homCoboundaries C G ((m : ℤ) - 1))
        ((QuotientAddGroup.mk' (ordinaryCoboundaries C G m)).comp eZ.toAddMonoidHom)
        (fun x hx => by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff, ← hB]
          exact ⟨x, hx, rfl⟩)
      invFun := QuotientAddGroup.lift (ordinaryCoboundaries C G m)
        ((QuotientAddGroup.mk' (homCoboundaries C G ((m : ℤ) - 1))).comp eZ.symm.toAddMonoidHom)
        (fun y hy => by
          rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq_zero_iff]
          rw [← hB] at hy
          rcases hy with ⟨x, hx, rfl⟩
          simpa using hx)
      left_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with
        | _ x => simp
      right_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with
        | _ y => simp
      map_add' := fun _ _ => map_add _ _ _ }⟩

private lemma part5 (G : Type u) [CommGroup G] (C : NonnegChainComplex.{u}) (n : ℤ) :
    Nonempty (spectrumCohomology C G n ≃+ ordinaryCohomology C G (n + 1)) ∧
    Nonempty (spectrumCohomology C G (-n) ≃+ ordinaryCohomology C G (1 - n)) := by
  refine ⟨spectrumCohomology_iso_succ C G n, ?_⟩
  have h := spectrumCohomology_iso_succ C G (-n)
  rwa [show -n + 1 = 1 - n by omega] at h

end OMA.S_mo_105261_Proof

open OMA.S_mo_105261 OMA.S_mo_105261_Proof

theorem OMA.solution : type_of% @OMA.S_mo_105261.main :=
  ⟨part1, part2, part3, part4, part5⟩
