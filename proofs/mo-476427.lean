import OMAStatements.S_mo_476427

open OMA.S_mo_476427

namespace OMA_mo_476427

/-! ### 1. Basic `AbGroup`, `AbHom`, `AbIso`, and `altSum` lemmas -/

private lemma ab_add_zero (A : AbGroup) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_neg_neg (A : AbGroup) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun z => A.add z a) (A.add_left_neg (A.neg a))
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h
  exact h

private lemma ab_neg_add (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hs : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
        A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h1 := congrArg (fun z => A.add (A.neg (A.add a b)) z) hs
  rw [A.add_comm (A.neg (A.add a b)) (A.add _ _), A.add_assoc, A.add_comm (A.add a b),
      A.add_left_neg, ab_add_zero, ab_add_zero] at h1
  exact h1.symm

private lemma ab_sub_eq_zero_iff (A : AbGroup) (a b : A.carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => A.add z b) h
    rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
    exact h1
  · intro h; subst h; exact ab_add_right_neg A a

private lemma ab_add4 (A : AbGroup) (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private lemma abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h1 := congrArg (fun z => B.add (B.neg (f.toFun A.zero)) z) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, abHom_map_zero]
  have h1 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h1
  exact h1

private def abIso_symm {A B : AbGroup} (e : AbIso A B) : AbIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def abIso_trans {A B C : AbGroup} (e₁ : AbIso A B) (e₂ : AbIso B C) : AbIso A C where
  toHom :=
    { toFun := fun x => e₂.toHom.toFun (e₁.toHom.toFun x)
      map_add := fun x y => by rw [e₁.toHom.map_add, e₂.toHom.map_add] }
  invHom :=
    { toFun := fun z => e₁.invHom.toFun (e₂.invHom.toFun z)
      map_add := fun x y => by rw [e₂.invHom.map_add, e₁.invHom.map_add] }
  left_inv := fun x => by dsimp only; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by dsimp only; rw [e₁.right_inv, e₂.right_inv]

private noncomputable def abIso_of_bijective {A B : AbGroup} (f : AbHom A B)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) : AbIso A B where
  toHom := f
  invHom :=
    { toFun := fun y => Classical.choose (hsurj y)
      map_add := fun y₁ y₂ => by
        apply hinj
        rw [f.map_add, Classical.choose_spec (hsurj (B.add y₁ y₂)),
            Classical.choose_spec (hsurj y₁), Classical.choose_spec (hsurj y₂)] }
  left_inv := fun x => hinj _ _ (Classical.choose_spec (hsurj (f.toFun x)))
  right_inv := fun y => Classical.choose_spec (hsurj y)

private noncomputable def abIso_of_same_ker_surj {Q A B : AbGroup}
    (f : AbHom Q A) (g : AbHom Q B)
    (hf_surj : ∀ a, ∃ q, f.toFun q = a)
    (hg_surj : ∀ b, ∃ q, g.toFun q = b)
    (hker : ∀ q, f.toFun q = A.zero ↔ g.toFun q = B.zero) : AbIso A B := by
  have hwell : ∀ q₁ q₂, f.toFun q₁ = f.toFun q₂ → g.toFun q₁ = g.toFun q₂ := by
    intro q₁ q₂ h
    rw [← ab_sub_eq_zero_iff] at h ⊢
    rw [← abHom_map_neg, ← f.map_add] at h
    rw [← abHom_map_neg, ← g.map_add]
    exact (hker _).mp h
  have hwell' : ∀ q₁ q₂, g.toFun q₁ = g.toFun q₂ → f.toFun q₁ = f.toFun q₂ := by
    intro q₁ q₂ h
    rw [← ab_sub_eq_zero_iff] at h ⊢
    rw [← abHom_map_neg, ← g.map_add] at h
    rw [← abHom_map_neg, ← f.map_add]
    exact (hker _).mpr h
  refine abIso_of_bijective
    { toFun := fun a => g.toFun (Classical.choose (hf_surj a))
      map_add := fun a₁ a₂ => by
        rw [← g.map_add]
        apply hwell
        rw [f.map_add, Classical.choose_spec (hf_surj (A.add a₁ a₂)),
            Classical.choose_spec (hf_surj a₁), Classical.choose_spec (hf_surj a₂)] }
    (fun a₁ a₂ h => by
      have hf := hwell' _ _ h
      rw [Classical.choose_spec (hf_surj a₁), Classical.choose_spec (hf_surj a₂)] at hf
      exact hf)
    (fun b => by
      rcases hg_surj b with ⟨q, hq⟩
      refine ⟨f.toFun q, ?_⟩
      exact (hwell _ _ (Classical.choose_spec (hf_surj (f.toFun q)))).trans hq)

private lemma altSign_add (A : AbGroup) (k : Nat) (a b : A.carrier) :
    altSign A k (A.add a b) = A.add (altSign A k a) (altSign A k b) := by
  dsimp only [altSign]; split
  · rfl
  · exact ab_neg_add A a b

private lemma altSign_neg (A : AbGroup) (k : Nat) (a : A.carrier) :
    altSign A k (A.neg a) = A.neg (altSign A k a) := by
  dsimp only [altSign]; split <;> rfl

private lemma altSign_succ (A : AbGroup) (k : Nat) (a : A.carrier) :
    altSign A (k + 1) a = A.neg (altSign A k a) := by
  dsimp only [altSign]
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    simp only [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [if_neg h, if_pos h1, ab_neg_neg]

private lemma altSign_map {A B : AbGroup} (f : AbHom A B) (k : Nat) (a : A.carrier) :
    f.toFun (altSign A k a) = altSign B k (f.toFun a) := by
  dsimp only [altSign]; split
  · rfl
  · exact abHom_map_neg f a

private lemma altSum_zero (A : AbGroup) (m : Nat) :
    altSum A m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show A.add (altSum A k (fun _ => A.zero)) (altSign A k A.zero) = A.zero
    rw [ih, A.zero_add]
    dsimp only [altSign]; split
    · rfl
    · exact ab_neg_zero A

private lemma altSum_congr (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier)
    (h : ∀ i, f i = g i) : altSum A m f = altSum A m g := by
  have : f = g := funext h
  rw [this]

private lemma altSum_add (A : AbGroup) (m : Nat) (f g : Fin m → A.carrier) :
    altSum A m (fun i => A.add (f i) (g i)) = A.add (altSum A m f) (altSum A m g) := by
  induction m with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
    show A.add (altSum A k (fun j => A.add (f ⟨j.val, by omega⟩) (g ⟨j.val, by omega⟩)))
               (altSign A k (A.add (f ⟨k, by omega⟩) (g ⟨k, by omega⟩))) =
         A.add (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
               (A.add (altSum A k (fun j => g ⟨j.val, by omega⟩)) (altSign A k (g ⟨k, by omega⟩)))
    rw [ih, altSign_add, ab_add4]

private lemma altSum_neg (A : AbGroup) (m : Nat) (f : Fin m → A.carrier) :
    altSum A m (fun i => A.neg (f i)) = A.neg (altSum A m f) := by
  induction m with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
    show A.add (altSum A k (fun j => A.neg (f ⟨j.val, by omega⟩)))
               (altSign A k (A.neg (f ⟨k, by omega⟩))) =
         A.neg (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩)))
    rw [ih, altSign_neg, ab_neg_add]

private lemma altSum_altSign (A : AbGroup) (m k : Nat) (f : Fin m → A.carrier) :
    altSum A m (fun i => altSign A k (f i)) = altSign A k (altSum A m f) := by
  dsimp only [altSign]; split
  · rfl
  · exact altSum_neg A m f

private lemma altSum_map {A B : AbGroup} (φ : AbHom A B) (m : Nat) (f : Fin m → A.carrier) :
    φ.toFun (altSum A m f) = altSum B m (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact abHom_map_zero φ
  | succ k ih =>
    show φ.toFun (A.add (altSum A k (fun j => f ⟨j.val, by omega⟩)) (altSign A k (f ⟨k, by omega⟩))) =
         B.add (altSum B k (fun j => φ.toFun (f ⟨j.val, by omega⟩))) (altSign B k (φ.toFun (f ⟨k, by omega⟩)))
    rw [φ.map_add, ih, altSign_map]

private lemma double_altSum_cancel (A : AbGroup) :
    ∀ (m : Nat) (M : Fin (m + 1) → Fin m → A.carrier),
      (∀ (a b : Nat) (ha : a < m) (hb : b < m), a ≤ b →
        M ⟨b + 1, by omega⟩ ⟨a, ha⟩ = M ⟨a, by omega⟩ ⟨b, hb⟩) →
      altSum A (m + 1) (fun j => altSum A m (fun i => M j i)) = A.zero := by
  intro m
  induction m with
  | zero =>
    intro M _
    show A.add A.zero (altSign A 0 A.zero) = A.zero
    simp only [altSign, Nat.zero_mod, ↓reduceIte, A.zero_add]
  | succ m ih =>
    intro M hM
    -- Unfold outer altSum at m + 2 = (m + 1) + 1
    show A.add
      (altSum A (m + 1) (fun j =>
        A.add (altSum A m (fun i => M ⟨j.val, by omega⟩ ⟨i.val, by omega⟩))
              (altSign A m (M ⟨j.val, by omega⟩ ⟨m, by omega⟩))))
      (altSign A (m + 1) (altSum A (m + 1) (fun i => M ⟨m + 1, by omega⟩ i))) = A.zero
    rw [altSum_add]
    have htop : altSum A (m + 1) (fun j => altSum A m (fun i => M ⟨j.val, by omega⟩ ⟨i.val, by omega⟩)) = A.zero :=
      ih (fun j i => M ⟨j.val, by omega⟩ ⟨i.val, by omega⟩)
        (fun a b ha hb hab => hM a b (by omega) (by omega) hab)
    rw [htop, A.zero_add, altSum_altSign, altSign_succ]
    have hcol : altSum A (m + 1) (fun j => M ⟨j.val, by omega⟩ ⟨m, by omega⟩) =
        altSum A (m + 1) (fun i => M ⟨m + 1, by omega⟩ i) := by
      apply altSum_congr
      intro j
      exact (hM j.val m j.isLt (by omega) (by omega)).symm
    rw [hcol, ab_add_right_neg]

/-! ### 2. `cechDiff` properties and Conjunct 1 -/

private lemma cechDiff_zero {n : Nat} (F : CoverSheaf n) (p : Nat) :
    cechDiff F p (cechCochain F p).zero = (cechCochain F (p + 1)).zero := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun (F.sec (faceSimplex k σ)).zero) = (F.sec σ).zero
  rw [altSum_congr (F.sec σ) (p + 2) _ (fun _ => (F.sec σ).zero) (fun k => abHom_map_zero (F.resFace k σ)),
      altSum_zero]

private lemma cechDiff_add {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c₁ c₂ : (cechCochain F p).carrier) :
    cechDiff F p ((cechCochain F p).add c₁ c₂) =
      (cechCochain F (p + 1)).add (cechDiff F p c₁) (cechDiff F p c₂) := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).add (c₁ _) (c₂ _))) = _
  rw [altSum_congr (F.sec σ) (p + 2) _
    (fun k => (F.sec σ).add ((F.resFace k σ).toFun (c₁ _)) ((F.resFace k σ).toFun (c₂ _)))
    (fun k => (F.resFace k σ).map_add _ _), altSum_add]
  rfl

private lemma cechDiff_neg {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c : (cechCochain F p).carrier) :
    cechDiff F p ((cechCochain F p).neg c) = (cechCochain F (p + 1)).neg (cechDiff F p c) := by
  funext σ
  show altSum (F.sec σ) (p + 2) (fun k => (F.resFace k σ).toFun ((F.sec _).neg (c _))) = _
  rw [altSum_congr (F.sec σ) (p + 2) _
    (fun k => (F.sec σ).neg ((F.resFace k σ).toFun (c _)))
    (fun k => abHom_map_neg (F.resFace k σ) _), altSum_neg]
  rfl

private lemma cechDiff_comp_zero {n : Nat} (F : CoverSheaf n) (p : Nat)
    (c : (cechCochain F p).carrier) :
    cechDiff F (p + 1) (cechDiff F p c) = (cechCochain F (p + 2)).zero := by
  funext τ
  show altSum (F.sec τ) (p + 3)
    (fun j => (F.resFace j τ).toFun (altSum (F.sec (faceSimplex j τ)) (p + 2)
      (fun i => (F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))) =
    (F.sec τ).zero
  have h1 : (fun j => (F.resFace j τ).toFun (altSum (F.sec (faceSimplex j τ)) (p + 2)
      (fun i => (F.resFace i (faceSimplex j τ)).toFun (c (faceSimplex i (faceSimplex j τ)))))) =
    (fun j => altSum (F.sec τ) (p + 2)
      (fun i => (F.resFace j τ).toFun ((F.resFace i (faceSimplex j τ)).toFun
        (c (faceSimplex i (faceSimplex j τ)))))) :=
    funext fun j => altSum_map (F.resFace j τ) (p + 2) _
  rw [h1]
  apply double_altSum_cancel (F.sec τ) (p + 2)
    (fun j i => (F.resFace j τ).toFun ((F.resFace i (faceSimplex j τ)).toFun
      (c (faceSimplex i (faceSimplex j τ)))))
  intro a b ha hb hab
  have hff := F.res_face_face τ a b ha hb hab (c (faceSimplex ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ)))
  have hEq : faceSimplex ⟨a, by omega⟩ (faceSimplex ⟨b + 1, by omega⟩ τ) =
      faceSimplex ⟨b, by omega⟩ (faceSimplex ⟨a, by omega⟩ τ) := by
    apply Subtype.ext
    funext i
    dsimp only [faceSimplex]
    by_cases hia : i.val < a
    · have hib : i.val < b := by omega
      have hib1 : i.val < b + 1 := by omega
      simp only [dif_pos hia, dif_pos hib, dif_pos hib1]
    · by_cases hib : i.val < b
      · have h1 : i.val + 1 < b + 1 := by omega
        simp only [dif_neg hia, dif_pos hib, dif_pos h1]
      · have h1 : ¬ (i.val + 1 < b + 1) := by omega
        have h2 : ¬ (i.val + 1 < a) := by omega
        simp only [dif_neg hia, dif_neg hib, dif_neg h1, dif_neg h2]
  have hcast : ∀ {σ₁ σ₂ : StrictMonoFin n p} (h : σ₁ = σ₂), h ▸ c σ₁ = c σ₂ :=
    fun h => by subst h; rfl
  rw [hff, hcast hEq]

private lemma cechCocycle0_iff {n : Nat} (F : CoverSheaf n) (c : (cechCochain F 0).carrier) :
    cechDiff F 0 c = (cechCochain F 1).zero ↔
      ∀ σ : StrictMonoFin n 1,
        (F.resFace ⟨0, by decide⟩ σ).toFun (c (faceSimplex ⟨0, by decide⟩ σ)) =
        (F.resFace ⟨1, by decide⟩ σ).toFun (c (faceSimplex ⟨1, by decide⟩ σ)) := by
  constructor
  · intro h σ
    have hσ := congrFun h σ
    dsimp only [cechDiff, cechCochain, altSum, altSign] at hσ
    simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero, (F.sec σ).zero_add] at hσ
    exact (ab_sub_eq_zero_iff (F.sec σ) _ _).mp hσ
  · intro h
    funext σ
    dsimp only [cechDiff, cechCochain, altSum, altSign]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.one_mod, Nat.one_ne_zero, (F.sec σ).zero_add]
    exact (ab_sub_eq_zero_iff (F.sec σ) _ _).mpr (h σ)

private noncomputable def cechH0_iso_secGlobal {n : Nat} (F : CoverSheaf n) :
    AbIso (cechH F 0) F.secGlobal := by
  let inv : AbHom F.secGlobal (cechH F 0) :=
    { toFun := fun x => Quotient.mk (cechSetoid F 0)
        ⟨fun σ => (F.resGlobal σ).toFun x,
         (cechCocycle0_iff F _).mpr (fun σ => F.res_global_compat σ x)⟩
      map_add := fun x y => by
        apply congrArg (Quotient.mk (cechSetoid F 0))
        apply Subtype.ext; funext σ
        exact (F.resGlobal σ).map_add x y }
  refine abIso_symm (abIso_of_bijective inv ?_ ?_)
  · intro x y hxy
    have hrel : IsCechCoboundary F 0
        ((cechCochain F 0).add (fun σ => (F.resGlobal σ).toFun x)
          ((cechCochain F 0).neg (fun σ => (F.resGlobal σ).toFun y))) :=
      Quotient.exact hxy
    apply F.sheaf_sep
    intro σ
    have hσ := congrFun hrel σ
    exact (ab_sub_eq_zero_iff (F.sec σ) _ _).mp hσ
  · intro q
    induction q using Quotient.ind with
    | _ c =>
      rcases F.sheaf_glue c.1 ((cechCocycle0_iff F c.1).mp c.2) with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply congrArg (Quotient.mk (cechSetoid F 0))
      apply Subtype.ext; funext σ
      exact hx σ

/-! ### 3. Leray's Acyclic-Cover Theorem and Vanishing Above `n` (Conjunct 2) -/

private lemma coverSheafHom_diff {n : Nat} {F G : CoverSheaf n} (φ : CoverSheafHom F G)
    (p : Nat) (c : (cechCochain F p).carrier) :
    (fun σ => (φ.mapSec σ).toFun (cechDiff F p c σ)) =
      cechDiff G p (fun σ => (φ.mapSec σ).toFun (c σ)) := by
  funext σ
  show (φ.mapSec σ).toFun (altSum (F.sec σ) (p + 2)
    (fun k => (F.resFace k σ).toFun (c (faceSimplex k σ)))) =
    altSum (G.sec σ) (p + 2)
      (fun k => (G.resFace k σ).toFun ((φ.mapSec (faceSimplex k σ)).toFun (c (faceSimplex k σ))))
  rw [altSum_map]
  apply altSum_congr
  intro k
  exact (φ.commFace k σ _).symm

private lemma connecting_deg0 {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q)
    (hI1 : ∀ x : (cechH I 1).carrier, x = (cechH I 1).zero)
    (hexact : ∀ {p} (σ : StrictMonoFin n p),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z)) :
    ∃ dConn : AbHom Q.secGlobal (cechH F 1),
      (∀ q, dConn.toFun q = (cechH F 1).zero ↔ ∃ x, π.mapGlobal.toFun x = q) ∧
      (∀ z, ∃ q, dConn.toFun q = z) := by
  -- Lift c_Q = resGlobal q to c_I, take δ⁰ c_I, pull back along ι to a 1-cocycle c_F
  let lift0 : Q.secGlobal.carrier → (cechCochain I 0).carrier := fun q σ =>
    Classical.choose ((hexact σ).2.2 ((Q.resGlobal σ).toFun q))
  have hlift0 : ∀ q σ, (π.mapSec σ).toFun (lift0 q σ) = (Q.resGlobal σ).toFun q := fun q σ =>
    Classical.choose_spec ((hexact σ).2.2 ((Q.resGlobal σ).toFun q))
  have hdiff_in_im : ∀ q (σ : StrictMonoFin n 1),
      ∃ x, (ι.mapSec σ).toFun x = cechDiff I 0 (lift0 q) σ := by
    intro q σ
    apply ((hexact σ).2.1 _).mp
    have hcomm := congrFun (coverSheafHom_diff π 0 (lift0 q)) σ
    rw [hcomm]
    have hπ : (fun τ => (π.mapSec τ).toFun (lift0 q τ)) = (fun τ => (Q.resGlobal τ).toFun q) :=
      funext (hlift0 q)
    rw [hπ]
    exact congrFun ((cechCocycle0_iff Q _).mpr (fun τ => Q.res_global_compat τ q)) σ
  let pull1 : Q.secGlobal.carrier → CechCocycle F 1 := fun q =>
    ⟨fun σ => Classical.choose (hdiff_in_im q σ), by
      funext τ
      apply (hexact τ).1
      dsimp only [cechCochain]
      rw [abHom_map_zero]
      have hcomm := congrFun (coverSheafHom_diff ι 1 (fun σ => Classical.choose (hdiff_in_im q σ))) τ
      rw [hcomm]
      have hι : (fun σ => (ι.mapSec σ).toFun (Classical.choose (hdiff_in_im q σ))) =
          cechDiff I 0 (lift0 q) := funext (fun σ => Classical.choose_spec (hdiff_in_im q σ))
      rw [hι]
      exact congrFun (cechDiff_comp_zero I 0 (lift0 q)) τ⟩
  let dConn : AbHom Q.secGlobal (cechH F 1) :=
    { toFun := fun q => Quotient.mk (cechSetoid F 1) (pull1 q)
      map_add := fun q₁ q₂ => by
        apply Quotient.sound
        -- lift0 (q₁ + q₂) - (lift0 q₁ + lift0 q₂) is in ker π, hence = ι b
        have hker : ∀ σ : StrictMonoFin n 0,
            ∃ b, (ι.mapSec σ).toFun b =
              (I.sec σ).add (lift0 (Q.secGlobal.add q₁ q₂) σ)
                ((I.sec σ).neg ((I.sec σ).add (lift0 q₁ σ) (lift0 q₂ σ))) := by
          intro σ
          apply ((hexact σ).2.1 _).mp
          rw [(π.mapSec σ).map_add, abHom_map_neg, (π.mapSec σ).map_add,
              hlift0, hlift0, hlift0, (Q.resGlobal σ).map_add, ab_add_right_neg]
        refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
        funext σ
        apply (hexact σ).1
        have hcomm := congrFun (coverSheafHom_diff ι 0 (fun τ => Classical.choose (hker τ))) σ
        rw [hcomm]
        have hb : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
            (cechCochain I 0).add (lift0 (Q.secGlobal.add q₁ q₂))
              ((cechCochain I 0).neg ((cechCochain I 0).add (lift0 q₁) (lift0 q₂))) :=
          funext (fun τ => Classical.choose_spec (hker τ))
        rw [hb, cechDiff_add, cechDiff_neg, cechDiff_add]
        show _ = (ι.mapSec σ).toFun ((F.sec σ).add ((pull1 (Q.secGlobal.add q₁ q₂)).1 σ)
          ((F.sec σ).neg ((F.sec σ).add ((pull1 q₁).1 σ) ((pull1 q₂).1 σ))))
        rw [(ι.mapSec σ).map_add, abHom_map_neg, (ι.mapSec σ).map_add,
            Classical.choose_spec (hdiff_in_im (Q.secGlobal.add q₁ q₂) σ),
            Classical.choose_spec (hdiff_in_im q₁ σ),
            Classical.choose_spec (hdiff_in_im q₂ σ)]
        rfl }
  refine ⟨dConn, ?_, ?_⟩
  · intro q
    constructor
    · intro h0
      have hrel : IsCechCoboundary F 1
          ((cechCochain F 1).add (pull1 q).1 ((cechCochain F 1).neg (cechCochain F 1).zero)) :=
        Quotient.exact h0
      rcases hrel with ⟨b, hb⟩
      let cI : (cechCochain I 0).carrier :=
        (cechCochain I 0).add (lift0 q) ((cechCochain I 0).neg (fun σ => (ι.mapSec σ).toFun (b σ)))
      have hcI : cechDiff I 0 cI = (cechCochain I 1).zero := by
        dsimp only [cI]
        rw [cechDiff_add, cechDiff_neg I 0 (fun σ => (ι.mapSec σ).toFun (b σ))]
        funext σ
        dsimp only [cechCochain]
        rw [← congrFun (coverSheafHom_diff ι 0 b) σ]
        have hbσ : cechDiff F 0 b σ = (pull1 q).1 σ := by
          have := congrFun hb σ
          dsimp only [cechCochain] at this
          rw [ab_neg_zero, ab_add_zero] at this
          exact this
        rw [hbσ, Classical.choose_spec (hdiff_in_im q σ), ab_add_right_neg]
      rcases I.sheaf_glue cI ((cechCocycle0_iff I cI).mp hcI) with ⟨x, hx⟩
      refine ⟨x, Q.sheaf_sep _ _ (fun σ => ?_)⟩
      rw [π.commGlobal σ x, hx σ]
      dsimp only [cI, cechCochain]
      rw [(π.mapSec σ).map_add, abHom_map_neg, hlift0]
      have hπi : (π.mapSec σ).toFun ((ι.mapSec σ).toFun (b σ)) = (Q.sec σ).zero :=
        ((hexact σ).2.1 _).mpr ⟨b σ, rfl⟩
      rw [hπi, ab_neg_zero, ab_add_zero]
    · rintro ⟨x, rfl⟩
      apply Quotient.sound
      have hker : ∀ σ : StrictMonoFin n 0,
          ∃ b, (ι.mapSec σ).toFun b =
            (I.sec σ).add (lift0 (π.mapGlobal.toFun x) σ) ((I.sec σ).neg ((I.resGlobal σ).toFun x)) := by
        intro σ
        apply ((hexact σ).2.1 _).mp
        rw [(π.mapSec σ).map_add, abHom_map_neg, hlift0, ← π.commGlobal σ x, ab_add_right_neg]
      refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
      funext σ
      apply (hexact σ).1
      have hcomm := congrFun (coverSheafHom_diff ι 0 (fun τ => Classical.choose (hker τ))) σ
      rw [hcomm]
      have hb : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
          (cechCochain I 0).add (lift0 (π.mapGlobal.toFun x))
            ((cechCochain I 0).neg (fun τ => (I.resGlobal τ).toFun x)) :=
        funext (fun τ => Classical.choose_spec (hker τ))
      rw [hb, cechDiff_add, cechDiff_neg I 0 (fun τ => (I.resGlobal τ).toFun x)]
      have hx0 : cechDiff I 0 (fun τ => (I.resGlobal τ).toFun x) = (cechCochain I 1).zero :=
        (cechCocycle0_iff I _).mpr (fun τ => I.res_global_compat τ x)
      rw [hx0]
      dsimp only [cechCochain]
      rw [ab_neg_zero, ab_add_zero, ab_neg_zero, ab_add_zero,
          Classical.choose_spec (hdiff_in_im (π.mapGlobal.toFun x) σ)]
  · intro z
    induction z using Quotient.ind with
    | _ cF =>
      let cI1 : CechCocycle I 1 :=
        ⟨fun σ => (ι.mapSec σ).toFun (cF.1 σ), by
          rw [← coverSheafHom_diff ι 1 cF.1, cF.2]
          funext τ; exact abHom_map_zero (ι.mapSec τ)⟩
      have hI1z : Quotient.mk (cechSetoid I 1) cI1 = (cechH I 1).zero := hI1 _
      have hrel : IsCechCoboundary I 1
          ((cechCochain I 1).add cI1.1 ((cechCochain I 1).neg (cechCochain I 1).zero)) :=
        Quotient.exact hI1z
      rcases hrel with ⟨cI0, hcI0⟩
      have hcI0' : cechDiff I 0 cI0 = cI1.1 := by
        funext σ
        have := congrFun hcI0 σ
        dsimp only [cechCochain] at this
        rw [ab_neg_zero, ab_add_zero] at this
        exact this
      have hcQ0 : cechDiff Q 0 (fun σ => (π.mapSec σ).toFun (cI0 σ)) = (cechCochain Q 1).zero := by
        rw [← coverSheafHom_diff π 0 cI0, hcI0']
        funext σ
        exact ((hexact σ).2.1 _).mpr ⟨cF.1 σ, rfl⟩
      rcases Q.sheaf_glue (fun σ => (π.mapSec σ).toFun (cI0 σ)) ((cechCocycle0_iff Q _).mp hcQ0) with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply Quotient.sound
      have hker : ∀ σ : StrictMonoFin n 0,
          ∃ b, (ι.mapSec σ).toFun b = (I.sec σ).add (lift0 q σ) ((I.sec σ).neg (cI0 σ)) := by
        intro σ
        apply ((hexact σ).2.1 _).mp
        rw [(π.mapSec σ).map_add, abHom_map_neg, hlift0, hq σ, ab_add_right_neg]
      refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
      funext σ
      apply (hexact σ).1
      have hcomm := congrFun (coverSheafHom_diff ι 0 (fun τ => Classical.choose (hker τ))) σ
      rw [hcomm]
      have hb : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
          (cechCochain I 0).add (lift0 q) ((cechCochain I 0).neg cI0) :=
        funext (fun τ => Classical.choose_spec (hker τ))
      rw [hb, cechDiff_add, cechDiff_neg, hcI0']
      dsimp only [cechCochain, cI1]
      rw [(ι.mapSec σ).map_add, abHom_map_neg, Classical.choose_spec (hdiff_in_im q σ)]

private noncomputable def connecting_iso_succ {n : Nat} {F I Q : CoverSheaf n}
    (ι : CoverSheafHom F I) (π : CoverSheafHom I Q) (p : Nat)
    (hIp1 : ∀ x : (cechH I (p + 1)).carrier, x = (cechH I (p + 1)).zero)
    (hIp2 : ∀ x : (cechH I (p + 2)).carrier, x = (cechH I (p + 2)).zero)
    (hexact : ∀ {q} (σ : StrictMonoFin n q),
      (∀ x y, (ι.mapSec σ).toFun x = (ι.mapSec σ).toFun y → x = y) ∧
      (∀ y, (π.mapSec σ).toFun y = (Q.sec σ).zero ↔ ∃ x, (ι.mapSec σ).toFun x = y) ∧
      (∀ z, ∃ y, (π.mapSec σ).toFun y = z)) :
    AbIso (cechH Q (p + 1)) (cechH F (p + 2)) := by
  let lift : CechCocycle Q (p + 1) → (cechCochain I (p + 1)).carrier := fun cQ σ =>
    Classical.choose ((hexact σ).2.2 (cQ.1 σ))
  have hlift : ∀ cQ σ, (π.mapSec σ).toFun (lift cQ σ) = cQ.1 σ := fun cQ σ =>
    Classical.choose_spec ((hexact σ).2.2 (cQ.1 σ))
  have hdiff_in_im : ∀ cQ (σ : StrictMonoFin n (p + 2)),
      ∃ x, (ι.mapSec σ).toFun x = cechDiff I (p + 1) (lift cQ) σ := by
    intro cQ σ
    apply ((hexact σ).2.1 _).mp
    have hcomm := congrFun (coverSheafHom_diff π (p + 1) (lift cQ)) σ
    rw [hcomm]
    have hπ : (fun τ => (π.mapSec τ).toFun (lift cQ τ)) = cQ.1 := funext (hlift cQ)
    rw [hπ]
    exact congrFun cQ.2 σ
  let pull : CechCocycle Q (p + 1) → CechCocycle F (p + 2) := fun cQ =>
    ⟨fun σ => Classical.choose (hdiff_in_im cQ σ), by
      funext τ
      apply (hexact τ).1
      dsimp only [cechCochain]
      rw [abHom_map_zero]
      have hcomm := congrFun (coverSheafHom_diff ι (p + 2) (fun σ => Classical.choose (hdiff_in_im cQ σ))) τ
      rw [hcomm]
      have hι : (fun σ => (ι.mapSec σ).toFun (Classical.choose (hdiff_in_im cQ σ))) =
          cechDiff I (p + 1) (lift cQ) := funext (fun σ => Classical.choose_spec (hdiff_in_im cQ σ))
      rw [hι]
      exact congrFun (cechDiff_comp_zero I (p + 1) (lift cQ)) τ⟩
  have hwell : ∀ c₁ c₂ : CechCocycle Q (p + 1),
      (cechSetoid Q (p + 1)).r c₁ c₂ →
      (cechSetoid F (p + 2)).r (pull c₁) (pull c₂) := by
    intro c₁ c₂ ⟨bQ, hbQ⟩
    let bI : (cechCochain I p).carrier := fun σ => Classical.choose ((hexact σ).2.2 (bQ σ))
    have hbI : ∀ σ, (π.mapSec σ).toFun (bI σ) = bQ σ := fun σ =>
      Classical.choose_spec ((hexact σ).2.2 (bQ σ))
    have hker : ∀ σ : StrictMonoFin n (p + 1),
        ∃ x, (ι.mapSec σ).toFun x =
          (I.sec σ).add ((I.sec σ).add (lift c₁ σ) ((I.sec σ).neg (lift c₂ σ)))
            ((I.sec σ).neg (cechDiff I p bI σ)) := by
      intro σ
      apply ((hexact σ).2.1 _).mp
      rw [(π.mapSec σ).map_add, (π.mapSec σ).map_add, abHom_map_neg, abHom_map_neg,
          hlift c₁ σ, hlift c₂ σ]
      have hcomm := congrFun (coverSheafHom_diff π p bI) σ
      rw [hcomm]
      have hπ : (fun τ => (π.mapSec τ).toFun (bI τ)) = bQ := funext hbI
      rw [hπ, congrFun hbQ σ]
      exact ab_add_right_neg (Q.sec σ) _
    refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
    funext σ
    apply (hexact σ).1
    have hcomm := congrFun (coverSheafHom_diff ι (p + 1) (fun τ => Classical.choose (hker τ))) σ
    rw [hcomm]
    have hx : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
        (cechCochain I (p + 1)).add
          ((cechCochain I (p + 1)).add (lift c₁) ((cechCochain I (p + 1)).neg (lift c₂)))
          ((cechCochain I (p + 1)).neg (cechDiff I p bI)) :=
      funext (fun τ => Classical.choose_spec (hker τ))
    rw [hx, cechDiff_add, cechDiff_add, cechDiff_neg, cechDiff_neg, cechDiff_comp_zero]
    dsimp only [cechCochain]
    rw [ab_neg_zero, ab_add_zero, (ι.mapSec σ).map_add, abHom_map_neg,
        Classical.choose_spec (hdiff_in_im c₁ σ), Classical.choose_spec (hdiff_in_im c₂ σ)]
  let dConn : AbHom (cechH Q (p + 1)) (cechH F (p + 2)) :=
    { toFun := Quotient.lift (fun cQ => Quotient.mk (cechSetoid F (p + 2)) (pull cQ))
        (fun _ _ h => Quotient.sound (hwell _ _ h))
      map_add := fun x y => Quotient.inductionOn₂ x y fun c₁ c₂ => by
        apply Quotient.sound
        let cSum : CechCocycle Q (p + 1) :=
          ⟨(cechCochain Q (p + 1)).add c₁.1 c₂.1, by
            rw [cechDiff_add, c₁.2, c₂.2, (cechCochain Q (p + 2)).zero_add]⟩
        have hker : ∀ σ : StrictMonoFin n (p + 1),
            ∃ b, (ι.mapSec σ).toFun b =
              (I.sec σ).add (lift cSum σ)
                ((I.sec σ).neg ((I.sec σ).add (lift c₁ σ) (lift c₂ σ))) := by
          intro σ
          apply ((hexact σ).2.1 _).mp
          rw [(π.mapSec σ).map_add, abHom_map_neg, (π.mapSec σ).map_add,
              hlift cSum σ, hlift c₁ σ, hlift c₂ σ]
          exact ab_add_right_neg (Q.sec σ) _
        refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
        funext σ
        apply (hexact σ).1
        have hcomm := congrFun (coverSheafHom_diff ι (p + 1) (fun τ => Classical.choose (hker τ))) σ
        rw [hcomm]
        have hb : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
            (cechCochain I (p + 1)).add (lift cSum)
              ((cechCochain I (p + 1)).neg ((cechCochain I (p + 1)).add (lift c₁) (lift c₂))) :=
          funext (fun τ => Classical.choose_spec (hker τ))
        rw [hb, cechDiff_add, cechDiff_neg, cechDiff_add]
        show (I.sec σ).add (cechDiff I (p + 1) (lift cSum) σ)
            ((I.sec σ).neg ((I.sec σ).add (cechDiff I (p + 1) (lift c₁) σ) (cechDiff I (p + 1) (lift c₂) σ))) =
          (ι.mapSec σ).toFun ((F.sec σ).add ((pull cSum).1 σ)
            ((F.sec σ).neg ((F.sec σ).add ((pull c₁).1 σ) ((pull c₂).1 σ))))
        rw [(ι.mapSec σ).map_add, abHom_map_neg, (ι.mapSec σ).map_add]
        dsimp only [pull]
        rw [Classical.choose_spec (hdiff_in_im cSum σ),
            Classical.choose_spec (hdiff_in_im c₁ σ),
            Classical.choose_spec (hdiff_in_im c₂ σ)] }
  refine abIso_of_bijective dConn ?_ ?_
  · intro x y hxy
    induction x using Quotient.ind with
    | _ c₁ =>
      induction y using Quotient.ind with
      | _ c₂ =>
        have hrel : IsCechCoboundary F (p + 2)
            ((cechCochain F (p + 2)).add (pull c₁).1 ((cechCochain F (p + 2)).neg (pull c₂).1)) :=
          Quotient.exact hxy
        rcases hrel with ⟨bF, hbF⟩
        let zI : (cechCochain I (p + 1)).carrier :=
          (cechCochain I (p + 1)).add
            ((cechCochain I (p + 1)).add (lift c₁) ((cechCochain I (p + 1)).neg (lift c₂)))
            ((cechCochain I (p + 1)).neg (fun σ => (ι.mapSec σ).toFun (bF σ)))
        have hzI : cechDiff I (p + 1) zI = (cechCochain I (p + 2)).zero := by
          dsimp only [zI]
          rw [cechDiff_add, cechDiff_add, cechDiff_neg I (p + 1) (lift c₂),
              cechDiff_neg I (p + 1) (fun σ => (ι.mapSec σ).toFun (bF σ))]
          funext σ
          dsimp only [cechCochain]
          rw [← congrFun (coverSheafHom_diff ι (p + 1) bF) σ]
          rw [congrFun hbF σ]
          dsimp only [cechCochain]
          rw [(ι.mapSec σ).map_add, abHom_map_neg,
              Classical.choose_spec (hdiff_in_im c₁ σ),
              Classical.choose_spec (hdiff_in_im c₂ σ), ab_add_right_neg]
        have hI0 : Quotient.mk (cechSetoid I (p + 1)) ⟨zI, hzI⟩ = (cechH I (p + 1)).zero := hIp1 _
        have hrelI : IsCechCoboundary I (p + 1)
            ((cechCochain I (p + 1)).add zI ((cechCochain I (p + 1)).neg (cechCochain I (p + 1)).zero)) :=
          Quotient.exact hI0
        rcases hrelI with ⟨bI, hbI⟩
        apply Quotient.sound
        refine ⟨fun σ => (π.mapSec σ).toFun (bI σ), ?_⟩
        rw [← coverSheafHom_diff π p bI]
        funext σ
        have hbIσ := congrFun hbI σ
        dsimp only [cechCochain] at hbIσ
        rw [ab_neg_zero, ab_add_zero] at hbIσ
        rw [hbIσ]
        dsimp only [zI, cechCochain]
        rw [(π.mapSec σ).map_add, (π.mapSec σ).map_add, abHom_map_neg, abHom_map_neg,
            hlift c₁ σ, hlift c₂ σ]
        have hπi : (π.mapSec σ).toFun ((ι.mapSec σ).toFun (bF σ)) = (Q.sec σ).zero :=
          ((hexact σ).2.1 _).mpr ⟨bF σ, rfl⟩
        rw [hπi, ab_neg_zero, ab_add_zero]
  · intro z
    induction z using Quotient.ind with
    | _ cF =>
      let cI : CechCocycle I (p + 2) :=
        ⟨fun σ => (ι.mapSec σ).toFun (cF.1 σ), by
          rw [← coverSheafHom_diff ι (p + 2) cF.1, cF.2]
          funext τ; exact abHom_map_zero (ι.mapSec τ)⟩
      have hI0 : Quotient.mk (cechSetoid I (p + 2)) cI = (cechH I (p + 2)).zero := hIp2 _
      have hrel : IsCechCoboundary I (p + 2)
          ((cechCochain I (p + 2)).add cI.1 ((cechCochain I (p + 2)).neg (cechCochain I (p + 2)).zero)) :=
        Quotient.exact hI0
      rcases hrel with ⟨bI, hbI⟩
      have hbI' : cechDiff I (p + 1) bI = cI.1 := by
        funext σ
        have := congrFun hbI σ
        dsimp only [cechCochain] at this
        rw [ab_neg_zero, ab_add_zero] at this
        exact this
      let cQ : CechCocycle Q (p + 1) :=
        ⟨fun σ => (π.mapSec σ).toFun (bI σ), by
          rw [← coverSheafHom_diff π (p + 1) bI, hbI']
          funext σ
          exact ((hexact σ).2.1 _).mpr ⟨cF.1 σ, rfl⟩⟩
      refine ⟨Quotient.mk (cechSetoid Q (p + 1)) cQ, ?_⟩
      apply Quotient.sound
      have hker : ∀ σ : StrictMonoFin n (p + 1),
          ∃ b, (ι.mapSec σ).toFun b = (I.sec σ).add (lift cQ σ) ((I.sec σ).neg (bI σ)) := by
        intro σ
        apply ((hexact σ).2.1 _).mp
        rw [(π.mapSec σ).map_add, abHom_map_neg, hlift cQ σ]
        exact ab_add_right_neg (Q.sec σ) _
      refine ⟨fun σ => Classical.choose (hker σ), ?_⟩
      funext σ
      apply (hexact σ).1
      have hcomm := congrFun (coverSheafHom_diff ι (p + 1) (fun τ => Classical.choose (hker τ))) σ
      rw [hcomm]
      have hb : (fun τ => (ι.mapSec τ).toFun (Classical.choose (hker τ))) =
          (cechCochain I (p + 1)).add (lift cQ) ((cechCochain I (p + 1)).neg bI) :=
        funext (fun τ => Classical.choose_spec (hker τ))
      rw [hb, cechDiff_add, cechDiff_neg, hbI']
      dsimp only [cechCochain, cI]
      rw [(ι.mapSec σ).map_add, abHom_map_neg, Classical.choose_spec (hdiff_in_im cQ σ)]

private lemma leray_theorem (n : Nat) (T : CohomTheory n) :
    ∀ (p : Nat) (F : T.Obj), T.IsAcyclic F →
      Nonempty (AbIso (cechH (T.toSheaf F) p) (T.H p F)) := by
  intro p
  induction p with
  | zero =>
    intro F _
    exact ⟨abIso_trans (cechH0_iso_secGlobal (T.toSheaf F)) (abIso_symm (T.H0_iso F))⟩
  | succ p ih =>
    cases p with
    | zero =>
      intro F hF
      rcases T.efface F hF with ⟨I, Q, ι, π, _, hI, hexact, ⟨δ₀, hδ₀_ker, hδ₀_surj⟩, _⟩
      rcases connecting_deg0 ι π (hI 0) hexact with ⟨d0, hd0_ker, hd0_surj⟩
      exact ⟨abIso_of_same_ker_surj d0 δ₀ hd0_surj hδ₀_surj
        (fun q => (hd0_ker q).trans (hδ₀_ker q).symm)⟩
    | succ q =>
      intro F hF
      rcases T.efface F hF with ⟨I, Q, ι, π, hQ, hI, hexact, _, hshift⟩
      rcases ih Q hQ with ⟨eIH⟩
      rcases hshift q with ⟨eShift⟩
      let eConn := connecting_iso_succ ι π q (hI q) (hI (q + 1)) hexact
      exact ⟨abIso_trans (abIso_symm eConn) (abIso_trans eIH eShift)⟩

private lemma strictMonoFin_empty_of_gt {n p : Nat} (h : p > n) (σ : StrictMonoFin n p) : False := by
  have hge : ∀ k : Nat, (hk : k < p + 1) → k ≤ (σ.1 ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := σ.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
      omega
  have hp := hge p (by omega)
  have hlt := (σ.1 ⟨p, by omega⟩).isLt
  omega

private lemma vanishing_above_n (n : Nat) (T : CohomTheory n) (F : T.Obj) (hF : T.IsAcyclic F)
    (p : Nat) (hp : p > n) (x : (T.H p F).carrier) : x = (T.H p F).zero := by
  rcases leray_theorem n T p F hF with ⟨e⟩
  have htriv : ∀ y : (cechH (T.toSheaf F) p).carrier, y = (cechH (T.toSheaf F) p).zero := by
    intro y
    induction y using Quotient.ind with
    | _ c =>
      apply congrArg (Quotient.mk (cechSetoid (T.toSheaf F) p))
      apply Subtype.ext
      funext σ
      exact False.elim (strictMonoFin_empty_of_gt hp σ)
  rw [← e.right_inv x, htriv (e.invHom.toFun x), abHom_map_zero]

/-! ### 4. Explicit Čech Calculation on `ℙ¹ × 𝔸ᵐ` (Conjunct 4) -/

private lemma cr_add_zero (A : CommRing) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma cr_add_right_neg (A : CommRing) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma cr_neg_zero (A : CommRing) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [cr_add_zero] at h
  exact h

private lemma cr_neg_neg (A : CommRing) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (fun z => A.add z a) (A.add_left_neg (A.neg a))
  rw [A.add_assoc, A.add_left_neg, cr_add_zero, A.zero_add] at h
  exact h

private lemma cr_neg_inj (A : CommRing) {a b : A.carrier} (h : A.neg a = A.neg b) : a = b := by
  have := congrArg A.neg h
  rw [cr_neg_neg, cr_neg_neg] at this
  exact this

private lemma cr_sub_eq_zero (A : CommRing) {a b : A.carrier} (h : A.add a (A.neg b) = A.zero) :
    a = b := by
  have h1 := congrArg (fun z => A.add z b) h
  rw [A.add_assoc, A.add_left_neg, cr_add_zero, A.zero_add] at h1
  exact h1

private lemma cechP1_all (A : CommRing) :
    ((∀ f₁ g₁ f₂ g₂, cechDiffP1 A (-1) f₁ g₁ = cechDiffP1 A (-1) f₂ g₂ → f₁ = f₂ ∧ g₁ = g₂) ∧
     (∀ h : FinSuppInt A, ∃ f g, cechDiffP1 A (-1) f g = h)) ∧
    ((∀ h : FinSuppInt A, ∃ f g, cechDiffP1 A 0 f g = h) ∧
     (∃ (φ : A.carrier → { p : PolyNonneg A × PolyNonpos A //
          cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ })
        (ψ : { p : PolyNonneg A × PolyNonpos A //
          cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } → A.carrier),
        (∀ a, ψ (φ a) = a) ∧ (∀ x, φ (ψ x) = x))) ∧
    ((∀ f₁ g₁ f₂ g₂, cechDiffP1 A (-2) f₁ g₁ = cechDiffP1 A (-2) f₂ g₂ → f₁ = f₂ ∧ g₁ = g₂) ∧
     (∀ h : FinSuppInt A, (∃ f g, cechDiffP1 A (-2) f g = h) ↔ h.1 (-1) = A.zero)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- d = -1 injective
    intro f₁ g₁ f₂ g₂ heq
    have hk : ∀ k : Int, A.add (g₁.1.1 (k - -1)) (A.neg (f₁.1.1 k)) =
        A.add (g₂.1.1 (k - -1)) (A.neg (f₂.1.1 k)) := fun k => congrFun (congrArg Subtype.val heq) k
    constructor
    · apply Subtype.ext; apply Subtype.ext; funext k
      by_cases hlt : k < 0
      · rw [f₁.2 k hlt, f₂.2 k hlt]
      · have h1 := hk k
        rw [g₁.2 (k - -1) (by omega), g₂.2 (k - -1) (by omega), A.zero_add, A.zero_add] at h1
        exact cr_neg_inj A h1
    · apply Subtype.ext; apply Subtype.ext; funext k
      by_cases hgt : 0 < k
      · rw [g₁.2 k hgt, g₂.2 k hgt]
      · have h1 := hk (k - 1)
        have hsub : k - 1 - -1 = k := by omega
        rw [hsub, f₁.2 (k - 1) (by omega), f₂.2 (k - 1) (by omega),
            cr_neg_zero, cr_add_zero, cr_add_zero] at h1
        exact h1
  · -- d = -1 surjective
    intro h
    rcases h.2 with ⟨N, hN⟩
    let f : PolyNonneg A :=
      ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
        ⟨N, fun k hk => by dsimp only; split; exact rfl; rw [hN k hk, cr_neg_zero]⟩⟩,
       fun k hk => by simp only [if_pos hk]⟩
    let g : PolyNonpos A :=
      ⟨⟨fun k => if 0 < k then A.zero else h.1 (k - 1),
        ⟨N + 1, fun k hk => by dsimp only; split; exact rfl; exact hN (k - 1) (by omega)⟩⟩,
       fun k hk => by simp only [if_pos hk]⟩
    refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
    dsimp only [cechDiffP1, f, g]
    by_cases hlt : k < 0
    · have h1 : ¬ (0 < k - -1) := by omega
      have h2 : k - -1 - 1 = k := by omega
      simp only [if_pos hlt, if_neg h1, h2, cr_neg_zero, cr_add_zero]
    · have h1 : 0 < k - -1 := by omega
      simp only [if_neg hlt, if_pos h1, A.zero_add, cr_neg_neg]
  · -- d = 0 surjective
    intro h
    rcases h.2 with ⟨N, hN⟩
    let f : PolyNonneg A :=
      ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
        ⟨N, fun k hk => by dsimp only; split; exact rfl; rw [hN k hk, cr_neg_zero]⟩⟩,
       fun k hk => by simp only [if_pos hk]⟩
    let g : PolyNonpos A :=
      ⟨⟨fun k => if 0 ≤ k then A.zero else h.1 k,
        ⟨N, fun k hk => by dsimp only; split; exact rfl; exact hN k hk⟩⟩,
       fun k hk => by simp only [if_pos (show 0 ≤ k by omega)]⟩
    refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
    dsimp only [cechDiffP1, f, g]
    have hsub : k - 0 = k := by omega
    rw [hsub]
    by_cases hlt : k < 0
    · have h1 : ¬ (0 ≤ k) := by omega
      simp only [if_pos hlt, if_neg h1, cr_neg_zero, cr_add_zero]
    · have h1 : 0 ≤ k := by omega
      simp only [if_neg hlt, if_pos h1, A.zero_add, cr_neg_neg]
  · -- d = 0 kernel ≅ A
    let φ : A.carrier → { p : PolyNonneg A × PolyNonpos A //
        cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } := fun a =>
      ⟨(⟨⟨fun k => if k = 0 then a else A.zero,
          ⟨0, fun k hk => by simp only [if_neg (show k ≠ 0 by omega)]⟩⟩,
         fun k hk => by simp only [if_neg (show k ≠ 0 by omega)]⟩,
        ⟨⟨fun k => if k = 0 then a else A.zero,
          ⟨0, fun k hk => by simp only [if_neg (show k ≠ 0 by omega)]⟩⟩,
         fun k hk => by simp only [if_neg (show k ≠ 0 by omega)]⟩),
       Subtype.ext (funext fun k => by
         dsimp only [cechDiffP1]
         have hsub : k - 0 = k := by omega
         rw [hsub]
         split
         · exact cr_add_right_neg A a
         · rw [cr_neg_zero, A.zero_add])⟩
    let ψ : { p : PolyNonneg A × PolyNonpos A //
        cechDiffP1 A 0 p.1 p.2 = ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩ } → A.carrier :=
      fun x => x.1.1.1.1 0
    refine ⟨φ, ψ, fun a => by dsimp only [φ, ψ]; simp, fun x => ?_⟩
    rcases x with ⟨⟨f, g⟩, hx⟩
    have hk : ∀ k : Int, A.add (g.1.1 (k - 0)) (A.neg (f.1.1 k)) = A.zero :=
      fun k => congrFun (congrArg Subtype.val hx) k
    have hfg : ∀ k : Int, g.1.1 k = f.1.1 k := fun k => by
      have h1 := hk k
      have hsub : k - 0 = k := by omega
      rw [hsub] at h1
      exact cr_sub_eq_zero A h1
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; funext k
      dsimp only [φ, ψ]
      by_cases h0 : k = 0
      · subst h0; simp
      · simp only [if_neg h0]
        by_cases hlt : k < 0
        · exact (f.2 k hlt).symm
        · rw [← hfg k]
          exact (g.2 k (by omega)).symm
    · apply Subtype.ext; apply Subtype.ext; funext k
      dsimp only [φ, ψ]
      by_cases h0 : k = 0
      · subst h0; simp [hfg 0]
      · simp only [if_neg h0]
        by_cases hgt : 0 < k
        · exact (g.2 k hgt).symm
        · rw [hfg k]
          exact (f.2 k (by omega)).symm
  · -- d = -2 injective
    intro f₁ g₁ f₂ g₂ heq
    have hk : ∀ k : Int, A.add (g₁.1.1 (k - -2)) (A.neg (f₁.1.1 k)) =
        A.add (g₂.1.1 (k - -2)) (A.neg (f₂.1.1 k)) := fun k => congrFun (congrArg Subtype.val heq) k
    constructor
    · apply Subtype.ext; apply Subtype.ext; funext k
      by_cases hlt : k < 0
      · rw [f₁.2 k hlt, f₂.2 k hlt]
      · have h1 := hk k
        rw [g₁.2 (k - -2) (by omega), g₂.2 (k - -2) (by omega), A.zero_add, A.zero_add] at h1
        exact cr_neg_inj A h1
    · apply Subtype.ext; apply Subtype.ext; funext k
      by_cases hgt : 0 < k
      · rw [g₁.2 k hgt, g₂.2 k hgt]
      · have h1 := hk (k - 2)
        have hsub : k - 2 - -2 = k := by omega
        rw [hsub, f₁.2 (k - 2) (by omega), f₂.2 (k - 2) (by omega),
            cr_neg_zero, cr_add_zero, cr_add_zero] at h1
        exact h1
  · -- d = -2 image = {h | h(-1) = 0}
    intro h
    constructor
    · rintro ⟨f, g, hfg⟩
      have h1 := congrFun (congrArg Subtype.val hfg) (-1)
      dsimp only [cechDiffP1] at h1
      rw [← h1, f.2 (-1) (by omega), g.2 (-1 - -2) (by omega), cr_neg_zero, A.zero_add]
    · intro hm1
      rcases h.2 with ⟨N, hN⟩
      let f : PolyNonneg A :=
        ⟨⟨fun k => if k < 0 then A.zero else A.neg (h.1 k),
          ⟨N, fun k hk => by dsimp only; split; exact rfl; rw [hN k hk, cr_neg_zero]⟩⟩,
         fun k hk => by simp only [if_pos hk]⟩
      let g : PolyNonpos A :=
        ⟨⟨fun k => if 0 < k then A.zero else h.1 (k - 2),
          ⟨N + 2, fun k hk => by dsimp only; split; exact rfl; exact hN (k - 2) (by omega)⟩⟩,
         fun k hk => by simp only [if_pos hk]⟩
      refine ⟨f, g, Subtype.ext (funext fun k => ?_)⟩
      dsimp only [cechDiffP1, f, g]
      by_cases hge : 0 ≤ k
      · have h1 : ¬ (k < 0) := by omega
        have h2 : 0 < k - -2 := by omega
        simp only [if_neg h1, if_pos h2, A.zero_add, cr_neg_neg]
      · by_cases hm : k = -1
        · subst hm
          have h1 : (-1 : Int) < 0 := by omega
          have h2 : (0 : Int) < -1 - -2 := by omega
          simp only [if_pos h1, if_pos h2, cr_neg_zero, A.zero_add, hm1]
        · have h1 : k < 0 := by omega
          have h2 : ¬ (0 < k - -2) := by omega
          have h3 : k - -2 - 2 = k := by omega
          simp only [if_pos h1, if_neg h2, h3, cr_neg_zero, cr_add_zero]

end OMA_mo_476427

theorem OMA.solution : type_of% @OMA.S_mo_476427.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n F
    exact ⟨OMA_mo_476427.cechDiff_comp_zero F, ⟨OMA_mo_476427.cechH0_iso_secGlobal F⟩⟩
  · intro n T F hF
    exact ⟨fun p => OMA_mo_476427.leray_theorem n T p F hF,
           fun p hp x => OMA_mo_476427.vanishing_above_n n T F hF p hp x⟩
  · intro k n m V p hp
    rcases p.proj_nonzero with ⟨i, hi⟩
    exact ⟨i, hp, hi⟩
  · intro A
    exact OMA_mo_476427.cechP1_all A
