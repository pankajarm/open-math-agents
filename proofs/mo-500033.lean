import OMAStatements.S_mo_500033

namespace OMA.S_mo_500033

/-! ## Finite Sums in Preadditive Categories -/

private def homSum (D : PreaddCat) {X Y : D.Obj} : List (D.Hom X Y) → D.Hom X Y
  | [] => D.zero X Y
  | f :: fs => D.add f (homSum D fs)

private lemma add_zero_hom (D : PreaddCat) {X Y : D.Obj} (f : D.Hom X Y) :
    D.add f (D.zero X Y) = f := by
  rw [D.add_comm, D.zero_add]

private lemma comp_homSum (D : PreaddCat) {X Y Z : D.Obj} (g : D.Hom Y Z) :
    ∀ fs : List (D.Hom X Y), D.comp g (homSum D fs) = homSum D (fs.map (D.comp g))
  | [] => D.comp_zero g
  | f :: fs => by
    simp only [homSum, List.map_cons, D.comp_add, comp_homSum D g fs]

private lemma homSum_comp (D : PreaddCat) {X Y Z : D.Obj} (f : D.Hom X Y) :
    ∀ gs : List (D.Hom Y Z), D.comp (homSum D gs) f = homSum D (gs.map (fun g => D.comp g f))
  | [] => D.zero_comp f
  | g :: gs => by
    simp only [homSum, List.map_cons, D.add_comp, homSum_comp D f gs]

private lemma homSum_eq_zero (D : PreaddCat) {X Y : D.Obj} {α : Type} :
    ∀ (l : List α) (f : α → D.Hom X Y), (∀ a ∈ l, f a = D.zero X Y) →
      homSum D (l.map f) = D.zero X Y
  | [], _, _ => rfl
  | a :: as, f, h => by
    simp only [List.map_cons, homSum]
    rw [h a List.mem_cons_self, homSum_eq_zero D as f (fun b hb => h b (List.mem_cons_of_mem a hb)),
      D.zero_add]

private lemma homSum_single (D : PreaddCat) {X Y : D.Obj} {α : Type} :
    ∀ (l : List α) (f : α → D.Hom X Y) (j : α),
      l.Nodup → j ∈ l → (∀ a ∈ l, a ≠ j → f a = D.zero X Y) →
      homSum D (l.map f) = f j
  | [], _, _, _, hj, _ => False.elim (List.not_mem_nil hj)
  | a :: as, f, j, hnd, hj, hzero => by
    simp only [List.map_cons, homSum]
    rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, has_nd⟩
    rcases List.mem_cons.mp hj with rfl | hjas
    · rw [homSum_eq_zero D as f (fun b hb => hzero b (List.mem_cons_of_mem _ hb)
        (fun hba => ha_not_mem (hba ▸ hb))), add_zero_hom]
    · have haj : a ≠ j := fun h => ha_not_mem (h ▸ hjas)
      rw [hzero a List.mem_cons_self haj, D.zero_add]
      exact homSum_single D as f j has_nd hjas
        (fun b hb hbj => hzero b (List.mem_cons_of_mem a hb) hbj)

/-! ## Pillar 2: Norm Map Inverse -/

private def normInv (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
    D.Hom (P.prod l) (K.coprod l) :=
  homSum D ((List.finRange l.length).map fun i => D.comp (K.inj l i) (P.proj l i))

private lemma normMap_comp_normInv (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l : List D.Obj) :
    D.comp (normMap D K P l) (normInv D K P l) = D.id (P.prod l) := by
  apply P.lift_uniq
  intro j
  rw [D.comp_id, D.comp_assoc]
  dsimp only [normInv]
  rw [comp_homSum, List.map_map]
  have hterm : ∀ i : Fin l.length,
      D.comp (D.comp (P.proj l j) (normMap D K P l)) (D.comp (K.inj l i) (P.proj l i)) =
      D.comp (kronHom D l i j) (P.proj l i) := by
    intro i
    rw [D.comp_assoc]
    dsimp only [normMap]
    rw [P.proj_lift, K.desc_inj]
  have hmap : (List.finRange l.length).map
      ((D.comp (D.comp (P.proj l j) (normMap D K P l))) ∘ (fun i => D.comp (K.inj l i) (P.proj l i))) =
      (List.finRange l.length).map (fun i => D.comp (kronHom D l i j) (P.proj l i)) := by
    apply List.map_congr_left
    intro i _
    exact hterm i
  rw [hmap]
  rw [homSum_single D (List.finRange l.length) (fun i => D.comp (kronHom D l i j) (P.proj l i)) j
    (List.nodup_finRange _) (List.mem_finRange j)]
  · dsimp only [kronHom]
    rw [dif_pos rfl, D.id_comp]
  · intro i _ hij
    dsimp only [kronHom]
    rw [dif_neg hij, D.zero_comp]

private lemma normInv_comp_normMap (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l : List D.Obj) :
    D.comp (normInv D K P l) (normMap D K P l) = D.id (K.coprod l) := by
  apply K.desc_uniq
  intro i
  rw [D.id_comp, ← D.comp_assoc]
  dsimp only [normInv]
  rw [homSum_comp, List.map_map]
  have hterm : ∀ j : Fin l.length,
      D.comp (D.comp (K.inj l j) (P.proj l j)) (D.comp (normMap D K P l) (K.inj l i)) =
      D.comp (K.inj l j) (kronHom D l i j) := by
    intro j
    rw [← D.comp_assoc (K.inj l j), D.comp_assoc (P.proj l j)]
    dsimp only [normMap]
    rw [P.proj_lift, K.desc_inj]
  have hmap : (List.finRange l.length).map
      ((fun g => D.comp g (D.comp (normMap D K P l) (K.inj l i))) ∘ (fun j => D.comp (K.inj l j) (P.proj l j))) =
      (List.finRange l.length).map (fun j => D.comp (K.inj l j) (kronHom D l i j)) := by
    apply List.map_congr_left
    intro j _
    exact hterm j
  rw [hmap]
  rw [homSum_single D (List.finRange l.length) (fun j => D.comp (K.inj l j) (kronHom D l i j)) i
    (List.nodup_finRange _) (List.mem_finRange i)]
  · dsimp only [kronHom]
    rw [dif_pos rfl, D.comp_id]
  · intro j _ hji
    dsimp only [kronHom]
    rw [dif_neg (Ne.symm hji), D.comp_zero]

/-! ## Pillar 3: Naturality of `normMap` -/

private lemma normMap_natural (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l1 l2 : List D.Obj) (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1) =
      D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ) := by
  apply P.lift_uniq
  intro j
  apply K.desc_uniq
  intro i
  rw [D.comp_assoc (P.proj l2 j) (prodMap D P l1 l2 hlen φ)]
  dsimp only [prodMap]
  rw [P.proj_lift]
  rw [← D.comp_assoc (φ ⟨j.val, hlen.symm ▸ j.isLt⟩), ← D.comp_assoc (φ ⟨j.val, hlen.symm ▸ j.isLt⟩)]
  dsimp only [normMap]
  rw [P.proj_lift, K.desc_inj]
  rw [D.comp_assoc (P.proj l2 j) (P.lift l2 _ _), P.proj_lift]
  dsimp only [coprodMap]
  rw [← D.comp_assoc (K.desc l2 _ _), K.desc_inj, D.comp_assoc (K.desc l2 _ _) (K.inj l2 _), K.desc_inj]
  by_cases hval : i.val = j.val
  · have hi_eq : i = ⟨j.val, hlen.symm ▸ j.isLt⟩ := Fin.ext hval
    have hj_eq : (⟨i.val, hlen ▸ i.isLt⟩ : Fin l2.length) = j := Fin.ext hval
    subst hi_eq
    dsimp only [kronHom]
    rw [dif_pos rfl, dif_pos hj_eq]
    cases hj_eq
    rw [D.comp_id, D.id_comp]
  · have hi_ne : i ≠ ⟨j.val, hlen.symm ▸ j.isLt⟩ := fun h => hval (congrArg Fin.val h)
    have hj_ne : (⟨i.val, hlen ▸ i.isLt⟩ : Fin l2.length) ≠ j := fun h => hval (congrArg Fin.val h)
    dsimp only [kronHom]
    rw [dif_neg hi_ne, dif_neg hj_ne, D.comp_zero, D.zero_comp]

/-! ## Pillar 4: Concrete `(ℕ, +, 0)` Instance -/

private def natAddMon : FinFibCommMon Nat where
  decEq := inferInstance
  one := 0
  mul := Nat.add
  mul_assoc := Nat.add_assoc
  mul_comm := Nat.add_comm
  one_mul := Nat.zero_add
  fib := natAddFib
  nodup_fib := by
    intro n
    dsimp only [natAddFib]
    exact List.nodup_range.map (fun k => (k, n - k)) (fun a b hab h => hab (congrArg Prod.fst h))
  mem_fib := by
    intro n p
    dsimp only [natAddFib]
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      change k + (n - k) = n
      omega
    · intro h
      change p.1 + p.2 = n at h
      refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
      ext <;> dsimp <;> omega

end OMA.S_mo_500033

theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Pillar 1a: dayLan universal property
    intro M m D K F G H c
    refine ⟨fun u i => D.comp u (K.inj _ i), K.desc _ _, ?_, ?_⟩
    · intro u
      apply K.desc_uniq
      intro i
      exact K.desc_inj _ _ _ i
    · intro f
      funext i
      exact K.desc_inj _ _ f i
  · -- Pillar 1b: dayRan universal property
    intro M m D P F G H c
    refine ⟨fun u i => D.comp (P.proj _ i) u, P.lift _ _, ?_, ?_⟩
    · intro u
      apply P.lift_uniq
      intro i
      exact P.proj_lift _ _ _ i
    · intro f
      funext i
      exact P.proj_lift _ _ f i
  · -- Pillar 1c: FinProd D → FinCoprod (opPreaddCat D)
    intro D P
    refine ⟨{
      coprod := P.prod
      inj := P.proj
      desc := P.lift
      desc_inj := P.proj_lift
      desc_uniq := P.lift_uniq
    }, rfl⟩
  · -- Pillar 2: normMap isomorphism
    intro D K P l
    exact ⟨OMA.S_mo_500033.normInv D K P l,
      OMA.S_mo_500033.normMap_comp_normInv D K P l,
      OMA.S_mo_500033.normInv_comp_normMap D K P l⟩
  · -- Pillar 3a: naturality of normDay
    intro M m D K P F1 F2 G1 G2 α β c
    exact OMA.S_mo_500033.normMap_natural D.toPreaddCat K P _ _ _ _
  · -- Pillar 3b: braiding compatibility
    intro D K P l
    exact OMA.S_mo_500033.normMap_natural D.toPreaddCat K P _ _ _ _
  · -- Pillar 3c: unit norm iso
    intro M m D K P c
    exact ⟨OMA.S_mo_500033.normInv D.toPreaddCat K P _,
      OMA.S_mo_500033.normMap_comp_normInv D.toPreaddCat K P _,
      OMA.S_mo_500033.normInv_comp_normMap D.toPreaddCat K P _⟩
  · -- Pillar 3d: associator coherence
    intro D K P l
    exact OMA.S_mo_500033.normMap_natural D.toPreaddCat K P _ _ _ _
  · -- Pillar 4: (ℕ, +, 0) instance
    exact ⟨OMA.S_mo_500033.natAddMon, rfl, rfl, rfl⟩
