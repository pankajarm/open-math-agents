import OMAStatements.S_mo_468423_c2

/-!
# Proof of `mo-468423-c2` (The involutive structure on a division ring — complete edition)

Credit: @pankajarm; reusing the transport-uniqueness proof of @DanielZagaynov (PR 203211) for the
first conjunct.
-/

open OMA.S_mo_468423_c2

section Helpers

private lemma part1 : ∀ (F G : Type) [DivisionRing F] [DivisionRing G] (e : F ≃ G),
    (∀ x y, e (x * y) = e x * e y) → (∀ x, e (1 - x) = 1 - e x) →
    ∀ x y, e (x + y) = e x + e y := by
  intro F G _ _ e hm hi
  have h0 : e 0 = 0 := by
    obtain ⟨z, hz⟩ := e.surjective 0
    have := hm 0 z
    rw [zero_mul, hz, mul_zero] at this
    exact this
  have h1 : e 1 = 1 := by simpa [h0] using hi 0
  have hinv : ∀ x : F, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    have h : e x * e x⁻¹ = 1 := by rw [← hm, mul_inv_cancel₀ hx, h1]
    exact eq_inv_of_mul_eq_one_right h
  have hex : ∀ x : F, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    apply hx
    apply e.injective
    rw [h, h0]
  have hsub : ∀ x y : F, x ≠ 0 → e (x - y) = e x - e y := by
    intro x y hx
    have hxy : x - y = x * (1 - x⁻¹ * y) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
    rw [hxy, hm, hi, hm, hinv x hx, mul_sub, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (hex x hx), one_mul]
  have hneg1 : e (-1) = -1 := by
    obtain ⟨z, hz⟩ := e.surjective (-1)
    have hzz : z * z = 1 := by
      apply e.injective
      rw [hm, hz, h1]
      simp
    rcases mul_self_eq_one_iff.mp hzz with h | h
    · subst h
      have hG : (-1 : G) = 1 := by rw [← hz, h1]
      have hc : e (-1) * e (-1) = 1 := by rw [← hm, neg_one_mul, neg_neg, h1]
      rcases mul_self_eq_one_iff.mp hc with h' | h'
      · rw [h', hG]
      · exact h'
    · rw [← h, hz]
  have hneg : ∀ y : F, e (-y) = -e y := by
    intro y
    rw [neg_eq_neg_one_mul, hm, hneg1, neg_one_mul]
  intro x y
  by_cases hx : x = 0
  · subst hx
    rw [zero_add, h0, zero_add]
  · rw [← sub_neg_eq_add, hsub x (-y) hx, hneg, sub_neg_eq_add]

private lemma divRing_axioms (F : Type) [D : DivisionRing F] :
    (∀ x : F, D.sub D.one (D.sub D.one x) = x) ∧
    D.sub D.one D.zero = D.one ∧
    ∃ e : F,
      (∀ x : F, D.mul e x = D.mul x e) ∧
      D.mul e e = D.one ∧
      (∀ t : F, t ≠ D.zero → D.sub D.one t = D.mul (D.mul e t) (D.sub D.one (D.inv t))) ∧
      (∀ u v : F, u ≠ D.zero → u ≠ D.one →
        D.mul (D.sub D.one u) (D.sub D.one (D.mul (D.inv (D.sub D.one u)) v)) =
          D.sub D.one (D.mul u (D.sub D.one (D.mul (D.mul e (D.inv u)) v)))) ∧
      (∀ a z : F, a ≠ D.zero →
        D.mul (D.mul (D.inv a) (D.sub D.one z)) a =
          D.sub D.one (D.mul (D.mul (D.inv a) z) a)) := by
  refine ⟨fun x => sub_sub_cancel 1 x, sub_zero 1, -1,
    fun x => by change (-1 : F) * x = x * (-1); simp,
    by change (-1 : F) * (-1) = 1; simp, ?_, ?_, ?_⟩
  · intro t ht
    change 1 - t = (-1) * t * (1 - t⁻¹)
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, mul_inv_cancel₀ ht, neg_sub]
  · intro u v hu0 hu1
    have h1u : (1 : F) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    change (1 - u) * (1 - (1 - u)⁻¹ * v) = 1 - u * (1 - (-1) * u⁻¹ * v)
    rw [neg_one_mul, neg_mul, sub_neg_eq_add, mul_sub, mul_one, ← mul_assoc,
      mul_inv_cancel₀ h1u, one_mul, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hu0,
      one_mul, sub_add_eq_sub_sub]
  · intro a z ha
    change a⁻¹ * (1 - z) * a = 1 - a⁻¹ * z * a
    simp [mul_sub, sub_mul, inv_mul_cancel₀ ha, mul_assoc]

private lemma extendsToDivisionRing_iff (F : Type) [G : GroupWithZero F] (i : F → F) :
    ExtendsToDivisionRing F i ↔
      (∀ x : F, i (i x) = x) ∧
      i 0 = 1 ∧
      ∃ e : F,
        (∀ x : F, e * x = x * e) ∧
        e * e = 1 ∧
        (∀ t : F, t ≠ 0 → i t = e * t * i t⁻¹) ∧
        (∀ u v : F, u ≠ 0 → u ≠ 1 → i u * i ((i u)⁻¹ * v) = i (u * i (e * u⁻¹ * v))) ∧
        (∀ a z : F, a ≠ 0 → a⁻¹ * i z * a = i (a⁻¹ * z * a)) := by
  constructor
  · rintro ⟨D, hmul, hzero, hone, hinvD, hsub⟩
    obtain ⟨h1, h2, e, h3, h4, h5, h6, h7⟩ := @divRing_axioms F D
    refine ⟨fun x => by rw [← hsub, ← hsub]; exact h1 x,
      by change i G.zero = G.one; rw [← hsub, ← hzero, ← hone]; exact h2,
      e,
      fun x => by change G.mul e x = G.mul x e; rw [← hmul, ← hmul]; exact h3 x,
      by change G.mul e e = G.one; rw [← hmul, ← hone]; exact h4,
      fun t ht => by
        have htD : t ≠ D.zero := by rwa [hzero]
        change i t = G.mul (G.mul e t) (i (G.inv t))
        rw [← hsub, ← hsub, ← hinvD, ← hmul, ← hmul]
        exact h5 t htD,
      fun u v hu0 hu1 => by
        have hu0D : u ≠ D.zero := by rwa [hzero]
        have hu1D : u ≠ D.one := by rwa [hone]
        change G.mul (i u) (i (G.mul (G.inv (i u)) v)) =
          i (G.mul u (i (G.mul (G.mul e (G.inv u)) v)))
        rw [← hsub u, ← hinvD, ← hmul, ← hsub, ← hmul, ← hinvD, ← hmul, ← hmul, ← hsub,
          ← hmul, ← hsub]
        exact h6 u v hu0D hu1D,
      fun a z ha => by
        have haD : a ≠ D.zero := by rwa [hzero]
        change G.mul (G.mul (G.inv a) (i z)) a = i (G.mul (G.mul (G.inv a) z) a)
        rw [← hsub z, ← hinvD, ← hmul, ← hmul, ← hmul, ← hmul, ← hsub]
        exact h7 a z haD⟩
  · rintro ⟨hi_inv, hi0, e, he_comm, he_sq, hinv, hassoc, hconj⟩
    classical
    have hi1 : i 1 = 0 := by rw [← hi0, hi_inv]
    have he_ne0 : e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at he_sq
      exact zero_ne_one he_sq
    have he_inv : e⁻¹ = e := by
      calc
        e⁻¹ = e⁻¹ * 1 := (mul_one _).symm
        _ = e⁻¹ * (e * e) := by rw [he_sq]
        _ = (e⁻¹ * e) * e := (mul_assoc _ _ _).symm
        _ = 1 * e := by rw [inv_mul_cancel₀ he_ne0]
        _ = e := one_mul e
    have hi_eq_zero_iff : ∀ x : F, i x = 0 ↔ x = 1 := by
      intro x
      constructor
      · intro hx
        have := congrArg i hx
        rw [hi_inv, hi0] at this
        exact this
      · rintro rfl
        exact hi1
    let addF : F → F → F := fun x y => if x = 0 then y else x * i (e * x⁻¹ * y)
    let negF : F → F := fun x => e * x
    let subF : F → F → F := fun x y => addF x (negF y)
    have hzero_add : ∀ y : F, addF 0 y = y := fun y => by simp [addF]
    have hadd_zero : ∀ x : F, addF x 0 = x := by
      intro x
      dsimp only [addF]
      split_ifs with hx
      · exact hx.symm
      · rw [mul_zero, hi0, mul_one]
    have hneg_add : ∀ x : F, addF (negF x) x = 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [addF, negF]
      · have hex : e * x ≠ 0 := mul_ne_zero he_ne0 hx
        dsimp only [addF, negF]
        rw [if_neg hex]
        have harg : e * (e * x)⁻¹ * x = 1 := by
          calc
            e * (e * x)⁻¹ * x = e * (x⁻¹ * e) * x := by rw [mul_inv_rev, he_inv]
            _ = e * (e * x⁻¹) * x := by rw [← he_comm x⁻¹]
            _ = (e * e) * (x⁻¹ * x) := by simp only [mul_assoc]
            _ = 1 := by rw [he_sq, inv_mul_cancel₀ hx, mul_one]
        rw [harg, hi1, mul_zero]
    have hadd_comm : ∀ x y : F, addF x y = addF y x := by
      intro x y
      by_cases hx : x = 0
      · subst hx; rw [hzero_add, hadd_zero]
      · by_cases hy : y = 0
        · subst hy; rw [hadd_zero, hzero_add]
        · dsimp only [addF]
          rw [if_neg hx, if_neg hy]
          let t : F := e * x⁻¹ * y
          have ht0 : t ≠ 0 := mul_ne_zero (mul_ne_zero he_ne0 (inv_ne_zero hx)) hy
          have ht_inv : t⁻¹ = e * y⁻¹ * x := by
            calc
              t⁻¹ = y⁻¹ * (x * e) := by
                dsimp only [t]
                rw [mul_inv_rev, mul_inv_rev, inv_inv, he_inv]
              _ = y⁻¹ * (e * x) := by rw [← he_comm x]
              _ = (y⁻¹ * e) * x := by rw [mul_assoc]
              _ = (e * y⁻¹) * x := by rw [← he_comm y⁻¹]
          have hstep := hinv t ht0
          rw [ht_inv] at hstep
          calc
            x * i t = x * (e * t * i (e * y⁻¹ * x)) := by rw [hstep]
            _ = (x * e * (e * x⁻¹ * y)) * i (e * y⁻¹ * x) := by simp [t, mul_assoc]
            _ = y * i (e * y⁻¹ * x) := by
              congr 1
              calc
                x * e * (e * x⁻¹ * y) = x * (e * e) * x⁻¹ * y := by simp only [mul_assoc]
                _ = x * 1 * x⁻¹ * y := by rw [he_sq]
                _ = x * x⁻¹ * y := by rw [mul_one]
                _ = 1 * y := by rw [mul_inv_cancel₀ hx]
                _ = y := one_mul y
    have hleft_distrib : ∀ a x y : F, a * addF x y = addF (a * x) (a * y) := by
      intro a x y
      by_cases ha : a = 0
      · subst ha; simp [addF]
      · by_cases hx : x = 0
        · subst hx; simp [addF]
        · have hax : a * x ≠ 0 := mul_ne_zero ha hx
          dsimp only [addF]
          rw [if_neg hx, if_neg hax, ← mul_assoc]
          congr 2
          rw [mul_inv_rev]
          calc
            e * x⁻¹ * y = e * x⁻¹ * (1 * y) := by rw [one_mul]
            _ = e * x⁻¹ * (a⁻¹ * a * y) := by rw [inv_mul_cancel₀ ha]
            _ = e * (x⁻¹ * a⁻¹) * (a * y) := by simp only [mul_assoc]
    have hright_distrib : ∀ x y a : F, addF x y * a = addF (x * a) (y * a) := by
      intro x y a
      by_cases ha : a = 0
      · subst ha; simp [addF]
      · by_cases hx : x = 0
        · subst hx; simp [addF]
        · have hxa : x * a ≠ 0 := mul_ne_zero hx ha
          dsimp only [addF]
          rw [if_neg hx, if_neg hxa]
          have hstep : i (e * x⁻¹ * y) * a = a * i (a⁻¹ * (e * x⁻¹ * y) * a) := by
            rw [← hconj a (e * x⁻¹ * y) ha, ← mul_assoc, ← mul_assoc,
              mul_inv_cancel₀ ha, one_mul]
          rw [mul_assoc, hstep, ← mul_assoc]
          congr 2
          rw [mul_inv_rev]
          calc
            a⁻¹ * (e * x⁻¹ * y) * a = (a⁻¹ * e) * x⁻¹ * (y * a) := by simp only [mul_assoc]
            _ = (e * a⁻¹) * x⁻¹ * (y * a) := by rw [he_comm a⁻¹]
            _ = e * (a⁻¹ * x⁻¹) * (y * a) := by simp only [mul_assoc]
    have hadd_one_e : ∀ w : F, addF 1 (addF e w) = w := by
      intro w
      have hew : addF e w = e * i w := by
        dsimp only [addF]
        rw [if_neg he_ne0, he_inv, he_sq, one_mul]
      rw [hew]
      dsimp only [addF]
      rw [if_neg one_ne_zero, one_mul, inv_one, mul_one, ← mul_assoc, he_sq, one_mul, hi_inv]
    have hadd_assoc : ∀ x y z : F, addF (addF x y) z = addF x (addF y z) := by
      intro x y z
      by_cases hx : x = 0
      · subst hx; rw [hzero_add, hzero_add]
      · by_cases hy : y = 0
        · subst hy; rw [hadd_zero, hzero_add]
        · by_cases hz : z = 0
          · subst hz; rw [hadd_zero, hadd_zero]
          · by_cases hxy : addF x y = 0
            · have hy_eq : y = e * x := by
                dsimp only [addF] at hxy
                rw [if_neg hx] at hxy
                have hi0' : i (e * x⁻¹ * y) = 0 := (mul_eq_zero.mp hxy).resolve_left hx
                have harg1 : e * x⁻¹ * y = 1 := (hi_eq_zero_iff _).mp hi0'
                calc
                  y = 1 * y := (one_mul y).symm
                  _ = (e * x) * (e * x⁻¹) * y := by
                    calc
                      1 * y = (e * e) * (x * x⁻¹) * y := by
                        rw [he_sq, mul_inv_cancel₀ hx, mul_one]
                      _ = e * (e * x) * x⁻¹ * y := by simp only [mul_assoc]
                      _ = e * (x * e) * x⁻¹ * y := by rw [he_comm x]
                      _ = (e * x) * (e * x⁻¹) * y := by simp only [mul_assoc]
                  _ = (e * x) * (e * x⁻¹ * y) := by rw [mul_assoc]
                  _ = (e * x) * 1 := by rw [harg1]
                  _ = e * x := mul_one _
              rw [hxy, hzero_add, hy_eq]
              have hcancel : x⁻¹ * addF x (addF (e * x) z) = x⁻¹ * z := by
                rw [hleft_distrib, inv_mul_cancel₀ hx, hleft_distrib]
                have hxex : x⁻¹ * (e * x) = e := by
                  rw [he_comm x, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
                rw [hxex, hadd_one_e]
              calc
                z = x * (x⁻¹ * z) := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
                _ = x * (x⁻¹ * addF x (addF (e * x) z)) := by rw [hcancel]
                _ = addF x (addF (e * x) z) := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
            · suffices hred : addF (addF 1 (x⁻¹ * y)) (x⁻¹ * z) =
                  addF 1 (addF (x⁻¹ * y) (x⁻¹ * z)) by
                have h1 := congrArg (fun w => x * w) hred
                rw [hleft_distrib, hleft_distrib, mul_one, ← mul_assoc, mul_inv_cancel₀ hx,
                  one_mul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, hleft_distrib, mul_one,
                  hleft_distrib, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
                  ← mul_assoc, mul_inv_cancel₀ hx, one_mul] at h1
                exact h1
              let u : F := e * (x⁻¹ * y)
              let v : F := e * (x⁻¹ * z)
              have hu0 : u ≠ 0 := mul_ne_zero he_ne0 (mul_ne_zero (inv_ne_zero hx) hy)
              have h1xy : addF 1 (x⁻¹ * y) = i u := by
                dsimp only [addF, u]
                rw [if_neg one_ne_zero, one_mul, inv_one, mul_one]
              have hiu0 : i u ≠ 0 := by
                intro hi0'
                apply hxy
                have h1 : x * addF 1 (x⁻¹ * y) = addF x y := by
                  rw [hleft_distrib, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
                rw [← h1, h1xy, hi0', mul_zero]
              have hu1 : u ≠ 1 := fun h => hiu0 ((hi_eq_zero_iff u).mpr h)
              have hxy_u : x⁻¹ * y = e * u := by
                dsimp only [u]; rw [← mul_assoc, he_sq, one_mul]
              have hxz_v : x⁻¹ * z = e * v := by
                dsimp only [v]; rw [← mul_assoc, he_sq, one_mul]
              have hLHS : addF (addF 1 (x⁻¹ * y)) (x⁻¹ * z) = i u * i ((i u)⁻¹ * v) := by
                rw [h1xy, hxz_v]
                dsimp only [addF]
                rw [if_neg hiu0]
                congr 2
                calc
                  e * (i u)⁻¹ * (e * v) = e * ((i u)⁻¹ * e) * v := by simp only [mul_assoc]
                  _ = e * (e * (i u)⁻¹) * v := by rw [← he_comm (i u)⁻¹]
                  _ = (e * e) * (i u)⁻¹ * v := by simp only [mul_assoc]
                  _ = (i u)⁻¹ * v := by rw [he_sq, one_mul]
              have hRHS : addF 1 (addF (x⁻¹ * y) (x⁻¹ * z)) = i (u * i (e * u⁻¹ * v)) := by
                rw [hxy_u, hxz_v, ← hleft_distrib]
                have huv : addF u v = u * i (e * u⁻¹ * v) := by
                  dsimp only [addF]; rw [if_neg hu0]
                rw [huv]
                dsimp only [addF]
                rw [if_neg one_ne_zero, one_mul, inv_one, mul_one, ← mul_assoc, he_sq, one_mul]
              rw [hLHS, hRHS]
              exact hassoc u v hu0 hu1
    let _ : Add F := ⟨addF⟩
    let _ : Neg F := ⟨negF⟩
    let _ : Sub F := ⟨subF⟩
    let ACG : AddCommGroup F :=
      { add := addF
        zero := G.zero
        neg := negF
        sub := subF
        sub_eq_add_neg := fun _ _ => rfl
        nsmul := nsmulRec
        zsmul := zsmulRec
        add_assoc := hadd_assoc
        zero_add := hzero_add
        add_zero := hadd_zero
        add_comm := hadd_comm
        neg_add_cancel := hneg_add }
    let R : Ring F :=
      { ACG, G.toMonoidWithZero with
        left_distrib := hleft_distrib
        right_distrib := hright_distrib }
    let D : DivisionRing F :=
      @DivisionRing.ofIsUnitOrEqZero F G.toNontrivial R (fun a => by
        by_cases ha : a = 0
        · exact Or.inr ha
        · left
          refine ⟨⟨a, a⁻¹, G.mul_inv_cancel a ha, inv_mul_cancel₀ ha⟩, rfl⟩)
    refine ⟨D, fun _ _ => rfl, rfl, rfl, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = 0
      · subst hx
        have h1 : D.inv D.zero = D.zero := D.inv_zero
        have h2 : G.inv G.zero = G.zero := G.inv_zero
        exact h1.trans h2.symm
      · have h1 : G.mul x (D.inv x) = 1 := D.mul_inv_cancel x hx
        have h2 : G.mul x (G.inv x) = 1 := G.mul_inv_cancel x hx
        exact mul_left_cancel₀ hx (h1.trans h2.symm)
    · change addF 1 (e * x) = i x
      dsimp only [addF]
      rw [if_neg one_ne_zero, one_mul, inv_one, mul_one, ← mul_assoc, he_sq, one_mul]

private lemma extendsToField_iff (F : Type) [G : CommGroupWithZero F] (i : F → F) :
    ExtendsToField F i ↔
      (∀ x : F, i (i x) = x) ∧
      i 0 = 1 ∧
      ∃ e : F,
        e * e = 1 ∧
        (∀ t : F, t ≠ 0 → i t = e * t * i t⁻¹) ∧
        (∀ u v : F, u ≠ 0 → u ≠ 1 → i u * i ((i u)⁻¹ * v) = i (u * i (e * u⁻¹ * v))) := by
  constructor
  · rintro ⟨K, hmul, hzero, hone, hinvK, hsub⟩
    have hD : @ExtendsToDivisionRing F G.toGroupWithZero i :=
      ⟨K.toDivisionRing, hmul, hzero, hone, hinvK, hsub⟩
    obtain ⟨hi_inv, hi0, e, _, he_sq, hinv, hassoc, _⟩ :=
      (@extendsToDivisionRing_iff F G.toGroupWithZero i).mp hD
    exact ⟨hi_inv, hi0, e, he_sq, hinv, hassoc⟩
  · rintro ⟨hi_inv, hi0, e, he_sq, hinv, hassoc⟩
    have hD : @ExtendsToDivisionRing F G.toGroupWithZero i :=
      (@extendsToDivisionRing_iff F G.toGroupWithZero i).mpr
        ⟨hi_inv, hi0, e, fun x => mul_comm e x, he_sq, hinv, hassoc, fun a z ha => by
          rw [mul_comm a⁻¹ (i z), mul_assoc, inv_mul_cancel₀ ha, mul_one,
            mul_comm a⁻¹ z, mul_assoc, inv_mul_cancel₀ ha, mul_one]⟩
    obtain ⟨D, hmul, hzero, hone, hinvD, hsub⟩ := hD
    let K : Field F :=
      { D with
        mul_comm := fun x y => by
          change D.mul x y = D.mul y x
          rw [hmul, hmul]
          exact G.mul_comm x y }
    exact ⟨K, hmul, hzero, hone, hinvD, hsub⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_468423_c2.main :=
  ⟨part1, extendsToDivisionRing_iff, extendsToField_iff⟩
