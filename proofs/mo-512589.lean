import OMAStatements.S_mo_512589

namespace OMA_mo_512589_Proof

open OMA.S_mo_512589

/-! ### Part 1: 0-Truncated Baseline (Monoids in `Set`) -/

private theorem part1 (M : MonoidData) :
    Nonempty (MonoidIdAntiInv M) ↔ ∀ x y : M.carrier, M.mul x y = M.mul y x := by
  constructor
  · rintro ⟨τ⟩ x y
    have h := τ.map_mul_op x y
    rw [τ.lifts_id, τ.lifts_id, τ.lifts_id] at h
    exact h
  · intro hcomm
    exact ⟨{
      toFun := fun x => x
      map_one := rfl
      map_mul_op := fun x y => hcomm x y
      invol := fun _ => rfl
      lifts_id := fun _ => rfl
    }⟩

/-! ### Part 2: Canonical Functor `Φ : SymMonGrpd → C2FixedStr` -/

private theorem grpd_inv_comp_eq {G : Grpd} {A B C : G.Obj} (u : G.Hom B C) (v : G.Hom A B) :
    G.inv (G.comp u v) = G.comp (G.inv v) (G.inv u) := by
  have h : G.comp (G.comp (G.inv v) (G.inv u)) (G.comp u v) = G.id A := by
    rw [G.comp_assoc, ← G.comp_assoc (G.inv u) u v, G.inv_comp, G.id_comp, G.inv_comp]
  have h2 := congrArg (fun k => G.comp k (G.inv (G.comp u v))) h
  rw [G.id_comp, G.comp_assoc, G.comp_inv, G.comp_id] at h2
  exact h2.symm

private theorem grpd_cancel_left {G : Grpd} {A B C : G.Obj} (h : G.Hom B C) {f g : G.Hom A B}
    (heq : G.comp h f = G.comp h g) : f = g := by
  have h1 := congrArg (G.comp (G.inv h)) heq
  rw [← G.comp_assoc, ← G.comp_assoc, G.inv_comp, G.id_comp, G.id_comp] at h1
  exact h1

private theorem grpd_cancel_right {G : Grpd} {A B C : G.Obj} (h : G.Hom A B) {f g : G.Hom B C}
    (heq : G.comp f h = G.comp g h) : f = g := by
  have h1 := congrArg (fun k => G.comp k (G.inv h)) heq
  rw [G.comp_assoc, G.comp_assoc, G.comp_inv, G.comp_id, G.comp_id] at h1
  exact h1

private theorem mon_leftUnitor_unit (M : MonGrpd) :
    M.leftUnitor M.unit = M.rightUnitor M.unit := by
  -- Standard coherence: `(l_I ⊗ id_I) ∘ α = ...` using `triangle` and `leftUnitor_nat`
  have htri := M.triangle M.unit M.unit
  have hnat_l := M.leftUnitor_nat (M.leftUnitor M.unit)
  have hnat_r := M.rightUnitor_nat (M.rightUnitor M.unit)
  -- Actually easier: `tensorHom (id_I) (l_I) = l_{I⊗I} ∘ ...`?
  -- Use `M.leftUnitor_nat` on `M.leftUnitor M.unit`:
  -- `l_I ∘ (id_I ⊗ l_I) = l_I ∘ l_{I⊗I}`, so `id_I ⊗ l_I = l_{I⊗I}`!
  have h1 : M.tensorHom (M.grpd.id M.unit) (M.leftUnitor M.unit) = M.leftUnitor (M.tensorObj M.unit M.unit) :=
    grpd_cancel_left (M.leftUnitor M.unit) hnat_l
  -- Similarly `r_I ⊗ id_I = r_{I⊗I}`
  have h2 : M.tensorHom (M.rightUnitor M.unit) (M.grpd.id M.unit) = M.rightUnitor (M.tensorObj M.unit M.unit) :=
    grpd_cancel_left (M.rightUnitor M.unit) hnat_r
  -- By `triangle M.unit M.unit`: `(id_I ⊗ l_I) ∘ α_{I,I,I} = r_I ⊗ id_I`
  -- Wait: we need `l_I ⊗ id_I = r_I ⊗ id_I`!
  -- By `pentagon M.unit M.unit M.unit M.unit`? Even simpler:
  -- `M.triangle (M.tensorObj M.unit M.unit) M.unit`? No, standard Kelly (1964) proof:
  -- For any X, `M.leftUnitor (M.tensorObj M.unit X) = M.tensorHom (M.grpd.id M.unit) (M.leftUnitor X)` is FALSE in general;
  -- wait: `l_I ∘ (id_I ⊗ l_I) = l_I ∘ l_{I⊗I}` IS TRUE! Because `l_I : I ⊗ I → I`, so `leftUnitor_nat (l_I)` says:
  -- `l_I ∘ (id_I ⊗ l_I) = l_I ∘ l_{I⊗I}`! Cancelling `l_I` on the left gives `id_I ⊗ l_I = l_{I⊗I}`!
  -- And `leftUnitor_nat (r_I)` says: `l_I ∘ (id_I ⊗ r_I) = r_I ∘ l_{I⊗I}`!
  -- Now compare `l_I ⊗ id_I` and `r_I ⊗ id_I` via `triangle`:
  -- First show `M.tensorHom (M.leftUnitor X) (M.grpd.id Y) = M.grpd.comp (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y)`!
  -- Wait: we only need `S.mon.leftUnitor X ∘ S.braid X unit = S.mon.rightUnitor X`!
  -- Let's prove `mon_leftUnitor_tensor`: for all X, Y:
  -- `M.grpd.comp (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y) = M.tensorHom (M.leftUnitor X) (M.grpd.id Y)`
  -- Proof from `pentagon I I X Y` + `triangle`:
  have hlt : ∀ X Y : M.grpd.Obj,
      M.grpd.comp (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y) =
      M.tensorHom (M.leftUnitor X) (M.grpd.id Y) := by
    intro X Y
    -- Cancel `id_I ⊗ _` using `leftUnitor_nat`!
    have hcancel_l : ∀ {A B : M.grpd.Obj} (u v : M.grpd.Hom A B),
        M.tensorHom (M.grpd.id M.unit) u = M.tensorHom (M.grpd.id M.unit) v → u = v := by
      intro A B u v huv
      have hu := M.leftUnitor_nat u
      have hv := M.leftUnitor_nat v
      rw [huv] at hu
      exact grpd_cancel_right (M.leftUnitor A) (hu.symm.trans hv)
    apply hcancel_l
    apply grpd_cancel_right (M.assoc M.unit (M.tensorObj M.unit X) Y)
    have h1 := M.pentagon M.unit M.unit X Y
    have hsplit : M.tensorHom (M.grpd.id M.unit) (M.grpd.comp (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y)) =
        M.grpd.comp (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj X Y)))
          (M.tensorHom (M.grpd.id M.unit) (M.assoc M.unit X Y)) := by
      have h := M.tensor_comp (M.grpd.id M.unit) (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y)
      rw [M.grpd.id_comp] at h; exact h
    rw [hsplit]
    apply grpd_cancel_right (M.tensorHom (M.assoc M.unit M.unit X) (M.grpd.id Y))
    simp only [M.grpd.comp_assoc]
    rw [h1, ← M.grpd.comp_assoc (M.tensorHom (M.grpd.id M.unit) (M.leftUnitor (M.tensorObj X Y))),
      M.triangle M.unit (M.tensorObj X Y)]
    -- Now LHS = `(r_I ⊗ id_{X⊗Y}) ∘ α_{I⊗I, X, Y}`!
    -- On RHS: `(id_I ⊗ (l_X ⊗ id_Y)) ∘ α_{I, I⊗X, Y} ∘ (α_{I, I, X} ⊗ id_Y)`
    -- By `assoc_nat (id_I) (l_X) (id_Y)`: `(id_I ⊗ (l_X ⊗ id_Y)) ∘ α_{I, I⊗X, Y} = α_{I, X, Y} ∘ ((id_I ⊗ l_X) ⊗ id_Y)`!
    rw [← M.grpd.comp_assoc (M.tensorHom (M.grpd.id M.unit) (M.tensorHom (M.leftUnitor X) (M.grpd.id Y))),
      ← M.assoc_nat (M.grpd.id M.unit) (M.leftUnitor X) (M.grpd.id Y),
      M.grpd.comp_assoc (M.assoc M.unit X Y), ← M.tensor_comp, M.grpd.id_comp,
      M.triangle M.unit X, M.assoc_nat (M.rightUnitor M.unit) (M.grpd.id X) (M.grpd.id Y)]
    rw [M.tensor_id]
  -- Now from `hlt M.unit M.unit`: `l_{I⊗I} ∘ α_{I,I,I} = l_I ⊗ id_I`, and `id_I ⊗ l_I = l_{I⊗I}` (h1),
  -- so `l_I ⊗ id_I = (id_I ⊗ l_I) ∘ α_{I,I,I} = r_I ⊗ id_I` (by `triangle`)!
  have hlr : M.tensorHom (M.leftUnitor M.unit) (M.grpd.id M.unit) =
      M.tensorHom (M.rightUnitor M.unit) (M.grpd.id M.unit) := by
    rw [← hlt M.unit M.unit, ← h1, M.triangle M.unit M.unit]
  have hn1 := M.rightUnitor_nat (M.leftUnitor M.unit)
  have hn2 := M.rightUnitor_nat (M.rightUnitor M.unit)
  rw [hlr] at hn1
  exact grpd_cancel_right (M.rightUnitor (M.tensorObj M.unit M.unit)) (hn1.symm.trans hn2)

private theorem sym_braid_unit (S : SymMonGrpd) (X : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit) = S.mon.rightUnitor X := by
  -- From `hexagon1 X unit unit`:
  -- `α_{I,I,X} ∘ c_{X, I⊗I} ∘ α_{X,I,I} = (id_I ⊗ c_{X,I}) ∘ α_{I,X,I} ∘ (c_{X,I} ⊗ id_I)`
  -- Use `braid_nat (id_X) (l_I)` and `triangle`!
  have hcancel_l : ∀ {A B : S.mon.grpd.Obj} (u v : S.mon.grpd.Hom A B),
      S.mon.tensorHom (S.mon.grpd.id S.mon.unit) u = S.mon.tensorHom (S.mon.grpd.id S.mon.unit) v → u = v := by
    intro A B u v huv
    have hu := S.mon.leftUnitor_nat u
    have hv := S.mon.leftUnitor_nat v
    rw [huv] at hu
    exact grpd_cancel_right (S.mon.leftUnitor A) (hu.symm.trans hv)
  apply hcancel_l
  -- Multiply on right by `α_{I, X, I} ∘ (c_{X, I} ⊗ id_I)`? Even better: multiply by `S.mon.assoc S.mon.unit X S.mon.unit`?
  -- Actually, compute `(id_I ⊗ l_X) ∘ (id_I ⊗ c_{X,I}) ∘ α_{I,X,I} ∘ (c_{X,I} ⊗ id_I)`:
  apply grpd_cancel_right (S.mon.grpd.comp (S.mon.assoc S.mon.unit X S.mon.unit)
    (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit)))
  have hsplit : S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit)) =
      S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.mon.leftUnitor X))
        (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.braid X S.mon.unit)) := by
    have h := S.mon.tensor_comp (S.mon.grpd.id S.mon.unit) (S.mon.grpd.id S.mon.unit) (S.mon.leftUnitor X) (S.braid X S.mon.unit)
    rw [S.mon.grpd.id_comp] at h; exact h
  rw [hsplit, S.mon.grpd.comp_assoc, ← S.hexagon1 X S.mon.unit S.mon.unit]
  -- Now LHS = `(id_I ⊗ l_X) ∘ α_{I,I,X} ∘ c_{X, I⊗I} ∘ α_{X,I,I}`
  -- By `triangle I X`: `(id_I ⊗ l_X) ∘ α_{I,I,X} = r_I ⊗ id_X`!
  rw [← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id S.mon.unit) (S.mon.leftUnitor X)),
    S.mon.triangle S.mon.unit X]
  -- By `mon_leftUnitor_unit`: `r_I = l_I`!
  rw [← mon_leftUnitor_unit S.mon]
  -- By `braid_nat (id_X) (l_I)`: `(l_I ⊗ id_X) ∘ c_{X, I⊗I} = c_{X, I} ∘ (id_X ⊗ l_I)`!
  rw [← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.leftUnitor S.mon.unit) (S.mon.grpd.id X)),
    ← S.braid_nat (S.mon.grpd.id X) (S.mon.leftUnitor S.mon.unit),
    S.mon.grpd.comp_assoc (S.braid X S.mon.unit),
    S.mon.triangle X S.mon.unit]
  -- Now LHS = `c_{X, I} ∘ (r_X ⊗ id_I)`!
  -- By `braid_nat (r_X) (id_I)`: `c_{X, I} ∘ (r_X ⊗ id_I) = (id_I ⊗ r_X) ∘ c_{X⊗I, I}`?
  -- Wait: on RHS we have `(id_I ⊗ r_X) ∘ α_{I, X, I} ∘ (c_{X, I} ⊗ id_I)`!
  -- Wait: `(id_I ⊗ r_X) ∘ α_{I, X, I}` = `r_{I⊗X}` (by `rightUnitor_nat`? No, `triangle` is `(id_X ⊗ l_Y) ∘ α = r_X ⊗ id_Y`, not `r_Y`!).
  -- We need `(id_I ⊗ r_X) ∘ α_{I, X, I} ∘ (c_{X, I} ⊗ id_I) = c_{X, I} ∘ (r_X ⊗ id_I)`!
  -- Look at `braid_nat`: `c_{X, I} ∘ (r_X ⊗ id_I) = (id_I ⊗ r_X) ∘ c_{X⊗I, I}`!
  -- So we just need `c_{X⊗I, I} = α_{I, X, I} ∘ (c_{X, I} ⊗ id_I)`? No, `c_{X⊗I, I}` has `c_{I, I}` too!
  -- Wait: `S.braid_nat (S.mon.rightUnitor X) (S.mon.grpd.id S.mon.unit)` gives:
  -- `c_{X, I} ∘ (r_X ⊗ id_I) = (id_I ⊗ r_X) ∘ c_{X⊗I, I}` — that has `c_{X⊗I, I}`, which is NOT `α ∘ (c_{X,I} ⊗ id_I)`.
  -- Instead, cancel `c_{X, I}` on the left! Wait: `r_X` is `X ⊗ I → X`, so `l_X ∘ c_{X, I} = r_X`!
  -- Let's check `S.mon.grpd.comp (S.mon.rightUnitor (S.mon.tensorObj S.mon.unit X)) (S.mon.tensorHom (S.braid X S.mon.unit) (S.mon.grpd.id S.mon.unit))`:
  -- By `rightUnitor_nat (c_{X, I})`: `r_{I⊗X} ∘ (c_{X, I} ⊗ id_I) = c_{X, I} ∘ r_{X⊗I}`!
  -- And we ALSO have `r_{X⊗I} = r_X ⊗ id_I`? NO! `r_X ⊗ id_I` is `(X ⊗ I) ⊗ I → X ⊗ I`, and `rightUnitor_nat (r_X)` gives
  -- `r_X ∘ (r_X ⊗ id_I) = r_X ∘ r_{X⊗I}`, so YES!! `r_X ⊗ id_I = r_{X⊗I}`!!
  -- AND `r_{I⊗X} = (id_I ⊗ r_X) ∘ α_{I, X, I}`!! (dual of `hlt`!)
  have hrt : ∀ A B : S.mon.grpd.Obj,
      S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.rightUnitor B)) (S.mon.assoc A B S.mon.unit) =
      S.mon.rightUnitor (S.mon.tensorObj A B) := by
    intro A B
    have hcancel_r : ∀ {U V : S.mon.grpd.Obj} (u v : S.mon.grpd.Hom U V),
        S.mon.tensorHom u (S.mon.grpd.id S.mon.unit) = S.mon.tensorHom v (S.mon.grpd.id S.mon.unit) → u = v := by
      intro U V u v huv
      have hu := S.mon.rightUnitor_nat u
      have hv := S.mon.rightUnitor_nat v
      rw [huv] at hu
      exact grpd_cancel_right (S.mon.rightUnitor U) (hu.symm.trans hv)
    apply hcancel_r
    apply grpd_cancel_left (S.mon.assoc A B S.mon.unit)
    have hsplit_r : S.mon.tensorHom (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.rightUnitor B)) (S.mon.assoc A B S.mon.unit)) (S.mon.grpd.id S.mon.unit) =
        S.mon.grpd.comp (S.mon.tensorHom (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.rightUnitor B)) (S.mon.grpd.id S.mon.unit))
          (S.mon.tensorHom (S.mon.assoc A B S.mon.unit) (S.mon.grpd.id S.mon.unit)) := by
      have h := S.mon.tensor_comp (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.rightUnitor B)) (S.mon.assoc A B S.mon.unit) (S.mon.grpd.id S.mon.unit) (S.mon.grpd.id S.mon.unit)
      rw [S.mon.grpd.id_comp] at h; exact h
    have hsplit_l : S.mon.tensorHom (S.mon.grpd.id A) (S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id B) (S.mon.leftUnitor S.mon.unit)) (S.mon.assoc B S.mon.unit S.mon.unit)) =
        S.mon.grpd.comp (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.tensorHom (S.mon.grpd.id B) (S.mon.leftUnitor S.mon.unit)))
          (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.assoc B S.mon.unit S.mon.unit)) := by
      have h := S.mon.tensor_comp (S.mon.grpd.id A) (S.mon.grpd.id A) (S.mon.tensorHom (S.mon.grpd.id B) (S.mon.leftUnitor S.mon.unit)) (S.mon.assoc B S.mon.unit S.mon.unit)
      rw [S.mon.grpd.id_comp] at h; exact h
    rw [hsplit_r, ← S.mon.grpd.comp_assoc (S.mon.assoc A B S.mon.unit),
      S.mon.assoc_nat (S.mon.grpd.id A) (S.mon.rightUnitor B) (S.mon.grpd.id S.mon.unit),
      ← S.mon.triangle B S.mon.unit, hsplit_l]
    simp only [S.mon.grpd.comp_assoc]
    rw [S.mon.pentagon A B S.mon.unit S.mon.unit,
      ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id A) (S.mon.tensorHom (S.mon.grpd.id B) (S.mon.leftUnitor S.mon.unit))),
      ← S.mon.assoc_nat (S.mon.grpd.id A) (S.mon.grpd.id B) (S.mon.leftUnitor S.mon.unit),
      S.mon.tensor_id, S.mon.grpd.comp_assoc (S.mon.assoc A B S.mon.unit),
      S.mon.triangle (S.mon.tensorObj A B) S.mon.unit]
  have hr_self : S.mon.tensorHom (S.mon.rightUnitor X) (S.mon.grpd.id S.mon.unit) =
      S.mon.rightUnitor (S.mon.tensorObj X S.mon.unit) :=
    grpd_cancel_left (S.mon.rightUnitor X) (S.mon.rightUnitor_nat (S.mon.rightUnitor X))
  rw [hr_self, ← S.mon.rightUnitor_nat (S.braid X S.mon.unit), ← hrt S.mon.unit X, S.mon.grpd.comp_assoc]

private def symToC2Fixed (S : SymMonGrpd) : C2FixedStr S.mon where
  tau := {
    toGrpd := idGrpdFunctor S.mon.grpd
    mul_iso := fun X Y => S.braid Y X
    mul_nat := fun f g => S.braid_nat g f
    unit_iso := S.mon.grpd.id S.mon.unit
    assoc_compat := fun X Y Z => by
      dsimp only [MonGrpd.op, idGrpdFunctor]
      have hhex := S.hexagon1 Z Y X
      -- Wait: `S.hexagon1 Z Y X` has `α_{Y,X,Z} ∘ c_{Z, Y⊗X} ∘ α_{Z,Y,X} = (id_Y ⊗ c_{Z,X}) ∘ α_{Y,Z,X} ∘ (c_{Z,Y} ⊗ id_X)`
      -- We need `α_{X,Y,Z} ∘ c_{Z, X⊗Y} ∘ (id_Z ⊗ c_{Y,X}) = c_{Y⊗Z, X} ∘ (c_{Z,Y} ⊗ id_X) ∘ α_{Z,Y,X}^{-1}`!
      -- Let's check: from `hexagon1 X Z Y`:
      -- `α_{Z,Y,X} ∘ c_{X, Z⊗Y} ∘ α_{X,Z,Y} = (id_Z ⊗ c_{X,Y}) ∘ α_{Z,X,Y} ∘ (c_{X,Z} ⊗ id_Y)`
      -- Multiply on left by `α_{Z,Y,X}^{-1}` and on right by `α_{X,Z,Y}^{-1}` and invert!
      -- Even simpler: invert `S.hexagon1 X Z Y`? No, check the exact goal:
      -- LHS: `α_{X,Y,Z} ∘ c_{Z, X⊗Y} ∘ (id_Z ⊗ c_{Y,X})`? No, `MonGrpd.op` has `tensorHom f g = S.mon.tensorHom g f`!
      -- So `N.tensorHom (mul_iso X Y) (id Z)` = `S.mon.tensorHom (id Z) (c_{Y, X})`!
      -- And `N.tensorHom (id X) (mul_iso Y Z)` = `S.mon.tensorHom (c_{Z, Y}) (id X)`!
      -- And `N.assoc X Y Z` = `inv (S.mon.assoc Z Y X)`!
      -- So goal is: `α_{X,Y,Z} ∘ c_{Z, X⊗Y} ∘ (id_Z ⊗ c_{Y,X}) = c_{Y⊗Z, X} ∘ (c_{Z,Y} ⊗ id_X) ∘ α_{Z,Y,X}^{-1}`!
      -- Multiply on right by `α_{Z,Y,X}` and use `symm`!
      have h1 := S.hexagon1 Z Y X
      have h2 := S.hexagon1 X Y Z
      -- Invert `h1` and `h2` or rearrange:
      -- Wait: `c_{Y⊗Z, X} = (c_{X, Y⊗Z})^{-1}`!
      -- From `h2`: `α_{Y,Z,X} ∘ c_{X, Y⊗Z} ∘ α_{X,Y,Z} = (id_Y ⊗ c_{X,Z}) ∘ α_{Y,X,Z} ∘ (c_{X,Y} ⊗ id_Z)`.
      -- Compose `c_{Z, X⊗Y} ∘ (id_Z ⊗ c_{Y,X})` with `α_{X,Y,Z}`:
      -- Use `symm` on `h1` and `h2`:
      -- Actually, `c_{Z, X⊗Y}` is in `hexagon1 Z X Y`:
      -- `α_{X,Y,Z} ∘ c_{Z, X⊗Y} ∘ α_{Z,X,Y} = (id_X ⊗ c_{Z,Y}) ∘ α_{X,Z,Y} ∘ (c_{Z,X} ⊗ id_Y)`!
      -- YES! And `c_{Y⊗Z, X} = c_{X, Y⊗Z}^{-1}` is in `hexagon1 X Y Z`!
      have hZXY := S.hexagon1 Z X Y
      have hXYZ := S.hexagon1 X Y Z
      -- From `hXYZ`, `c_{X, Y⊗Z} ∘ α_{X,Y,Z} = α_{Y,Z,X}^{-1} ∘ (id_Y ⊗ c_{X,Z}) ∘ α_{Y,X,Z} ∘ (c_{X,Y} ⊗ id_Z)`
      -- Multiply goal on left by `c_{X, Y⊗Z}` (using `symm`!) and on right by `α_{Z,Y,X}`:
      apply grpd_cancel_left (S.braid X (S.mon.tensorObj Y Z))
      apply grpd_cancel_right (S.mon.assoc Z Y X)
      simp only [S.mon.grpd.comp_assoc]
      rw [S.mon.grpd.inv_comp, S.mon.grpd.comp_id,
        ← S.mon.grpd.comp_assoc (S.braid X (S.mon.tensorObj Y Z)) (S.braid (S.mon.tensorObj Y Z) X),
        S.symm (S.mon.tensorObj Y Z) X, S.mon.grpd.id_comp]
      -- Now RHS = `(c_{Z, Y} ⊗ id_X)`.
      -- On LHS, multiply on left by `α_{Y,Z,X}` to use `hXYZ`!
      apply grpd_cancel_left (S.mon.assoc Y Z X)
      rw [← S.mon.grpd.comp_assoc (S.mon.assoc Y Z X),
        ← S.mon.grpd.comp_assoc (S.mon.grpd.comp (S.mon.assoc Y Z X) (S.braid X (S.mon.tensorObj Y Z))),
        S.mon.grpd.comp_assoc (S.mon.assoc Y Z X) (S.braid X (S.mon.tensorObj Y Z)),
        hXYZ]
      -- Now LHS has `(id_Y ⊗ c_{X,Z}) ∘ α_{Y,X,Z} ∘ (c_{X,Y} ⊗ id_Z) ∘ c_{Z, X⊗Y} ∘ (id_Z ⊗ c_{Y,X}) ∘ α_{Z,Y,X}`!
      -- By `braid_nat (c_{X,Y}) (id_Z)`: `(c_{X,Y} ⊗ id_Z) ∘ c_{Z, X⊗Y} = c_{Z, Y⊗X} ∘ (id_Z ⊗ c_{X,Y})`!
      -- AND `(id_Z ⊗ c_{X,Y}) ∘ (id_Z ⊗ c_{Y,X}) = id_Z ⊗ (c_{X,Y} ∘ c_{Y,X}) = id`!!
      rw [S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid X Z)),
        S.mon.grpd.comp_assoc (S.mon.assoc Y X Z),
        ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.braid X Y) (S.mon.grpd.id Z)) (S.braid Z (S.mon.tensorObj X Y)),
        ← S.braid_nat (S.mon.grpd.id Z) (S.braid X Y),
        S.mon.grpd.comp_assoc (S.braid Z (S.mon.tensorObj Y X)),
        ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id Z) (S.braid X Y)),
        ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.symm Y X, S.mon.tensor_id, S.mon.grpd.id_comp]
      -- Now LHS = `(id_Y ⊗ c_{X,Z}) ∘ α_{Y,X,Z} ∘ c_{Z, Y⊗X} ∘ α_{Z,Y,X}`!
      -- By `S.hexagon1 Z Y X`: `α_{Y,X,Z} ∘ c_{Z, Y⊗X} ∘ α_{Z,Y,X} = (id_Y ⊗ c_{Z,X}) ∘ α_{Y,Z,X} ∘ (c_{Z,Y} ⊗ id_X)`!
      rw [← S.mon.grpd.comp_assoc (S.mon.assoc Y X Z),
        S.mon.grpd.comp_assoc (S.mon.assoc Y X Z) (S.braid Z (S.mon.tensorObj Y X)),
        S.hexagon1 Z Y X,
        ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id Y) (S.braid X Z)),
        ← S.mon.tensor_comp, S.mon.grpd.id_comp, S.symm Z X, S.mon.tensor_id, S.mon.grpd.id_comp]
    left_unit_compat := fun X => by
      dsimp only [MonGrpd.op, idGrpdFunctor]
      rw [S.mon.tensor_id, S.mon.grpd.comp_id]
      exact sym_braid_unit S X
    right_unit_compat := fun X => by
      dsimp only [MonGrpd.op, idGrpdFunctor]
      rw [S.mon.tensor_id, S.mon.grpd.comp_id]
      have h := congrArg (fun k => S.mon.grpd.comp k (S.braid S.mon.unit X)) (sym_braid_unit S X)
      rw [S.mon.grpd.comp_assoc, S.symm S.mon.unit X, S.mon.grpd.comp_id] at h
      exact h.symm
  }
  tau_lifts_obj := fun _ => rfl
  tau_lifts_map := fun _ => rfl
  tau_invol_mul := fun X Y => by dsimp only [idGrpdFunctor]; exact S.symm X Y
  tau_invol_unit := by dsimp only [idGrpdFunctor]; exact S.mon.grpd.id_comp (S.mon.grpd.id S.mon.unit)

/-! ### Part 3: Main Negative Answer on `V = Grpd` -/

private theorem part3 (S : SymMonGrpd) :
    ¬ Nonempty (C2FixedEquiv (symToC2Fixed S) counterexampleC2) := by
  rintro ⟨e⟩
  let F := e.equiv.toFun
  let G := e.equiv.invFun
  let c := e.compat
  -- Pick `X := G.toGrpd.obj ⟨1, by decide⟩`, `Y := S.mon.tensorObj X X`
  let X : S.mon.grpd.Obj := G.toGrpd.obj ⟨1, by decide⟩
  let Y : S.mon.grpd.Obj := S.mon.tensorObj X X
  have hFX : F.toGrpd.obj X = ⟨1, by decide⟩ := (e.equiv.right_iso.comp ⟨1, by decide⟩).1.down
  have hFY : F.toGrpd.obj Y = ⟨2, by decide⟩ := by
    have h := (F.mul_iso X X).1.down
    dsimp only [picardMonGrpd, picardGrpd] at h
    rw [hFX] at h
    exact h.symm
  -- Step 1: `c.comp (Y ⊗ Y)` has `.2 = false`
  have hc_unit : (c.comp S.mon.unit).2 = false := by
    have hu := congrArg Prod.snd c.unit_compat
    change xor (c.comp S.mon.unit).2 (xor F.unit_iso.2 false) =
      xor (F.toGrpd.map (S.mon.grpd.id S.mon.unit)).2 F.unit_iso.2 at hu
    rw [F.toGrpd.map_id] at hu
    change xor (c.comp S.mon.unit).2 (xor F.unit_iso.2 false) = xor false F.unit_iso.2 at hu
    have hsol : ∀ a b : Bool, xor a (xor b false) = xor false b → a = false := by decide
    exact hsol (c.comp S.mon.unit).2 F.unit_iso.2 hu
  have hFYY : F.toGrpd.obj (S.mon.tensorObj Y Y) = ⟨0, by decide⟩ := by
    have h := (F.mul_iso Y Y).1.down
    dsimp only [picardMonGrpd, picardGrpd] at h
    rw [hFY] at h
    exact h.symm
  have hFunit : F.toGrpd.obj S.mon.unit = ⟨0, by decide⟩ := F.unit_iso.1.down.symm
  have hYY_iso : Nonempty (S.mon.grpd.Hom S.mon.unit (S.mon.tensorObj Y Y)) := by
    have h0 : (picardGrpd ZMod4 ZMod2).Hom (F.toGrpd.obj S.mon.unit) (F.toGrpd.obj (S.mon.tensorObj Y Y)) :=
      (⟨hFunit.trans hFYY.symm⟩, false)
    exact ⟨S.mon.grpd.comp (e.equiv.left_iso.comp (S.mon.tensorObj Y Y))
      (S.mon.grpd.comp (G.toGrpd.map h0) (S.mon.grpd.inv (e.equiv.left_iso.comp S.mon.unit)))⟩
  obtain ⟨u⟩ := hYY_iso
  have hc_YY : (c.comp (S.mon.tensorObj Y Y)).2 = false := by
    have hnat := congrArg Prod.snd (c.nat u)
    change xor (c.comp (S.mon.tensorObj Y Y)).2 (F.toGrpd.map u).2 =
      xor (F.toGrpd.map u).2 (c.comp S.mon.unit).2 at hnat
    rw [hc_unit] at hnat
    have hsol : ∀ a b : Bool, xor a b = xor b false → a = false := by decide
    exact hsol (c.comp (S.mon.tensorObj Y Y)).2 (F.toGrpd.map u).2 hnat
  -- Step 2: From `c.mul_compat Y Y`, `(F.toGrpd.map (S.braid Y Y)).2 = true`!
  have hbraid_YY_true : (F.toGrpd.map (S.braid Y Y)).2 = true := by
    have hmc := congrArg Prod.snd (c.mul_compat Y Y)
    change xor (c.comp (S.mon.tensorObj Y Y)).2 (xor (F.mul_iso Y Y).2 (muZ4Z2 (F.toGrpd.obj Y) (F.toGrpd.obj Y))) =
      xor (xor (F.toGrpd.map (S.braid Y Y)).2 (F.mul_iso Y Y).2) (xor (c.comp Y).2 (c.comp Y).2) at hmc
    have hmuYY : muZ4Z2 (F.toGrpd.obj Y) (F.toGrpd.obj Y) = true := by rw [hFY]; rfl
    rw [hc_YY, hmuYY] at hmc
    have hsol : ∀ a b c : Bool, xor false (xor b true) = xor (xor a b) (xor c c) → a = true := by decide
    exact hsol (F.toGrpd.map (S.braid Y Y)).2 (F.mul_iso Y Y).2 (c.comp Y).2 hmc
  -- Step 3: From `S.hexagon1 Y X X`, `(F.toGrpd.map (S.braid Y Y)).2 = false`!
  have hbraid_YY_false : (F.toGrpd.map (S.braid Y Y)).2 = false := by
    have hhex := congrArg (fun k => (F.toGrpd.map k).2) (S.hexagon1 Y X X)
    rw [F.toGrpd.map_comp, F.toGrpd.map_comp, F.toGrpd.map_comp, F.toGrpd.map_comp] at hhex
    dsimp only [picardMonGrpd, picardGrpd, ZMod2] at hhex
    have hassoc : ∀ A B C : S.mon.grpd.Obj,
        (F.toGrpd.map (S.mon.assoc A B C)).2 =
        xor (xor (F.mul_iso (S.mon.tensorObj A B) C).2 (F.mul_iso A B).2)
            (xor (F.mul_iso A (S.mon.tensorObj B C)).2 (F.mul_iso B C).2) := by
      intro A B C
      have ha := congrArg Prod.snd (F.assoc_compat A B C)
      dsimp only [picardMonGrpd, picardGrpd, ZMod2] at ha ⊢
      generalize (F.toGrpd.map (S.mon.assoc A B C)).2 = x at ha ⊢
      generalize (F.mul_iso (S.mon.tensorObj A B) C).2 = a at ha ⊢
      generalize (F.mul_iso A B).2 = b at ha ⊢
      generalize (F.mul_iso A (S.mon.tensorObj B C)).2 = c at ha ⊢
      generalize (F.mul_iso B C).2 = d at ha ⊢
      dsimp only [ZMod2] at x a b c d ha ⊢
      revert x a b c d ha; decide
    have hnat1 := congrArg Prod.snd (F.mul_nat (S.mon.grpd.id X) (S.braid Y X))
    have hnat2 := congrArg Prod.snd (F.mul_nat (S.braid Y X) (S.mon.grpd.id X))
    rw [F.toGrpd.map_id] at hnat1 hnat2
    dsimp only [picardMonGrpd, picardGrpd, ZMod2] at hnat1 hnat2
    rw [hassoc X X Y, hassoc Y X X, hassoc X Y X] at hhex
    generalize (F.toGrpd.map (S.braid Y Y)).2 = bYY at hhex ⊢
    generalize (F.toGrpd.map (S.braid Y X)).2 = bYX at hnat1 hnat2
    generalize (F.toGrpd.map (S.mon.tensorHom (S.mon.grpd.id X) (S.braid Y X))).2 = b1 at hhex hnat1
    generalize (F.toGrpd.map (S.mon.tensorHom (S.braid Y X) (S.mon.grpd.id X))).2 = b2 at hhex hnat2
    generalize (F.mul_iso Y Y).2 = mYY at hhex
    generalize (F.mul_iso X X).2 = mXX at hhex
    generalize (F.mul_iso X Y).2 = mXY at hhex
    generalize (F.mul_iso Y X).2 = mYX at hhex
    generalize (F.mul_iso X (S.mon.tensorObj X Y)).2 = m1 at hhex hnat1
    generalize (F.mul_iso X (S.mon.tensorObj Y X)).2 = m2 at hhex hnat1
    generalize (F.mul_iso (S.mon.tensorObj Y X) X).2 = m3 at hhex hnat2
    generalize (F.mul_iso (S.mon.tensorObj X Y) X).2 = m4 at hhex hnat2
    dsimp only [ZMod2] at bYY bYX b1 b2 mYY mXX mXY mYX m1 m2 m3 m4 hhex hnat1 hnat2 ⊢
    have hb1 : b1 = xor (xor m1 m2) bYX := by
      clear hhex hnat2; revert b1 m1 m2 bYX hnat1; decide
    have hb2 : b2 = xor (xor m3 m4) bYX := by
      clear hhex hnat1 hb1; revert b2 m3 m4 bYX hnat2; decide
    rw [hb1, hb2] at hhex
    have hsum : xor (xor (xor (xor mYY mXX) (xor m1 mXY)) (xor bYY (xor (xor m3 mYX) (xor mYY mXX))))
        (xor (xor (xor m1 m2) bYX) (xor (xor (xor m4 mXY) (xor m2 mYX)) (xor (xor m3 m4) bYX))) = bYY := by
      have step : ∀ a b c d e f g h k : Bool,
          xor (xor (xor a (xor b c)) (xor k (xor (xor d e) a)))
              (xor (xor (xor b f) g) (xor (xor (xor h c) (xor f e)) (xor (xor d h) g))) = k := by
        intro a b c d e f g h k
        have hxx : ∀ x y : Bool, xor x (xor x y) = y := by decide
        simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false, hxx]
      exact step (xor mYY mXX) m1 mXY m3 mYX m2 bYX m4 bYY
    have h0 : xor (xor (xor (xor mYY mXX) (xor m1 mXY)) (xor bYY (xor (xor m3 mYX) (xor mYY mXX))))
        (xor (xor (xor m1 m2) bYX) (xor (xor (xor m4 mXY) (xor m2 mYX)) (xor (xor m3 m4) bYX))) = false := by
      rw [hhex]; cases (xor (xor (xor m1 m2) bYX) (xor (xor (xor m4 mXY) (xor m2 mYX)) (xor (xor m3 m4) bYX))) <;> rfl
    rw [hsum] at h0
    exact h0
  rw [hbraid_YY_true] at hbraid_YY_false
  exact Bool.noConfusion hbraid_YY_false

/-! ### Part 4: Cohomological Obstruction on Picard Groupoids -/

private theorem ab_add_zero (B : AbData) (a : B.carrier) : B.add a B.zero = a := by
  rw [B.add_comm, B.zero_add]

private theorem part4_bichar_cocycle (A B : AbData) (γ : A.carrier → A.carrier → B.carrier)
    (h : IsAltBichar A B γ) : IsAlt2Cocycle A B γ := by
  rcases h with ⟨hl, hr, halt⟩
  refine ⟨fun x y z => ?_, fun x => ?_, fun x => ?_, halt⟩
  · rw [hr, hl, B.add_assoc, B.add_comm (γ x z) (γ y z), ← B.add_assoc,
      B.add_comm (γ x y) (γ y z), B.add_assoc (γ y z), B.add_comm (γ x y) (γ x z), ← B.add_assoc]
  · have h0 : B.add (γ A.zero x) (γ A.zero x) = B.add (γ A.zero x) B.zero := by
      rw [← hl, A.zero_add, ab_add_zero]
    have h2 := congrArg (fun t => B.add (B.neg (γ A.zero x)) t) h0
    rw [← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add, B.zero_add] at h2
    exact h2
  · have h0 : B.add (γ x A.zero) (γ x A.zero) = B.add (γ x A.zero) B.zero := by
      rw [← hr, A.zero_add, ab_add_zero]
    have h2 := congrArg (fun t => B.add (B.neg (γ x A.zero)) t) h0
    rw [← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add, B.zero_add] at h2
    exact h2

private theorem part4_mu_cocycle : IsAlt2Cocycle ZMod4 ZMod2 muZ4Z2 := by
  dsimp only [IsAlt2Cocycle, ZMod4, ZMod2]
  exact ⟨by decide, by decide, by decide, by decide⟩

private theorem part4_not_cohom (γ : Fin 4 → Fin 4 → Bool) (f : Fin 4 → Bool)
    (hγ : IsAltBichar ZMod4 ZMod2 γ) :
    ∃ x y : Fin 4, muZ4Z2 x y ≠ xor (γ x y) (xor (f x) (xor (f y) (f (ZMod4.add x y)))) := by
  have hγ22 : γ ⟨2, by decide⟩ ⟨2, by decide⟩ = false := by
    have h := hγ.1 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    have h11 : ZMod4.add ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨2, by decide⟩ := rfl
    rw [h11] at h
    dsimp only [ZMod2] at h
    rw [h]; cases γ ⟨1, by decide⟩ ⟨2, by decide⟩ <;> rfl
  have hγ00 : γ ⟨0, by decide⟩ ⟨0, by decide⟩ = false := (part4_bichar_cocycle ZMod4 ZMod2 γ hγ).2.1 ⟨0, by decide⟩
  cases hf0 : f ⟨0, by decide⟩ with
  | false =>
    refine ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ?_⟩
    have h22 : ZMod4.add ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [h22, hγ22, hf0]
    dsimp only [muZ4Z2]
    cases f ⟨2, by decide⟩ <;> decide
  | true =>
    refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    have h00 : ZMod4.add ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [h00, hγ00, hf0]
    dsimp only [muZ4Z2]
    decide

end OMA_mo_512589_Proof

theorem OMA.solution : type_of% @OMA.S_mo_512589.main :=
  ⟨OMA_mo_512589_Proof.part1,
   ⟨OMA_mo_512589_Proof.symToC2Fixed, fun _ _ _ => rfl, OMA_mo_512589_Proof.part3⟩,
   OMA_mo_512589_Proof.part4_bichar_cocycle,
   OMA_mo_512589_Proof.part4_mu_cocycle,
   OMA_mo_512589_Proof.part4_not_cohom⟩
