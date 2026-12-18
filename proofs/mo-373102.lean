import OMAStatements.S_mo_373102

namespace OMA_mo_373102

open OMA.S_mo_373102

-- ZModule helper lemmas

private lemma zm_add_zero (N : ZModule) (a : N.Carrier) : N.add a N.zero = a := by
  rw [N.add_comm, N.zero_add]

private def sumMod (N : ZModule) : ∀ r : Nat, (Fin r → N.Carrier) → N.Carrier
  | 0, _ => N.zero
  | r + 1, F => N.add (sumMod N r (fun i => F ⟨i.val, by omega⟩)) (F ⟨r, by omega⟩)

private lemma sumMod_zero (N : ZModule) (r : Nat) :
    sumMod N r (fun _ => N.zero) = N.zero := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sumMod, ih, N.zero_add]

private lemma sumMod_add (N : ZModule) (r : Nat) (F G : Fin r → N.Carrier) :
    sumMod N r (fun i => N.add (F i) (G i)) = N.add (sumMod N r F) (sumMod N r G) := by
  induction r with
  | zero => simp [sumMod, N.zero_add]
  | succ r ih =>
    simp only [sumMod]
    rw [ih]
    rw [N.add_assoc, ← N.add_assoc (sumMod N r (fun i => G ⟨i.val, by omega⟩)),
        N.add_comm (sumMod N r (fun i => G ⟨i.val, by omega⟩)) (F ⟨r, by omega⟩),
        N.add_assoc (F ⟨r, by omega⟩), ← N.add_assoc]

private lemma sumMod_smul (N : ZModule) (r : Nat) (c : Int) (F : Fin r → N.Carrier) :
    sumMod N r (fun i => N.smul c (F i)) = N.smul c (sumMod N r F) := by
  induction r with
  | zero => simp [sumMod, N.smul_zero]
  | succ r ih =>
    simp only [sumMod]
    rw [ih, N.smul_add]

private lemma sumMod_congr (N : ZModule) (r : Nat) {F G : Fin r → N.Carrier}
    (h : ∀ i, F i = G i) : sumMod N r F = sumMod N r G := by
  have : F = G := funext h
  rw [this]

private def deltaFin {r : Nat} (i : Fin r) : H0 (Fin r) :=
  fun j => if j = i then 1 else 0

-- Expansion of a Z-linear map on H0 (Fin r)

private lemma zlin_zero {Z : Type} {N : ZModule} {L : H0 Z → N.Carrier}
    (hL : IsZLinear L) : L (fun _ => 0) = N.zero := by
  have h := hL.2 0 (fun _ => 0)
  have hfun : (fun _ : Z => (0 : Int) * 0) = (fun _ => 0) := funext fun _ => by omega
  rw [hfun] at h
  rw [h, N.zero_smul]

private lemma zlin_eval_fin {N : ZModule} {r : Nat} (L : H0 (Fin r) → N.Carrier)
    (hL : IsZLinear L) (φ : H0 (Fin r)) :
    L φ = sumMod N r (fun i => N.smul (φ i) (L (deltaFin i))) := by
  suffices ∀ (k : Nat) (hk : k ≤ r) (ψ : H0 (Fin r)),
      (∀ j : Fin r, k ≤ j.val → ψ j = 0) →
      L ψ = sumMod N k (fun i => N.smul (ψ ⟨i.val, by omega⟩) (L (deltaFin ⟨i.val, by omega⟩))) by
    exact this r (Nat.le_refl r) φ (fun j hj => absurd j.isLt (by omega))
  intro k
  induction k with
  | zero =>
    intro _ ψ hψ
    have h0 : ψ = fun _ => 0 := funext fun j => hψ j (Nat.zero_le _)
    rw [h0, zlin_zero hL]
    rfl
  | succ k ih =>
    intro hk ψ hψ
    let ψ' : H0 (Fin r) := fun j => if j.val = k then 0 else ψ j
    let idx : Fin r := ⟨k, by omega⟩
    have hsplit : ψ = fun j => ψ' j + ψ idx * deltaFin idx j := by
      funext j
      by_cases hjk : j.val = k
      · have hjeq : j = idx := Fin.ext hjk
        subst hjeq
        simp [ψ', deltaFin, hjk]
      · have hjne : j ≠ idx := fun h => hjk (congrArg Fin.val h)
        simp [ψ', deltaFin, hjk, hjne]
    have hLsplit : L ψ = N.add (L ψ') (N.smul (ψ idx) (L (deltaFin idx))) :=
      (congrArg L hsplit).trans ((hL.1 _ _).trans (congrArg (N.add _) (hL.2 _ _)))
    rw [hLsplit]
    have hψ' : ∀ j : Fin r, k ≤ j.val → ψ' j = 0 := by
      intro j hj
      by_cases hjk : j.val = k
      · simp [ψ', hjk]
      · simp [ψ', hjk]
        exact hψ j (by omega)
    rw [ih (by omega) ψ' hψ']
    simp only [sumMod]
    congr 1
    apply sumMod_congr
    intro i
    have hne : i.val ≠ k := by omega
    simp [ψ', hne]

-- Balanced bilinear map properties

private lemma bal_zero_right {X Y S : Type} {f : X → S} {g : Y → S} {N : ZModule}
    {β : H0 X → H0 Y → N.Carrier} (hβ : IsBalancedBilinear f g β) (φ : H0 X) :
    β φ (fun _ => 0) = N.zero := by
  have h := hβ.2.2.2.1 0 φ (fun _ => 0)
  have hfun : (fun _ : Y => (0 : Int) * 0) = (fun _ => 0) := funext fun _ => by omega
  rw [hfun] at h
  rw [h, N.zero_smul]

private lemma bal_delta_ne {m n k : Nat} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {N : ZModule} {β : H0 (Fin m) → H0 (Fin n) → N.Carrier}
    (hβ : IsBalancedBilinear f g β) (x : Fin m) (y : Fin n) (hne : f x ≠ g y) :
    β (deltaFin x) (deltaFin y) = N.zero := by
  have hactL : pullbackAct f (deltaFin (f x)) (deltaFin x) = deltaFin x := by
    funext x'
    by_cases hx : x' = x
    · subst hx; simp [pullbackAct, deltaFin]
    · simp [pullbackAct, deltaFin, hx]
  have hactR : pullbackAct g (deltaFin (f x)) (deltaFin y) = fun _ => 0 := by
    funext y'
    by_cases hy : y' = y
    · subst hy
      have hne' : g y' ≠ f x := Ne.symm hne
      simp [pullbackAct, deltaFin, hne']
    · simp [pullbackAct, deltaFin, hy]
  rw [← hactL, hβ.2.2.2.2, hactR, bal_zero_right hβ]

-- Expansion of a Z-linear map on H0 (FiberProd f g)

private lemma zlin_eval_fp {m n k : Nat} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {N : ZModule} (L : H0 (FiberProd f g) → N.Carrier) (hL : IsZLinear L)
    (h : H0 (FiberProd f g)) :
    L h = sumMod N m (fun x => sumMod N n (fun y =>
      if hxy : f x = g y then N.smul (h ⟨(x, y), hxy⟩) (L (kunnethMap f g (deltaFin x) (deltaFin y)))
      else N.zero)) := by
  -- First reduce over x : Fin m, then over y : Fin n
  suffices ∀ (r : Nat) (hr : r ≤ m) (h' : H0 (FiberProd f g)),
      (∀ p : FiberProd f g, r ≤ p.1.1.val → h' p = 0) →
      L h' = sumMod N r (fun x => sumMod N n (fun y =>
        if hxy : f ⟨x.val, by omega⟩ = g y then
          N.smul (h' ⟨(⟨x.val, by omega⟩, y), hxy⟩)
            (L (kunnethMap f g (deltaFin ⟨x.val, by omega⟩) (deltaFin y)))
        else N.zero)) by
    exact this m (Nat.le_refl m) h (fun p hp => absurd p.1.1.isLt (by omega))
  intro r
  induction r with
  | zero =>
    intro _ h' hh'
    have h0 : h' = fun _ => 0 := funext fun p => hh' p (Nat.zero_le _)
    rw [h0, zlin_zero hL]
    rfl
  | succ r ihr =>
    intro hr h' hh'
    let x₀ : Fin m := ⟨r, by omega⟩
    let h_rest : H0 (FiberProd f g) := fun p => if p.1.1.val = r then 0 else h' p
    let h_slice : H0 (FiberProd f g) := fun p => if p.1.1.val = r then h' p else 0
    have hsplit : h' = fun p => h_rest p + h_slice p := by
      funext p
      by_cases hp : p.1.1.val = r <;> simp [h_rest, h_slice, hp]
    have hLsplit : L h' = N.add (L h_rest) (L h_slice) := by rw [hsplit, hL.1]
    rw [hLsplit]
    have hrest_supp : ∀ p : FiberProd f g, r ≤ p.1.1.val → h_rest p = 0 := by
      intro p hp
      by_cases hpr : p.1.1.val = r
      · simp [h_rest, hpr]
      · simp [h_rest, hpr]
        exact hh' p (by omega)
    rw [ihr (by omega) h_rest hrest_supp]
    -- Now expand L h_slice over y : Fin n
    have hslice_eq : L h_slice = sumMod N n (fun y =>
        if hxy : f x₀ = g y then
          N.smul (h' ⟨(x₀, y), hxy⟩) (L (kunnethMap f g (deltaFin x₀) (deltaFin y)))
        else N.zero) := by
      suffices ∀ (q : Nat) (hq : q ≤ n) (hs : H0 (FiberProd f g)),
          (∀ p : FiberProd f g, p.1.1 ≠ x₀ → hs p = 0) →
          (∀ p : FiberProd f g, q ≤ p.1.2.val → hs p = 0) →
          L hs = sumMod N q (fun y =>
            if hxy : f x₀ = g ⟨y.val, by omega⟩ then
              N.smul (hs ⟨(x₀, ⟨y.val, by omega⟩), hxy⟩)
                (L (kunnethMap f g (deltaFin x₀) (deltaFin ⟨y.val, by omega⟩)))
            else N.zero) by
        have hres := this n (Nat.le_refl n) h_slice
          (fun p hp => by
            have hne : p.1.1.val ≠ r := fun h => hp (Fin.ext h)
            simp [h_slice, hne])
          (fun p hp => absurd p.1.2.isLt (by omega))
        rw [hres]
        apply sumMod_congr
        intro y
        by_cases hxy : f x₀ = g y
        · simp [hxy, h_slice, x₀]
        · simp [hxy]
      intro q
      induction q with
      | zero =>
        intro _ hs _ hq0
        have h0 : hs = fun _ => 0 := funext fun p => hq0 p (Nat.zero_le _)
        rw [h0, zlin_zero hL]
        rfl
      | succ q ihq =>
        intro hq hs hx0 hq1
        let y₀ : Fin n := ⟨q, by omega⟩
        let hs' : H0 (FiberProd f g) := fun p => if p.1.2.val = q then 0 else hs p
        by_cases hxy0 : f x₀ = g y₀
        · have hsplit2 : hs = fun p => hs' p + hs ⟨(x₀, y₀), hxy0⟩ * kunnethMap f g (deltaFin x₀) (deltaFin y₀) p := by
            funext p
            by_cases hpy : p.1.2.val = q
            · by_cases hpx : p.1.1 = x₀
              · have hpeq : p = ⟨(x₀, y₀), hxy0⟩ := Subtype.ext (Prod.ext hpx (Fin.ext hpy))
                subst hpeq
                simp [hs', kunnethMap, deltaFin, y₀]
              · simp [hs', kunnethMap, deltaFin, hpy, hpx, hx0 p hpx]
            · have hyne : p.1.2 ≠ y₀ := fun h => hpy (congrArg Fin.val h)
              simp [hs', kunnethMap, deltaFin, hpy, hyne]
          have hLsplit2 : L hs = N.add (L hs')
              (N.smul (hs ⟨(x₀, y₀), hxy0⟩) (L (kunnethMap f g (deltaFin x₀) (deltaFin y₀)))) :=
            (congrArg L hsplit2).trans ((hL.1 _ _).trans (congrArg (N.add _) (hL.2 _ _)))
          rw [hLsplit2]
          rw [ihq (by omega) hs'
            (fun p hp => by by_cases hpy : p.1.2.val = q <;> simp [hs', hpy, hx0 p hp])
            (fun p hp => by
              by_cases hpy : p.1.2.val = q
              · simp [hs', hpy]
              · simp [hs', hpy]; exact hq1 p (by omega))]
          simp only [sumMod]
          rw [dif_pos hxy0]
          congr 1
          apply sumMod_congr
          intro y
          have hyne : y.val ≠ q := by omega
          by_cases hxy : f x₀ = g ⟨y.val, by omega⟩
          · simp [hxy, hs', hyne]
          · simp [hxy]
        · have hhs_eq : hs = hs' := by
            funext p
            by_cases hpy : p.1.2.val = q
            · by_cases hpx : p.1.1 = x₀
              · exfalso
                have hy : p.1.2 = y₀ := Fin.ext hpy
                exact hxy0 (by rw [← hpx, ← hy]; exact p.2)
              · simp [hs', hpy, hx0 p hpx]
            · simp [hs', hpy]
          have hLhs : L hs = L hs' := congrArg L hhs_eq
          rw [hLhs]
          rw [ihq (by omega) hs'
            (fun p hp => by by_cases hpy : p.1.2.val = q <;> simp [hs', hpy, hx0 p hp])
            (fun p hp => by
              by_cases hpy : p.1.2.val = q
              · simp [hs', hpy]
              · simp [hs', hpy]; exact hq1 p (by omega))]
          simp only [sumMod]
          rw [dif_neg hxy0, zm_add_zero, ← hhs_eq]
    rw [hslice_eq]
    simp only [sumMod]
    congr 1
    apply sumMod_congr
    intro x
    apply sumMod_congr
    intro y
    have hxne : x.val ≠ r := by omega
    by_cases hxy : f ⟨x.val, by omega⟩ = g y
    · simp [hxy, h_rest, hxne]
    · simp [hxy]

-- Part 1: Relative Kunneth universal property

private lemma part1 (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k) :
    (∀ (a : H0 (Fin k)) (φ : H0 (Fin m)) (ψ : H0 (Fin n)),
      kunnethMap f g (pullbackAct f a φ) ψ = kunnethMap f g φ (pullbackAct g a ψ)) ∧
    (∀ (N : ZModule) (β : H0 (Fin m) → H0 (Fin n) → N.Carrier),
      IsBalancedBilinear f g β →
      ∃ L : H0 (FiberProd f g) → N.Carrier,
        IsZLinear L ∧
        (∀ φ ψ, L (kunnethMap f g φ ψ) = β φ ψ) ∧
        (∀ L' : H0 (FiberProd f g) → N.Carrier,
          IsZLinear L' → (∀ φ ψ, L' (kunnethMap f g φ ψ) = β φ ψ) →
          ∀ h, L' h = L h)) := by
  constructor
  · intro a φ ψ
    funext ⟨⟨x, y⟩, hxy⟩
    simp only [kunnethMap, pullbackAct, hxy]
    rw [← Int.mul_assoc, Int.mul_comm (a (g y)) (φ x), Int.mul_assoc]
  · intro N β hβ
    let L : H0 (FiberProd f g) → N.Carrier := fun h =>
      sumMod N m (fun x => sumMod N n (fun y =>
        if hxy : f x = g y then N.smul (h ⟨(x, y), hxy⟩) (β (deltaFin x) (deltaFin y))
        else N.zero))
    have hL_lin : IsZLinear L := by
      constructor
      · intro h₁ h₂
        simp only [L]
        rw [← sumMod_add]
        apply sumMod_congr; intro x
        rw [← sumMod_add]
        apply sumMod_congr; intro y
        by_cases hxy : f x = g y
        · simp [hxy, N.add_smul]
        · simp [hxy, N.zero_add]
      · intro c h
        simp only [L]
        rw [← sumMod_smul]
        apply sumMod_congr; intro x
        rw [← sumMod_smul]
        apply sumMod_congr; intro y
        by_cases hxy : f x = g y
        · simp [hxy, N.smul_smul]
        · simp [hxy, N.smul_zero]
    have hL_fac : ∀ φ ψ, L (kunnethMap f g φ ψ) = β φ ψ := by
      intro φ ψ
      have hlinL : IsZLinear (fun φ' => β φ' ψ) := ⟨fun φ₁ φ₂ => hβ.1 φ₁ φ₂ ψ, fun c φ' => hβ.2.2.1 c φ' ψ⟩
      rw [zlin_eval_fin (fun φ' => β φ' ψ) hlinL φ]
      simp only [L]
      apply sumMod_congr; intro x
      have hlinR : IsZLinear (fun ψ' => β (deltaFin x) ψ') :=
        ⟨fun ψ₁ ψ₂ => hβ.2.1 (deltaFin x) ψ₁ ψ₂, fun c ψ' => hβ.2.2.2.1 c (deltaFin x) ψ'⟩
      rw [zlin_eval_fin (fun ψ' => β (deltaFin x) ψ') hlinR ψ]
      rw [← sumMod_smul]
      apply sumMod_congr; intro y
      by_cases hxy : f x = g y
      · simp [hxy, kunnethMap, N.smul_smul]
      · simp [hxy, bal_delta_ne hβ x y hxy, N.smul_zero]
    refine ⟨L, hL_lin, hL_fac, ?_⟩
    intro L' hL' hL'_fac h
    rw [zlin_eval_fp L' hL' h]
    simp only [L]
    apply sumMod_congr; intro x
    apply sumMod_congr; intro y
    by_cases hxy : f x = g y
    · simp [hxy, hL'_fac]
    · simp [hxy]

-- Part 2: Fiberwise Kunneth / proper base change rank formula

private lemma sumNat_add (r : Nat) (F G : Fin r → Nat) :
    sumNat r (fun i => F i + G i) = sumNat r F + sumNat r G := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumNat]
    rw [ih]
    omega

private lemma sumNat_mul_right (r : Nat) (F : Fin r → Nat) (c : Nat) :
    sumNat r (fun i => F i * c) = sumNat r F * c := by
  induction r with
  | zero => simp [sumNat]
  | succ r ih =>
    simp only [sumNat]
    rw [ih, Nat.add_mul]

private lemma sumNat_comm (r q : Nat) (F : Fin r → Fin q → Nat) :
    sumNat r (fun i => sumNat q (fun j => F i j)) =
    sumNat q (fun j => sumNat r (fun i => F i j)) := by
  induction r with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ihq =>
      have h := ihq (fun i j => F i ⟨j.val, by omega⟩)
      simp only [sumNat] at h ⊢
      omega
  | succ r ihr =>
    simp only [sumNat]
    rw [ihr, ← sumNat_add]

private lemma sumNat_delta (k : Nat) (s₀ : Fin k) (G : Fin k → Nat) :
    sumNat k (fun s => (if decide (s₀ = s) then 1 else 0) * G s) = G s₀ := by
  suffices ∀ (r : Nat) (hr : r ≤ k),
      sumNat r (fun s => (if decide (s₀ = ⟨s.val, by omega⟩) then 1 else 0) * G ⟨s.val, by omega⟩) =
      if s₀.val < r then G s₀ else 0 by
    have h := this k (Nat.le_refl k)
    simp only [s₀.isLt, ite_true] at h
    exact h
  intro r
  induction r with
  | zero => intro _; simp [sumNat]
  | succ r ih =>
    intro hr
    simp only [sumNat]
    rw [ih (by omega)]
    by_cases hlt : s₀.val < r
    · have hne : s₀ ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hlt' : s₀.val < r + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : s₀.val = r
      · have hs : s₀ = ⟨r, by omega⟩ := Fin.ext heq
        simp [hs]
      · have hne : s₀ ≠ ⟨r, by omega⟩ := fun h => heq (congrArg Fin.val h)
        have hlt' : ¬ s₀.val < r + 1 := by omega
        simp [hlt, hlt', hne]

private lemma part2 (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k) :
    sumNat m (fun x => countFin n (fun y => decide (f x = g y))) =
      sumNat k (fun s =>
        countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s))) := by
  have hR : sumNat k (fun s =>
        countFin m (fun x => decide (f x = s)) * countFin n (fun y => decide (g y = s))) =
      sumNat k (fun s => sumNat m (fun x =>
        (if decide (f x = s) then 1 else 0) * countFin n (fun y => decide (g y = s)))) := by
    congr 1; funext s
    rw [countFin, ← sumNat_mul_right]
  rw [hR, sumNat_comm]
  congr 1; funext x
  rw [sumNat_delta k (f x) (fun s => countFin n (fun y => decide (g y = s)))]
  congr 1; funext y
  by_cases h : f x = g y
  · simp [h]
  · have h' : g y ≠ f x := Ne.symm h
    simp [h, h']

-- Part 3: Obstruction to a non-relative Kunneth formula

private lemma part3 :
    ∃ (f₁ g₁ f₂ g₂ : Unit → Bool),
      Nonempty (FiberProd f₁ g₁) ∧ (FiberProd f₂ g₂ → False) :=
  ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => false,
   ⟨⟨((), ()), rfl⟩⟩, fun ⟨_, h⟩ => Bool.noConfusion h⟩

end OMA_mo_373102

theorem OMA.solution : type_of% @OMA.S_mo_373102.main :=
  ⟨OMA_mo_373102.part1, OMA_mo_373102.part2, OMA_mo_373102.part3⟩
