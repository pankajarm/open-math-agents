import OMAStatements.S_mo_357425
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_357425

theorem OMA.k357425_part1 (A H : Type) [AddCommGroup A] [AddCommGroup H]
    (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H)
    (hl : ∀ x y z, μ (x + y) z = μ x z + μ y z)
    (hr : ∀ x y z, μ x (y + z) = μ x y + μ x z)
    (has : ∀ x y z, μ (μ x y) z = μ x (μ y z))
    (hd : ∀ x y, d (x + y) = d x + d y)
    (hs : ∀ x y, σ (x + y) = σ x + σ y)
    (hss : ∀ x, σ (σ x) = x)
    (hds : ∀ x, d (σ x) = -σ (d x))
    (hsm : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
    (hdm : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
    (hp : ∀ x y, p (x + y) = p x + p y)
    (hh : ∀ x y, h (x + y) = h x + h y)
    (hdi : ∀ a, d (i a) = 0)
    (hpd : ∀ x, p (d x) = 0)
    (hsi : ∀ a, σ (i a) = i (σH a))
    (hhom : ∀ x, d (h x) + h (d x) = x - i (p x)) :
      (∀ a b c : H,
        kadeishviliM2 μ i p (kadeishviliM2 μ i p a b) c =
        kadeishviliM2 μ i p a (kadeishviliM2 μ i p b c)) ∧
      (∀ a b c e : H,
        kadeishviliM2 μ i p (kadeishviliM3 μ σ i p h a b c) e +
        kadeishviliM2 μ i p (σH a) (kadeishviliM3 μ σ i p h b c e) =
        kadeishviliM3 μ σ i p h (kadeishviliM2 μ i p a b) c e -
        kadeishviliM3 μ σ i p h a (kadeishviliM2 μ i p b c) e +
        kadeishviliM3 μ σ i p h a b (kadeishviliM2 μ i p c e)) ∧
      (∀ a b c u v : H,
        p (μ (h (μ (i a) (i b)) + i u) (i c) - μ (σ (i a)) (h (μ (i b) (i c)) + i v)) =
        kadeishviliM3 μ σ i p h a b c +
        kadeishviliM2 μ i p u c - kadeishviliM2 μ i p (σH a) v) := by
  let Ml : A → A →+ A := fun y => AddMonoidHom.mk' (fun x => μ x y) (fun x x' => hl x x' y)
  let Mr : A → A →+ A := fun x => AddMonoidHom.mk' (fun y => μ x y) (fun y y' => hr x y y')
  let P : A →+ H := AddMonoidHom.mk' p hp
  let Hh : A →+ A := AddMonoidHom.mk' h hh
  let D : A →+ A := AddMonoidHom.mk' d hd
  let S : A →+ A := AddMonoidHom.mk' σ hs
  have hl0 : ∀ y, μ 0 y = 0 := fun y => (Ml y).map_zero
  have hr0 : ∀ x, μ x 0 = 0 := fun x => (Mr x).map_zero
  have hlsub : ∀ x x' y, μ (x - x') y = μ x y - μ x' y := fun x x' y => (Ml y).map_sub x x'
  have hrsub : ∀ x y y', μ x (y - y') = μ x y - μ x y' := fun x y y' => (Mr x).map_sub y y'
  have hlneg : ∀ x y, μ (-x) y = -μ x y := fun x y => (Ml y).map_neg x
  have hrneg : ∀ x y, μ x (-y) = -μ x y := fun x y => (Mr x).map_neg y
  have hpsub : ∀ x y, p (x - y) = p x - p y := fun x y => P.map_sub x y
  have hp0 : p 0 = 0 := P.map_zero
  have hpneg : ∀ x, p (-x) = -p x := fun x => P.map_neg x
  have hhneg : ∀ x, h (-x) = -h x := fun x => Hh.map_neg x
  have hhsub : ∀ x y, h (x - y) = h x - h y := fun x y => Hh.map_sub x y
  have hh0 : h 0 = 0 := Hh.map_zero
  have hdsub : ∀ x y, d (x - y) = d x - d y := fun x y => D.map_sub x y
  have hssub : ∀ x y, σ (x - y) = σ x - σ y := fun x y => S.map_sub x y
  have hs0 : σ 0 = 0 := S.map_zero
  have hdsi : ∀ a, d (σ (i a)) = 0 := by intro a; rw [hds, hdi, hs0, neg_zero]
  -- key lemmas
  have L1 : ∀ z w, d w = 0 → p (μ (i (p z)) w) = p (μ z w) - p (μ (h (d z)) w) := by
    intro z w hw
    have e1 : i (p z) = z - d (h z) - h (d z) := by rw [sub_sub, hhom]; abel
    have e2 : d (μ (h z) w) = μ (d (h z)) w := by rw [hdm, hw, hr0, add_zero]
    rw [e1, hlsub, hlsub, hpsub, hpsub, ← e2, hpd, sub_zero]
  have L2 : ∀ z w, d w = 0 → p (μ w (i (p z))) = p (μ w z) - p (μ w (h (d z))) := by
    intro z w hw
    have e1 : i (p z) = z - d (h z) - h (d z) := by rw [sub_sub, hhom]; abel
    have e2 : d (μ (σ w) (h z)) = μ w (d (h z)) := by
      rw [hdm, hds, hw, hs0, neg_zero, hl0, zero_add, hss]
    rw [e1, hrsub, hrsub, hpsub, hpsub, ← e2, hpd, sub_zero]
  have L3 : ∀ x y, p (μ (h x) (d (h y))) = p (μ (σ (d (h x))) (h y)) := by
    intro x y
    have e : d (μ (σ (h x)) (h y)) = -μ (σ (d (h x))) (h y) + μ (h x) (d (h y)) := by
      rw [hdm, hds, hss, hlneg]
    have := hpd (μ (σ (h x)) (h y))
    rw [e, hp, hpneg] at this
    exact (neg_add_eq_zero.mp this).symm
  have hdab : ∀ a b, d (μ (i a) (i b)) = 0 := by
    intro a b; rw [hdm, hdi, hdi, hl0, hr0, add_zero]
  have F : ∀ a b, i (p (μ (i a) (i b))) = μ (i a) (i b) - d (h (μ (i a) (i b))) := by
    intro a b
    have := hhom (μ (i a) (i b))
    rw [hdab, hh0, add_zero] at this
    rw [this]; abel
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    simp only [kadeishviliM2]
    rw [L1 _ _ (hdi c), L2 _ _ (hdi a), hdab, hdab, hh0, hl0, hr0, has, hp0]
  · intro a b c e
    simp only [kadeishviliM2, kadeishviliM3]
    have dz1 : d (μ (h (μ (i a) (i b))) (i c) - μ (σ (i a)) (h (μ (i b) (i c)))) =
        μ (i a) (i (p (μ (i b) (i c)))) - μ (i (p (μ (i a) (i b)))) (i c) := by
      rw [hdsub, hdm, hdm, hdi, hr0, add_zero, hdsi, hl0, zero_add, hss, F, F, hlsub, hrsub, has]
      abel
    have dz2 : d (μ (h (μ (i b) (i c))) (i e) - μ (σ (i b)) (h (μ (i c) (i e)))) =
        μ (i b) (i (p (μ (i c) (i e)))) - μ (i (p (μ (i b) (i c)))) (i e) := by
      rw [hdsub, hdm, hdm, hdi, hr0, add_zero, hdsi, hl0, zero_add, hss, F, F, hlsub, hrsub, has]
      abel
    rw [L1 _ _ (hdi e), ← hsi, L2 _ _ (hdsi a), dz1, dz2, F a b, F c e]
    simp only [hl, hr, hlsub, hrsub, hlneg, hrneg, hp, hpsub, hpneg, hh, hhsub, hhneg, hs, hssub,
      hsm, hss, has]
    rw [L3]
    abel
  · intro a b c u v
    simp only [kadeishviliM2, kadeishviliM3, hl, hr, hlsub, hrsub, hp, hpsub, hsi]
    abel

theorem OMA.k357425_part2 (R : Type) [CommRing R] :
      (∀ x y z : Fin 5 → R, nfMul (nfMul x y) z = nfMul x (nfMul y z)) ∧
      (∀ x : Fin 5 → R, nfDiff (nfDiff x) = 0) ∧
      (∀ x y : Fin 5 → R, nfDiff (nfMul x y) = nfMul (nfDiff x) y + nfMul (nfSigma x) (nfDiff y)) ∧
      (∀ u : Fin 3 → R, nfProj (nfIncl u) = u ∧ nfDiff (nfIncl u) = 0 ∧
        nfHomotopy (nfIncl u) = 0 ∧ nfSigma (nfIncl u) = nfIncl (nfSigmaH u)) ∧
      (∀ x : Fin 5 → R, nfProj (nfDiff x) = 0 ∧ nfProj (nfHomotopy x) = 0 ∧
        nfHomotopy (nfHomotopy x) = 0 ∧
        nfDiff (nfHomotopy x) + nfHomotopy (nfDiff x) = x - nfIncl (nfProj x)) ∧
      kadeishviliM2 (nfMul (R := R)) nfIncl nfProj nfAlpha nfAlpha = 0 ∧
      kadeishviliM3 (nfMul (R := R)) nfSigma nfIncl nfProj nfHomotopy nfAlpha nfAlpha nfAlpha =
        nfBeta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; funext r; fin_cases r <;> simp [nfMul] <;> ring
  · intro x; funext r; fin_cases r <;> simp [nfDiff]
  · intro x y; funext r; fin_cases r <;> simp [nfDiff, nfMul, nfSigma] <;> ring
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext r <;> fin_cases r <;>
      simp [nfProj, nfIncl, nfDiff, nfHomotopy, nfSigma, nfSigmaH]
  · intro x
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext r <;> fin_cases r <;>
      simp [nfProj, nfIncl, nfDiff, nfHomotopy]
  · funext r; fin_cases r <;> simp [kadeishviliM2, nfProj, nfIncl, nfMul, nfAlpha]
  · funext r; fin_cases r <;>
      simp [kadeishviliM3, nfProj, nfIncl, nfMul, nfAlpha, nfBeta, nfSigma, nfHomotopy]

theorem OMA.k357425_part3 (A H : Type) [AddCommGroup A] [AddCommGroup H]
      (μ : A → A → A) (d σ h : A → A) (σH : H → H) (i : H → A) (p : A → H)
      (hl : ∀ x y z, μ (x + y) z = μ x z + μ y z)
      (hr : ∀ x y z, μ x (y + z) = μ x y + μ x z)
      (has : ∀ x y z, μ (μ x y) z = μ x (μ y z))
      (hd : ∀ x y, d (x + y) = d x + d y)
      (hs : ∀ x y, σ (x + y) = σ x + σ y)
      (hss : ∀ x, σ (σ x) = x)
      (hds : ∀ x, d (σ x) = -σ (d x))
      (hsm : ∀ x y, σ (μ x y) = μ (σ x) (σ y))
      (hdm : ∀ x y, d (μ x y) = μ (d x) y + μ (σ x) (d y))
      (hp : ∀ x y, p (x + y) = p x + p y)
      (hh : ∀ x y, h (x + y) = h x + h y)
      (hdi : ∀ a, d (i a) = 0)
      (hpd : ∀ x, p (d x) = 0)
      (hsi : ∀ a, σ (i a) = i (σH a))
      (hhom : ∀ x, d (h x) + h (d x) = x - i (p x)) :
      (∀ X Y : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y r s =
          ∑ k : Fin 2, kadeishviliM2 μ i p (X r k) (Y k s)) ∧
      (∀ X Y Z : Fin 2 → Fin 2 → H, ∀ r s : Fin 2,
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z r s =
          ∑ k : Fin 2, ∑ l : Fin 2, kadeishviliM3 μ σ i p h (X r k) (Y k l) (Z l s)) ∧
      (∀ X Y Z W : Fin 2 → Fin 2 → H,
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) X Y Z) W +
        kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p)
          (mat2Map σH X)
          (kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h) Y Z W) =
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) X Y) Z W -
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Y Z) W +
        kadeishviliM3 (mat2Mul μ) (mat2Map σ) (mat2Map i) (mat2Map p) (mat2Map h)
          X Y (kadeishviliM2 (mat2Mul μ) (mat2Map i) (mat2Map p) Z W)) := by
  let Ml : A → A →+ A := fun y => AddMonoidHom.mk' (fun x => μ x y) (fun x x' => hl x x' y)
  let Mr : A → A →+ A := fun x => AddMonoidHom.mk' (fun y => μ x y) (fun y y' => hr x y y')
  let P : A →+ H := AddMonoidHom.mk' p hp
  let Hh : A →+ A := AddMonoidHom.mk' h hh
  have hlsub : ∀ x x' y, μ (x - x') y = μ x y - μ x' y := fun x x' y => (Ml y).map_sub x x'
  have hrsub : ∀ x y y', μ x (y - y') = μ x y - μ x y' := fun x y y' => (Mr x).map_sub y y'
  have hpsub : ∀ x y, p (x - y) = p x - p y := fun x y => P.map_sub x y
  have hlneg : ∀ x y, μ (-x) y = -μ x y := fun x y => (Ml y).map_neg x
  refine ⟨?_, ?_, ?_⟩
  · intro X Y r s
    simp [kadeishviliM2, mat2Mul, mat2Map, Fin.sum_univ_two, hp]
  · intro X Y Z r s
    simp only [kadeishviliM3, mat2Mul, mat2Map, Fin.sum_univ_two, Pi.sub_apply, hp, hpsub, hh,
      hl, hr, hlsub, hrsub]
    abel
  · have key := (OMA.k357425_part1 (Fin 2 → Fin 2 → A) (Fin 2 → Fin 2 → H) (mat2Mul μ)
      (mat2Map d) (mat2Map σ) (mat2Map h) (mat2Map σH) (mat2Map i) (mat2Map p) ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1
    · exact key
    · intro x y z; funext r s; simp only [mat2Mul, Fin.sum_univ_two, Pi.add_apply, hl]; abel
    · intro x y z; funext r s; simp only [mat2Mul, Fin.sum_univ_two, Pi.add_apply, hr]; abel
    · intro x y z; funext r s
      simp only [mat2Mul, Fin.sum_univ_two, hl, hr, has]; abel
    · intro x y; funext r s; simp only [mat2Map, Pi.add_apply, hd]
    · intro x y; funext r s; simp only [mat2Map, Pi.add_apply, hs]
    · intro x; funext r s; simp only [mat2Map, hss]
    · intro x; funext r s; simp only [mat2Map, hds, Pi.neg_apply]
    · intro x y; funext r s; simp only [mat2Map, mat2Mul, Fin.sum_univ_two, hs, hsm]
    · intro x y; funext r s
      simp only [mat2Map, mat2Mul, Fin.sum_univ_two, hd, hdm, Pi.add_apply]; abel
    · intro x y; funext r s; simp only [mat2Map, Pi.add_apply, hp]
    · intro x y; funext r s; simp only [mat2Map, Pi.add_apply, hh]
    · intro a; funext r s; simp only [mat2Map, hdi, Pi.zero_apply]
    · intro x; funext r s; simp only [mat2Map, hpd, Pi.zero_apply]
    · intro a; funext r s; simp only [mat2Map, hsi]
    · intro x; funext r s; simp only [mat2Map, hhom, Pi.add_apply, Pi.sub_apply]

theorem OMA.solution : type_of% @OMA.S_mo_357425.main :=
  ⟨fun A H _ _ μ d σ h σH i p hl hr has hd hs hss hds hsm hdm hp hh hdi hpd hsi hhom =>
      OMA.k357425_part1 A H μ d σ h σH i p hl hr has hd hs hss hds hsm hdm hp hh hdi hpd hsi hhom,
    OMA.k357425_part2,
    fun A H _ _ μ d σ h σH i p hl hr has hd hs hss hds hsm hdm hp hh hdi hpd hsi hhom =>
      OMA.k357425_part3 A H μ d σ h σH i p hl hr has hd hs hss hds hsm hdm hp hh hdi hpd hsi hhom⟩
