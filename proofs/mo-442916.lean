import OMAStatements.S_mo_442916
import Mathlib
-- Credit: @pankajarm

namespace OMA.X442916

open OMA.S_mo_442916

abbrev acg {V : Type} (M : ZModData V) : AddCommGroup V :=
  letI : Zero V := ⟨M.zero⟩
  letI : Add V := ⟨M.add⟩
  letI : Neg V := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun x => by
      show M.add x M.zero = x
      rw [M.add_comm]; exact M.zero_add x
    add_comm := M.add_comm
    neg_add_cancel := fun x => by
      show M.add (M.neg x) x = M.zero
      rw [M.add_comm]; exact M.add_neg x
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem smul_eq {V : Type} (M : ZModData V) (c : ℤ) (x : V) :
    M.smul c x = (letI := acg M; c • x) := by
  letI := acg M
  have hadd : ∀ a b : ℤ, M.smul (a + b) x = M.smul a x + M.smul b x := fun a b => M.add_smul a b x
  have h1 : M.smul 1 x = x := M.smul_one x
  induction c using Int.induction_on with
  | zero =>
    have := hadd 0 0
    simp only [add_zero] at this
    simpa using this
  | succ i ih => rw [hadd, ih, h1, add_zsmul, one_zsmul]
  | pred i ih =>
    have := hadd (-(i : ℤ) - 1) 1
    rw [sub_add_cancel, ih, h1] at this
    rw [sub_zsmul, one_zsmul, this]
    abel

theorem part1 : ∀ {V : Type} {M : ZModData V} (R : SL2Rep M) (lam : Int) (v : V),
      (cartanShift R lam v = M.zero →
        cartanShift R (lam + 2) (R.E v) = M.zero ∧
        cartanShift R (lam - 2) (R.F v) = M.zero) ∧
      (cartanShift R lam (cartanShift R lam v) = M.zero →
        cartanShift R (lam + 2) (cartanShift R (lam + 2) (R.E v)) = M.zero ∧
        cartanShift R (lam - 2) (cartanShift R (lam - 2) (R.F v)) = M.zero) := by
  intro V M R lam v
  letI := acg M
  have cs : ∀ l x, cartanShift R l x = R.H x - l • x := by
    intro l x
    show M.add (R.H x) (M.neg (M.smul l x)) = _
    rw [smul_eq]; rfl
  have z0 : M.zero = 0 := rfl
  let Eh : V →+ V := AddMonoidHom.mk' R.E R.E_add
  let Fh : V →+ V := AddMonoidHom.mk' R.F R.F_add
  let Hh : V →+ V := AddMonoidHom.mk' R.H R.H_add
  have Es : ∀ (c : ℤ) x, R.E (c • x) = c • R.E x := fun c x => map_zsmul Eh c x
  have Fs : ∀ (c : ℤ) x, R.F (c • x) = c • R.F x := fun c x => map_zsmul Fh c x
  have Esub : ∀ x y, R.E (x - y) = R.E x - R.E y := fun x y => map_sub Eh x y
  have Fsub : ∀ x y, R.F (x - y) = R.F x - R.F y := fun x y => map_sub Fh x y
  have E0 : R.E 0 = 0 := map_zero Eh
  have F0 : R.F 0 = 0 := map_zero Fh
  have HE : ∀ x, R.H (R.E x) = R.E (R.H x) + (2 : ℤ) • R.E x := by
    intro x
    have h := R.bracket_HE x
    rw [smul_eq] at h
    change R.H (R.E x) - R.E (R.H x) = _ at h
    rw [← h]; abel
  have HF : ∀ x, R.H (R.F x) = R.F (R.H x) + (-2 : ℤ) • R.F x := by
    intro x
    have h := R.bracket_HF x
    rw [smul_eq] at h
    change R.H (R.F x) - R.F (R.H x) = _ at h
    rw [← h]; abel
  have SE : ∀ l x, cartanShift R (l + 2) (R.E x) = R.E (cartanShift R l x) := by
    intro l x
    rw [cs, cs, HE, Esub, Es, add_zsmul]; abel
  have SF : ∀ l x, cartanShift R (l - 2) (R.F x) = R.F (cartanShift R l x) := by
    intro l x
    rw [cs, cs, HF, Fsub, Fs, sub_zsmul, neg_zsmul]; abel
  rw [z0]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [SE, SF, h, E0, F0]; exact ⟨rfl, rfl⟩
  · rw [SE, SE, SF, SF, h, E0, F0]; exact ⟨rfl, rfl⟩


theorem part2 (lam : Int) :
    (∀ k : Nat,
        cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (fun _ => 0, basisVec k) =
          (basisVec k, fun _ => 0) ∧
        (basisVec k, fun _ => 0) ≠ thickSeqMod.zero ∧
        cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (basisVec k, fun _ => 0) =
          thickSeqMod.zero) ∧
      ¬ IsCartanSemisimple (thickVerma lam) ∧
      ¬ ∃ s : SL2Hom (stdVerma lam) (thickVerma lam),
        ∀ u, (thickProj lam).toFun (s.toFun u) = u := by
  have P1 : ∀ k : Nat, cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (fun _ => 0, basisVec k) =
          (basisVec k, fun _ => 0) := by
    intro k
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · show (lam - 2 * Int.ofNat j) * 0 + basisVec k j + -((lam - 2 * Int.ofNat k) * 0) = basisVec k j
      ring
    · show (lam - 2 * Int.ofNat j) * basisVec k j + -((lam - 2 * Int.ofNat k) * basisVec k j) = 0
      unfold basisVec
      split_ifs with h
      · subst h; ring
      · ring
  have P2 : ∀ k : Nat, (basisVec k, fun _ => (0 : Int)) ≠ thickSeqMod.zero := by
    intro k h
    have := congrFun (congrArg Prod.fst h) k
    simp [basisVec, thickSeqMod] at this
  have P3 : ∀ k : Nat, cartanShift (thickVerma lam) (lam - 2 * Int.ofNat k) (basisVec k, fun _ => 0) =
          thickSeqMod.zero := by
    intro k
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · show (lam - 2 * Int.ofNat j) * basisVec k j + 0 + -((lam - 2 * Int.ofNat k) * basisVec k j) = 0
      unfold basisVec
      split_ifs with h
      · subst h; ring
      · ring
    · show (lam - 2 * Int.ofNat j) * 0 + -((lam - 2 * Int.ofNat k) * 0) = 0
      ring
  refine ⟨fun k => ⟨P1 k, P2 k, P3 k⟩, ?_, ?_⟩
  · intro hss
    have := hss (lam - 2 * Int.ofNat 0) (fun _ => 0, basisVec 0)
    rw [P1 0] at this
    exact P2 0 (this (P3 0))
  · rintro ⟨s, hs⟩
    have hH : (stdVerma lam).H (basisVec 0) = natSeqMod.smul lam (basisVec 0) := by
      funext j
      show (lam - 2 * Int.ofNat j) * basisVec 0 j = lam * basisVec 0 j
      unfold basisVec
      split_ifs with h
      · subst h; ring
      · ring
    have h1 := s.map_H (basisVec 0)
    rw [hH, s.map_smul] at h1
    have h2 : (s.toFun (basisVec 0)).2 0 = 1 := by
      rw [show (s.toFun (basisVec 0)).2 = basisVec 0 from hs _]; rfl
    have h3 := congrFun (congrArg Prod.fst h1) 0
    change lam * (s.toFun (basisVec 0)).1 0 =
      (lam - 2 * Int.ofNat 0) * (s.toFun (basisVec 0)).1 0 + (s.toFun (basisVec 0)).2 0 at h3
    rw [h2] at h3
    have : (lam - 2 * Int.ofNat 0) = lam := by simp
    rw [this] at h3
    omega

theorem part3 : ((∀ (p : Int → Int) (lam t₁ t₂ : Int),
        t₁ ≠ t₂ → p t₁ ≠ 0 → p t₂ ≠ 0 → nilssonRep.H p ≠ intFunMod.smul lam p) ∧
      (∀ lam : Int, nilssonRep.H (fun _ => 1) ≠ intFunMod.smul lam (fun _ => 1))) := by
  refine ⟨?_, ?_⟩
  · intro p lam t₁ t₂ ht h1 h2 h
    have e1 : 2 * t₁ * p t₁ = lam * p t₁ := congrFun h t₁
    have e2 : 2 * t₂ * p t₂ = lam * p t₂ := congrFun h t₂
    have f1 : 2 * t₁ = lam := mul_right_cancel₀ h1 e1
    have f2 : 2 * t₂ = lam := mul_right_cancel₀ h2 e2
    omega
  · intro lam h
    have e0 : 2 * 0 * 1 = lam * 1 := congrFun h 0
    have e1 : 2 * 1 * 1 = lam * 1 := congrFun h 1
    omega

theorem part4 (lam : Int) : IsCartanSemisimple (stdVerma lam) := by
  intro l v h
  funext k
  have hk := congrFun h k
  change (lam - 2 * Int.ofNat k) * ((lam - 2 * Int.ofNat k) * v k + -(l * v k)) +
    -(l * ((lam - 2 * Int.ofNat k) * v k + -(l * v k))) = 0 at hk
  show (lam - 2 * Int.ofNat k) * v k + -(l * v k) = 0
  have : (lam - 2 * Int.ofNat k - l) * ((lam - 2 * Int.ofNat k - l) * v k) = 0 := by
    linear_combination hk
  rcases mul_eq_zero.mp this with h' | h'
  · linear_combination v k * h'
  · linear_combination h'

end OMA.X442916

theorem OMA.solution : type_of% @OMA.S_mo_442916.main :=
  ⟨OMA.X442916.part1, OMA.X442916.part2, OMA.X442916.part3, OMA.X442916.part4⟩
