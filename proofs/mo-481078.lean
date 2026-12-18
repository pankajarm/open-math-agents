import OMAStatements.S_mo_481078
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_481078.Pf

open OMA.S_mo_481078

instance instGOne (G : MultGrp) : One G.carrier := ⟨G.one⟩
instance instGMul (G : MultGrp) : Mul G.carrier := ⟨G.mul⟩
instance instGInv (G : MultGrp) : Inv G.carrier := ⟨G.inv⟩
instance instAZero (A : AbGrp) : Zero A.carrier := ⟨A.zero⟩
instance instAAdd (A : AbGrp) : Add A.carrier := ⟨A.add⟩
instance instANeg (A : AbGrp) : Neg A.carrier := ⟨A.neg⟩

instance instCG (G : MultGrp) : CommGroup G.carrier where
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := fun a => by
    show G.mul a G.one = a
    rw [G.mul_comm]; exact G.one_mul a
  inv_mul_cancel := fun a => by
    show G.mul (G.inv a) a = G.one
    rw [G.mul_comm]; exact G.mul_inv a
  mul_comm := G.mul_comm

instance instACG (A : AbGrp) : AddCommGroup A.carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg a
  add_comm := A.add_comm

theorem gmul (G : MultGrp) (a b : G.carrier) : G.mul a b = a * b := rfl
theorem ginv (G : MultGrp) (a : G.carrier) : G.inv a = a⁻¹ := rfl
theorem gone (G : MultGrp) : G.one = (1 : G.carrier) := rfl
theorem aadd (A : AbGrp) (a b : A.carrier) : A.add a b = a + b := rfl
theorem azero (A : AbGrp) : A.zero = (0 : A.carrier) := rfl

theorem mpow_eq (G : MultGrp) (x : G.carrier) (n : Nat) : G.mpow x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]; rfl

theorem nsmul_eq (A : AbGrp) (a : A.carrier) (n : Nat) : A.nsmul n a = n • a := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

theorem modNEq_iff (A : AbGrp) (n : Nat) (a b : A.carrier) :
    ModNEq A n a b ↔ ∃ c, b = a + n • c := by
  unfold ModNEq
  simp only [aadd, nsmul_eq]

theorem hom_add {A : AbGrp} {G : MultGrp} (f : AbHom A G) (a b : A.carrier) :
    f.toFun (a + b) = f.toFun a * f.toFun b := f.map_add a b

theorem hom_zero {A : AbGrp} {G : MultGrp} (f : AbHom A G) :
    f.toFun 0 = 1 := f.map_zero

theorem hom_nsmul {A : AbGrp} {G : MultGrp} (f : AbHom A G) (a : A.carrier) (n : Nat) :
    f.toFun (n • a) = f.toFun a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact f.map_zero
  | succ n ih => rw [succ_nsmul, hom_add, ih, pow_succ]

section D
variable (D : UniformizationDatum)

theorem q_add_l (m1 m2 : D.M.carrier) (l : D.L.carrier) :
    D.q (m1 + m2) l = D.q m1 l * D.q m2 l := D.q_add_left m1 m2 l
theorem q_add_r (m : D.M.carrier) (l1 l2 : D.L.carrier) :
    D.q m (l1 + l2) = D.q m l1 * D.q m l2 := D.q_add_right m l1 l2
theorem q_zero_l (l : D.L.carrier) : D.q 0 l = 1 := D.q_zero_left l
theorem q_zero_r (m : D.M.carrier) : D.q m 0 = 1 := D.q_zero_right m

theorem q_nsmul_l (m : D.M.carrier) (l : D.L.carrier) (n : Nat) :
    D.q (n • m) l = D.q m l ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact D.q_zero_left l
  | succ n ih => rw [succ_nsmul, q_add_l, ih, pow_succ]

theorem q_nsmul_r (m : D.M.carrier) (l : D.L.carrier) (n : Nat) :
    D.q m (n • l) = D.q m l ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact D.q_zero_right m
  | succ n ih => rw [succ_nsmul, q_add_r, ih, pow_succ]

theorem tpow {D : UniformizationDatum} {n : Nat} (r : TorsionRep D n) (m : D.M.carrier) :
    r.t.toFun m ^ n = D.q m r.lam := by rw [← mpow_eq]; exact r.pow_eq m

theorem spow {D : UniformizationDatum} {n : Nat} (u : DualTorsionRep D n) (l : D.L.carrier) :
    u.s.toFun l ^ n = D.q u.ch l := by rw [← mpow_eq]; exact u.pow_eq l

theorem lam_shift {n : Nat} (r1 r2 : TorsionRep D n) (l0 : D.L.carrier)
    (h : ∀ m, r2.t.toFun m = r1.t.toFun m * D.q m l0) : r2.lam = r1.lam + n • l0 := by
  apply D.iota_inj
  intro m
  rw [← tpow, h, mul_pow, tpow, q_add_r, q_nsmul_r]

theorem ch_shift {n : Nat} (u1 u2 : DualTorsionRep D n) (m0 : D.M.carrier)
    (h : ∀ l, u2.s.toFun l = u1.s.toFun l * D.q m0 l) : u2.ch = u1.ch + n • m0 := by
  apply D.iotaDual_inj
  intro l
  rw [← spow, h, mul_pow, spow, q_add_l, q_nsmul_l]

theorem weil_def {n : Nat} (u : DualTorsionRep D n) (r : TorsionRep D n) :
    weilRep D n u r = u.s.toFun r.lam * (r.t.toFun u.ch)⁻¹ := rfl

theorem weil_inclTDual {n : Nat} (s : TDualTors D n) (r : TorsionRep D n) :
    weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  show s.s.toFun r.lam * (r.t.toFun 0)⁻¹ = s.s.toFun r.lam
  rw [hom_zero, inv_one, mul_one]

theorem weil_inclT {n : Nat} (u : DualTorsionRep D n) (t : TTors D n) :
    weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch) := by
  show u.s.toFun 0 * (t.t.toFun u.ch)⁻¹ = (t.t.toFun u.ch)⁻¹
  rw [hom_zero, one_mul]

theorem weil_both {n : Nat} (s : TDualTors D n) (t : TTors D n) :
    weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  show s.s.toFun 0 * (t.t.toFun 0)⁻¹ = 1
  rw [hom_zero, hom_zero, inv_one, mul_one]

theorem evalP {n : Nat} (s : TDualTors D n) (l1 l2 : D.L.carrier)
    (h : ModNEq D.L n l1 l2) : evalPairing D n s l1 = evalPairing D n s l2 := by
  obtain ⟨c, hc⟩ := (modNEq_iff _ _ _ _).mp h
  show s.s.toFun l1 = s.s.toFun l2
  have hs : s.s.toFun c ^ n = 1 := by rw [← mpow_eq]; exact s.is_tors c
  rw [hc, hom_add, hom_nsmul, hs, mul_one]

end D

theorem part1 (D : UniformizationDatum) (n : Nat) :
    (∀ r1 r2 : TorsionRep D n, TorsionEq D n r1 r2 → ModNEq D.L n r1.lam r2.lam) ∧
       (∀ r : TorsionRep D n,
         ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r) := by
  refine ⟨fun r1 r2 ⟨l0, h⟩ => (modNEq_iff _ _ _ _).mpr ⟨l0, lam_shift D r1 r2 l0 h⟩, fun r => ?_⟩
  rw [modNEq_iff]
  constructor
  · rintro ⟨c, hc⟩
    let f : AbHom D.M D.G :=
      { toFun := fun m => r.t.toFun m * (D.q m c)⁻¹
        map_zero := by
          show r.t.toFun 0 * (D.q 0 c)⁻¹ = 1
          rw [hom_zero, q_zero_l, inv_one, mul_one]
        map_add := fun x y => by
          show r.t.toFun (x + y) * (D.q (x + y) c)⁻¹ =
            (r.t.toFun x * (D.q x c)⁻¹) * (r.t.toFun y * (D.q y c)⁻¹)
          rw [hom_add, q_add_l, mul_inv]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_inv]
          abel }
    refine ⟨⟨f, fun m => ?_⟩, c, fun m => ?_⟩
    · rw [mpow_eq]
      show (r.t.toFun m * (D.q m c)⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, tpow, hc, azero, zero_add, q_nsmul_r, mul_inv_cancel]
    · show r.t.toFun m = (r.t.toFun m * (D.q m c)⁻¹) * D.q m c
      rw [inv_mul_cancel_right]
  · rintro ⟨t, l0, h⟩
    refine ⟨l0, ?_⟩
    apply D.iota_inj
    intro m
    have ht : t.t.toFun m ^ n = 1 := by rw [← mpow_eq]; exact t.is_tors m
    rw [← tpow, h m, azero, zero_add, q_nsmul_r]
    show (t.t.toFun m * D.q m l0) ^ n = _
    rw [mul_pow, ht, one_mul]

theorem part2 (D : UniformizationDatum) (n : Nat) :
      ((∀ u : DualTorsionRep D n, ∀ r : TorsionRep D n,
          D.G.mpow (weilRep D n u r) n = D.G.one) ∧
       (∀ u1 u2 : DualTorsionRep D n, ∀ r1 r2 : TorsionRep D n,
          DualTorsionEq D n u1 u2 → TorsionEq D n r1 r2 →
            weilRep D n u1 r1 = weilRep D n u2 r2) ∧
       (∀ u1 u2 u3 : DualTorsionRep D n, ∀ r : TorsionRep D n,
          DualTorsionProd D n u1 u2 u3 →
            weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r)) ∧
       (∀ u : DualTorsionRep D n, ∀ r1 r2 r3 : TorsionRep D n,
          TorsionProd D n r1 r2 r3 →
            weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2))) := by
  refine ⟨fun u r => ?_, fun u1 u2 r1 r2 ⟨m0, hu⟩ ⟨l0, hr⟩ => ?_,
    fun u1 u2 u3 r ⟨h1, h2⟩ => ?_, fun u r1 r2 r3 ⟨h1, h2⟩ => ?_⟩
  · rw [mpow_eq, weil_def, mul_pow, inv_pow, spow, tpow, mul_inv_cancel]; rfl
  · simp only [gmul] at hu hr
    have hl := lam_shift D r1 r2 l0 hr
    have hc := ch_shift D u1 u2 m0 hu
    rw [weil_def, weil_def, hl, hc, hu, hr]
    simp only [hom_add, hom_nsmul, q_add_l, q_add_r, q_nsmul_l, q_nsmul_r, spow, tpow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    abel
  · simp only [gmul, aadd] at h1 h2
    rw [gmul, weil_def, weil_def, weil_def, h1, h2, hom_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    abel
  · simp only [gmul, aadd] at h1 h2
    rw [gmul, weil_def, weil_def, weil_def, h1, h2, hom_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    abel

theorem part4 (D : UniformizationDatum) (n : Nat) :
      (HasNRoots D n → TorsionSeparates D n →
        (∀ u : DualTorsionRep D n,
          (∀ r : TorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l) ∧
        (∀ r : TorsionRep D n,
          (∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0)) := by
  intro hn hsep
  constructor
  · intro u h
    have hch : ∀ t : TTors D n, t.t.toFun u.ch = D.G.one := by
      intro t
      have := h (inclT D n t)
      rw [weil_inclT, ginv, gone] at this
      rw [gone]; exact inv_eq_one.mp this
    obtain ⟨m0, hm0⟩ := (modNEq_iff _ _ _ _).mp (hsep.1 u.ch hch)
    refine ⟨m0, fun l => ?_⟩
    obtain ⟨r, hr⟩ := hn.1 l
    have := h r
    rw [weil_def, hm0, azero, zero_add, hom_nsmul, tpow, hr, gone] at this
    exact mul_inv_eq_one.mp this
  · intro r h
    have hl : ∀ s : TDualTors D n, s.s.toFun r.lam = D.G.one := by
      intro s
      have := h (inclTDual D n s)
      rw [weil_inclTDual] at this
      exact this
    obtain ⟨l0, hl0⟩ := (modNEq_iff _ _ _ _).mp (hsep.2 r.lam hl)
    refine ⟨l0, fun m => ?_⟩
    obtain ⟨u, hu⟩ := hn.2 m
    have := h u
    rw [weil_def, hl0, azero, zero_add, hom_nsmul, spow, hu, gone] at this
    exact (mul_inv_eq_one.mp this).symm

theorem part5 (D : UniformizationDatum) (ell : Nat) :
      (∀ u : DualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
          weilRep D (ell ^ k) (u.level k) (a.level k)) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k) (a.level k) =
          evalPairing D (ell ^ k) (s.level k) (a.level k).lam ∧
        ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ t : ToricTateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k)
          ((inclToricTate D ell t).level k) = D.G.one) := by
  have hlam : ∀ (a : TateSeq D ell) (k : Nat), ∃ l0 : D.L.carrier,
      (∀ m, (a.level (k + 1)).t.toFun m ^ ell = (a.level k).t.toFun m * D.q m l0) ∧
      (a.level (k + 1)).lam = (a.level k).lam + (ell ^ k) • l0 := by
    intro a k
    obtain ⟨l0, h⟩ := a.compat k
    have h' : ∀ m, (a.level (k + 1)).t.toFun m ^ ell = (a.level k).t.toFun m * D.q m l0 :=
      fun m => by rw [← mpow_eq]; exact h m
    refine ⟨l0, h', ?_⟩
    apply D.iota_inj
    intro m
    have e : ∀ x : D.G.carrier, x ^ (ell ^ (k + 1)) = (x ^ ell) ^ (ell ^ k) := fun x => by
      rw [pow_succ', pow_mul]
    rw [← tpow, e, h', mul_pow, tpow, q_add_r, q_nsmul_r]
  have hch : ∀ (u : DualTateSeq D ell) (k : Nat), ∃ m0 : D.M.carrier,
      (∀ l, (u.level (k + 1)).s.toFun l ^ ell = (u.level k).s.toFun l * D.q m0 l) ∧
      (u.level (k + 1)).ch = (u.level k).ch + (ell ^ k) • m0 := by
    intro u k
    obtain ⟨m0, h⟩ := u.compat k
    have h' : ∀ l, (u.level (k + 1)).s.toFun l ^ ell = (u.level k).s.toFun l * D.q m0 l :=
      fun l => by rw [← mpow_eq]; exact h l
    refine ⟨m0, h', ?_⟩
    apply D.iotaDual_inj
    intro l
    have e : ∀ x : D.G.carrier, x ^ (ell ^ (k + 1)) = (x ^ ell) ^ (ell ^ k) := fun x => by
      rw [pow_succ', pow_mul]
    rw [← spow, e, h', mul_pow, spow, q_add_l, q_nsmul_l]
  refine ⟨fun u a k => ?_, fun s a k => ⟨weil_inclTDual D _ _, ?_⟩,
    fun s t k => weil_both D _ _⟩
  · obtain ⟨l0, ha, hla⟩ := hlam a k
    obtain ⟨m0, hu, hcu⟩ := hch u k
    rw [mpow_eq, weil_def, weil_def, mul_pow, inv_pow, hu, ha, hla, hcu]
    simp only [hom_add, hom_nsmul, q_add_l, q_add_r, q_nsmul_l, q_nsmul_r, spow, tpow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    abel
  · obtain ⟨l0, _, hla⟩ := hlam a k
    exact (modNEq_iff _ _ _ _).mpr ⟨l0, hla⟩

theorem part6 : (∀ (D : UniformizationDatum) (hML : D.M = D.L) (n : Nat),
      (∀ m1 m2 : D.M.carrier, D.q m1 (hML ▸ m2) = D.q m2 (hML ▸ m1)) →
      ∀ (r : TorsionRep D n) (u : DualTorsionRep D n),
        (∀ m : D.M.carrier, u.s.toFun (hML ▸ m) = r.t.toFun m) →
        hML ▸ u.ch = r.lam →
        weilRep D n u r = D.G.one) := by
  intro D hML n _ r u hs hch
  rw [weil_def, ← hch, hs, mul_inv_cancel]
  rfl

theorem solution' : type_of% @OMA.S_mo_481078.main := by
  refine ⟨fun D n => ⟨part1 D n, part2 D n, ⟨fun s r => weil_inclTDual D s r,
    fun s l1 l2 h => evalP D s l1 l2 h, fun s t => weil_both D s t,
    fun u t => weil_inclT D u t⟩, part4 D n⟩, fun D ell => part5 D ell, part6⟩

end OMA.S_mo_481078.Pf

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := OMA.S_mo_481078.Pf.solution'
