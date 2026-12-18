import OMAStatements.S_mo_272861

namespace OMA.S_mo_272861_Proof

open OMA.S_mo_272861

/-! ### Pillar 1: Cartan-Mostow Polar Decomposition & Canonical Weyl Group Isomorphism -/

private lemma grp_mul_left_cancel (G : GroupData) {a b c : G.carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private lemma grp_mul_right_cancel (G : GroupData) {a b c : G.carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private lemma grp_inv_one (G : GroupData) : G.inv G.one = G.one := by
  apply grp_mul_left_cancel G (a := G.one)
  rw [G.mul_inv, G.one_mul]

private lemma grp_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private lemma grp_inv_mul_rev (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.one_mul, G.mul_inv]

private lemma theta_one (C : CartanPolarPair) : C.theta C.G.one = C.G.one := by
  apply grp_mul_left_cancel C.G (a := C.theta C.G.one)
  rw [← C.theta_mul, C.G.one_mul, C.G.mul_one]

private lemma theta_inv (C : CartanPolarPair) (a : C.G.carrier) :
    C.theta (C.G.inv a) = C.G.inv (C.theta a) := by
  apply grp_mul_left_cancel C.G (a := C.theta a)
  rw [← C.theta_mul, C.G.mul_inv, theta_one, C.G.mul_inv]

private lemma polar_unique (C : CartanPolarPair) {k1 p1 k2 p2 : C.G.carrier}
    (hk1 : InK C k1) (hp1 : C.inP p1) (hk2 : InK C k2) (hp2 : C.inP p2)
    (heq : C.G.mul k1 p1 = C.G.mul k2 p2) : k1 = k2 ∧ p1 = p2 := by
  have hsq : C.G.mul p1 p1 = C.G.mul p2 p2 := by
    have h1 : C.G.mul (C.G.inv (C.theta (C.G.mul k1 p1))) (C.G.mul k1 p1) = C.G.mul p1 p1 := by
      rw [C.theta_mul, hk1, C.inP_theta p1 hp1, grp_inv_mul_rev, grp_inv_inv,
          C.G.mul_assoc, ← C.G.mul_assoc (C.G.inv k1) k1, C.G.inv_mul, C.G.one_mul]
    have h2 : C.G.mul (C.G.inv (C.theta (C.G.mul k2 p2))) (C.G.mul k2 p2) = C.G.mul p2 p2 := by
      rw [C.theta_mul, hk2, C.inP_theta p2 hp2, grp_inv_mul_rev, grp_inv_inv,
          C.G.mul_assoc, ← C.G.mul_assoc (C.G.inv k2) k2, C.G.inv_mul, C.G.one_mul]
    rw [← h1, heq, h2]
  have hp : p1 = p2 := C.inP_sq_inj p1 p2 hp1 hp2 hsq
  subst hp
  exact ⟨grp_mul_right_cancel C.G heq, rfl⟩

private lemma normK_sub_normG (C : CartanPolarPair) (k : C.G.carrier) (hk : InNormK C k) :
    InNormG C k :=
  C.normK_preserves_T k hk.1 (fun t ht htk =>
    let h := hk.2 t ⟨ht, htk⟩
    ⟨h.1.1, h.2.1⟩)

private lemma sameCosetTK_iff (C : CartanPolarPair) {k1 k2 : C.G.carrier}
    (hk1 : InNormK C k1) (hk2 : InNormK C k2) :
    SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2 := by
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    show C.theta (C.G.mul (C.G.inv k1) k2) = C.G.mul (C.G.inv k1) k2
    rw [C.theta_mul, theta_inv, hk1.1, hk2.1]

private lemma normG_theta (C : CartanPolarPair) {n : C.G.carrier} (hn : InNormG C n) :
    InNormG C (C.theta n) := by
  intro t ht
  have h1 := hn (C.theta t) (C.inT_theta t ht)
  constructor
  · have heq : C.G.mul (C.G.mul (C.theta n) t) (C.G.inv (C.theta n)) =
        C.theta (C.G.mul (C.G.mul n (C.theta t)) (C.G.inv n)) := by
      rw [C.theta_mul, C.theta_mul, C.theta_invol, theta_inv]
    rw [heq]
    exact C.inT_theta _ h1.1
  · have heq : C.G.mul (C.G.mul (C.G.inv (C.theta n)) t) (C.theta n) =
        C.theta (C.G.mul (C.G.mul (C.G.inv n) (C.theta t)) n) := by
      rw [C.theta_mul, C.theta_mul, C.theta_invol, theta_inv]
    rw [heq]
    exact C.inT_theta _ h1.2

private lemma normG_inv (C : CartanPolarPair) {n : C.G.carrier} (hn : InNormG C n) :
    InNormG C (C.G.inv n) := by
  intro t ht
  have h := hn t ht
  rw [grp_inv_inv]
  exact ⟨h.2, h.1⟩

private lemma normG_mul (C : CartanPolarPair) {n1 n2 : C.G.carrier}
    (h1 : InNormG C n1) (h2 : InNormG C n2) : InNormG C (C.G.mul n1 n2) := by
  intro t ht
  constructor
  · have heq : C.G.mul (C.G.mul (C.G.mul n1 n2) t) (C.G.inv (C.G.mul n1 n2)) =
        C.G.mul (C.G.mul n1 (C.G.mul (C.G.mul n2 t) (C.G.inv n2))) (C.G.inv n1) := by
      rw [grp_inv_mul_rev, C.G.mul_assoc, C.G.mul_assoc, C.G.mul_assoc, C.G.mul_assoc,
          C.G.mul_assoc]
    rw [heq]
    exact (h1 _ (h2 t ht).1).1
  · have heq : C.G.mul (C.G.mul (C.G.inv (C.G.mul n1 n2)) t) (C.G.mul n1 n2) =
        C.G.mul (C.G.mul (C.G.inv n2) (C.G.mul (C.G.mul (C.G.inv n1) t) n1)) n2 := by
      rw [grp_inv_mul_rev, C.G.mul_assoc, C.G.mul_assoc, C.G.mul_assoc, C.G.mul_assoc,
          C.G.mul_assoc]
    rw [heq]
    exact (h2 _ (h1 t ht).2).2

private lemma inT_sub_normG (C : CartanPolarPair) {t : C.G.carrier} (ht : C.inT t) :
    InNormG C t := by
  intro s hs
  exact ⟨C.inT_mul _ _ (C.inT_mul _ _ ht hs) (C.inT_inv _ ht),
         C.inT_mul _ _ (C.inT_mul _ _ (C.inT_inv _ ht) hs) ht⟩

private lemma normG_polar (C : CartanPolarPair) (n : C.G.carrier) (hn : InNormG C n) :
    ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧ n = C.G.mul k p ∧ SameCosetT C n k := by
  rcases C.polar_exists n with ⟨k, p, hk, hp, hnp⟩
  have hpsq : C.G.mul p p = C.G.mul (C.G.inv (C.theta n)) n := by
    rw [hnp, C.theta_mul, hk, C.inP_theta p hp, grp_inv_mul_rev, grp_inv_inv,
        C.G.mul_assoc, ← C.G.mul_assoc (C.G.inv k) k, C.G.inv_mul, C.G.one_mul]
  have hpsq_norm : InNormG C (C.G.mul p p) := by
    rw [hpsq]
    exact normG_mul C (normG_inv C (normG_theta C hn)) hn
  have hpT : C.inT p := C.pos_norm_in_T p hp hpsq_norm
  have hk_eq : k = C.G.mul n (C.G.inv p) := by
    rw [hnp, C.G.mul_assoc, C.G.mul_inv, C.G.mul_one]
  have hk_normG : InNormG C k := by
    rw [hk_eq]
    exact normG_mul C hn (inT_sub_normG C (C.inT_inv p hpT))
  have hk_normK : InNormK C k := by
    refine ⟨hk, fun t ht => ?_⟩
    have h := hk_normG t ht.1
    refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
    · show C.theta (C.G.mul (C.G.mul k t) (C.G.inv k)) = C.G.mul (C.G.mul k t) (C.G.inv k)
      rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]
    · show C.theta (C.G.mul (C.G.mul (C.G.inv k) t) k) = C.G.mul (C.G.mul (C.G.inv k) t) k
      rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]
  have hcoset : SameCosetT C n k := by
    show C.inT (C.G.mul (C.G.inv n) k)
    rw [hk_eq, ← C.G.mul_assoc, C.G.inv_mul, C.G.one_mul]
    exact C.inT_inv p hpT
  exact ⟨k, p, hk_normK, hp, hpT, hnp, hcoset⟩

private lemma normK_mul (C : CartanPolarPair) {k1 k2 : C.G.carrier}
    (h1 : InNormK C k1) (h2 : InNormK C k2) : InNormK C (C.G.mul k1 k2) := by
  have hk : InK C (C.G.mul k1 k2) := by
    show C.theta (C.G.mul k1 k2) = C.G.mul k1 k2
    rw [C.theta_mul, h1.1, h2.1]
  have hng : InNormG C (C.G.mul k1 k2) :=
    normG_mul C (normK_sub_normG C k1 h1) (normK_sub_normG C k2 h2)
  refine ⟨hk, fun t ht => ?_⟩
  have h := hng t ht.1
  refine ⟨⟨h.1, ?_⟩, ⟨h.2, ?_⟩⟩
  · show C.theta (C.G.mul (C.G.mul (C.G.mul k1 k2) t) (C.G.inv (C.G.mul k1 k2))) = _
    rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]
  · show C.theta (C.G.mul (C.G.mul (C.G.inv (C.G.mul k1 k2)) t) (C.G.mul k1 k2)) = _
    rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]

private lemma sameCosetT_mul (C : CartanPolarPair) {n1 n2 k1 k2 : C.G.carrier}
    (_hn1 : InNormG C n1) (hn2 : InNormG C n2) (_hk1 : InNormK C k1) (_hk2 : InNormK C k2)
    (h1 : SameCosetT C n1 k1) (h2 : SameCosetT C n2 k2) :
    SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2) := by
  show C.inT (C.G.mul (C.G.inv (C.G.mul n1 n2)) (C.G.mul k1 k2))
  have heq : C.G.mul (C.G.inv (C.G.mul n1 n2)) (C.G.mul k1 k2) =
      C.G.mul (C.G.mul (C.G.mul (C.G.inv n2) (C.G.mul (C.G.inv n1) k1)) n2)
        (C.G.mul (C.G.inv n2) k2) := by
    rw [grp_inv_mul_rev]
    rw [C.G.mul_assoc (C.G.mul (C.G.inv n2) (C.G.mul (C.G.inv n1) k1)) n2,
        ← C.G.mul_assoc n2 (C.G.inv n2) k2, C.G.mul_inv, C.G.one_mul,
        C.G.mul_assoc, C.G.mul_assoc, C.G.mul_assoc]
  rw [heq]
  exact C.inT_mul _ _ (hn2 _ h1).2 h2

/-! ### Pillar 2: Compact Transfer & Complex Reductive Reduction -/

private lemma finSumQ_const {A : GradedQAlg} {d : Nat} (n : Nat) (y : A.deg d) :
    finSumQ (fun _ : Fin n => y) = A.smul d (n : Rat) y := by
  induction n with
  | zero =>
    simp only [finSumQ]
    change A.zero d = A.smul d 0 y
    exact (A.zero_smul d y).symm
  | succ m ih =>
    simp only [finSumQ, ih]
    have h1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp
    rw [h1, A.add_smul, A.one_smul]

private lemma compact_transfer_inj (D : CompactTransferData) (d : Nat)
    (x1 x2 : D.HBK.deg d) (h : D.rhoK.toFun d x1 = D.rhoK.toFun d x2) : x1 = x2 := by
  have h1 := congrArg (D.tau d) h
  rw [D.tau_rho, D.tau_rho] at h1
  have h2 := congrArg (D.HBK.smul d ((D.WK.card : Rat)⁻¹)) h1
  rw [← D.HBK.smul_mul, ← D.HBK.smul_mul] at h2
  have hne : (D.WK.card : Rat) ≠ 0 := by
    intro hc
    have hpos := D.WK.card_pos
    have : D.WK.card = 0 := by exact_mod_cast hc
    omega
  rw [Rat.inv_mul_cancel _ hne, D.HBK.one_smul, D.HBK.one_smul] at h2
  exact h2

private lemma compact_transfer_img (D : CompactTransferData) (d : Nat) (y : D.HBTK.deg d) :
    (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact D.rho_inv d x
  · intro hy
    refine ⟨D.HBK.smul d ((D.WK.card : Rat)⁻¹) (D.tau d y), ?_⟩
    rw [D.rhoK.map_smul, D.rho_tau]
    have hfun : (fun w : Fin D.WK.card => D.actK.act d w y) = (fun _ => y) :=
      funext fun w => hy w
    rw [hfun, finSumQ_const, ← D.HBTK.smul_mul]
    have hne : (D.WK.card : Rat) ≠ 0 := by
      intro hc
      have hpos := D.WK.card_pos
      have : D.WK.card = 0 := by exact_mod_cast hc
      omega
    rw [Rat.inv_mul_cancel _ hne, D.HBTK.one_smul]

private lemma reductive_retraction_inj {D : CompactTransferData} (R : ReductiveRetraction D)
    (d : Nat) (x1 x2 : R.HBG.deg d) (h : R.rhoG.toFun d x1 = R.rhoG.toFun d x2) : x1 = x2 := by
  have h1 := congrArg (R.alphaT.toFun d) h
  rw [R.comm_sq, R.comm_sq] at h1
  have h2 := compact_transfer_inj D d _ _ h1
  have h3 := congrArg (R.alphaGInv.toFun d) h2
  rw [R.alphaG_left, R.alphaG_left] at h3
  exact h3

private lemma reductive_retraction_img {D : CompactTransferData} (R : ReductiveRetraction D)
    (d : Nat) (y : R.HBT.deg d) :
    (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y := by
  constructor
  · rintro ⟨x, rfl⟩ w
    have h : R.alphaT.toFun d (R.actG.act d w (R.rhoG.toFun d x)) =
        R.alphaT.toFun d (R.rhoG.toFun d x) := by
      rw [← R.isoW_right w, R.alphaT_equiv, R.comm_sq]
      exact D.rho_inv d (R.alphaG.toFun d x) (R.isoWInv w)
    have h' := congrArg (R.alphaTInv.toFun d) h
    rw [R.alphaT_left, R.alphaT_left] at h'
    exact h'
  · intro hy
    have hyK : IsWInvariant D.actK (R.alphaT.toFun d y) := by
      intro w
      rw [← R.alphaT_equiv, hy (R.isoW w)]
    rcases (compact_transfer_img D d (R.alphaT.toFun d y)).mpr hyK with ⟨xK, hxK⟩
    refine ⟨R.alphaGInv.toFun d xK, ?_⟩
    have h := congrArg (R.alphaTInv.toFun d) (by
      rw [R.comm_sq, R.alphaG_right, hxK] :
      R.alphaT.toFun d (R.rhoG.toFun d (R.alphaGInv.toFun d xK)) = R.alphaT.toFun d y)
    rw [R.alphaT_left, R.alphaT_left] at h
    exact h

/-! ### Pillar 3a: Concrete `CartanPolarPair` on `Monom2` -/

private lemma monom2_ext {a b : Monom2} (hs : a.swap = b.swap) (h1 : a.d1 = b.d1) (h2 : a.d2 = b.d2) :
    a = b := by
  cases a; cases b; simp only [Monom2.mk.injEq]; exact ⟨hs, h1, h2⟩

private def monom2GroupData : GroupData where
  carrier := Monom2
  one := monom2One
  mul := monom2Mul
  inv := monom2Inv
  mul_assoc := fun a b c => by
    rcases a with ⟨sa, a1, a2, _, _⟩
    rcases b with ⟨sb, b1, b2, _, _⟩
    rcases c with ⟨sc, c1, c2, _, _⟩
    apply monom2_ext
    · cases sa <;> cases sb <;> cases sc <;> rfl
    · cases sa <;> cases sb <;> simp [monom2Mul, Rat.mul_assoc]
    · cases sa <;> cases sb <;> simp [monom2Mul, Rat.mul_assoc]
  one_mul := fun a => by
    apply monom2_ext <;> simp [monom2Mul, monom2One]
  mul_one := fun a => by
    rcases a with ⟨sa, a1, a2, _, _⟩
    apply monom2_ext <;> cases sa <;> simp [monom2Mul, monom2One]
  inv_mul := fun a => by
    rcases a with ⟨sa, a1, a2, ha1, ha2⟩
    apply monom2_ext
    · cases sa <;> rfl
    · cases sa <;> simp [monom2Mul, monom2Inv, monom2One, Rat.inv_mul_cancel _ ha1,
        Rat.inv_mul_cancel _ ha2]
    · cases sa <;> simp [monom2Mul, monom2Inv, monom2One, Rat.inv_mul_cancel _ ha1,
        Rat.inv_mul_cancel _ ha2]
  mul_inv := fun a => by
    rcases a with ⟨sa, a1, a2, ha1, ha2⟩
    apply monom2_ext
    · cases sa <;> rfl
    · cases sa <;> simp [monom2Mul, monom2Inv, monom2One, Rat.mul_inv_cancel _ ha1,
        Rat.mul_inv_cancel _ ha2]
    · cases sa <;> simp [monom2Mul, monom2Inv, monom2One, Rat.mul_inv_cancel _ ha1,
        Rat.mul_inv_cancel _ ha2]

private lemma rat_mul_inv_rev (a b : Rat) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := by
        intro h
        have h1 := congrArg (· * b⁻¹) h
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.zero_mul] at h1
        exact ha h1
      have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
        rw [Rat.mul_assoc, ← Rat.mul_assoc b a⁻¹, Rat.mul_comm b a⁻¹,
            Rat.mul_assoc a⁻¹, Rat.mul_inv_cancel _ hb, Rat.mul_one, Rat.mul_inv_cancel _ ha]
      have h2 := congrArg ((a * b)⁻¹ * ·) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm

private lemma rat_pos_sq_inj {p q : Rat} (hp : 0 < p) (hq : 0 < q) (h : p * p = q * q) : p = q := by
  have h1 : (p - q) * (p + q) = 0 := by
    have : (p - q) * (p + q) = p * p - q * q := by
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.mul_add, Rat.mul_add, Rat.mul_comm q p]
      rw [Rat.neg_add]
      rw [Rat.add_assoc (p * p), ← Rat.add_assoc (p * q) (-(p * q)),
          Rat.add_neg_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
    rw [this, h, Rat.sub_self]
  have hpq : p + q ≠ 0 := by
    intro hc
    have hpos : 0 < p + q := by
      have hq' := (Rat.add_lt_add_left (c := p)).mpr hq
      rw [Rat.add_zero] at hq'
      exact Std.lt_trans hp hq'
    rw [hc] at hpos
    exact Rat.lt_irrefl hpos
  have h2 := congrArg (· * (p + q)⁻¹) h1
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hpq, Rat.mul_one, Rat.zero_mul] at h2
  have h3 := congrArg (· + q) h2
  rw [Rat.sub_add_cancel, Rat.zero_add] at h3
  exact h3

private def gl2MonomialPair : CartanPolarPair where
  G := monom2GroupData
  theta := monom2Theta
  theta_mul := fun a b => by
    rcases a with ⟨sa, a1, a2, _, _⟩
    apply monom2_ext
    · rfl
    · cases sa <;> simp [monom2GroupData, monom2Theta, monom2Mul, rat_mul_inv_rev]
    · cases sa <;> simp [monom2GroupData, monom2Theta, monom2Mul, rat_mul_inv_rev]
  theta_invol := fun a => by
    apply monom2_ext <;> simp [monom2Theta, Rat.inv_inv]
  inP := fun a => a.swap = false ∧ 0 < a.d1 ∧ 0 < a.d2
  inP_one := ⟨rfl, by decide, by decide⟩
  inP_theta := fun p hp => by
    apply monom2_ext
    · rfl
    · simp [monom2GroupData, monom2Theta, monom2Inv, hp.1]
    · simp [monom2GroupData, monom2Theta, monom2Inv, hp.1]
  inP_sq_inj := fun p q hp hq hsq => by
    apply monom2_ext
    · exact hp.1.trans hq.1.symm
    · have h1 := congrArg Monom2.d1 hsq
      simp only [monom2GroupData, monom2Mul, hp.1, hq.1, Bool.false_eq_true, ↓reduceIte] at h1
      exact rat_pos_sq_inj hp.2.1 hq.2.1 h1
    · have h2 := congrArg Monom2.d2 hsq
      simp only [monom2GroupData, monom2Mul, hp.1, hq.1, Bool.false_eq_true, ↓reduceIte] at h2
      exact rat_pos_sq_inj hp.2.2 hq.2.2 h2
  polar_exists := fun g => by
    let s1 : Rat := if 0 < g.d1 then 1 else -1
    let s2 : Rat := if 0 < g.d2 then 1 else -1
    let a1 : Rat := if 0 < g.d1 then g.d1 else -g.d1
    let a2 : Rat := if 0 < g.d2 then g.d2 else -g.d2
    have hneg_pos : ∀ q : Rat, q ≠ 0 → ¬(0 < q) → 0 < -q := by
      intro q hne hnot
      have hle : q ≤ 0 := Rat.not_lt.mp hnot
      have hlt : q < 0 := by
        rcases Rat.le_iff_lt_or_eq.mp hle with h | h
        · exact h
        · exact absurd h hne
      have hadd := Rat.add_lt_add_right (c := -q) |>.mpr hlt
      rw [Rat.add_neg_cancel, Rat.zero_add] at hadd
      exact hadd
    have ha1_pos : 0 < a1 := by
      dsimp only [a1]
      by_cases h : 0 < g.d1
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact hneg_pos g.d1 g.d1_ne h
    have ha2_pos : 0 < a2 := by
      dsimp only [a2]
      by_cases h : 0 < g.d2
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact hneg_pos g.d2 g.d2_ne h
    have hneg1_ne : (-1 : Rat) ≠ 0 := by
      intro h; have := congrArg Rat.num h; cases this
    have hinv1 : (1 : Rat)⁻¹ = 1 := by
      have h := Rat.mul_inv_cancel (1 : Rat) (by intro h; cases h)
      rw [Rat.one_mul] at h; exact h
    have hinv_neg1 : (-1 : Rat)⁻¹ = -1 := by
      have h := Rat.mul_inv_cancel (-1 : Rat) hneg1_ne
      rw [Rat.neg_mul, Rat.one_mul] at h
      have h2 := congrArg (fun x : Rat => -x) h
      simp only [Rat.neg_neg] at h2
      exact h2
    have hs1_ne : s1 ≠ 0 := by
      dsimp only [s1]; by_cases h : 0 < g.d1 <;> simp [h, hneg1_ne]
    have hs2_ne : s2 ≠ 0 := by
      dsimp only [s2]; by_cases h : 0 < g.d2 <;> simp [h, hneg1_ne]
    have ha1_ne : a1 ≠ 0 := fun h => by rw [h] at ha1_pos; exact Rat.lt_irrefl ha1_pos
    have ha2_ne : a2 ≠ 0 := fun h => by rw [h] at ha2_pos; exact Rat.lt_irrefl ha2_pos
    let k : Monom2 := ⟨g.swap, s1, s2, hs1_ne, hs2_ne⟩
    let p : Monom2 :=
      ⟨false, if g.swap then a2 else a1, if g.swap then a1 else a2,
       by cases g.swap <;> assumption, by cases g.swap <;> assumption⟩
    refine ⟨k, p, ?_, ?_, ?_⟩
    · apply monom2_ext
      · rfl
      · dsimp only [k, monom2Theta, s1]; by_cases h : 0 < g.d1 <;> simp [h, hinv1, hinv_neg1]
      · dsimp only [k, monom2Theta, s2]; by_cases h : 0 < g.d2 <;> simp [h, hinv1, hinv_neg1]
    · refine ⟨rfl, ?_, ?_⟩
      · dsimp only [p]; cases g.swap <;> assumption
      · dsimp only [p]; cases g.swap <;> assumption
    · apply monom2_ext
      · dsimp only [monom2GroupData, monom2Mul, k, p]; cases g.swap <;> rfl
      · dsimp only [monom2GroupData, monom2Mul, k, p, s1, a1]
        cases g.swap <;> by_cases h : 0 < g.d1 <;>
          simp [h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
      · dsimp only [monom2GroupData, monom2Mul, k, p, s2, a2]
        cases g.swap <;> by_cases h : 0 < g.d2 <;>
          simp [h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  inT := fun a => a.swap = false
  inT_one := rfl
  inT_mul := fun a b ha hb => by simp [monom2GroupData, monom2Mul, ha, hb]
  inT_inv := fun a ha => ha
  inT_theta := fun t ht => ht
  normK_preserves_T := fun k _ _ t ht => by
    constructor <;> cases k.swap <;> simp [monom2GroupData, monom2Mul, monom2Inv, ht]
  pos_norm_in_T := fun _ hp _ => hp.1

/-! ### Pillar 3b: Chern-Root Splitting `chernSplit d : ChernPoly2 d → HomogPoly2 d` -/

private lemma finSumRat_zero (n : Nat) : finSumRat (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [finSumRat, ih, Rat.add_zero]

private lemma finSumRat_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    finSumRat f = finSumRat g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSumRat, h]

private lemma finSumRat_add {n : Nat} (f g : Fin n → Rat) :
    finSumRat (fun i => f i + g i) = finSumRat f + finSumRat g := by
  induction n with
  | zero => simp [finSumRat, Rat.add_zero]
  | succ m ih =>
    simp only [finSumRat, ih]
    rw [Rat.add_assoc (finSumRat (fun i : Fin m => f _)),
        ← Rat.add_assoc (finSumRat (fun i : Fin m => g _)) (f _),
        Rat.add_comm (finSumRat (fun i : Fin m => g _)) (f _),
        Rat.add_assoc (f _), ← Rat.add_assoc (finSumRat (fun i : Fin m => f _))]

private lemma finSumRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSumRat (fun i => c * f i) = c * finSumRat f := by
  induction n with
  | zero => simp [finSumRat]
  | succ m ih => simp only [finSumRat, ih, Rat.mul_add]

private lemma finSumRat_single {n : Nat} (f : Fin n → Rat) (k : Fin n)
    (h : ∀ i : Fin n, i ≠ k → f i = 0) : finSumRat f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSumRat]
    by_cases hk : k.val = m
    · have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hk'
      have hzero : finSumRat (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [← finSumRat_zero m]
        apply finSumRat_congr
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      rw [hzero, Rat.zero_add]
    · have hlt : k.val < m := by have := k.isLt; omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
        apply h
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      rw [hlast, Rat.add_zero]
      exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hlt⟩ (fun i hi => by
        apply h
        intro heq
        apply hi
        apply Fin.ext
        have hval := congrArg Fin.val heq
        exact hval)

private lemma finSumRat_rev {n : Nat} (f : Fin n → Rat) :
    finSumRat (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) = finSumRat f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsplit : ∀ (m : Nat) (g : Fin (m + 1) → Rat),
        finSumRat g = g ⟨0, Nat.zero_lt_succ m⟩ +
          finSumRat (fun i : Fin m => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro m
      induction m with
      | zero => intro g; simp [finSumRat, Rat.zero_add, Rat.add_zero]
      | succ l ihl =>
        intro g
        change finSumRat (fun j : Fin (l + 1) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
            g ⟨l + 1, Nat.lt_succ_self (l + 1)⟩ =
          g ⟨0, Nat.zero_lt_succ (l + 1)⟩ +
            (finSumRat (fun i : Fin l => g ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩) +
              g ⟨l + 1, Nat.lt_succ_self (l + 1)⟩)
        rw [ihl (fun j : Fin (l + 1) => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), Rat.add_assoc]
    rw [hsplit m (fun i : Fin (m + 1) => f ⟨m + 1 - 1 - i.val, by omega⟩)]
    have h0 : f ⟨m + 1 - 1 - 0, by omega⟩ = f ⟨m, Nat.lt_succ_self m⟩ := by
      congr 1
    rw [h0, Rat.add_comm]
    change (finSumRat fun i : Fin m => f ⟨m + 1 - 1 - (i.val + 1), by omega⟩) + f ⟨m, Nat.lt_succ_self m⟩ =
      (finSumRat fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩
    congr 1
    rw [← ih (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    apply finSumRat_congr
    intro i
    congr 1; apply Fin.ext; dsimp only; omega

private lemma poly2Mul_swap {d1 d2 : Nat} (f : HomogPoly2 d1) (g : HomogPoly2 d2) :
    poly2Swap (poly2Mul f g) = poly2Mul (poly2Swap f) (poly2Swap g) := by
  funext k
  unfold poly2Swap poly2Mul
  rw [← finSumRat_rev]
  apply finSumRat_congr
  intro i
  dsimp only
  by_cases h : i.val ≤ k.val ∧ k.val - i.val < d2 + 1
  · have h' : d1 + 1 - 1 - i.val ≤ d1 + d2 - k.val ∧
        d1 + d2 - k.val - (d1 + 1 - 1 - i.val) < d2 + 1 := by omega
    rw [dif_pos h', dif_pos h]
    have h1 : f ⟨d1 + 1 - 1 - i.val, by omega⟩ = f ⟨d1 - i.val, by omega⟩ := by
      congr 1
    have h2 : g ⟨d1 + d2 - k.val - (d1 + 1 - 1 - i.val), by omega⟩ =
        g ⟨d2 - (k.val - i.val), by omega⟩ := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [h1, h2]
  · have h' : ¬(d1 + 1 - 1 - i.val ≤ d1 + d2 - k.val ∧
        d1 + d2 - k.val - (d1 + 1 - 1 - i.val) < d2 + 1) := by omega
    rw [dif_neg h', dif_neg h]

private lemma poly2C1Pow_zero_coeff (a : Nat) : poly2C1Pow a ⟨0, Nat.zero_lt_succ a⟩ = 1 := by
  induction a with
  | zero => rfl
  | succ m ih =>
    unfold poly2C1Pow poly2Mul
    rw [finSumRat_single _ ⟨0, Nat.zero_lt_succ m⟩]
    · dsimp only
      rw [dif_pos (by omega)]
      simp only [poly2C1, Rat.mul_one]
      exact ih
    · intro i hi
      have hgt : 0 < i.val := by
        cases h : i.val
        · exact absurd (Fin.ext h) hi
        · omega
      have hnot : ¬(i.val ≤ 0 ∧ 0 - i.val < 2) := by omega
      dsimp only
      rw [dif_neg hnot]

private lemma poly2C1Pow_swap (a : Nat) : poly2Swap (poly2C1Pow a) = poly2C1Pow a := by
  induction a with
  | zero => funext i; rfl
  | succ m ih =>
    unfold poly2C1Pow
    rw [poly2Mul_swap, ih]
    have hc1 : poly2Swap poly2C1 = poly2C1 := funext fun _ => rfl
    rw [hc1]

private lemma poly2MulC2_apply {d : Nat} (f : HomogPoly2 d) (k : Fin (d + 2 + 1)) :
    poly2MulC2 f k = if h : 1 ≤ k.val ∧ k.val ≤ d + 1 then f ⟨k.val - 1, by omega⟩ else 0 := by
  unfold poly2MulC2 poly2Mul poly2C2
  by_cases h : 1 ≤ k.val ∧ k.val ≤ d + 1
  · rw [dif_pos h]
    rw [finSumRat_single _ ⟨k.val - 1, by omega⟩]
    · dsimp only
      have hcond : k.val - 1 ≤ k.val ∧ k.val - (k.val - 1) < 2 + 1 := by omega
      rw [dif_pos hcond]
      have h1 : k.val - (k.val - 1) = 1 := by omega
      rw [if_pos h1, Rat.mul_one]
    · intro i hi
      dsimp only
      by_cases hc : i.val ≤ k.val ∧ k.val - i.val < 2 + 1
      · rw [dif_pos hc]
        have hne : k.val - i.val ≠ 1 := by
          intro heq
          apply hi
          apply Fin.ext
          dsimp only
          omega
        rw [if_neg hne, Rat.mul_zero]
      · rw [dif_neg hc]
  · rw [dif_neg h]
    refine Eq.trans ?_ (finSumRat_zero (d + 1))
    apply finSumRat_congr
    intro i
    dsimp only
    by_cases hc : i.val ≤ k.val ∧ k.val - i.val < 2 + 1
    · rw [dif_pos hc]
      have hne : k.val - i.val ≠ 1 := by
        have := i.isLt
        omega
      rw [if_neg hne, Rat.mul_zero]
    · rw [dif_neg hc]

private lemma poly2ChernMonom_lt (a b : Nat) (i : Fin (a + 2 * b + 1)) (hi : i.val < b) :
    poly2ChernMonom a b i = 0 := by
  induction b with
  | zero => omega
  | succ m ih =>
    unfold poly2ChernMonom
    rw [poly2MulC2_apply]
    split
    · exact ih ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
    · rfl

private lemma poly2ChernMonom_diag (a b : Nat) :
    poly2ChernMonom a b ⟨b, by omega⟩ = 1 := by
  induction b with
  | zero => exact poly2C1Pow_zero_coeff a
  | succ m ih =>
    unfold poly2ChernMonom
    rw [poly2MulC2_apply]
    split
    · exact ih
    · exfalso
      rename_i hnot
      have h1 : 1 ≤ m + 1 := by omega
      have h2 : m + 1 ≤ a + 2 * m + 1 := by omega
      exact hnot ⟨h1, h2⟩

private lemma poly2ChernMonom_swap (a b : Nat) :
    poly2Swap (poly2ChernMonom a b) = poly2ChernMonom a b := by
  induction b with
  | zero => exact poly2C1Pow_swap a
  | succ m ih =>
    unfold poly2ChernMonom poly2MulC2
    rw [poly2Mul_swap, ih]
    have hc2 : poly2Swap poly2C2 = poly2C2 := by
      funext i
      unfold poly2Swap poly2C2
      have : (2 - i.val = 1) ↔ (i.val = 1) := by omega
      by_cases h : i.val = 1
      · simp [h]
      · simp [h, show 2 - i.val ≠ 1 by omega]
    rw [hc2]

private lemma chernBasis_lt (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) (hi : i.val < j.val) :
    chernBasisInPoly2 d j i = 0 :=
  poly2ChernMonom_lt (d - 2 * j.val) j.val ⟨i.val, by omega⟩ hi

private lemma chernBasis_diag (d : Nat) (j : Fin (d / 2 + 1)) :
    chernBasisInPoly2 d j ⟨j.val, by omega⟩ = 1 :=
  poly2ChernMonom_diag (d - 2 * j.val) j.val

private lemma chernBasis_swap (d : Nat) (j : Fin (d / 2 + 1)) :
    poly2Swap (chernBasisInPoly2 d j) = chernBasisInPoly2 d j := by
  funext i
  have h := congrFun (poly2ChernMonom_swap (d - 2 * j.val) j.val) ⟨i.val, by omega⟩
  unfold poly2Swap at h ⊢
  unfold chernBasisInPoly2
  have heq : d - 2 * j.val + 2 * j.val - i.val = d - i.val := by omega
  simpa only [heq] using h

private lemma finSumRat_split_prefix {n : Nat} (f : Fin n → Rat) (k : Nat) (hk : k < n)
    (hzero : ∀ j : Fin n, k < j.val → f j = 0) :
    finSumRat f =
      finSumRat (fun j : Fin k => f ⟨j.val, Nat.lt_trans j.isLt hk⟩) + f ⟨k, hk⟩ := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [finSumRat]
    by_cases hkm : k = m
    · subst hkm
      rfl
    · have hlt : k < m := by omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hzero ⟨m, Nat.lt_succ_self m⟩ hlt
      rw [hlast, Rat.add_zero]
      exact ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hlt
        (fun j hj => hzero ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hj)

private lemma chernSplit_apply_le (d : Nat) (p : ChernPoly2 d) (k : Nat) (hk : k < d / 2 + 1) :
    chernSplit d p ⟨k, by omega⟩ =
      finSumRat (fun j : Fin k => p ⟨j.val, Nat.lt_trans j.isLt hk⟩ *
        chernBasisInPoly2 d ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, by omega⟩) +
      p ⟨k, hk⟩ := by
  unfold chernSplit
  rw [finSumRat_split_prefix _ k hk]
  · rw [chernBasis_diag d ⟨k, hk⟩, Rat.mul_one]
  · intro j hj
    rw [chernBasis_lt d j ⟨k, by omega⟩ hj, Rat.mul_zero]

private lemma chernSplit_inj (d : Nat) (p1 p2 : ChernPoly2 d)
    (h : chernSplit d p1 = chernSplit d p2) : p1 = p2 := by
  funext ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hk_eq := congrFun h ⟨k, by omega⟩
    rw [chernSplit_apply_le d p1 k hk, chernSplit_apply_le d p2 k hk] at hk_eq
    have hpref : finSumRat (fun j : Fin k => p1 ⟨j.val, Nat.lt_trans j.isLt hk⟩ *
          chernBasisInPoly2 d ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, by omega⟩) =
        finSumRat (fun j : Fin k => p2 ⟨j.val, Nat.lt_trans j.isLt hk⟩ *
          chernBasisInPoly2 d ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, by omega⟩) := by
      apply finSumRat_congr
      intro j
      rw [ih j.val j.isLt (Nat.lt_trans j.isLt hk)]
    rw [hpref] at hk_eq
    have hcancel := congrArg (fun t => t - finSumRat (fun j : Fin k =>
      p2 ⟨j.val, Nat.lt_trans j.isLt hk⟩ *
        chernBasisInPoly2 d ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, by omega⟩)) hk_eq
    rw [Rat.add_comm, Rat.add_sub_cancel, Rat.add_comm, Rat.add_sub_cancel] at hcancel
    exact hcancel

private def invertChernAux (d : Nat) (f : HomogPoly2 d) : (k : Nat) → k < d / 2 + 1 → Rat
  | k, hk =>
    f ⟨k, by omega⟩ -
      finSumRat (fun j : Fin k =>
        invertChernAux d f j.val (Nat.lt_trans j.isLt hk) *
          chernBasisInPoly2 d ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, by omega⟩)
termination_by k => k

private lemma chernSplit_swap (d : Nat) (p : ChernPoly2 d) :
    poly2Swap (chernSplit d p) = chernSplit d p := by
  funext i
  unfold poly2Swap chernSplit
  apply finSumRat_congr
  intro j
  have h := congrFun (chernBasis_swap d j) i
  unfold poly2Swap at h
  rw [h]

private lemma chernSplit_img (d : Nat) (f : HomogPoly2 d) :
    (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f := by
  constructor
  · rintro ⟨p, rfl⟩
    exact chernSplit_swap d p
  · intro hf
    let p : ChernPoly2 d := fun j => invertChernAux d f j.val j.isLt
    have hle : ∀ (k : Nat) (hk : k < d / 2 + 1), chernSplit d p ⟨k, by omega⟩ = f ⟨k, by omega⟩ := by
      intro k hk
      rw [chernSplit_apply_le d p k hk]
      dsimp only [p]
      rw [invertChernAux.eq_def]
      rw [Rat.add_comm, Rat.sub_add_cancel]
    refine ⟨p, funext fun i => ?_⟩
    by_cases hi : i.val < d / 2 + 1
    · exact hle i.val hi
    · have hrev : d - i.val < d / 2 + 1 := by omega
      have h1 := congrFun (chernSplit_swap d p) i
      have h2 := congrFun hf i
      unfold poly2Swap at h1 h2
      rw [← h1, ← h2]
      exact hle (d - i.val) hrev

/-! ### Pillar 3c: Concrete `CompactTransferData` and `ReductiveRetraction` for `GL_2` -/

private def finGrp2 : FinGrp where
  card := 2
  card_pos := by decide
  one := ⟨0, by decide⟩
  mul := fun a b => if a.val = b.val then ⟨0, by decide⟩ else ⟨1, by decide⟩
  inv := fun a => a
  mul_assoc := fun a b c => by revert a b c; decide
  one_mul := fun a => by revert a; decide
  mul_one := fun a => by revert a; decide
  inv_mul := fun a => by revert a; decide
  mul_inv := fun a => by revert a; decide

private def homogPoly2Alg : GradedQAlg where
  deg := HomogPoly2
  zero := fun _ _ => 0
  add := fun _ f g i => f i + g i
  neg := fun _ f i => -f i
  smul := fun _ q f i => q * f i
  one := fun _ => 1
  mul := poly2Mul
  add_comm := fun _ f g => funext fun i => Rat.add_comm (f i) (g i)
  add_assoc := fun _ f g h => funext fun i => Rat.add_assoc (f i) (g i) (h i)
  zero_add := fun _ f => funext fun i => Rat.zero_add (f i)
  add_neg_cancel := fun _ f => funext fun i => Rat.add_neg_cancel (f i)
  smul_add := fun _ q f g => funext fun i => Rat.mul_add q (f i) (g i)
  add_smul := fun _ q r f => funext fun i => Rat.add_mul q r (f i)
  smul_mul := fun _ q r f => funext fun i => Rat.mul_assoc q r (f i)
  one_smul := fun _ f => funext fun i => Rat.one_mul (f i)
  zero_smul := fun _ f => funext fun i => Rat.zero_mul (f i)

private lemma poly2Swap_invol {d : Nat} (f : HomogPoly2 d) : poly2Swap (poly2Swap f) = f := by
  funext i
  unfold poly2Swap
  congr 1; apply Fin.ext; dsimp only; omega

private def homogPoly2InvAlg : GradedQAlg where
  deg := fun d => { f : HomogPoly2 d // poly2Swap f = f }
  zero := fun _ => ⟨fun _ => 0, funext fun _ => rfl⟩
  add := fun _ f g => ⟨fun i => f.1 i + g.1 i, funext fun i => by
    have hf : f.1 ⟨_ - i.val, _⟩ = f.1 i := congrFun f.2 i
    have hg : g.1 ⟨_ - i.val, _⟩ = g.1 i := congrFun g.2 i
    change f.1 ⟨_ - i.val, _⟩ + g.1 ⟨_ - i.val, _⟩ = f.1 i + g.1 i
    rw [hf, hg]⟩
  neg := fun _ f => ⟨fun i => -f.1 i, funext fun i => by
    have hf : f.1 ⟨_ - i.val, _⟩ = f.1 i := congrFun f.2 i
    change -f.1 ⟨_ - i.val, _⟩ = -f.1 i
    rw [hf]⟩
  smul := fun _ q f => ⟨fun i => q * f.1 i, funext fun i => by
    have hf : f.1 ⟨_ - i.val, _⟩ = f.1 i := congrFun f.2 i
    change q * f.1 ⟨_ - i.val, _⟩ = q * f.1 i
    rw [hf]⟩
  one := ⟨fun _ => 1, funext fun _ => rfl⟩
  mul := fun f g => ⟨poly2Mul f.1 g.1, by rw [poly2Mul_swap, f.2, g.2]⟩
  add_comm := fun _ f g => Subtype.ext (funext fun i => Rat.add_comm (f.1 i) (g.1 i))
  add_assoc := fun _ f g h => Subtype.ext (funext fun i => Rat.add_assoc (f.1 i) (g.1 i) (h.1 i))
  zero_add := fun _ f => Subtype.ext (funext fun i => Rat.zero_add (f.1 i))
  add_neg_cancel := fun _ f => Subtype.ext (funext fun i => Rat.add_neg_cancel (f.1 i))
  smul_add := fun _ q f g => Subtype.ext (funext fun i => Rat.mul_add q (f.1 i) (g.1 i))
  add_smul := fun _ q r f => Subtype.ext (funext fun i => Rat.add_mul q r (f.1 i))
  smul_mul := fun _ q r f => Subtype.ext (funext fun i => Rat.mul_assoc q r (f.1 i))
  one_smul := fun _ f => Subtype.ext (funext fun i => Rat.one_mul (f.1 i))
  zero_smul := fun _ f => Subtype.ext (funext fun i => Rat.zero_mul (f.1 i))

private def gl2Action : GradedWAction finGrp2 homogPoly2Alg where
  act := fun _ w f => if w.val = 0 then f else poly2Swap f
  act_one := fun _ _ => rfl
  act_mul := fun _ w1 w2 f => by
    rcases w1 with ⟨w1, hw1⟩
    rcases w2 with ⟨w2, hw2⟩
    match w1, hw1, w2, hw2 with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => exact (poly2Swap_invol f).symm
  act_add := fun _ w f g => by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | 0, _ => rfl
    | 1, _ => funext i; rfl
  act_smul := fun _ w q f => by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | 0, _ => rfl
    | 1, _ => funext i; rfl
  act_zero := fun _ w => by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | 0, _ => rfl
    | 1, _ => funext i; rfl

private def gl2CompactTransfer : CompactTransferData where
  WK := finGrp2
  HBK := homogPoly2InvAlg
  HBTK := homogPoly2Alg
  actK := gl2Action
  rhoK :=
    { toFun := fun _ x => x.1
      map_zero := fun _ => rfl
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  tau := fun d y =>
    ⟨fun i => y i + poly2Swap y i, funext fun i => by
      have h : y ⟨d - (d - i.val), _⟩ = y i := congrFun (poly2Swap_invol y) i
      change y ⟨d - i.val, _⟩ + y ⟨d - (d - i.val), _⟩ = y i + y ⟨d - i.val, _⟩
      rw [h, Rat.add_comm]⟩
  tau_smul := fun _ q y => Subtype.ext (funext fun i => by
    change q * y i + q * y _ = q * (y i + y _)
    rw [Rat.mul_add])
  tau_rho := fun _ x => Subtype.ext (funext fun i => by
    have hx := congrFun x.2 i
    unfold poly2Swap at hx
    change x.1 i + x.1 _ = (2 : Rat) * x.1 i
    rw [hx]
    have h2 : (2 : Rat) = 1 + 1 := by
      rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
          show (2 : Rat) = ((2 : Int) : Rat) from rfl, ← Rat.intCast_add]
      rfl
    rw [h2, Rat.add_mul, Rat.one_mul])
  rho_tau := fun _ y => funext fun i => by
    change y i + poly2Swap y i =
      ((0 : Rat) + (if (0 : Nat) = 0 then y else poly2Swap y) i) +
      (if (1 : Nat) = 0 then y else poly2Swap y) i
    simp only [Rat.zero_add]
    rfl
  rho_inv := fun _ x w => by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | 0, _ => rfl
    | 1, _ => exact x.2

private def idGradedHom (A : GradedQAlg) : GradedQAlgHom A A where
  toFun := fun _ x => x
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

private def gl2Retraction : ReductiveRetraction gl2CompactTransfer where
  WG := finGrp2
  HBG := homogPoly2InvAlg
  HBT := homogPoly2Alg
  actG := gl2Action
  rhoG := gl2CompactTransfer.rhoK
  isoW := id
  isoWInv := id
  isoW_left := fun _ => rfl
  isoW_right := fun _ => rfl
  alphaG := idGradedHom homogPoly2InvAlg
  alphaGInv := idGradedHom homogPoly2InvAlg
  alphaG_left := fun _ _ => rfl
  alphaG_right := fun _ _ => rfl
  alphaT := idGradedHom homogPoly2Alg
  alphaTInv := idGradedHom homogPoly2Alg
  alphaT_left := fun _ _ => rfl
  alphaT_right := fun _ _ => rfl
  comm_sq := fun _ _ => rfl
  alphaT_equiv := fun _ _ _ => rfl

private lemma rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by intro h; cases h)
  rw [Rat.one_mul] at h
  exact h

end OMA.S_mo_272861_Proof

theorem OMA.solution : type_of% @OMA.S_mo_272861.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C
    exact ⟨fun _ _ _ _ => OMA.S_mo_272861_Proof.polar_unique C,
      OMA.S_mo_272861_Proof.normK_sub_normG C,
      fun _ _ => OMA.S_mo_272861_Proof.sameCosetTK_iff C,
      OMA.S_mo_272861_Proof.normG_polar C,
      fun _ _ => OMA.S_mo_272861_Proof.normK_mul C,
      fun _ _ _ _ => OMA.S_mo_272861_Proof.sameCosetT_mul C⟩
  · intro D
    exact ⟨OMA.S_mo_272861_Proof.compact_transfer_inj D,
      OMA.S_mo_272861_Proof.compact_transfer_img D,
      fun R => ⟨OMA.S_mo_272861_Proof.reductive_retraction_inj R,
                OMA.S_mo_272861_Proof.reductive_retraction_img R⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨OMA.S_mo_272861_Proof.gl2MonomialPair, rfl, rfl,
        fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
      · refine ⟨?_, fun t ht => ?_⟩
        · apply OMA.S_mo_272861_Proof.monom2_ext
          · rfl
          · exact OMA.S_mo_272861_Proof.rat_inv_one
          · exact OMA.S_mo_272861_Proof.rat_inv_one
        · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · simp [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                  OMA.S_mo_272861.monom2Mul, OMA.S_mo_272861.monom2Inv,
                  OMA.S_mo_272861.monom2Swap]
            exact ht.1
          · have h1 := congrArg OMA.S_mo_272861.Monom2.d1 ht.2
            have h2 := congrArg OMA.S_mo_272861.Monom2.d2 ht.2
            apply OMA.S_mo_272861_Proof.monom2_ext
            · rfl
            · simpa [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                     OMA.S_mo_272861.monom2Theta, OMA.S_mo_272861.monom2Mul,
                     OMA.S_mo_272861.monom2Inv, OMA.S_mo_272861.monom2Swap,
                     OMA.S_mo_272861_Proof.rat_inv_one, Rat.mul_one, Rat.one_mul, ht.1] using h2
            · simpa [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                     OMA.S_mo_272861.monom2Theta, OMA.S_mo_272861.monom2Mul,
                     OMA.S_mo_272861.monom2Inv, OMA.S_mo_272861.monom2Swap,
                     OMA.S_mo_272861_Proof.rat_inv_one, Rat.mul_one, Rat.one_mul, ht.1] using h1
          · simp [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                  OMA.S_mo_272861.monom2Mul, OMA.S_mo_272861.monom2Inv,
                  OMA.S_mo_272861.monom2Swap]
            exact ht.1
          · have h1 := congrArg OMA.S_mo_272861.Monom2.d1 ht.2
            have h2 := congrArg OMA.S_mo_272861.Monom2.d2 ht.2
            apply OMA.S_mo_272861_Proof.monom2_ext
            · rfl
            · simpa [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                     OMA.S_mo_272861.monom2Theta, OMA.S_mo_272861.monom2Mul,
                     OMA.S_mo_272861.monom2Inv, OMA.S_mo_272861.monom2Swap,
                     OMA.S_mo_272861_Proof.rat_inv_one, Rat.mul_one, Rat.one_mul, ht.1] using h2
            · simpa [OMA.S_mo_272861_Proof.gl2MonomialPair, OMA.S_mo_272861_Proof.monom2GroupData,
                     OMA.S_mo_272861.monom2Theta, OMA.S_mo_272861.monom2Mul,
                     OMA.S_mo_272861.monom2Inv, OMA.S_mo_272861.monom2Swap,
                     OMA.S_mo_272861_Proof.rat_inv_one, Rat.mul_one, Rat.one_mul, ht.1] using h1
      · intro h; exact Bool.noConfusion h
    · intro d
      exact ⟨OMA.S_mo_272861_Proof.chernSplit_inj d, OMA.S_mo_272861_Proof.chernSplit_img d⟩
    · exact ⟨OMA.S_mo_272861_Proof.gl2CompactTransfer,
        OMA.S_mo_272861_Proof.gl2Retraction, rfl, rfl, rfl⟩
