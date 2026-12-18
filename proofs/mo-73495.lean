import OMAStatements.S_mo_73495
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.SplitIfs

namespace OMA_mo_73495

open OMA.S_mo_73495

-- Part 1: Bott-periodic long exact sequence yields a 6-term exact sequence
private lemma part1
    (A0 B0 C0 A1 B1 C1 A2 : Type)
    [AddCommGroup A0] [AddCommGroup B0] [AddCommGroup C0]
    [AddCommGroup A1] [AddCommGroup B1] [AddCommGroup C1]
    [AddCommGroup A2]
    (i0 : AbHom A0 B0) (p0 : AbHom B0 C0) (d0 : AbHom C0 A1)
    (i1 : AbHom A1 B1) (p1 : AbHom B1 C1) (d1 : AbHom C1 A2)
    (β : AbHom A2 A0) (βinv : AbHom A0 A2)
    (hβ1 : ∀ x, β.toFun (βinv.toFun x) = x)
    (hβ2 : ∀ y, βinv.toFun (β.toFun y) = y)
    (h0 : ∀ y, i0.toFun (β.toFun y) = 0 ↔ ∃ x, d1.toFun x = y)
    (h1 : IsExactAt i0 p0)
    (h2 : IsExactAt p0 d0)
    (h3 : IsExactAt d0 i1)
    (h4 : IsExactAt i1 p1)
    (h5 : IsExactAt p1 d1) :
    IsSixTermExact i0 p0 d0 i1 p1 (abComp β d1) := by
  refine ⟨?_, h1, h2, h3, h4, ?_⟩
  · intro y
    have hy : i0.toFun y = i0.toFun (β.toFun (βinv.toFun y)) := by rw [hβ1]
    rw [hy, h0 (βinv.toFun y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by dsimp [abComp]; rw [hx, hβ1]⟩
    · rintro ⟨x, hx⟩
      dsimp [abComp] at hx
      exact ⟨x, by rw [← hβ2 (d1.toFun x), hx]⟩
  · intro y
    dsimp [abComp]
    have hker : β.toFun (d1.toFun y) = 0 ↔ d1.toFun y = 0 := by
      constructor
      · intro h
        have := congrArg βinv.toFun h
        rw [hβ2, βinv.map_zero] at this
        exact this
      · intro h; rw [h, β.map_zero]
    rw [hker]
    exact h5 y

-- Part 2: Exactness of directed colimits of six-term exact sequences
private lemma dirEquiv_refl {P : DirPoset} (D : DirSys P) (p : Σ i, D.G i) :
    DirEquiv D p p :=
  ⟨p.1, P.le_refl p.1, P.le_refl p.1, rfl⟩

private lemma dirEquiv_symm {P : DirPoset} (D : DirSys P) {p q : Σ i, D.G i}
    (h : DirEquiv D p q) : DirEquiv D q p := by
  rcases h with ⟨k, h1, h2, heq⟩
  exact ⟨k, h2, h1, heq.symm⟩

private lemma dirEquiv_trans {P : DirPoset} (D : DirSys P) {p q r : Σ i, D.G i}
    (h12 : DirEquiv D p q) (h23 : DirEquiv D q r) : DirEquiv D p r := by
  rcases h12 with ⟨k1, hp1, hq1, heq1⟩
  rcases h23 with ⟨k2, hq2, hr2, heq2⟩
  obtain ⟨k, hk1, hk2⟩ := P.directed k1 k2
  refine ⟨k, P.le_trans hp1 hk1, P.le_trans hr2 hk2, ?_⟩
  rw [← D.map_trans hp1 hk1, heq1, D.map_trans hq1 hk1,
      ← D.map_trans hq2 hk2, heq2, D.map_trans hr2 hk2]

private lemma dirEquiv_of_quot_eq {P : DirPoset} (D : DirSys P) {p q : Σ i, D.G i}
    (h : Quot.mk (DirEquiv D) p = Quot.mk (DirEquiv D) q) : DirEquiv D p q := by
  have heqv : Equivalence (DirEquiv D) :=
    ⟨dirEquiv_refl D, fun h => dirEquiv_symm D h, fun h1 h2 => dirEquiv_trans D h1 h2⟩
  let s : Setoid (Σ i, D.G i) := ⟨DirEquiv D, heqv⟩
  exact Quotient.exact (s := s) h

private lemma dirColim_exact_at {P : DirPoset} {D1 D2 D3 : DirSys P}
    (f : DirSysHom D1 D2) (g : DirSysHom D2 D3)
    (hex : ∀ k (y : D2.G k), let _ := D3.inst k; g.hom k y = 0 ↔ ∃ x : D1.G k, f.hom k x = y) :
    IsDirColimExactAt f g := by
  intro y
  refine Quot.inductionOn y (fun ⟨i, yi⟩ => ?_)
  constructor
  · intro hg
    have heq := dirEquiv_of_quot_eq D3 hg
    rcases heq with ⟨k, h1, h2, hmap⟩
    dsimp only at h1 h2 hmap
    rw [D3.map_zero h2, g.comm h1 yi] at hmap
    obtain ⟨xk, hxk⟩ := (hex k (D2.map h1 yi)).mp hmap
    refine ⟨Quot.mk (DirEquiv D1) ⟨k, xk⟩, ?_⟩
    apply Quot.sound
    refine ⟨k, P.le_refl k, h1, ?_⟩
    dsimp only
    rw [D2.map_refl, hxk]
  · rintro ⟨x, hx⟩
    refine Quot.inductionOn x (fun ⟨j, xj⟩ hx => ?_) hx
    have heq := dirEquiv_of_quot_eq D2 hx
    rcases heq with ⟨k, h1, h2, hmap⟩
    dsimp only at h1 h2 hmap
    have hgk : let _ := D3.inst k; g.hom k (D2.map h2 yi) = 0 := by
      rw [← hmap, f.comm h1 xj]
      exact (hex k (f.hom k (D1.map h1 xj))).mpr ⟨D1.map h1 xj, rfl⟩
    obtain ⟨m, hkm, hbm⟩ := P.directed k P.base
    apply Quot.sound
    refine ⟨m, P.le_trans h2 hkm, hbm, ?_⟩
    dsimp only
    rw [g.comm (P.le_trans h2 hkm) yi, ← D2.map_trans h2 hkm, ← g.comm hkm, hgk,
        D3.map_zero hkm, D3.map_zero hbm]

private lemma part2 (P : DirPoset) (A0 B0 C0 A1 B1 C1 : DirSys P)
    (i0 : DirSysHom A0 B0) (p0 : DirSysHom B0 C0) (d0 : DirSysHom C0 A1)
    (i1 : DirSysHom A1 B1) (p1 : DirSysHom B1 C1) (d1 : DirSysHom C1 A0)
    (h : ∀ k, let _ := A0.inst k; let _ := B0.inst k; let _ := C0.inst k
              let _ := A1.inst k; let _ := B1.inst k; let _ := C1.inst k
              (∀ y, i0.hom k y = 0 ↔ ∃ x, d1.hom k x = y) ∧
              (∀ y, p0.hom k y = 0 ↔ ∃ x, i0.hom k x = y) ∧
              (∀ y, d0.hom k y = 0 ↔ ∃ x, p0.hom k x = y) ∧
              (∀ y, i1.hom k y = 0 ↔ ∃ x, d0.hom k x = y) ∧
              (∀ y, p1.hom k y = 0 ↔ ∃ x, i1.hom k x = y) ∧
              (∀ y, d1.hom k y = 0 ↔ ∃ x, p1.hom k x = y)) :
    IsDirColimExactAt d1 i0 ∧
    IsDirColimExactAt i0 p0 ∧
    IsDirColimExactAt p0 d0 ∧
    IsDirColimExactAt d0 i1 ∧
    IsDirColimExactAt i1 p1 ∧
    IsDirColimExactAt p1 d1 :=
  ⟨dirColim_exact_at d1 i0 (fun k => (h k).1),
   dirColim_exact_at i0 p0 (fun k => (h k).2.1),
   dirColim_exact_at p0 d0 (fun k => (h k).2.2.1),
   dirColim_exact_at d0 i1 (fun k => (h k).2.2.2.1),
   dirColim_exact_at i1 p1 (fun k => (h k).2.2.2.2.1),
   dirColim_exact_at p1 d1 (fun k => (h k).2.2.2.2.2)⟩

-- Part 3: Inverse limits (left-exactness & Mittag-Leffler exactness)
private lemma ab_map_sub {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (φ : G → H) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hzero : φ 0 = 0) (x y : G) :
    φ (x - y) = φ x - φ y := by
  have hneg : φ (-y) = -φ y := by
    have h := hadd y (-y)
    rw [add_neg_cancel, hzero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]

private lemma part3 (A B C : NatInvSys) (f : NatInvHom A B) (g : NatInvHom B C)
    (hinj : ∀ n x y, f.hom n x = f.hom n y → x = y)
    (hex : ∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y) :
    (∀ x y : InvLim A, invLimMap f x = invLimMap f y → x = y) ∧
    (∀ y : InvLim B, invLimMap g y = invLimZero C ↔ ∃ x : InvLim A, invLimMap f x = y) ∧
    ((∀ n z, ∃ y, g.hom n y = z) →
     (∀ n a, ∃ a', A.t n a' = a) →
     ∀ z : InvLim C, ∃ y : InvLim B, invLimMap g y = z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    funext n
    exact hinj n (x.1 n) (y.1 n) (congrFun (congrArg Subtype.val hxy) n)
  · intro y
    constructor
    · intro hg
      have hex_n : ∀ n, ∃ x : A.G n, f.hom n x = y.1 n := fun n =>
        (hex n (y.1 n)).mp (congrFun (congrArg Subtype.val hg) n)
      let xv : ∀ n, A.G n := fun n => Classical.choose (hex_n n)
      have hxv : ∀ n, f.hom n (xv n) = y.1 n := fun n => Classical.choose_spec (hex_n n)
      have hcompat : ∀ n, A.t n (xv (n + 1)) = xv n := fun n => by
        apply hinj n
        rw [← f.comm n (xv (n + 1)), hxv (n + 1), y.2 n, hxv n]
      exact ⟨⟨xv, hcompat⟩, Subtype.ext (funext hxv)⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      funext n
      exact (hex n (f.hom n (x.1 n))).mpr ⟨x.1 n, rfl⟩
  · intro hgsurj hAsurj z
    -- Build compatible lift y_n by recursion on n
    let step : ∀ n (p : { y : B.G n // g.hom n y = z.1 n }),
        { y' : B.G (n + 1) // g.hom (n + 1) y' = z.1 (n + 1) ∧ B.t n y' = p.1 } :=
      fun n ⟨yn, hyn⟩ => by
        let _ := A.inst n; let _ := A.inst (n + 1)
        let _ := B.inst n; let _ := B.inst (n + 1)
        let _ := C.inst n; let _ := C.inst (n + 1)
        let u := Classical.choose (hgsurj (n + 1) (z.1 (n + 1)))
        have hu : g.hom (n + 1) u = z.1 (n + 1) := Classical.choose_spec (hgsurj (n + 1) (z.1 (n + 1)))
        have hdiff0 : g.hom n (B.t n u - yn) = 0 := by
          rw [ab_map_sub (g.hom n) (g.hom_add n) (g.hom_zero n), ← g.comm n u, hu, z.2 n, hyn, sub_self]
        let a := Classical.choose ((hex n (B.t n u - yn)).mp hdiff0)
        have ha : f.hom n a = B.t n u - yn := Classical.choose_spec ((hex n (B.t n u - yn)).mp hdiff0)
        let a' := Classical.choose (hAsurj n a)
        have ha' : A.t n a' = a := Classical.choose_spec (hAsurj n a)
        refine ⟨u - f.hom (n + 1) a', ?_, ?_⟩
        · rw [ab_map_sub (g.hom (n + 1)) (g.hom_add (n + 1)) (g.hom_zero (n + 1)), hu]
          have hgf : g.hom (n + 1) (f.hom (n + 1) a') = 0 :=
            (hex (n + 1) (f.hom (n + 1) a')).mpr ⟨a', rfl⟩
          rw [hgf, sub_zero]
        · rw [ab_map_sub (B.t n) (B.t_add n) (B.t_zero n), f.comm n a', ha', ha, sub_sub_cancel]
    let build : (n : Nat) → { y : B.G n // g.hom n y = z.1 n } :=
      Nat.rec
        ⟨Classical.choose (hgsurj 0 (z.1 0)), Classical.choose_spec (hgsurj 0 (z.1 0))⟩
        (fun n prev => ⟨(step n prev).1, (step n prev).2.1⟩)
    have hbuild_compat : ∀ n, B.t n (build (n + 1)).1 = (build n).1 := fun n =>
      (step n (build n)).2.2
    exact ⟨⟨fun n => (build n).1, hbuild_compat⟩, Subtype.ext (funext (fun n => (build n).2))⟩

-- Part 4: Explicit lim¹ ≠ 0 obstruction
private lemma twoPowInt_eq (n : Nat) : twoPowInt n = (2 ^ n : Nat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [twoPowInt, ih, Nat.pow_succ, Int.natCast_mul]
    omega

private def altBits : Nat → Nat
  | 0 => 0
  | n + 1 => if n % 2 = 0 then altBits n + 2 ^ n else altBits n

private lemma altBits_lt (n : Nat) : altBits n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [altBits, Nat.pow_succ]
    split_ifs <;> omega

private lemma altBits_mod (n : Nat) : altBits (n + 1) % 2 ^ n = altBits n := by
  simp only [altBits]
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (altBits_lt n)]
  · exact Nat.mod_eq_of_lt (altBits_lt n)

private lemma altBits_step2_bounds (n : Nat) :
    altBits n + 2 ^ n ≤ altBits (n + 2) ∧ altBits (n + 2) ≤ altBits n + 2 ^ (n + 1) := by
  have h1 : altBits (n + 2) =
      if (n + 1) % 2 = 0 then altBits (n + 1) + 2 ^ (n + 1) else altBits (n + 1) := rfl
  have h2 : altBits (n + 1) =
      if n % 2 = 0 then altBits n + 2 ^ n else altBits n := rfl
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [h1, h2]
  by_cases hev : n % 2 = 0
  · have hodd : (n + 1) % 2 ≠ 0 := by omega
    simp only [hev, hodd, ↓reduceIte]
    omega
  · have hev1 : (n + 1) % 2 = 0 := by omega
    simp only [hev, hev1, ↓reduceIte]
    omega

private lemma nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private lemma part4 :
    (∀ n (a1 a2 : Int), twoPowInt n * a1 = twoPowInt n * a2 → a1 = a2) ∧
    (∀ n (b : Int), (modTwoPow n b).val = 0 ↔ ∃ a : Int, twoPowInt n * a = b) ∧
    (∀ n (c : Fin (2 ^ n)), ∃ b : Int, modTwoPow n b = c) ∧
    (∀ n (a : Int), twoPowInt (n + 1) * a = twoPowInt n * (2 * a)) ∧
    (∀ n (b : Int), projTwoPow n (modTwoPow (n + 1) b) = modTwoPow n b) ∧
    (∃ c : ∀ n, Fin (2 ^ n),
       (∀ n, projTwoPow n (c (n + 1)) = c n) ∧
       ¬ ∃ b : Int, ∀ n, modTwoPow n b = c n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a1 a2 h
    have hpos : (0 : Int) < twoPowInt n := by
      rw [twoPowInt_eq]; exact Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    exact Int.eq_of_mul_eq_mul_left (by omega) h
  · intro n b
    rw [twoPowInt_eq]
    dsimp only [modTwoPow]
    have hpos : (0 : Int) < (2 ^ n : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hnn : 0 ≤ b % (2 ^ n : Nat) := Int.emod_nonneg b (by omega)
    constructor
    · intro h
      have hmod0 : b % (2 ^ n : Nat) = 0 := by omega
      exact ⟨b / (2 ^ n : Nat), by have := Int.mul_ediv_add_emod b (2 ^ n : Nat); omega⟩
    · rintro ⟨a, rfl⟩
      have hmod0 : ((2 ^ n : Nat) * a) % (2 ^ n : Nat) = 0 := Int.mul_emod_right _ _
      rw [hmod0]; rfl
  · intro n c
    refine ⟨(c.val : Int), ?_⟩
    apply Fin.ext
    dsimp only [modTwoPow]
    have hlt : ((c.val : Int) % (2 ^ n : Nat)) = (c.val : Int) :=
      Int.emod_eq_of_lt (by omega) (by exact Int.ofNat_lt.mpr c.isLt)
    rw [hlt]; rfl
  · intro n a
    simp only [twoPowInt]
    rw [Int.mul_comm 2, Int.mul_assoc]
  · intro n b
    apply Fin.ext
    dsimp only [projTwoPow, modTwoPow]
    have hpos : (0 : Int) < (2 ^ n : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hpos1 : (0 : Int) < (2 ^ (n + 1) : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hnn1 : 0 ≤ b % (2 ^ (n + 1) : Nat) := Int.emod_nonneg b (by omega)
    have hnn : 0 ≤ b % (2 ^ n : Nat) := Int.emod_nonneg b (by omega)
    have hmod : (b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat) = b % (2 ^ n : Nat) := by
      have h2 : (2 ^ (n + 1) : Nat) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have h3 : (2 ^ n : Nat) * (2 * (b / (2 ^ (n + 1) : Nat))) + b % (2 ^ (n + 1) : Nat) = b := by
        have hdm := Int.mul_ediv_add_emod b (2 ^ (n + 1) : Nat)
        rw [h2, Int.natCast_mul, Int.mul_assoc] at hdm
        exact hdm
      calc (b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat)
          = ((2 ^ n : Nat) * (2 * (b / (2 ^ (n + 1) : Nat))) + b % (2 ^ (n + 1) : Nat)) % (2 ^ n : Nat) :=
              (Int.mul_add_emod_self_left _ _ _).symm
        _ = b % (2 ^ n : Nat) := by rw [h3]
    have hcast : (((b % (2 ^ (n + 1) : Nat)).toNat % 2 ^ n : Nat) : Int) =
        ((b % (2 ^ n : Nat)).toNat : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, hmod, Int.toNat_of_nonneg hnn]
    exact Int.ofNat.inj hcast
  · refine ⟨fun n => ⟨altBits n, altBits_lt n⟩, ?_, ?_⟩
    · intro n
      apply Fin.ext
      exact altBits_mod n
    · rintro ⟨b, hb⟩
      by_cases hnonneg : 0 ≤ b
      · let n := b.toNat + 1
        have hlt1 : b < (2 ^ n : Nat) := by
          have := nat_lt_two_pow n; omega
        have hlt2 : b < (2 ^ (n + 2) : Nat) := by
          have : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        have hm1 : altBits n = b.toNat := by
          have h := congrArg Fin.val (hb n)
          dsimp only [modTwoPow] at h
          rw [Int.emod_eq_of_lt hnonneg hlt1] at h
          exact h.symm
        have hm2 : altBits (n + 2) = b.toNat := by
          have h := congrArg Fin.val (hb (n + 2))
          dsimp only [modTwoPow] at h
          rw [Int.emod_eq_of_lt hnonneg hlt2] at h
          exact h.symm
        have hstep := (altBits_step2_bounds n).1
        have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega
      · let n := (-b).toNat + 1
        have hlt1 : -b < (2 ^ n : Nat) := by
          have := nat_lt_two_pow n; omega
        have hlt2 : -b < (2 ^ (n + 2) : Nat) := by
          have : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        have hm1 : altBits n = ((2 ^ n : Nat) + b).toNat := by
          have h := congrArg Fin.val (hb n)
          dsimp only [modTwoPow] at h
          have heq : b % (2 ^ n : Nat) = (2 ^ n : Nat) + b := by
            have h1 : (2 ^ n : Nat) * (-1) + ((2 ^ n : Nat) + b) = b := by omega
            calc b % (2 ^ n : Nat)
                = ((2 ^ n : Nat) * (-1) + ((2 ^ n : Nat) + b)) % (2 ^ n : Nat) := by rw [h1]
              _ = ((2 ^ n : Nat) + b) % (2 ^ n : Nat) := Int.mul_add_emod_self_left _ _ _
              _ = (2 ^ n : Nat) + b := Int.emod_eq_of_lt (by omega) (by omega)
          rw [heq] at h
          exact h.symm
        have hm2 : altBits (n + 2) = ((2 ^ (n + 2) : Nat) + b).toNat := by
          have h := congrArg Fin.val (hb (n + 2))
          dsimp only [modTwoPow] at h
          have heq : b % (2 ^ (n + 2) : Nat) = (2 ^ (n + 2) : Nat) + b := by
            have h1 : (2 ^ (n + 2) : Nat) * (-1) + ((2 ^ (n + 2) : Nat) + b) = b := by omega
            calc b % (2 ^ (n + 2) : Nat)
                = ((2 ^ (n + 2) : Nat) * (-1) + ((2 ^ (n + 2) : Nat) + b)) % (2 ^ (n + 2) : Nat) := by rw [h1]
              _ = ((2 ^ (n + 2) : Nat) + b) % (2 ^ (n + 2) : Nat) := Int.mul_add_emod_self_left _ _ _
              _ = (2 ^ (n + 2) : Nat) + b := Int.emod_eq_of_lt (by omega) (by omega)
          rw [heq] at h
          exact h.symm
        have hstep := (altBits_step2_bounds n).2
        have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by
          rw [Nat.pow_succ]; omega
        have hpow_pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega

end OMA_mo_73495

theorem OMA.solution : type_of% @OMA.S_mo_73495.main := by
  exact ⟨OMA_mo_73495.part1, OMA_mo_73495.part2, OMA_mo_73495.part3, OMA_mo_73495.part4⟩
