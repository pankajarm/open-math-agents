import OMAStatements.S_mo_275360
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w5D

open OMA.S_mo_275360

theorem zh_ext {x y : ZHat} (h : ∀ n hn, x.val n hn = y.val n hn) : x = y := by
  have e : x.val = y.val := funext fun n => funext fun hn => h n hn
  cases x; cases y
  simp only at e
  subst e; rfl

theorem pu_ext {p : ℕ} {u v : PadicUnit p} (h : ∀ k, u.digit k = v.digit k) : u = v := by
  have e : u.digit = v.digit := funext h
  cases u; cases v
  simp only at e
  subst e; rfl

theorem pr_ext {p : ℕ} {a b : PadicRatNz p} (h1 : a.val = b.val) (h2 : a.unit = b.unit) :
    a = b := by
  cases a; cases b
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem eq_of_zmod {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem tn_z (a : ℤ) (n : ℕ) (hn : 0 < n) : (((a % (n : ℤ)).toNat : ℕ) : ZMod n) = (a : ZMod n) := by
  have h : (((a % (n : ℤ)).toNat : ℕ) : ℤ) = a % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [← Int.cast_natCast, h, ZMod.intCast_mod]

theorem castAdd (a b : ℤ) : zhatAdd (zhatIntCast a) (zhatIntCast b) = zhatIntCast (a + b) := by
  apply zh_ext
  intro n hn
  apply eq_of_zmod ((zhatAdd (zhatIntCast a) (zhatIntCast b)).lt n hn) ((zhatIntCast (a + b)).lt n hn)
  show (((((a % (n : ℤ)).toNat + (b % (n : ℤ)).toNat) % n : ℕ)) : ZMod n) =
    (((a + b) % (n : ℤ)).toNat : ZMod n)
  rw [ZMod.natCast_mod, Nat.cast_add, tn_z _ _ hn, tn_z _ _ hn, tn_z _ _ hn]
  push_cast; ring

theorem cast0 : zhatIntCast 0 = zhatZero := by
  apply zh_ext
  intro n hn
  show ((0 : ℤ) % (n : ℤ)).toNat = 0
  simp

/-- Negation in `ℤ̂`. -/
def zhatNeg (z : ZHat) : ZHat where
  val n hn := (n - z.val n hn) % n
  lt n hn := Nat.mod_lt _ hn
  compat m n hm hn hd := by
    rw [Nat.mod_mod_of_dvd _ hd]
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sub (le_of_lt (z.lt n hn)),
      Nat.cast_sub (le_of_lt (z.lt m hm)), (ZMod.natCast_eq_zero_iff n m).2 hd, ZMod.natCast_self,
      ← z.compat m n hm hn hd, ZMod.natCast_mod]

theorem zhatNeg_add (z z' : ZHat) : zhatNeg (zhatAdd z z') = zhatAdd (zhatNeg z) (zhatNeg z') := by
  apply zh_ext
  intro n hn
  apply eq_of_zmod ((zhatNeg (zhatAdd z z')).lt n hn) ((zhatAdd (zhatNeg z) (zhatNeg z')).lt n hn)
  show (((n - (z.val n hn + z'.val n hn) % n) % n : ℕ) : ZMod n) =
    ((((n - z.val n hn) % n + (n - z'.val n hn) % n) % n : ℕ) : ZMod n)
  have h1 := z.lt n hn
  have h2 := z'.lt n hn
  have h3 : (z.val n hn + z'.val n hn) % n < n := Nat.mod_lt _ hn
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_sub h3.le, Nat.cast_sub h1.le, Nat.cast_sub h2.le, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_self]
  ring

theorem zhatNeg_zero : zhatNeg zhatZero = zhatZero := by
  apply zh_ext
  intro n hn
  show (n - 0) % n = 0
  simp

theorem castNegOne (n : ℕ) (hn : 0 < n) : (zhatIntCast (-1)).val n hn = n - 1 := by
  show ((-1 : ℤ) % (n : ℤ)).toNat = n - 1
  have h : (-1 : ℤ) = ((n : ℤ) - 1) + (-1) * (n : ℤ) := by ring
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem tot_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < Nat.totient (p ^ k) :=
  Nat.totient_pos.2 (pow_pos hp.pos k)

theorem chain {p : ℕ} (u : PadicUnit p) (k : ℕ) : u.digit (k + 1) % p = u.digit 1 := by
  induction k with
  | zero =>
    have := u.lt 1
    rw [pow_one] at this
    exact Nat.mod_eq_of_lt this
  | succ k ih =>
    rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero k)), u.compat (k + 1), ih]

theorem ucop {p : ℕ} (u : PadicUnit p) (k : ℕ) : (u.digit k).Coprime (p ^ k) := by
  cases k with
  | zero => rw [pow_zero]; exact Nat.coprime_one_right _
  | succ k =>
    apply Nat.Coprime.pow_right
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, chain]
    exact u.coprime

theorem powG {a N : ℕ} (ha : a.Coprime N) (e e' : ℕ) (h : e % Nat.totient N = e' % Nat.totient N) :
    a ^ e % N = a ^ e' % N := by
  have key : ∀ e : ℕ, a ^ e ≡ a ^ (e % Nat.totient N) [MOD N] := by
    intro e
    calc a ^ e = (a ^ Nat.totient N) ^ (e / Nat.totient N) * a ^ (e % Nat.totient N) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1 ^ (e / Nat.totient N) * a ^ (e % Nat.totient N) [MOD N] :=
          ((Nat.ModEq.pow_totient ha).pow _).mul_right _
      _ = a ^ (e % Nat.totient N) := by rw [one_pow, one_mul]
  have h1 := key e
  have h2 := key e'
  rw [h] at h1
  exact h1.trans h2.symm

theorem cop_mod (a q p : ℕ) (h : a.Coprime p) (hq : q = p) : (a % q).Coprime p := by
  subst hq
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact h

/-- `u ^ w` for `w ∈ ℤ̂`. -/
def powZ {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (w : ZHat) : PadicUnit p where
  digit k := u.digit k ^ w.val (Nat.totient (p ^ k)) (tot_pos hp k) % p ^ k
  lt k := Nat.mod_lt _ (pow_pos hp.pos k)
  compat k := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ k))]
    have hu : u.digit (k + 1) ≡ u.digit k [MOD p ^ k] := by
      unfold Nat.ModEq
      rw [u.compat k, Nat.mod_eq_of_lt (u.lt k)]
    refine (hu.pow _).trans ?_
    apply powG (ucop u k)
    rw [w.compat _ _ (tot_pos hp k) (tot_pos hp (k + 1))
      (Nat.totient_dvd_of_dvd (pow_dvd_pow p (Nat.le_succ k))),
      Nat.mod_eq_of_lt (w.lt _ _)]
  coprime := cop_mod _ _ _ (Nat.Coprime.pow_left _ u.coprime) (pow_one p)

theorem powZ_add {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (w w' : ZHat) :
    powZ hp u (zhatAdd w w') = padicUnitMul hp (powZ hp u w) (powZ hp u w') := by
  apply pu_ext
  intro k
  show u.digit k ^ ((w.val _ _ + w'.val _ _) % Nat.totient (p ^ k)) % p ^ k =
    (u.digit k ^ w.val _ _ % p ^ k * (u.digit k ^ w'.val _ _ % p ^ k)) % p ^ k
  rw [← Nat.mul_mod, ← pow_add]
  apply powG (ucop u k)
  rw [Nat.mod_mod]

theorem powZ_zero {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    powZ hp u zhatZero = padicUnitOne hp := by
  apply pu_ext
  intro k
  show u.digit k ^ 0 % p ^ k = 1 % p ^ k
  rw [pow_zero]

theorem powZ_one {p : ℕ} (hp : p.Prime) (u : PadicUnit p) (w : ZHat)
    (hw : ∀ n hn, w.val n hn = 1 % n) : powZ hp u w = u := by
  apply pu_ext
  intro k
  show u.digit k ^ w.val _ _ % p ^ k = u.digit k
  rw [hw, powG (ucop u k) _ 1 (Nat.mod_mod _ _), pow_one, Nat.mod_eq_of_lt (u.lt k)]

theorem negFrob (n : ℕ) (hn : 0 < n) : (zhatNeg frobGeom).val n hn = 1 % n := by
  show (n - (zhatIntCast (-1)).val n hn) % n = 1 % n
  rw [castNegOne n hn]
  congr 1
  omega

/-- The unramified character `unr(u)`. -/
def chiU {p : ℕ} (hp : p.Prime) (u : PadicUnit p) : ContUnramChar p hp where
  toFun z := ⟨0, powZ hp u (zhatNeg z)⟩
  map_zero := by
    rw [zhatNeg_zero, powZ_zero]
    rfl
  map_add x y := by
    refine pr_ext ?_ ?_
    · show (0 : ℤ) = 0 + 0
      rfl
    show powZ hp u (zhatNeg (zhatAdd x y)) = padicUnitMul hp _ _
    rw [zhatNeg_add, powZ_add]
  cont k := ⟨Nat.totient (p ^ k), tot_pos hp k, fun x hx => ⟨rfl, by
    show u.digit k ^ (zhatNeg x).val _ _ % p ^ k = 1 % p ^ k
    have : (zhatNeg x).val (Nat.totient (p ^ k)) (tot_pos hp k) = 0 := by
      show (_ - x.val _ _) % _ = 0
      rw [hx, Nat.sub_zero, Nat.mod_self]
    rw [this, pow_zero]⟩⟩

theorem chiU_frob {p : ℕ} (hp : p.Prime) (u : PadicUnit p) :
    (chiU hp u).toFun frobGeom = ⟨0, u⟩ := by
  exact pr_ext (a := (chiU hp u).toFun frobGeom) (b := ⟨0, u⟩) rfl (powZ_one hp u _ negFrob)

theorem chi_step {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) (M : ℕ) :
    χ.toFun (zhatIntCast (-((M + 1 : ℕ) : ℤ))) =
      padicRatMul hp (χ.toFun (zhatIntCast (-(M : ℤ)))) (χ.toFun frobGeom) := by
  have : (-((M + 1 : ℕ) : ℤ)) = -(M : ℤ) + -1 := by push_cast; ring
  rw [this, ← castAdd, χ.map_add]
  rfl

theorem chi_val {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) (M : ℕ) :
    (χ.toFun (zhatIntCast (-(M : ℤ)))).val = M * (χ.toFun frobGeom).val := by
  induction M with
  | zero =>
    rw [Nat.cast_zero, neg_zero, cast0, χ.map_zero]
    simp [padicRatOne]
  | succ M ih =>
    rw [chi_step, show (padicRatMul hp _ _).val = _ + _ from rfl, ih]
    push_cast; ring

theorem part1a {p : ℕ} {hp : p.Prime} (χ : ContUnramChar p hp) : (χ.toFun frobGeom).val = 0 := by
  obtain ⟨m, hm, hc⟩ := χ.cont 0
  have h0 : (zhatIntCast (-(m : ℤ))).val m hm = 0 := by
    show ((-(m : ℤ)) % (m : ℤ)).toNat = 0
    rw [Int.neg_emod_self]
    rfl
  have := (hc _ h0).1
  rw [chi_val] at this
  rcases mul_eq_zero.1 this with h | h
  · omega
  · exact h

theorem chi_agree {p : ℕ} {hp : p.Prime} (χ χ' : ContUnramChar p hp)
    (h : χ.toFun frobGeom = χ'.toFun frobGeom) (M : ℕ) :
    χ.toFun (zhatIntCast (-(M : ℤ))) = χ'.toFun (zhatIntCast (-(M : ℤ))) := by
  induction M with
  | zero => rw [Nat.cast_zero, neg_zero, cast0, χ.map_zero, χ'.map_zero]
  | succ M ih => rw [chi_step, chi_step, ih, h]

theorem uniq {p : ℕ} {hp : p.Prime} (χ χ' : ContUnramChar p hp)
    (h : χ.toFun frobGeom = χ'.toFun frobGeom) (z : ZHat) : χ.toFun z = χ'.toFun z := by
  have key : ∀ k, (χ.toFun z).val = (χ'.toFun z).val ∧
      (χ.toFun z).unit.digit k = (χ'.toFun z).unit.digit k := by
    intro k
    obtain ⟨m1, hm1, hc1⟩ := χ.cont k
    obtain ⟨m2, hm2, hc2⟩ := χ'.cont k
    have hm : 0 < m1 * m2 := Nat.mul_pos hm1 hm2
    set M := m1 * m2 - z.val (m1 * m2) hm with hM
    have hzl := z.lt (m1 * m2) hm
    set w := zhatAdd z (zhatIntCast (M : ℤ)) with hw
    have hwm : w.val (m1 * m2) hm = 0 := by
      have : (((M : ℤ) % ((m1 * m2 : ℕ) : ℤ)).toNat) = M % (m1 * m2) := by
        rw [← Int.natCast_mod, Int.toNat_natCast]
      show (z.val (m1 * m2) hm + ((M : ℤ) % ((m1 * m2 : ℕ) : ℤ)).toNat) % (m1 * m2) = 0
      rw [this, Nat.add_mod_mod, hM, Nat.add_sub_cancel' hzl.le, Nat.mod_self]
    have hw1 : w.val m1 hm1 = 0 := by
      rw [← w.compat m1 (m1 * m2) hm1 hm (Dvd.intro m2 rfl), hwm, Nat.zero_mod]
    have hw2 : w.val m2 hm2 = 0 := by
      rw [← w.compat m2 (m1 * m2) hm2 hm (Dvd.intro_left m1 rfl), hwm, Nat.zero_mod]
    have hz : z = zhatAdd w (zhatIntCast (-(M : ℤ))) := by
      apply zh_ext
      intro n hn
      apply eq_of_zmod (z.lt n hn) ((zhatAdd w (zhatIntCast (-(M : ℤ)))).lt n hn)
      show (z.val n hn : ZMod n) =
        ((((z.val n hn + ((M : ℤ) % (n : ℤ)).toNat) % n + ((-(M : ℤ)) % (n : ℤ)).toNat) % n : ℕ) :
          ZMod n)
      rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, tn_z _ _ hn,
        tn_z _ _ hn]
      push_cast; ring
    rw [hz, χ.map_add, χ'.map_add, chi_agree χ χ' h M]
    refine ⟨?_, ?_⟩
    · show (χ.toFun w).val + _ = (χ'.toFun w).val + _
      rw [(hc1 w hw1).1, (hc2 w hw2).1]
    · show ((χ.toFun w).unit.digit k * _) % _ = ((χ'.toFun w).unit.digit k * _) % _
      rw [(hc1 w hw1).2, (hc2 w hw2).2]
  exact pr_ext (key 0).1 (pu_ext fun k => (key k).2)

theorem mulcancel {p : ℕ} {hp : p.Prime} {a b x : PadicRatNz p}
    (h : padicRatMul hp a x = padicRatMul hp b x) : a = b := by
  apply pr_ext
  · have := congrArg PadicRatNz.val h
    simp only [padicRatMul] at this
    omega
  · apply pu_ext
    intro k
    have := congrArg (fun y : PadicRatNz p => y.unit.digit k) h
    simp only [padicRatMul, padicUnitMul] at this
    have h2 : a.unit.digit k ≡ b.unit.digit k [MOD p ^ k] :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm (ucop x.unit k)) this
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (a.unit.lt k), Nat.mod_eq_of_lt (b.unit.lt k)] at h2

theorem wuniq {p : ℕ} {hp : p.Prime} (χ1 χ2 : WeilUnramChar p hp)
    (h : χ1.toFun (-1) = χ2.toFun (-1)) (n : ℤ) : χ1.toFun n = χ2.toFun n := by
  induction n using Int.induction_on with
  | zero => rw [χ1.map_zero, χ2.map_zero]
  | succ i ih =>
    apply mulcancel (x := χ1.toFun (-1))
    rw [← χ1.map_add, h, ← χ2.map_add, show (i : ℤ) + 1 + -1 = i by ring]
    exact ih
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = -(i : ℤ) + -1 by ring, χ1.map_add, χ2.map_add, ih, h]

/-- Weil character `n ↦ x^{-n}`. -/
def chiW {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : WeilUnramChar p hp where
  toFun n := ⟨-n * x.val, powZ hp x.unit (zhatIntCast (-n))⟩
  map_zero := by
    apply pr_ext
    · show -(0 : ℤ) * x.val = 0
      ring
    · show powZ hp x.unit (zhatIntCast (-0)) = padicUnitOne hp
      rw [neg_zero, cast0, powZ_zero]
  map_add a b := by
    apply pr_ext
    · show -(a + b) * x.val = -a * x.val + -b * x.val
      ring
    · show powZ hp x.unit (zhatIntCast (-(a + b))) = padicUnitMul hp _ _
      rw [show -(a + b) = -a + -b by ring, ← castAdd, powZ_add]

theorem chiW_neg1 {p : ℕ} (hp : p.Prime) (x : PadicRatNz p) : (chiW hp x).toFun (-1) = x := by
  apply pr_ext
  · show -(-1 : ℤ) * x.val = x.val
    ring
  · show powZ hp x.unit (zhatIntCast (-(-1))) = x.unit
    apply powZ_one
    intro n hn
    show ((-(-1 : ℤ)) % (n : ℤ)).toNat = 1 % n
    rw [neg_neg, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, ← Int.natCast_mod, Int.toNat_natCast]

theorem part1 : ∀ (p : ℕ) (hp : p.Prime),
      (∀ χ : ContUnramChar p hp, (χ.toFun frobGeom).val = 0) ∧
      (∀ u : PadicUnit p,
        ∃ χ : ContUnramChar p hp,
          χ.toFun frobGeom = ⟨0, u⟩ ∧
          ∀ χ' : ContUnramChar p hp,
            χ'.toFun frobGeom = ⟨0, u⟩ → ∀ z : ZHat, χ'.toFun z = χ.toFun z) :=
  fun p hp => ⟨fun χ => part1a χ, fun u => ⟨chiU hp u, chiU_frob hp u,
    fun χ' h z => uniq χ' (chiU hp u) (h.trans (chiU_frob hp u).symm) z⟩⟩

theorem part2 : ∀ (p : ℕ) (hp : p.Prime) (x : PadicRatNz p),
      (∃ χW : WeilUnramChar p hp,
        χW.toFun (-1) = x ∧
        ∀ χW' : WeilUnramChar p hp,
          χW'.toFun (-1) = x → ∀ n : ℤ, χW'.toFun n = χW.toFun n) ∧
      (∀ χW : WeilUnramChar p hp, χW.toFun (-1) = x →
        ((∃ χ : ContUnramChar p hp, ∀ n : ℤ, χ.toFun (zhatIntCast n) = χW.toFun n) ↔
          x.val = 0)) := by
  intro p hp x
  refine ⟨⟨chiW hp x, chiW_neg1 hp x, fun χW' h n =>
    wuniq χW' (chiW hp x) (h.trans (chiW_neg1 hp x).symm) n⟩, fun χW hχW => ⟨?_, ?_⟩⟩
  · rintro ⟨χ, hχ⟩
    have := hχ (-1)
    rw [hχW] at this
    rw [← this]
    exact part1a χ
  · intro hv
    refine ⟨chiU hp x.unit, fun n => ?_⟩
    let W : WeilUnramChar p hp :=
      { toFun := fun n => (chiU hp x.unit).toFun (zhatIntCast n)
        map_zero := by rw [cast0]; exact (chiU hp x.unit).map_zero
        map_add := fun a b => by rw [← castAdd]; exact (chiU hp x.unit).map_add _ _ }
    refine wuniq W χW ?_ n
    show (chiU hp x.unit).toFun frobGeom = _
    rw [chiU_frob, hχW]
    exact pr_ext hv.symm rfl

theorem part3 : ∀ (p : ℕ) (hp : p.Prime),
      (∃ χW : WeilUnramChar p hp, χW.toFun (-1) = ⟨1, padicUnitOne hp⟩) ∧
      ¬ ∃ χ : ContUnramChar p hp, χ.toFun frobGeom = ⟨1, padicUnitOne hp⟩ := by
  intro p hp
  refine ⟨⟨chiW hp _, chiW_neg1 hp _⟩, ?_⟩
  rintro ⟨χ, h⟩
  have := part1a χ
  rw [h] at this
  exact absurd this one_ne_zero

end OMA.X224w5D

theorem OMA.solution : type_of% @OMA.S_mo_275360.main :=
  ⟨OMA.X224w5D.part1, OMA.X224w5D.part2, OMA.X224w5D.part3⟩
