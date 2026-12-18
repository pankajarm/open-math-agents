import OMAStatements.S_mo_219313
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_mo_219313

namespace OMA_mo_219313

private structure Wrap (m : Nat) where
  val : Fin m

private instance {m : Nat} : Fintype (Wrap m) :=
  Fintype.ofEquiv (Fin m) ⟨Wrap.mk, Wrap.val, fun _ => rfl, fun _ => rfl⟩

private def toCommGroup {m : Nat} (A : FinAbGroup m) : CommGroup (Wrap m) where
  one := ⟨A.one⟩
  mul x y := ⟨A.mul x.val y.val⟩
  inv x := ⟨A.inv x.val⟩
  mul_assoc a b c := congrArg Wrap.mk (A.mul_assoc a.val b.val c.val)
  mul_comm a b := congrArg Wrap.mk (A.mul_comm a.val b.val)
  one_mul a := congrArg Wrap.mk (A.one_mul a.val)
  mul_one a := congrArg Wrap.mk ((A.mul_comm a.val A.one).trans (A.one_mul a.val))
  inv_mul_cancel a := congrArg Wrap.mk (A.mul_left_inv a.val)

private lemma part1 (p : Nat) (hp : 2 ≤ p) (m : Nat) (A : FinAbGroup m) :
    ¬ IsDoubleIso (zmodGroup p (by omega)) A := by
  rintro ⟨toFun, invFun, hleft, hright, hmul⟩
  let e : Fin p ≃ Fin m × Fin m := ⟨toFun, invFun, hleft, hright⟩
  have hcard : p = m * m := by
    have := Fintype.card_congr e
    simpa [Fintype.card_fin, Fintype.card_prod] using this
  have hm2 : 2 ≤ m := by nlinarith
  letI : CommGroup (Wrap m) := toCommGroup A
  have hcardW : Fintype.card (Wrap m) = m := by
    rw [Fintype.card_congr (Equiv.mk Wrap.val Wrap.mk (fun _ => rfl) (fun _ => rfl)), Fintype.card_fin]
  let tf : Fin p → Wrap m × Wrap m := fun x => (⟨(toFun x).1⟩, ⟨(toFun x).2⟩)
  have htf_mul : ∀ x y, tf ((zmodGroup p (by omega)).mul x y) = ((tf x).1 * (tf y).1, (tf x).2 * (tf y).2) := by
    intro x y; simp only [tf, hmul]; rfl
  have hone : tf ⟨0, by omega⟩ = (1, 1) := by
    have h := htf_mul ⟨0, by omega⟩ ⟨0, by omega⟩
    have hz : (zmodGroup p (by omega)).mul ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [zmodGroup]
    rw [hz] at h
    apply Prod.ext
    · exact mul_left_cancel (show (tf ⟨0, by omega⟩).1 * (tf ⟨0, by omega⟩).1 = (tf ⟨0, by omega⟩).1 * 1 by
        rw [mul_one]; exact (congrArg Prod.fst h).symm)
    · exact mul_left_cancel (show (tf ⟨0, by omega⟩).2 * (tf ⟨0, by omega⟩).2 = (tf ⟨0, by omega⟩).2 * 1 by
        rw [mul_one]; exact (congrArg Prod.snd h).symm)
  have hpow : ∀ k : Nat, tf ⟨k % p, Nat.mod_lt _ (by omega)⟩ =
      ((tf ⟨1, by omega⟩).1 ^ k, (tf ⟨1, by omega⟩).2 ^ k) := by
    intro k
    induction k with
    | zero => simp only [Nat.zero_mod, pow_zero]; exact hone
    | succ k ih =>
      have hadd : (zmodGroup p (by omega)).mul ⟨k % p, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ =
          ⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; simp [zmodGroup, Nat.mod_add_mod]
      rw [← hadd, htf_mul, ih]
      exact Prod.ext (pow_succ _ _).symm (pow_succ _ _).symm
  have hm_pow : tf ⟨m % p, Nat.mod_lt _ (by omega)⟩ = (1, 1) := by
    rw [hpow m]
    have h1 : (tf ⟨1, by omega⟩).1 ^ m = 1 := by
      simpa [hcardW] using (pow_card_eq_one (x := (tf ⟨1, by omega⟩).1))
    have h2 : (tf ⟨1, by omega⟩).2 ^ m = 1 := by
      simpa [hcardW] using (pow_card_eq_one (x := (tf ⟨1, by omega⟩).2))
    rw [h1, h2]
  have heq_toFun : toFun ⟨m % p, Nat.mod_lt _ (by omega)⟩ = toFun ⟨0, by omega⟩ := by
    have h := hm_pow.trans hone.symm
    exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)
  have heq : (⟨m % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨0, by omega⟩ := by
    have := congrArg invFun heq_toFun
    rwa [hleft, hleft] at this
  have hval : m % p = 0 := congrArg Fin.val heq
  have hlt : m < p := by nlinarith
  rw [Nat.mod_eq_of_lt hlt] at hval
  omega

private lemma mod_eq_of_zmod_eq {a b m : Nat} [NeZero m]
    (h : (a : ZMod m) = (b : ZMod m)) : a % m = b % m := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast] using this

private lemma part2 (n : Nat) (hn : 0 < n) :
    (∀ x y z : Dic n, dicMul n hn (dicMul n hn x y) z = dicMul n hn x (dicMul n hn y z)) ∧
    (∀ x : Dic n, dicMul n hn (dicOne n hn) x = x) ∧
    (∀ x : Dic n, dicMul n hn (dicInv n hn x) x = dicOne n hn) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h2n : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * n)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨rx, hrx⟩, bx⟩ ⟨⟨ry, hry⟩, by_⟩ ⟨⟨rz, hrz⟩, bz⟩
    cases bx <;> cases by_ <;> cases bz <;>
      simp only [dicMul, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        Dic.mk.injEq, Fin.mk.injEq, and_true] <;>
      apply mod_eq_of_zmod_eq (m := 2 * n) <;>
      simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_zero,
        Nat.cast_sub (Nat.le_of_lt hry), Nat.cast_sub (Nat.le_of_lt hrz),
        Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * n))),
        ZMod.natCast_self] <;>
      first | (ring; done) | (rw [← sub_eq_zero]; exact (by ring : _ = 2 * (n : ZMod (2 * n))).trans h2n)
  · rintro ⟨⟨rx, hrx⟩, bx⟩
    simp only [dicMul, dicOne, Nat.zero_add, Nat.mod_eq_of_lt hrx]
  · rintro ⟨⟨rx, hrx⟩, bx⟩
    cases bx
    · simp only [dicMul, dicInv, dicOne, Dic.mk.injEq, Fin.mk.injEq, and_true]
      rw [Nat.mod_add_mod]
      have h : 2 * n - rx + rx = 2 * n := by omega
      rw [h, Nat.mod_self]
    · simp only [dicMul, dicInv, dicOne, Bool.not_true, ↓reduceIte, Dic.mk.injEq, Fin.mk.injEq,
        and_true]
      rw [add_assoc, Nat.mod_add_mod]
      have h : rx + n + (2 * n - rx + n) = 2 * (2 * n) := by omega
      rw [h, Nat.mul_mod_left]

private lemma part3 (n1 n2 : Nat) (h1 : 0 < n1) (h2 : 0 < n2) (hne : n1 ≠ n2) :
    ¬ ∃ (f : Dic n1 → Dic n2) (g : Dic n2 → Dic n1),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  rintro ⟨f, g, hgf, hfg⟩
  let e1 : Dic n1 ≃ Fin (2 * n1) × Bool :=
    ⟨fun x => (x.r, x.b), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  let e2 : Dic n2 ≃ Fin (2 * n2) × Bool :=
    ⟨fun x => (x.r, x.b), fun p => ⟨p.1, p.2⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  let ef : Dic n1 ≃ Dic n2 := ⟨f, g, hgf, hfg⟩
  let e : Fin (2 * n1) × Bool ≃ Fin (2 * n2) × Bool := e1.symm.trans (ef.trans e2)
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

private lemma part4 :
    ∃ (neg1 i j k : Dic 2),
      let h2 : 0 < 2 := by decide
      let e := dicOne 2 h2
      neg1 ≠ e ∧
      dicMul 2 h2 i i = neg1 ∧
      dicMul 2 h2 j j = neg1 ∧
      dicMul 2 h2 k k = neg1 ∧
      dicMul 2 h2 (dicMul 2 h2 i j) k = neg1 ∧
      (∀ x : Dic 2, x ≠ e → dicMul 2 h2 x x = e → x = neg1) := by
  refine ⟨⟨⟨2, by decide⟩, false⟩, ⟨⟨1, by decide⟩, false⟩, ⟨⟨0, by decide⟩, true⟩,
    ⟨⟨1, by decide⟩, true⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro h; have := congrArg (fun x => x.r.val) h; simp [dicOne] at this
  · rintro ⟨r, b⟩ hne hsq
    fin_cases r <;> cases b <;> first | exact absurd rfl hne | rfl |
      (have := congrArg (fun x => x.r.val) hsq; simp [dicMul, dicOne] at this)

private lemma part5 (n : Nat) (hn : 0 < n) (m : Nat) (G : FinAbGroup m) (f : Dic n → Fin m)
    (hf : IsDicHom hn G f) (x : Dic n) (hx : inDicComm x) : f x = G.one := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  rcases x with ⟨⟨rx, hrx⟩, bx⟩
  rcases hx with ⟨hbx, heven⟩
  dsimp only at hbx heven
  subst hbx
  set k := rx / 2
  let u : Dic n := ⟨⟨k, by omega⟩, false⟩
  let v : Dic n := ⟨⟨0, by omega⟩, true⟩
  have hmul : dicMul n hn ⟨⟨rx, hrx⟩, false⟩ (dicMul n hn v u) = dicMul n hn u v := by
    simp only [dicMul, u, v, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      Dic.mk.injEq, Fin.mk.injEq, and_true]
    apply mod_eq_of_zmod_eq (m := 2 * n)
    have hrx2 : rx = k + k := by omega
    simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_zero,
      Nat.cast_sub (by omega : k ≤ 2 * n), ZMod.natCast_self]
    rw [hrx2, Nat.cast_add]
    ring
  have hf_eq := congrArg f hmul
  rw [hf, hf, hf] at hf_eq
  have h1 := congrArg (fun z => G.mul (G.inv (G.mul (f v) (f u))) z) hf_eq
  rw [G.mul_comm (f u) (f v), G.mul_left_inv, G.mul_comm (f ⟨⟨rx, hrx⟩, false⟩),
    ← G.mul_assoc, G.mul_left_inv, G.one_mul] at h1
  exact h1

private lemma mod_two_mul_mod_two (x n : Nat) : x % (2 * n) % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x (dvd_mul_right 2 n)

private lemma part6 (n : Nat) (hn : 0 < n) (heven : n % 2 = 0) :
    let Z2 := zmodGroup 2 (by decide)
    ∃ φ : Dic n → Fin 2 × Fin 2,
      IsDicDoubleHom hn Z2 φ ∧
      (∀ y : Fin 2 × Fin 2, ∃ x : Dic n, φ x = y) ∧
      (∀ x : Dic n, φ x = (Z2.one, Z2.one) ↔ inDicComm x) := by
  dsimp only
  let φ : Dic n → Fin 2 × Fin 2 := fun x =>
    (⟨x.r.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨if x.b then 1 else 0, by split_ifs <;> decide⟩)
  refine ⟨φ, ?_, ?_, ?_⟩
  · rintro ⟨⟨rx, hrx⟩, bx⟩ ⟨⟨ry, hry⟩, by_⟩
    cases bx <;> cases by_ <;>
      simp only [φ, dicMul, zmodGroup, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Prod.mk.injEq, Fin.mk.injEq, mod_two_mul_mod_two] <;>
      exact ⟨by omega, by decide⟩
  · rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact ⟨⟨⟨0, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨0, by omega⟩, true⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, true⟩, rfl⟩
  · rintro ⟨⟨rx, hrx⟩, bx⟩
    cases bx <;> simp [φ, zmodGroup, inDicComm]

private lemma part7 (n : Nat) (hn : 0 < n) (hodd : n % 2 = 1) :
    let Z4 := zmodGroup 4 (by decide)
    ∃ ψ : Dic n → Fin 4,
      IsDicHom hn Z4 ψ ∧
      (∀ y : Fin 4, ∃ x : Dic n, ψ x = y) ∧
      (∀ x : Dic n, ψ x = Z4.one ↔ inDicComm x) := by
  dsimp only
  let ψ : Dic n → Fin 4 := fun x =>
    ⟨((if x.b then 1 else 0) + 2 * (x.r.val % 2)) % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rintro ⟨⟨rx, hrx⟩, bx⟩ ⟨⟨ry, hry⟩, by_⟩
    cases bx <;> cases by_ <;>
      simp only [ψ, dicMul, zmodGroup, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, Fin.mk.injEq, mod_two_mul_mod_two] <;>
      omega
  · intro y
    fin_cases y
    · exact ⟨⟨⟨0, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨0, by omega⟩, true⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, false⟩, rfl⟩
    · exact ⟨⟨⟨1, by omega⟩, true⟩, rfl⟩
  · rintro ⟨⟨rx, hrx⟩, bx⟩
    cases bx
    · simp only [ψ, zmodGroup, inDicComm, Fin.mk.injEq, ↓reduceIte, Bool.false_eq_true, true_and]
      omega
    · simp only [ψ, zmodGroup, inDicComm, Fin.mk.injEq, ↓reduceIte, Bool.true_eq_false, false_and,
        iff_false]
      omega

end OMA_mo_219313

theorem OMA.solution : type_of% @OMA.S_mo_219313.main :=
  ⟨OMA_mo_219313.part1, OMA_mo_219313.part2, OMA_mo_219313.part3, OMA_mo_219313.part4,
   OMA_mo_219313.part5, OMA_mo_219313.part6, OMA_mo_219313.part7⟩
