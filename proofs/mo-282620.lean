import OMAStatements.S_mo_282620
import Mathlib.Init

namespace OMA.S_mo_282620

/-! ### Part 1: Abelian Group & Unramified Torus Neron-Raynaud Sequence -/

private lemma ab_add_zero (A : AbGrpData) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_neg (A : AbGrpData) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add]

private lemma ab_add_left_cancel (A : AbGrpData) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero (A : AbGrpData) : A.neg A.zero = A.zero := by
  have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
    rw [ab_add_neg, A.zero_add]
  exact ab_add_left_cancel A h

private lemma ab_neg_neg (A : AbGrpData) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h : A.add (A.neg x) (A.neg (A.neg x)) = A.add (A.neg x) x := by
    rw [ab_add_neg, A.neg_add]
  exact ab_add_left_cancel A h

private lemma ab_neg_add_distrib (A : AbGrpData) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.neg (A.add x y)) = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
    rw [ab_add_neg, A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x),
      ab_add_neg, ab_add_zero, ab_add_neg]
  exact ab_add_left_cancel A h

private lemma ab_nsmul_add (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction m with
  | zero => simp [AbGrpData.nsmul, A.zero_add]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, AbGrpData.nsmul, ih, AbGrpData.nsmul, A.add_assoc]

private lemma ab_nsmul_mul (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => simp [AbGrpData.nsmul]
  | succ m ih =>
    have h : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [h, ab_nsmul_add, ih, AbGrpData.nsmul]

private lemma ab_zsmul_zero (A : AbGrpData) (x : A.Carrier) : A.zsmul 0 x = A.zero := rfl

private lemma ab_zsmul_neg (A : AbGrpData) (z : Int) (x : A.Carrier) :
    A.zsmul (-z) x = A.neg (A.zsmul z x) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero A).symm
    | succ n => rfl
  | negSucc n => exact (ab_neg_neg A _).symm

private lemma ab_zsmul_add_nat_neg (A : AbGrpData) (m n : Nat) (x : A.Carrier) :
    A.zsmul ((m : Int) - (n : Int)) x = A.add (A.nsmul m x) (A.neg (A.nsmul n x)) := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
    rw [hsub]
    change A.nsmul k x = A.add (A.nsmul (n + k) x) (A.neg (A.nsmul n x))
    rw [ab_nsmul_add, A.add_comm (A.nsmul n x), A.add_assoc, ab_add_neg, ab_add_zero]
  · have hlt : m < n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hsub : (m : Int) - ((m + 1 + k : Nat) : Int) = Int.negSucc k := by omega
    rw [hsub]
    change A.neg (A.nsmul (k + 1) x) = A.add (A.nsmul m x) (A.neg (A.nsmul (m + 1 + k) x))
    have hm : m + 1 + k = m + (k + 1) := by omega
    symm
    rw [hm, ab_nsmul_add, ab_neg_add_distrib, ← A.add_assoc, ab_add_neg, A.zero_add]

private lemma ab_zsmul_add (A : AbGrpData) (a b : Int) (x : A.Carrier) :
    A.zsmul (a + b) x = A.add (A.zsmul a x) (A.zsmul b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x)
      exact ab_nsmul_add A m n x
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]
      exact ab_zsmul_add_nat_neg A m (n + 1) x
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, A.add_comm]
      exact ab_zsmul_add_nat_neg A n (m + 1) x
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      change A.neg (A.nsmul (m + n + 2) x) = A.add (A.neg (A.nsmul (m + 1) x)) (A.neg (A.nsmul (n + 1) x))
      have hm : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [hm, ab_nsmul_add, ab_neg_add_distrib]

private lemma ab_zsmul_mul (A : AbGrpData) (a b : Int) (x : A.Carrier) :
    A.zsmul (a * b) x = A.zsmul a (A.zsmul b x) := by
  have hneg : ∀ k : Nat, ∀ y : A.Carrier, A.nsmul k (A.neg y) = A.neg (A.nsmul k y) := by
    intro k y
    induction k with
    | zero => exact (ab_neg_zero A).symm
    | succ k ih => rw [AbGrpData.nsmul, ih, ← ab_neg_add_distrib, AbGrpData.nsmul]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ab_nsmul_mul A m n x
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        change -((m : Int) * ((n + 1 : Nat) : Int)) = -((m * (n + 1) : Nat) : Int)
        rw [← Int.natCast_mul]
      rw [h, ab_zsmul_neg]
      change A.neg (A.nsmul (m * (n + 1)) x) = A.nsmul m (A.neg (A.nsmul (n + 1) x))
      rw [ab_nsmul_mul, hneg]
  | negSucc m =>
    have h : Int.negSucc m * b = -(((m + 1 : Nat) : Int) * b) := by
      have hm : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
      rw [hm, Int.neg_mul]
    rw [h, ab_zsmul_neg]
    cases b with
    | ofNat n =>
      change A.neg (A.nsmul ((m + 1) * n) x) = A.neg (A.nsmul (m + 1) (A.nsmul n x))
      rw [ab_nsmul_mul]
    | negSucc n =>
      have h2 : ((m + 1 : Nat) : Int) * Int.negSucc n = -(((m + 1) * (n + 1) : Nat) : Int) := by
        have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
        rw [hn, Int.mul_neg, ← Int.natCast_mul]
      rw [h2, ab_zsmul_neg, ab_neg_neg]
      change A.nsmul ((m + 1) * (n + 1)) x = A.neg (A.nsmul (m + 1) (A.neg (A.nsmul (n + 1) x)))
      rw [ab_nsmul_mul, hneg, ab_neg_neg]

private lemma val_neg_ext (E : UnramExtData) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.neg x) = - E.val x := by
  have h := E.val_add (E.Lmul.neg x) x
  rw [E.Lmul.neg_add, E.val_zero] at h
  omega

private lemma val_nsmul_ext (E : UnramExtData) (n : Nat) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.nsmul n x) = (n : Int) * E.val x := by
  induction n with
  | zero => simp [AbGrpData.nsmul, E.val_zero]
  | succ n ih =>
    rw [AbGrpData.nsmul, E.val_add, ih]
    have : ((n + 1 : Nat) : Int) * E.val x = E.val x + (n : Int) * E.val x := by
      have h1 : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    exact this.symm

private lemma val_zsmul_ext (E : UnramExtData) (z : Int) (x : E.Lmul.Carrier) :
    E.val (E.Lmul.zsmul z x) = z * E.val x := by
  cases z with
  | ofNat n => exact val_nsmul_ext E n x
  | negSucc n =>
    change E.val (E.Lmul.neg (E.Lmul.nsmul (n + 1) x)) = Int.negSucc n * E.val x
    rw [val_neg_ext, val_nsmul_ext]
    have h1 : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
    rw [h1, Int.neg_mul]

private lemma act_zero_ext (E : UnramExtData) (g : E.Γ.Carrier) :
    E.act g E.Lmul.zero = E.Lmul.zero := by
  have h : E.Lmul.add (E.act g E.Lmul.zero) (E.act g E.Lmul.zero) =
      E.Lmul.add (E.act g E.Lmul.zero) E.Lmul.zero := by
    rw [← E.act_add, E.Lmul.zero_add, ab_add_zero]
  exact ab_add_left_cancel E.Lmul h

private lemma act_neg_ext (E : UnramExtData) (g : E.Γ.Carrier) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.neg x) = E.Lmul.neg (E.act g x) := by
  have h : E.Lmul.add (E.act g x) (E.act g (E.Lmul.neg x)) =
      E.Lmul.add (E.act g x) (E.Lmul.neg (E.act g x)) := by
    rw [← E.act_add, ab_add_neg, act_zero_ext, ab_add_neg]
  exact ab_add_left_cancel E.Lmul h

private lemma act_nsmul_ext (E : UnramExtData) (g : E.Γ.Carrier) (n : Nat) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.nsmul n x) = E.Lmul.nsmul n (E.act g x) := by
  induction n with
  | zero => exact act_zero_ext E g
  | succ n ih => rw [AbGrpData.nsmul, E.act_add, ih, AbGrpData.nsmul]

private lemma act_zsmul_ext (E : UnramExtData) (g : E.Γ.Carrier) (z : Int) (x : E.Lmul.Carrier) :
    E.act g (E.Lmul.zsmul z x) = E.Lmul.zsmul z (E.act g x) := by
  cases z with
  | ofNat n => exact act_nsmul_ext E g n x
  | negSucc n =>
    change E.act g (E.Lmul.neg (E.Lmul.nsmul (n + 1) x)) = E.Lmul.neg (E.Lmul.nsmul (n + 1) (E.act g x))
    rw [act_neg_ext, act_nsmul_ext]

private lemma lat_act_neg {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (v : Fin Y.rank → Int) :
    Y.act g (fun i => - v i) = fun i => - Y.act g v i := by
  have h := Y.act_add g v (fun i => - v i)
  have h0 : (fun i => v i + - v i) = fun _ => 0 := funext fun i => by omega
  rw [h0, Y.act_zero] at h
  funext i
  have hi := congrFun h i
  omega

private lemma lat_act_zsmul {Γ : GrpData} (Y : ZGammaLattice Γ) (g : Γ.Carrier)
    (z : Int) (v : Fin Y.rank → Int) :
    Y.act g (fun i => z * v i) = fun i => z * Y.act g v i := by
  have hnat : ∀ n : Nat, Y.act g (fun i => (n : Int) * v i) = fun i => (n : Int) * Y.act g v i := by
    intro n
    induction n with
    | zero =>
      have h0 : (fun i : Fin Y.rank => ((0 : Nat) : Int) * v i) = fun _ => 0 := funext fun _ => by omega
      rw [h0, Y.act_zero]
      funext i; omega
    | succ n ih =>
      have h1 : (fun i : Fin Y.rank => ((n + 1 : Nat) : Int) * v i) =
          fun i => v i + (n : Int) * v i := funext fun i => by
        have : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
        rw [this, Int.add_mul, Int.one_mul]
      rw [h1, Y.act_add, ih]
      funext i
      have : ((n + 1 : Nat) : Int) = 1 + (n : Int) := by omega
      rw [this, Int.add_mul, Int.one_mul]
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
    have h1 : (fun i : Fin Y.rank => Int.negSucc n * v i) =
        fun i => - (((n + 1 : Nat) : Int) * v i) := funext fun i => by
      have : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
      rw [this, Int.neg_mul]
    rw [h1, lat_act_neg, hnat]
    funext i
    have : Int.negSucc n = - ((n + 1 : Nat) : Int) := by omega
    rw [this, Int.neg_mul]

private def truncVec {r : Nat} (v : Fin r → Int) (k : Nat) : Fin r → Int :=
  fun j => if j.val < k then v j else 0

private lemma val_tensorAct_sumRec (E : UnramExtData) (Y : ZGammaLattice E.Γ)
    (g : E.Γ.Carrier) (f : Fin Y.rank → E.Lmul.Carrier) (i : Fin Y.rank) :
    ∀ k : Nat, E.val (tensorAct.sumRec Y E.Lmul E.act g f i k) =
      Y.act g (truncVec (fun j => E.val (f j)) k) i := by
  intro k
  induction k with
  | zero =>
    dsimp only [tensorAct.sumRec]
    have h0 : truncVec (fun j => E.val (f j)) 0 = fun _ => 0 := funext fun j => by
      dsimp only [truncVec]; simp [Nat.not_lt_zero]
    rw [h0, Y.act_zero, E.val_zero]
  | succ k ih =>
    dsimp only [tensorAct.sumRec]
    split
    · rename_i hk
      rw [E.val_add, val_zsmul_ext, E.val_act, ih]
      have hdecomp : truncVec (fun j => E.val (f j)) (k + 1) =
          fun j => E.val (f ⟨k, hk⟩) * (if j.val = k then 1 else 0) +
            truncVec (fun j => E.val (f j)) k j := by
        funext j
        dsimp only [truncVec]
        by_cases hjk : j.val = k
        · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj
          have h1 : k < k + 1 := by omega
          have h2 : ¬ k < k := by omega
          simp [h1, h2]
        · by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hjk, hlt, hlt']
          · have hlt' : ¬ j.val < k + 1 := by omega
            simp [hjk, hlt, hlt']
      rw [hdecomp, Y.act_add, lat_act_zsmul]
      dsimp only
      rw [Int.mul_comm]
    · rename_i hk
      rw [ih]
      have heq : truncVec (fun j => E.val (f j)) (k + 1) = truncVec (fun j => E.val (f j)) k := by
        funext j
        dsimp only [truncVec]
        have hj := j.isLt
        have h1 : j.val < k + 1 := by omega
        have h2 : j.val < k := by omega
        simp [h1, h2]
      rw [heq]

private lemma val_tensorAct (E : UnramExtData) (Y : ZGammaLattice E.Γ)
    (g : E.Γ.Carrier) (f : Fin Y.rank → E.Lmul.Carrier) (i : Fin Y.rank) :
    E.val (tensorAct Y E.Lmul E.act g f i) = Y.act g (fun j => E.val (f j)) i := by
  have h := val_tensorAct_sumRec E Y g f i Y.rank
  have htr : truncVec (fun j => E.val (f j)) Y.rank = fun j => E.val (f j) := by
    funext j; dsimp only [truncVec]; simp [j.isLt]
  rw [htr] at h
  exact h

private lemma tensorAct_zsmul_varpi_sumRec (E : UnramExtData) (Y : ZGammaLattice E.Γ)
    (g : E.Γ.Carrier) (v : Fin Y.rank → Int) (i : Fin Y.rank) :
    ∀ k : Nat,
      tensorAct.sumRec Y E.Lmul E.act g (fun j => E.Lmul.zsmul (v j) E.varpi) i k =
      E.Lmul.zsmul (Y.act g (truncVec v k) i) E.varpi := by
  intro k
  induction k with
  | zero =>
    dsimp only [tensorAct.sumRec]
    have h0 : truncVec v 0 = fun _ => 0 := funext fun j => by
      dsimp only [truncVec]; simp [Nat.not_lt_zero]
    rw [h0, Y.act_zero]; rfl
  | succ k ih =>
    dsimp only [tensorAct.sumRec]
    split
    · rename_i hk
      rw [ih, act_zsmul_ext, E.act_varpi, ← ab_zsmul_mul, ← ab_zsmul_add]
      congr 1
      have hdecomp : truncVec v (k + 1) =
          fun j => v ⟨k, hk⟩ * (if j.val = k then 1 else 0) + truncVec v k j := by
        funext j
        dsimp only [truncVec]
        by_cases hjk : j.val = k
        · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj
          have h1 : k < k + 1 := by omega
          have h2 : ¬ k < k := by omega
          simp [h1, h2]
        · by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hjk, hlt, hlt']
          · have hlt' : ¬ j.val < k + 1 := by omega
            simp [hjk, hlt, hlt']
      rw [hdecomp, Y.act_add, lat_act_zsmul]
      dsimp only
      rw [Int.mul_comm]
    · rename_i hk
      rw [ih]
      have heq : truncVec v (k + 1) = truncVec v k := by
        funext j
        dsimp only [truncVec]
        have hj := j.isLt
        have h1 : j.val < k + 1 := by omega
        have h2 : j.val < k := by omega
        simp [h1, h2]
      rw [heq]

private lemma part1 (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    ∃ (valMap : TorusKPoints E Y → NeronComponentGroup Y),
      (∀ x y : IntegralTorusPoints E Y, x.toK = y.toK → x = y) ∧
      (∀ x : TorusKPoints E Y,
        (valMap x).vec = (fun _ => 0) ↔ ∃ u : IntegralTorusPoints E Y, u.toK = x) ∧
      (∀ c : NeronComponentGroup Y, ∃ x : TorusKPoints E Y, valMap x = c) := by
  let valMap : TorusKPoints E Y → NeronComponentGroup Y := fun x =>
    { vec := fun i => E.val (x.coords i)
      galois_inv := fun g => by
        funext i
        rw [← val_tensorAct E Y g x.coords i, x.galois_inv g] }
  refine ⟨valMap, ?_, ?_, ?_⟩
  · intro x y h
    cases x; cases y; dsimp only at h; subst h; rfl
  · intro x
    constructor
    · intro h
      exact ⟨⟨x, fun i => congrFun h i⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      funext i
      exact u.is_unit i
  · intro c
    refine ⟨{
      coords := fun i => E.Lmul.zsmul (c.vec i) E.varpi
      galois_inv := fun g => by
        funext i
        have h := tensorAct_zsmul_varpi_sumRec E Y g c.vec i Y.rank
        have htr : truncVec c.vec Y.rank = c.vec := by
          funext j; dsimp only [truncVec]; simp [j.isLt]
        rw [htr, c.galois_inv g] at h
        exact h
    }, ?_⟩
    cases c with | mk vec ginv =>
    have hvec : (fun i => E.val (E.Lmul.zsmul (vec i) E.varpi)) = vec := by
      funext i; rw [val_zsmul_ext, E.val_varpi, Int.mul_one]
    dsimp only [valMap]
    congr 1

private lemma part2 (E : UnramExtData) (Y : ZGammaLattice E.Γ) :
    (∀ x : TorusKPoints E Y, ∃ u : IntegralTorusPoints E Y, u.toK = x) ↔
    (∀ c : NeronComponentGroup Y, c.vec = fun _ => 0) := by
  obtain ⟨valMap, _, hexact, hsurj⟩ := part1 E Y
  constructor
  · intro h c
    obtain ⟨x, rfl⟩ := hsurj c
    exact (hexact x).mpr (h x)
  · intro h x
    exact (hexact x).mp (h (valMap x))

/-! ### Part 3: Unramified `SU_3` (`A_2` Outer Automorphism) -/

private def swap2 (v : Fin 2 → Int) : Fin 2 → Int :=
  fun i => v ⟨1 - i.val, by have := i.isLt; omega⟩

private def a2Perm : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩

private def a2IdAut : PinnedAut a2PinnedRootDatum where
  actX := id
  invX := id
  actY := id
  invY := id
  permR := id
  actX_zero := rfl
  actX_add := fun _ _ => rfl
  actY_zero := rfl
  actY_add := fun _ _ => rfl
  left_invX := fun _ => rfl
  right_invX := fun _ => rfl
  left_invY := fun _ => rfl
  right_invY := fun _ => rfl
  preserves_pairing := fun _ _ => rfl
  preserves_roots := fun _ => rfl
  preserves_coroots := fun _ => rfl
  preserves_simple := fun _ => rfl

private def a2OuterAut : PinnedAut a2PinnedRootDatum where
  actX := swap2
  invX := swap2
  actY := swap2
  invY := swap2
  permR := a2Perm
  actX_zero := rfl
  actX_add := fun _ _ => rfl
  actY_zero := rfl
  actY_add := fun _ _ => rfl
  left_invX := fun v => funext fun i => by
    dsimp only [swap2]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  right_invX := fun v => funext fun i => by
    dsimp only [swap2]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  left_invY := fun v => funext fun i => by
    dsimp only [swap2]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  right_invY := fun v => funext fun i => by
    dsimp only [swap2]; congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  preserves_pairing := fun x y => by
    change x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + (x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + 0) =
      x ⟨1, by decide⟩ * y ⟨1, by decide⟩ + (x ⟨0, by decide⟩ * y ⟨0, by decide⟩ + 0)
    omega
  preserves_roots := fun α => by
    match α with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
      funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  preserves_coroots := fun α => by
    match α with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
      funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  preserves_simple := fun α => by
    match α with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl

private def a2UnitaryDatum : PinnedGaloisDatum z2Grp where
  datum := a2PinnedRootDatum
  rho := fun g => match g with | false => a2IdAut | true => a2OuterAut
  rho_one_X := fun _ => rfl
  rho_mul_X := fun g h v => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (a2OuterAut.left_invX v).symm
  rho_one_Y := fun _ => rfl
  rho_mul_Y := fun g h v => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (a2OuterAut.left_invY v).symm

/-! ### Part 4: Discretely Valued Fields & Bruhat-Tits Hyperspecial Subgroups of `SL_2` -/

private lemma vf_add_zero (K : ValuedField) (x : K.Carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

private lemma vf_neg_add (K : ValuedField) (x : K.Carrier) : K.add (K.neg x) x = K.zero := by
  rw [K.add_comm, K.add_neg]

private lemma vf_add_left_cancel (K : ValuedField) {x y z : K.Carrier}
    (h : K.add x y = K.add x z) : y = z := by
  have h1 := congrArg (K.add (K.neg x)) h
  rw [← K.add_assoc, ← K.add_assoc, vf_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private lemma vf_neg_zero (K : ValuedField) : K.neg K.zero = K.zero :=
  vf_add_left_cancel K (by rw [K.add_neg, K.zero_add])

private lemma vf_neg_neg (K : ValuedField) (x : K.Carrier) : K.neg (K.neg x) = x :=
  vf_add_left_cancel K (by rw [K.add_neg, vf_neg_add])

private lemma vf_neg_add_distrib (K : ValuedField) (x y : K.Carrier) :
    K.neg (K.add x y) = K.add (K.neg x) (K.neg y) :=
  vf_add_left_cancel K (by
    rw [K.add_neg, K.add_assoc, ← K.add_assoc y, K.add_comm y (K.neg x), K.add_assoc (K.neg x),
      K.add_neg, vf_add_zero, K.add_neg])

private lemma vf_mul_one (K : ValuedField) (x : K.Carrier) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

private lemma vf_right_distrib (K : ValuedField) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma vf_mul_zero (K : ValuedField) (x : K.Carrier) : K.mul x K.zero = K.zero :=
  vf_add_left_cancel K (by rw [← K.left_distrib, K.zero_add, vf_add_zero])

private lemma vf_zero_mul (K : ValuedField) (x : K.Carrier) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, vf_mul_zero]

private lemma vf_mul_neg (K : ValuedField) (x y : K.Carrier) :
    K.mul x (K.neg y) = K.neg (K.mul x y) :=
  vf_add_left_cancel K (by rw [← K.left_distrib, K.add_neg, vf_mul_zero, K.add_neg])

private lemma vf_neg_mul (K : ValuedField) (x y : K.Carrier) :
    K.mul (K.neg x) y = K.neg (K.mul x y) := by
  rw [K.mul_comm, vf_mul_neg, K.mul_comm]

private lemma vf_inv_mul_cancel (K : ValuedField) {x : K.Carrier} (hx : x ≠ K.zero) :
    K.mul (K.inv x) x = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel x hx]

private lemma vf_mul_ne_zero (K : ValuedField) {x y : K.Carrier}
    (hx : x ≠ K.zero) (hy : y ≠ K.zero) : K.mul x y ≠ K.zero := by
  intro h
  have h1 := congrArg (fun z => K.mul (K.inv x) (K.mul z (K.inv y))) h
  rw [vf_zero_mul, vf_mul_zero, K.mul_assoc, K.mul_inv_cancel y hy, vf_mul_one,
    vf_inv_mul_cancel K hx] at h1
  exact K.zero_ne_one h1.symm

private lemma vf_inv_ne_zero (K : ValuedField) {x : K.Carrier} (hx : x ≠ K.zero) :
    K.inv x ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel x hx
  rw [h, vf_mul_zero] at h1
  exact K.zero_ne_one h1

private lemma vf_val_inv (K : ValuedField) {x : K.Carrier} (hx : x ≠ K.zero) :
    K.val (K.inv x) = - K.val x := by
  have h := K.val_mul x (K.inv x) hx (vf_inv_ne_zero K hx)
  rw [K.mul_inv_cancel x hx, K.val_one] at h
  omega

private lemma vf_inO_zero (K : ValuedField) : K.inO K.zero := Or.inl rfl

private lemma vf_inO_one (K : ValuedField) : K.inO K.one :=
  Or.inr (by rw [K.val_one]; omega)

private lemma vf_inO_neg (K : ValuedField) {x : K.Carrier} (hx : K.inO x) : K.inO (K.neg x) := by
  rcases hx with rfl | hx
  · rw [vf_neg_zero]; exact Or.inl rfl
  · by_cases h0 : x = K.zero
    · subst h0; rw [vf_neg_zero]; exact Or.inl rfl
    · exact Or.inr (by rw [K.val_neg x h0]; exact hx)

private lemma vf_inO_add (K : ValuedField) {x y : K.Carrier}
    (hx : K.inO x) (hy : K.inO y) : K.inO (K.add x y) := by
  by_cases hxy : K.add x y = K.zero
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · rw [K.zero_add]; exact hy
    · rcases hy with rfl | hy
      · rw [vf_add_zero]; exact Or.inr hx
      · by_cases hx0 : x = K.zero
        · subst hx0; rw [K.zero_add]; exact Or.inr hy
        · by_cases hy0 : y = K.zero
          · subst hy0; rw [vf_add_zero]; exact Or.inr hx
          · have hmin := K.val_add_ge x y hx0 hy0 hxy
            exact Or.inr (by omega)

private lemma vf_inO_mul (K : ValuedField) {x y : K.Carrier}
    (hx : K.inO x) (hy : K.inO y) : K.inO (K.mul x y) := by
  by_cases hx0 : x = K.zero
  · subst hx0; rw [vf_zero_mul]; exact Or.inl rfl
  · by_cases hy0 : y = K.zero
    · subst hy0; rw [vf_mul_zero]; exact Or.inl rfl
    · rcases hx with rfl | hx
      · exact absurd rfl hx0
      · rcases hy with rfl | hy
        · exact absurd rfl hy0
        · exact Or.inr (by rw [K.val_mul x y hx0 hy0]; omega)

private lemma vf_add_four (K : ValuedField) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b, K.add_comm b c, K.add_assoc c, ← K.add_assoc]

private lemma vf_det_mul (K : ValuedField) (M N : Mat2 K) :
    (Mat2.mul M N).det = K.mul M.det N.det := by
  dsimp only [Mat2.det, Mat2.mul]
  rw [K.left_distrib, vf_right_distrib, vf_right_distrib,
    K.left_distrib, vf_right_distrib, vf_right_distrib,
    vf_neg_add_distrib, vf_neg_add_distrib, vf_neg_add_distrib]
  -- Cancel the two cross terms: (M.a*N.a)*(M.d*N.c) vs -(M.a*N.b)*(M.c*N.a) etc.
  have h1 : K.mul (K.mul M.a N.a) (K.mul M.c N.b) = K.mul (K.mul M.a N.b) (K.mul M.c N.a) := by
    rw [K.mul_assoc, ← K.mul_assoc N.a, K.mul_comm N.a M.c, K.mul_assoc M.c,
      K.mul_comm N.a N.b, ← K.mul_assoc M.c, K.mul_comm M.c N.b, K.mul_assoc, ← K.mul_assoc]
  have h2 : K.mul (K.mul M.b N.c) (K.mul M.d N.d) = K.mul (K.mul M.b N.d) (K.mul M.d N.c) := by
    rw [K.mul_assoc, ← K.mul_assoc N.c, K.mul_comm N.c M.d, K.mul_assoc M.d,
      K.mul_comm N.c N.d, ← K.mul_assoc M.d, K.mul_comm M.d N.d, K.mul_assoc, ← K.mul_assoc]
  have h3 : K.mul (K.mul M.a N.a) (K.mul M.d N.d) = K.mul (K.mul M.a M.d) (K.mul N.a N.d) := by
    rw [K.mul_assoc, ← K.mul_assoc N.a, K.mul_comm N.a M.d, K.mul_assoc M.d, ← K.mul_assoc]
  have h4 : K.mul (K.mul M.b N.c) (K.mul M.c N.b) = K.mul (K.mul M.b M.c) (K.mul N.b N.c) := by
    rw [K.mul_assoc, ← K.mul_assoc N.c, K.mul_comm N.c M.c, K.mul_assoc M.c,
      K.mul_comm N.c N.b, ← K.mul_assoc]
  have h5 : K.mul (K.mul M.a N.b) (K.mul M.d N.c) = K.mul (K.mul M.a M.d) (K.mul N.b N.c) := by
    rw [K.mul_assoc, ← K.mul_assoc N.b, K.mul_comm N.b M.d, K.mul_assoc M.d, ← K.mul_assoc]
  have h6 : K.mul (K.mul M.b N.d) (K.mul M.c N.a) = K.mul (K.mul M.b M.c) (K.mul N.a N.d) := by
    rw [K.mul_assoc, ← K.mul_assoc N.d, K.mul_comm N.d M.c, K.mul_assoc M.c,
      K.mul_comm N.d N.a, ← K.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  -- Cancel x = (M.a*N.b)*(M.c*N.a) and y = (M.b*N.d)*(M.d*N.c)
  have hcancel : ∀ p q r s x y : K.Carrier,
      K.add (K.add (K.add p x) (K.add q y)) (K.add (K.add (K.neg x) r) (K.add s (K.neg y))) =
      K.add (K.add p q) (K.add r s) := by
    intro p q r s x y
    rw [vf_add_four K (K.add p x) (K.add q y) (K.add (K.neg x) r) (K.add s (K.neg y))]
    rw [vf_add_four K p x (K.neg x) r, K.add_assoc p (K.neg x), ← K.add_assoc (K.neg x) x r,
      vf_neg_add, K.zero_add]
    rw [vf_add_four K q y s (K.neg y), K.add_assoc q s, K.add_comm y (K.neg y), vf_neg_add, vf_add_zero]
    rw [vf_add_four K p r q s]
  rw [K.add_comm (K.mul (K.mul M.a N.b) (K.mul M.c N.a)), hcancel]
  -- RHS
  rw [K.left_distrib, vf_right_distrib, vf_right_distrib,
    vf_mul_neg, vf_neg_mul, vf_neg_mul, vf_mul_neg, vf_neg_neg]
  rw [K.add_comm (K.neg (K.mul (K.mul M.b M.c) (K.mul N.a N.d))), vf_add_four]
  rw [K.add_comm (K.neg (K.mul (K.mul M.a M.d) (K.mul N.b N.c)))]
  exact K.add_comm _ _

private lemma vf_mat_mul_assoc (K : ValuedField) (A B C : Mat2 K) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  have h : ∀ a1 a2 b1 b2 b3 b4 c1 c2 : K.Carrier,
      K.add (K.mul (K.add (K.mul a1 b1) (K.mul a2 b2)) c1)
            (K.mul (K.add (K.mul a1 b3) (K.mul a2 b4)) c2) =
      K.add (K.mul a1 (K.add (K.mul b1 c1) (K.mul b3 c2)))
            (K.mul a2 (K.add (K.mul b2 c1) (K.mul b4 c2))) := by
    intro a1 a2 b1 b2 b3 b4 c1 c2
    rw [vf_right_distrib, vf_right_distrib, K.left_distrib, K.left_distrib,
      K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc, vf_add_four]
  dsimp only [Mat2.mul]
  congr 1 <;> apply h

private lemma gl2_conj_mul (K : ValuedField) (P Q : GL2 K) (M : Mat2 K) :
    (⟨Mat2.mul P.mat Q.mat, by rw [vf_det_mul]; exact vf_mul_ne_zero K P.det_ne_zero Q.det_ne_zero⟩ : GL2 K).conj M =
    P.conj (Q.conj M) := by
  -- Use P.mat * P.invMat = id and Q.mat * Q.invMat = id
  have hinv : ∀ R : GL2 K, Mat2.mul R.invMat R.mat = Mat2.id K := by
    intro R
    dsimp only [Mat2.mul, GL2.invMat, Mat2.id]
    have hd := R.det_ne_zero
    congr 1
    · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul, K.mul_comm R.mat.d R.mat.a]
      exact vf_inv_mul_cancel K hd
    · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul, K.mul_comm R.mat.d R.mat.b,
        K.add_neg, vf_mul_zero]
    · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul, K.mul_comm R.mat.c R.mat.a,
        vf_neg_add, vf_mul_zero]
    · rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, vf_neg_mul, K.mul_comm R.mat.c R.mat.b,
        K.add_comm]
      exact vf_inv_mul_cancel K hd
  have hinv_r : ∀ R : GL2 K, Mat2.mul R.mat R.invMat = Mat2.id K := by
    intro R
    dsimp only [Mat2.mul, GL2.invMat, Mat2.id]
    have hd := R.det_ne_zero
    congr 1
    · rw [← K.mul_assoc, K.mul_comm R.mat.a, K.mul_assoc, ← K.mul_assoc R.mat.b,
        K.mul_comm R.mat.b, K.mul_assoc, ← K.left_distrib, vf_mul_neg]
      exact vf_inv_mul_cancel K hd
    · rw [← K.mul_assoc, K.mul_comm R.mat.a, K.mul_assoc, ← K.mul_assoc R.mat.b,
        K.mul_comm R.mat.b, K.mul_assoc, ← K.left_distrib, vf_mul_neg, K.mul_comm R.mat.b R.mat.a,
        vf_neg_add, vf_mul_zero]
    · rw [← K.mul_assoc, K.mul_comm R.mat.c, K.mul_assoc, ← K.mul_assoc R.mat.d,
        K.mul_comm R.mat.d, K.mul_assoc, ← K.left_distrib, vf_mul_neg, K.mul_comm R.mat.c R.mat.d,
        K.add_neg, vf_mul_zero]
    · rw [← K.mul_assoc, K.mul_comm R.mat.c, K.mul_assoc, ← K.mul_assoc R.mat.d,
        K.mul_comm R.mat.d, K.mul_assoc, ← K.left_distrib, vf_mul_neg, K.mul_comm R.mat.c R.mat.b,
        K.mul_comm R.mat.d R.mat.a, K.add_comm]
      exact vf_inv_mul_cancel K hd
  have hid_l : ∀ A : Mat2 K, Mat2.mul (Mat2.id K) A = A := by
    intro A; cases A; dsimp only [Mat2.mul, Mat2.id]
    congr 1 <;> rw [K.one_mul, vf_zero_mul] <;> first | exact vf_add_zero K _ | exact K.zero_add _
  have hid_r : ∀ A : Mat2 K, Mat2.mul A (Mat2.id K) = A := by
    intro A; cases A; dsimp only [Mat2.mul, Mat2.id]
    congr 1 <;> rw [vf_mul_one, vf_mul_zero] <;> first | exact vf_add_zero K _ | exact K.zero_add _
  -- Show (P*Q).invMat = Q.invMat * P.invMat
  let PQ : GL2 K := ⟨Mat2.mul P.mat Q.mat, by rw [vf_det_mul]; exact vf_mul_ne_zero K P.det_ne_zero Q.det_ne_zero⟩
  have hPQinv : PQ.invMat = Mat2.mul Q.invMat P.invMat := by
    have h1 : Mat2.mul (Mat2.mul Q.invMat P.invMat) PQ.mat = Mat2.id K := by
      rw [vf_mat_mul_assoc, ← vf_mat_mul_assoc K P.invMat P.mat Q.mat, hinv P, hid_l, hinv Q]
    calc PQ.invMat = Mat2.mul (Mat2.id K) PQ.invMat := (hid_l _).symm
      _ = Mat2.mul (Mat2.mul (Mat2.mul Q.invMat P.invMat) PQ.mat) PQ.invMat := by rw [h1]
      _ = Mat2.mul (Mat2.mul Q.invMat P.invMat) (Mat2.mul PQ.mat PQ.invMat) := vf_mat_mul_assoc K _ _ _
      _ = Mat2.mul (Mat2.mul Q.invMat P.invMat) (Mat2.id K) := by rw [hinv_r PQ]
      _ = Mat2.mul Q.invMat P.invMat := hid_r _
  dsimp only [GL2.conj]
  rw [hPQinv, vf_mat_mul_assoc, vf_mat_mul_assoc, ← vf_mat_mul_assoc K Q.mat M,
    ← vf_mat_mul_assoc K (Mat2.mul Q.mat M) Q.invMat P.invMat,
    ← vf_mat_mul_assoc K P.mat _ P.invMat]

private lemma normalizer_det_val_even (K : ValuedField) (Q : GL2 K)
    (hnorm : ∀ M : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K (Q.conj M)) :
    K.val Q.mat.det % 2 = 0 := by
  let a := Q.mat.a; let b := Q.mat.b; let c := Q.mat.c; let d := Q.mat.d
  let Δ := Q.mat.det
  have hΔ : Δ ≠ K.zero := Q.det_ne_zero
  -- Test E12 = [[1, 1], [0, 1]] ∈ SL_2(O_K)
  have hE12 : isStdHyperspecial K ⟨K.one, K.one, K.zero, K.one⟩ := by
    refine ⟨?_, vf_inO_one K, vf_inO_one K, vf_inO_zero K, vf_inO_one K⟩
    dsimp only [Mat2.det]; rw [K.one_mul, vf_mul_zero, vf_neg_zero, vf_add_zero]
  have hQ12 := hnorm _ hE12
  -- (Q.conj E12).b = dInv * (a * a) and (Q.conj E12).c = dInv * (-(c * c))
  have ha2 : K.inO (K.mul (K.inv Δ) (K.mul a a)) := by
    have hb := hQ12.2.2.1
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat] at hb
    have hsimp : K.add (K.mul (K.add (K.mul a K.one) (K.mul b K.zero)) (K.mul (K.inv Δ) (K.neg b)))
        (K.mul (K.add (K.mul a K.one) (K.mul b K.one)) (K.mul (K.inv Δ) a)) =
        K.mul (K.inv Δ) (K.mul a a) := by
      rw [vf_mul_one, vf_mul_zero, vf_add_zero, vf_mul_one, vf_right_distrib,
        ← K.mul_assoc a (K.inv Δ), K.mul_comm a (K.inv Δ), K.mul_assoc (K.inv Δ) a,
        ← K.mul_assoc a (K.inv Δ), K.mul_comm a (K.inv Δ), K.mul_assoc (K.inv Δ) a,
        ← K.mul_assoc b (K.inv Δ), K.mul_comm b (K.inv Δ), K.mul_assoc (K.inv Δ) b,
        vf_mul_neg, K.mul_comm b a, ← K.add_assoc, K.add_comm (K.mul (K.inv Δ) (K.neg _)),
        K.add_assoc, ← K.left_distrib, vf_neg_add, vf_mul_zero, vf_add_zero]
    rw [hsimp] at hb; exact hb
  have hc2 : K.inO (K.mul (K.inv Δ) (K.mul c c)) := by
    have hc := hQ12.2.2.2.1
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat] at hc
    have hsimp : K.add (K.mul (K.add (K.mul c K.one) (K.mul d K.zero)) (K.mul (K.inv Δ) d))
        (K.mul (K.add (K.mul c K.one) (K.mul d K.one)) (K.mul (K.inv Δ) (K.neg c))) =
        K.neg (K.mul (K.inv Δ) (K.mul c c)) := by
      rw [vf_mul_one, vf_mul_zero, vf_add_zero, vf_mul_one, vf_right_distrib,
        ← K.mul_assoc c (K.inv Δ), K.mul_comm c (K.inv Δ), K.mul_assoc (K.inv Δ) c,
        ← K.mul_assoc c (K.inv Δ), K.mul_comm c (K.inv Δ), K.mul_assoc (K.inv Δ) c,
        ← K.mul_assoc d (K.inv Δ), K.mul_comm d (K.inv Δ), K.mul_assoc (K.inv Δ) d,
        K.mul_comm c d, vf_mul_neg, K.add_comm (K.mul (K.inv Δ) (K.neg (K.mul c c))),
        ← K.add_assoc, ← K.left_distrib, vf_mul_neg, K.add_neg, vf_mul_zero, K.zero_add, vf_mul_neg]
    rw [hsimp] at hc
    have hc' := vf_inO_neg K hc
    rw [vf_neg_neg] at hc'; exact hc'
  -- Test E21 = [[1, 0], [1, 1]] ∈ SL_2(O_K)
  have hE21 : isStdHyperspecial K ⟨K.one, K.zero, K.one, K.one⟩ := by
    refine ⟨?_, vf_inO_one K, vf_inO_zero K, vf_inO_one K, vf_inO_one K⟩
    dsimp only [Mat2.det]; rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
  have hQ21 := hnorm _ hE21
  have hb2 : K.inO (K.mul (K.inv Δ) (K.mul b b)) := by
    have hb := hQ21.2.2.1
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat] at hb
    have hsimp : K.add (K.mul (K.add (K.mul a K.one) (K.mul b K.one)) (K.mul (K.inv Δ) (K.neg b)))
        (K.mul (K.add (K.mul a K.zero) (K.mul b K.one)) (K.mul (K.inv Δ) a)) =
        K.neg (K.mul (K.inv Δ) (K.mul b b)) := by
      rw [vf_mul_one, vf_mul_zero, K.zero_add, vf_mul_one, vf_right_distrib,
        ← K.mul_assoc a (K.inv Δ), K.mul_comm a (K.inv Δ), K.mul_assoc (K.inv Δ) a,
        ← K.mul_assoc b (K.inv Δ), K.mul_comm b (K.inv Δ), K.mul_assoc (K.inv Δ) b,
        ← K.mul_assoc b (K.inv Δ), K.mul_comm b (K.inv Δ), K.mul_assoc (K.inv Δ) b,
        vf_mul_neg, vf_mul_neg, K.mul_comm b a, K.add_comm (K.neg (K.mul (K.inv Δ) (K.mul a b))),
        K.add_assoc, vf_neg_add, vf_add_zero, vf_mul_neg, vf_mul_neg]
    rw [hsimp] at hb
    have hb' := vf_inO_neg K hb
    rw [vf_neg_neg] at hb'; exact hb'
  have hd2 : K.inO (K.mul (K.inv Δ) (K.mul d d)) := by
    have hc := hQ21.2.2.2.1
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat] at hc
    have hsimp : K.add (K.mul (K.add (K.mul c K.one) (K.mul d K.one)) (K.mul (K.inv Δ) d))
        (K.mul (K.add (K.mul c K.zero) (K.mul d K.one)) (K.mul (K.inv Δ) (K.neg c))) =
        K.mul (K.inv Δ) (K.mul d d) := by
      rw [vf_mul_one, vf_mul_zero, K.zero_add, vf_mul_one, vf_right_distrib,
        ← K.mul_assoc c (K.inv Δ), K.mul_comm c (K.inv Δ), K.mul_assoc (K.inv Δ) c,
        ← K.mul_assoc d (K.inv Δ), K.mul_comm d (K.inv Δ), K.mul_assoc (K.inv Δ) d,
        ← K.mul_assoc d (K.inv Δ), K.mul_comm d (K.inv Δ), K.mul_assoc (K.inv Δ) d,
        vf_mul_neg, K.mul_comm d c, K.add_comm (K.mul (K.inv Δ) (K.mul c d)),
        K.add_assoc, ← K.left_distrib, K.add_neg, vf_mul_zero, vf_add_zero]
    rw [hsimp] at hc; exact hc
  -- Extract 2 * val x ≥ val Δ for each nonzero entry x ∈ {a, b, c, d}
  have hsq : ∀ x : K.Carrier, K.inO (K.mul (K.inv Δ) (K.mul x x)) → x ≠ K.zero →
      K.val Δ ≤ 2 * K.val x := by
    intro x hox hx
    have hxx : K.mul x x ≠ K.zero := vf_mul_ne_zero K hx hx
    have hne : K.mul (K.inv Δ) (K.mul x x) ≠ K.zero := vf_mul_ne_zero K (vf_inv_ne_zero K hΔ) hxx
    rcases hox with h0 | hv
    · exact absurd h0 hne
    · rw [K.val_mul (K.inv Δ) (K.mul x x) (vf_inv_ne_zero K hΔ) hxx,
        vf_val_inv K hΔ, K.val_mul x x hx hx] at hv
      omega
  -- If val Δ is odd, then val (a*d) ≥ val Δ + 1 (if ≠ 0) and val (b*c) ≥ val Δ + 1 (if ≠ 0), contradiction!
  by_cases heven : K.val Δ % 2 = 0
  · exact heven
  · exfalso
    have had : K.mul a d = K.zero ∨ K.val Δ + 1 ≤ K.val (K.mul a d) := by
      by_cases ha0 : a = K.zero
      · left; rw [ha0, vf_zero_mul]
      · by_cases hd0 : d = K.zero
        · left; rw [hd0, vf_mul_zero]
        · right
          have hva := hsq a ha2 ha0
          have hvd := hsq d hd2 hd0
          rw [K.val_mul a d ha0 hd0]
          omega
    have hbc : K.mul b c = K.zero ∨ K.val Δ + 1 ≤ K.val (K.mul b c) := by
      by_cases hb0 : b = K.zero
      · left; rw [hb0, vf_zero_mul]
      · by_cases hc0 : c = K.zero
        · left; rw [hc0, vf_mul_zero]
        · right
          have hvb := hsq b hb2 hb0
          have hvc := hsq c hc2 hc0
          rw [K.val_mul b c hb0 hc0]
          omega
    rcases had with had0 | hadv
    · rcases hbc with hbc0 | hbcv
      · have h0 : Δ = K.zero := by
          dsimp only [Δ, Mat2.det]; rw [had0, hbc0, vf_neg_zero, K.zero_add]
        exact hΔ h0
      · have hbc_ne : K.mul b c ≠ K.zero := by
          intro h0; apply hΔ; dsimp only [Δ, Mat2.det]; rw [had0, h0, vf_neg_zero, K.zero_add]
        have hΔeq : Δ = K.neg (K.mul b c) := by
          dsimp only [Δ, Mat2.det]; rw [had0, K.zero_add]
        rw [hΔeq, K.val_neg _ hbc_ne] at hbcv; omega
    · rcases hbc with hbc0 | hbcv
      · have hΔeq : Δ = K.mul a d := by
          dsimp only [Δ, Mat2.det]; rw [hbc0, vf_neg_zero, vf_add_zero]
        rw [hΔeq] at hadv; omega
      · by_cases had0 : K.mul a d = K.zero
        · have hbc_ne : K.mul b c ≠ K.zero := by
            intro h0; apply hΔ; dsimp only [Δ, Mat2.det]; rw [had0, h0, vf_neg_zero, K.zero_add]
          have hΔeq : Δ = K.neg (K.mul b c) := by
            dsimp only [Δ, Mat2.det]; rw [had0, K.zero_add]
          rw [hΔeq, K.val_neg _ hbc_ne] at hbcv; omega
        · by_cases hbc0 : K.mul b c = K.zero
          · have hΔeq : Δ = K.mul a d := by
              dsimp only [Δ, Mat2.det]; rw [hbc0, vf_neg_zero, vf_add_zero]
            rw [hΔeq] at hadv; omega
          · have hneg_ne : K.neg (K.mul b c) ≠ K.zero := by
              intro h0; apply hbc0; have := congrArg K.neg h0; rw [vf_neg_neg, vf_neg_zero] at this; exact this
            have hmin := K.val_add_ge (K.mul a d) (K.neg (K.mul b c)) had0 hneg_ne hΔ
            rw [K.val_neg _ hbc0] at hmin
            change min (K.val (K.mul a d)) (K.val (K.mul b c)) ≤ K.val Δ at hmin
            omega

private lemma part4_bt (K : ValuedField) :
    isStdHyperspecial K (Mat2.id K) ∧
    (∀ M N : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K N →
      isStdHyperspecial K (Mat2.mul M N)) ∧
    isTwistedHyperspecial K (Mat2.id K) ∧
    (∀ M N : Mat2 K, isTwistedHyperspecial K M → isTwistedHyperspecial K N →
      isTwistedHyperspecial K (Mat2.mul M N)) ∧
    (∃ M : Mat2 K, isTwistedHyperspecial K M ∧ ¬ isStdHyperspecial K M) ∧
    (∃ P : GL2 K, ∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)) ∧
    (∀ P : GL2 K, P.mat.det = K.one →
      ¬ (∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M))) := by
  have hw : K.varpi ≠ K.zero := K.varpi_ne_zero
  have hwi : K.inv K.varpi ≠ K.zero := vf_inv_ne_zero K hw
  -- Conjugator D_varpi = diag(varpi, 1)
  let P0 : GL2 K :=
    { mat := ⟨K.varpi, K.zero, K.zero, K.one⟩
      det_ne_zero := by
        dsimp only [Mat2.det]; rw [vf_mul_one, vf_zero_mul, vf_neg_zero, vf_add_zero]; exact hw }
  have hP0_conj : ∀ M : Mat2 K,
      P0.conj M = ⟨M.a, K.mul K.varpi M.b, K.mul (K.inv K.varpi) M.c, M.d⟩ := by
    intro M
    have hdet : P0.mat.det = K.varpi := by
      dsimp only [P0, Mat2.det]; rw [vf_mul_one, vf_zero_mul, vf_neg_zero, vf_add_zero]
    dsimp only [GL2.conj, Mat2.mul, GL2.invMat]
    rw [hdet]
    dsimp only [P0]
    congr 1
    · rw [vf_zero_mul, vf_add_zero, vf_mul_one, vf_neg_zero, vf_mul_zero, vf_mul_zero, vf_add_zero,
        K.mul_comm K.varpi M.a, K.mul_assoc, K.mul_inv_cancel K.varpi hw, vf_mul_one]
    · rw [vf_zero_mul, vf_add_zero, vf_neg_zero, vf_mul_zero, vf_mul_zero, K.zero_add,
        vf_zero_mul, vf_add_zero, vf_inv_mul_cancel K hw, vf_mul_one]
    · rw [vf_zero_mul, K.zero_add, K.one_mul, vf_mul_one, vf_neg_zero, vf_mul_zero, vf_mul_zero, vf_add_zero,
        K.mul_comm M.c (K.inv K.varpi)]
    · rw [vf_zero_mul, K.zero_add, K.one_mul, vf_neg_zero, vf_mul_zero, vf_mul_zero, K.zero_add,
        vf_zero_mul, K.zero_add, K.one_mul, vf_inv_mul_cancel K hw, vf_mul_one]
  have hP0_iff : ∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P0.conj M) := by
    intro M
    rw [hP0_conj M]
    dsimp only [isStdHyperspecial, isTwistedHyperspecial, Mat2.det]
    have hbc : K.mul (K.mul K.varpi M.b) (K.mul (K.inv K.varpi) M.c) = K.mul M.b M.c := by
      rw [K.mul_assoc, ← K.mul_assoc M.b, K.mul_comm M.b (K.inv K.varpi),
        ← K.mul_assoc K.varpi, ← K.mul_assoc K.varpi, K.mul_inv_cancel K.varpi hw, K.one_mul]
    have hb : K.mul (K.inv K.varpi) (K.mul K.varpi M.b) = M.b := by
      rw [← K.mul_assoc, vf_inv_mul_cancel K hw, K.one_mul]
    have hc : K.mul K.varpi (K.mul (K.inv K.varpi) M.c) = M.c := by
      rw [← K.mul_assoc, K.mul_inv_cancel K.varpi hw, K.one_mul]
    rw [hbc, hb, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨P0, hP0_iff⟩, ?_⟩
  · -- isStdHyperspecial id
    refine ⟨?_, vf_inO_one K, vf_inO_zero K, vf_inO_zero K, vf_inO_one K⟩
    dsimp only [Mat2.det, Mat2.id]; rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
  · -- isStdHyperspecial closed under mul
    intro M N ⟨hMd, hMa, hMb, hMc, hMd'⟩ ⟨hNd, hNa, hNb, hNc, hNd'⟩
    refine ⟨by rw [vf_det_mul, hMd, hNd, K.one_mul],
      vf_inO_add K (vf_inO_mul K hMa hNa) (vf_inO_mul K hMb hNc),
      vf_inO_add K (vf_inO_mul K hMa hNb) (vf_inO_mul K hMb hNd'),
      vf_inO_add K (vf_inO_mul K hMc hNa) (vf_inO_mul K hMd' hNc),
      vf_inO_add K (vf_inO_mul K hMc hNb) (vf_inO_mul K hMd' hNd')⟩
  · -- isTwistedHyperspecial id
    refine ⟨?_, vf_inO_one K, by dsimp only [Mat2.id]; rw [vf_mul_zero]; exact vf_inO_zero K,
      by dsimp only [Mat2.id]; rw [vf_mul_zero]; exact vf_inO_zero K, vf_inO_one K⟩
    dsimp only [Mat2.det, Mat2.id]; rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
  · -- isTwistedHyperspecial closed under mul
    intro M N ⟨hMd, hMa, hMb, hMc, hMd'⟩ ⟨hNd, hNa, hNb, hNc, hNd'⟩
    refine ⟨by rw [vf_det_mul, hMd, hNd, K.one_mul], ?_, ?_, ?_, ?_⟩
    · dsimp only [Mat2.mul]
      have hbc : K.mul M.b N.c = K.mul (K.mul (K.inv K.varpi) M.b) (K.mul K.varpi N.c) := by
        rw [K.mul_assoc, ← K.mul_assoc M.b, K.mul_comm M.b K.varpi,
          ← K.mul_assoc (K.inv K.varpi), ← K.mul_assoc (K.inv K.varpi), vf_inv_mul_cancel K hw, K.one_mul]
      rw [hbc]; exact vf_inO_add K (vf_inO_mul K hMa hNa) (vf_inO_mul K hMb hNc)
    · dsimp only [Mat2.mul]
      rw [K.left_distrib, ← K.mul_assoc (K.inv K.varpi) M.a, K.mul_comm (K.inv K.varpi) M.a,
        K.mul_assoc M.a, ← K.mul_assoc (K.inv K.varpi) M.b]
      exact vf_inO_add K (vf_inO_mul K hMa hNb) (vf_inO_mul K hMb hNd')
    · dsimp only [Mat2.mul]
      rw [K.left_distrib, ← K.mul_assoc K.varpi M.c, ← K.mul_assoc K.varpi M.d,
        K.mul_comm K.varpi M.d, K.mul_assoc M.d]
      exact vf_inO_add K (vf_inO_mul K hMc hNa) (vf_inO_mul K hMd' hNc)
    · dsimp only [Mat2.mul]
      have hcb : K.mul M.c N.b = K.mul (K.mul K.varpi M.c) (K.mul (K.inv K.varpi) N.b) := by
        rw [K.mul_assoc, ← K.mul_assoc M.c, K.mul_comm M.c (K.inv K.varpi),
          ← K.mul_assoc K.varpi, ← K.mul_assoc K.varpi, K.mul_inv_cancel K.varpi hw, K.one_mul]
      rw [hcb]; exact vf_inO_add K (vf_inO_mul K hMc hNb) (vf_inO_mul K hMd' hNd')
  · -- Distinctness: M = [[1, 0], [varpi⁻¹, 1]]
    refine ⟨⟨K.one, K.zero, K.inv K.varpi, K.one⟩, ?_, ?_⟩
    · refine ⟨?_, vf_inO_one K, by rw [vf_mul_zero]; exact vf_inO_zero K,
        by rw [K.mul_inv_cancel K.varpi hw]; exact vf_inO_one K, vf_inO_one K⟩
      dsimp only [Mat2.det]; rw [K.one_mul, vf_zero_mul, vf_neg_zero, vf_add_zero]
    · intro hstd
      rcases hstd.2.2.2.1 with h0 | hv
      · exact hwi h0
      · rw [vf_val_inv K hw, K.val_varpi] at hv; omega
  · -- Not conjugate in SL_2(K)
    intro P hPdet hPconj
    let Dinv : GL2 K :=
      { mat := ⟨K.inv K.varpi, K.zero, K.zero, K.one⟩
        det_ne_zero := by
          dsimp only [Mat2.det]; rw [vf_mul_one, vf_zero_mul, vf_neg_zero, vf_add_zero]; exact hwi }
    have hDinv_conj : ∀ M : Mat2 K,
        Dinv.conj M = ⟨M.a, K.mul (K.inv K.varpi) M.b, K.mul K.varpi M.c, M.d⟩ := by
      intro M
      have hdet : Dinv.mat.det = K.inv K.varpi := by
        dsimp only [Dinv, Mat2.det]; rw [vf_mul_one, vf_zero_mul, vf_neg_zero, vf_add_zero]
      have hinv_inv : K.inv (K.inv K.varpi) = K.varpi := by
        have h1 := congrArg (K.mul K.varpi) (vf_inv_mul_cancel K hwi)
        rw [vf_mul_one, ← K.mul_assoc, K.mul_comm K.varpi (K.inv (K.inv K.varpi)),
          K.mul_assoc, K.mul_inv_cancel K.varpi hw, vf_mul_one] at h1
        exact h1
      dsimp only [GL2.conj, Mat2.mul, GL2.invMat]
      rw [hdet, hinv_inv]
      dsimp only [Dinv]
      congr 1
      · rw [vf_zero_mul, vf_add_zero, vf_mul_one, vf_neg_zero, vf_mul_zero, vf_mul_zero, vf_add_zero,
          K.mul_comm (K.inv K.varpi) M.a, K.mul_assoc, vf_inv_mul_cancel K hw, vf_mul_one]
      · rw [vf_zero_mul, vf_add_zero, vf_neg_zero, vf_mul_zero, vf_mul_zero, K.zero_add,
          vf_zero_mul, vf_add_zero, K.mul_inv_cancel K.varpi hw, vf_mul_one]
      · rw [vf_zero_mul, K.zero_add, K.one_mul, vf_mul_one, vf_neg_zero, vf_mul_zero, vf_mul_zero, vf_add_zero,
          K.mul_comm M.c K.varpi]
      · rw [vf_zero_mul, K.zero_add, K.one_mul, vf_neg_zero, vf_mul_zero, vf_mul_zero, K.zero_add,
          vf_zero_mul, K.zero_add, K.one_mul, K.mul_inv_cancel K.varpi hw, vf_mul_one]
    have hDinv_std : ∀ M : Mat2 K, isTwistedHyperspecial K M → isStdHyperspecial K (Dinv.conj M) := by
      intro M ⟨hMd, hMa, hMb, hMc, hMd'⟩
      rw [hDinv_conj M]
      refine ⟨?_, hMa, hMb, hMc, hMd'⟩
      dsimp only [Mat2.det] at hMd ⊢
      have hbc : K.mul (K.mul (K.inv K.varpi) M.b) (K.mul K.varpi M.c) = K.mul M.b M.c := by
        rw [K.mul_assoc, ← K.mul_assoc M.b, K.mul_comm M.b K.varpi,
          ← K.mul_assoc (K.inv K.varpi), ← K.mul_assoc (K.inv K.varpi), vf_inv_mul_cancel K hw, K.one_mul]
      rw [hbc]; exact hMd
    let Q : GL2 K :=
      ⟨Mat2.mul Dinv.mat P.mat, by rw [vf_det_mul]; exact vf_mul_ne_zero K Dinv.det_ne_zero P.det_ne_zero⟩
    have hQnorm : ∀ M : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K (Q.conj M) := by
      intro M hM
      rw [gl2_conj_mul K Dinv P M]
      exact hDinv_std _ ((hPconj M).mp hM)
    have heven := normalizer_det_val_even K Q hQnorm
    have hQdet : Q.mat.det = K.inv K.varpi := by
      dsimp only [Q]
      rw [vf_det_mul, hPdet, vf_mul_one]
      dsimp only [Dinv, Mat2.det]
      rw [vf_mul_one, vf_zero_mul, vf_neg_zero, vf_add_zero]
    rw [hQdet, vf_val_inv K hw, K.val_varpi] at heven
    omega

/-! ### Part 5: Concrete `ValuedField` (`ℚ` with 2-adic valuation `v_2`) -/

private def natVal2 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      1 + natVal2 ((n + 1) / 2)
    else 0
termination_by n => n

private lemma natVal2_two_mul (n : Nat) (hn : n ≠ 0) :
    natVal2 (2 * n) = 1 + natVal2 n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h, natVal2]
    have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

private lemma natVal2_odd (n : Nat) (hodd : n % 2 = 1) : natVal2 n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [natVal2]
    have hmod : (k + 1) % 2 ≠ 0 := by omega
    simp [hmod]

private lemma natVal2_mul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal2 (a * b) = natVal2 a + natVal2 b := by
  refine Nat.strongRecOn (motive := fun a => a ≠ 0 → natVal2 (a * b) = natVal2 a + natVal2 b) a (fun a ih ha => ?_) ha
  by_cases h2 : a % 2 = 0
  · have ha' : a / 2 ≠ 0 := by omega
    have hlt : a / 2 < a := by omega
    have h1 : a = 2 * (a / 2) := by omega
    have hmul : a * b = 2 * ((a / 2) * b) := by
      calc a * b = (2 * (a / 2)) * b := by rw [← h1]
        _ = 2 * ((a / 2) * b) := Nat.mul_assoc 2 (a / 2) b
    have hva : natVal2 a = 1 + natVal2 (a / 2) := by
      have hv := natVal2_two_mul (a / 2) ha'; rw [← h1] at hv; exact hv
    rw [hmul, natVal2_two_mul _ (Nat.mul_ne_zero ha' hb), ih (a / 2) hlt ha', hva]
    omega
  · rw [natVal2_odd a (by omega), Nat.zero_add]
    refine Nat.strongRecOn (motive := fun b => b ≠ 0 → natVal2 (a * b) = natVal2 b) b (fun b ihb hb => ?_) hb
    by_cases hb2 : b % 2 = 0
    · have hb' : b / 2 ≠ 0 := by omega
      have hlt : b / 2 < b := by omega
      have h1 : b = 2 * (b / 2) := by omega
      have hmul : a * b = 2 * (a * (b / 2)) := by
        calc a * b = a * (2 * (b / 2)) := by rw [← h1]
          _ = 2 * (a * (b / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
      have hvb : natVal2 b = 1 + natVal2 (b / 2) := by
        have hv := natVal2_two_mul (b / 2) hb'; rw [← h1] at hv; exact hv
      rw [hmul, natVal2_two_mul _ (Nat.mul_ne_zero ha hb'), ihb (b / 2) hlt hb', hvb]
    · have hab_odd : (a * b) % 2 = 1 := by
        have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        rw [Nat.mul_mod, ha1, hb1]
      rw [natVal2_odd (a * b) hab_odd, natVal2_odd b (by omega)]

private lemma pow2_dvd_iff_le_natVal2 (n k : Nat) (hn : n ≠ 0) :
    2 ^ k ∣ n ↔ k ≤ natVal2 n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    constructor
    · rintro ⟨m, hm⟩
      have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm; exact hn hm
      have h2 : n = 2 * (2 ^ k * m) := by
        rw [hm, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      rw [h2, natVal2_two_mul _ (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) hm0)]
      have hle := (ih (2 ^ k * m) (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) hm0)).mp ⟨m, rfl⟩
      omega
    · intro hle
      by_cases h2 : n % 2 = 0
      · have hn' : n / 2 ≠ 0 := by omega
        have hn2 : n = 2 * (n / 2) := by omega
        rw [hn2, natVal2_two_mul _ hn'] at hle
        obtain ⟨m, hm⟩ := (ih (n / 2) hn').mpr (by omega)
        refine ⟨m, ?_⟩
        rw [hn2, hm, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      · rw [natVal2_odd n (by omega)] at hle; omega

private def ratVal2Fn (q : Rat) : Int :=
  (natVal2 q.num.natAbs : Int) - (natVal2 q.den : Int)

private lemma ratVal2_normalize (n : Int) (d : Nat) (hd : d ≠ 0) (hn : n ≠ 0) :
    ratVal2Fn (Rat.normalize n d hd) = (natVal2 n.natAbs : Int) - (natVal2 d : Int) := by
  rw [Rat.normalize_eq hd]
  dsimp only [ratVal2Fn]
  let g := n.natAbs.gcd d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs (Nat.pos_of_ne_zero hd)
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hdvd_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hdvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hnum_abs : (n / (g : Int)).natAbs = n.natAbs / g := by
    rw [Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr hdvd_n), Int.natAbs_natCast]
  have hn_mul : (n.natAbs / g) * g = n.natAbs := Nat.div_mul_cancel hdvd_n
  have hd_mul : (d / g) * g = d := Nat.div_mul_cancel hdvd_d
  have hn_div_ne : n.natAbs / g ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hn_mul; exact Int.natAbs_ne_zero.mpr hn hn_mul.symm
  have hd_div_ne : d / g ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hd_mul; exact hd hd_mul.symm
  have h1 := congrArg natVal2 hn_mul
  have h2 := congrArg natVal2 hd_mul
  rw [natVal2_mul _ _ hn_div_ne hg_ne] at h1
  rw [natVal2_mul _ _ hd_div_ne hg_ne] at h2
  change (natVal2 (n / (g : Int)).natAbs : Int) - (natVal2 (d / g) : Int) = (natVal2 n.natAbs : Int) - (natVal2 d : Int)
  rw [hnum_abs]
  omega

private lemma rat_num_ne_zero {a : Rat} (ha : a ≠ 0) : a.num ≠ 0 := by
  intro h0
  apply ha
  cases a with | mk' num den den_nz reduced =>
  dsimp only at h0
  subst h0
  have hden : den = 1 := by
    have hcop : Nat.Coprime 0 den := reduced
    simpa using hcop
  subst hden
  rfl

private def ratVal2 : ValuedField where
  Carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Rat.inv
  zero_ne_one := by decide
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  val := ratVal2Fn
  val_one := by
    dsimp only [ratVal2Fn]
    have h1 : natVal2 1 = 0 := natVal2_odd 1 (by decide)
    change (natVal2 1 : Int) - (natVal2 1 : Int) = 0
    rw [h1]; omega
  val_neg := fun a _ => by
    dsimp only [ratVal2Fn]
    have h1 : (-a).num = -a.num := by cases a; rfl
    have h2 : (-a).den = a.den := by cases a; rfl
    rw [h1, h2, Int.natAbs_neg]
  val_mul := fun a b ha hb => by
    have han : a.num ≠ 0 := rat_num_ne_zero ha
    have hbn : b.num ≠ 0 := rat_num_ne_zero hb
    rw [Rat.mul_def, ratVal2_normalize _ _ (Nat.mul_ne_zero a.den_nz b.den_nz) (Int.mul_ne_zero han hbn)]
    rw [Int.natAbs_mul, natVal2_mul _ _ (Int.natAbs_ne_zero.mpr han) (Int.natAbs_ne_zero.mpr hbn),
      natVal2_mul _ _ a.den_nz b.den_nz]
    dsimp only [ratVal2Fn]
    omega
  val_add_ge := fun a b ha hb hab => by
    have han : a.num ≠ 0 := rat_num_ne_zero ha
    have hbn : b.num ≠ 0 := rat_num_ne_zero hb
    have hsum_ne : a.num * (b.den : Int) + b.num * (a.den : Int) ≠ 0 := by
      intro h0
      apply hab
      rw [Rat.add_def, h0, Rat.normalize_eq]
      have hgcd : (0 : Int).natAbs.gcd (a.den * b.den) = a.den * b.den := Nat.gcd_zero_left _
      have hdiv : (a.den * b.den) / (a.den * b.den) = 1 := Nat.div_self (Nat.pos_of_ne_zero (Nat.mul_ne_zero a.den_nz b.den_nz))
      simp [hdiv]
    rw [Rat.add_def, ratVal2_normalize _ _ (Nat.mul_ne_zero a.den_nz b.den_nz) hsum_ne]
    rw [natVal2_mul _ _ a.den_nz b.den_nz]
    let k := min (natVal2 (a.num * (b.den : Int)).natAbs) (natVal2 (b.num * (a.den : Int)).natAbs)
    have h1 : 2 ^ k ∣ (a.num * (b.den : Int)).natAbs :=
      (pow2_dvd_iff_le_natVal2 _ k (Int.natAbs_ne_zero.mpr (Int.mul_ne_zero han (by have := b.den_nz; omega)))).mpr (Nat.min_le_left _ _)
    have h2 : 2 ^ k ∣ (b.num * (a.den : Int)).natAbs :=
      (pow2_dvd_iff_le_natVal2 _ k (Int.natAbs_ne_zero.mpr (Int.mul_ne_zero hbn (by have := a.den_nz; omega)))).mpr (Nat.min_le_right _ _)
    have h1i : ((2 ^ k : Nat) : Int) ∣ a.num * (b.den : Int) := Int.ofNat_dvd_left.mpr h1
    have h2i : ((2 ^ k : Nat) : Int) ∣ b.num * (a.den : Int) := Int.ofNat_dvd_left.mpr h2
    have hsum_dvd : 2 ^ k ∣ (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs :=
      Int.ofNat_dvd_left.mp (Int.dvd_add h1i h2i)
    have hk_le : k ≤ natVal2 (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs :=
      (pow2_dvd_iff_le_natVal2 _ k (Int.natAbs_ne_zero.mpr hsum_ne)).mp hsum_dvd
    have hva : natVal2 (a.num * (b.den : Int)).natAbs = natVal2 a.num.natAbs + natVal2 b.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact natVal2_mul _ _ (Int.natAbs_ne_zero.mpr han) b.den_nz
    have hvb : natVal2 (b.num * (a.den : Int)).natAbs = natVal2 b.num.natAbs + natVal2 a.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact natVal2_mul _ _ (Int.natAbs_ne_zero.mpr hbn) a.den_nz
    dsimp only [ratVal2Fn]
    omega
  varpi := 2
  varpi_ne_zero := by decide
  val_varpi := by
    dsimp only [ratVal2Fn]
    have h1 : natVal2 1 = 0 := natVal2_odd 1 (by decide)
    have h2 : natVal2 2 = 1 := by
      have := natVal2_two_mul 1 (by decide); rw [h1] at this; exact this
    change (natVal2 2 : Int) - (natVal2 1 : Int) = 1
    rw [h1, h2]; omega

end OMA.S_mo_282620

theorem OMA.solution : type_of% @OMA.S_mo_282620.main :=
  ⟨OMA.S_mo_282620.part1,
   OMA.S_mo_282620.part2,
   ⟨⟨fun _ => 1, fun _ => rfl⟩, fun h => by
     have h0 := congrFun h ⟨0, by decide⟩; dsimp only at h0; omega⟩,
   fun c => funext fun i => by
     have h := congrFun (c.galois_inv true) i
     dsimp only [OMA.S_mo_282620.norm1AnisotropicLattice] at h
     omega,
   ⟨OMA.S_mo_282620.a2UnitaryDatum, rfl, fun i => if i.val = 0 then 1 else 0, fun h => by
     have h0 := congrFun h ⟨0, by decide⟩
     dsimp only [OMA.S_mo_282620.PinnedGaloisDatum.cocharLattice, OMA.S_mo_282620.a2UnitaryDatum,
       OMA.S_mo_282620.a2OuterAut, OMA.S_mo_282620.swap2] at h0
     omega⟩,
   OMA.S_mo_282620.part4_bt,
   ⟨OMA.S_mo_282620.ratVal2⟩⟩
