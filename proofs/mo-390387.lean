import OMAStatements.S_mo_390387

namespace OMA.S_mo_390387

private lemma part1 (n a b : Nat) (i : Fin (n + 1)) :
    cycIter (a + 1) i = cycShift (cycIter a i) ∧
    cycIter a (cycIter b i) = cycIter (a + b) i ∧
    cycIter (n + 1) i = i ∧
    (∀ j : Fin (n + 1),
      cycShift (coface ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i) =
      coface ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (cycShift i)) ∧
    cycShift (coface ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i) =
      coface ⟨0, Nat.zero_lt_succ (n + 1)⟩ i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    dsimp [cycIter, cycShift]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · apply Fin.ext
    dsimp [cycIter]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm b a]
  · apply Fin.ext
    dsimp [cycIter]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · intro j
    apply Fin.ext
    unfold coface
    split
    · split
      · rename_i h1 h2
        dsimp [cycShift] at h1 h2 ⊢
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · rename_i h1 h2
        dsimp [cycShift] at h1 h2 ⊢
        have : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        omega
    · split
      · rename_i h1 h2
        dsimp [cycShift] at h1 h2 ⊢
        by_cases hlast : i.val = n
        · rw [hlast, Nat.mod_self, Nat.mod_self]
        · have : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
      · rename_i h1 h2
        dsimp [cycShift] at h1 h2 ⊢
        have hne : i.val ≠ n := by
          intro hlast
          have : (i.val + 1) % (n + 1) = 0 := by rw [hlast]; exact Nat.mod_self (n + 1)
          omega
        have hi1 : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hi1]
        exact Nat.mod_eq_of_lt (by omega)
  · apply Fin.ext
    simp only [cycShift, coface]
    have hlt : i.val < n + 1 := i.isLt
    rw [if_pos hlt]
    dsimp
    exact Nat.mod_eq_of_lt (by omega)

private lemma part2 (n : Nat) (i : Fin (n + 1)) :
    reflOp (reflOp i) = i ∧
    reflOp (cycShift (reflOp (cycShift i))) = i ∧
    (∀ j : Fin (n + 2),
      reflOp (coface j i) = coface (reflOp j) (reflOp i)) ∧
    (∀ (j : Fin (n + 1)) (k : Fin (n + 2)),
      reflOp (codeg j k) = codeg (reflOp j) (reflOp k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext
    dsimp [reflOp]
    omega
  · apply Fin.ext
    dsimp [reflOp, cycShift]
    by_cases hlast : i.val = n
    · rw [hlast, Nat.mod_self]
      have h1 : n - 0 = n := by omega
      rw [h1, Nat.mod_self]
      omega
    · have h1 : (i.val + 1) % (n + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : (n - (i.val + 1) + 1) % (n + 1) = n - (i.val + 1) + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2]
      omega
  · intro j
    apply Fin.ext
    unfold coface
    split <;> split <;> dsimp [reflOp] at * <;> omega
  · intro j k
    have hrj : (reflOp j).val = n - j.val := rfl
    have hrk : (reflOp k).val = n + 1 - k.val := rfl
    apply Fin.ext
    unfold codeg
    split <;> split <;> dsimp [reflOp] <;> omega

private lemma part3 (S G : Type) (mulS : S → S → S) (eS : S) (mulG : G → G → G) (eG : G)
    (actS : G → S → S) (actG : G → S → G)
    (hS_assoc : ∀ a b c : S, mulS (mulS a b) c = mulS a (mulS b c))
    (hS_id : ∀ a : S, mulS eS a = a ∧ mulS a eS = a)
    (hG_assoc : ∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c))
    (hG_id : ∀ a : G, mulG eG a = a ∧ mulG a eG = a)
    (hactS_mul : ∀ g s1 s2, actS g (mulS s1 s2) = mulS (actS g s1) (actS (actG g s1) s2))
    (hactG_mul : ∀ g s1 s2, actG g (mulS s1 s2) = actG (actG g s1) s2)
    (hactS_act : ∀ g1 g2 s, actS (mulG g1 g2) s = actS g1 (actS g2 s))
    (hactG_act : ∀ g1 g2 s, actG (mulG g1 g2) s = mulG (actG g1 (actS g2 s)) (actG g2 s))
    (hact_eG : ∀ s, actS eG s = s ∧ actG eG s = eG)
    (hact_eS : ∀ g, actS g eS = eS ∧ actG g eS = g) :
    (∀ x y z : S × G,
      zsMul mulS mulG actS actG (zsMul mulS mulG actS actG x y) z =
      zsMul mulS mulG actS actG x (zsMul mulS mulG actS actG y z)) ∧
    (∀ x : S × G,
      zsMul mulS mulG actS actG (eS, eG) x = x ∧
      zsMul mulS mulG actS actG x (eS, eG) = x) := by
  refine ⟨?_, ?_⟩
  · intro ⟨s1, g1⟩ ⟨s2, g2⟩ ⟨s3, g3⟩
    apply Prod.ext
    · dsimp [zsMul]
      rw [hactS_mul, hactS_act, hS_assoc]
    · dsimp [zsMul]
      rw [hactG_mul, hactG_act, hG_assoc]
  · intro ⟨s, g⟩
    constructor
    · apply Prod.ext
      · dsimp [zsMul]; rw [(hact_eG s).1, (hS_id s).1]
      · dsimp [zsMul]; rw [(hact_eG s).2, (hG_id g).1]
    · apply Prod.ext
      · dsimp [zsMul]; rw [(hact_eS g).1, (hS_id s).2]
      · dsimp [zsMul]; rw [(hact_eS g).2, (hG_id g).2]

private lemma part4 (n : Nat) :
    orderDihedral n = 2 * orderCyclic n ∧
    orderCyclic n ∣ orderSym n ∧
    orderSym n ∣ orderHyperoct n ∧
    orderDihedral n ∣ orderHyperoct n := by
  have h1 : orderDihedral n = 2 * orderCyclic n := rfl
  have h2 : orderCyclic n ∣ orderSym n := by
    cases n with
    | zero => exact ⟨1, rfl⟩
    | succ k => exact ⟨orderSym k, rfl⟩
  have h3 : orderSym n ∣ orderHyperoct n := by
    exact ⟨2 ^ (n + 1), Nat.mul_comm _ _⟩
  have h4 : orderDihedral n ∣ orderHyperoct n := by
    rcases h2 with ⟨q, hq⟩
    refine ⟨2 ^ n * q, ?_⟩
    rw [h1, orderHyperoct, hq, Nat.pow_succ]
    have hmul : 2 ^ n * 2 * (orderCyclic n * q) = 2 * orderCyclic n * (2 ^ n * q) := by
      rw [Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc 2 (2 ^ n),
          ← Nat.mul_assoc (2 ^ n) (orderCyclic n) q,
          Nat.mul_comm (2 ^ n) (orderCyclic n),
          Nat.mul_assoc (orderCyclic n) (2 ^ n) q,
          ← Nat.mul_assoc 2 (orderCyclic n)]
    exact hmul
  exact ⟨h1, h2, h3, h4⟩

end OMA.S_mo_390387

theorem OMA.solution : type_of% @OMA.S_mo_390387.main :=
  ⟨OMA.S_mo_390387.part1, OMA.S_mo_390387.part2, OMA.S_mo_390387.part3, OMA.S_mo_390387.part4⟩
