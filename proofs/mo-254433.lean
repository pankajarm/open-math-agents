import OMAStatements.S_mo_254433

open OMA.S_mo_254433

private lemma nsmul_add {G : GaloisGroup} (M : GaloisAbModule G) (x : M.Carrier) :
    ∀ a b : Nat, nsmul M (a + b) x = M.add (nsmul M a x) (nsmul M b x)
  | a, 0 => by
    simp only [Nat.add_zero, nsmul]
    rw [M.add_comm, M.zero_add]
  | a, b + 1 => by
    change M.add (nsmul M (a + b) x) x = M.add (nsmul M a x) (M.add (nsmul M b x) x)
    rw [nsmul_add M x a b, M.add_assoc]

private lemma nsmul_mul {G : GaloisGroup} (M : GaloisAbModule G) (x : M.Carrier) :
    ∀ a b : Nat, nsmul M (a * b) x = nsmul M a (nsmul M b x)
  | 0, _ => by simp [nsmul]
  | a + 1, b => by
    rw [Nat.succ_mul, nsmul_add, nsmul_mul M x a b]
    rfl

private lemma nsmul_tate_val {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) :
    ∀ (k : Nat) (x : (tateModule A).Carrier) (n : Nat),
      (nsmul (tateModule A) k x).1 n = nsmul (A.level n) k (x.1 n)
  | 0, _, _ => rfl
  | k + 1, x, n => by
    change (A.level n).add ((nsmul (tateModule A) k x).1 n) (x.1 n) =
      (A.level n).add (nsmul (A.level n) k (x.1 n)) (x.1 n)
    rw [nsmul_tate_val A k x n]

private lemma tate_p_torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p)
    (x : (tateModule A).Carrier)
    (hx : nsmul (tateModule A) p x = (tateModule A).zero) :
    x = (tateModule A).zero := by
  apply Subtype.ext
  funext n
  apply A.incl_inj n
  rw [← x.2 n, A.incl_proj n (x.1 (n + 1)), ← nsmul_tate_val A p x (n + 1), hx]
  exact ((A.incl n).map_zero).symm

private lemma tate_pow_torsion_free {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) :
    ∀ (m : Nat) (x : (tateModule A).Carrier),
      nsmul (tateModule A) (p ^ m) x = (tateModule A).zero → x = (tateModule A).zero
  | 0, x, hx => by
    change (tateModule A).add (tateModule A).zero x = (tateModule A).zero at hx
    rwa [(tateModule A).zero_add] at hx
  | m + 1, x, hx => by
    rw [Nat.pow_succ, nsmul_mul] at hx
    exact tate_p_torsion_free A x (tate_pow_torsion_free A m (nsmul (tateModule A) p x) hx)

theorem OMA.solution : type_of% @OMA.S_mo_254433.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G p A; rfl
  · intro G p A B C ψ φ; rfl
  · intro G p A B e
    refine ⟨⟨tateMap e.toHom, tateMap e.invHom, ?_, ?_⟩, rfl, rfl⟩
    · intro x; exact Subtype.ext (funext fun n => e.left_inv n (x.1 n))
    · intro y; exact Subtype.ext (funext fun n => e.right_inv n (y.1 n))
  · intro G p A m x hx
    exact tate_pow_torsion_free A m x hx
  · intro G p A B φ n x
    refine ⟨?_, rfl⟩
    change (nsmul (tateModule A) (p ^ n) x).1 n = (A.level n).zero
    rw [nsmul_tate_val, A.killed_by_pow]
