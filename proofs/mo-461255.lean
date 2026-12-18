import OMAStatements.S_mo_461255

open OMA.S_mo_461255

namespace OMA_mo_461255

private lemma nsmul_zero (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul, ih, A.add_zero]

private lemma nsmul_add (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a + b) x = A.add (nsmul A a x) (nsmul A b x) := by
  induction b with
  | zero => simp only [Nat.add_zero, nsmul, A.add_zero]
  | succ b ih =>
    rw [Nat.add_succ, nsmul, ih, nsmul, A.add_assoc]

private lemma nsmul_mul (A : AbGroup) (a b : Nat) (x : A.G) :
    nsmul A (a * b) x = nsmul A b (nsmul A a x) := by
  induction b with
  | zero => simp only [Nat.mul_zero, nsmul]
  | succ b ih =>
    rw [Nat.mul_succ, nsmul_add, ih, nsmul]

private lemma hom_nsmul {A B : AbGroup} (f : AbHom A B) (k : Nat) (x : A.G) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => simp only [nsmul, f.map_add, ih]

private lemma nsmul_abInt (k : Nat) (x : Int) : nsmul abInt k x = (k : Int) * x := by
  induction k with
  | zero => simp [nsmul, abInt]
  | succ k ih =>
    change Int.add (nsmul abInt k x) x = ((k + 1 : Nat) : Int) * x
    rw [ih]
    change (k : Int) * x + x = ((k + 1 : Nat) : Int) * x
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

private lemma piKO_two_torsion (d : Nat) (hd : d % 8 = 1 ∨ d % 8 = 5) :
    ∀ y : (piKO d).G, nsmul (piKO d) 2 y = (piKO d).zero := by
  rcases hd with h1 | h5
  · unfold piKO
    rw [h1]
    intro y
    cases y <;> rfl
  · unfold piKO
    rw [h5]
    intro y
    rfl

private lemma piKO_eq_abInt (d : Nat) (hd : d % 8 = 0 ∨ d % 8 = 4) :
    piKO d = abInt := by
  rcases hd with h0 | h4
  · unfold piKO; rw [h0]
    rfl
  · unfold piKO; rw [h4]
    rfl

private lemma KSpQ_torsion (m : Nat) (D : KSp2Data m) (k : Nat) :
    ∀ x : (D.KSpQ k).G, nsmul (D.KSpQ k) (2 ^ k) x = (D.KSpQ k).zero := by
  induction k with
  | zero =>
    intro x
    simp only [Nat.pow_zero, nsmul, (D.KSpQ 0).zero_add]
    exact D.base_zero x
  | succ k ih =>
    intro x
    have hi : (D.iMap k).toFun (nsmul (D.KSpQ (k + 1)) (2 ^ k) x) = (D.KSpQ k).zero := by
      rw [hom_nsmul, ih]
    rcases (D.cofib_exact k).2 _ hi with ⟨y, hy⟩
    have hmod : (4 * m + 4 * (k + 1) - 1 + 6) % 8 = 1 ∨ (4 * m + 4 * (k + 1) - 1 + 6) % 8 = 5 := by
      omega
    have hy2 : nsmul (D.KSpSphere (4 * m + 4 * (k + 1) - 1)) 2 y =
        (D.KSpSphere (4 * m + 4 * (k + 1) - 1)).zero := by
      let iso := D.sphere_bott (4 * m + 4 * (k + 1) - 1)
      have h1 : iso.toHom.toFun (nsmul _ 2 y) = (piKO _).zero := by
        rw [hom_nsmul]
        exact piKO_two_torsion _ hmod _
      have h2 := congrArg iso.invHom.toFun h1
      rw [iso.left_inv, iso.invHom.map_zero] at h2
      exact h2
    calc nsmul (D.KSpQ (k + 1)) (2 ^ (k + 1)) x
        = nsmul (D.KSpQ (k + 1)) (2 ^ k * 2) x := by rw [Nat.pow_succ]
      _ = nsmul (D.KSpQ (k + 1)) 2 (nsmul (D.KSpQ (k + 1)) (2 ^ k) x) := nsmul_mul _ _ _ _
      _ = nsmul (D.KSpQ (k + 1)) 2 ((D.qMap k).toFun y) := by rw [hy]
      _ = (D.qMap k).toFun (nsmul _ 2 y) := (hom_nsmul (D.qMap k) 2 y).symm
      _ = (D.qMap k).toFun _ := by rw [hy2]
      _ = (D.KSpQ (k + 1)).zero := (D.qMap k).map_zero

end OMA_mo_461255

theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D sigmaThetaStar
  have htors := OMA_mo_461255.KSpQ_torsion m D (n - m)
  have hmod : (4 * n + 2 + 6) % 8 = 0 ∨ (4 * n + 2 + 6) % 8 = 4 := by omega
  have hpi : piKO (4 * n + 2 + 6) = abInt := OMA_mo_461255.piKO_eq_abInt _ hmod
  have hiso : AbIso (D.KSpSphere (4 * n + 2)) abInt := hpi ▸ D.sphere_bott (4 * n + 2)
  refine ⟨htors, ⟨hiso⟩, fun x => ?_⟩
  have h1 : hiso.toHom.toFun (sigmaThetaStar.toFun (nsmul (D.KSpQ (n - m)) (2 ^ (n - m)) x)) = abInt.zero := by
    rw [htors x, sigmaThetaStar.map_zero, hiso.toHom.map_zero]
  rw [OMA_mo_461255.hom_nsmul, OMA_mo_461255.hom_nsmul] at h1
  let z : Int := hiso.toHom.toFun (sigmaThetaStar.toFun x)
  have h1' : ((2 ^ (n - m) : Nat) : Int) * z = 0 := by
    rw [← OMA_mo_461255.nsmul_abInt]
    exact h1
  have hpow_ne : ((2 ^ (n - m) : Nat) : Int) ≠ 0 := by
    have : 0 < 2 ^ (n - m) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have h0 : hiso.toHom.toFun (sigmaThetaStar.toFun x) = abInt.zero := by
    rcases Int.mul_eq_zero.mp h1' with h2 | h2
    · exact absurd h2 hpow_ne
    · exact h2
  have h3 := congrArg hiso.invHom.toFun h0
  rw [hiso.left_inv, hiso.invHom.map_zero] at h3
  exact h3
