import OMAStatements.S_mo_415003
import Mathlib

namespace OMA.W256c
open OMA.S_mo_415003

variable {z : Bool} {n : ℕ}

instance instMul : Mul (Signed n) :=
  ⟨fun g h => ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩⟩
instance instOne : One (Signed n) := ⟨⟨1, fun _ => 1⟩⟩
instance instInv : Inv (Signed n) :=
  ⟨fun g => ⟨g.perm⁻¹, fun i => (g.sign (g.perm⁻¹.symm i))⁻¹⟩⟩

theorem sext {g h : Signed n} (h1 : g.perm = h.perm) (h2 : g.sign = h.sign) : g = h := by
  cases g; cases h; cases h1; cases h2; rfl

@[simp] theorem mul_perm' (g h : Signed n) : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_sign' (g h : Signed n) (i : Fin n) :
    (g * h).sign i = g.sign i * h.sign (g.perm.symm i) := rfl
@[simp] theorem one_perm' : (1 : Signed n).perm = 1 := rfl
@[simp] theorem one_sign' (i : Fin n) : (1 : Signed n).sign i = 1 := rfl
@[simp] theorem inv_perm' (g : Signed n) : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] theorem inv_sign' (g : Signed n) (i : Fin n) :
    g⁻¹.sign i = (g.sign (g.perm⁻¹.symm i))⁻¹ := rfl

instance instGroup : Group (Signed n) := Group.ofLeftAxioms
  (fun a b c => sext (by simp [mul_assoc]) (funext fun i => by
    simp [mul_assoc, Equiv.Perm.mul_def]))
  (fun a => sext (by simp) (funext fun i => by simp [Equiv.Perm.one_symm]))
  (fun a => sext (by simp) (funext fun i => by simp))

theorem card_signed : Nat.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (signedEquiv n), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, mul_comm]

theorem col_mul (g h : Signed n) (v : Row z n) : col (g * h) v = col g (col h v) := by
  funext i
  simp only [col, mul_sign', mul_perm', mul_smul, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

theorem col_one (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  simp only [col, one_sign', one_smul, one_perm']
  rfl

theorem val_smul (u : ℤˣ) (x : Entry z) : (u • x).val = (u : ℤ) * x.val := rfl

instance instAct : MulAction (Signed n) (Direction z n) where
  smul g d := colDirection g d
  one_smul d := by
    induction d using Quotient.inductionOn with
    | h v =>
      change (Quotient.mk _ (col 1 v) : Direction z n) = Quotient.mk _ v
      rw [col_one]
  mul_smul g h d := by
    induction d using Quotient.inductionOn with
    | h v =>
      change (Quotient.mk _ (col (g * h) v) : Direction z n) = Quotient.mk _ (col g (col h v))
      rw [col_mul]

theorem smul_dir (g : Signed n) (v : Row z n) :
    g • direction v = direction (col g v) := rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem dir_eq {v w : Row z n} (h : direction v = direction w) : ∃ u : ℤˣ, u • w = v := by
  have := Quotient.exact h
  exact this

set_option synthInstance.maxHeartbeats 400000 in
theorem dir_smul (u : ℤˣ) (v : Row z n) : direction (u • v) = direction v :=
  Quotient.sound ⟨u, rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem det_ne_iff (A B : Square z n) (σ : Fin n → Fin n) (hσ : Function.Injective σ)
    (c : Signed n) (h : ∀ i, direction (B i) = direction (col c (A (σ i)))) :
    (intMatrix B).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  choose u hu using fun i => dir_eq (h i)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have hB : intMatrix B = Matrix.of (fun i j => (u i : ℤ) *
      (Matrix.of (fun i j => (c.sign j : ℤ) *
        (((intMatrix A).submatrix p id).submatrix id c.perm.symm) i j)) i j) := by
    ext i j
    change (B i j).val = _
    rw [← hu i]
    rfl
  rw [hB, Matrix.det_mul_column, Matrix.det_mul_row, Matrix.det_permute', Matrix.det_permute]
  simp [Finset.prod_ne_zero_iff, Units.ne_zero]

set_option synthInstance.maxHeartbeats 400000 in
theorem dir_inj (A : Valid z n) : Function.Injective (fun i => direction (A.val i)) := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ := dir_eq hij
  apply A.2
  rw [← Matrix.det_updateRow_add_smul_self _ hne (-(u : ℤ))]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro k
  rw [Matrix.updateRow_self]
  change (A.val i k).val + -(u : ℤ) * (A.val j k).val = 0
  rw [← hu]
  change (u : ℤ) * (A.val j k).val + -(u : ℤ) * (A.val j k).val = 0
  ring

open Classical in
noncomputable def rowSet (A : Square z n) : Finset (Direction z n) :=
  Finset.univ.image (fun i => direction (A i))

open Classical in
theorem bt_of (s : Finset (Direction z n)) (A : Square z n) (c : Signed n)
    (hs : s = Finset.univ.image (fun i => direction (col c (A i))))
    (hinj : Function.Injective (fun i => direction (col c (A i)))) :
    basisTest s ↔ (intMatrix A).det ≠ 0 := by
  have hcard : s.card = n := by
    rw [hs, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have key : (intMatrix (representativeMatrix s hcard)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
    have hmem : ∀ i, ∃ j, direction (col c (A j)) = ((s.equivFinOfCardEq hcard).symm i).val := by
      intro i
      have hm := ((s.equivFinOfCardEq hcard).symm i).2
      generalize ((s.equivFinOfCardEq hcard).symm i).val = x at hm ⊢
      rw [hs, Finset.mem_image] at hm
      obtain ⟨j, -, hj⟩ := hm
      exact ⟨j, hj⟩
    choose σ hσ using hmem
    apply det_ne_iff _ _ σ _ c
    · intro i
      rw [hσ i]
      exact Quotient.out_eq _
    · intro i i' hii
      have h1 := hσ i
      rw [hii, hσ i'] at h1
      exact (s.equivFinOfCardEq hcard).symm.injective (Subtype.ext h1.symm)
  exact ⟨fun ⟨h, hd⟩ => key.1 hd, fun hd => ⟨hcard, key.2 hd⟩⟩

open Classical in
theorem rep_rowSet (s : Finset (Direction z n)) (h : s.card = n) :
    s = Finset.univ.image (fun i => direction (col 1 (representativeMatrix s h i))) := by
  ext d
  simp only [col_one, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hd
    refine ⟨s.equivFinOfCardEq h ⟨d, hd⟩, ?_⟩
    change direction (Quotient.out _) = d
    rw [Equiv.symm_apply_apply]
    exact Quotient.out_eq _
  · rintro ⟨i, rfl⟩
    change direction (Quotient.out _) ∈ s
    rw [show direction (Quotient.out ((s.equivFinOfCardEq h).symm i).val) =
      ((s.equivFinOfCardEq h).symm i).val from Quotient.out_eq _]
    exact ((s.equivFinOfCardEq h).symm i).2

theorem rep_inj (s : Finset (Direction z n)) (h : s.card = n) (g : Signed n) :
    Function.Injective (fun i => direction (col g (representativeMatrix s h i))) := by
  intro i j hij
  have h1 : g • ((s.equivFinOfCardEq h).symm i).val = g • ((s.equivFinOfCardEq h).symm j).val := by
    have e1 : direction (representativeMatrix s h i) = ((s.equivFinOfCardEq h).symm i).val :=
      Quotient.out_eq _
    have e2 : direction (representativeMatrix s h j) = ((s.equivFinOfCardEq h).symm j).val :=
      Quotient.out_eq _
    rw [← e1, ← e2, smul_dir, smul_dir]
    exact hij
  exact (s.equivFinOfCardEq h).symm.injective (Subtype.ext (smul_left_cancel g h1))

open Classical in
theorem bt_image (s : Finset (Direction z n)) (g : Signed n) (hs : basisTest s) :
    basisTest (s.image (colDirection g)) := by
  obtain ⟨h, hd⟩ := hs
  rw [bt_of _ (representativeMatrix s h) g _ (rep_inj s h g)]
  · exact hd
  · conv_lhs => rw [rep_rowSet s h, Finset.image_image]
    simp only [Function.comp_def, col_one]
    rfl

abbrev BT (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

open Classical in
noncomputable instance instActBT : MulAction (Signed n) (BT z n) where
  smul g s := ⟨s.1.image (colDirection g), bt_image s.1 g s.2⟩
  one_smul s := Subtype.ext (by
    change s.1.image (fun d => (1 : Signed n) • d) = s.1
    simp)
  mul_smul g h s := Subtype.ext (by
    change s.1.image (fun d => (g * h) • d) = (s.1.image (fun d => h • d)).image (fun d => g • d)
    rw [Finset.image_image]
    simp [Function.comp_def, mul_smul])

theorem fix_card (g : Signed n) :
    fixedBasisCount z g = Nat.card (MulAction.fixedBy (BT z n) g) := by
  unfold fixedBasisCount
  apply Nat.card_congr
  exact { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
          invFun := fun y => ⟨y.1.1, y.1.2, congrArg Subtype.val y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem rowSet_transform (r c : Signed n) (A : Square z n) :
    rowSet (transform r c A) = (rowSet A).image (colDirection c) := by
  have key : ∀ i, direction ((transform r c A) i) =
      colDirection c (direction (A (r.perm.symm i))) := fun i => dir_smul _ _
  ext d
  simp only [rowSet, Finset.mem_image, Finset.mem_univ, true_and, key]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨r.perm i, by simp⟩

theorem bt_rowSet (A : Valid z n) : basisTest (rowSet A.val) :=
  (bt_of _ A.val 1 (by simp [rowSet, col_one]) (by simpa [col_one] using dir_inj A)).2 A.2

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem rowmatch (A B : Valid z n) (h : rowSet B.val = rowSet A.val) :
    ∃ r : Signed n, transform r 1 B.val = A.val := by
  have hmem : ∀ i, ∃ j, direction (B.val j) = direction (A.val i) := by
    intro i
    have : direction (A.val i) ∈ rowSet B.val := by
      rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa [rowSet] using this
  choose σ hσ using hmem
  have hinj : Function.Injective σ := fun i i' hii =>
    dir_inj A (by simp only; rw [← hσ i, ← hσ i', hii])
  choose u hu using fun i => dir_eq (hσ i).symm
  let p := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨⟨p.symm, u⟩, ?_⟩
  funext i
  change u i • col 1 (B.val (p.symm.symm i)) = A.val i
  rw [col_one, Equiv.symm_symm]
  exact hu i

open Classical in
noncomputable def F (z : Bool) (n : ℕ) :
    Classes z n → MulAction.orbitRel.Quotient (Signed n) (BT z n) :=
  Quot.lift (fun A => Quotient.mk _ ⟨rowSet A.val, bt_rowSet A⟩) (by
    rintro A B ⟨r, c, h⟩
    apply Eq.symm
    apply Quotient.sound
    show _ ∈ MulAction.orbit _ _
    refine ⟨c, Subtype.ext ?_⟩
    change (rowSet A.val).image (colDirection c) = rowSet B.val
    rw [← h, rowSet_transform])

set_option synthInstance.maxHeartbeats 400000 in
open Classical in
theorem F_bij : Function.Bijective (F z n) := by
  constructor
  · intro a b
    induction a using Quot.ind with | mk A => ?_
    induction b using Quot.ind with | mk B => ?_
    intro hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    have hg' : (rowSet B.val).image (colDirection g) = rowSet A.val := congrArg Subtype.val hg
    have hB' : (intMatrix (transform 1 g B.val)).det ≠ 0 :=
      (det_ne_iff B.val (transform 1 g B.val) id Function.injective_id g
        (fun i => dir_smul _ _)).2 B.2
    let B' : Valid z n := ⟨transform 1 g B.val, hB'⟩
    obtain ⟨r, hr⟩ := rowmatch A B' (by
      change rowSet (transform 1 g B.val) = _
      rw [rowSet_transform, hg'])
    calc Quot.mk _ A = Quot.mk _ B' := (Quot.sound ⟨r, 1, hr⟩).symm
      _ = Quot.mk _ B := (Quot.sound ⟨1, g, rfl⟩).symm
  · intro q
    induction q using Quotient.inductionOn with | h s => ?_
    obtain ⟨h, hd⟩ := s.2
    refine ⟨Quot.mk _ ⟨representativeMatrix s.1 h, hd⟩, ?_⟩
    change Quotient.mk _ _ = Quotient.mk _ s
    congr 1
    apply Subtype.ext
    have := rep_rowSet s.1 h
    simp only [col_one] at this
    exact this.symm

end OMA.W256c

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  have hcls := Nat.card_congr (Equiv.ofBijective _ (OMA.W256c.F_bij (z := z) (n := n)))
  have hsum : ∑ g : OMA.S_mo_415003.Signed n, OMA.S_mo_415003.fixedBasisCount z g =
      Nat.card (MulAction.orbitRel.Quotient (OMA.S_mo_415003.Signed n) (OMA.W256c.BT z n)) *
        Nat.card (OMA.S_mo_415003.Signed n) := by
    simp_rw [OMA.W256c.fix_card]
    have : Fintype (OMA.W256c.BT z n) := Fintype.ofFinite _
    have := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (OMA.S_mo_415003.Signed n) (OMA.W256c.BT z n)
    simp only [← Nat.card_eq_fintype_card] at this
    exact this
  rw [hsum, OMA.W256c.card_signed, hcls, Nat.mul_div_cancel _ (by positivity)]
