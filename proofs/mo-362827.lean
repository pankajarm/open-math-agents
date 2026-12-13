import OMAStatements.S_mo_362827
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w7B
open OMA.S_mo_362827

universe u

def piZ (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)) where
  f := fun n => match n with
    | 0 => A.id _
    | m + 1 => A.zero (D.Ω.obj (m + 1)) A.zeroObj
  comm := fun n => match n with
    | 0 => by
        show A.comp (A.zero _ _) (A.id _) = A.comp (A.zero _ _) (D.Ω.d 0)
        rw [A.zero_comp, A.zero_comp]
    | m + 1 => by
        show A.comp (A.zero _ _) (A.zero _ _) = A.comp (A.zero _ _) (D.Ω.d (m + 1))
        rw [A.zero_comp, A.zero_comp]

def iotaF (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω where
  f := fun n => match n with
    | 0 => D.F.f 0
    | m + 1 => A.zero A.zeroObj (D.Ω.obj (m + 1))
  comm := fun n => match n with
    | 0 => by
        show A.comp (D.Ω.d 0) (D.F.f 0) = A.comp (A.zero _ _) (A.zero _ _)
        rw [D.F.comm 0, D.F_pos_zero 0, A.zero_comp, A.zero_comp]
    | m + 1 => by
        show A.comp (D.Ω.d (m + 1)) (A.zero _ _) = A.comp (A.zero _ _) (A.zero _ _)
        rw [A.comp_zero, A.zero_comp]

theorem cm_ext {A : AddCat.{u}} {C D : CochainComplex A} (f g : CochainMap C D)
    (h : f.f = g.f) : f = g := by
  obtain ⟨f1, c1⟩ := f
  obtain ⟨f2, c2⟩ := g
  cases h
  rfl

theorem comp_eq (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
    CochainMap.comp (iotaF A D) (piZ A D) = D.F := by
  have hf : (CochainMap.comp (iotaF A D) (piZ A D)).f = D.F.f := by
    funext n
    cases n with
    | zero => exact A.comp_id _
    | succ m =>
      show A.comp (A.zero _ _) (A.zero _ _) = D.F.f (m + 1)
      rw [A.zero_comp, D.F_pos_zero]
  exact cm_ext _ _ hf

theorem part1 (A : AddCat.{u}) (D : FrobeniusDeRhamData A) :
      (∃ (π₀ : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)))
         (ιF : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω),
        CochainMap.comp ιF π₀ = D.F) ∧
      (∀ (HH : CohomFunctor A) (n : Nat),
        (∃ (e : A.Hom (HH.H n D.Ω) (HH.H n (degZeroComplex A (D.Ω.obj 0))))
           (j : A.Hom (HH.H n (degZeroComplex A (D.Ω.obj 0))) (HH.H n D.Ω)),
          A.comp j e = HH.map n D.F) ∧
        (IsZeroObj A (HH.H n (degZeroComplex A (D.Ω.obj 0))) →
          HH.map n D.F = A.zero (HH.H n D.Ω) (HH.H n D.Ω))) := by
  refine ⟨⟨piZ A D, iotaF A D, comp_eq A D⟩, fun HH n => ⟨⟨HH.map n (piZ A D), HH.map n (iotaF A D), ?_⟩, ?_⟩⟩
  · rw [← HH.map_comp, comp_eq]
  · intro hz
    rw [← comp_eq A D, HH.map_comp]
    unfold IsZeroObj at hz
    rw [← A.id_comp (HH.map n (piZ A D)), hz, A.zero_comp, A.comp_zero]

theorem npow_eq (k : PrimeFieldData.{u}) (n : Nat) (x : k.Carrier) :
    npow k n x = Nat.rec k.one (fun _ acc => k.mul x acc) n := by
  induction n with
  | zero => rfl
  | succ m ih => show k.mul x (npow k m x) = _; rw [ih]

theorem nsmul_eq (k : PrimeFieldData.{u}) (n : Nat) (x : k.Carrier) :
    nsmul k n x = Nat.rec k.zero (fun _ acc => k.add x acc) n := by
  induction n with
  | zero => rfl
  | succ m ih => show k.add x (nsmul k m x) = _; rw [ih]

theorem P1H0dR_ext (k : PrimeFieldData.{u}) (x y : P1H0dR k) (h0 : x.f₀ = y.f₀)
    (h1 : x.f₁ = y.f₁) : x = y := by
  obtain ⟨a, b, _, _, _, _⟩ := x
  obtain ⟨c, d, _, _, _, _⟩ := y
  cases h0; cases h1; rfl

theorem supp0 (k : PrimeFieldData.{u}) (x : P1H0dR k) (n : Int) (hn : n ≠ 0) :
    x.f₀ n = k.zero ∧ x.f₁ n = k.zero := by
  rcases lt_or_gt_of_ne hn with h | h
  · have := x.hf₀ n h
    exact ⟨this, (x.glue n) ▸ this⟩
  · have := x.hf₁ n h
    exact ⟨(x.glue n).symm ▸ this, this⟩

theorem frobH0_id (k : PrimeFieldData.{u}) (x : P1H0dR k) : frobH0 k x = x := by
  apply P1H0dR_ext
  · funext n
    show (if n = 0 then npow k k.p (x.f₀ 0) else k.zero) = x.f₀ n
    by_cases h : n = 0
    · subst h; rw [if_pos rfl, npow_eq, k.frob_id]
    · rw [if_neg h, (supp0 k x n h).1]
  · funext n
    show (if n = 0 then npow k k.p (x.f₁ 0) else k.zero) = x.f₁ n
    by_cases h : n = 0
    · subst h; rw [if_pos rfl, npow_eq, k.frob_id]
    · rw [if_neg h, (supp0 k x n h).2]

theorem frobForm2_zero (k : PrimeFieldData.{u}) (η : LaurentPoly k) :
    frobForm2 k η = fun _ => k.zero := by
  funext m
  unfold frobForm2
  split
  · rw [nsmul_eq, k.char_p]
  · rfl

theorem neg_zero' (k : PrimeFieldData.{u}) : k.neg k.zero = k.zero := by
  have := k.add_right_neg k.zero
  rwa [k.zero_add] at this

theorem dTot1_m1 (k : PrimeFieldData.{u}) (c : CechC1 k) : dTot1 k c (-1) = k.zero := by
  unfold dTot1
  have h1 : dLaurent k c.h (-1) = k.zero := by
    show zsmul k (-1 + 1) (c.h (-1 + 1)) = k.zero
    rfl
  rw [h1, c.hω₁ (-1) (le_refl _), c.hω₀ (-1) (by norm_num), neg_zero', k.add_zero, k.add_zero]

def inv (k : PrimeFieldData.{u}) : P1H2dR k → k.Carrier :=
  Quot.lift (fun η : LaurentPoly k => η (-1)) (by
    intro a b ⟨c, hc⟩
    show a (-1) = b (-1)
    rw [hc, dTot1_m1, k.add_zero])

theorem part2 (k : PrimeFieldData.{u}) :
      (∀ x : P1H0dR k, frobH0 k x = x) ∧
      (∃ F₂ : P1H2dR k → P1H2dR k,
        (∀ η : LaurentPoly k, F₂ (Quot.mk (P1H2Rel k) η) = Quot.mk (P1H2Rel k) (frobForm2 k η)) ∧
        (∀ α : P1H2dR k, F₂ α = Quot.mk (P1H2Rel k) (fun _ => k.zero)) ∧
        (∃ α : P1H2dR k, F₂ α ≠ α)) := by
  refine ⟨frobH0_id k, fun _ => Quot.mk (P1H2Rel k) (fun _ => k.zero), ?_, fun _ => rfl, ?_⟩
  · intro η; rw [frobForm2_zero]
  · refine ⟨Quot.mk (P1H2Rel k) (fun n => if n = -1 then k.one else k.zero), ?_⟩
    intro h
    have := congrArg (inv k) h
    exact k.zero_ne_one this

def boolField : PrimeFieldData.{0} where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  zero_ne_one := Bool.false_ne_true
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_right_neg := by decide
  p := 2
  p_pos := by norm_num
  char_p := by decide
  frob_id := by decide

theorem sol_aux.{v} : type_of% @OMA.S_mo_362827.main.{v} :=
  ⟨fun A D => part1 A D, fun k => part2 k, ⟨boolField⟩⟩

end OMA.X209w7B

theorem OMA.solution : type_of% @OMA.S_mo_362827.main := OMA.X209w7B.sol_aux
