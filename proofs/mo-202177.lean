import OMAStatements.S_mo_202177
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_202177

instance zeroX (C : CommRingData) : Zero C.R := ⟨C.zero⟩
instance oneX (C : CommRingData) : One C.R := ⟨C.one⟩
instance addX (C : CommRingData) : Add C.R := ⟨C.add⟩
instance negX (C : CommRingData) : Neg C.R := ⟨C.neg⟩
instance mulX (C : CommRingData) : Mul C.R := ⟨C.mul⟩
instance subX (C : CommRingData) : Sub C.R := ⟨fun a b => C.add a (C.neg b)⟩

instance acgX (C : CommRingData) : AddCommGroup C.R where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero := fun a => by
    show C.add a C.zero = a
    rw [C.add_comm]; exact C.zero_add a
  add_comm := C.add_comm
  neg_add_cancel := C.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun _ _ => rfl

theorem mulZeroX (C : CommRingData) (a : C.R) : C.mul a C.zero = C.zero := by
  have h : C.mul a C.zero = C.add (C.mul a C.zero) (C.mul a C.zero) := by
    rw [← C.left_distrib, C.zero_add]
  have h2 : (C.mul a C.zero : C.R) + C.mul a C.zero = C.mul a C.zero + 0 := by
    show C.add _ _ = C.add _ C.zero
    rw [← h]; rw [C.add_comm]; exact (C.zero_add _).symm
  exact add_left_cancel h2

instance crX (C : CommRingData) : CommRing C.R where
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one := fun a => by
    show C.mul a C.one = a
    rw [C.mul_comm]; exact C.one_mul a
  left_distrib := C.left_distrib
  right_distrib := fun a b c => by
    show C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c)
    rw [C.mul_comm, C.left_distrib, C.mul_comm c, C.mul_comm c]
  zero_mul := fun a => by
    show C.mul C.zero a = C.zero
    rw [C.mul_comm]; exact mulZeroX C a
  mul_zero := mulZeroX C
  mul_comm := C.mul_comm
  npow := npowRec

theorem eM (C : CommRingData) (a b : C.R) : C.mul a b = a * b := rfl
theorem eA (C : CommRingData) (a b : C.R) : C.add a b = a + b := rfl
theorem eN (C : CommRingData) (a : C.R) : C.neg a = -a := rfl
theorem eZ (C : CommRingData) : C.zero = 0 := rfl
theorem eO (C : CommRingData) : C.one = 1 := rfl
theorem eS (C : CommRingData) (a b : C.R) : rSub C a b = a - b := rfl

theorem finSumX (C : CommRingData) : ∀ {k : Nat} (v : Fin k → C.R), finSumR C v = ∑ i, v i
  | 0, v => by simp [finSumR]; rfl
  | k + 1, v => by
    rw [Fin.sum_univ_castSucc, ← finSumX C (fun i => v i.castSucc)]; rfl

theorem npX (C : CommRingData) (t : C.R) : ∀ n, rNPow C t n = t ^ n
  | 0 => rfl
  | n + 1 => by rw [pow_succ, ← npX C t n]; rfl

end OMA.S_mo_202177
namespace OMA.S_mo_202177

theorem zpX (C : CommRingData) (t tinv : C.R) (h : C.mul t tinv = C.one) (z : Int) :
    rZPow C t tinv z = (((⟨t, tinv, h, by rw [mul_comm]; exact h⟩ : C.Rˣ) ^ z : C.Rˣ) : C.R) := by
  cases z with
  | ofNat n => simp only [rZPow, npX, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n =>
    simp only [rZPow, npX, zpow_negSucc]
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl

theorem partA (C : CommRingData) (f : C.R) (hf : IsRegular C f) :
      (∀ (φ : C.R → C.R),
        (∀ a x, φ (C.mul a x) = C.mul a (φ x)) →
        (∀ x, φ (C.mul f x) = C.zero) →
        ∀ x, φ x = C.zero) ∧
      (∀ (r : Nat) (hr : 0 < r),
        (∀ φ1 φ2 : Fin r → C.R, elemModDual C f φ1 = elemModDual C f φ2 → φ1 = φ2) ∧
        (∀ u : C.R, ∃ ψ : Fin r → C.R, ψ ⟨0, hr⟩ = u) ∧
        (∀ ψ : Fin r → C.R,
          (∃ φ : Fin r → C.R, elemModDual C f φ = ψ) ↔ Divides C f (ψ ⟨0, hr⟩)) ∧
        (∀ (φ w : Fin r → C.R),
          finSumR C (fun k => C.mul (φ k) (elemModIncl C f w k)) =
          finSumR C (fun k => C.mul (elemModDual C f φ k) (w k)))) := by
  refine ⟨fun φ hlin hz x => ?_, fun r hr => ⟨?_, fun u => ⟨fun _ => u, rfl⟩, ?_, ?_⟩⟩
  · have h1 : φ C.one = C.zero := by
      apply hf
      have := hz C.one
      rw [hlin] at this
      rw [this, mulZeroX]
    have := hlin x C.one
    have hx : C.mul x C.one = x := by rw [eM, eO, mul_one]
    rw [hx, h1, mulZeroX] at this
    exact this
  · intro φ1 φ2 h
    funext k
    have := congrFun h k
    unfold elemModDual at this
    split_ifs at this with hk
    · exact hf _ _ this
    · exact this
  · intro ψ
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ ⟨0, hr⟩, by simp [elemModDual]⟩
    · rintro ⟨q, hq⟩
      refine ⟨fun k => if k.val = 0 then q else ψ k, ?_⟩
      funext k
      unfold elemModDual
      by_cases hk : k.val = 0
      · have : k = ⟨0, hr⟩ := Fin.ext hk
        subst this; simp [hq]
      · simp [hk]
  · intro φ w
    congr 1; funext k
    unfold elemModDual elemModIncl
    split_ifs
    · simp only [eM]; ring
    · rfl

theorem partB (C : CommRingData) (fα fβ h hinv a ainv : C.R) :
      IsRegular C fβ →
      C.mul h hinv = C.one →
      C.mul a ainv = C.one →
      fα = C.mul h fβ →
      (∀ wα wβ : C.R, C.mul fα wα = C.mul a (C.mul fβ wβ) → wα = C.mul (C.mul hinv a) wβ) ∧
      (∀ ψα ψβ : C.R,
        (∀ wβ : C.R, C.mul ψα (C.mul (C.mul hinv a) wβ) = C.mul ψβ wβ) →
        ψα = C.mul (C.mul h ainv) ψβ) ∧
      (∀ x : C.R, Divides C fα x ↔ Divides C fβ x) ∧
      (∀ x y : C.R, ModEq C fβ x y →
        ModEq C fα (C.mul (C.mul h ainv) x) (C.mul (C.mul h ainv) y)) := by
  intro hreg hh ha hf
  simp only [eM, eO] at hh ha hf ⊢
  refine ⟨fun wα wβ hw => ?_, fun ψα ψβ hψ => ?_, fun x => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
  · have : h * wα = a * wβ := by
      apply hreg; simp only [eM]; rw [hf] at hw; linear_combination hw
    linear_combination hinv * this - wα * hh
  · have := hψ 1
    simp only [eM, mul_one] at this
    linear_combination (h * ainv) * this - ψα * hh * a * ainv - ψα * ha
  · rintro ⟨q, hq⟩; exact ⟨h * q, by rw [hq, hf, eM, eM]; ring⟩
  · rintro ⟨q, hq⟩; exact ⟨hinv * q, by rw [hq, hf, eM, eM]; linear_combination (-(fβ * q)) * hh⟩
  · obtain ⟨q, hq⟩ := hxy
    change x - y = fβ * q at hq
    refine ⟨ainv * q, ?_⟩
    change h * ainv * x - h * ainv * y = fα * (ainv * q)
    rw [hf]
    linear_combination (h * ainv) * hq

theorem partC (C : CommRingData) (fα fβ h hinv a ainv q0 : C.R) (r : Nat) (hr : 0 < r)
        (g : Fin r → Fin r → C.R) (topRowQ : Fin r → C.R) :
      C.mul h hinv = C.one →
      C.mul a ainv = C.one →
      fα = C.mul h fβ →
      g ⟨0, hr⟩ ⟨0, hr⟩ = C.add a (C.mul fα q0) →
      (∀ j : Fin r, j.val ≠ 0 → g ⟨0, hr⟩ j = C.mul fα (topRowQ j)) →
      let gF := kernelTransMatrix C fβ hinv a q0 g topRowQ
      (∀ (i j : Fin r),
        C.mul (if i.val = 0 then fα else C.one) (gF i j) =
        C.mul (g i j) (if j.val = 0 then fβ else C.one)) ∧
      (∀ (ψα ψβ : Fin r → C.R),
        matTransposeMulVec C gF ψα = ψβ →
        ModEq C fβ (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩)) ∧
        ModEq C fα (ψα ⟨0, hr⟩) (C.mul (C.mul h ainv) (ψβ ⟨0, hr⟩))) := by
  intro hh ha hf hg0 hgj gF
  simp only [eM, eO, eA] at hh ha hf hg0 hgj
  refine ⟨fun i j => ?_, fun ψα ψβ hψ => ?_⟩
  · simp only [gF, kernelTransMatrix]
    by_cases hi : i.val = 0
    · have hi' : i = ⟨0, hr⟩ := Fin.ext hi
      subst hi'
      by_cases hj : j.val = 0
      · have hj' : j = ⟨0, hr⟩ := Fin.ext hj
        subst hj'
        simp only [if_true, eM, eA, hg0, hf]
        linear_combination (fβ * a) * hh
      · simp only [if_true, hj, if_false, eM, eO, mul_one, hgj j hj]
    · by_cases hj : j.val = 0
      · simp only [hi, hj, if_true, if_false, eM, eO, one_mul]
      · simp only [hi, hj, if_false, eM, eO, one_mul, mul_one]
  · have h0 := congrFun hψ ⟨0, hr⟩
    simp only [matTransposeMulVec, finSumX] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr⟩ : Fin r))] at h0
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r),
        C.mul (gF i ⟨0, hr⟩) (ψα i) = fβ * (g i ⟨0, hr⟩ * ψα i) := by
      intro i hi
      have hi0 : i.val ≠ 0 := fun e => (Finset.mem_erase.1 hi).1 (Fin.ext e)
      simp only [gF, kernelTransMatrix, hi0, if_true, if_false, eM]
      ring
    rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum] at h0
    simp only [gF, kernelTransMatrix, if_true, eM, eA] at h0
    set S := ∑ i ∈ Finset.univ.erase (⟨0, hr⟩ : Fin r), g i ⟨0, hr⟩ * ψα i
    have key : ψα ⟨0, hr⟩ - h * ainv * ψβ ⟨0, hr⟩ = fβ * (-(h * ainv) * (q0 * ψα ⟨0, hr⟩ + S)) := by
      rw [← h0]
      linear_combination (-(ψα ⟨0, hr⟩)) * ha - (ψα ⟨0, hr⟩ * ainv * a) * hh
    refine ⟨⟨_, by rw [eS, eM, eM]; exact key⟩, ⟨hinv * (-(h * ainv) * (q0 * ψα ⟨0, hr⟩ + S)), ?_⟩⟩
    rw [eS, eM, eM, eM, key, hf]
    linear_combination (-(fβ * (-(h * ainv) * (q0 * ψα ⟨0, hr⟩ + S)))) * hh

theorem partD (C : CommRingData) (t tinv : C.R) :
      C.mul t tinv = C.one →
      (∀ d m : Int,
        C.mul (rZPow C t tinv d) (rZPow C t tinv (-m)) = rZPow C t tinv (d - m)) ∧
      C.mul (rZPow C t tinv 1) (rZPow C t tinv (-0)) = t := by
  intro h
  refine ⟨fun d m => ?_, ?_⟩
  · rw [zpX C t tinv h, zpX C t tinv h, zpX C t tinv h, eM, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]
  · show C.mul (C.mul C.one t) C.one = t
    rw [eM, eM, eO]; ring

end OMA.S_mo_202177

theorem OMA.solution : type_of% @OMA.S_mo_202177.main :=
  ⟨fun C f hf => OMA.S_mo_202177.partA C f hf, OMA.S_mo_202177.partB,
   OMA.S_mo_202177.partC, OMA.S_mo_202177.partD⟩
