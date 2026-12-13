import OMAStatements.S_mo_490262
import Mathlib
-- Credit: @pankajarm

namespace OMA.X490

open OMA.S_mo_490262

theorem part1 (B : Type) [CommRing B] (f : B) (x y z : KoszulElem B) :
      koszulDiff f (koszulDiff f x) = ⟨0, 0⟩ ∧
      koszulDiff f (koszulMul x y) =
        koszulAdd (koszulMul (koszulDiff f x) y) (koszulMul (koszulSign x) (koszulDiff f y)) ∧
      koszulMul x y = koszulMul y x ∧
      koszulMul (koszulMul x y) z = koszulMul x (koszulMul y z) := by
  obtain ⟨x0, x1⟩ := x
  obtain ⟨y0, y1⟩ := y
  obtain ⟨z0, z1⟩ := z
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [koszulDiff, koszulMul, koszulAdd, koszulSign] <;>
    (congr 1 <;> ring)

theorem part2 (A : Type) [CommRing A] :
      (∀ p : S_mo_490262.Poly A, (∀ n, (mulT p).coeff n = 0) → ∀ n, p.coeff n = 0) ∧
      (∀ a : A, ∃ p : S_mo_490262.Poly A, ev0 p = a) ∧
      (∀ p : S_mo_490262.Poly A, ev0 p = 0 ↔ ∃ q : S_mo_490262.Poly A, ∀ n, (mulT q).coeff n = p.coeff n) := by
  refine ⟨fun p hp n => hp (n + 1), fun a => ⟨⟨fun n => if n = 0 then a else 0, ⟨1, fun n hn => by
    simp only [ite_eq_right_iff]; intro h; omega⟩⟩, by simp [ev0]⟩, fun p => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ := p.bound
    refine ⟨⟨fun n => p.coeff (n + 1), ⟨N, fun n hn => hN _ (by omega)⟩⟩, fun n => ?_⟩
    cases n with
    | zero => exact h.symm
    | succ k => rfl
  · rintro ⟨q, hq⟩
    rw [ev0, ← hq 0]
    rfl

def toMorF (B : Type) [hB : CommRing B] (f : B) (D : TargetCDGA) (P : PushoutPair B f D) :
    KoszulCDGAMor B f D := by
  letI := D.inst
  refine
    { toFun := fun x => D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps)
      map_one := ?_, map_add := ?_, map_mul := ?_, map_sign := ?_, map_diff := ?_ }
  · show P.phi 1 + P.phi 0 * P.eps = 1
    simp
  · intro x y
    show P.phi (x.deg0 + y.deg0) + P.phi (x.degNeg1 + y.degNeg1) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) + (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_add]; ring
  · intro x y
    have he : P.eps * P.eps = 0 := P.eps_sq
    show P.phi (x.deg0 * y.deg0) + P.phi (x.deg0 * y.degNeg1 + x.degNeg1 * y.deg0) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) * (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_add, map_mul]
    linear_combination (-(P.phi x.degNeg1 * P.phi y.degNeg1)) * he
  · intro x
    have h1 := D.sign_add (P.phi x.deg0) (P.phi x.degNeg1 * P.eps)
    have h2 := D.sign_mul (P.phi x.degNeg1) P.eps
    have h3 := P.eps_odd
    have h4 := P.phi_even x.deg0
    have h5 := P.phi_even x.degNeg1
    show P.phi x.deg0 + P.phi (-x.degNeg1) * P.eps = D.sign (P.phi x.deg0 + P.phi x.degNeg1 * P.eps)
    change D.sign (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) =
      D.sign (P.phi x.deg0) + D.sign (P.phi x.degNeg1 * P.eps) at h1
    change D.sign (P.phi x.degNeg1 * P.eps) = D.sign (P.phi x.degNeg1) * D.sign P.eps at h2
    change D.sign P.eps = -P.eps at h3
    rw [h1, h2, h3, h4, h5, map_neg]; ring
  · intro x
    have h1 := D.diff_add (P.phi x.deg0) (P.phi x.degNeg1 * P.eps)
    have h2 := D.leibniz (P.phi x.degNeg1) P.eps
    have h3 := P.eps_diff
    have h4 := P.phi_closed x.deg0
    have h5 := P.phi_closed x.degNeg1
    have h6 := P.phi_even x.degNeg1
    show P.phi (f * x.degNeg1) + P.phi 0 * P.eps = D.diff (P.phi x.deg0 + P.phi x.degNeg1 * P.eps)
    change D.diff (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) =
      D.diff (P.phi x.deg0) + D.diff (P.phi x.degNeg1 * P.eps) at h1
    change D.diff (P.phi x.degNeg1 * P.eps) =
      D.diff (P.phi x.degNeg1) * P.eps + D.sign (P.phi x.degNeg1) * D.diff P.eps at h2
    change D.diff (P.phi x.deg0) = 0 at h4
    change D.diff (P.phi x.degNeg1) = 0 at h5
    rw [h1, h2, h3, h4, h5, h6, map_mul, map_zero]; ring

theorem kz (B : Type) [CommRing B] (f : B) (D : TargetCDGA) (Φ : KoszulCDGAMor B f D) :
    Φ.toFun ⟨0, 0⟩ = D.inst.zero := by
  letI := D.inst
  have h := Φ.map_add ⟨0, 0⟩ ⟨0, 0⟩
  have e : koszulAdd (⟨0, 0⟩ : KoszulElem B) ⟨0, 0⟩ = ⟨0, 0⟩ := by simp [koszulAdd]
  rw [e] at h
  change Φ.toFun ⟨0, 0⟩ = Φ.toFun ⟨0, 0⟩ + Φ.toFun ⟨0, 0⟩ at h
  show Φ.toFun ⟨0, 0⟩ = 0
  linear_combination -h

def toPairF (B : Type) [hB : CommRing B] (f : B) (D : TargetCDGA) (Φ : KoszulCDGAMor B f D) :
    PushoutPair B f D := by
  letI := D.inst
  have hz := kz B f D Φ
  have hadd : ∀ a b : B, Φ.toFun ⟨a + b, 0⟩ = Φ.toFun ⟨a, 0⟩ + Φ.toFun ⟨b, 0⟩ := by
    intro a b
    have := Φ.map_add ⟨a, 0⟩ ⟨b, 0⟩
    simp only [koszulAdd, add_zero] at this
    exact this
  refine
    { phi := ⟨⟨⟨fun b => Φ.toFun ⟨b, 0⟩, Φ.map_one⟩, ?_⟩, hz, hadd⟩
      phi_even := ?_, phi_closed := ?_, eps := Φ.toFun ⟨0, 1⟩, eps_odd := ?_, eps_sq := ?_,
      eps_diff := ?_ }
  · intro a b
    have := Φ.map_mul ⟨a, 0⟩ ⟨b, 0⟩
    simp only [koszulMul, mul_zero, zero_mul, add_zero] at this
    exact this
  · intro b
    have := Φ.map_sign ⟨b, 0⟩
    simp only [koszulSign, neg_zero] at this
    exact this.symm
  · intro b
    have := Φ.map_diff ⟨b, 0⟩
    simp only [koszulDiff, mul_zero] at this
    show D.diff (Φ.toFun ⟨b, 0⟩) = 0
    rw [← this, hz]; rfl
  · have h1 := Φ.map_sign ⟨0, 1⟩
    have h2 := Φ.map_add ⟨0, 1⟩ ⟨0, -1⟩
    simp only [koszulSign, koszulAdd, add_zero, add_neg_cancel] at h1 h2
    rw [hz] at h2
    rw [← h1]
    change (0 : D.carrier) = Φ.toFun ⟨0, 1⟩ + Φ.toFun ⟨0, -1⟩ at h2
    show Φ.toFun ⟨0, -1⟩ = -Φ.toFun ⟨0, 1⟩
    linear_combination -h2
  · have := Φ.map_mul ⟨0, 1⟩ ⟨0, 1⟩
    simp only [koszulMul, mul_zero, mul_one, zero_mul, add_zero] at this
    rw [← this, hz]
  · have := Φ.map_diff ⟨0, 1⟩
    simp only [koszulDiff, mul_one] at this
    exact this.symm

theorem part3 (B : Type) [CommRing B] (f : B) (D : TargetCDGA) :
      ∃ (toMor : PushoutPair B f D → KoszulCDGAMor B f D)
        (toPair : KoszulCDGAMor B f D → PushoutPair B f D),
        (∀ P x, (toMor P).toFun x =
          D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps)) ∧
        (∀ Φ x, (toMor (toPair Φ)).toFun x = Φ.toFun x) ∧
        (∀ P, (∀ b, (toPair (toMor P)).phi b = P.phi b) ∧
              (toPair (toMor P)).eps = P.eps) := by
  letI := D.inst
  refine ⟨toMorF B f D, toPairF B f D, fun P x => rfl, fun Φ x => ?_, fun P => ⟨fun b => ?_, ?_⟩⟩
  · obtain ⟨x0, x1⟩ := x
    have hm := Φ.map_mul ⟨x1, 0⟩ ⟨0, 1⟩
    have ha := Φ.map_add ⟨x0, 0⟩ ⟨0, x1⟩
    simp only [koszulMul, koszulAdd, mul_zero, mul_one, zero_mul, add_zero, zero_add] at hm ha
    show Φ.toFun ⟨x0, 0⟩ + Φ.toFun ⟨x1, 0⟩ * Φ.toFun ⟨0, 1⟩ = Φ.toFun ⟨x0, x1⟩
    change _ = Φ.toFun ⟨x1, 0⟩ * Φ.toFun ⟨0, 1⟩ at hm
    change _ = Φ.toFun ⟨x0, 0⟩ + Φ.toFun ⟨0, x1⟩ at ha
    rw [← hm, ← ha]
  · show P.phi b + P.phi 0 * P.eps = P.phi b
    simp
  · show P.phi 0 + P.phi 1 * P.eps = P.eps
    simp

theorem castSmul {B : Type} [CommRing B] (M : BDGMod B) {n m : Int} (h : n = m) (b : B)
    (x : M.obj n) :
    M.smul m b (cast (congrArg M.obj h) x) = cast (congrArg M.obj h) (M.smul n b x) := by
  subst h; rfl

theorem smulNeg {B : Type} [CommRing B] (M : BDGMod B) (n : Int) (b : B) (y : M.obj n) :
    M.smul n b ((M.inst n).neg y) = (M.inst n).neg (M.smul n b y) := by
  letI := M.inst n
  let F : M.obj n →+ M.obj n := AddMonoidHom.mk' (M.smul n b) (M.smul_add n b)
  exact F.map_neg y

theorem smulZero' {B : Type} [CommRing B] (M : BDGMod B) (n : Int) (b : B) :
    M.smul n b (M.inst n).zero = (M.inst n).zero := M.smul_zero n b

theorem aux1 {G : Type} [AddCommGroup G] {d c a : G} (h : d + c = a) : d = a + -c := by
  rw [← h]; abel

theorem aux2 {G : Type} [AddCommGroup G] (a c : G) : a + -c + c = a := by abel

def toActF (B : Type) [CommRing B] (f : B) (M : BDGMod B) (H : NullHomotopy B f M) :
    KoszulDGAction B f M where
  act0 := fun n b x => M.smul n b x
  act1 := fun n b x => M.smul (n - 1) b (H.h n x)
  act0_eq := fun _ _ _ => rfl
  act1_add := by
    intro n b x y
    show M.smul (n - 1) b (H.h n _) = _
    rw [H.h_add, M.smul_add]
  act1_smul := by
    intro n b₁ b₂ x
    exact M.mul_smul _ _ _ _
  act1_comm := by
    intro n b₁ b₂ x
    show M.smul (n - 1) b₁ (H.h n (M.smul n b₂ x)) = M.smul (n - 1) b₂ (M.smul (n - 1) b₁ (H.h n x))
    rw [H.h_smul, ← M.mul_smul, ← M.mul_smul, mul_comm]
  act1_sq := by
    intro n b₁ b₂ x
    show M.smul (n - 1 - 1) b₁ (H.h (n - 1) (M.smul (n - 1) b₂ (H.h n x))) = _
    rw [H.h_smul, H.h_sq, M.smul_zero, M.smul_zero]
  leibniz := by
    intro n b x
    show M.d (n - 1) (M.smul (n - 1) b (H.h n x)) = _
    rw [M.d_smul]
    have hh := H.homotopy n x
    have e := @aux1 _ (M.inst _) _ _ _ hh
    rw [e]
    erw [M.smul_add]
    erw [smulNeg]
    rw [ castSmul, castSmul, ← M.mul_smul, mul_comm]
    all_goals omega

def toHomF (B : Type) [CommRing B] (f : B) (M : BDGMod B) (K : KoszulDGAction B f M) :
    NullHomotopy B f M where
  h := fun n x => K.act1 n 1 x
  h_add := fun n x y => K.act1_add n 1 x y
  h_smul := fun n b x => K.act1_comm n 1 b x
  h_sq := fun n x => K.act1_sq n 1 1 x
  homotopy := by
    intro n x
    have hl := K.leibniz n 1 x
    rw [mul_one] at hl
    show (M.inst (n - 1 + 1)).add (M.d (n - 1) (K.act1 n 1 x)) _ = _
    rw [hl]
    exact @aux2 _ (M.inst _) _ _

theorem part4 (B : Type) [CommRing B] (f : B) :
      ∃ (toAct : ∀ M : BDGMod B, NullHomotopy B f M → KoszulDGAction B f M)
        (toHom : ∀ M : BDGMod B, KoszulDGAction B f M → NullHomotopy B f M),
        (∀ M H n b x, (toAct M H).act1 n b x = M.smul (n - 1) b (H.h n x)) ∧
        (∀ M H n x, (toHom M (toAct M H)).h n x = H.h n x) ∧
        (∀ M K n b x, (toAct M (toHom M K)).act1 n b x = K.act1 n b x) ∧
        (∀ (M N : BDGMod B) (H₁ : NullHomotopy B f M) (H₂ : NullHomotopy B f N)
           (φ : ∀ n, M.obj n → N.obj n),
          (∀ n b x, φ n (M.smul n b x) = N.smul n b (φ n x)) →
          ((∀ n b x, φ (n - 1) ((toAct M H₁).act1 n b x) = (toAct N H₂).act1 n b (φ n x)) ↔
           (∀ n x, φ (n - 1) (H₁.h n x) = H₂.h n (φ n x)))) := by
  refine ⟨toActF B f, toHomF B f, fun M H n b x => rfl, fun M H n x => M.one_smul _ _,
    fun M K n b x => ?_, fun M N H₁ H₂ φ hφ => ⟨fun h n x => ?_, fun h n b x => ?_⟩⟩
  · show M.smul (n - 1) b (K.act1 n 1 x) = K.act1 n b x
    rw [← K.act1_smul, mul_one]
  · have := h n 1 x
    change φ (n - 1) (M.smul (n - 1) 1 (H₁.h n x)) = N.smul (n - 1) 1 (H₂.h n (φ n x)) at this
    rwa [M.one_smul, N.one_smul] at this
  · show φ (n - 1) (M.smul (n - 1) b (H₁.h n x)) = N.smul (n - 1) b (H₂.h n (φ n x))
    rw [hφ, h]

end OMA.X490

theorem OMA.solution : type_of% @OMA.S_mo_490262.main :=
  ⟨OMA.X490.part1, OMA.X490.part2, OMA.X490.part3, OMA.X490.part4⟩
