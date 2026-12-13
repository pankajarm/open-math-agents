import OMAStatements.S_mo_381760
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_381760

namespace OMA.Y381760

section ring
variable {K : Type} [CommRing K] {m : ℕ}

theorem lin_zero {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) : L 0 = 0 := by
  have := h.2 0 0; simpa using this

theorem lin_neg {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (X : Fin m → K) :
    L (-X) = -L X := by
  have := h.2 (-1) X; simpa using this

theorem lin_sub {L : (Fin m → K) → (Fin m → K)} (h : isLinearMap L) (X Y : Fin m → K) :
    L (X - Y) = L X - L Y := by
  rw [sub_eq_add_neg, h.1, lin_neg h, ← sub_eq_add_neg]

variable {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}

theorem bl_addR (hb : isBilinearOp br) (X Y Y' : Fin m → K) : br X (Y + Y') = br X Y + br X Y' :=
  (hb.1 X).1 Y Y'
theorem bl_addL (hb : isBilinearOp br) (X X' Y : Fin m → K) : br (X + X') Y = br X Y + br X' Y :=
  (hb.2 Y).1 X X'
theorem bl_subR (hb : isBilinearOp br) (X Y Y' : Fin m → K) : br X (Y - Y') = br X Y - br X Y' :=
  lin_sub (hb.1 X) Y Y'
theorem bl_subL (hb : isBilinearOp br) (X X' Y : Fin m → K) : br (X - X') Y = br X Y - br X' Y :=
  lin_sub (hb.2 Y) X X'
theorem bl_smulR (hb : isBilinearOp br) (c : K) (X Y : Fin m → K) : br X (c • Y) = c • br X Y :=
  (hb.1 X).2 c Y
theorem bl_smulL (hb : isBilinearOp br) (c : K) (X Y : Fin m → K) : br (c • X) Y = c • br X Y :=
  (hb.2 Y).2 c X
theorem bl_zeroL (hb : isBilinearOp br) (Y : Fin m → K) : br 0 Y = 0 := lin_zero (hb.2 Y)
theorem bl_zeroR (hb : isBilinearOp br) (X : Fin m → K) : br X 0 = 0 := lin_zero (hb.1 X)
theorem bl_negR (hb : isBilinearOp br) (X Y : Fin m → K) : br X (-Y) = -br X Y := lin_neg (hb.1 X) Y
theorem bl_negL (hb : isBilinearOp br) (X Y : Fin m → K) : br (-X) Y = -br X Y := lin_neg (hb.2 Y) X

theorem anti (hL : isLieAlgebra br) (a b : Fin m → K) : br a b + br b a = 0 := by
  have h := hL.2.1 (a + b)
  rw [bl_addL hL.1, bl_addR hL.1, bl_addR hL.1, hL.2.1 a, hL.2.1 b] at h
  linear_combination h

theorem dot_add_left (u v w : Fin m → K) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_add_right (u v w : Fin m → K) : dot w (u + v) = dot w u + dot w v := by
  simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_sub_left (u v w : Fin m → K) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
theorem dot_sub_right (u v w : Fin m → K) : dot w (u - v) = dot w u - dot w v := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
theorem dot_smul_left (c : K) (u w : Fin m → K) : dot (c • u) w = c * dot u w := by
  simp [dot, Finset.mul_sum, mul_assoc]
theorem dot_smul_right (c : K) (u w : Fin m → K) : dot w (c • u) = c * dot w u := by
  simp only [dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem dot_comm' (u v : Fin m → K) : dot u v = dot v u := by
  simp [dot, mul_comm]
theorem dot_std (u : Fin m → K) (i : Fin m) : dot u (stdBasis i) = u i := by
  simp [dot, stdBasis]
theorem dot_std_left (u : Fin m → K) (i : Fin m) : dot (stdBasis i) u = u i := by
  rw [dot_comm', dot_std]

theorem part1 (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (hL : isLieAlgebra br) (hN : isNormalMod br φ) :
    isLieAlgebra (modBracket br φ) ∧ (∀ X Y Z, φ (modBracket br φ X Y) Z = 0) := by
  have hanti := anti hL
  obtain ⟨hb, halt, hjac⟩ := hL
  obtain ⟨hφb, hder, hz1, hz2, hc⟩ := hN
  have hvan : ∀ X Y Z, φ (modBracket br φ X Y) Z = 0 := by
    intro X Y Z; unfold modBracket
    rw [bl_subL hφb, bl_addL hφb, hz1, hz2, hz2]; simp
  have dz : ∀ Z X Y, φ Z (br X Y) = br (φ Z X) Y + br X (φ Z Y) := fun Z X Y => (hder Z).2 X Y
  refine ⟨⟨⟨fun X => ⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X X' => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩, hvan⟩
  · simp only [modBracket, bl_addR hb, bl_addR hφb, bl_addL hφb]; abel
  · simp only [modBracket, bl_smulR hb, bl_smulR hφb, bl_smulL hφb, smul_add, smul_sub]
  · simp only [modBracket, bl_addL hb, bl_addR hφb, bl_addL hφb]; abel
  · simp only [modBracket, bl_smulL hb, bl_smulR hφb, bl_smulL hφb, smul_add, smul_sub]
  · simp [modBracket, halt]
  · have j := hjac X Y Z
    have e1 : ∀ A B, modBracket br φ (modBracket br φ A B) =
        fun C => br (br A B) C + br (φ A B) C - br (φ B A) C - φ C (br A B) - φ C (φ A B)
          + φ C (φ B A) := by
      intro A B; funext C
      have := hvan A B C
      simp only [modBracket] at this ⊢
      rw [this, bl_subL hb, bl_addL hb, bl_subR hφb, bl_addR hφb]; abel
    rw [e1, e1, e1]
    simp only [dz]
    linear_combination j - hanti X (φ Z Y) - hanti Y (φ X Z) - hanti Z (φ Y X)
      + hc X Z Y + hc Y X Z + hc Z Y X

end ring

section field
variable {K : Type} [Field K] {m : ℕ}

/-- Koszul form -/
def Kz (br : (Fin m → K) → (Fin m → K) → (Fin m → K)) (Y Z W : Fin m → K) : K :=
  dot (br Y Z) W - dot (br Z W) Y + dot (br W Y) Z

theorem nab_apply (br : (Fin m → K) → (Fin m → K) → (Fin m → K)) (Y Z : Fin m → K) (i : Fin m) :
    leviCivita br Y Z i = (1 / 2) * Kz br Y Z (stdBasis i) := rfl

theorem fun_repr (f : (Fin m → K) → K) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsm : ∀ (c : K) a, f (c • a) = c * f a) (W : Fin m → K) :
    f W = ∑ i, W i * f (stdBasis i) := by
  let F : (Fin m → K) →ₗ[K] K :=
    { toFun := f, map_add' := hadd, map_smul' := fun c a => by simp [hsm] }
  have hW : W = ∑ i, W i • (stdBasis i : Fin m → K) := by
    funext j; simp [stdBasis, Finset.sum_apply]
  have := map_sum F (fun i => W i • (stdBasis i : Fin m → K)) Finset.univ
  simp only [map_smul, smul_eq_mul] at this
  rw [← hW] at this
  exact this

variable {br : (Fin m → K) → (Fin m → K) → (Fin m → K)}

theorem dot_nab (hb : isBilinearOp br) (Y Z W : Fin m → K) :
    dot (leviCivita br Y Z) W = (1 / 2) * Kz br Y Z W := by
  have hadd : ∀ a b, Kz br Y Z (a + b) = Kz br Y Z a + Kz br Y Z b := by
    intro a b; simp only [Kz, dot_add_right, bl_addR hb, bl_addL hb, dot_add_left]; ring
  have hsm : ∀ (c : K) a, Kz br Y Z (c • a) = c * Kz br Y Z a := by
    intro c a; simp only [Kz, dot_smul_right, bl_smulR hb, bl_smulL hb, dot_smul_left]; ring
  rw [fun_repr (Kz br Y Z) hadd hsm W, Finset.mul_sum]
  unfold dot
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nab_apply]; ring

theorem kz_der (hb : isBilinearOp br) (D : (Fin m → K) → (Fin m → K)) (hD : isDerivation br D)
    (hs : isSkewSymm D) (Y Z W : Fin m → K) :
    Kz br (D Y) Z W + Kz br Y (D Z) W + Kz br Y Z (D W) = 0 := by
  have s1 := hs (br Y Z) W
  have s2 := hs (br Z W) Y
  have s3 := hs (br W Y) Z
  rw [hD.2, dot_add_left] at s1 s2 s3
  unfold Kz
  linear_combination s1 - s2 + s3

theorem nab_der (hb : isBilinearOp br) (D : (Fin m → K) → (Fin m → K)) (hD : isDerivation br D)
    (hs : isSkewSymm D) (Y Z : Fin m → K) :
    D (leviCivita br Y Z) = leviCivita br (D Y) Z + leviCivita br Y (D Z) := by
  funext i
  have e2 := hs (leviCivita br Y Z) (stdBasis i)
  rw [dot_nab hb, dot_std] at e2
  have k := kz_der hb D hD hs Y Z (stdBasis i)
  rw [Pi.add_apply, nab_apply, nab_apply]
  linear_combination e2 - (1 / 2 : K) * k

theorem nab_addR (hb : isBilinearOp br) (X a b : Fin m → K) :
    leviCivita br X (a + b) = leviCivita br X a + leviCivita br X b := by
  funext i
  simp only [Pi.add_apply, leviCivita, bl_addR hb, bl_addL hb, dot_add_left, dot_add_right]; ring

theorem nab_addL (hb : isBilinearOp br) (a b Z : Fin m → K) :
    leviCivita br (a + b) Z = leviCivita br a Z + leviCivita br b Z := by
  funext i
  simp only [Pi.add_apply, leviCivita, bl_addR hb, bl_addL hb, dot_add_left, dot_add_right]; ring

theorem nab_subL (hb : isBilinearOp br) (a b Z : Fin m → K) :
    leviCivita br (a - b) Z = leviCivita br a Z - leviCivita br b Z := by
  funext i
  simp only [Pi.sub_apply, leviCivita, bl_subR hb, bl_subL hb, dot_sub_left, dot_sub_right]; ring

theorem part2 (br φ : (Fin m → K) → (Fin m → K) → (Fin m → K))
    (hL : isLieAlgebra br) (hN : isNormalMod br φ) (hS : ∀ X, isSkewSymm (φ X)) (h2 : (2 : K) ≠ 0) :
      (∀ X Y, leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y) ∧
      (∀ X Y Z, riemannCurv (modBracket br φ) X Y Z = riemannCurv br X Y Z) := by
  have hvan := (part1 br φ hL hN).2
  obtain ⟨hb, halt, hjac⟩ := hL
  obtain ⟨hφb, hder, hz1, hz2, hc⟩ := hN
  have hLC : ∀ X Y, leviCivita (modBracket br φ) X Y = leviCivita br X Y + φ X Y := by
    intro X Y; funext i
    have s1 := hS Y X (stdBasis i)
    have s2 := hS (stdBasis i) Y X
    have s3 := hS X (stdBasis i) Y
    rw [dot_std, dot_comm' X] at s1
    rw [dot_comm' Y] at s2
    rw [dot_std_left] at s3
    simp only [leviCivita, modBracket, Pi.add_apply, Pi.sub_apply, dot_add_left, dot_sub_left, dot_std]
    have h2' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    linear_combination (1 / 2 : K) * (-s1 + s2 - s3) + (φ X Y i) * h2'
  refine ⟨hLC, fun X Y Z => ?_⟩
  simp only [riemannCurv, hLC]
  have k1 := nab_der hb (φ X) (hder X) (hS X) Y Z
  have k2 := nab_der hb (φ Y) (hder Y) (hS Y) X Z
  rw [nab_addR hb, nab_addR hb, bl_addR hφb, bl_addR hφb, hvan, modBracket, nab_subL hb,
    nab_addL hb]
  linear_combination k1 - k2 + hc X Y Z

end field

theorem part3 (A N D : Type) [AddCommGroup A] [Group N]
      (σ κ : A → N → N) (d : (A × N) → (A × N) → D)
      (hσ : isGroupActionByAut σ) (hκ : isGroupActionByAut κ)
      (hcomm : ∀ a b v, σ a (κ b v) = κ b (σ a v))
      (hinv : ∀ p q r, d (sdpMul (fun a v => σ a (κ a v)) p q)
                  (sdpMul (fun a v => σ a (κ a v)) p r) = d q r)
      (hk : ∀ c q r, d (q.1, κ c q.2) (r.1, κ c r.2) = d q r) :
      isGroupActionByAut (fun a v => σ a (κ a v)) ∧
      (∀ p q r, sdpMul σ (sdpMul σ p q) r = sdpMul σ p (sdpMul σ q r)) ∧
      (∀ p, sdpMul σ (0, 1) p = p ∧ sdpMul σ p (0, 1) = p) ∧
      (∀ p, ∃ q, sdpMul σ p q = (0, 1) ∧ sdpMul σ q p = (0, 1)) ∧
      (∀ p q r, d (sdpMul σ p q) (sdpMul σ p r) = d q r) := by
  obtain ⟨s0, sadd, smul⟩ := hσ
  obtain ⟨k0, kadd, kmul⟩ := hκ
  have s1 : ∀ a, σ a 1 = 1 := by
    intro a; have := smul a 1 1; simp only [mul_one] at this
    exact (mul_eq_left.mp this.symm)
  refine ⟨⟨fun v => by simp [s0, k0], fun a b v => by simp only [sadd, kadd, hcomm],
    fun a u v => by simp only [smul, kmul]⟩, fun p q r => ?_, fun p => ⟨?_, ?_⟩,
    fun p => ⟨(-p.1, σ (-p.1) p.2⁻¹), ?_, ?_⟩, fun p q r => ?_⟩
  · simp only [sdpMul, sadd, smul, mul_assoc, add_assoc]
  · simp [sdpMul, s0]
  · simp [sdpMul, s1]
  · simp only [sdpMul, add_neg_cancel]
    rw [← sadd, add_neg_cancel, s0, mul_inv_cancel]
  · simp only [sdpMul, neg_add_cancel]
    rw [← smul, inv_mul_cancel, s1]
  · have e : ∀ x : A × N, sdpMul σ p x =
        sdpMul (fun a v => σ a (κ a v)) p (x.1, κ (-p.1) x.2) := by
      intro x; simp only [sdpMul]; rw [← kadd, add_neg_cancel, k0]
    rw [e, e, hinv, hk]

end OMA.Y381760

namespace OMA.Y381760

section sdp
variable {K : Type} [CommRing K] {k n : ℕ}

/-- first block -/
def prK (X : Fin (k + n) → K) : Fin k → K := fun i => X ⟨i.val, by omega⟩
/-- second block -/
def prN (X : Fin (k + n) → K) : Fin n → K := fun j => X ⟨k + j.val, by omega⟩

theorem sdp_ext (X Y : Fin (k + n) → K) (h1 : prK X = prK Y) (h2 : prN X = prN Y) : X = Y := by
  funext r
  by_cases hr : r.val < k
  · have := congrFun h1 ⟨r.val, hr⟩
    simpa [prK] using this
  · have := congrFun h2 ⟨r.val - k, by omega⟩
    simp only [prN] at this
    convert this using 2 <;> (apply Fin.ext; simp; omega)

theorem prK_add (X Y : Fin (k + n) → K) : prK (X + Y) = prK X + prK Y := rfl
theorem prN_add (X Y : Fin (k + n) → K) : prN (X + Y) = prN X + prN Y := rfl
theorem prK_sub (X Y : Fin (k + n) → K) : prK (X - Y) = prK X - prK Y := rfl
theorem prN_sub (X Y : Fin (k + n) → K) : prN (X - Y) = prN X - prN Y := rfl
theorem prK_smul (c : K) (X : Fin (k + n) → K) : prK (c • X) = c • prK X := rfl
theorem prN_smul (c : K) (X : Fin (k + n) → K) : prN (c • X) = c • prN X := rfl
theorem prK_zero : prK (0 : Fin (k + n) → K) = 0 := rfl
theorem prN_zero : prN (0 : Fin (k + n) → K) = 0 := rfl

theorem prK_sdp (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    prK (sdpBracket brN D X Y) = 0 := by
  funext i; simp [prK, sdpBracket]

theorem prN_sdp (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    prN (sdpBracket brN D X Y) = brN (prN X) (prN Y) + D (prK X) (prN Y) - D (prK Y) (prN X) := by
  funext j; simp [prN, sdpBracket]; rfl

theorem prK_mod (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    prK (sdpModMap Kact X Y) = 0 := by
  funext i; simp [prK, sdpModMap]

theorem prN_mod (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K)) (X Y : Fin (k + n) → K) :
    prN (sdpModMap Kact X Y) = -Kact (prK X) (prN Y) := by
  funext j; simp [prN, sdpModMap]; rfl

theorem dot_split (X Y : Fin (k + n) → K) : dot X Y = dot (prK X) (prK Y) + dot (prN X) (prN Y) := by
  unfold dot; rw [Fin.sum_univ_add]; rfl

end sdp
end OMA.Y381760

namespace OMA.Y381760

section sdp2
variable {K : Type} [CommRing K] {k n : ℕ}

theorem dot_neg_left' {m : ℕ} (u w : Fin m → K) : dot (-u) w = -dot u w := by
  simp [dot, Finset.sum_neg_distrib]
theorem dot_neg_right' {m : ℕ} (u w : Fin m → K) : dot w (-u) = -dot w u := by
  simp [dot, Finset.sum_neg_distrib]
theorem dot_zero_left' {m : ℕ} (w : Fin m → K) : dot (0 : Fin m → K) w = 0 := by
  simp [dot]

theorem sdp_lie (brN : (Fin n → K) → (Fin n → K) → (Fin n → K)) (hN : isLieAlgebra brN)
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hadd : ∀ a b u, D (a + b) u = D a u + D b u)
    (hsm : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hder : ∀ a, isDerivation brN (D a))
    (hcomm : ∀ a b u, D a (D b u) = D b (D a u)) :
    isLieAlgebra (sdpBracket brN D) := by
  have hb := hN.1
  have hanti := anti hN
  have D0 : ∀ u, D 0 u = 0 := fun u => by have := hsm 0 0 u; simpa using this
  have Dl : ∀ a, isLinearMap (D a) := fun a => (hder a).1
  refine ⟨⟨fun X => ⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X X' => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩
  · apply sdp_ext
    · simp only [prK_sdp, prK_add, add_zero]
    · simp only [prN_sdp, prN_add, prK_add, bl_addR hb, (Dl _).1, hadd]; abel
  · apply sdp_ext
    · simp only [prK_sdp, prK_smul, smul_zero]
    · simp only [prN_sdp, prN_smul, prK_smul, bl_smulR hb, (Dl _).2, hsm, smul_add, smul_sub]
  · apply sdp_ext
    · simp only [prK_sdp, prK_add, add_zero]
    · simp only [prN_sdp, prN_add, prK_add, bl_addL hb, (Dl _).1, hadd]; abel
  · apply sdp_ext
    · simp only [prK_sdp, prK_smul, smul_zero]
    · simp only [prN_sdp, prN_smul, prK_smul, bl_smulL hb, (Dl _).2, hsm, smul_add, smul_sub]
  · apply sdp_ext
    · simp only [prK_sdp, prK_zero]
    · simp only [prN_sdp, prN_zero, hN.2.1]; abel
  · apply sdp_ext
    · simp only [prK_sdp, prK_add, prK_zero, add_zero]
    · simp only [prN_sdp, prN_add, prK_sdp, prN_zero, D0, bl_addL hb, bl_subL hb,
        lin_sub (Dl _), (Dl _).1, (hder _).2, sub_zero, add_zero]
      linear_combination hN.2.2 (prN X) (prN Y) (prN Z)
        - hanti (prN X) (D (prK Z) (prN Y)) - hanti (prN Y) (D (prK X) (prN Z))
        - hanti (prN Z) (D (prK Y) (prN X))
        + hcomm (prK X) (prK Z) (prN Y) + hcomm (prK Y) (prK X) (prN Z)
        + hcomm (prK Z) (prK Y) (prN X)

theorem sdp_mod (brN : (Fin n → K) → (Fin n → K) → (Fin n → K)) (hN : isLieAlgebra brN)
    (D : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (hsm : ∀ (c : K) a u, D (c • a) u = c • D a u)
    (hder : ∀ a, isDerivation brN (D a))
    (Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
    (kadd : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
    (ksm : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
    (kder : ∀ a, isDerivation brN (Kact a))
    (kD : ∀ a b u, Kact a (D b u) = D b (Kact a u))
    (kK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u)) :
    isNormalMod (sdpBracket brN D) (sdpModMap Kact) := by
  have hb := hN.1
  have D0 : ∀ u, D 0 u = 0 := fun u => by have := hsm 0 0 u; simpa using this
  have K0 : ∀ u, Kact 0 u = 0 := fun u => by have := ksm 0 0 u; simpa using this
  have Dl : ∀ a, isLinearMap (D a) := fun a => (hder a).1
  have Kl : ∀ a, isLinearMap (Kact a) := fun a => (kder a).1
  refine ⟨⟨fun X => ⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X X' => ?_, fun c X => ?_⟩⟩,
    fun X => ⟨⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
    fun X Y Z => ?_⟩
  · apply sdp_ext
    · simp only [prK_mod, prK_add, add_zero]
    · simp only [prN_mod, prN_add, prK_add, (Kl _).1]; abel
  · apply sdp_ext
    · simp only [prK_mod, prK_smul, smul_zero]
    · simp only [prN_mod, prN_smul, prK_smul, (Kl _).2, smul_neg]
  · apply sdp_ext
    · simp only [prK_mod, prK_add, add_zero]
    · simp only [prN_mod, prN_add, prK_add, kadd]; abel
  · apply sdp_ext
    · simp only [prK_mod, prK_smul, smul_zero]
    · simp only [prN_mod, prN_smul, prK_smul, ksm, smul_neg]
  · apply sdp_ext
    · simp only [prK_mod, prK_add, add_zero]
    · simp only [prN_mod, prN_add, prK_add, (Kl _).1]; abel
  · apply sdp_ext
    · simp only [prK_mod, prK_smul, smul_zero]
    · simp only [prN_mod, prN_smul, prK_smul, (Kl _).2, smul_neg]
  · apply sdp_ext
    · simp only [prK_mod, prK_sdp, prK_add, add_zero]
    · simp only [prN_mod, prN_sdp, prK_mod, prN_add, D0, lin_neg (Kl _), lin_neg (Dl _),
        lin_sub (Kl _), (Kl _).1, (kder _).2, kD, bl_negL hb, bl_negR hb, sub_zero]
      ring
  · apply sdp_ext
    · simp only [prK_mod, prK_zero]
    · simp only [prN_mod, prK_sdp, K0, neg_zero, prN_zero]
  · apply sdp_ext
    · simp only [prK_mod, prK_zero]
    · simp only [prN_mod, prK_mod, K0, neg_zero, prN_zero]
  · apply sdp_ext
    · simp only [prK_mod]
    · simp only [prN_mod, prK_mod, lin_neg (Kl _), kK]

end sdp2
end OMA.Y381760

namespace OMA.Y381760

theorem dot_zero_right' {K : Type} [CommRing K] {m : ℕ} (w : Fin m → K) :
    dot w (0 : Fin m → K) = 0 := by
  simp [dot]

theorem part4a (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (k n : ℕ)
      (brN : (Fin n → K) → (Fin n → K) → (Fin n → K))
      (S Kact : (Fin k → K) → (Fin n → K) → (Fin n → K))
      (hN : isLieAlgebra brN)
      (sadd : ∀ a b u, S (a + b) u = S a u + S b u)
      (ssm : ∀ (c : K) a u, S (c • a) u = c • S a u)
      (sder : ∀ a, isDerivation brN (S a))
      (kadd : ∀ a b u, Kact (a + b) u = Kact a u + Kact b u)
      (ksm : ∀ (c : K) a u, Kact (c • a) u = c • Kact a u)
      (kder : ∀ a, isDerivation brN (Kact a))
      (kskew : ∀ a, isSkewSymm (Kact a))
      (sS : ∀ a b u, S a (S b u) = S b (S a u))
      (kK : ∀ a b u, Kact a (Kact b u) = Kact b (Kact a u))
      (sK : ∀ a b u, S a (Kact b u) = Kact b (S a u)) :
      let Dfull : (Fin k → K) → (Fin n → K) → (Fin n → K) := fun a u => S a u + Kact a u
      isLieAlgebra (sdpBracket brN Dfull) ∧
      isNormalMod (sdpBracket brN Dfull) (sdpModMap Kact) ∧
      (∀ X, isSkewSymm (sdpModMap Kact X)) ∧
      modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S ∧
      (∀ X Y Z, riemannCurv (sdpBracket brN S) X Y Z =
                riemannCurv (sdpBracket brN Dfull) X Y Z) := by
  intro Dfull
  have hb := hN.1
  have Sl : ∀ a, isLinearMap (S a) := fun a => (sder a).1
  have Kl : ∀ a, isLinearMap (Kact a) := fun a => (kder a).1
  have hadd : ∀ a b u, Dfull (a + b) u = Dfull a u + Dfull b u := by
    intro a b u; simp only [Dfull, sadd, kadd]; abel
  have hsm : ∀ (c : K) a u, Dfull (c • a) u = c • Dfull a u := by
    intro c a u; simp only [Dfull, ssm, ksm, smul_add]
  have hder : ∀ a, isDerivation brN (Dfull a) := by
    intro a
    refine ⟨⟨fun u v => ?_, fun c u => ?_⟩, fun u v => ?_⟩
    · simp only [Dfull, (Sl a).1, (Kl a).1]; abel
    · simp only [Dfull, (Sl a).2, (Kl a).2, smul_add]
    · simp only [Dfull, (sder a).2, (kder a).2, bl_addL hb, bl_addR hb]; abel
  have hcomm : ∀ a b u, Dfull a (Dfull b u) = Dfull b (Dfull a u) := by
    intro a b u
    simp only [Dfull, (Sl _).1, (Kl _).1]
    rw [sS a b u, kK a b u, sK a b u, ← sK b a u]; abel
  have kD : ∀ a b u, Kact a (Dfull b u) = Dfull b (Kact a u) := by
    intro a b u
    simp only [Dfull, (Kl _).1]
    rw [kK a b u, ← sK b a u]
  have L := sdp_lie brN hN Dfull hadd hsm hder hcomm
  have Nm := sdp_mod brN hN Dfull hsm hder Kact kadd ksm kder kD kK
  have hsk : ∀ X, isSkewSymm (sdpModMap Kact X) := by
    intro X Y Z
    rw [dot_split, dot_split, prK_mod, prK_mod, prN_mod, prN_mod, dot_zero_left', dot_zero_right',
      dot_neg_left', dot_neg_right']
    have := kskew (prK X) (prN Y) (prN Z)
    linear_combination -this
  have hmod : modBracket (sdpBracket brN Dfull) (sdpModMap Kact) = sdpBracket brN S := by
    funext X Y
    apply sdp_ext
    · simp only [modBracket, prK_add, prK_sub, prK_sdp, prK_mod]; simp
    · simp only [modBracket, prN_add, prN_sub, prN_sdp, prN_mod, Dfull]; abel
  refine ⟨L, Nm, hsk, hmod, fun X Y Z => ?_⟩
  have := (part2 (sdpBracket brN Dfull) (sdpModMap Kact) L Nm hsk two_ne_zero).2 X Y Z
  rw [hmod] at this
  exact this

theorem part4b (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (α β : K) :
      isLieAlgebra (spiralHeintzeBracket α β) ∧
      isNormalMod (spiralHeintzeBracket α β) (spiralModMap β) ∧
      (∀ X, isSkewSymm (spiralModMap β X)) ∧
      modBracket (spiralHeintzeBracket α β) (spiralModMap β) = spiralHeintzeBracket α 0 ∧
      (β ≠ 0 → ∀ (lam : K) (v : Fin 3 → K),
        v 0 = 0 → (v 1 ≠ 0 ∨ v 2 ≠ 0) →
        spiralHeintzeBracket α β (stdBasis 0) v ≠ lam • v) ∧
      (∀ (X v : Fin 3 → K), v 0 = 0 →
        spiralHeintzeBracket α 0 X v = (α * X 0) • v) ∧
      (∀ X Y,
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α 0) X Y Y) X =
          -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) ∧
        dot (riemannCurv (spiralHeintzeBracket α β) X Y Y) X ≤ 0) := by
  have curv : ∀ (γ : K) (X Y : Fin 3 → K),
      dot (riemannCurv (spiralHeintzeBracket α γ) X Y Y) X =
        -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
    intro γ X Y
    simp [riemannCurv, leviCivita, dot, Fin.sum_univ_three, stdBasis, spiralHeintzeBracket]
    ring
  refine ⟨⟨⟨fun X => ⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X X' => ?_, fun c X => ?_⟩⟩,
      fun X => ?_, fun X Y Z => ?_⟩,
    ⟨⟨fun X => ⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X X' => ?_, fun c X => ?_⟩⟩,
      fun X => ⟨⟨fun Y Y' => ?_, fun c Y => ?_⟩, fun Y Z => ?_⟩, fun X Y Z => ?_, fun X Y Z => ?_,
      fun X Y Z => ?_⟩,
    fun X Y Z => ?_, ?_, ?_, fun X v hv0 => by funext r; fin_cases r <;> simp [spiralHeintzeBracket, hv0] <;> ring,
    fun X Y => ⟨curv β X Y, curv 0 X Y, ?_⟩⟩
  all_goals first
    | (funext r; fin_cases r <;> simp [spiralHeintzeBracket, spiralModMap] <;> ring)
    | skip
  · simp [dot, Fin.sum_univ_three, spiralModMap]; ring
  · funext X Y r; fin_cases r <;> simp [modBracket, spiralHeintzeBracket, spiralModMap] <;> ring
  · intro hβ lam v hv0 hv hEq
    have e1 := congrFun hEq 1
    have e2 := congrFun hEq 2
    simp [spiralHeintzeBracket, stdBasis, hv0] at e1 e2
    have h : β * (v 1 * v 1 + v 2 * v 2) = 0 := by linear_combination -(v 2 * e1) + v 1 * e2
    rcases mul_eq_zero.mp h with h | h
    · exact hβ h
    · have h1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
      rcases hv with hv | hv <;> contradiction
  · rw [curv β X Y]
    have : 0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
      simp only [dot, Fin.sum_univ_three]
      nlinarith [sq_nonneg (X 0 * Y 1 - X 1 * Y 0), sq_nonneg (X 0 * Y 2 - X 2 * Y 0),
        sq_nonneg (X 1 * Y 2 - X 2 * Y 1)]
    nlinarith [mul_self_nonneg α]

end OMA.Y381760

open OMA.Y381760 in
theorem OMA.solution : type_of% @OMA.S_mo_381760.main := by
  refine ⟨fun K _ m br φ hL hN => part1 br φ hL hN, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ m br φ hL hN hS
    have h := part2 br φ hL hN hS two_ne_zero
    exact ⟨h.1, h.2, fun X Y => by rw [h.2]⟩
  · intro A N D _ _ σ κ d h1 h2 h3 h4 h5
    exact part3 A N D σ κ d h1 h2 h3 h4 h5
  · intro K _ _ _ k n brN S Kact h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    exact part4a K k n brN S Kact h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · intro K _ _ _ α β
    exact part4b K α β
