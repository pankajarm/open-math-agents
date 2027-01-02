import OMAStatements.S_mo_134483_c2
import Mathlib.LinearAlgebra.BilinearMap

open OMA.S_mo_134483_c2

variable {G U V T W : Type} [Group G] [Fintype G]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup T] [Module ℚ T] [AddCommGroup W] [Module ℚ W]
    (P : Transfer G U V) (Q : Transfer G T W)
    (A : U →ₗ[ℚ] T →ₗ[ℚ] ℚ) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)

private lemma proj
    (inv : ∀ g v w, B (P.act g v) (Q.act g w) = B v w)
    (deg : ∀ x y, B (P.pull x) (Q.pull y) = (Fintype.card G : ℚ) * A x y)
    (x : U) (w : W) : B (P.pull x) w = A x (Q.push w) := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [← deg, Q.trace, map_sum]
  have term (g : G) : B (P.pull x) (Q.act g w) = B (P.pull x) w := by
    simpa only [P.fixed] using inv g (P.pull x) w
  simp [term, nsmul_eq_mul]

private lemma descend (left : ∀ x w, B (P.pull x) w = A x (Q.push w))
    (right : ∀ v y, B v (Q.pull y) = A (P.push v) y)
    (perfect : Function.Bijective B) : Function.Bijective A := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro x y hxy
    have h : P.pull x = P.pull y := by
      apply perfect.1
      apply LinearMap.ext
      intro w
      rw [left, left, hxy]
    have h' := congrArg P.push h
    rw [P.degree, P.degree] at h'
    simpa [smul_smul, hn] using congrArg (fun u => (Fintype.card G : ℚ)⁻¹ • u) h'
  intro φ
  obtain ⟨v,hv⟩ := perfect.2 ((Fintype.card G : ℚ)⁻¹ • φ.comp Q.push)
  refine ⟨P.push v, ?_⟩
  apply LinearMap.ext
  intro y
  rw [← right, hv, LinearMap.smul_apply, LinearMap.comp_apply, Q.degree, map_smul]
  exact inv_smul_smul₀ hn (φ y)

theorem OMA.solution : type_of% @OMA.S_mo_134483_c2.main := by
  intro G U V T W _ _ _ _ _ _ _ _ _ _ P Q A B inv deg hB hB'
  have left := proj P Q A B inv deg
  have right : ∀ v y, B v (Q.pull y) = A (P.push v) y :=
    fun v y => proj Q P A.flip B.flip (fun g w v => inv g v w)
      (fun y x => deg x y) y v
  exact ⟨left, right, descend P Q A B left right hB,
    descend Q P A.flip B.flip (fun y v => right v y) (fun w x => left x w) hB'⟩
