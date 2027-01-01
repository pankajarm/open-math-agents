import OMAStatements.S_mo_485493_c2
import Mathlib

open OMA.S_mo_485493_c2

namespace KBTorus

/-- Upper and lower unipotent matrices. -/
def up (t : GaussianInt) : SL2 := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
def lo (t : GaussianInt) : SL2 := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

lemma up_mem {Γ : Subgroup SL2} {N t : GaussianInt} (h : ContainsLevel Γ N) (ht : N ∣ t) :
    up t ∈ Γ := h _ (by intro i j; fin_cases i <;> fin_cases j <;> simp [up, ht])
lemma lo_mem {Γ : Subgroup SL2} {N t : GaussianInt} (h : ContainsLevel Γ N) (ht : N ∣ t) :
    lo t ∈ Γ := h _ (by intro i j; fin_cases i <;> fin_cases j <;> simp [lo, ht])

lemma up_vec (t a b : GaussianInt) : (up t).1.mulVec ![a, b] = ![a + t * b, b] := by
  funext i; fin_cases i <;> simp [up, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma lo_vec (t a b : GaussianInt) : (lo t).1.mulVec ![a, b] = ![a, t * a + b] := by
  funext i; fin_cases i <;> simp [lo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma exists_level (N : GaussianInt) (hN : N ≠ 0) : ∃ m : ℕ, 0 < m ∧ N ∣ (m : GaussianInt) := by
  refine ⟨N.norm.natAbs, Int.natAbs_pos.mpr (by simpa using hN), ?_⟩
  refine ⟨star N, ?_⟩
  have h : ((N.norm.natAbs : ℤ) : GaussianInt) = N * star N := by
    rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg N)]; exact Zsqrtd.norm_eq_mul_conj N
  rw [← h, Int.cast_natCast]

lemma split (v : V) : v = ![v 0, 0] + ![0, v 1] := by
  funext i; fin_cases i <;> simp

end KBTorus
open KBTorus

theorem OMA.solution : type_of% @OMA.S_mo_485493_c2.main := by
  intro Γ N hN hΓ
  obtain ⟨m, hm, hNm⟩ := exists_level N hN
  have co : ∀ v : V,
      m • v ∈ AddSubgroup.closure {x : V | ∃ A ∈ Γ, ∃ w : V, x = A.1.mulVec w - w} := by
    intro v
    have e : m • v = ((up m).1.mulVec ![0, v 0] - ![0, v 0]) +
        ((lo m).1.mulVec ![v 1, 0] - ![v 1, 0]) := by
      rw [up_vec, lo_vec]
      funext i; fin_cases i <;> simp
    rw [e]
    exact add_mem (AddSubgroup.subset_closure ⟨_, up_mem hΓ hNm, _, rfl⟩)
      (AddSubgroup.subset_closure ⟨_, lo_mem hΓ hNm, _, rfl⟩)
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨⟨m, hm, co⟩, ?_, ?_⟩
  · intro f hf
    refine AddMonoidHom.ext fun v => ?_
    have hle : AddSubgroup.closure {x : V | ∃ A ∈ Γ, ∃ w : V, x = A.1.mulVec w - w} ≤ f.ker := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨A, hA, w, rfl⟩
      change f _ = 0
      rw [map_sub, hf A hA w, sub_self]
    have h := hle (co v)
    rw [AddMonoidHom.mem_ker, map_nsmul, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hmz
  · intro ω halt
    have skew : ∀ v w, ω w v = - ω v w := by
      intro v w
      have h := halt (v + w)
      simp only [map_add, AddMonoidHom.add_apply, halt] at h
      linarith
    constructor
    · intro hinv
      have cancel : ∀ x y : ℤ, (m : ℤ) * x = m * y → x = y := fun x y h => mul_left_cancel₀ hmz h
      have e1m : ∀ z : GaussianInt, (![(m : GaussianInt) * z, 0] : V) = m • ![z, 0] := by
        intro z; funext i; fin_cases i <;> simp
      have e2m : ∀ z : GaussianInt, (![0, (m : GaussianInt) * z] : V) = m • ![0, z] := by
        intro z; funext i; fin_cases i <;> simp
      have s1 : ∀ a b : GaussianInt, (![a, b] : V) = ![a, 0] + ![0, b] := by
        intro a b; funext i; fin_cases i <;> simp
      have α : ∀ z w : GaussianInt, ω ![z, 0] ![w, 0] = 0 := by
        intro z w
        have h := hinv _ (up_mem hΓ hNm) ![z, 0] ![0, w]
        rw [up_vec, up_vec, s1 (0 + m * w) w] at h
        simp only [mul_zero, add_zero, zero_add, map_add, e1m, map_nsmul] at h
        simp only [nsmul_eq_mul] at h
        exact cancel _ _ (by linarith)
      have γ : ∀ z w : GaussianInt, ω ![0, z] ![0, w] = 0 := by
        intro z w
        have h := hinv _ (lo_mem hΓ hNm) ![0, z] ![w, 0]
        rw [lo_vec, lo_vec, s1 w (m * w + 0)] at h
        simp only [mul_zero, add_zero, zero_add, map_add, e2m, map_nsmul] at h
        simp only [nsmul_eq_mul] at h
        exact cancel _ _ (by linarith)
      have β : ∀ u z w : GaussianInt, ω ![u * z, 0] ![0, w] = ω ![u * w, 0] ![0, z] := by
        intro u z w
        have h := hinv _ (up_mem hΓ (hNm.mul_right u)) ![0, z] ![0, w]
        rw [up_vec, up_vec, s1 (0 + m * u * z) z, s1 (0 + m * u * w) w] at h
        simp only [zero_add, mul_assoc, map_add, AddMonoidHom.add_apply, α, γ] at h
        rw [skew ![(m : GaussianInt) * (u * w), 0] ![0, z]] at h
        simp only [e1m, map_nsmul, AddMonoidHom.nsmul_apply] at h
        simp only [nsmul_eq_mul] at h
        exact cancel _ _ (by linarith)
      let φ : GaussianInt →+ ℤ :=
        { toFun := fun z => ω ![z, 0] ![0, 1]
          map_zero' := by
            have : (![0, 0] : V) = 0 := by funext i; fin_cases i <;> simp
            rw [this]; simp
          map_add' := by
            intro a b
            have : (![a + b, 0] : V) = ![a, 0] + ![b, 0] := by funext i; fin_cases i <;> simp
            rw [this, map_add]; rfl }
      have b1 : ∀ z w : GaussianInt, ω ![z, 0] ![0, w] = φ (z * w) := by
        intro z w
        have := β z 1 w
        rw [mul_one] at this
        exact this
      refine ⟨φ, ?_, ?_⟩
      · intro v w
        conv_lhs => rw [split v, split w]
        simp only [map_add, AddMonoidHom.add_apply, α, γ]
        rw [skew ![w 0, 0] ![0, v 1], b1, b1, map_sub, mul_comm (v 1)]
        ring
      · intro ψ hψ
        refine AddMonoidHom.ext fun z => ?_
        have := hψ ![z, 0] ![0, 1]
        simp at this
        exact this.symm
    · rintro ⟨φ, hφ, -⟩ A _ v w
      rw [hφ, hφ]
      congr 1
      have hd := A.2
      rw [Matrix.det_fin_two] at hd
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (v 0 * w 1 - v 1 * w 0) * hd
