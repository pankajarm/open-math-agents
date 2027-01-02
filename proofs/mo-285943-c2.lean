import OMAStatements.S_mo_285943_c2
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_285943_c2

theorem OMA.solution : type_of% @OMA.S_mo_285943_c2.main := by
  classical
  intro n T _ χ a m hT ha lift
  have hz (r : ℝ) : phase r = 0 ↔ ∃ k : ℤ, (k : ℝ) = r := by
    change (r : AddCircle (1 : ℝ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    simp
  have hm (x) : phase ((m : ℝ) * a x) = m • χ x := by
    rw [← nsmul_eq_mul, map_nsmul, ha]
  constructor
  · constructor
    · rintro ⟨b, hb⟩
      let f := fun x => (m : ℝ) * a x - (b x : ℝ)
      have hf (x y) : f (x + y) = f x + f y := by
        dsimp [f]
        linarith [hb x y]
      have h0 : f 0 = 0 := by simpa using hf 0 0
      refine ⟨{ toFun := f, map_zero' := h0, map_add' := hf }, ?_⟩
      intro x
      change phase ((m : ℝ) * a x - (b x : ℝ)) = _
      rw [map_sub, hm, (hz _).mpr ⟨b x, rfl⟩, sub_zero]
    · rintro ⟨L, hL⟩
      have h (x) : phase ((m : ℝ) * a x - L x) = 0 := by
        rw [map_sub, hm, hL, sub_self]
      choose b hb using fun x => (hz _).mp (h x)
      refine ⟨b, fun x y => ?_⟩
      rw [hb, hb, hb, map_add]
      ring
  · constructor
    · rintro ⟨L, hL⟩ t
      obtain ⟨k, hk, ht⟩ := hT t
      have e : k • ((0,t) : H n T) = 0 := by simp [ht]
      have eq : (k : ℝ) * L (0,t) = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, e, map_zero]
      have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [← hL, (mul_eq_zero.mp eq).resolve_left h0, map_zero]
    · intro ht
      let e (i : Fin n) : H n T := (fun j => if i = j then 1 else 0, 0)
      let L : H n T →+ ℝ :=
        { toFun := fun x => ∑ i, x.1 i • ((m : ℝ) * a (e i))
          map_zero' := by simp
          map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib] }
      refine ⟨L, ?_⟩
      rintro ⟨z,t⟩
      have hsum : ∑ i, z i • e i = (z,0) := by
        apply Prod.ext
        · funext j
          rw [Prod.fst_sum, Finset.sum_apply]
          simp [e, mul_ite, smul_ite]
        · simp [Prod.snd_sum, e]
      change phase (∑ i, z i • ((m : ℝ) * a (e i))) = _
      rw [map_sum]
      simp only [map_zsmul, hm, ← smul_comm (m : ℕ)]
      simp only [← Finset.smul_sum, ← map_zsmul, ← map_sum, hsum]
      rw [show ((z,t) : H n T) = (z,0) + (0,t) by simp, map_add, smul_add, ht, add_zero]
