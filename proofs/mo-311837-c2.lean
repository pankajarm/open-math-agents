import OMAStatements.S_mo_311837_c2
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_311837_c2

private def adj (M : Mat) : Mat := ⟨M.d,-M.b,-M.c,M.a⟩

private lemma covers (M : Mat) (h : det M ≠ 0) :
    Function.Surjective (act M) ∧ IsCoveringMap (act M) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have left (x : Torus) : act (adj M) (act M x) = det M • x := by
    apply Prod.ext <;> simp [act, adj, det] <;> module
  have right (x : Torus) : act M (act (adj M) x) = det M • x := by
    apply Prod.ext <;> simp [act, adj, det] <;> module
  have hs : Function.Surjective (act M) := by
    intro x
    have mul : Function.Surjective (fun y : T => det M • y) :=
      (AddCircle.isAddQuotientCoveringMap_zsmul (1 : ℝ) (n := det M)
        (Int.cast_ne_zero.mpr h).isUnit).toIsQuotientMap.surjective
    obtain ⟨u, hu⟩ := mul x.1
    obtain ⟨v, hv⟩ := mul x.2
    exact ⟨act (adj M) (u,v), (right (u,v)).trans (Prod.ext hu hv)⟩
  have hc : Continuous (act M) := by
    change Continuous (fun x : Torus =>
      (M.a • x.1 + M.b • x.2, M.c • x.1 + M.d • x.2))
    fun_prop
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  have hf := AddCircle.finite_torsion_of_isSMulRegular_int (1 : ℝ) (det M)
    (show IsSMulRegular ℝ (det M) from by
      intro x y hxy
      simp only [zsmul_eq_mul] at hxy
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr h) hxy)
  have hk : ((act M).ker : Set Torus).Finite := by
    apply (hf.prod hf).subset
    intro x hx
    have hz : det M • x = 0 := by
      rw [← left, (show act M x = 0 from hx), map_zero]
    exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  exact ⟨hs, (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := act M) hk.isDiscrete).isCoveringMap⟩

private lemma vanish (C : Spin → Bit) (h : Natural C) (s : Spin) : C s = 0 := by
  have hex : ∃ M : Mat, det M = 2 ∧ pull M (1,0) = s := by
    rcases s with ⟨x,y⟩
    fin_cases x <;> fin_cases y
    · exact ⟨⟨2,0,0,1⟩, by decide, by decide⟩
    · exact ⟨⟨0,1,-2,0⟩, by decide, by decide⟩
    · exact ⟨⟨1,0,0,2⟩, by decide, by decide⟩
    · exact ⟨⟨1,1,0,2⟩, by decide, by decide⟩
  obtain ⟨M,hM,rfl⟩ := hex
  rw [h M (by omega) (covers M (by omega)).2, hM, show ((2 : ℤ) : Bit) = 0 by decide, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_311837_c2.main := by
  refine ⟨covers, ?_, ?_, fun C => ⟨vanish C, ?_⟩, ?_⟩
  · intro h x y
    simp only [q, Prod.fst_add, Prod.snd_add]
    ring
  · intro h
    rcases h with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> decide
  · intro h M _ _ s
    rw [h, h, mul_zero]
  · intro h
    exact (show arf (0,0) ≠ 0 by decide) (vanish _ h _)
