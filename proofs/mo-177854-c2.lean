import OMAStatements.S_mo_177854_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_177854_c2 unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_177854_c2.main := by
  classical
  intro M E _ _ _ A T v hT hv hb hf hA
  let D := T.piecewise (fun p => disk (v p)) (fun _ => ((0 : E), (-1 : ℝ)))
  have onT (p) (hp : p ∈ T) : D p = disk (v p) := by simp [D,hp]
  have offT (p) (hp : p ∉ T) : D p = (0,-1) := by simp [D,hp]
  have boundary (p) (hp : ‖v p‖ = 1) : disk (v p) = (0,-1) := by
    norm_num [disk, hp]
  have hc : Continuous D := by
    refine continuous_piecewise (fun p hp => boundary p (hf p hp)) ?_ continuousOn_const
    rw [hT.closure_eq]
    have h := hv.norm.pow 2
    exact ((continuousOn_const.mul (continuousOn_const.sub h).sqrt).smul hv).prodMk
      (continuousOn_const.sub (continuousOn_const.mul h))
  have hs (p) : ‖(D p).1‖ ^ 2 + (D p).2 ^ 2 = 1 := by
    by_cases hp : p ∈ T
    · have hh : 0 ≤ 1 - ‖v p‖^2 := by
        nlinarith [norm_nonneg (v p), hb p hp]
      rw [onT p hp]
      simp only [disk, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hh]
      ring
    · rw [offT p hp]
      norm_num
  let F : C(I × M, Sphere E) := ⟨fun p => ⟨D p, hs p⟩, hc.subtype_mk _⟩
  let f (t : I) : C(M, Sphere E) :=
    ⟨fun x => F (t,x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hrel (t : I) (x) (hx : x ∈ A) : F (t,x) = F (0,x) :=
    Subtype.ext ((offT _ (hA t x hx)).trans (offT _ (hA 0 x hx)).symm)
  let H : ContinuousMap.HomotopyRel (f 0) (f 1) A :=
    ⟨⟨F, fun _ => rfl, fun _ => rfl⟩, hrel⟩
  refine ⟨f 0, f 1, H, fun x hx => offT _ (hA 0 x hx), onT, ?_, ?_⟩
  · intro p
    change D p = (0,1) ↔ _
    by_cases hp : p ∈ T
    · rw [onT p hp]
      constructor
      · intro h
        have ht : 1 - 2 * ‖v p‖ ^ 2 = 1 := congrArg Prod.snd h
        exact ⟨hp, norm_eq_zero.mp (by nlinarith)⟩
      · rintro ⟨_, hz⟩
        simp [hz, disk]
    · rw [offT p hp]
      norm_num [hp]
  · intro p
    change D p = (0,-1) ↔ _
    by_cases hp : p ∈ T
    · rw [onT p hp]
      constructor
      · intro h
        have ht : 1 - 2 * ‖v p‖ ^ 2 = -1 := congrArg Prod.snd h
        right
        nlinarith [norm_nonneg (v p)]
      · exact fun h => boundary p (h.resolve_left (not_not.mpr hp))
    · simp [offT p hp, hp]
