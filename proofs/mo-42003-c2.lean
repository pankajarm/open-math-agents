import OMAStatements.S_mo_42003_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_42003_c2

private lemma eulerForm {n : ℕ} {F : Y → ℂ} (hf : form n F) (y : Y) :
    fderiv ℂ F y y = n * F y := by
  have h₁ : HasDerivAt (fun s : ℂ => s • y) y 1 := by
    simpa using (hasDerivAt_id' (1 : ℂ)).smul_const y
  have h₂ : HasDerivAt (fun s : ℂ => F (s • y)) (fderiv ℂ F y y) 1 :=
    (hf.1 y).hasFDerivAt.comp_hasDerivAt_of_eq 1 h₁ (by simp)
  have h₃ : HasDerivAt (fun s : ℂ => F (s • y)) (n * F y) 1 := by
    simp_rw [hf.2]
    simpa using ((hasDerivAt_id' (1 : ℂ)).fun_pow n).mul_const (F y)
  exact h₂.unique h₃

private lemma coordinateChanges {Q C q c : Y → ℂ} (hQ : form 2 Q) (hC : form 3 C) :
    k3Change Q C q c ↔ cubicChange Q C q c := by
  constructor
  · rintro ⟨A, L, a, b, h⟩
    refine ⟨A + (b/3) • LinearMap.id, L, a - 2*(b/3), fun y => ?_⟩
    constructor
    · rw [(h y).1]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, smul_eq_mul, eulerForm hQ]
      norm_num
      ring
    · rw [(h y).2]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul, smul_eq_mul, eulerForm hC]
      norm_num
      ring
  · rintro ⟨A, L, a, h⟩
    exact ⟨A, L, a, 0, fun y => by simpa using h y⟩

theorem OMA.solution : type_of% @OMA.S_mo_42003_c2.main := by
  intro Q C q c H B t hQ hC hH hB hb hK
  let v := fderiv ℂ H (0,0) (1,0)
  have hp : HasDerivAt (fun s => H (s,0)) v 0 :=
    hH.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))) rfl
  have ht := (hasDerivAt_id' (0 : ℂ)).mul_const t
  have hs : HasDerivAt (fun s : ℂ => (s*t)^2) 0 0 := by
    simpa using ht.fun_pow 2
  have hp' : HasDerivAt (fun s => H (s,(s*t)^2)) v 0 :=
    hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0 : ℂ)).prodMk hs) (by simp)
  have ho : HasDerivAt (fun s => s*t*B s) (t*B 0) 0 := by
    simpa using ht.fun_mul hB.hasDerivAt
  have hd : HasDerivAt (lifted H B t) (v, t*B 0) 0 := hp'.prodMk ho
  rw [hd.deriv, ← coordinateChanges hQ hC, ← hK, hp.deriv]
  change (v, t*B 0) = (0,0) ↔ _
  simp [hb, and_comm]
