import OMAStatements.S_mo_330689_c2
import Mathlib

namespace OMA.W330689c2

variable (p : ℕ) [Fact p.Prime]

/-- `p` is not a square in `ℚ_[p]`: its valuation is odd. -/
lemma not_sq (c : ℚ_[p]) : c ^ 2 ≠ (p : ℚ_[p]) := by
  intro h
  have hval := congrArg Padic.valuation h
  rw [Padic.valuation_pow, Padic.valuation_p] at hval
  omega

lemma mulVec_apply (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) (v : Fin 2 → ℚ_[p]) (i : Fin 2) :
    M.mulVec v i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.mulVec, Fin.sum_univ_two]

lemma no_eigenvector (v : Fin 2 → ℚ_[p]) (hv : v ≠ 0) (c : ℚ_[p]) :
    (!![0, (p : ℚ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ_[p]).mulVec v ≠ c • v := by
  intro h
  have h0 : (p : ℚ_[p]) * v 1 = c * v 0 := by
    have hh := congrFun h 0
    rw [mulVec_apply] at hh
    simpa using hh
  have h1 : v 0 = c * v 1 := by
    have hh := congrFun h 1
    rw [mulVec_apply] at hh
    simpa using hh
  by_cases hv1 : v 1 = 0
  · apply hv
    have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
    funext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
  · rw [h1] at h0
    have hkey : (c ^ 2 - (p : ℚ_[p])) * v 1 = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp hkey with hc | hc
    · exact not_sq p c (sub_eq_zero.mp hc)
    · exact hv1 hc

lemma stable_eq_top (W : Submodule ℚ_[p] (Fin 2 → ℚ_[p]))
    (hstab : ∀ w ∈ W, (!![0, (p : ℚ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ_[p]).mulVec w ∈ W)
    (hW : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨w, hwW, hw⟩ := (Submodule.ne_bot_iff W).mp hW
  have hd : w 0 ^ 2 - (p : ℚ_[p]) * w 1 ^ 2 ≠ 0 := by
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := by
        intro h0
        apply hw
        funext i
        fin_cases i
        · simpa using h0
        · simpa using hw1
      simpa [hw1] using pow_ne_zero 2 hw0
    · intro hzero
      apply not_sq p (w 0 / w 1)
      field_simp
      linear_combination hzero
  set φw := (!![0, (p : ℚ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ_[p]).mulVec w with hφw
  have hφ0 : φw 0 = (p : ℚ_[p]) * w 1 := by
    rw [hφw, mulVec_apply]; simp
  have hφ1 : φw 1 = w 0 := by
    rw [hφw, mulVec_apply]; simp
  refine Submodule.eq_top_iff'.mpr ?_
  intro u
  set d := w 0 ^ 2 - (p : ℚ_[p]) * w 1 ^ 2 with hdd
  set a := (u 0 * w 0 - u 1 * ((p : ℚ_[p]) * w 1)) / d with ha
  set b := (w 0 * u 1 - w 1 * u 0) / d with hb
  have c0 : u 0 = a * w 0 + b * φw 0 := by
    rw [ha, hb, hφ0]
    field_simp
    ring
  have c1 : u 1 = a * w 1 + b * φw 1 := by
    rw [ha, hb, hφ1]
    field_simp
    ring
  have hu : u = a • w + b • φw := by
    funext i
    fin_cases i
    · simpa using c0
    · simpa using c1
  rw [hu]
  exact W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ (hstab w hwW))

lemma no_opposite (W : Submodule ℚ_[p] (Fin 2 → ℚ_[p]))
    (hstab : ∀ w ∈ W, (!![0, (p : ℚ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ_[p]).mulVec w ∈ W) :
    ¬ IsCompl (Submodule.span ℚ_[p] {(fun i => if i = 0 then 1 else 0 : Fin 2 → ℚ_[p])}) W := by
  intro hcompl
  set e : Fin 2 → ℚ_[p] := fun i => if i = 0 then 1 else 0 with he
  have hWne : W ≠ ⊥ := by
    intro hWbot
    rw [hWbot] at hcompl
    have htop : Submodule.span ℚ_[p] {e} = ⊤ := codisjoint_bot.mp hcompl.codisjoint
    have hmem : (fun i => if i = 0 then (0 : ℚ_[p]) else 1) ∈ Submodule.span ℚ_[p] {e} := by
      rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrFun hc 1
    simp [he] at this
  have hWtop : W = ⊤ := stable_eq_top p W hstab hWne
  rw [hWtop] at hcompl
  have hbot : Submodule.span ℚ_[p] {e} = ⊥ := disjoint_top.mp hcompl.disjoint
  have hemem : e ∈ Submodule.span ℚ_[p] {e} := Submodule.mem_span_singleton_self e
  rw [hbot, Submodule.mem_bot] at hemem
  have := congrFun hemem 0
  simp [he] at this

lemma main' :
    ∀ (p : ℕ) [Fact p.Prime],
      let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![0, (p : ℚ_[p]); 1, 0];
      let e : Fin 2 → ℚ_[p] := fun i => if i = 0 then 1 else 0;
      (∀ c : ℚ_[p], c ^ 2 ≠ (p : ℚ_[p])) ∧
      M.det = -(p : ℚ_[p]) ∧
      (∀ v : Fin 2 → ℚ_[p], v ≠ 0 → ∀ c : ℚ_[p], M.mulVec v ≠ c • v) ∧
      (∀ W : Submodule ℚ_[p] (Fin 2 → ℚ_[p]),
        (∀ w ∈ W, M.mulVec w ∈ W) → W ≠ ⊥ → W = ⊤) ∧
      (∀ W : Submodule ℚ_[p] (Fin 2 → ℚ_[p]),
        (∀ w ∈ W, M.mulVec w ∈ W) → ¬ IsCompl (Submodule.span ℚ_[p] {e}) W) := by
  intro p _
  refine ⟨not_sq p, ?_, no_eigenvector p, stable_eq_top p, no_opposite p⟩
  simp [Matrix.det_fin_two]

end OMA.W330689c2

theorem OMA.solution : type_of% @OMA.S_mo_330689_c2.main := by
  exact OMA.W330689c2.main'
