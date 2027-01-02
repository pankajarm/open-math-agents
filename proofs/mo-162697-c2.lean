import OMAStatements.S_mo_162697_c2
open MeasureTheory LinearMap OMA.S_mo_162697_c2

theorem OMA.solution : type_of% @OMA.S_mo_162697_c2.main := by
  intro M _ _ _ _ _ μ _ V _ _ _ n r f R H _hr dim eq nonneg cont avg energy
  constructor
  · intro x
    constructor
    · apply LinearMap.ext
      intro v
      have hv := DFunLike.congr_fun (eq x) v.1
      apply Prod.ext
      · simpa [addLine] using hv
      · simp [addLine]
    intro v
    simpa [addLine] using nonneg x v.1
  intro a ha
  by_contra! h
  let s : M → ℝ := fun x => trace ℝ (V x) (R x)
  have hs : (Set.range s).Finite := by
    apply ((Set.finite_Iic (n+1)).image (fun k : ℕ => a * (k:ℝ))).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨W,Z,wa,wm,za,zm,e,he⟩ := h x
    let P := a⁻¹ • addLine (R x) 0
    have hP (v) : e (P v) = ((e v).1,0) := by
      simp [P, he, inv_smul_smul₀ ha.ne']
    have proj : IsIdempotentElem P := by
      change P * P = P
      apply LinearMap.ext
      intro v
      apply e.injective
      change e (P (P v)) = e (P v)
      simp [hP]
    refine ⟨Module.finrank ℝ (LinearMap.range P), ?_, ?_⟩
    · simpa [Module.finrank_prod, dim] using P.finrank_range_le
    · change a * (Module.finrank ℝ (LinearMap.range P) : ℝ) = s x
      rw [← proj.isProj_range.trace]
      simp [P, addLine, trace_prodMap', s, mul_inv_cancel_left₀ ha.ne']
  have hc := (isPreconnected_range (show Continuous s from cont)).isDiscrete_iff_subsingleton.mp
    hs.isDiscrete
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  have ht : (fun x => trace ℝ (V x) (H x)) = fun _ => r * (n:ℝ) - s p := by
    funext x
    have hx : s x = s p := hc ⟨x,rfl⟩ ⟨p,rfl⟩
    have ht := congrArg (trace ℝ (V x)) (eq x)
    rw [map_add, map_smul, trace_id, dim, smul_eq_mul] at ht
    rw [← hx]
    unfold s
    linarith
  rw [ht] at avg
  simp at avg
  have hz (x) : trace ℝ (V x) (H x) = 0 := (congrFun ht x).trans avg
  simp [hz] at energy
