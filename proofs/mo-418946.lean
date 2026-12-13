import OMAStatements.S_mo_418946
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_418946

theorem f_hasDeriv (t : ℝ) (ht : t < 1) : HasDerivAt f ((1 - t)⁻¹ ^ 2) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub 1
  have key : HasDerivAt (fun x : ℝ => x / (1 - x)) ((1 * (1 - t) - t * -1) / (1 - t) ^ 2) t :=
    (hasDerivAt_id' t).div hd h1
  have e : (1 * (1 - t) - t * -1) / (1 - t) ^ 2 = (1 - t)⁻¹ ^ 2 := by
    field_simp; ring
  rw [e] at key
  exact key

theorem g_hasDeriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt g ((1 + s)⁻¹ ^ 2) s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have hd : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
    simpa using (hasDerivAt_id' s).const_add 1
  have key : HasDerivAt (fun x : ℝ => x / (1 + x)) ((1 * (1 + s) - s * 1) / (1 + s) ^ 2) s :=
    (hasDerivAt_id' s).div hd h1
  have e : (1 * (1 + s) - s * 1) / (1 + s) ^ 2 = (1 + s)⁻¹ ^ 2 := by
    field_simp; ring
  rw [e] at key
  exact key

theorem tc_aux :
    Set.BijOn f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) ∧
    Set.InvOn g f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) ∧
    StrictMonoOn f (Set.Ico (0 : ℝ) 1) ∧
    (∀ t : ℝ, t < 1 → HasDerivAt f ((1 - t)⁻¹ ^ 2) t) ∧
    (∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, deriv g (f t) = (1 - t) ^ 2) := by
  have maps : Set.MapsTo f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) := by
    intro t ⟨h0, h1⟩
    simp only [Set.mem_Ici, f]
    exact div_nonneg h0 (by linarith)
  have mapsg : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
    intro s hs
    simp only [Set.mem_Ici] at hs
    simp only [Set.mem_Ico, g]
    constructor
    · exact div_nonneg hs (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have inv1 : Set.LeftInvOn g f (Set.Ico (0 : ℝ) 1) := by
    intro t ⟨h0, h1⟩
    have : (1 - t) ≠ 0 := by linarith
    simp only [f, g]
    field_simp
    ring
  have inv2 : Set.RightInvOn g f (Set.Ici (0 : ℝ)) := by
    intro s hs
    simp only [Set.mem_Ici] at hs
    have : (1 + s) ≠ 0 := by linarith
    simp only [f, g]
    field_simp
    ring
  have inv : Set.InvOn g f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) := ⟨inv1, inv2⟩
  refine ⟨inv.bijOn maps mapsg, inv, ?_, f_hasDeriv, g_hasDeriv, ?_⟩
  · intro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
    simp only [f]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hf : 0 ≤ f t := maps ⟨h0, h1⟩
    rw [(g_hasDeriv (f t) hf).deriv]
    have : (1 - t) ≠ 0 := by linarith
    have e : 1 + f t = (1 - t)⁻¹ := by
      simp only [f]; field_simp; ring
    rw [e, inv_inv]

end OMA.S_mo_418946

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := OMA.S_mo_418946.tc_aux
