import OMAStatements.S_mo_482400
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_482400.main := by
  intro V _ _ _ _ c hc_inv W W' hcompl hsw hsw' π hπW hπW' V_R
  have dec : ∀ v : V, ∃ w ∈ W, ∃ w' ∈ W', v = w + w' := by
    intro v
    have hv : v ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
    exact ⟨y, hy, z, hz, hyz.symm⟩
  have dis : ∀ x : V, x ∈ W → x ∈ W' → x = 0 := fun x hx hx' =>
    Submodule.disjoint_def.mp hcompl.disjoint x hx hx'
  have memR : ∀ v : V, v ∈ V_R ↔ c v = v := fun v => Iff.rfl
  have inv_mem : ∀ w' : W', w'.1 + c w'.1 ∈ V_R := by
    intro w'
    rw [memR, map_add, hc_inv, add_comm]
  have real_eq : ∀ v : V_R, (π v.1).1 + c (π v.1).1 = v.1 := by
    intro v
    obtain ⟨w, hw, w', hw', hv⟩ := dec v.1
    have hcv : c v.1 = v.1 := v.2
    have hp : π v.1 = ⟨w', hw'⟩ := by
      rw [hv, map_add, hπW w hw, zero_add]
      exact hπW' ⟨w', hw'⟩
    rw [hp]
    show w' + c w' = v.1
    rw [hv, map_add] at hcv
    have h1 : c w' - w ∈ W := W.sub_mem (hsw' w' hw') hw
    have h2 : c w' - w ∈ W' := by
      have : c w' - w = w' - c w := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (c w') (c w), add_comm w' w]
        exact hcv
      rw [this]; exact W'.sub_mem hw' (hsw w hw)
    have h3 := dis _ h1 h2
    rw [sub_eq_zero] at h3
    rw [hv, h3, add_comm]
  let e : V_R ≃ₗ[ℝ] W' :=
    { toFun := fun v => π v.1
      invFun := fun w' => ⟨w'.1 + c w'.1, inv_mem w'⟩
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp
      left_inv := fun v => by
        apply Subtype.ext
        exact real_eq v
      right_inv := fun w' => by
        show π (w'.1 + c w'.1) = w'
        rw [map_add, hπW _ (hsw' w'.1 w'.2), add_zero]
        exact hπW' w' }
  refine ⟨e, fun v => rfl, fun w' => rfl, ?_, ?_⟩
  · intro Λ
    exact ⟨Submodule.Quotient.equiv Λ _ (e.restrictScalars ℤ) rfl⟩
  · intro v
    obtain ⟨w, hw, w', hw', hv⟩ := dec v
    refine ⟨(⟨w' + c w', inv_mem ⟨w', hw'⟩⟩, ⟨w - c w', W.sub_mem hw (hsw' w' hw')⟩), ?_, ?_⟩
    · show v = (w' + c w') + (w - c w')
      rw [hv]; abel
    · rintro ⟨a, b⟩ hab
      have hab' : v = a.1 + b.1 := hab
      have hdiff : a.1 - (w' + c w') ∈ W := by
        have : a.1 - (w' + c w') = (w - c w') - b.1 := by
          rw [hv] at hab'
          rw [sub_eq_sub_iff_add_eq_add]
          calc a.1 + b.1 = w + w' := hab'.symm
            _ = w - c w' + (w' + c w') := by abel
        rw [this]; exact W.sub_mem (W.sub_mem hw (hsw' w' hw')) b.2
      have hdR : c (a.1 - (w' + c w')) = a.1 - (w' + c w') := by
        rw [map_sub]
        have ha : c a.1 = a.1 := a.2
        rw [ha, (memR _).mp (inv_mem ⟨w', hw'⟩)]
      have h0 : a.1 - (w' + c w') = 0 := by
        apply dis _ hdiff
        rw [← hdR]; exact hsw _ hdiff
      have ha : a.1 = w' + c w' := sub_eq_zero.mp h0
      have hb : b.1 = w - c w' := by
        rw [hv, ha] at hab'
        have : b.1 = w + w' - (w' + c w') := by rw [hab']; abel
        rw [this]; abel
      ext
      · exact ha
      · exact hb
