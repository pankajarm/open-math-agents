import OMAStatements.S_mo_509544
import Mathlib
-- Credit: @pankajarm
open scoped ContDiff

namespace OMA.X279w2b

open OMA.S_mo_509544

/-- the projection setting coordinate `i` to zero -/
noncomputable def proj (n : ℕ) (i : Fin n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun j => if j = i then 0 else ContinuousLinearMap.proj j)

theorem proj_apply (n : ℕ) (i : Fin n) (y : Fin n → ℝ) (j : Fin n) :
    proj n i y j = if j = i then 0 else y j := by
  simp only [proj, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

theorem proj_face {n : ℕ} {i k : Fin n} {y : Fin n → ℝ} (hy : y ∈ face n k) :
    proj n i y ∈ face n i ∧ proj n i y ∈ face n k := by
  obtain ⟨h0, hk⟩ := hy
  have hnn : ∀ j, 0 ≤ proj n i y j := by
    intro j; rw [proj_apply]; split_ifs
    · exact le_refl _
    · exact h0 j
  refine ⟨⟨hnn, by rw [proj_apply]; simp⟩, ⟨hnn, ?_⟩⟩
  rw [proj_apply]; split_ifs
  · rfl
  · exact hk

theorem proj_fix {n : ℕ} {i : Fin n} {y : Fin n → ℝ} (hy : y i = 0) :
    proj n i y = y := by
  funext j; rw [proj_apply]; split_ifs with h
  · subst h; exact hy.symm
  · rfl

theorem glue (n : ℕ) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (f : (U ∩ boundary n : Set (Fin n → ℝ)) → ℝ)
    (hf : ∀ i : Fin n, LocallyExtendsSmoothly f (face n i))
    (x : (U ∩ boundary n : Set (Fin n → ℝ))) (S : Finset (Fin n)) :
    ∃ (W : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
      IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ F W ∧
        ∀ y : (U ∩ boundary n : Set (Fin n → ℝ)), y.val ∈ W →
          (∃ k ∈ S, y.val ∈ face n k) → F y.val = f y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨U, fun _ => 0, hU, x.2.1, subset_rfl, contDiffOn_const, ?_⟩
    rintro y - ⟨k, hk, -⟩
    simp at hk
  | insert i S hiS ih =>
    obtain ⟨W, F, hWo, hxW, hWU, hF, hFa⟩ := ih
    obtain ⟨j0, hj0⟩ := x.2.2
    have hxnn : ∀ j, 0 ≤ x.val j := hj0.1
    by_cases hxi : x.val i = 0
    · obtain ⟨V, G, hVo, hxV, hG, hGa⟩ := hf i x ⟨hxnn, hxi⟩
      set P := proj n i
      have hPc : Continuous P := P.continuous
      refine ⟨(W ∩ V) ∩ P ⁻¹' (W ∩ V), fun z => F z + G (P z) - F (P z),
        (hWo.inter hVo).inter ((hWo.inter hVo).preimage hPc), ?_, ?_, ?_, ?_⟩
      · refine ⟨⟨hxW, hxV⟩, ?_⟩
        show P x.val ∈ W ∩ V
        rw [proj_fix hxi]; exact ⟨hxW, hxV⟩
      · intro z hz; exact hWU hz.1.1
      · have hPd : ContDiff ℝ ∞ P := P.contDiff
        refine ((hF.mono fun z hz => hz.1.1).add ?_).sub ?_
        · exact hG.comp hPd.contDiffOn (fun z hz => hz.2.2)
        · exact hF.comp hPd.contDiffOn (fun z hz => hz.2.1)
      · rintro y hy ⟨k, hk, hyk⟩
        have hPyU : P y.val ∈ U := hWU hy.2.1
        obtain ⟨hPi, hPk⟩ := proj_face (i := i) hyk
        let py : (U ∩ boundary n : Set (Fin n → ℝ)) := ⟨P y.val, hPyU, ⟨i, hPi⟩⟩
        have hG1 : G (P y.val) = f py := hGa py hy.2.2 hPi
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · have : P y.val = y.val := proj_fix hyk.2
          have hGy : G y.val = f y := hGa y hy.1.2 hyk
          simp only [this, hGy]
          ring
        · have hF1 : F y.val = f y := hFa y hy.1.1 ⟨k, hkS, hyk⟩
          have hF2 : F (P y.val) = f py := hFa py hy.2.1 ⟨k, hkS, hPk⟩
          simp only [hF1, hF2, hG1]
          ring
    · refine ⟨W ∩ {z | z i ≠ 0}, F, hWo.inter (isOpen_ne_fun (continuous_apply i)
        continuous_const), ⟨hxW, hxi⟩, fun z hz => hWU hz.1, hF.mono fun z hz => hz.1, ?_⟩
      rintro y hy ⟨k, hk, hyk⟩
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact absurd hyk.2 hy.2
      · exact hFa y hy.1 ⟨k, hkS, hyk⟩

theorem equiv (n : ℕ) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (f : (U ∩ boundary n : Set (Fin n → ℝ)) → ℝ) :
    (∀ i : Fin n, LocallyExtendsSmoothly f (face n i)) ↔
      LocallyExtendsSmoothly f Set.univ := by
  constructor
  · intro hf x _
    obtain ⟨W, F, hWo, hxW, -, hF, hFa⟩ := glue n U hU f hf x Finset.univ
    refine ⟨W, F, hWo, hxW, hF, fun y hy _ => hFa y hy ?_⟩
    obtain ⟨k, hk⟩ := y.2.2
    exact ⟨k, Finset.mem_univ _, hk⟩
  · intro h i x _
    obtain ⟨V, g, hVo, hxV, hg, hga⟩ := h x (Set.mem_univ _)
    exact ⟨V, g, hVo, hxV, hg, fun y hy _ => hga y hy (Set.mem_univ _)⟩

end OMA.X279w2b

theorem OMA.solution : type_of% @OMA.S_mo_509544.main :=
  fun n U hU f => OMA.X279w2b.equiv n U hU f
