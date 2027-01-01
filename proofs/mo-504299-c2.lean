import OMAStatements.S_mo_504299_c2
import Mathlib

open OMA.S_mo_504299_c2

namespace NielsenIrr

theorem closure_eq {G : Type} [Group G] {k : ℕ} (g : Fin k → G) (i j : Fin k) (hij : i ≠ j)
    (S : Set (Fin k)) (hS : i ∈ S → j ∈ S) :
    Subgroup.closure (nielsen g i j '' S) = Subgroup.closure (g '' S) := by
  have hj : nielsen g i j j = g j := Function.update_of_ne hij.symm _ _
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨m, hm, rfl⟩
    by_cases hmi : m = i
    · subst hmi
      simp only [nielsen, Function.update_self]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨m, hm, rfl⟩)
        (Subgroup.subset_closure ⟨j, hS hm, rfl⟩)
    · simp only [nielsen, Function.update_of_ne hmi]
      exact Subgroup.subset_closure ⟨m, hm, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨m, hm, rfl⟩
    by_cases hmi : m = i
    · subst hmi
      have : g m = nielsen g m j m * (nielsen g m j j)⁻¹ := by
        simp [nielsen, Function.update_of_ne hij.symm]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨m, hm, rfl⟩)
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨j, hS hm, rfl⟩))
    · have : g m = nielsen g i j m := by simp [nielsen, Function.update_of_ne hmi]
      rw [this]
      exact Subgroup.subset_closure ⟨m, hm, rfl⟩

theorem comm_of_top {G : Type} [Group G] (x : G) (S : Set G) (hS : S ⊆ {x})
    (h : Subgroup.closure S = ⊤) (a b : G) : a * b = b * a := by
  have h2 : Subgroup.closure ({x} : Set G) = ⊤ :=
    top_le_iff.mp (h ▸ Subgroup.closure_mono hS)
  have ha : a ∈ Subgroup.closure ({x} : Set G) := h2 ▸ Subgroup.mem_top a
  have hb : b ∈ Subgroup.closure ({x} : Set G) := h2 ▸ Subgroup.mem_top b
  obtain ⟨m, rfl⟩ := Subgroup.mem_closure_singleton.mp ha
  obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp hb
  exact (Commute.zpow_zpow_self x m n).eq

theorem not_top_two (g : Fin 2 → Equiv.Perm (Fin 3)) (m : Fin 2) :
    Subgroup.closure (g '' {m}ᶜ) ≠ ⊤ := by
  intro h
  have hS : g '' {m}ᶜ ⊆ {g (1 - m)} := by
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha
    simp only [Set.mem_singleton_iff]
    congr 1
    fin_cases a <;> fin_cases m <;> simp_all
  have := comm_of_top _ _ hS h (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert this
  decide

end NielsenIrr

theorem OMA.solution : type_of% @OMA.S_mo_504299_c2.main := by
  refine ⟨?_, ?_⟩
  · intro G _ k g i j hij hg
    have htop : Subgroup.closure (Set.range (nielsen g i j)) = ⊤ := by
      rw [← Set.image_univ, NielsenIrr.closure_eq g i j hij Set.univ (fun _ => Set.mem_univ _),
        Set.image_univ]
      exact hg.1
    refine ⟨htop, ⟨fun h => h.2 j, fun h => ⟨htop, fun m => ?_⟩⟩⟩
    by_cases hm : m = j
    · subst hm; exact h
    · rw [NielsenIrr.closure_eq g i j hij {m}ᶜ (fun _ => by simpa using Ne.symm hm)]
      exact hg.2 m
  · have hgen : Subgroup.closure (Set.range ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro σ ⟨x, y, hxy, rfl⟩
      have h01 : Equiv.swap (0 : Fin 3) 1 ∈
          Subgroup.closure (Set.range ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) :=
        Subgroup.subset_closure ⟨0, rfl⟩
      have h12 : Equiv.swap (1 : Fin 3) 2 ∈
          Subgroup.closure (Set.range ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) :=
        Subgroup.subset_closure ⟨1, rfl⟩
      have h02 : Equiv.swap (0 : Fin 3) 2 ∈
          Subgroup.closure (Set.range ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) := by
        have e : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
          decide
        rw [e]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h12) h01
      simp only [SetLike.mem_coe]
      have hσ : Equiv.swap x y = Equiv.swap 0 1 ∨ Equiv.swap x y = Equiv.swap 1 2 ∨
          Equiv.swap x y = Equiv.swap 0 2 := by
        revert hxy; revert x y; decide
      rcases hσ with h | h | h <;> rw [h] <;> assumption
    have hirr : IrredundantGen ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] :=
      ⟨hgen, fun m => NielsenIrr.not_top_two _ m⟩
    refine ⟨hirr, ?_⟩
    have htop : Subgroup.closure (Set.range (nielsen ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] 0 1)) = ⊤ := by
      rw [← Set.image_univ, NielsenIrr.closure_eq _ 0 1 (by decide) Set.univ (fun _ => Set.mem_univ _),
        Set.image_univ]
      exact hgen
    exact ⟨htop, fun m => NielsenIrr.not_top_two _ m⟩
