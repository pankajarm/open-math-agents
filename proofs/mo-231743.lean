import OMAStatements.S_mo_231743
import Mathlib
-- Credit: @pankajarm

namespace X215w2E

theorem single_act {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : G → (V →ₗ[k] V)) {m : ℕ} (g : Fin m → G) (j : Fin m) (v : V)
    (hj : ∀ l, l = j → ρ (g l) v = v) :
    (fun l => ρ (g l) ((Pi.single j v : Fin m → V) l)) = Pi.single j v := by
  funext l
  by_cases h : l = j
  · subst h; simp only [Pi.single_eq_same]; exact hj l rfl
  · rw [Pi.single_eq_of_ne h, map_zero]

theorem single_act' {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : G → (V →ₗ[k] V)) {m : ℕ} (h : G) (j : Fin m) (v : V) :
    (fun l => ρ ((fun _ => h) l) ((Pi.single j v : Fin m → V) l)) = Pi.single j (ρ h v) := by
  funext l
  by_cases hl : l = j
  · subst hl; simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]

theorem offdiag {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : G → (V →ₗ[k] V)) (h1 : ∀ v : V, ρ 1 v = v)
    (hfix : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0) {m : ℕ}
    (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
          T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (i j : Fin m) (hij : i ≠ j) (v : V) : T (Pi.single j v) i = 0 := by
  classical
  apply hfix
  intro h
  have := hG (Function.update 1 i h) (Pi.single j v) i
  rw [single_act ρ _ j v (fun l hl => by
    subst hl
    rw [Function.update_of_ne (Ne.symm hij)]
    exact h1 v)] at this
  rw [Function.update_self] at this
  exact this.symm

theorem diag_comm {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V] [Group G]
    (ρ : G → (V →ₗ[k] V)) {m : ℕ}
    (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hG : ∀ (g : Fin m → G) (x : Fin m → V) (i : Fin m),
          T (fun j => ρ (g j) (x j)) i = ρ (g i) (T x i))
    (i : Fin m) (h : G) :
    ((LinearMap.proj i).comp (T.comp (LinearMap.single k (fun _ => V) i))).comp (ρ h) =
      (ρ h).comp ((LinearMap.proj i).comp (T.comp (LinearMap.single k (fun _ => V) i))) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.coe_proj,
    Function.eval]
  have := hG (fun _ => h) (Pi.single i v) i
  rw [single_act' ρ h i v] at this
  exact this

theorem swap_single {V : Type} [AddCommGroup V] {m : ℕ} (i j : Fin m) (v : V) (l : Fin m) :
    (Pi.single j v : Fin m → V) (Equiv.swap i j l) = (Pi.single i v : Fin m → V) l := by
  classical
  by_cases hl : l = i
  · subst hl; rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hl]
    by_cases hlj : l = j
    · subst hlj; rw [Equiv.swap_apply_right, Pi.single_eq_of_ne (Ne.symm hl)]
    · rw [Equiv.swap_apply_of_ne_of_ne hl hlj, Pi.single_eq_of_ne hlj]

theorem diag_eq {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] {m : ℕ}
    (T : (Fin m → V) →ₗ[k] (Fin m → V))
    (hP : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → V) (i : Fin m),
          T (fun j => x (σ j)) i = T x (σ i))
    (i j : Fin m) (v : V) : T (Pi.single i v) i = T (Pi.single j v) j := by
  have := hP (Equiv.swap i j) (Pi.single j v) i
  rw [Equiv.swap_apply_left] at this
  rw [← this]
  have e : (fun l => (Pi.single j v : Fin m → V) (Equiv.swap i j l)) = Pi.single i v := by
    funext l
    exact swap_single i j v l
  rw [e]

end X215w2E

open X215w2E in
theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ h1 hS hfix m T hG hP
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    funext i
    exact i.elim0
  · let i0 : Fin m := ⟨0, hm⟩
    obtain ⟨c, hc⟩ := hS _ (diag_comm ρ T hG i0)
    refine ⟨c, ?_⟩
    have hd : ∀ i (v : V), T (Pi.single i v) i = c • v := by
      intro i v
      rw [diag_eq T hP i i0 v]
      have := LinearMap.congr_fun hc v
      simpa using this
    apply LinearMap.ext
    intro x
    funext i
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hd]; simp
    · intro j _ hji
      exact offdiag ρ h1 hfix T hG i j (Ne.symm hji) (x j)
    · intro h; exact absurd (Finset.mem_univ i) h
