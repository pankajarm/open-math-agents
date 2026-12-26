import OMAStatements.S_mo_351596
import Mathlib

namespace OMA_H_O
open OMA.S_mo_351596

variable {G E J : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma coeff_apply (π : G →* (E →L[ℂ] E)) (l : E →L[ℂ] ℂ) (x : E) (g : G) :
    coeff π l x g = l (π g x) := rfl

lemma coeff_right (π : G →* (E →L[ℂ] E)) (l : E →L[ℂ] ℂ) (x : E) (g k : G) :
    coeff π l (π k x) g = coeff π l x (g * k) := by
  simp [coeff_apply, map_mul]

lemma coeff_deriv (π : G →* (E →L[ℂ] E)) (l : E →L[ℂ] ℂ) (c : Multiplicative ℝ →* G)
    (x y : E) (h : HasDerivAt (fun t : ℝ => π (c (.ofAdd t)) x) y 0) (g : G) :
    coeff π l y g = deriv (fun t : ℝ => coeff π l x (g * c (.ofAdd t))) 0 := by
  have h2 := ((l.comp (π g)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have e : (fun t : ℝ => coeff π l x (g * c (.ofAdd t))) =
      ((l.comp (π g)).restrictScalars ℝ) ∘ (fun t : ℝ => π (c (.ofAdd t)) x) := by
    funext t
    simp [coeff_apply, map_mul]
  rw [e, h2.deriv]
  rfl

/-- An irreducible module containing `v ≠ 0` lies in the preimage of any stable space
containing the coefficient of `v`. -/
lemma sub_of_stable (π : G →* (E →L[ℂ] E)) (K : Subgroup G)
    (γ : J → Multiplicative ℝ →* G) (D : J → E → E) (V : Submodule ℂ E)
    (hd : ∀ x ∈ V, ∀ j, HasDerivAt (fun t : ℝ => π (γ j (.ofAdd t)) x) (D j x) 0)
    (hinv : invariant π K D V) (l : E →L[ℂ] ℂ)
    (W : Submodule ℂ (G → ℂ)) (hW : stable K γ W) :
    invariant π K D (V ⊓ W.comap (coeff π l)) := by
  refine ⟨fun x hx k hk => ⟨hinv.1 x hx.1 k hk, ?_⟩, fun x hx j => ⟨hinv.2 x hx.1 j, ?_⟩⟩
  · have := hW.1 _ hx.2 k hk
    change coeff π l (π k x) ∈ W
    convert this using 1
    funext g
    exact coeff_right π l x g k
  · have := hW.2 _ hx.2 j
    change coeff π l (D j x) ∈ W
    convert this using 1
    funext g
    exact coeff_deriv π l (γ j) x _ (hd x hx.1 j) g

lemma stable_bot (K : Subgroup G) (γ : J → Multiplicative ℝ →* G) :
    stable K γ (⊥ : Submodule ℂ (G → ℂ)) := by
  constructor
  · intro f hf k _
    rw [Submodule.mem_bot] at hf ⊢
    subst hf; rfl
  · intro f hf j
    rw [Submodule.mem_bot] at hf ⊢
    subst hf
    funext g
    simp

end OMA_H_O

open OMA.S_mo_351596 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_351596.main := by
  intro G E J _ _ _ π K γ D V hfin hd hinv hirr v l hv hl hn C
  have hvV : v ∈ V := by
    rw [hfin]
    have : (Set.range fun k : K => π k v) = {v} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact hv k k.2
      · rintro rfl
        exact ⟨1, by simp⟩
    rw [this]
    infer_instance
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hn
  have hC1 : C v 1 = 1 := by simp [C, coeff_apply, hn]
  refine ⟨?_, ?_, ?_, ⟨⟨v, hvV, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro g k k' hk hk'
    simp only [C, coeff_apply, map_mul, ContinuousLinearMap.mul_apply]
    rw [hl k hk, hv k' hk']
  · have hU := hirr _ inf_le_left (sub_of_stable π K γ D V hd hinv l ⊥ (stable_bot K γ))
    have hbot : V ⊓ (⊥ : Submodule ℂ (G → ℂ)).comap (coeff π l) = ⊥ := by
      refine hU.resolve_right fun h => ?_
      have h1 : v ∈ V ⊓ (⊥ : Submodule ℂ (G → ℂ)).comap (coeff π l) := by
        rw [h]; exact hvV
      have h2 : C v = 0 := h1.2
      rw [h2] at hC1
      simp at hC1
    intro x hx y hy hxy
    have : x - y ∈ V ⊓ (⊥ : Submodule ℂ (G → ℂ)).comap (coeff π l) := by
      refine ⟨V.sub_mem hx hy, ?_⟩
      change coeff π l (x - y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    rw [hbot, Submodule.mem_bot] at this
    exact sub_eq_zero.mp this
  · intro x hx
    exact ⟨fun k _ g => coeff_right π l x g k,
      fun j g => coeff_deriv π l (γ j) x _ (hd x hx j) g⟩
  · rintro _ ⟨x, hx, rfl⟩ k hk
    exact ⟨π k x, hinv.1 x hx k hk, funext fun g => coeff_right π l x g k⟩
  · rintro _ ⟨x, hx, rfl⟩ j
    exact ⟨D j x, hinv.2 x hx j,
      funext fun g => coeff_deriv π l (γ j) x _ (hd x hx j) g⟩
  · rintro W ⟨hvW, hW⟩
    have hU := hirr _ inf_le_left (sub_of_stable π K γ D V hd hinv l W hW)
    have hVe : V ⊓ W.comap (coeff π l) = V := by
      refine hU.resolve_left fun h => hv0 ?_
      have h1 : v ∈ V ⊓ W.comap (coeff π l) := ⟨hvV, hvW⟩
      rwa [h, Submodule.mem_bot] at h1
    rintro _ ⟨x, hx, rfl⟩
    have h1 : x ∈ V ⊓ W.comap (coeff π l) := by
      rw [hVe]; exact hx
    exact h1.2
