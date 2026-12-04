import OMAStatements.S_mo_468328
import Mathlib

namespace W267_468328

open Module

theorem create_coe {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (U : Submodule 𝕜 V) : ∀ {n : ℕ} (B' : Fin n → End 𝕜 U) (B : Fin n → End 𝕜 V)
    (_ : ∀ i x, (B' i x : V) = B i x) (s : Fin n → Bool) (x : U),
    ((OMA.S_mo_468328.create B' s x : U) : V) = OMA.S_mo_468328.create B s (x : V)
  | 0, _, _, _, _, _ => rfl
  | n + 1, B', B, h, s, x => by
    have ih := create_coe U (fun i : Fin n => B' i.succ) (fun i : Fin n => B i.succ)
      (fun i x => h i.succ x) (fun i : Fin n => s i.succ) x
    simp only [OMA.S_mo_468328.create]
    cases s 0
    · simpa using ih
    · simp [h, ih]

theorem gen (𝕜 : Type*) [Field 𝕜] : ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (A B : Fin n → End 𝕜 V),
    (∀ i j, A i * A j + A j * A i = 0) → (∀ i, A i * A i = 0) →
    (∀ i j, A i * B j + B j * A i = if i = j then 1 else 0) →
    ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
      (∀ i j, A i (vacuum j) = 0) ∧
      ∀ j s, b (j, s) = OMA.S_mo_468328.create B s (vacuum j) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ A B _ _ _
    let e : Fin (finrank 𝕜 V) × (Fin 0 → Bool) ≃ Fin (finrank 𝕜 V) := Equiv.prodUnique _ _
    refine ⟨finrank 𝕜 V, Module.finBasis 𝕜 V, (Module.finBasis 𝕜 V).reindex e.symm,
      fun i => i.elim0, fun j s => ?_⟩
    simp [Basis.reindex_apply, e, OMA.S_mo_468328.create]
  | succ n ih =>
    intro V _ _ _ A B hAA hsq hAB
    let U : Submodule 𝕜 V := LinearMap.ker (A 0)
    have hA : ∀ i : Fin n, ∀ x ∈ U, A i.succ x ∈ U := by
      intro i x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (hAA 0 i.succ) x
      simp only [LinearMap.add_apply, Module.End.mul_apply, hx, map_zero, add_zero,
        LinearMap.zero_apply] at this
      exact this
    have hB : ∀ i : Fin n, ∀ x ∈ U, B i.succ x ∈ U := by
      intro i x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have := LinearMap.congr_fun (hAB 0 i.succ) x
      simp only [LinearMap.add_apply, Module.End.mul_apply, hx, map_zero, add_zero,
        (Fin.succ_ne_zero i).symm, if_false, LinearMap.zero_apply] at this
      exact this
    let A' : Fin n → End 𝕜 U := fun i => (A i.succ).restrict (hA i)
    let B' : Fin n → End 𝕜 U := fun i => (B i.succ).restrict (hB i)
    have hA'v : ∀ i x, (A' i x : V) = A i.succ x := fun i x => rfl
    have hB'v : ∀ i x, (B' i x : V) = B i.succ x := fun i x => rfl
    obtain ⟨m, vac', b', hvac', hb'⟩ := ih U A' B'
      (fun i j => by
        ext x
        have := LinearMap.congr_fun (hAA i.succ j.succ) x
        simpa [hA'v] using this)
      (fun i => by
        ext x
        have := LinearMap.congr_fun (hsq i.succ) x
        simpa [hA'v] using this)
      (fun i j => by
        ext x
        have := LinearMap.congr_fun (hAB i.succ j.succ) x
        by_cases hij : i = j
        · subst hij; simpa [hA'v, hB'v] using this
        · have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          simpa [hA'v, hB'v, hij, hij'] using this)
    let φ : (U × U) →ₗ[𝕜] V := LinearMap.coprod ((B 0).comp U.subtype) U.subtype
    have hAB0 : ∀ x, A 0 (B 0 x) + B 0 (A 0 x) = x := by
      intro x
      have := LinearMap.congr_fun (hAB 0 0) x
      simpa using this
    have hAA0 : ∀ x, A 0 (A 0 x) = 0 := fun x => by
      have := LinearMap.congr_fun (hsq 0) x
      simpa using this
    have hφ : Function.Bijective φ := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨x, y⟩ hxy
        have hxy' : B 0 (x : V) + (y : V) = 0 := by simpa [φ] using hxy
        have hx : A 0 (x : V) = 0 := x.2
        have hy : A 0 (y : V) = 0 := y.2
        have h1 := congrArg (A 0) hxy'
        rw [map_add, hy, add_zero, map_zero] at h1
        have h2 := hAB0 x
        rw [h1, hx, map_zero, add_zero] at h2
        have hx0 : x = 0 := Subtype.ext h2.symm
        subst hx0
        have hy0 : y = 0 := Subtype.ext (by simpa using hxy')
        simp [hy0]
      · intro v
        refine ⟨(⟨A 0 v, hAA0 v⟩, ⟨A 0 (B 0 v), hAA0 _⟩), ?_⟩
        simp only [φ, LinearMap.coprod_apply, LinearMap.coe_comp, Function.comp_apply,
          Submodule.coe_subtype]
        rw [add_comm]; exact hAB0 v
    let E : (Fin m × (Fin n → Bool)) ⊕ (Fin m × (Fin n → Bool)) ≃ Fin m × (Fin (n + 1) → Bool) :=
      { toFun := Sum.elim (fun q => (q.1, Fin.cons true q.2)) (fun q => (q.1, Fin.cons false q.2))
        invFun := fun p => if p.2 0 then Sum.inl (p.1, Fin.tail p.2) else Sum.inr (p.1, Fin.tail p.2)
        left_inv := by
          rintro (⟨j, t⟩ | ⟨j, t⟩) <;> simp
        right_inv := by
          rintro ⟨j, s⟩
          have hs : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
          cases h : s 0 <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;>
            simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [← h, hs] }
    refine ⟨m, fun j => (vac' j : V), ((b'.prod b').reindex E).map (LinearEquiv.ofBijective φ hφ),
      fun i j => ?_, fun j s => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact (vac' j).2
      · have := congrArg Subtype.val (hvac' i j)
        simpa [hA'v] using this
    · rw [Basis.map_apply, Basis.reindex_apply]
      have hE : E.symm (j, s) =
          if s 0 then Sum.inl (j, Fin.tail s) else Sum.inr (j, Fin.tail s) := rfl
      rw [hE]
      simp only [OMA.S_mo_468328.create]
      have hc := create_coe U B' (fun i => B i.succ) hB'v (Fin.tail s) (vac' j)
      have hb := hb' j (Fin.tail s)
      cases h : s 0
      · simp only [Bool.false_eq_true, if_false, Basis.prod_apply, Sum.elim_inr,
          LinearEquiv.ofBijective_apply, φ, LinearMap.coprod_apply]
        simp [hb, hc]; rfl
      · simp only [if_true, Basis.prod_apply, Sum.elim_inl,
          LinearEquiv.ofBijective_apply, φ, LinearMap.coprod_apply]
        simp [hb, hc]; rfl

end W267_468328

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A hAA _ hAB
  refine W267_468328.gen 𝕜 n V A (fun i => (A i).adjoint) hAA (fun i => ?_) hAB
  ext x
  have := LinearMap.congr_fun (hAA i i) x
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at this ⊢
  have h2 : (2 : 𝕜) • A i (A i x) = 0 := by rw [two_smul]; exact this
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
