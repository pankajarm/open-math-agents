import OMAStatements.S_mo_167807_c2
import Mathlib

namespace P5_167807

open OMA.S_mo_167807_c2

theorem final : ∀ (B : Type) [TopologicalSpace B] [ConnectedSpace B] (n : B → ℕ)
      (m : ∀ b, Fin (n b) → ℕ), (∀ b, 0 < n b) → (∀ b i, 0 < m b i) → {b | n b ≠ 1}.Finite →
      Module.finrank ℝ (sections B n m) = 1 + ∑ᶠ b, (n b - 1) ∧
      ∀ s ∈ sections B n m, s ≠ 0 →
        (Submodule.span ℝ {s} = sections B n m ↔ ∀ b, n b = 1) := by
  intro B _ _ n m hn hm hfin
  classical
  let b0 : B := Classical.arbitrary B
  let z : ∀ b, Fin (n b) := fun b => ⟨0, hn b⟩
  let S := hfin.toFinset
  have hS : ∀ b, b ∉ S → n b = 1 := fun b hb => by
    by_contra h; exact hb (hfin.mem_toFinset.2 h)
  have hm' : ∀ b i, (m b i : ℝ) ≠ 0 := fun b i => by have := hm b i; positivity
  let I := Σ b : S, {i : Fin (n b) // i ≠ z b}
  let deg : (∀ b, Fin (n b) → ℝ) → B → ℝ := fun x b => ∑ i, (m b i : ℝ) * x b i
  have split : ∀ (x : ∀ b, Fin (n b) → ℝ) b, deg x b = (m b (z b) : ℝ) * x b (z b) +
      ∑ i : {i : Fin (n b) // i ≠ z b}, (m b i : ℝ) * x b i := fun x b => by
    exact Fintype.sum_eq_add_sum_subtype_ne (fun i => (m b i : ℝ) * x b i) (z b)
  let T : sections B n m →ₗ[ℝ] ℝ × (I → ℝ) :=
    { toFun := fun x => (deg x.1 b0, fun q => x.1 q.1 q.2)
      map_add' := fun x y => by
        ext <;> simp [deg, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext
        · simp only [deg, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Prod.smul_fst, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp }
  have Tinj : Function.Injective T := by
    intro x y h
    have h1 : deg x.1 b0 = deg y.1 b0 := congrArg Prod.fst h
    have h2 : ∀ q : I, x.1 q.1 q.2 = y.1 q.1 q.2 := fun q => congrFun (congrArg Prod.snd h) q
    have h3 : ∀ b i, i ≠ z b → x.1 b i = y.1 b i := fun b i hi => by
      by_cases hb : b ∈ S
      · exact h2 ⟨⟨b, hb⟩, ⟨i, hi⟩⟩
      · exact absurd (Fin.ext (by have := hS b hb; have := i.2; simp only [z]; omega)) hi
    have h4 : ∀ b, deg x.1 b = deg y.1 b := fun b => by
      have e1 : deg x.1 b = deg x.1 b0 := x.2.apply_eq_of_preconnectedSpace b b0
      have e2 : deg y.1 b = deg y.1 b0 := y.2.apply_eq_of_preconnectedSpace b b0
      rw [e1, e2, h1]
    apply Subtype.ext
    funext b i
    by_cases hi : i = z b
    · have := h4 b
      rw [split, split, Finset.sum_congr rfl (fun (j : {i : Fin (n b) // i ≠ z b}) _ => by
        rw [h3 b j j.2])] at this
      rw [hi]
      exact mul_left_cancel₀ (hm' b _) (add_right_cancel this)
    · exact h3 b i hi
  have Tsurj : Function.Surjective T := by
    rintro ⟨c, f⟩
    let g : ∀ b, {i : Fin (n b) // i ≠ z b} → ℝ := fun b i =>
      if hb : b ∈ S then f ⟨⟨b, hb⟩, i⟩ else 0
    let x : ∀ b, Fin (n b) → ℝ := fun b i =>
      if hi : i ≠ z b then g b ⟨i, hi⟩ else (c - ∑ j : {i : Fin (n b) // i ≠ z b}, (m b j : ℝ) * g b j) / m b (z b)
    have hx : ∀ b, deg x b = c := fun b => by
      rw [split]
      have a1 : x b (z b) = (c - ∑ j : {i : Fin (n b) // i ≠ z b}, (m b j : ℝ) * g b j) / m b (z b) := by simp [x]
      have a2 : ∀ j : {i : Fin (n b) // i ≠ z b}, x b j = g b j := fun j => by
        simp only [x]; rw [dif_pos j.2]
      simp only [a1, a2]
      rw [mul_div_cancel₀ _ (hm' b _)]; ring
    refine ⟨⟨x, ?_⟩, ?_⟩
    · have : deg x = fun _ => c := funext hx
      change IsLocallyConstant (deg x)
      rw [this]; exact IsLocallyConstant.const c
    · refine Prod.ext (hx b0) (funext fun q => ?_)
      change x q.1 q.2 = f q
      simp only [x]; rw [dif_pos q.2.2]
      simp only [g]; rw [dif_pos q.1.2]
  let E := LinearEquiv.ofBijective T ⟨Tinj, Tsurj⟩
  have hsub : ∑ᶠ b, (n b - 1) = ∑ b ∈ S, (n b - 1) := finsum_eq_sum_of_support_subset _ (by
    intro b hb
    by_contra h
    exact hb (by simp [hS b h]))
  have dim : Module.finrank ℝ (sections B n m) = 1 + ∑ᶠ b, (n b - 1) := by
    rw [E.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      hsub, Fintype.card_sigma, ← Finset.sum_coe_sort S]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  refine ⟨dim, fun s hs hs0 => ?_⟩
  have fd : FiniteDimensional ℝ (sections B n m) := Module.Finite.equiv E.symm
  have hle : Submodule.span ℝ {s} ≤ sections B n m := (Submodule.span_singleton_le_iff_mem _ _).2 hs
  constructor
  · intro h b
    have h1 := finrank_span_singleton (K := ℝ) hs0
    rw [h, dim, hsub] at h1
    by_contra hb
    have hbS : b ∈ S := hfin.mem_toFinset.2 hb
    have h2 : ∑ b ∈ S, (n b - 1) = 0 := by omega
    have := Finset.sum_eq_zero_iff.1 h2 b hbS
    have := hn b
    omega
  · intro h
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_singleton hs0, dim]
    simp [h]

end P5_167807

theorem OMA.solution : type_of% @OMA.S_mo_167807_c2.main := P5_167807.final
