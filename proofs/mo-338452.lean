import OMAStatements.S_mo_338452
import Mathlib

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace OMA_H_S

open OMA.S_mo_338452

universe u

theorem avg : Averaging.{u} := by
  intro H _ _ _ _ _ _ _ μ _ _ m ρ hρ
  have hcont : ∀ x y : Vec m, Continuous (fun g => star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ y)) := by
    intro x y
    exact Continuous.dotProduct (Continuous.star (hρ.matrix_mulVec continuous_const))
      (hρ.matrix_mulVec continuous_const)
  have hint : ∀ x y : Vec m, Integrable (fun g => star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ y)) μ :=
    fun x y => (hcont x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x y => ∫ g, star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ y) ∂μ, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only
    rw [← integral_conj]
    congr 1
    funext g
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro x y z c
    simp only
    rw [← integral_const_mul, ← integral_add ((hint x y).const_mul c) (hint x z)]
    congr 1
    funext g
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  · intro x hx
    simp only
    have h1 := integral_re (hint x x)
    simp only [RCLike.re_to_complex] at h1
    rw [← h1]
    have hpos : ∀ g, 0 < (star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x)).re := by
      intro g
      have hne : ρ g *ᵥ x ≠ 0 := by
        intro h
        apply hx
        have := congrArg (fun v => ρ g⁻¹ *ᵥ v) h
        simpa only [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec,
          Matrix.mulVec_zero] using this
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      rw [dotProduct, Complex.re_sum]
      have key : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
        intro z
        rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · rw [Pi.star_apply, key]; exact Complex.normSq_nonneg _
      · rw [Pi.star_apply, key]; exact Complex.normSq_pos.2 hi
    have hr : Integrable (fun g => (star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x)).re) μ := (hint x x).re
    rw [integral_pos_iff_support_of_nonneg (fun g => (hpos g).le) hr]
    have : Function.support (fun g => (star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ x)).re) = Set.univ :=
      Set.eq_univ_of_forall fun g => (hpos g).ne'
    rw [this, measure_univ]
    exact one_pos
  · intro h x y
    simp only
    rw [← integral_mul_right_eq_self (fun g => star (ρ g *ᵥ x) ⬝ᵥ (ρ g *ᵥ y)) h]
    congr 1
    funext g
    simp only [map_mul, Matrix.mulVec_mulVec]

theorem blocks : BlocksExist := by
  intro n d σ T
  let g : ∀ j, Block (d (σ j)) ≃ₐ[ℂ] Block (d j) := fun j =>
    (asEnd _).trans (((T j).conjAlgEquiv ℂ).trans (asEnd _).symm)
  let φ : Blocks d →ₐ[ℂ] Blocks d :=
    Pi.algHom ℂ _ (fun j => (g j).toAlgHom.comp (Pi.evalAlgHom ℂ (fun i => Block (d i)) (σ j)))
  have hφ : ∀ x j, φ x j = g j (x (σ j)) := fun _ _ => rfl
  have hinj : Function.Injective φ := by
    intro x y h
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (g j).injective (by rw [← hφ, ← hφ, h])
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).1 hinj
  refine ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x j => ?_⟩
  change asEnd (d j) (φ x j) = _
  rw [hφ]
  simp [g]

theorem auto {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (f : Blocks d ≃ₐ[ℂ] Blocks d) :
    ByBlocks d f := by
  classical
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hd i⟩⟩
  let e : Fin n → Blocks d := fun i => Pi.single i 1
  have hcen : ∀ i (y : Blocks d), e i * y = y * e i := by
    intro i y
    funext k
    by_cases h : k = i
    · subst h; simp [e]
    · simp [e, h]
  have h01 : ∀ i j, f (e i) j = 0 ∨ f (e i) j = 1 := by
    intro i j
    have hc : f (e i) j ∈ Set.center (Block (d j)) := by
      rw [Semigroup.mem_center_iff]
      intro m
      obtain ⟨y, hy⟩ := f.surjective (Pi.single j m)
      have := congrArg (fun z => f z j) (hcen i y)
      simp only [map_mul, Pi.mul_apply, hy, Pi.single_eq_same] at this
      exact this.symm
    rw [Matrix.center_eq_range] at hc
    obtain ⟨c, hc⟩ := hc
    have hid : f (e i) j * f (e i) j = f (e i) j := by
      rw [← Pi.mul_apply, ← map_mul]
      congr 2
      simp [e, ← Pi.single_mul]
    rw [← hc, ← map_mul] at hid
    have h2 : c * c = c := Matrix.scalar_inj.1 hid
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h2 with h | h
    · left; rw [← hc, h, map_zero]
    · right; rw [← hc, h, map_one]
  have hex : ∀ j, ∃ i, f (e i) j = 1 := by
    intro j
    by_contra h
    have h0 : ∀ i, f (e i) j = 0 := fun i => (h01 i j).resolve_right fun h1 => h ⟨i, h1⟩
    have hsum : ∑ i, e i = 1 := by
      simpa [e] using Finset.univ_sum_single (1 : Blocks d)
    have := congrArg (fun z => f z j) hsum
    simp only [map_sum, Finset.sum_apply, h0, Finset.sum_const_zero, map_one, Pi.one_apply] at this
    exact zero_ne_one this
  choose σ hσ using hex
  have hred : ∀ x j, f x j = f (Pi.single (σ j) (x (σ j))) j := by
    intro x j
    have h1 : e (σ j) * x = Pi.single (σ j) (x (σ j)) := by
      funext k
      by_cases h : k = σ j
      · subst h; simp [e]
      · simp [e, h]
    rw [← h1, map_mul, Pi.mul_apply, hσ, one_mul]
  let g : ∀ j, Block (d (σ j)) →ₐ[ℂ] Block (d j) := fun j =>
    AlgHom.ofLinearMap
      ((LinearMap.proj j).comp (f.toLinearMap.comp
        (LinearMap.single ℂ (fun i => Block (d i)) (σ j))))
      (hσ j)
      (fun a b => by
        change f (Pi.single (σ j) (a * b)) j = f (Pi.single (σ j) a) j * f (Pi.single (σ j) b) j
        rw [Pi.single_mul, map_mul, Pi.mul_apply])
  have hg : ∀ x j, f x j = g j (x (σ j)) := fun x j => hred x j
  have hginj : ∀ j, Function.Injective (g j) := fun j => (g j).toRingHom.injective
  have hgsurj : ∀ j, Function.Surjective (g j) := by
    intro j m
    obtain ⟨y, hy⟩ := f.surjective (Pi.single j m)
    exact ⟨y (σ j), by rw [← hg, hy, Pi.single_eq_same]⟩
  have hσinj : Function.Injective σ := by
    intro j j' h
    by_contra hne
    obtain ⟨x, hx⟩ := f.surjective (Pi.single j 1)
    have h1 : g j (x (σ j)) = 1 := by rw [← hg, hx, Pi.single_eq_same]
    have h2 : g j' (x (σ j')) = 0 := by
      rw [← hg, hx, Pi.single_eq_of_ne (Ne.symm hne)]
    have h3 : x (σ j') = 0 := hginj j' (by rw [h2, map_zero])
    have h4 : ∀ k, k = σ j' → x k = 0 := fun k hk => by subst hk; exact h3
    rw [h4 _ h, map_zero] at h1
    exact zero_ne_one h1
  let σ' : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj)
  let ge : ∀ j, Block (d (σ j)) ≃ₐ[ℂ] Block (d j) := fun j =>
    AlgEquiv.ofBijective (g j) ⟨hginj j, hgsurj j⟩
  have hdim : ∀ j, d (σ j) = d j := by
    intro j
    have := (ge j).toLinearEquiv.finrank_eq
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
    exact Nat.mul_self_inj.1 this
  have hT : ∀ j, ∃ T : Vec (d (σ j)) ≃ₗ[ℂ] Vec (d j),
      (asEnd _).symm.trans ((ge j).trans (asEnd _)) = T.conjAlgEquiv ℂ :=
    fun j => AlgEquiv.eq_linearEquivConjAlgEquiv _
  choose T hT using hT
  refine ⟨σ', T, hdim, fun x j => ?_⟩
  change _ = (T j).conjAlgEquiv ℂ (asEnd (d (σ j)) (x (σ j)))
  rw [← hT j, hg]
  simp [ge]
  rfl

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_338452.main := by
  refine ⟨OMA_H_S.avg, OMA_H_S.blocks, fun G _ _ => ?_⟩
  obtain ⟨n, d, hd, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  have hd' : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
  exact ⟨n, d, φ, hd', OMA_H_S.auto d hd'⟩
