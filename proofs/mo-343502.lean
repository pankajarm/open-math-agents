import OMAStatements.S_mo_343502
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_343502

namespace OMA.X267w3A

variable {Z D G : Type*} [CommGroup Z] [Group D] [Group G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma central_pi (P : Presentation Z D G) (z : Z) (g : G) :
    P.π (z, 1) * g = g * P.π (z, 1) := by
  obtain ⟨⟨z', d⟩, rfl⟩ := P.onto g
  rw [← map_mul, ← map_mul]
  congr 1
  ext <;> simp [mul_comm]

lemma pi_split (P : Presentation Z D G) (z : Z) (d : D) :
    P.π (z, d) = P.π (z, 1) * P.π (1, d) := by
  rw [← map_mul]; simp

lemma scalar_of_central [FiniteDimensional ℂ V] (ρ : G →* Module.End ℂ V)
    (hirr : IsIrrep ρ) (x : G) (hx : ∀ g, x * g = g * x) :
    ∃ c : ℂ, ∀ v, ρ x v = c • v := by
  have := hirr.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ x)
  refine ⟨c, ?_⟩
  have hinv : ∀ g : G, ∀ v ∈ (ρ x).eigenspace c, ρ g v ∈ (ρ x).eigenspace c := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have : ρ x (ρ g v) = ρ g (ρ x v) := by
      rw [← Module.End.mul_apply, ← map_mul, hx, map_mul, Module.End.mul_apply]
    rw [this, hv, map_smul]
  rcases hirr.2 _ hinv with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
  · intro v
    have : v ∈ (ρ x).eigenspace c := by rw [h]; trivial
    exact Module.End.mem_eigenspace_iff.mp this

lemma smul_cancel [Nontrivial V] {a b : ℂ} (h : ∀ v : V, a • v = b • v) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hv (h v)

theorem part1 [FiniteDimensional ℂ V] (P : Presentation Z D G) (ρ : G →* Module.End ℂ V)
    (hq : QuotientAction P ρ) (hirr : IsIrrep ρ) :
    ∃ χ σ, Compatible P χ σ ∧ Realizes P ρ χ σ := by
  have := hirr.1
  have hex : ∀ z : Z, ∃ c : ℂ, ∀ v, ρ (P.π (z, 1)) v = c • v := fun z =>
    scalar_of_central ρ hirr _ (central_pi P z)
  choose c hc using hex
  have hne : ∀ z, c z ≠ 0 := by
    intro z h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    have : ρ (P.π (z, 1) * P.π (z⁻¹, 1)) v = v := by
      rw [← map_mul]; simp [Prod.mk_one_one]
    rw [map_mul, Module.End.mul_apply, hc z, h0, zero_smul] at this
    exact this.symm
  let χ : Z →* ℂˣ := MonoidHom.mk' (fun z => Units.mk0 (c z) (hne z)) (by
    intro a b
    ext
    simp only [Units.val_mul, Units.val_mk0]
    apply smul_cancel (V := V)
    intro v
    rw [← hc, mul_smul, ← hc, ← hc, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    simp)
  have hχ : ∀ z, (χ z : ℂ) = c z := fun z => rfl
  let σ : D →* Module.End ℂ V := ρ.comp (P.π.comp (MonoidHom.inr Z D))
  have hσ : ∀ d, σ d = ρ (P.π (1, d)) := fun d => rfl
  have hreal : Realizes P ρ χ σ := by
    intro z d v
    rw [pi_split, map_mul, Module.End.mul_apply, hc, hχ, hσ]
  have hreal_one : ∀ z v, (χ z : ℂ) • v = ρ (P.π (z, 1)) v := by
    intro z v; rw [hreal]; simp
  refine ⟨χ, σ, ⟨?_, ?_, ⟨inferInstance, ?_⟩, ?_⟩, hreal⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ V, l v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp hcon)
    obtain ⟨n, a, b, h⟩ := hq v l
    have : (fun z => (χ z : ℂ)) = ∑ i, ((l v)⁻¹ * (b i).val 1) • (a i).val := by
      funext z
      have h1 := h z 1
      rw [← hreal_one] at h1
      rw [map_smul, smul_eq_mul] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (χ z : ℂ) = (χ z * l v) * (l v)⁻¹ by field_simp, h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (a i).2 _
  · intro v l
    obtain ⟨n, a, b, h⟩ := hq v l
    have : (fun d => l (σ d v)) = ∑ i, (a i).val 1 • (b i).val := by
      funext d
      rw [hσ, h]; simp [Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (b i).2 _
  · intro W hW
    apply hirr.2 W
    intro g v hv
    obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
    rw [hreal]
    exact W.smul_mem _ (hW d v hv)
  · intro z d h v
    rw [← hreal, h, map_one]; rfl


theorem part2 (P : Presentation Z D G) (χ : Z →* ℂˣ) (σ : D →* Module.End ℂ V)
    (hc : Compatible P χ σ) :
    ∃! ρ, QuotientAction P ρ ∧ IsIrrep ρ ∧ Realizes P ρ χ σ := by
  obtain ⟨hχ, hσ, hirr, hker⟩ := hc
  let f : Z × D →* Module.End ℂ V :=
    { toFun := fun p => (χ p.1 : ℂ) • σ p.2
      map_one' := by simp
      map_mul' := by
        intro p q
        ext v
        simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, Module.End.mul_apply,
          LinearMap.smul_apply, map_smul, mul_smul]
        rw [smul_comm] }
  have hf : P.π.ker ≤ f.ker := by
    intro p hp
    rw [MonoidHom.mem_ker] at hp ⊢
    ext v
    exact hker p.1 p.2 hp v
  let e := QuotientGroup.quotientKerEquivOfSurjective P.π P.onto
  let ρ : G →* Module.End ℂ V := (QuotientGroup.lift _ f hf).comp e.symm.toMonoidHom
  have he : ∀ p, e.symm (P.π p) = (p : (Z × D) ⧸ P.π.ker) := by
    intro p
    rw [MulEquiv.symm_apply_eq]
    rfl
  have hreal : Realizes P ρ χ σ := by
    intro z d v
    show QuotientGroup.lift _ f hf (e.symm (P.π (z, d))) v = _
    rw [he, QuotientGroup.lift_mk]
    rfl
  refine ⟨ρ, ⟨?_, ⟨hirr.1, ?_⟩, hreal⟩, ?_⟩
  · intro v l
    refine ⟨1, fun _ => ⟨fun z => (χ z : ℂ), hχ⟩, fun _ => ⟨fun d => l (σ d v), hσ v l⟩, ?_⟩
    intro z d
    rw [hreal, map_smul]
    simp
  · intro W hW
    apply hirr.2 W
    intro d v hv
    have := hW (P.π (1, d)) v hv
    rw [hreal] at this
    simpa using this
  · rintro ρ' ⟨-, -, h'⟩
    ext g v
    obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
    rw [h', hreal]

theorem part3 {U : Type*} [AddCommGroup U] [Module ℂ U] (P : Presentation Z D G)
    (ρ : G →* Module.End ℂ V) (τ : G →* Module.End ℂ U)
    (χ ψ : Z →* ℂˣ) (σ : D →* Module.End ℂ V) (δ : D →* Module.End ℂ U)
    (hirr : IsIrrep ρ) (h1 : Realizes P ρ χ σ) (h2 : Realizes P τ ψ δ)
    (e : V ≃ₗ[ℂ] U) : Intertwines ρ τ e ↔ χ = ψ ∧ Intertwines σ δ e := by
  have := hirr.1
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext z
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have := h (P.π (z, 1)) v
      rw [h1, h2] at this
      simp only [map_one, Module.End.one_apply, map_smul] at this
      exact smul_left_injective ℂ (e.map_ne_zero_iff.mpr hv) this
    · intro d v
      have := h (P.π (1, d)) v
      rw [h1, h2] at this
      simpa using this
  · rintro ⟨rfl, h⟩ g v
    obtain ⟨⟨z, d⟩, rfl⟩ := P.onto g
    rw [h1, h2, map_smul, h]

end OMA.X267w3A

theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  intro Z D G _ _ _ V _ _ P _
  exact ⟨fun ρ hq hirr => OMA.X267w3A.part1 P ρ hq hirr,
    fun χ σ hc => OMA.X267w3A.part2 P χ σ hc,
    fun ρ τ χ ψ σ δ hirr h1 h2 e => OMA.X267w3A.part3 P ρ τ χ ψ σ δ hirr h1 h2 e⟩
