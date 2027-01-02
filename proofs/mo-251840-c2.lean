import OMAStatements.S_mo_251840_c2
import Mathlib

/-! The evaluation map `M|_G ⊠ End_G(M) → M` is equivariant and onto; then average a linear section. -/

namespace P251840
open OMA.S_mo_251840_c2 TensorProduct

variable {k G H M : Type} [Field k] [Group G] [Group H] [AddCommGroup M] [Module k M]

def res (τ : Representation k (G × H) M) : Representation k G M := τ.comp (MonoidHom.inl G H)

def EndG (τ : Representation k (G × H) M) : Submodule k (M →ₗ[k] M) where
  carrier := {f | ∀ g m, f (τ (g, 1) m) = τ (g, 1) (f m)}
  zero_mem' := by intro g m; simp
  add_mem' ha hb := by intro g m; simp [ha g m, hb g m]
  smul_mem' c f hf := by intro g m; simp [hf g m]

lemma tau_comm (τ : Representation k (G × H) M) (g : G) (h : H) (m : M) :
    τ (1, h) (τ (g, 1) m) = τ (g, 1) (τ (1, h) m) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; simp

def act (τ : Representation k (G × H) M) : Representation k H (EndG τ) where
  toFun h :=
    { toFun := fun f => ⟨(τ (1, h)) ∘ₗ f.1, by
        intro g m
        simp only [LinearMap.comp_apply]
        rw [f.2 g m, tau_comm]⟩
      map_add' := by intro a b; ext m; simp
      map_smul' := by intro c a; ext m; simp }
  map_one' := by
    ext f m
    have : τ ((1 : G), (1 : H)) = 1 := map_one τ
    simp [this]
  map_mul' a b := by
    ext f m
    have : τ ((1 : G), a * b) = τ (1, a) * τ (1, b) := by rw [← map_mul]; simp
    simp [this]

noncomputable def ev (τ : Representation k (G × H) M) : M ⊗[k] (EndG τ) →ₗ[k] M :=
  TensorProduct.lift (LinearMap.flip (EndG τ).subtype)

lemma ev_tmul (τ : Representation k (G × H) M) (m : M) (f : EndG τ) : ev τ (m ⊗ₜ f) = f.1 m := rfl

lemma ev_eq (τ : Representation k (G × H) M) : Equivariant (ext (res τ) (act τ)) τ (ev τ) := by
  rintro ⟨g, h⟩ x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul m f =>
    change τ (1, h) (f.1 (τ (g, 1) m)) = τ (g, h) (f.1 m)
    rw [f.2 g m, ← Module.End.mul_apply, ← map_mul]; simp

lemma ev_surj (τ : Representation k (G × H) M) : Function.Surjective (ev τ) := fun m =>
  ⟨m ⊗ₜ ⟨LinearMap.id, fun _ _ => rfl⟩, rfl⟩

/-- averaging a section -/
lemma avg {Γ N : Type} [Group Γ] [Finite Γ] [AddCommGroup N] [Module k N]
    (τ : Representation k Γ M) (σ : Representation k Γ N) (f : N →ₗ[k] M) (hf : Equivariant σ τ f)
    (hs : Function.Surjective f) (hc : (Nat.card Γ : k) ≠ 0) :
    ∃ s : M →ₗ[k] N, Equivariant τ σ s ∧ f ∘ₗ s = LinearMap.id := by
  classical
  haveI := Fintype.ofFinite Γ
  obtain ⟨t, ht⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have ht' : ∀ m, f (t m) = m := fun m => LinearMap.congr_fun ht m
  refine ⟨(Nat.card Γ : k)⁻¹ • ∑ γ : Γ, (σ γ) ∘ₗ t ∘ₗ (τ γ⁻¹), ?_, ?_⟩
  · intro δ m
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft δ⁻¹) _ _ fun γ => ?_
    simp only [Equiv.coe_mulLeft]
    rw [← Module.End.mul_apply (σ δ), ← map_mul, ← Module.End.mul_apply (τ γ⁻¹), ← map_mul]
    simp
  · ext m
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum,
      LinearMap.id_apply]
    have : ∀ γ : Γ, f (σ γ (t (τ γ⁻¹ m))) = m := by
      intro γ
      rw [hf, ht', ← Module.End.mul_apply, ← map_mul]; simp
    simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- powers of `I` -/
noncomputable def chi : Multiplicative (ZMod 4) →* ℂ := (ZMod.stdAddChar (N := 4)).toMonoidHom

lemma chi_one : chi (Multiplicative.ofAdd 1) = Complex.I := by
  change ZMod.stdAddChar (N := 4) 1 = Complex.I
  have := ZMod.stdAddChar_coe (N := 4) 1
  rw [Int.cast_one] at this
  rw [this]
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp

noncomputable def tauI : Representation ℝ (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ℂ where
  toFun p := LinearMap.mulLeft ℝ (chi p.1 * chi p.2)
  map_one' := by ext <;> simp
  map_mul' p q := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.mulLeft_apply, Module.End.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul]; ring

lemma tmul_ne {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {v : V} {w : W}
    (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[ℝ] w ≠ 0 := by
  intro h
  have a : ∃ f : Module.Dual ℝ V, f v ≠ 0 := by
    by_contra hc; push Not at hc; exact hv ((Module.forall_dual_apply_eq_zero_iff ℝ v).1 hc)
  have b : ∃ f : Module.Dual ℝ W, f w ≠ 0 := by
    by_contra hc; push Not at hc; exact hw ((Module.forall_dual_apply_eq_zero_iff ℝ w).1 hc)
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  have := congrArg (fun t => TensorProduct.lid ℝ ℝ (TensorProduct.map f g t)) h
  simp at this
  tauto

lemma scalar_of_one {V : Type} [AddCommGroup V] [Module ℝ V] (h : Module.finrank ℝ V = 1)
    (a : V →ₗ[ℝ] V) : ∃ c : ℝ, ∀ v, a v = c • v := by
  obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨c, hc⟩ := hs (a v)
  refine ⟨c, fun w => ?_⟩
  obtain ⟨d, rfl⟩ := hs w
  rw [map_smul, ← hc, smul_comm]

lemma noI (c : ℝ) (z : ℂ) (hz : z ≠ 0) : Complex.I * z ≠ c • z := by
  intro h
  rw [Complex.real_smul] at h
  have := mul_right_cancel₀ hz h
  simpa using congrArg Complex.im this

end P251840

open P251840 OMA.S_mo_251840_c2 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_251840_c2.main := by
  refine ⟨?_, tauI, ?_⟩
  · intro k G H M _ _ _ _ _ _ τ
    refine ⟨M, EndG τ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      res τ, act τ, ev τ, ev_eq τ, ev_surj τ, fun _ _ hc => ?_⟩
    exact avg τ _ (ev τ) (ev_eq τ) (ev_surj τ) hc
  · intro V W _ _ _ _ _ _ _ _ ρ σ f hf hinj
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hne : f (v ⊗ₜ w) ≠ 0 := by
      intro h
      exact tmul_ne hv hw (hinj (h.trans (map_zero f).symm))
    have hd : Module.finrank ℝ V * Module.finrank ℝ W ≤ 2 := by
      rw [← Module.finrank_tensorProduct (R := ℝ), ← Complex.finrank_real_complex]
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hV : 0 < Module.finrank ℝ V := Module.finrank_pos
    have hW : 0 < Module.finrank ℝ W := Module.finrank_pos
    have h1 : Module.finrank ℝ V = 1 ∨ Module.finrank ℝ W = 1 := by
      by_contra hcon
      push Not at hcon
      have a : 2 ≤ Module.finrank ℝ V := by omega
      have b : 2 ≤ Module.finrank ℝ W := by omega
      have := Nat.mul_le_mul a b
      omega
    rcases h1 with h | h
    · obtain ⟨c, hc⟩ := scalar_of_one h (ρ (Multiplicative.ofAdd 1))
      have e := hf (Multiplicative.ofAdd 1, 1) (v ⊗ₜ w)
      have e1 : ext ρ σ (Multiplicative.ofAdd 1, 1) (v ⊗ₜ w) = c • (v ⊗ₜ w) := by
        change (ρ _ v) ⊗ₜ (σ 1 w) = _
        rw [hc, map_one, TensorProduct.smul_tmul']; rfl
      rw [e1, map_smul] at e
      change _ = (chi (Multiplicative.ofAdd 1) * chi 1) * _ at e
      rw [chi_one, map_one, mul_one] at e
      exact noI c _ hne e.symm
    · obtain ⟨c, hc⟩ := scalar_of_one h (σ (Multiplicative.ofAdd 1))
      have e := hf (1, Multiplicative.ofAdd 1) (v ⊗ₜ w)
      have e1 : ext ρ σ (1, Multiplicative.ofAdd 1) (v ⊗ₜ w) = c • (v ⊗ₜ w) := by
        change (ρ 1 v) ⊗ₜ (σ _ w) = _
        rw [hc, map_one, TensorProduct.tmul_smul]; rfl
      rw [e1, map_smul] at e
      change _ = (chi 1 * chi (Multiplicative.ofAdd 1)) * _ at e
      rw [chi_one, map_one, one_mul] at e
      exact noI c _ hne e.symm
