import OMAStatements.S_mo_459222
import Mathlib

namespace W257d
open OMA.S_mo_459222 UniformSpace

variable {G : Type} [Group G]

def ip (φ : G → ℂ) (a b : G →₀ ℂ) : ℂ :=
  a.sum fun x s => b.sum fun y t => star s * t * φ (x⁻¹ * y)

lemma ip_add_left (φ : G → ℂ) (a a' b : G →₀ ℂ) : ip φ (a + a') b = ip φ a b + ip φ a' b := by
  unfold ip
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x s s'; simp [star_add, add_mul, Finsupp.sum_add]

lemma ip_add_right (φ : G → ℂ) (a b b' : G →₀ ℂ) : ip φ a (b + b') = ip φ a b + ip φ a b' := by
  unfold ip
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_add_index']
  · intro y; simp
  · intro y t t'; simp [mul_add, add_mul]

lemma ip_smul_left (φ : G → ℂ) (a b : G →₀ ℂ) (r : ℂ) :
    ip φ (r • a) b = (starRingEnd ℂ) r * ip φ a b := by
  unfold ip
  rw [Finsupp.sum_smul_index' (by intro x; simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [starRingEnd_apply, smul_eq_mul, star_mul']
  ring

lemma ip_single (φ : G → ℂ) (x y : G) (s t : ℂ) :
    ip φ (Finsupp.single x s) (Finsupp.single y t) = star s * t * φ (x⁻¹ * y) := by
  unfold ip
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma ip_sum_left {ι : Type} (φ : G → ℂ) (s : Finset ι) (f : ι → G →₀ ℂ) (b : G →₀ ℂ) :
    ip φ (∑ i ∈ s, f i) b = ∑ i ∈ s, ip φ (f i) b :=
  map_sum (AddMonoidHom.mk' (fun a => ip φ a b) (fun a a' => ip_add_left φ a a' b)) f s

lemma ip_sum_right {ι : Type} (φ : G → ℂ) (s : Finset ι) (f : ι → G →₀ ℂ) (a : G →₀ ℂ) :
    ip φ a (∑ i ∈ s, f i) = ∑ i ∈ s, ip φ a (f i) :=
  map_sum (AddMonoidHom.mk' (fun b => ip φ a b) (fun b b' => ip_add_right φ a b b')) f s

lemma ip_sum_fin (φ : G → ℂ) (n : ℕ) (g : Fin n → G) (c : Fin n → ℂ) :
    ip φ (∑ i, Finsupp.single (g i) (c i)) (∑ j, Finsupp.single (g j) (c j)) =
      ∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j) := by
  rw [ip_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ip_single φ _ _ _ _

lemma herm {φ : G → ℂ} (hφ : PositiveDefinite φ) (h1 : φ 1 = 1) (g : G) :
    φ g⁻¹ = star (φ g) := by
  have A := (hφ 2 ![1, g] ![1, 1]).1
  have B := (hφ 2 ![1, g] ![1, Complex.I]).1
  simp [Fin.sum_univ_two, h1] at A B
  apply Complex.ext <;> simp <;> linarith

lemma ip_conj {φ : G → ℂ} (hφ : PositiveDefinite φ) (h1 : φ 1 = 1) (a b : G →₀ ℂ) :
    star (ip φ b a) = ip φ a b := by
  simp only [ip, Finsupp.sum, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', star_mul', star_star, ← herm hφ h1, mul_inv_rev, inv_inv]
  ring

lemma pd_fintype {φ : G → ℂ} (hφ : PositiveDefinite φ) {ι : Type} [Fintype ι] (g : ι → G)
    (c : ι → ℂ) :
    (∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j)).im = 0 ∧
      0 ≤ (∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j)).re := by
  let e := Fintype.equivFin ι
  have h := hφ (Fintype.card ι) (g ∘ e.symm) (c ∘ e.symm)
  have hs : ∑ i, ∑ j, star (c (e.symm i)) * c (e.symm j) * φ ((g (e.symm i))⁻¹ * g (e.symm j))
      = ∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j) := by
    rw [Equiv.sum_comp e.symm (fun i => ∑ j, star (c i) * c (e.symm j) *
      φ ((g i)⁻¹ * g (e.symm j)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp e.symm (fun j => star (c i) * c j * φ ((g i)⁻¹ * g j))
  simp only [Function.comp_apply] at h
  rw [hs] at h
  exact h

lemma ip_self {φ : G → ℂ} (hφ : PositiveDefinite φ) (b : G →₀ ℂ) :
    (ip φ b b).im = 0 ∧ 0 ≤ (ip φ b b).re := by
  have : ip φ b b = ∑ x : b.support, ∑ y : b.support, star (b x) * b y * φ ((x : G)⁻¹ * y) := by
    simp only [ip, Finsupp.sum]
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_coe_sort]
  rw [this]
  exact pd_fintype hφ (fun x : b.support => (x : G)) (fun x => b x)

structure PDF (G : Type) [Group G] where
  φ : G → ℂ
  pd : PositiveDefinite φ
  one : φ 1 = 1

def Wsp (P : PDF G) : Type := G →₀ ℂ

noncomputable instance (P : PDF G) : AddCommGroup (Wsp P) :=
  inferInstanceAs (AddCommGroup (G →₀ ℂ))
noncomputable instance (P : PDF G) : Module ℂ (Wsp P) := inferInstanceAs (Module ℂ (G →₀ ℂ))

def toW (P : PDF G) (f : G →₀ ℂ) : Wsp P := f
def ofW (P : PDF G) (w : Wsp P) : G →₀ ℂ := w

lemma ofW_injective (P : PDF G) : Function.Injective (ofW P) := fun _ _ h => h

instance core (P : PDF G) : PreInnerProductSpace.Core ℂ (Wsp P) where
  inner a b := ip P.φ a b
  conj_inner_symm x y := by rw [starRingEnd_apply]; exact ip_conj P.pd P.one x y
  re_inner_nonneg x := (ip_self P.pd x).2
  add_left x y z := ip_add_left P.φ x y z
  smul_left x y r := ip_smul_left P.φ x y r

noncomputable instance (P : PDF G) : SeminormedAddCommGroup (Wsp P) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (Wsp P) _ _ _ (core P)

noncomputable instance (P : PDF G) : InnerProductSpace ℂ (Wsp P) := InnerProductSpace.ofCore (core P)

lemma inner_W (P : PDF G) (a b : Wsp P) : inner ℂ a b = ip P.φ a b := rfl

lemma ip_trans (φ : G → ℂ) (g : G) (a b : G →₀ ℂ) :
    ip φ (Finsupp.mapDomain (g * ·) a) (Finsupp.mapDomain (g * ·) b) = ip φ a b := by
  unfold ip
  rw [Finsupp.sum_mapDomain_index_inj (mul_right_injective g)]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_mapDomain_index_inj (mul_right_injective g)]
  refine Finsupp.sum_congr fun y _ => ?_
  simp [mul_inv_rev, mul_assoc]

noncomputable def T (P : PDF G) (g : G) : Wsp P ≃ₗᵢ[ℂ] Wsp P where
  toLinearEquiv := Finsupp.domLCongr (Equiv.mulLeft g)
  norm_map' x := by
    have h : ∀ y : Wsp P, ‖y‖ = Real.sqrt (ip P.φ y y).re := fun y => rfl
    rw [h, h]
    congr 2
    change ip P.φ (Finsupp.equivMapDomain (Equiv.mulLeft g) (ofW P x))
      (Finsupp.equivMapDomain (Equiv.mulLeft g) (ofW P x)) = ip P.φ (ofW P x) (ofW P x)
    rw [Finsupp.equivMapDomain_eq_mapDomain]
    exact ip_trans P.φ g x x

lemma T_apply (P : PDF G) (g : G) (a : Wsp P) (x : G) :
    ofW P (T P g a) x = ofW P a (g⁻¹ * x) := by
  change Finsupp.equivMapDomain (Equiv.mulLeft g) (ofW P a) x = _
  rw [Finsupp.equivMapDomain_apply]
  rfl

noncomputable def ext (P : PDF G) (e : Wsp P ≃ₗᵢ[ℂ] Wsp P) :
    Completion (Wsp P) ≃ₗᵢ[ℂ] Completion (Wsp P) where
  toFun := (e.toContinuousLinearEquiv : Wsp P →L[ℂ] Wsp P).completion
  invFun := (e.symm.toContinuousLinearEquiv : Wsp P →L[ℂ] Wsp P).completion
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih a => simp
  right_inv x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih a => simp
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp
        (e.toContinuousLinearEquiv : Wsp P →L[ℂ] Wsp P).completion.continuous) continuous_norm
    | ih a => simp

lemma ext_coe (P : PDF G) (e : Wsp P ≃ₗᵢ[ℂ] Wsp P) (a : Wsp P) :
    ext P e (a : Completion (Wsp P)) = ((e a : Wsp P) : Completion (Wsp P)) := by
  simp [ext]

noncomputable def ρ (P : PDF G) (g : G) : Completion (Wsp P) ≃ₗᵢ[ℂ] Completion (Wsp P) :=
  ext P (T P g)

lemma ρ_coe (P : PDF G) (g : G) (a : Wsp P) :
    ρ P g (a : Completion (Wsp P)) = ((T P g a : Wsp P) : Completion (Wsp P)) := ext_coe P _ a

lemma gns (P : PDF G) : HasCyclicRepresentation P.φ := by
  have hTs : ∀ g : G, T P g (toW P (Finsupp.single (1 : G) (1 : ℂ))) =
      toW P (Finsupp.single g (1 : ℂ)) := by
    intro g
    change Finsupp.equivMapDomain (Equiv.mulLeft g) (Finsupp.single (1 : G) (1 : ℂ)) = _
    rw [Finsupp.equivMapDomain_single]
    simp [toW]
  refine ⟨Completion (Wsp P), inferInstance, inferInstance, inferInstance, ρ P,
    ((toW P (Finsupp.single (1 : G) (1 : ℂ)) : Wsp P) : Completion (Wsp P)), ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih a =>
      rw [ρ_coe]
      congr 1
      apply ofW_injective
      ext x
      rw [T_apply]
      simp
  · intro g h
    apply LinearIsometryEquiv.ext
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      rw [LinearIsometryEquiv.trans_apply, ρ_coe, ρ_coe, ρ_coe]
      congr 1
      apply ofW_injective
      ext x
      rw [T_apply, T_apply, T_apply, mul_inv_rev, mul_assoc]
  · have h2 : ‖toW P (Finsupp.single (1 : G) (1 : ℂ))‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, inner_W]
      change (ip P.φ (Finsupp.single (1 : G) (1 : ℂ)) (Finsupp.single (1 : G) (1 : ℂ))).re = 1
      rw [ip_single]
      simp [P.one]
    rw [Completion.norm_coe]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h2, one_pow])
  · have hsub : Set.range ((↑) : Wsp P → Completion (Wsp P)) ⊆
        (Submodule.span ℂ (Set.range fun g => ρ P g
          ((toW P (Finsupp.single (1 : G) (1 : ℂ)) : Wsp P) : Completion (Wsp P))) :
          Set (Completion (Wsp P))) := by
      suffices H : ∀ f : G →₀ ℂ, ((toW P f : Wsp P) : Completion (Wsp P)) ∈
          Submodule.span ℂ (Set.range fun g => ρ P g
            ((toW P (Finsupp.single (1 : G) (1 : ℂ)) : Wsp P) : Completion (Wsp P))) by
        rintro _ ⟨w, rfl⟩
        exact H (ofW P w)
      intro f
      induction f using Finsupp.induction_linear with
      | zero =>
        have : ((toW P 0 : Wsp P) : Completion (Wsp P)) = 0 := Completion.coe_zero
        rw [this]
        exact Submodule.zero_mem _
      | add f g hf hg =>
        have : ((toW P (f + g) : Wsp P) : Completion (Wsp P)) =
            ((toW P f : Wsp P) : Completion (Wsp P)) + ((toW P g : Wsp P) : Completion (Wsp P)) :=
          Completion.coe_add (toW P f) (toW P g)
        rw [this]
        exact Submodule.add_mem _ hf hg
      | single g c =>
        have : ((toW P (Finsupp.single g c) : Wsp P) : Completion (Wsp P)) =
            c • ρ P g ((toW P (Finsupp.single (1 : G) (1 : ℂ)) : Wsp P) : Completion (Wsp P)) := by
          rw [ρ_coe, hTs, ← Completion.coe_smul]
          congr 1
          change Finsupp.single g c = c • Finsupp.single g (1 : ℂ)
          rw [Finsupp.smul_single_one]
        rw [this]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩)
    exact Completion.denseRange_coe.mono hsub
  · intro g
    rw [ρ_coe, hTs, Completion.inner_coe, inner_W]
    change P.φ g = ip P.φ (Finsupp.single (1 : G) (1 : ℂ)) (Finsupp.single g (1 : ℂ))
    rw [ip_single]
    simp

lemma cyc_pd (φ : G → ℂ) (h : HasCyclicRepresentation φ) : PositiveDefinite φ := by
  obtain ⟨V, normed, hilbert, _, ρ, v, h1, hmul, _, _, hφ⟩ := h
  intro n g c
  have key : ∀ i j, φ ((g i)⁻¹ * g j) = inner ℂ (ρ (g i) v) (ρ (g j) v) := by
    intro i j
    rw [hφ, hmul, LinearIsometryEquiv.trans_apply,
      ← LinearIsometryEquiv.inner_map_map (ρ (g i)) v, ← LinearIsometryEquiv.trans_apply,
      ← hmul, mul_inv_cancel, h1]
    rfl
  have hv : ∑ i, ∑ j, star (c i) * c j * φ ((g i)⁻¹ * g j) =
      inner ℂ (∑ i, c i • ρ (g i) v) (∑ j, c j • ρ (g j) v) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, key, starRingEnd_apply]
    ring
  simp only
  rw [hv]
  exact ⟨inner_self_im (𝕜 := ℂ) _, inner_self_nonneg (𝕜 := ℂ)⟩

noncomputable def ω0 (φ : G → ℂ) : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ φ ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

lemma ω0_single (φ : G → ℂ) (g : G) : ω0 φ (MonoidAlgebra.single g 1) = φ g := by
  simp [ω0, MonoidAlgebra.coeff_single]

lemma ω_single (φ : G → ℂ) (ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g) (g : G) (r : ℂ) :
    ω (MonoidAlgebra.single g r) = r * φ g := by
  rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) by
    rw [MonoidAlgebra.smul_single', mul_one], map_smul, hω, smul_eq_mul]

lemma omega_eval (φ : G → ℂ) (ω : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g) (b : G →₀ ℂ) :
    ω ((∑ g ∈ b.support, MonoidAlgebra.single g⁻¹ (star (b g))) *
      (∑ g ∈ b.support, MonoidAlgebra.single g (b g))) = ip φ b b := by
  rw [Finset.sum_mul_sum]
  simp only [MonoidAlgebra.single_mul_single, map_sum, ω_single φ ω hω]
  rfl

lemma uniq (φ : G → ℂ) (ω ω' : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ)
    (hω : ∀ g, ω (MonoidAlgebra.single g 1) = φ g)
    (hω' : ∀ g, ω' (MonoidAlgebra.single g 1) = φ g) : ω = ω' := by
  refine LinearMap.ext fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g r => rw [ω_single φ ω hω, ω_single φ ω' hω']

theorem sol : type_of% @OMA.S_mo_459222.main := by
  intro G _ φ h1
  constructor
  · constructor
    · intro hφ
      refine ⟨ω0 φ, ⟨?_, ?_, ω0_single φ⟩, ?_⟩
      · rw [MonoidAlgebra.one_def, ω0_single, h1]
      · intro b
        simp only
        rw [omega_eval φ (ω0 φ) (ω0_single φ) b]
        exact ip_self hφ b
      · rintro ω ⟨_, _, hω⟩
        exact uniq φ ω (ω0 φ) hω (ω0_single φ)
    · rintro ⟨ω, ⟨_, hpos, hω⟩, _⟩ n g c
      have h := hpos (∑ i, Finsupp.single (g i) (c i))
      simp only at h
      rw [omega_eval φ ω hω, ip_sum_fin] at h
      exact h
  · constructor
    · intro hφ
      exact gns ⟨φ, hφ, h1⟩
    · exact cyc_pd φ

end W257d

theorem OMA.solution : type_of% @OMA.S_mo_459222.main := W257d.sol
