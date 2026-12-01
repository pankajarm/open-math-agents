import OMAStatements.S_mo_159625
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_159625

universe u v

private lemma eq_sum_single {G : Type u} [Group G] (r : MonoidAlgebra ℚ G) :
    r = ∑ g ∈ r.coeff.support, MonoidAlgebra.single g (r.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single r.coeff).symm

private lemma eq_sum_alg_of {G : Type u} [Group G] (r : MonoidAlgebra ℚ G) :
    r = ∑ g ∈ r.coeff.support, algebraMap ℚ (MonoidAlgebra ℚ G) (r.coeff g) *
      MonoidAlgebra.of ℚ G g := by
  conv_lhs => rw [eq_sum_single r]
  apply Finset.sum_congr rfl
  intro g _
  change MonoidAlgebra.single g (r.coeff g) =
    MonoidAlgebra.single (1 : G) (r.coeff g) * MonoidAlgebra.single g (1 : ℚ)
  simp [MonoidAlgebra.single_mul_single]

private noncomputable def stdVec (G : Type u) [Group G] (n : ℕ) (i : Fin n) :
    Fin n → MonoidAlgebra ℚ G :=
  Pi.single i (1 : MonoidAlgebra ℚ G)

private def modK {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    (x : Fin n → MonoidAlgebra ℚ G) : Prop :=
  ∃ c : Fin n → ℚ, x - ∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j ∈ K

private lemma modK_zero {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G)) :
    modK K 0 := by
  refine ⟨0, ?_⟩
  simp [K.zero_mem]

private lemma modK_add {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    {x y : Fin n → MonoidAlgebra ℚ G} (hx : modK K x) (hy : modK K y) :
    modK K (x + y) := by
  rcases hx with ⟨cx, hcx⟩
  rcases hy with ⟨cy, hcy⟩
  refine ⟨cx + cy, ?_⟩
  have h := K.add_mem hcx hcy
  have heq : (x - ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) (cx j) • stdVec G n j) +
      (y - ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) (cy j) • stdVec G n j) =
      x + y - ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) ((cx + cy) j) • stdVec G n j := by
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    exact sub_add_sub_comm _ _ _ _
  rwa [heq] at h

private lemma modK_sum {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    {ι : Type*} (s : Finset ι) (f : ι → (Fin n → MonoidAlgebra ℚ G))
    (hf : ∀ i ∈ s, modK K (f i)) :
    modK K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using modK_zero K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact modK_add K (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma modK_qsmul {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    (q : ℚ) {x : Fin n → MonoidAlgebra ℚ G} (hx : modK K x) :
    modK K (algebraMap ℚ (MonoidAlgebra ℚ G) q • x) := by
  rcases hx with ⟨c, hc⟩
  refine ⟨fun j => q * c j, ?_⟩
  have h := K.smul_mem (algebraMap ℚ (MonoidAlgebra ℚ G) q) hc
  have heq : algebraMap ℚ (MonoidAlgebra ℚ G) q •
        (x - ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j) =
      algebraMap ℚ (MonoidAlgebra ℚ G) q • x -
        ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) (q * c j) • stdVec G n j := by
    rw [smul_sub, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, map_mul]
  rwa [heq] at h

private lemma modK_stdVec {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G)) (i : Fin n) :
    modK K (stdVec G n i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  have hsum : (∑ j : Fin n,
      algebraMap ℚ (MonoidAlgebra ℚ G) (if j = i then (1 : ℚ) else 0) • stdVec G n j) =
      stdVec G n i := by
    simp [apply_ite]
    rw [show MonoidAlgebra.single (1 : G) (1 : ℚ) = 1 from rfl, one_smul]
  rw [hsum, sub_self]
  exact K.zero_mem

private lemma modK_of_step {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    (g : G) (hgu : ∀ j : Fin n, modK K (MonoidAlgebra.of ℚ G g • stdVec G n j))
    {x : Fin n → MonoidAlgebra ℚ G} (hx : modK K x) :
    modK K (MonoidAlgebra.of ℚ G g • x) := by
  rcases hx with ⟨c, hc⟩
  have hsumP : modK K (∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) •
      (MonoidAlgebra.of ℚ G g • stdVec G n j)) :=
    modK_sum K Finset.univ _ fun j _ => modK_qsmul K (c j) (hgu j)
  rcases hsumP with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  have hdecomp : MonoidAlgebra.of ℚ G g • x =
      (∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) •
        (MonoidAlgebra.of ℚ G g • stdVec G n j)) +
      MonoidAlgebra.of ℚ G g •
        (x - ∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j) := by
    rw [smul_sub, Finset.smul_sum]
    have hcomm : ∀ j : Fin n,
        MonoidAlgebra.of ℚ G g • (algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j) =
          algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • (MonoidAlgebra.of ℚ G g • stdVec G n j) := by
      intro j
      rw [smul_smul, smul_smul]
      congr 1
      exact (Algebra.commutes (c j) (MonoidAlgebra.of ℚ G g)).symm
    simp_rw [hcomm]
    exact (add_sub_cancel _ _).symm
  rw [hdecomp]
  have hmem := K.add_mem hd (K.smul_mem (MonoidAlgebra.of ℚ G g) hc)
  rwa [sub_add_eq_add_sub] at hmem

private lemma modK_all {G : Type u} [Group G] {n : ℕ}
    (K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G))
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hgen : ∀ g ∈ S, (∀ j : Fin n, modK K (MonoidAlgebra.of ℚ G g • stdVec G n j)) ∧
      (∀ j : Fin n, modK K (MonoidAlgebra.of ℚ G g⁻¹ • stdVec G n j)))
    (x : Fin n → MonoidAlgebra ℚ G) :
    modK K x := by
  have hgroup : ∀ g : G,
      (∀ y, modK K y → modK K (MonoidAlgebra.of ℚ G g • y)) ∧
      (∀ y, modK K y → modK K (MonoidAlgebra.of ℚ G g⁻¹ • y)) := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun g _ =>
        (∀ y, modK K y → modK K (MonoidAlgebra.of ℚ G g • y)) ∧
        (∀ y, modK K y → modK K (MonoidAlgebra.of ℚ G g⁻¹ • y)))
      ?_ ?_ ?_ ?_ hg
    · intro s hs
      exact ⟨fun y hy => modK_of_step K s (hgen s hs).1 hy,
        fun y hy => modK_of_step K s⁻¹ (hgen s hs).2 hy⟩
    · refine ⟨fun y hy => by simpa [map_one] using hy,
        fun y hy => by simpa [inv_one, map_one] using hy⟩
    · rintro g₁ g₂ _ _ ⟨h1, h1'⟩ ⟨h2, h2'⟩
      refine ⟨fun y hy => by rw [map_mul, mul_smul]; exact h1 _ (h2 _ hy),
        fun y hy => by rw [mul_inv_rev, map_mul, mul_smul]; exact h2' _ (h1' _ hy)⟩
    · rintro g _ ⟨h1, h1'⟩
      exact ⟨h1', fun y hy => by simpa [inv_inv] using h1 y hy⟩
  have hx : x = ∑ i : Fin n, x i • stdVec G n i := by
    ext i
    simp [stdVec, Pi.single_apply]
  rw [hx]
  apply modK_sum K Finset.univ
  intro i _
  rw [eq_sum_alg_of (x i), Finset.sum_smul]
  apply modK_sum K (x i).coeff.support
  intro g _
  rw [mul_smul]
  exact modK_qsmul K _ ((hgroup g).1 _ (modK_stdVec K i))

private lemma mp_dir {G : Type u} [Group G] (hG : Group.FG G)
    (V : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Representation ℚ G V) :
    Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule := by
  classical
  let n := Module.finrank ℚ V
  let b : Module.Basis (Fin n) ℚ V := Module.finBasis ℚ V
  let e : Fin n → ρ.asModule := fun i => ρ.asModuleEquiv.symm (b i)
  let π : (Fin n → MonoidAlgebra ℚ G) →ₗ[MonoidAlgebra ℚ G] ρ.asModule :=
    { toFun := fun f => ∑ i : Fin n, f i • e i
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hπ_u : ∀ i, π (stdVec G n i) = e i := by
    intro i
    change ∑ j : Fin n, (Pi.single i (1 : MonoidAlgebra ℚ G) : Fin n → MonoidAlgebra ℚ G) j • e j = e i
    simp [Pi.single_apply]
  have hπ_surj : Function.Surjective π := by
    intro w
    let c : Fin n → ℚ := fun i => b.repr (ρ.asModuleEquiv w) i
    refine ⟨fun i => algebraMap ℚ (MonoidAlgebra ℚ G) (c i), ?_⟩
    apply ρ.asModuleEquiv.injective
    change ρ.asModuleEquiv (∑ i : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c i) • e i) =
      ρ.asModuleEquiv w
    rw [map_sum]
    have hterm : ∀ i : Fin n,
        ρ.asModuleEquiv (algebraMap ℚ (MonoidAlgebra ℚ G) (c i) • e i) = c i • b i := by
      intro i
      change ρ.asModuleEquiv (algebraMap ℚ (MonoidAlgebra ℚ G) (c i) •
        ρ.asModuleEquiv.symm (b i)) = c i • b i
      rw [← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
    simp_rw [hterm]
    exact b.sum_repr (ρ.asModuleEquiv w)
  obtain ⟨S, hS⟩ := hG.out
  let T : Finset G := S ∪ S.image (fun g => g⁻¹)
  let rel : G → Fin n → (Fin n → MonoidAlgebra ℚ G) := fun g i =>
    MonoidAlgebra.of ℚ G g • stdVec G n i -
      ∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (b.repr (ρ g (b i)) j) • stdVec G n j
  let gens : Finset (Fin n → MonoidAlgebra ℚ G) :=
    (T ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => rel p.1 p.2)
  let K : Submodule (MonoidAlgebra ℚ G) (Fin n → MonoidAlgebra ℚ G) :=
    Submodule.span (MonoidAlgebra ℚ G) (gens : Set (Fin n → MonoidAlgebra ℚ G))
  have hrel_ker : ∀ g i, rel g i ∈ LinearMap.ker π := by
    intro g i
    rw [LinearMap.mem_ker]
    have h1 : π (rel g i) = MonoidAlgebra.of ℚ G g • e i -
        ∑ j : Fin n, π (algebraMap ℚ (MonoidAlgebra ℚ G) (b.repr (ρ g (b i)) j) • stdVec G n j) := by
      simp only [rel, map_sub, map_smul, hπ_u, map_sum]
    rw [h1]
    apply ρ.asModuleEquiv.injective
    rw [map_sub, map_zero, sub_eq_zero]
    have hlhs : ρ.asModuleEquiv (MonoidAlgebra.of ℚ G g • e i) = ρ g (b i) := by
      change ρ.asModuleEquiv (MonoidAlgebra.of ℚ G g • ρ.asModuleEquiv.symm (b i)) = ρ g (b i)
      rw [← Representation.asModuleEquiv_symm_map_rho, LinearEquiv.apply_symm_apply]
    have hrhs : ρ.asModuleEquiv (∑ j : Fin n,
        π (algebraMap ℚ (MonoidAlgebra ℚ G) (b.repr (ρ g (b i)) j) • stdVec G n j)) = ρ g (b i) := by
      rw [map_sum]
      have hterm : ∀ j : Fin n,
          ρ.asModuleEquiv (π (algebraMap ℚ (MonoidAlgebra ℚ G) (b.repr (ρ g (b i)) j) •
            stdVec G n j)) = b.repr (ρ g (b i)) j • b j := by
        intro j
        rw [map_smul, hπ_u]
        change ρ.asModuleEquiv (algebraMap ℚ (MonoidAlgebra ℚ G) (b.repr (ρ g (b i)) j) •
          ρ.asModuleEquiv.symm (b j)) = _
        rw [← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
      simp_rw [hterm]
      exact b.sum_repr (ρ g (b i))
    rw [hlhs, hrhs]
  have hK_le : K ≤ LinearMap.ker π := by
    rw [Submodule.span_le]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨g, i⟩, _, rfl⟩
    exact hrel_ker g i
  have hmod_T : ∀ g ∈ T, ∀ j : Fin n, modK K (MonoidAlgebra.of ℚ G g • stdVec G n j) := by
    intro g hg j
    refine ⟨fun k => b.repr (ρ g (b j)) k, ?_⟩
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨(g, j), Finset.mem_product.mpr ⟨hg, Finset.mem_univ j⟩, rfl⟩
  have hker_eq : LinearMap.ker π = K := by
    apply le_antisymm _ hK_le
    intro x hx
    obtain ⟨c, hc⟩ := modK_all K S hS
      (fun s hs => ⟨hmod_T s (Finset.mem_union_left _ hs),
        hmod_T s⁻¹ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩) x
    have hkc : π (x - ∑ j, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j) = 0 := hK_le hc
    rw [map_sub, LinearMap.mem_ker.mp hx, zero_sub, neg_eq_zero] at hkc
    have hlin : ∑ j : Fin n, c j • b j = 0 := by
      have h := congrArg ρ.asModuleEquiv hkc
      rw [map_zero, map_sum, map_sum] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hπ_u]
      change c j • b j = ρ.asModuleEquiv (algebraMap ℚ (MonoidAlgebra ℚ G) (c j) •
        ρ.asModuleEquiv.symm (b j))
      rw [← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
    have hc0 : ∀ j, c j = 0 := fun j =>
      Fintype.linearIndependent_iff.mp b.linearIndependent c hlin j
    have hsum0 : (∑ j : Fin n, algebraMap ℚ (MonoidAlgebra ℚ G) (c j) • stdVec G n j) = 0 := by
      simp [hc0]
    rwa [hsum0, sub_zero] at hc
  refine Module.finitePresentation_of_surjective π hπ_surj ?_
  rw [hker_eq]
  exact ⟨gens, rfl⟩

private lemma mpr_dir {G : Type u} [Group G]
    (h : ∀ (V : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Representation ℚ G V), Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule) :
    Group.FG G := by
  classical
  let V := ULift.{v} ℚ
  have : FiniteDimensional ℚ V :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm
  let ρ : Representation ℚ G V := Representation.trivial ℚ G V
  have : Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule := h V ρ
  let v0 : ρ.asModule := ρ.asModuleEquiv.symm (ULift.up.{v} (1 : ℚ))
  let ε : MonoidAlgebra ℚ G →ₗ[MonoidAlgebra ℚ G] ρ.asModule :=
    { toFun := fun r => r • v0
      map_add' := fun r s => add_smul r s v0
      map_smul' := fun r s => mul_smul r s v0 }
  have hε_eval : ∀ r : MonoidAlgebra ℚ G,
      (ρ.asModuleEquiv (ε r)).down = ∑ g ∈ r.coeff.support, r.coeff g := by
    intro r
    change ULift.moduleEquiv (R := ℚ) (ρ.asModuleEquiv (ε r)) = _
    conv_lhs => rw [eq_sum_alg_of r]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro g _
    change (ρ.asModuleEquiv ((algebraMap ℚ (MonoidAlgebra ℚ G) (r.coeff g) *
      MonoidAlgebra.of ℚ G g) • ρ.asModuleEquiv.symm (ULift.up.{v} (1 : ℚ)))).down = r.coeff g
    rw [mul_smul, ← Representation.asModuleEquiv_symm_map_rho,
      ← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
    exact mul_one _
  have hε_surj : Function.Surjective ε := by
    intro w
    let q : ℚ := (ρ.asModuleEquiv w).down
    refine ⟨algebraMap ℚ (MonoidAlgebra ℚ G) q, ?_⟩
    apply ρ.asModuleEquiv.injective
    change ρ.asModuleEquiv (algebraMap ℚ (MonoidAlgebra ℚ G) q •
      ρ.asModuleEquiv.symm (ULift.up.{v} (1 : ℚ))) = ρ.asModuleEquiv w
    rw [← Representation.asModuleEquiv_symm_map_smul, LinearEquiv.apply_symm_apply]
    apply ULift.ext
    exact mul_one q
  have hker_fg : (LinearMap.ker ε).FG :=
    Module.FinitePresentation.fg_ker ε hε_surj
  obtain ⟨S, hS⟩ := hker_fg
  let T : Finset G := S.biUnion fun r => r.coeff.support
  let H : Subgroup G := Subgroup.closure (T : Set G)
  let φ : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ :=
    { toFun := fun r => r.coeff.sum fun g c => if g ∈ H then c else 0
      map_add' := fun r s => by
        rw [MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)
      map_smul' := fun q r => by
        rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, smul_eq_mul, Finsupp.mul_sum]
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        apply Finset.sum_congr rfl
        intro g _
        dsimp only
        split_ifs <;> simp }
  have hφ_single : ∀ g (q : ℚ),
      φ (MonoidAlgebra.single g q) = if g ∈ H then q else 0 := by
    intro g q
    change (MonoidAlgebra.single g q).coeff.sum (fun x c => if x ∈ H then c else 0) = _
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hφ_mul_gen : ∀ (a x : MonoidAlgebra ℚ G), x ∈ S → φ (a * x) = 0 := by
    intro a x hxS
    have hx_ker : x ∈ LinearMap.ker ε := by
      rw [← hS]
      exact Submodule.subset_span hxS
    have hx_sum : (∑ h ∈ x.coeff.support, x.coeff h) = 0 := by
      rw [← hε_eval, LinearMap.mem_ker.mp hx_ker, map_zero]
      rfl
    have hx_supp : ∀ h ∈ x.coeff.support, h ∈ H := by
      intro h hh
      apply Subgroup.subset_closure
      exact Finset.mem_biUnion.mpr ⟨x, hxS, hh⟩
    have hstep : ∀ (g : G), φ (MonoidAlgebra.single g (1 : ℚ) * x) = 0 := by
      intro g
      conv_lhs => rw [eq_sum_single x]
      rw [Finset.mul_sum, map_sum]
      have hterm : ∀ h ∈ x.coeff.support,
          φ (MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single h (x.coeff h)) =
            if g ∈ H then x.coeff h else 0 := by
        intro h hh
        rw [MonoidAlgebra.single_mul_single, one_mul, hφ_single]
        have hiff : g * h ∈ H ↔ g ∈ H := H.mul_mem_cancel_right (hx_supp h hh)
        simp [hiff]
      rw [Finset.sum_congr rfl hterm]
      split_ifs
      · exact hx_sum
      · simp
    conv_lhs => rw [eq_sum_single a]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro g _
    have hsmul : MonoidAlgebra.single g (a.coeff g) =
        a.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
      apply MonoidAlgebra.coeff_injective
      ext y
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hsmul, smul_mul_assoc, map_smul, hstep g, smul_zero]
  have hφ_ker : ∀ y ∈ LinearMap.ker ε, ∀ a : MonoidAlgebra ℚ G, φ (a * y) = 0 := by
    intro y hy
    rw [← hS] at hy
    refine Submodule.span_induction
      (p := fun y _ => ∀ a : MonoidAlgebra ℚ G, φ (a * y) = 0) ?_ ?_ ?_ ?_ hy
    · intro x hx a
      exact hφ_mul_gen a x hx
    · intro a
      simp
    · intro x y _ _ hx hy a
      rw [mul_add, map_add, hx a, hy a, add_zero]
    · intro r x _ hx a
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (a * r)
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let y : MonoidAlgebra ℚ G :=
      MonoidAlgebra.single g (1 : ℚ) - MonoidAlgebra.single (1 : G) (1 : ℚ)
    have hy_ker : y ∈ LinearMap.ker ε := by
      rw [LinearMap.mem_ker]
      apply ρ.asModuleEquiv.injective
      rw [map_zero]
      ext
      change (ρ.asModuleEquiv (ε y)).down = (0 : ℚ)
      dsimp [y]
      rw [map_sub, map_sub]
      change (ρ.asModuleEquiv (ε (MonoidAlgebra.single g (1 : ℚ)))).down -
          (ρ.asModuleEquiv (ε (MonoidAlgebra.single (1 : G) (1 : ℚ)))).down = 0
      rw [hε_eval, hε_eval]
      simp [MonoidAlgebra.coeff_single]
    have h0 := hφ_ker y hy_ker 1
    rw [one_mul] at h0
    dsimp [y] at h0
    rw [map_sub, hφ_single, hφ_single, if_pos H.one_mem] at h0
    by_contra hgH
    rw [if_neg hgH] at h0
    norm_num at h0
  exact ⟨⟨T, hH_top⟩⟩

theorem w_main :
    ∀ (G : Type u) [Group G] [Infinite G], Group.FG G ↔
      ∀ (V : Type v) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
        (ρ : Representation ℚ G V), Module.FinitePresentation (MonoidAlgebra ℚ G) ρ.asModule := by
  intro G _ _
  exact ⟨fun hG V _ _ _ ρ => mp_dir hG V ρ, fun h => mpr_dir h⟩

end OMA.S_mo_159625

theorem OMA.solution : type_of% @OMA.S_mo_159625.main := OMA.S_mo_159625.w_main
