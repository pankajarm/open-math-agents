import OMAStatements.S_mo_373955_c2
import Mathlib

namespace MO373955
open Polynomial AlgebraicGeometry CategoryTheory OMA.S_mo_373955_c2

/-! cokernels of endomorphisms that stay injective modulo every ideal -/
lemma mem_span_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {l : ℕ} (r : Fin l → R) {m : M}
    (hm : m ∈ (Ideal.span (Set.range r)) • (⊤ : Submodule R M)) : ∃ n : Fin l → M, m = ∑ i, r i • n i := by
  let L : (Fin l → M) →ₗ[R] M := ∑ i, r i • LinearMap.proj i
  have hL : ∀ n, L n = ∑ i, r i • n i := fun n => by simp [L]
  have : (Ideal.span (Set.range r)) • (⊤ : Submodule R M) ≤ LinearMap.range L := by
    rw [Submodule.smul_le]
    intro a ha x _
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      refine ⟨Pi.single i x, ?_⟩
      rw [hL, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ _ ha
  obtain ⟨n, hn⟩ := this hm
  exact ⟨n, by rw [← hn, hL]⟩

lemma flat_coker {R M Q : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [Module.Flat R M] (u : M →ₗ[R] M) (p : M →ₗ[R] Q) (hp : Function.Surjective p)
    (hker : ∀ m, p m = 0 → ∃ n, u n = m) (hpu : ∀ n, p (u n) = 0)
    (h : ∀ (I : Ideal R) (m : M), u m ∈ I • (⊤ : Submodule R M) → m ∈ I • (⊤ : Submodule R M)) :
    Module.Flat R Q := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l r x hx
  choose y hy using fun i => hp (x i)
  have h0 : p (∑ i, r i • y i) = 0 := by simp [hy, hx]
  obtain ⟨m, hm⟩ := hker _ h0
  have hmI : u m ∈ (Ideal.span (Set.range r)) • (⊤ : Submodule R M) := by
    rw [hm]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
  obtain ⟨n, hn⟩ := mem_span_smul r (h _ _ hmI)
  have hrel : ∑ i, r i • (y i - u (n i)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← hn, hm, sub_self]
  obtain ⟨k, a, z, h1, h2⟩ := Module.Flat.iff_forall_isTrivialRelation.1 ‹Module.Flat R M› hrel
  refine ⟨k, a, fun j => p (z j), fun i => ?_, h2⟩
  have := congrArg p (h1 i)
  simpa [hpu, hy] using this

section poly
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

lemma coeff_mem {I : Ideal R} {q : B[X]} (hq : q ∈ I • (⊤ : Submodule R B[X])) (n : ℕ) :
    q.coeff n ∈ I.map (algebraMap R B) := by
  induction hq using Submodule.smul_induction_on' with
  | smul r hr x _ =>
    rw [coeff_smul, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
  | add x _ y _ hx hy => rw [coeff_add]; exact add_mem hx hy

lemma mem_of_coeff {I : Ideal R} {q : B[X]} (hq : ∀ n, q.coeff n ∈ I.map (algebraMap R B)) :
    q ∈ I • (⊤ : Submodule R B[X]) := by
  rw [q.as_sum_support]
  refine Submodule.sum_mem _ fun n _ => ?_
  have h := hq n
  generalize q.coeff n = b at h
  have hb : b ∈ I • (⊤ : Submodule R B) := by
    have := (Ideal.smul_top_eq_map (S := B) I)
    rw [this]; exact h
  have := Submodule.mem_map_of_mem (f := (monomial n : B →ₗ[B] B[X]).restrictScalars R) hb
  rw [Submodule.map_smul''] at this
  exact (smul_mono_right I le_top : _ ≤ I • (⊤ : Submodule R B[X])) this

lemma flat_chart [Module.Flat R B] (g : B[X])
    (h : ∀ (I : Ideal R) (q : B[X]), (∀ n, (g * q).coeff n ∈ I.map (algebraMap R B)) →
      ∀ n, q.coeff n ∈ I.map (algebraMap R B)) : Module.Flat R (B[X] ⧸ Ideal.span {g}) := by
  have : Module.Flat R B[X] := Module.Flat.trans R B B[X]
  refine flat_coker (LinearMap.mulLeft R g) ((Ideal.Quotient.mkₐ R (Ideal.span {g})).toLinearMap)
    (Ideal.Quotient.mkₐ_surjective R _) ?_ ?_ ?_
  · intro m hm
    have : m ∈ Ideal.span {g} := Ideal.Quotient.eq_zero_iff_mem.1 hm
    obtain ⟨n, hn⟩ := Ideal.mem_span_singleton.1 this
    exact ⟨n, hn.symm⟩
  · intro n
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨n, rfl⟩)
  · intro I m hm
    exact mem_of_coeff (h I m fun n => coeff_mem hm n)

lemma charts [Module.Flat R B] (s t : B)
    (hs : ∀ (I : Ideal R) (b : B), s * b ∈ I.map (algebraMap R B) → b ∈ I.map (algebraMap R B)) :
    Module.Flat R (B[X] ⧸ Ideal.span {C s * X + C t}) ∧ Module.Flat R (B[X] ⧸ Ideal.span {C s + C t * X}) := by
  constructor
  · refine flat_chart _ fun I q hq => ?_
    have key : ∀ k n, q.natDegree < n + k → q.coeff n ∈ I.map (algebraMap R B) := by
      intro k
      induction k with
      | zero => intro n hn; rw [coeff_eq_zero_of_natDegree_lt (by simpa using hn)]; exact zero_mem _
      | succ k ih =>
        intro n hn
        have h1 := ih (n + 1) (by omega)
        have h2 := hq (n + 1)
        rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul] at h2
        exact hs I _ ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ h1)).1 h2)
    exact fun n => key (q.natDegree + 1) n (by omega)
  · refine flat_chart _ fun I q hq n => ?_
    induction n with
    | zero =>
      have h2 := hq 0
      rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, mul_coeff_zero, coeff_X_zero, zero_mul, mul_zero,
        add_zero] at h2
      exact hs I _ h2
    | succ n ih =>
      have h2 := hq (n + 1)
      rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul] at h2
      exact hs I _ ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ ih)).1 h2)

end poly

/-! `Proj` -/
section proj
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

open HomogeneousLocalization in
lemma away_flat (m₀ : ℕ) (h : ∀ m, m₀ ≤ m → Module.Flat R (𝒜 m)) {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0))).Flat := by
  let alg : Algebra R (Away 𝒜 f) := ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0))).toAlgebra
  change Module.Flat R (Away 𝒜 f)
  have hsm : ∀ (r : R) (z : Away 𝒜 f), (@HSMul.hSMul R (Away 𝒜 f) _ (@instHSMul _ _ alg.toSMul) r z).val = algebraMap A (Localization.Away f) (algebraMap R A r) * z.val := by
    intro r z
    change (fromZeroRingHom 𝒜 (Submonoid.powers f) (algebraMap R (𝒜 0) r) * z).val = _
    rw [val_mul]
    rfl
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → Away 𝒜 f), (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
    intro ι s g
    exact map_sum (algebraMap (Away 𝒜 f) (Localization.Away f)) g s
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l r x hx
  obtain ⟨N, hN, hNm⟩ := ((Filter.eventually_all.2 fun i => Away.eventually_smul_mem hf (x i)).and
    (Filter.eventually_ge_atTop m₀)).exists
  choose b hb hbx using hN
  have hx' : algebraMap A (Localization.Away f) (∑ i, algebraMap R A (r i) * b i) = 0 := by
    rw [map_sum]
    have := congrArg HomogeneousLocalization.val hx
    rw [hsum, val_zero] at this
    have h2 := congrArg (fun z => f ^ N • z) this
    simp only [smul_zero, Finset.smul_sum, hsm] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hbx, mul_smul_comm]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 hx'
  simp only at hk
  have hcm : ∀ i, f ^ k * b i ∈ 𝒜 ((k + N) • d) := fun i => by
    rw [add_smul]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) (hb i)
  have hflat : Module.Flat R (𝒜 ((k + N) • d)) := h _ (by
    rw [smul_eq_mul]; nlinarith [Nat.le_mul_of_pos_right (k + N) hd])
  have hrel : ∑ i, r i • (⟨f ^ k * b i, hcm i⟩ : 𝒜 ((k + N) • d)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Submodule.coe_zero, Algebra.smul_def]
    rw [← hk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨n, a, y, h1, h2⟩ := Module.Flat.iff_forall_isTrivialRelation.1 hflat hrel
  refine ⟨n, a, fun j => Away.mk 𝒜 hf (k + N) (y j) (y j).2, fun i => ?_, h2⟩
  apply HomogeneousLocalization.val_injective
  rw [hsum]
  have hu : IsUnit (algebraMap A (Localization.Away f) (f ^ (k + N))) :=
    IsLocalization.map_units _ (⟨f ^ (k + N), k + N, rfl⟩ : Submonoid.powers f)
  apply hu.mul_left_cancel
  have e1 : algebraMap A (Localization.Away f) (f ^ (k + N)) * (x i).val =
      algebraMap A (Localization.Away f) (f ^ k * b i) := by
    rw [map_mul, hbx, pow_add, map_mul, Algebra.smul_def, mul_assoc]
  have e2 : ∀ j, algebraMap A (Localization.Away f) (f ^ (k + N)) * (Away.mk 𝒜 hf (k + N) (y j) (y j).2).val =
      algebraMap A (Localization.Away f) (y j) := by
    intro j
    rw [Away.val_mk, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [e1, Finset.mul_sum]
  have h3 := congrArg (fun z : 𝒜 ((k + N) • d) => algebraMap A (Localization.Away f) z) (h1 i)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, Algebra.smul_def, map_mul] at h3
  rw [map_mul, h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsm, mul_left_comm, e2]

lemma gen {P : MorphismProperty Scheme.{0}} {Q : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance

lemma flat_source : IsZariskiLocalAtSource (@Flat.{0}) := gen (Q := @RingHom.Flat.{0, 0})

lemma chart_flat (m₀ : ℕ) (h : ∀ m, m₀ ≤ m → Module.Flat R (𝒜 m)) {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    Flat (Proj.awayι 𝒜 f hf hd ≫ structureMap 𝒜) := by
  have e : Proj.awayι 𝒜 f hf hd ≫ structureMap 𝒜 = Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0)))) := by
    unfold structureMap
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]; rfl
  rw [e, Flat.SpecMap_iff]
  exact away_flat 𝒜 m₀ h hd hf

lemma proj_flat (m₀ : ℕ) (h : ∀ m, m₀ ≤ m → Module.Flat R (𝒜 m)) : Flat (structureMap 𝒜) :=
  (@IsZariskiLocalAtSource.iff_of_openCover _ flat_source _ _ _ (Proj.affineOpenCover 𝒜).openCover).2
    fun i => chart_flat 𝒜 m₀ h i.1.pos i.2.2

end proj

end MO373955

open OMA.S_mo_373955_c2 MO373955 in
theorem OMA.solution : type_of% @OMA.S_mo_373955_c2.main :=
  ⟨fun _ _ _ _ _ 𝒜 _ m₀ h => proj_flat 𝒜 m₀ h, fun _ _ _ _ _ _ s t h => charts s t h⟩
