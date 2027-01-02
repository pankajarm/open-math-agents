import OMAStatements.S_mo_355527_c2
import Mathlib

namespace Pmo_355527_c2
open OMA.S_mo_355527_c2

lemma ratker {ι κ : Type} [Fintype ι] (M : ι → κ → ℤ) (t : ι → ℝ)
    (ht : ∀ j, ∑ i, t i * (M i j : ℝ) = 0) :
    t ∈ Submodule.span ℝ {u : ι → ℝ | (∃ n : ι → ℤ, ∀ i, u i = n i) ∧
      ∀ j, ∑ i, u i * (M i j : ℝ) = 0} := by
  let β := Module.Basis.ofVectorSpace ℚ ℝ
  have hint : ∀ k, (fun i => ((β.repr (t i) k : ℚ) : ℝ)) ∈
      Submodule.span ℝ {u : ι → ℝ | (∃ n : ι → ℤ, ∀ i, u i = n i) ∧
      ∀ j, ∑ i, u i * (M i j : ℝ) = 0} := by
    intro k
    have h0 : ∀ j, ∑ i, (β.repr (t i) k) * (M i j : ℚ) = 0 := by
      intro j
      have h1 := congrArg (fun z => β.coord k z) (ht j)
      simp only [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : t i * (M i j : ℝ) = (M i j : ℚ) • t i := by
        rw [Rat.smul_def]; push_cast; ring
      rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
    let N : ℕ := ∏ i, (β.repr (t i) k).den
    have hN : (N : ℝ) ≠ 0 := by
      have : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (β.repr (t i) k).den_nz
      exact_mod_cast this
    have hmem : (fun i => (N : ℝ) * ((β.repr (t i) k : ℚ) : ℝ)) ∈
        {u : ι → ℝ | (∃ n : ι → ℤ, ∀ i, u i = n i) ∧ ∀ j, ∑ i, u i * (M i j : ℝ) = 0} := by
      constructor
      · have : ∀ i, ∃ n : ℤ, (N : ℝ) * ((β.repr (t i) k : ℚ) : ℝ) = n := by
          intro i
          obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (β.repr (t i) k).den) (Finset.mem_univ i)
          refine ⟨c * (β.repr (t i) k).num, ?_⟩
          have h2 := Rat.mul_den_eq_num (β.repr (t i) k)
          have h3 : (N : ℚ) * β.repr (t i) k = (c * (β.repr (t i) k).num : ℤ) := by
            change ((∏ i, (β.repr (t i) k).den : ℕ) : ℚ) * _ = _
            rw [hc]; push_cast; rw [← h2]; ring
          exact_mod_cast h3
        choose n hn using this
        exact ⟨n, hn⟩
      · intro j
        have h2 : ((∑ i, (β.repr (t i) k) * (M i j : ℚ) : ℚ) : ℝ) = 0 := by rw [h0 j]; simp
        push_cast at h2
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, h2, mul_zero]
    have := Submodule.smul_mem _ (N : ℝ)⁻¹ (Submodule.subset_span (R := ℝ) hmem)
    convert this using 1
    funext i
    simp [hN]
  classical
  let s : Finset _ := Finset.univ.biUnion fun i => (β.repr (t i)).support
  have : t = ∑ k ∈ s, (β k) • (fun i => ((β.repr (t i) k : ℚ) : ℝ)) := by
    funext i
    rw [Finset.sum_apply]
    conv_lhs => rw [← β.linearCombination_repr (t i), Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_subset (s₂ := s) (Finset.subset_biUnion_of_mem (fun i => (β.repr (t i)).support)
      (Finset.mem_univ i))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Rat.smul_def, Pi.smul_apply, smul_eq_mul, mul_comm]
    · intro k _ hk
      rw [Finsupp.notMem_support_iff.1 hk, zero_smul]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hint k)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Submodule ℤ V} {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

lemma im_zero {x : V} (h : ∀ y, (H x y).im = 0) : ∀ y, H x y = 0 := by
  intro y
  have h1 := h (Complex.I • y)
  rw [map_smul, smul_eq_mul, Complex.I_mul_im] at h1
  exact Complex.ext h1 (h y)

lemma rad {x : V} (hH : IsNefClass L H) (hx : (H x x).re = 0) : ∀ y, H x y = 0 := by
  obtain ⟨hs, hp, -⟩ := hH
  have key : ∀ y, (H x y).re = 0 := by
    intro y
    by_contra hne
    set a := (H x y).re with ha
    have hyx : (H y x).re = a := by rw [hs x y]; simp [ha]
    have h1 : ∀ t : ℝ, 0 ≤ 2 * t * a + (H y y).re := by
      intro t
      have h2 := hp ((t : ℂ) • x + y)
      have e : (H ((t : ℂ) • x + y) ((t : ℂ) • x + y)).re =
          t * t * (H x x).re + t * (H x y).re + t * (H y x).re + (H y y).re := by
        simp only [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, map_smul,
          smul_eq_mul, Complex.add_re, Complex.conj_ofReal, Complex.re_ofReal_mul, RingHom.id_apply]
        ring
      rw [e, hx, hyx, ← ha] at h2
      linarith
    have h3 := h1 (-((H y y).re + 1) / (2 * a))
    have h4 : 2 * (-((H y y).re + 1) / (2 * a)) * a = -((H y y).re + 1) := by field_simp
    linarith
  intro y
  have h1 := key (Complex.I • y)
  rw [map_smul, smul_eq_mul, Complex.I_mul_re] at h1
  exact Complex.ext (key y) (by simpa using h1)
end

theorem part1 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : IsNefClass L H) :
    ∃ (m : ℕ) (f : V →ₗ[ℂ] (Fin m → ℂ)) (H' : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ),
      Function.Surjective f ∧
      DiscreteTopology (L.map (f.restrictScalars ℤ)) ∧
      Submodule.span ℝ (L.map (f.restrictScalars ℤ) : Set (Fin m → ℂ)) = ⊤ ∧
      (∀ x, f x = 0 → x ∈ Submodule.span ℝ {y | y ∈ L ∧ f y = 0}) ∧
      IsAmpleClass (L.map (f.restrictScalars ℤ)) H' ∧
      (∀ x y, H x y = H' (f x) (f y)) ∧
      (m < Module.finrank ℂ V ↔ ¬ ∀ x, x ≠ 0 → 0 < (H x x).re) := by
  obtain ⟨hs, hp, hi⟩ := id hH
  let W : Submodule ℂ V := LinearMap.ker H
  have hW : ∀ x, x ∈ W ↔ ∀ y, H x y = 0 := fun x => by
    rw [LinearMap.mem_ker, LinearMap.ext_iff]; rfl
  let m := Module.finrank ℂ (V ⧸ W)
  let e : (V ⧸ W) ≃ₗ[ℂ] (Fin m → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [m])
  let f : V →ₗ[ℂ] (Fin m → ℂ) := e.toLinearMap ∘ₗ W.mkQ
  have hf : Function.Surjective f := e.surjective.comp W.mkQ_surjective
  have hf0 : ∀ x, f x = 0 ↔ x ∈ W := fun x => by simp [f]
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hg' : ∀ z, f (g z) = z := fun z => LinearMap.congr_fun hg z
  let H' : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ := (H.comp g).compl₂ g
  have hl : ∀ x x' y, f x = f x' → H x y = H x' y := by
    intro x x' y h
    have h1 : x - x' ∈ W := (hf0 _).1 (by rw [map_sub, h, sub_self])
    have h2 := (hW _).1 h1 y
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
  have hHH : ∀ x y, H x y = H' (f x) (f y) := by
    intro x y
    change _ = H (g (f x)) (g (f y))
    rw [hl x (g (f x)) y (hg' _).symm, hs y, hs (g (f y)), hl y (g (f y)) _ (hg' _).symm]
  have hnef : IsNefClass (L.map (f.restrictScalars ℤ)) H' := by
    refine ⟨fun x y => hs _ _, fun x => hp _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := hi x hx y hy
    exact ⟨n, by rw [← hn, hHH]; rfl⟩
  have hdef : ∀ z, z ≠ 0 → 0 < (H' z z).re := by
    intro z hz
    refine lt_of_le_of_ne (hp _) fun h => hz ?_
    rw [← hg' z]
    exact (hf0 _).2 ((hW _).2 (rad hH h.symm))
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hB : ∀ i, B i = b i := fun i => b.ofZLatticeBasis_apply ℝ L i
  have hBL : ∀ i, B i ∈ L := fun i => by rw [hB]; exact (b i).2
  have hE : ∀ x, (∀ i, (H x (B i)).im = 0) → ∀ y, H x y = 0 := by
    intro x hx
    refine im_zero fun y => ?_
    let φ : V →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ (H x).restrictScalars ℝ
    have : φ = 0 := B.ext fun i => hx i
    exact LinearMap.congr_fun this y
  refine ⟨m, f, H', hf, ?_, ?_, ?_, ⟨hnef, hdef⟩, hHH, ?_⟩
  · -- discreteness
    have hint : ∀ (z : L.map (f.restrictScalars ℤ)) i, ∃ n : ℤ, (H' z (f (B i))).im = n := fun z i =>
      hnef.2.2 _ z.2 _ ⟨_, hBL i, rfl⟩
    choose ψ hψ using hint
    refine DiscreteTopology.of_continuous_injective (f := ψ) ?_ ?_
    · refine continuous_pi fun i => Int.isClosedEmbedding_coe_real.continuous_iff.2 ?_
      have : (Int.cast ∘ fun z => ψ z i : _ → ℝ) = fun z => (H' z.1 (f (B i))).im :=
        funext fun z => (hψ z i).symm
      rw [this]
      let φ : (Fin m → ℂ) →ₗ[ℝ] ℝ :=
        { toFun := fun z => (H' z (f (B i))).im
          map_add' := fun z z' => by simp
          map_smul' := fun c z => by
            rw [← Complex.coe_smul, map_smulₛₗ]; simp }
      exact (φ.continuous_of_finiteDimensional).comp continuous_subtype_val
    · rintro ⟨z, x, hx, rfl⟩ ⟨z', x', hx', rfl⟩ h
      apply Subtype.ext
      change f x = f x'
      rw [← sub_eq_zero, ← map_sub, hf0, hW]
      refine hE _ fun i => ?_
      have h1 := hψ ⟨_, x, hx, rfl⟩ i
      have h2 := hψ ⟨_, x', hx', rfl⟩ i
      rw [h, ← h2] at h1
      change (H' (f x) (f (B i))).im = (H' (f x') (f (B i))).im at h1
      rw [← hHH, ← hHH] at h1
      rw [map_sub, LinearMap.sub_apply, Complex.sub_im, h1, sub_self]
  · -- spanning
    have h1 : Submodule.span ℝ (L : Set V) = ⊤ := IsZLattice.span_top
    have h2 := congrArg (Submodule.map (f.restrictScalars ℝ)) h1
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 (show Function.Surjective (f.restrictScalars ℝ) from hf)] at h2
    exact h2
  · intro x hx
    have hM : ∀ i j, ∃ n : ℤ, (H (B i) (B j)).im = n := fun i j => hi _ (hBL i) _ (hBL j)
    choose M hM using hM
    have im_sum : ∀ (u : _ → ℝ) j, (H (∑ i, u i • B i) (B j)).im = ∑ i, u i * (M i j : ℝ) := by
      intro u j
      rw [map_sum, LinearMap.sum_apply, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.coe_smul, map_smulₛₗ]
      simp [hM]
    have h1 := ratker M (fun i => B.repr x i) (fun j => by
      rw [← im_sum, B.sum_repr, (hW x).1 ((hf0 x).1 hx)]; rfl)
    have h2 := Submodule.mem_map_of_mem (f := (Fintype.linearCombination ℝ B)) h1
    rw [Submodule.map_span, Fintype.linearCombination_apply, B.sum_repr] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨u, ⟨⟨n, hn⟩, hu⟩, rfl⟩
    rw [Fintype.linearCombination_apply]
    refine ⟨?_, (hf0 _).2 ((hW _).2 (hE _ fun j => by rw [im_sum, hu j]))⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hn, Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (hBL i)
  · have hm : m + Module.finrank ℂ W = Module.finrank ℂ V := W.finrank_quotient_add_finrank
    have h1 : (∀ x, x ≠ 0 → 0 < (H x x).re) ↔ W = ⊥ := by
      constructor
      · intro h
        rw [eq_bot_iff]
        intro x hx
        by_contra h0
        have := h x h0
        rw [(hW x).1 hx] at this
        exact lt_irrefl _ this
      · intro h x hx
        refine lt_of_le_of_ne (hp _) fun h0 => hx ?_
        have : x ∈ W := (hW _).2 (rad hH h0.symm)
        rwa [h] at this
    rw [h1, ← Submodule.finrank_eq_zero (R := ℂ)]
    omega

theorem sol : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ),
    IsNefClass L H →
    (∃ (m : ℕ) (f : V →ₗ[ℂ] (Fin m → ℂ)) (H' : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →ₗ[ℂ] ℂ),
      Function.Surjective f ∧
      DiscreteTopology (L.map (f.restrictScalars ℤ)) ∧
      Submodule.span ℝ (L.map (f.restrictScalars ℤ) : Set (Fin m → ℂ)) = ⊤ ∧
      (∀ x, f x = 0 → x ∈ Submodule.span ℝ {y | y ∈ L ∧ f y = 0}) ∧
      IsAmpleClass (L.map (f.restrictScalars ℤ)) H' ∧
      (∀ x y, H x y = H' (f x) (f y)) ∧
      (m < Module.finrank ℂ V ↔ ¬ ∀ x, x ≠ 0 → 0 < (H x x).re)) ∧
    ((∀ W : Submodule ℂ V, (∀ x ∈ W, x ∈ Submodule.span ℝ {y | y ∈ L ∧ y ∈ W}) → W = ⊥ ∨ W = ⊤) →
      H = 0 ∨ ∀ x, x ≠ 0 → 0 < (H x x).re) := by
  intro V _ _ _ L _ _ H hH
  refine ⟨part1 V L H hH, fun hsimple => ?_⟩
  obtain ⟨m, f, H', -, -, -, hker, hH', hHH, -⟩ := part1 V L H hH
  rcases hsimple (LinearMap.ker f) (fun x hx => hker x hx) with h | h
  · right
    intro x hx
    rw [hHH]
    exact hH'.2 _ fun h0 => hx (by
      have : x ∈ LinearMap.ker f := h0
      rwa [h] at this)
  · left
    ext x y
    have : x ∈ LinearMap.ker f := by rw [h]; trivial
    rw [hHH, LinearMap.mem_ker.1 this]; simp
end Pmo_355527_c2


theorem OMA.solution : type_of% @OMA.S_mo_355527_c2.main := Pmo_355527_c2.sol
