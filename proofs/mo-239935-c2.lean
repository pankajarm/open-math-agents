import OMAStatements.S_mo_239935_c2
import Mathlib

namespace SplitHol
open OMA.S_mo_239935_c2

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type}

lemma ne_bot (s : Split E ι) (i : ι) : s.V i ≠ ⊥ := by
  intro h
  obtain ⟨g, _, _, v, hv, hne⟩ := s.nontriv i
  rw [h, Submodule.mem_bot] at hv
  exact hne (by rw [hv, map_zero])

lemma V_inj (s : Split E ι) {i j : ι} (v : E) (hv : v ≠ 0) (hi : v ∈ s.V i) (hj : v ∈ s.V j) : i = j := by
  by_contra h
  have h1 := Submodule.isOrtho_iff_inner_eq.1 (s.orth i j h) v hi v hj
  exact hv (inner_self_eq_zero.1 h1)

lemma diff_mem (s : Split E ι) (i : ι) (g : E ≃ₗᵢ[ℝ] E) (hg : g ∈ s.G)
    (hfix : ∀ j, j ≠ i → ∀ v ∈ s.V j, g v = v) (w : E) : g w - w ∈ s.V i := by
  have hw : w ∈ ⨆ i, s.V i := by rw [s.span]; trivial
  refine Submodule.iSup_induction s.V (motive := fun w => g w - w ∈ s.V i) hw ?_ ?_ ?_
  · intro j v hv
    by_cases h : j = i
    · subst h; exact (s.V j).sub_mem (s.inv g hg j v hv) hv
    · rw [hfix j h v hv, sub_self]; exact zero_mem _
  · rw [map_zero, sub_zero]; exact zero_mem _
  · intro a b ha hb
    have : g (a + b) - (a + b) = (g a - a) + (g b - b) := by rw [map_add]; abel
    rw [this]; exact add_mem ha hb

/-- a vector fixed by all the partial groups is zero -/
lemma fixed_zero (s : Split E ι) (w : E)
    (h : ∀ i, ∀ g ∈ s.G, (∀ j, j ≠ i → ∀ v ∈ s.V j, g v = v) → g w = w) : w = 0 := by
  have key : ∀ i, ∀ u ∈ s.V i, inner ℝ w u = 0 := by
    intro i
    let S : Submodule ℝ E := Submodule.span ℝ
      {x | ∃ g ∈ s.G, (∀ j, j ≠ i → ∀ v ∈ s.V j, g v = v) ∧ ∃ u ∈ s.V i, x = g u - u}
    have hS : S ≤ s.V i := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, hf, u, hu, rfl⟩
      exact diff_mem s i g hg hf u
    have hSinv : ∀ k ∈ s.G, (∀ j, j ≠ i → ∀ v ∈ s.V j, k v = v) → ∀ u ∈ S, k u ∈ S := by
      intro k hk hkf u hu
      have : S ≤ S.comap (k.toLinearEquiv : E →ₗ[ℝ] E) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨g, hg, hf, u, hu, rfl⟩
        show k (g u - u) ∈ S
        have h1 : k (g u - u) = ((k * g) u - u) - (k u - u) := by
          rw [map_sub]; show _ = (k (g u) - u) - _; abel
        rw [h1]
        refine S.sub_mem (Submodule.subset_span ⟨k * g, s.G.mul_mem hk hg, ?_, u, hu, rfl⟩)
          (Submodule.subset_span ⟨k, hk, hkf, u, hu, rfl⟩)
        intro j hj v hv
        show k (g v) = v
        rw [hf j hj v hv, hkf j hj v hv]
      exact this hu
    have hSV : S = s.V i := by
      refine (s.irred i S hS hSinv).resolve_left fun hb => ?_
      obtain ⟨g, hg, hf, v, hv, hne⟩ := s.nontriv i
      have : g v - v ∈ S := Submodule.subset_span ⟨g, hg, hf, v, hv, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      exact hne (sub_eq_zero.1 this)
    intro u hu
    rw [← hSV] at hu
    have hle : S ≤ LinearMap.ker (innerₛₗ ℝ w) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, hf, u, hu, rfl⟩
      show inner ℝ w (g u - u) = 0
      have h2 : inner ℝ w (g u) = inner ℝ w u := by
        conv_lhs => rw [← h i g hg hf]
        exact g.inner_map_map w u
      rw [inner_sub_right, h2, sub_self]
    exact hle hu
  have hw : w ∈ ⨆ i, s.V i := by rw [s.span]; trivial
  have hk : (⨆ i, s.V i) ≤ LinearMap.ker (innerₛₗ ℝ w) := iSup_le fun i u hu => key i u hu
  have h3 : inner ℝ w w = (0 : ℝ) := hk hw
  exact inner_self_eq_zero.1 h3

/-- a nonzero invariant subspace contains a factor -/
lemma contains (s : Split E ι) (W : Submodule ℝ E) (hW : W ≠ ⊥) (hinv : ∀ g ∈ s.G, ∀ w ∈ W, g w ∈ W) :
    ∃ i, s.V i ≤ W := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  have h1 : ∃ i, ∃ g ∈ s.G, (∀ j, j ≠ i → ∀ v ∈ s.V j, g v = v) ∧ g w ≠ w := by
    by_contra hcon
    refine hw0 (fixed_zero s w fun i g hg hf => ?_)
    by_contra hne
    exact hcon ⟨i, g, hg, hf, hne⟩
  obtain ⟨i, g, hg, hf, hne⟩ := h1
  refine ⟨i, ?_⟩
  have h2 := s.irred i (s.V i ⊓ W) inf_le_left fun k hk _ u hu => ⟨s.inv k hk i u hu.1, hinv k hk u hu.2⟩
  have h3 : s.V i ⊓ W ≠ ⊥ := by
    intro hb
    have : g w - w ∈ s.V i ⊓ W := ⟨diff_mem s i g hg hf w, W.sub_mem (hinv g hg w hw) hw⟩
    rw [hb, Submodule.mem_bot] at this
    exact hne (sub_eq_zero.1 this)
  exact inf_eq_left.1 (h2.resolve_left h3)

lemma one_step (s : Split E ι) (t : Split F κ) (T : E ≃ₗᵢ[ℝ] F) (hT : Carries s t T) (i : ι) :
    ∃ j, ∀ v, v ∈ s.V i ↔ T v ∈ t.V j := by
  let W : Submodule ℝ F := (s.V i).comap (T.symm.toLinearEquiv : F →ₗ[ℝ] E)
  have hWm : ∀ w, w ∈ W ↔ T.symm w ∈ s.V i := fun w => Iff.rfl
  have hW : W ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (ne_bot s i)
    refine (Submodule.ne_bot_iff _).2 ⟨T v, ?_, ?_⟩
    · rw [hWm, T.symm_apply_apply]; exact hv
    · intro h; exact hv0 (T.injective (by rw [h, map_zero]))
  have hinv : ∀ g ∈ t.G, ∀ w ∈ W, g w ∈ W := by
    intro g hg w hw
    have h1 : (T.trans g).trans T.symm ∈ s.G := by
      rw [hT]
      have : (T.symm.trans ((T.trans g).trans T.symm)).trans T = g := by
        ext x; simp
      rw [this]; exact hg
    have h2 := s.inv _ h1 i _ ((hWm w).1 hw)
    rw [hWm]
    simpa using h2
  obtain ⟨j, hj⟩ := contains t W hW hinv
  refine ⟨j, ?_⟩
  let U : Submodule ℝ E := (t.V j).comap (T.toLinearEquiv : E →ₗ[ℝ] F)
  have hUm : ∀ v, v ∈ U ↔ T v ∈ t.V j := fun v => Iff.rfl
  have hUV : U ≤ s.V i := by
    intro v hv
    have := (hWm _).1 (hj ((hUm v).1 hv))
    rwa [T.symm_apply_apply] at this
  have h3 := s.irred i U hUV fun g hg _ u hu => by
    have := t.inv _ ((hT g).1 hg) j _ ((hUm u).1 hu)
    rw [hUm]
    simpa using this
  have h4 : U = s.V i := by
    refine h3.resolve_left fun hb => ?_
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (ne_bot t j)
    have : T.symm v ∈ U := by rw [hUm, T.apply_symm_apply]; exact hv
    rw [hb, Submodule.mem_bot] at this
    exact hv0 (T.symm.injective (by rw [this, map_zero]))
  intro v
  rw [← h4]
  exact hUm v

lemma carries_symm (s : Split E ι) (t : Split F κ) (T : E ≃ₗᵢ[ℝ] F) (hT : Carries s t T) : Carries t s T.symm := by
  intro g
  rw [hT]
  have : (T.symm.trans ((T.symm.symm.trans g).trans T.symm)).trans T = g := by
    ext x; simp
  rw [this]

lemma onto_of (T : E ≃ₗᵢ[ℝ] F) (U : Submodule ℝ E) (W : Submodule ℝ F) (h : ∀ v, v ∈ U ↔ T v ∈ W) :
    MapsOnto T U W := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (h v).1 hv
  · intro hw; exact ⟨T.symm w, (h _).2 (by rw [T.apply_symm_apply]; exact hw), T.apply_symm_apply w⟩

theorem perm (s : Split E ι) (t : Split F κ) (T : E ≃ₗᵢ[ℝ] F) (hT : Carries s t T) :
    ∃ σ : ι ≃ κ, ∀ i, MapsOnto T (s.V i) (t.V (σ i)) := by
  choose f hf using one_step s t T hT
  choose k hk using one_step t s T.symm (carries_symm s t T hT)
  refine ⟨⟨f, k, ?_, ?_⟩, fun i => onto_of T _ _ (hf i)⟩
  · intro i
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (ne_bot s i)
    have h1 := (hk (f i) (T v)).1 ((hf i v).1 hv)
    rw [T.symm_apply_apply] at h1
    exact V_inj s v hv0 h1 hv
  · intro j
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (ne_bot t j)
    have h1 := (hf (k j) (T.symm v)).1 ((hk j v).1 hv)
    rw [T.apply_symm_apply] at h1
    exact V_inj t v hv0 h1 hv

theorem conn [FiniteDimensional ℝ E] [Finite ι] (s : Split E ι) (B : Type) [TopologicalSpace B] [PreconnectedSpace B]
    (T : B → E ≃ₗᵢ[ℝ] E) (x₀ : B) (hc : ∀ v, Continuous fun x => T x v) (h0 : ∀ v, T x₀ v = v)
    (hT : ∀ x, Carries s s (T x)) (x : B) (i : ι) : MapsOnto (T x) (s.V i) (s.V i) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (ne_bot s i)
  let A : ι → Set B := fun j => {x | T x v ∈ s.V j}
  have hA : ∀ j, IsClosed (A j) := fun j =>
    (Submodule.closed_of_finiteDimensional (s.V j)).preimage (hc v)
  have hne : ∀ x, T x v ≠ 0 := fun x h => hv0 ((T x).injective (by rw [h, map_zero]))
  have hcompl : (A i)ᶜ = ⋃ j : {j // j ≠ i}, A j := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := one_step s s (T y) (hT y) i
      have h1 := (hj v).1 hv
      refine Set.mem_iUnion.2 ⟨⟨j, fun h => hy ?_⟩, h1⟩
      rw [← h]; exact h1
    · intro hy h1
      obtain ⟨⟨j, hj⟩, h2⟩ := Set.mem_iUnion.1 hy
      exact hj (V_inj s _ (hne y) h2 h1)
  have hopen : IsOpen (A i) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j => hA j
  have huniv : A i = Set.univ := IsClopen.eq_univ ⟨hA i, hopen⟩ ⟨x₀, by show T x₀ v ∈ s.V i; rw [h0]; exact hv⟩
  have hx : T x v ∈ s.V i := by
    have : x ∈ A i := by rw [huniv]; trivial
    exact this
  obtain ⟨j, hj⟩ := one_step s s (T x) (hT x) i
  have : j = i := V_inj s _ (hne x) ((hj v).1 hv) hx
  subst this
  exact onto_of _ _ _ hj

end

/-! the swap -/

abbrev P : Type := EuclideanSpace ℂ (Fin 2)

noncomputable def rot (u : Fin 2 → Circle) : P ≃ₗᵢ[ℝ] P :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => rotation (u i)

lemma rot_apply (u : Fin 2 → Circle) (z : P) (i : Fin 2) : rot u z i = (u i : ℂ) * z i := rfl

noncomputable def sw : P ≃ₗᵢ[ℝ] P := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.swap 0 1)

lemma sw_apply (z : P) (i : Fin 2) : sw z i = z (Equiv.swap 0 1 i) := by
  simp [sw, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

noncomputable def GG : Subgroup (P ≃ₗᵢ[ℝ] P) where
  carrier := Set.range rot
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u * v, ?_⟩
    ext z i
    show rot (u * v) z i = rot u (rot v z) i
    simp only [rot_apply, Pi.mul_apply, Circle.coe_mul, mul_assoc]
  one_mem' := by
    refine ⟨1, ?_⟩
    ext z i
    show rot 1 z i = z i
    simp [rot_apply]
  inv_mem' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨u⁻¹, ?_⟩
    rw [eq_inv_iff_mul_eq_one]
    ext z i
    show rot u⁻¹ (rot u z) i = z i
    simp only [rot_apply, Pi.inv_apply, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

def VV (i : Fin 2) : Submodule ℝ P where
  carrier := {z | ∀ j, j ≠ i → z j = 0}
  add_mem' := by
    intro a b ha hb j hj
    show a j + b j = 0
    rw [ha j hj, hb j hj, add_zero]
  zero_mem' := by intro j _; rfl
  smul_mem' := by
    intro c a ha j hj
    show c • a j = 0
    rw [ha j hj, smul_zero]

lemma mem_VV (i : Fin 2) (z : P) : z ∈ VV i ↔ ∀ j, j ≠ i → z j = 0 := Iff.rfl

noncomputable def sg (i : Fin 2) (c : ℂ) : P := EuclideanSpace.single i c

lemma sg_apply (i j : Fin 2) (c : ℂ) : sg i c j = if j = i then c else 0 := by
  unfold sg
  exact PiLp.single_apply 2 ℂ i c j

lemma sg_mem (i : Fin 2) (c : ℂ) : sg i c ∈ VV i := by
  intro j hj; rw [sg_apply, if_neg hj]

lemma eq_sg (i : Fin 2) (z : P) (hz : z ∈ VV i) : z = sg i (z i) := by
  ext j; rw [sg_apply]
  split_ifs with h
  · rw [h]
  · exact hz j h

/-- the quarter turn in the `i`-th factor -/
noncomputable def q (i : Fin 2) : Fin 2 → Circle := fun j => if j = i then Circle.exp (Real.pi / 2) else 1

lemma q_self (i : Fin 2) : ((q i i : Circle) : ℂ) = Complex.I := by
  simp only [q, if_true, Circle.coe_exp]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

lemma q_fix (i : Fin 2) : ∀ j, j ≠ i → ∀ v ∈ VV j, rot (q i) v = v := by
  intro j hj v hv
  ext k
  rw [rot_apply]
  by_cases hk : k = i
  · rw [hv k (by rw [hk]; exact hj.symm), mul_zero]
  · simp [q, hk]

noncomputable def SS : Split P (Fin 2) where
  V := VV
  G := GG
  orth := by
    intro i j hij
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [hv k (by rw [hk]; exact hij), inner_zero_right]
    · rw [hu k hk, inner_zero_left]
  span := by
    rw [eq_top_iff]
    intro z _
    have : z = sg 0 (z 0) + sg 1 (z 1) := by
      ext j
      show z j = sg 0 (z 0) j + sg 1 (z 1) j
      rw [sg_apply, sg_apply]
      fin_cases j <;> simp
    rw [this]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (sg_mem 0 _)) (Submodule.mem_iSup_of_mem 1 (sg_mem 1 _))
  inv := by
    rintro _ ⟨u, rfl⟩ i v hv j hj
    rw [rot_apply, hv j hj, mul_zero]
  irred := by
    intro i U hU hinv
    by_cases hb : U = ⊥
    · exact Or.inl hb
    right
    refine le_antisymm hU ?_
    obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hb
    have h1 := hinv (rot (q i)) ⟨_, rfl⟩ (q_fix i) z hz
    have hzi : z i ≠ 0 := by
      intro h; apply hz0; rw [eq_sg i z (hU hz), h]; ext j; rw [sg_apply]; simp
    intro w hw
    have h2 : w = (w i / z i).re • z + (w i / z i).im • rot (q i) z := by
      ext j
      show w j = (w i / z i).re • z j + (w i / z i).im • rot (q i) z j
      by_cases hj : j = i
      · subst hj
        rw [rot_apply, q_self, Complex.real_smul, Complex.real_smul]
        calc w j = (w j / z j) * z j := by field_simp
          _ = ((w j / z j).re + (w j / z j).im * Complex.I) * z j := by rw [Complex.re_add_im]
          _ = _ := by ring
      · rw [hw j hj, rot_apply, hU hz j hj]; simp
    rw [h2]
    exact U.add_mem (U.smul_mem _ hz) (U.smul_mem _ h1)
  nontriv := by
    intro i
    refine ⟨rot (q i), ⟨_, rfl⟩, q_fix i, sg i 1, sg_mem i 1, ?_⟩
    intro h
    have h1 := congrArg (fun z : P => z i) h
    simp only [rot_apply, q_self, sg_apply, if_true, mul_one] at h1
    have := congrArg Complex.re h1
    simp at this

theorem ex : ∃ (s : Split P (Fin 2)) (T : P ≃ₗᵢ[ℝ] P), Carries s s T ∧ ∀ i, ¬ MapsOnto T (s.V i) (s.V i) := by
  refine ⟨SS, sw, ?_, ?_⟩
  · have hss : ∀ z, sw (sw z) = z := by
      intro z; ext i; rw [sw_apply, sw_apply, Equiv.swap_apply_self]
    have hsym : ∀ z, sw.symm z = sw z := fun z => by rw [LinearIsometryEquiv.symm_apply_eq, hss]
    have key : ∀ u, (sw.symm.trans (rot u)).trans sw = rot (u ∘ Equiv.swap 0 1) := by
      intro u
      ext z i
      show sw (rot u (sw.symm z)) i = _
      rw [hsym, sw_apply, rot_apply, sw_apply, Equiv.swap_apply_self, rot_apply]
      rfl
    intro g
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, (key u).symm⟩
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ Equiv.swap 0 1, ?_⟩
      rw [← key, hu]
      ext z i
      show sw (sw (g (sw.symm (sw.symm z)))) i = g z i
      rw [hss, hsym, hsym, hss]
  · intro i h
    have h1 : sw (sg i 1) ∈ (VV i : Set P) := by
      have : sw (sg i 1) ∈ sw '' (VV i : Set P) := ⟨_, sg_mem i 1, rfl⟩
      rw [show sw '' (VV i : Set P) = VV i from h] at this
      exact this
    have hne : Equiv.swap (0 : Fin 2) 1 i ≠ i := by fin_cases i <;> decide
    have h2 := h1 _ hne
    rw [sw_apply, Equiv.swap_apply_self, sg_apply, if_pos rfl] at h2
    exact one_ne_zero h2

end SplitHol

theorem OMA.solution : type_of% @OMA.S_mo_239935_c2.main := by
  refine ⟨?_, ?_, SplitHol.ex⟩
  · intro E F _ _ _ _ ι κ s t T hT
    exact SplitHol.perm s t T hT
  · intro E _ _ _ ι _ s B _ _ T x₀ hc h0 hT x i
    exact SplitHol.conn s B T x₀ hc h0 hT x i
