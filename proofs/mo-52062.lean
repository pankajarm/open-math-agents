import OMAStatements.S_mo_52062
import Mathlib

namespace OMA.W221

open Cardinal Set

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma exists_perp (hV : 3 ≤ Module.finrank ℝ V) (w : Fin 2 → V) :
    ∃ b : V, b ≠ 0 ∧ ∀ i, inner ℝ (w i) b = 0 := by
  set K := Submodule.span ℝ (Set.range w)
  have h1 := K.finrank_add_finrank_orthogonal
  have h2 : Module.finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) w
    simp only [Fintype.card_fin] at this
    exact this
  have h3 : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨b, hb0, fun i => ?_⟩
  exact (Submodule.mem_orthogonal K b).1 hb (w i) (Submodule.subset_span ⟨i, rfl⟩)

lemma refl_formula (z v : V) :
    (ℝ ∙ z)ᗮ.reflection v = v - (2 * (inner ℝ z v / ‖z‖ ^ 2)) • z := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [neg_sub, mul_smul, two_smul, two_smul]

lemma key (hV : 3 ≤ Module.finrank ℝ V) (K : Set V) (hK : K.Finite) (v0 : V)
    (hn : ∀ u ∈ K, ‖u‖ = 1) (hv0 : ‖v0‖ = 1) (x : V) (hx : ‖x‖ = 1) (C : Set V)
    (hC : Cardinal.mk C < 𝔠) (h1 : x ∉ C) (h2 : -x ∉ C) :
    ∃ f : V ≃ₗᵢ[ℝ] V, f v0 = x ∧ ∀ u ∈ K, f u ∉ C := by
  set K' := {u ∈ K | u ≠ v0 ∧ u ≠ -v0} with hK'
  have hK'f : K'.Finite := hK.subset (fun u hu => hu.1)
  have : Finite K' := hK'f.to_subtype
  obtain ⟨a1, ha10, ha1⟩ := exists_perp hV ![v0, v0]
  have ha1' : inner ℝ v0 a1 = 0 := ha1 0
  obtain ⟨a, ha, hane⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (ι := Option K') (ℝ ∙ v0)ᗮ
    (fun i => match i with
      | none => innerₛₗ ℝ a1
      | some u => innerₛₗ ℝ (u : V)) (by
      intro i
      cases i with
      | none =>
        refine ⟨a1, ?_, ?_⟩
        · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact ha1'
        · simp [ha10]
      | some u =>
        obtain ⟨hu, hu1, hu2⟩ := u.2
        refine ⟨(u : V) - inner ℝ v0 (u : V) • v0, ?_, ?_⟩
        · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv0]; ring
        · have hu' := hn _ hu
          simp only [innerₛₗ_apply_apply]
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu',
            real_inner_comm]
          intro h0
          have h : 1 - inner ℝ v0 (u : V) ^ 2 = 0 := by
            rw [real_inner_comm (u : V) v0]; linear_combination h0
          have : inner ℝ v0 (u : V) = 1 ∨ inner ℝ v0 (u : V) = -1 := by
            have : (inner ℝ v0 (u : V) - 1) * (inner ℝ v0 (u : V) + 1) = 0 := by
              linear_combination -h
            rcases mul_eq_zero.1 this with h | h
            · left; linarith
            · right; linarith
          rcases this with h | h
          · exact hu1 ((inner_eq_one_iff_of_norm_eq_one hv0 hu').1 h).symm
          · have := (inner_eq_neg_one_iff_of_norm_eq_one hv0 hu').1 h
            exact hu2 (by rw [this, neg_neg]))
  have hav0 : inner ℝ v0 a = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 ha
  have ha0 : a ≠ 0 := by
    intro h; have := hane none; simp [h] at this
  have haK : ∀ u ∈ K', inner ℝ u a ≠ 0 := fun u hu => by
    have := hane (some ⟨u, hu⟩); simpa using this
  obtain ⟨b, hb0, hb⟩ := exists_perp hV ![v0, a]
  have hbv0 : inner ℝ v0 b = 0 := hb 0
  have hab : inner ℝ a b = 0 := hb 1
  -- reflections
  let z : ℝ → V := fun t => a + t • b
  let σ : ℝ → V ≃ₗᵢ[ℝ] V := fun t => (ℝ ∙ z t)ᗮ.reflection
  have hza : ∀ t, inner ℝ a (z t) = ‖a‖ ^ 2 := fun t => by
    simp [z, inner_add_right, inner_smul_right, hab]
  have hzb : ∀ t, inner ℝ b (z t) = t * ‖b‖ ^ 2 := fun t => by
    simp [z, inner_add_right, inner_smul_right, real_inner_comm a b, hab]
  have hσv0 : ∀ t, σ t v0 = v0 := fun t => by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [z, inner_add_left, inner_smul_left, real_inner_comm, hav0, hbv0]
  have hsub : ∀ (u y : V), u ∈ K' → ∀ t t', σ t u = y → σ t' u = y → t = t' := by
    intro u y hu t t' ht ht'
    by_cases huy : u = y
    · subst huy
      have e1 := (Submodule.reflection_eq_self_iff _).1 ht
      have e2 := (Submodule.reflection_eq_self_iff _).1 ht'
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at e1 e2
      simp only [z, inner_add_left, inner_smul_left] at e1 e2
      simp at e1 e2
      have hua := haK u hu
      rw [real_inner_comm] at hua
      by_contra hne
      have : (t - t') * inner ℝ b u = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.1 this with h | h
      · exact hne (by linarith)
      · apply hua; rw [h] at e1; linarith
    · rw [refl_formula] at ht ht'
      set c := 2 * (inner ℝ (z t) u / ‖z t‖ ^ 2)
      set c' := 2 * (inner ℝ (z t') u / ‖z t'‖ ^ 2)
      have e : c • z t = c' • z t' := by
        rw [← ht'] at ht
        have := congrArg (fun w => u - w) ht
        simpa using this
      have hc : c ≠ 0 := by
        intro hc; rw [hc, zero_smul, sub_zero] at ht; exact huy ht
      have ea := congrArg (fun w => inner ℝ a w) e
      have eb := congrArg (fun w => inner ℝ b w) e
      simp only [inner_smul_right, hza, hzb] at ea eb
      have hapos : ‖a‖ ^ 2 ≠ 0 := by positivity
      have hbpos : ‖b‖ ^ 2 ≠ 0 := by positivity
      have hcc : c = c' := mul_right_cancel₀ hapos ea
      rw [← hcc] at eb
      have := mul_left_cancel₀ hc eb
      exact mul_right_cancel₀ hbpos this
  -- the base reflection
  let g := (ℝ ∙ (v0 - x))ᗮ.reflection
  have hg : g v0 = x := Submodule.reflection_sub (by rw [hv0, hx])
  set C' := g ⁻¹' C
  have hC' : Cardinal.mk C' < 𝔠 := lt_of_le_of_lt (Cardinal.mk_preimage_of_injective _ _ g.injective) hC
  set Bad := {t : ℝ | ∃ u ∈ K', σ t u ∈ C'}
  have hBad : Cardinal.mk Bad < 𝔠 := by
    have hle : Cardinal.mk Bad ≤ Cardinal.mk (K' × C') := by
      let F : Bad → K' × C' := fun t =>
        (⟨t.2.choose, t.2.choose_spec.1⟩, ⟨σ t t.2.choose, t.2.choose_spec.2⟩)
      refine Cardinal.mk_le_of_injective (f := F) ?_
      intro t1 t2 h
      simp only [F, Prod.mk.injEq, Subtype.mk.injEq] at h
      apply Subtype.ext
      apply hsub t1.2.choose (σ t1 t1.2.choose) t1.2.choose_spec.1 t1 t2 rfl
      rw [h.2, ← h.1]
    refine lt_of_le_of_lt hle ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
      (lt_of_lt_of_le hK'f.lt_aleph0 Cardinal.aleph0_le_continuum) hC'
  have : ∃ t, t ∉ Bad := by
    by_contra h
    push Not at h
    have : Bad = Set.univ := eq_univ_of_forall h
    rw [this, Cardinal.mk_univ, Cardinal.mk_real] at hBad
    exact lt_irrefl _ hBad
  obtain ⟨t, ht⟩ := this
  refine ⟨(σ t).trans g, by simp [hσv0, hg], fun u hu huC => ?_⟩
  simp only [LinearIsometryEquiv.trans_apply] at huC
  by_cases e1 : u = v0
  · subst e1; rw [hσv0, hg] at huC; exact h1 huC
  by_cases e2 : u = -v0
  · subst e2; rw [map_neg, hσv0, map_neg, hg] at huC; exact h2 huC
  exact ht ⟨u, ⟨hu, e1, e2⟩, huC⟩


lemma card_le_c : Cardinal.mk V ≤ 𝔠 := by
  let e := (Module.finBasis ℝ V).equivFun
  rw [Cardinal.mk_congr e.toEquiv]
  simp only [Cardinal.mk_pi, Cardinal.mk_real, Cardinal.prod_const, Cardinal.mk_fin,
    Cardinal.lift_id]
  exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum

def Good (K : Set V) {T : Type} [LT T] (e : Metric.sphere (0 : V) 1 → T) (F : Set (Set V)) :
    Prop :=
  (∀ A ∈ F, ∃ f : V ≃ₗᵢ[ℝ] V, A = f '' K) ∧ F.PairwiseDisjoint id ∧
    ∀ A ∈ F, ∀ y : Metric.sphere (0 : V) 1,
      (∀ z : Metric.sphere (0 : V) 1, (z : V) ∈ A → e y < e z) → (y : V) ∈ ⋃₀ F

lemma partition (hV : 3 ≤ Module.finrank ℝ V) (K : Set V) (hK : K.Finite) (v0 : V)
    (hv0K : v0 ∈ K) (hn : ∀ u ∈ K, ‖u‖ = 1) (hneg : ∀ u ∈ K, -u ∈ K) :
    ∃ parts : Set (Set V), parts.PairwiseDisjoint id ∧ ⋃₀ parts = Metric.sphere 0 1 ∧
      ∀ s ∈ parts, ∃ f : V ≃ₗᵢ[ℝ] V, s = f '' K := by
  set S := Metric.sphere (0 : V) 1
  set T := (Cardinal.mk S).ord.ToType
  obtain ⟨e⟩ : Nonempty (S ≃ T) := Cardinal.eq.1 (by rw [Cardinal.mk_ord_toType])
  have hIio : ∀ i : T, Cardinal.mk (Set.Iio i) < Cardinal.mk S := fun i => by
    have h := Cardinal.mk_Iio_lt i (by simp [T])
    simpa [T] using h
  have hS : Cardinal.mk S ≤ 𝔠 := (Cardinal.mk_set_le S).trans card_le_c
  obtain ⟨M, hM⟩ := zorn_subset {F : Set (Set V) | Good K e F} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro A ⟨F, hF, hA⟩; exact (hc hF).1 A hA
    · rintro A ⟨F1, hF1, hA⟩ B ⟨F2, hF2, hB⟩ hAB
      rcases hch.total hF1 hF2 with h | h
      · exact (hc hF2).2.1 (h hA) hB hAB
      · exact (hc hF1).2.1 hA (h hB) hAB
    · rintro A ⟨F, hF, hA⟩ y hy
      obtain ⟨B, hB, hyB⟩ := (hc hF).2.2 A hA y hy
      exact ⟨B, ⟨F, hF, hB⟩, hyB⟩)
  obtain ⟨⟨hMcopy, hMdisj, hMcov⟩, hMmax⟩ := hM
  have hsub : ⋃₀ M ⊆ S := by
    rintro p ⟨A, hA, hp⟩
    obtain ⟨f, rfl⟩ := hMcopy A hA
    obtain ⟨u, hu, rfl⟩ := hp
    simp [S, hn u hu]
  refine ⟨M, hMdisj, Set.Subset.antisymm hsub ?_, hMcopy⟩
  by_contra hcon
  have hU : (e '' {y : S | (y : V) ∉ ⋃₀ M}).Nonempty := by
    rw [Set.not_subset] at hcon
    obtain ⟨p, hp, hpM⟩ := hcon
    exact ⟨e ⟨p, hp⟩, ⟨p, hp⟩, hpM, rfl⟩
  obtain ⟨m, ⟨x, hxU, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt _ hU
  have hxU' : (x : V) ∉ ⋃₀ M := hxU
  have hbelow : ∀ y : S, e y < e x → (y : V) ∈ ⋃₀ M := by
    intro y hy
    by_contra h
    exact hmin (e y) ⟨y, h, rfl⟩ hy
  -- M is small
  have hzB : ∀ B ∈ M, ∃ z : S, (z : V) ∈ B ∧ e z < e x := by
    intro B hB
    by_contra h
    push Not at h
    apply hxU'
    apply hMcov B hB x
    intro z hz
    rcases (h z hz).lt_or_eq with h' | h'
    · exact h'
    · exfalso; rw [e.injective h'.symm] at hz; exact hxU' ⟨B, hB, hz⟩
  have hMcard : Cardinal.mk M < 𝔠 := by
    have : Cardinal.mk M ≤ Cardinal.mk (Set.Iio (e x)) := by
      let F : M → Set.Iio (e x) := fun B => ⟨e (hzB B B.2).choose, (hzB B B.2).choose_spec.2⟩
      refine Cardinal.mk_le_of_injective (f := F) ?_
      intro B1 B2 h
      have h' := e.injective (Subtype.ext_iff.1 h)
      by_contra hne
      have hd := hMdisj B1.2 B2.2 (fun h2 => hne (Subtype.ext h2))
      have m1 := (hzB B1 B1.2).choose_spec.1
      have m2 := (hzB B2 B2.2).choose_spec.1
      rw [h'] at m1
      exact Set.disjoint_left.1 hd m1 m2
    exact lt_of_le_of_lt this (lt_of_lt_of_le (hIio _) hS)
  have hCcard : Cardinal.mk (⋃₀ M) < 𝔠 := by
    refine lt_of_le_of_lt (Cardinal.mk_sUnion_le M) ?_
    have : (⨆ s : M, Cardinal.mk (s : Set V)) ≤ Cardinal.mk K := by
      apply ciSup_le'
      intro s
      obtain ⟨f, hf⟩ := hMcopy s s.2
      rw [hf]; exact Cardinal.mk_image_le
    refine lt_of_le_of_lt (by gcongr) (b := Cardinal.mk M * Cardinal.mk K) ?_
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hMcard
      (lt_of_lt_of_le hK.lt_aleph0 Cardinal.aleph0_le_continuum)
  have hnegx : -(x : V) ∉ ⋃₀ M := by
    rintro ⟨B, hB, hxB⟩
    obtain ⟨f, rfl⟩ := hMcopy B hB
    obtain ⟨u, hu, hfu⟩ := hxB
    apply hxU'
    refine ⟨_, hB, -u, hneg u hu, ?_⟩
    rw [map_neg, hfu, neg_neg]
  have hxn : ‖(x : V)‖ = 1 := by simpa [S] using x.2
  obtain ⟨f, hfx, hfK⟩ := key hV K hK v0 hn (hn v0 hv0K) x hxn (⋃₀ M) hCcard hxU' hnegx
  have hAM : f '' K ∉ M := fun h => hxU' ⟨_, h, v0, hv0K, hfx⟩
  apply hAM
  have hgood : Good K e (insert (f '' K) M) := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rcases hA with rfl | hA
      · exact ⟨f, rfl⟩
      · exact hMcopy A hA
    · refine hMdisj.insert ?_
      intro B hB _
      rw [Set.disjoint_left]
      rintro p ⟨u, hu, rfl⟩ hpB
      exact hfK u hu ⟨B, hB, hpB⟩
    · intro A hA y hy
      rcases hA with rfl | hA
      · have : e y < e x := hy x ⟨v0, hv0K, hfx⟩
        obtain ⟨B, hB, hyB⟩ := hbelow y this
        exact ⟨B, Set.mem_insert_of_mem _ hB, hyB⟩
      · obtain ⟨B, hB, hyB⟩ := hMcov A hA y hy
        exact ⟨B, Set.mem_insert_of_mem _ hB, hyB⟩
  have := hMmax hgood (Set.subset_insert _ _)
  exact this (Set.mem_insert _ _)


omit [FiniteDimensional ℝ V] in
lemma small_partition (K : Set V) (v0 : V) (hv0K : v0 ∈ K) (hn : ∀ u ∈ K, ‖u‖ = 1)
    (hneg : ∀ u ∈ K, -u ∈ K) (H : ∀ u ∈ K, ∀ p ∈ K, p = u ∨ p = -u ∨ inner ℝ p u = 0)
    (H2 : ∀ u ∈ K, ∀ q : V, ‖q‖ = 1 → inner ℝ q u = 0 → q ∈ K) :
    ∃ parts : Set (Set V), parts.PairwiseDisjoint id ∧ ⋃₀ parts = Metric.sphere 0 1 ∧
      ∀ s ∈ parts, ∃ f : V ≃ₗᵢ[ℝ] V, s = f '' K := by
  have himg : ∀ k : V ≃ₗᵢ[ℝ] V, ∀ a ∈ K, k a ∈ K → k '' K ⊆ K := by
    rintro k a ha hka _ ⟨p, hp, rfl⟩
    rcases H a ha p hp with h | h | h
    · rw [h]; exact hka
    · rw [h, map_neg]; exact hneg _ hka
    · apply H2 _ hka
      · rw [LinearIsometryEquiv.norm_map]; exact hn p hp
      · rw [LinearIsometryEquiv.inner_map_map]; exact h
  refine ⟨{A | ∃ f : V ≃ₗᵢ[ℝ] V, A = f '' K}, ?_, ?_, fun s hs => hs⟩
  · rintro A ⟨f, rfl⟩ B ⟨h, rfl⟩ hAB
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hfb⟩
    apply hAB
    let k := f.trans h.symm
    have hk : k a = b := by simp [k, ← hfb]
    have h1 : k '' K ⊆ K := himg k a ha (hk ▸ hb)
    have h2 : k.symm '' K ⊆ K := himg k.symm b hb (by rw [← hk, LinearIsometryEquiv.symm_apply_apply]; exact ha)
    have hKK : k '' K = K := by
      refine Set.Subset.antisymm h1 ?_
      intro p hp
      exact ⟨k.symm p, h2 ⟨p, hp, rfl⟩, by simp⟩
    have : f '' K = h '' (k '' K) := by
      rw [Set.image_image]; congr 1; ext p; simp [k]
    rw [this, hKK]
  · apply Set.Subset.antisymm
    · rintro p ⟨A, ⟨f, rfl⟩, ⟨u, hu, rfl⟩⟩
      simp [hn u hu]
    · intro x hx
      have hxn : ‖x‖ = 1 := by simpa using hx
      refine ⟨_, ⟨(ℝ ∙ (v0 - x))ᗮ.reflection, rfl⟩, v0, hv0K, ?_⟩
      exact Submodule.reflection_sub (by rw [hn v0 hv0K, hxn])

open OMA.S_mo_52062 in
lemma cube_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ cube n) : -x ∈ cube n := by
  intro i
  rcases hx i with h | h
  · right; simp [h]
  · left; simp [h]

open OMA.S_mo_52062 in
lemma cube_norm {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ cube n) :
    ‖x‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have : ∀ i, ‖x i‖ ^ 2 = (n : ℝ)⁻¹ := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    rcases hx i with h | h <;> rw [h] <;>
      simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), Real.sqrt_one]

open OMA.S_mo_52062 in
lemma cube_finite (n : ℕ) : (cube n).Finite := by
  have hfin : (Set.pi Set.univ (fun _ : Fin n => ({(Real.sqrt n)⁻¹, -(Real.sqrt n)⁻¹} : Set ℝ))).Finite :=
    Set.Finite.pi (fun _ => Set.toFinite _)
  refine (hfin.preimage (f := fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ))
    (WithLp.ofLp_injective 2).injOn).subset ?_
  intro x hx i _
  rcases hx i with h | h
  · left; exact h
  · right; exact h

open OMA.S_mo_52062 in
lemma v0_mem (n : ℕ) : (WithLp.toLp 2 (fun _ : Fin n => (Real.sqrt n)⁻¹)) ∈ cube n := by
  intro i; left; rfl


open OMA.S_mo_52062 in
lemma H_two : ∀ u ∈ cube 2, ∀ p ∈ cube 2, p = u ∨ p = -u ∨ inner ℝ p u = 0 := by
  intro u hu p hp
  have r2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hi : inner ℝ p u = p 0 * u 0 + p 1 * u 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  simp only [cube, Nat.cast_ofNat] at hu hp
  rcases hu 0 with a | a <;> rcases hu 1 with b | b <;> rcases hp 0 with c | c <;>
    rcases hp 1 with d | d <;>
    first
    | (left; ext i; fin_cases i <;> simp [a, b, c, d]; done)
    | (right; left; ext i; fin_cases i <;> simp [a, b, c, d]; done)
    | (right; right; rw [hi, a, b, c, d]; ring)

open OMA.S_mo_52062 in
lemma H2_two : ∀ u ∈ cube 2, ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ = 1 → inner ℝ q u = 0 →
    q ∈ cube 2 := by
  intro u hu q hq hqu
  have r2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hn : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq q
    rw [hq, Fin.sum_univ_two] at this; linarith
  have hi : q 0 * u 0 + q 1 * u 1 = 0 := by
    have : inner ℝ q u = q 0 * u 0 + q 1 * u 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [← this]; exact hqu
  simp only [cube, Nat.cast_ofNat] at hu ⊢
  have hr : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have key : q 1 = q 0 ∨ q 1 = -q 0 := by
    rcases hu 0 with a | a <;> rcases hu 1 with b | b <;> rw [a, b] at hi
    · right; apply mul_right_cancel₀ hr; linarith
    · left; apply mul_right_cancel₀ hr; linarith
    · left; apply mul_right_cancel₀ hr; linarith
    · right; apply mul_right_cancel₀ hr; linarith
  have h0 : q 0 ^ 2 = (Real.sqrt 2)⁻¹ ^ 2 := by
    rw [r2]; rcases key with k | k <;> rw [k] at hn <;> nlinarith
  have h0' := sq_eq_sq_iff_eq_or_eq_neg.1 h0
  intro i
  fin_cases i
  · exact h0'
  · simp only [Fin.mk_one, Fin.isValue]
    rcases key with k | k <;> rw [k] <;> rcases h0' with h | h <;> rw [h] <;> simp

open OMA.S_mo_52062 in
lemma H_one : ∀ u ∈ cube 1, ∀ p ∈ cube 1, p = u ∨ p = -u ∨ inner ℝ p u = 0 := by
  intro u hu p hp
  simp only [cube, Nat.cast_one, Real.sqrt_one, inv_one] at hu hp
  rcases hu 0 with a | a <;> rcases hp 0 with c | c <;>
    first
    | (left; ext i; fin_cases i; simp [a, c]; done)
    | (right; left; ext i; fin_cases i; simp [a, c]; done)

open OMA.S_mo_52062 in
lemma H2_one : ∀ u ∈ cube 1, ∀ q : EuclideanSpace ℝ (Fin 1), ‖q‖ = 1 → inner ℝ q u = 0 →
    q ∈ cube 1 := by
  intro u hu q hq hqu
  exfalso
  have hn : q 0 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq q
    rw [hq, Fin.sum_univ_one] at this; linarith
  have hi : q 0 * u 0 = 0 := by
    have : inner ℝ q u = q 0 * u 0 := by
      simp [PiLp.inner_apply, mul_comm]
    rw [← this]; exact hqu
  simp only [cube, Nat.cast_one, Real.sqrt_one, inv_one] at hu
  rcases hu 0 with a | a <;> rw [a] at hi <;> nlinarith

end OMA.W221

open OMA.S_mo_52062 OMA.W221 in
theorem OMA.solution : type_of% @OMA.S_mo_52062.main := by
  intro n hn
  have conv : ∀ parts : Set (Set (EuclideanSpace ℝ (Fin n))),
      (∀ s ∈ parts, ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        s = f '' cube n) →
      ∀ s ∈ parts, ∃ f : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
        s = f '' cube n := by
    intro parts h s hs
    obtain ⟨f, hf⟩ := h s hs
    exact ⟨f.toIsometryEquiv, by simpa using hf⟩
  have hn1 : ∀ u ∈ cube n, ‖u‖ = 1 := cube_norm hn
  have hneg : ∀ u ∈ cube n, -u ∈ cube n := cube_neg
  by_cases h3 : 3 ≤ n
  · obtain ⟨parts, h1, h2, h4⟩ := partition (V := EuclideanSpace ℝ (Fin n))
      (by simpa using h3) (cube n) (cube_finite n) _ (v0_mem n) hn1 hneg
    exact ⟨parts, h1, h2, conv parts h4⟩
  · have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl
    · obtain ⟨parts, h1, h2, h4⟩ := small_partition (cube 1) _ (v0_mem 1) hn1 hneg H_one H2_one
      exact ⟨parts, h1, h2, conv parts h4⟩
    · obtain ⟨parts, h1, h2, h4⟩ := small_partition (cube 2) _ (v0_mem 2) hn1 hneg H_two H2_two
      exact ⟨parts, h1, h2, conv parts h4⟩
