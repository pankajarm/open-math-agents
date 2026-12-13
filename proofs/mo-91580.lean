import OMAStatements.S_mo_91580
import Mathlib.Tactic

open OMA.S_mo_91580

theorem w22a_stab_iff {K : Type} [Field K] {n : ℕ} (U : Submodule K (Fin n → K))
    (t : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    t ∈ stabSubspace U ↔ ∀ x, (t.symm x ∈ U ↔ x ∈ U) := by
  show U.map t.toLinearMap = U ↔ _
  constructor
  · intro h x
    have := Submodule.mem_map_equiv (p := U) (e := t) (x := x)
    rw [h] at this
    exact this.symm
  · intro h
    ext x
    rw [Submodule.mem_map_equiv]
    exact h x

theorem w22a_conj_symm {K : Type} [Field K] {n : ℕ} (g t : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (x : Fin n → K) : (g * t * g⁻¹).symm x = g (t.symm (g.symm x)) := rfl

theorem w22a_part2 (K : Type) [Field K] (n : ℕ) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (U : Submodule K (Fin n → K)) :
    Subgroup.map (MulAut.conj g).toMonoidHom (diagTorus K n) ≤ stabSubspace U ↔
      diagTorus K n ≤ stabSubspace (U.comap g.toLinearMap) := by
  constructor
  · intro h t ht
    have h1 := h ⟨t, ht, rfl⟩
    rw [w22a_stab_iff] at h1 ⊢
    intro y
    have := h1 (g y)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe]
    rw [w22a_conj_symm, LinearEquiv.symm_apply_apply] at this
    exact this
  · rintro h _ ⟨t, ht, rfl⟩
    have h1 := h ht
    rw [w22a_stab_iff] at h1 ⊢
    intro x
    have := h1 (g.symm x)
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [w22a_conj_symm]
    exact this

theorem w22a_mem_coord {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) (v : Fin n → K) :
    v ∈ coordSubspace K I ↔ ∀ i, i ∉ I → v i = 0 := Iff.rfl

theorem w22a_single_mem {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    (Pi.single i (1 : K) : Fin n → K) ∈ coordSubspace K I ↔ i ∈ I := by
  rw [w22a_mem_coord]
  constructor
  · intro h
    by_contra hi
    have := h i hi
    simp at this
  · intro hi j hj
    have : j ≠ i := fun e => hj (e ▸ hi)
    simp [this]

theorem w22a_coord_le {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n))
    (W : Submodule K (Fin n → K)) (h : ∀ i ∈ I, (Pi.single i (1 : K) : Fin n → K) ∈ W) :
    coordSubspace K I ≤ W := by
  intro v hv
  rw [w22a_mem_coord] at hv
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : i ∈ I
  · have : (Pi.single i (v i) : Fin n → K) = v i • (Pi.single i (1 : K) : Fin n → K) := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this]
    exact W.smul_mem _ (h i hi)
  · rw [hv i hi, Pi.single_zero]
    exact W.zero_mem

theorem w22a_coord_le_iff {K : Type} [Field K] {n : ℕ} (I J : Finset (Fin n)) :
    coordSubspace K I ≤ coordSubspace K J ↔ I ⊆ J := by
  constructor
  · intro h i hi
    exact (w22a_single_mem (K := K) J i).1 (h ((w22a_single_mem I i).2 hi))
  · intro h
    exact w22a_coord_le I _ (fun i hi => (w22a_single_mem J i).2 (h hi))

theorem w22a_coord_inj {K : Type} [Field K] {n : ℕ} : Function.Injective (coordSubspace K (n := n)) := by
  intro I J h
  exact Finset.Subset.antisymm ((w22a_coord_le_iff I J).1 h.le) ((w22a_coord_le_iff J I).1 h.ge)

theorem w22a_coord_empty {K : Type} [Field K] {n : ℕ} : coordSubspace K (∅ : Finset (Fin n)) = ⊥ := by
  ext v
  rw [w22a_mem_coord, Submodule.mem_bot]
  constructor
  · intro h; funext i; exact h i (Finset.notMem_empty i)
  · rintro rfl i _; rfl

theorem w22a_coord_univ {K : Type} [Field K] {n : ℕ} : coordSubspace K (Finset.univ : Finset (Fin n)) = ⊤ := by
  ext v
  rw [w22a_mem_coord]
  simp

theorem w22a_torus_le_coord {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) :
    diagTorus K n ≤ stabSubspace (coordSubspace K I) := by
  rintro t ⟨d, hd⟩
  rw [w22a_stab_iff]
  intro x
  have key : ∀ i, t.symm x i = ((d i)⁻¹ : Kˣ) * x i := by
    intro i
    have h := hd (t.symm x) i
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  simp only [w22a_mem_coord, key]
  constructor
  · intro h i hi
    have := h i hi
    simpa using this
  · intro h i hi
    rw [h i hi, mul_zero]

theorem w22a_torus_stab_coord {K : Type} [Field K] (hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1) {n : ℕ}
    (U : Submodule K (Fin n → K)) (h : diagTorus K n ≤ stabSubspace U) :
    ∃ I : Finset (Fin n), U = coordSubspace K I := by
  classical
  obtain ⟨c, hc0, hc1⟩ := hK
  refine ⟨Finset.univ.filter (fun i => ∃ v ∈ U, v i ≠ 0), le_antisymm ?_ ?_⟩
  · intro v hv i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_not] at hi
    exact hi v hv
  · apply w22a_coord_le
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨v, hv, hvi⟩ := hi
    let D : Fin n → Kˣ := fun j => if j = i then Units.mk0 c hc0 else 1
    let t : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      LinearEquiv.piCongrRight (fun j => LinearEquiv.smulOfNeZero K K (D j : K) (D j).ne_zero)
    have ht : t ∈ diagTorus K n := ⟨D, fun v j => by
      simp [t, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply]⟩
    have htv : t v ∈ U := by
      have := (w22a_stab_iff U t).1 (h ht) (t v)
      rw [LinearEquiv.symm_apply_apply] at this
      exact this.1 hv
    have hdiff : t v - v = Pi.single i ((c - 1) * v i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [t, D, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply]
        ring
      · simp [t, D, hj, LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply]
    have hmem : (Pi.single i ((c - 1) * v i) : Fin n → K) ∈ U := hdiff ▸ U.sub_mem htv hv
    have hne : (c - 1) * v i ≠ 0 := mul_ne_zero (sub_ne_zero.2 hc1) hvi
    have : (Pi.single i (1 : K) : Fin n → K) =
        ((c - 1) * v i)⁻¹ • (Pi.single i ((c - 1) * v i) : Fin n → K) := by
      rw [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hne]
    rw [this]
    exact U.smul_mem _ hmem

theorem w22a_part1 (K : Type) [Field K] (hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (n : ℕ) :
      (∀ U : Submodule K (Fin n → K), U ≠ ⊥ → U ≠ ⊤ →
        (diagTorus K n ≤ stabSubspace U ↔
          ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ U = coordSubspace K I)) ∧
      Function.Injective (coordSubspace K (n := n)) ∧
      (1 ≤ n →
        ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun I => I.Nonempty ∧ I ≠ Finset.univ)).card = 2 ^ n - 2) := by
  refine ⟨fun U hbot htop => ⟨fun h => ?_, ?_⟩, w22a_coord_inj, fun hn => ?_⟩
  · obtain ⟨I, rfl⟩ := w22a_torus_stab_coord hK U h
    refine ⟨I, ?_, ?_, rfl⟩
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hbot w22a_coord_empty
    · rintro rfl
      exact htop w22a_coord_univ
  · rintro ⟨I, -, -, rfl⟩
    exact w22a_torus_le_coord I
  · have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset (Fin n)))) (fun I => I.Nonempty ∧ I ≠ Finset.univ)
    have h2 : (Finset.univ : Finset (Finset (Fin n))).filter
        (fun I => ¬ (I.Nonempty ∧ I ≠ Finset.univ)) = {∅, Finset.univ} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [Finset.nonempty_iff_ne_empty]
      tauto
    have h3 : ({∅, Finset.univ} : Finset (Finset (Fin n))).card = 2 := by
      rw [Finset.card_pair]
      intro h
      have : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← h] at this
      simp at this
    rw [h2, h3, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
    omega

theorem w22a_coord_eq_span {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) :
    coordSubspace K I =
      Submodule.span K (Set.range (fun i : I => (Pi.single (i : Fin n) (1 : K) : Fin n → K))) := by
  apply le_antisymm
  · apply w22a_coord_le
    intro i hi
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (w22a_single_mem I i).2 i.2

theorem w22a_finrank_coord {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank K (coordSubspace K I) = I.card := by
  rw [w22a_coord_eq_span]
  have hb : LinearIndependent K (fun i : I => (Pi.single (i : Fin n) (1 : K) : Fin n → K)) := by
    have := (Pi.basisFun K (Fin n)).linearIndependent.comp (Subtype.val : I → Fin n)
      Subtype.val_injective
    convert this using 1
    funext i
    simp [Pi.basisFun_apply]
  rw [finrank_span_eq_card hb, Fintype.card_coe]

theorem w22a_perm_unique {n : ℕ} (σ σ' : Equiv.Perm (Fin n))
    (h : ∀ k : Fin (n + 1), Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1) =
      Finset.univ.filter (fun i : Fin n => (σ'.symm i).1 < k.1)) : σ = σ' := by
  have hs : σ.symm = σ'.symm := by
    ext i
    have h1 := congrArg (i ∈ ·) (h ⟨(σ.symm i).1 + 1, by omega⟩)
    have h2 := congrArg (i ∈ ·) (h ⟨(σ'.symm i).1 + 1, by omega⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at h1 h2
    have a1 := h1.1 (by omega)
    have a2 := h2.2 (by omega)
    omega
  have := congrArg Equiv.symm hs
  simpa using this

theorem w22a_part3 (K : Type) [Field K] (hK : ∃ c : K, c ≠ 0 ∧ c ≠ 1) (n : ℕ)
    (U : Fin (n + 1) → Submodule K (Fin n → K)) (hU : IsCompleteFlag U) :
    ((∀ k : Fin (n + 1), diagTorus K n ≤ stabSubspace (U k)) ↔
        ∃! σ : Equiv.Perm (Fin n), ∀ k : Fin (n + 1),
          U k = coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))) := by
  constructor
  · intro h
    choose I hI using fun k => w22a_torus_stab_coord hK (U k) (h k)
    have hmono : Monotone I := by
      intro a b hab
      have := hU.1 hab
      rw [hI a, hI b, w22a_coord_le_iff] at this
      exact this
    have hcard : ∀ k, (I k).card = k.1 := by
      intro k
      rw [← w22a_finrank_coord (K := K), ← hI k]
      exact hU.2 k
    have hstep : ∀ j : Fin n, ∃ a, I j.succ \ I j.castSucc = {a} := by
      intro j
      apply Finset.card_eq_one.1
      rw [Finset.card_sdiff_of_subset (hmono (Fin.castSucc_le_succ j)), hcard, hcard]
      simp
    choose τ hτ using hstep
    have hτmem : ∀ j, τ j ∈ I j.succ := by
      intro j
      have : τ j ∈ I j.succ \ I j.castSucc := by rw [hτ j]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.1 this).1
    have hτnot : ∀ j, τ j ∉ I j.castSucc := by
      intro j
      have : τ j ∈ I j.succ \ I j.castSucc := by rw [hτ j]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.1 this).2
    have hmemiff : ∀ j : Fin n, ∀ k : Fin (n + 1), τ j ∈ I k ↔ j.1 < k.1 := by
      intro j k
      constructor
      · intro hjk
        by_contra hlt
        have hle : k ≤ j.castSucc := by
          rw [Fin.le_def]; simp only [Fin.val_castSucc]; omega
        exact hτnot j (hmono hle hjk)
      · intro hlt
        have hle : j.succ ≤ k := by
          rw [Fin.le_def]; simp only [Fin.val_succ]; omega
        exact hmono hle (hτmem j)
    have hinj : Function.Injective τ := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := (hmemiff a b.castSucc).2 (by simpa using hlt)
        rw [hab] at h1
        exact hτnot b h1
      · have h1 := (hmemiff b a.castSucc).2 (by simpa using hlt)
        rw [← hab] at h1
        exact hτnot a h1
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
    have hσ : ∀ k : Fin (n + 1),
        U k = coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)) := by
      intro k
      rw [hI k]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : i = τ (σ.symm i) := (σ.apply_symm_apply i).symm
      conv_lhs => rw [this]
      exact hmemiff _ k
    refine ⟨σ, hσ, fun σ' hσ' => ?_⟩
    apply w22a_perm_unique
    intro k
    apply w22a_coord_inj (K := K)
    rw [← hσ' k, ← hσ k]
  · rintro ⟨σ, hσ, -⟩ k
    rw [hσ k]
    exact w22a_torus_le_coord _

theorem w22a_cover {K : Type} [Field K] {n : ℕ} {A B : Submodule K (Fin n → K)} (hAB : A ≤ B)
    (hdim : Module.finrank K B ≤ Module.finrank K A + 1) {x : Fin n → K} (hxB : x ∈ B)
    (hxA : x ∉ A) {y : Fin n → K} (hy : y ∈ B) : ∃ c : K, y - c • x ∈ A := by
  have hlt : A < A ⊔ Submodule.span K {x} := by
    refine lt_of_le_of_ne le_sup_left (fun h => hxA ?_)
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hle : A ⊔ Submodule.span K {x} ≤ B :=
    sup_le hAB (by rw [Submodule.span_le]; simpa using hxB)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have heq : A ⊔ Submodule.span K {x} = B :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega))
  rw [← heq] at hy
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using ha⟩

theorem w22a_part4 (K : Type) [Field K] (n : ℕ)
    (U V : Fin (n + 1) → Submodule K (Fin n → K)) (hU : IsCompleteFlag U)
    (hV : IsCompleteFlag V) :
    ∃ (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) (σ : Equiv.Perm (Fin n)),
      ∀ k : Fin (n + 1),
        U k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => i.1 < k.1))).map
          g.toLinearMap ∧
        V k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))).map
          g.toLinearMap := by
  classical
  have hV0 : V 0 = ⊥ := Submodule.finrank_eq_zero.1 (hV.2 0)
  have hVtop : V (Fin.last n) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hV.2, Module.finrank_fin_fun]; rfl)
  have hUlt : ∀ i : Fin n, ¬ (U i.succ ≤ U i.castSucc) := by
    intro i h
    have := Submodule.finrank_mono h
    rw [hU.2, hU.2] at this
    simp at this
  have hex : ∀ i : Fin n, ∃ m, ∃ hm : m < n,
      ¬ (U i.succ ⊓ V ⟨m + 1, by omega⟩ ≤ U i.castSucc) := by
    intro i
    have hi := i.isLt
    refine ⟨n - 1, by omega, ?_⟩
    have : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp; omega
    rw [this, hVtop, inf_top_eq]
    exact hUlt i
  let π : Fin n → Fin n := fun i => ⟨Nat.find (hex i), (Nat.find_spec (hex i)).1⟩
  have K1 : ∀ i : Fin n, ∀ j : Fin (n + 1), j.1 ≤ (π i).1 → U i.succ ⊓ V j ≤ U i.castSucc := by
    intro i j hj
    rcases j with ⟨j, hjlt⟩
    cases j with
    | zero =>
      have : (⟨0, hjlt⟩ : Fin (n + 1)) = 0 := rfl
      rw [this, hV0, inf_bot_eq]
      exact bot_le
    | succ m =>
      have hm : m < Nat.find (hex i) := by
        have : (π i).1 = Nat.find (hex i) := rfl
        simp only at hj
        omega
      have := Nat.find_min (hex i) hm
      push Not at this
      exact this (by omega)
  have K2 : ∀ i : Fin n, ∃ x, x ∈ U i.succ ⊓ V (π i).succ ∧ x ∉ U i.castSucc := by
    intro i
    obtain ⟨_, h⟩ := Nat.find_spec (hex i)
    obtain ⟨x, hx, hx'⟩ := SetLike.not_le_iff_exists.1 h
    exact ⟨x, hx, hx'⟩
  choose bb hbb using K2
  have hbU : ∀ i, bb i ∈ U i.succ := fun i => (Submodule.mem_inf.1 (hbb i).1).1
  have hbV : ∀ i, bb i ∈ V (π i).succ := fun i => (Submodule.mem_inf.1 (hbb i).1).2
  have hbn : ∀ i, bb i ∉ U i.castSucc := fun i => (hbb i).2
  have K3 : ∀ i, bb i ∉ V (π i).castSucc := by
    intro i hbi
    have := K1 i (π i).castSucc (by simp)
    exact hbn i (this (Submodule.mem_inf.2 ⟨hbU i, hbi⟩))
  have K4 : ∀ i i' : Fin n, i < i' → π i ≠ π i' := by
    intro i i' hii' heq
    have hbiU : bb i ∈ U i'.castSucc := by
      refine hU.1 ?_ (hbU i)
      rw [Fin.le_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hii'
    obtain ⟨c, hc⟩ := w22a_cover (hV.1 (Fin.castSucc_le_succ (π i)))
      (by rw [hV.2, hV.2]; simp) (hbV i) (K3 i) (y := bb i') (by rw [heq]; exact hbV i')
    have hmem : bb i' - c • bb i ∈ U i'.succ :=
      (U i'.succ).sub_mem (hbU i') ((U i'.succ).smul_mem c (hU.1 (Fin.castSucc_le_succ i') hbiU))
    have h2 := K1 i' (π i).castSucc (by rw [heq]; simp) (Submodule.mem_inf.2 ⟨hmem, hc⟩)
    have : bb i' ∈ U i'.castSucc := by
      have := (U i'.castSucc).add_mem h2 ((U i'.castSucc).smul_mem c hbiU)
      simpa using this
    exact hbn i' this
  have hπinj : Function.Injective π := by
    intro a a' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact K4 a a' hlt h
    · exact K4 a' a hlt h.symm
  have K5 : LinearIndependent K bb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    let s := Finset.univ.filter (fun i => g i ≠ 0)
    have hs : s.Nonempty := ⟨i0, by simp [s, hi0]⟩
    let m := s.max' hs
    have hm : g m ≠ 0 := (Finset.mem_filter.1 (s.max'_mem hs)).2
    have hgt : ∀ i, m < i → g i = 0 := by
      intro i hi
      by_contra h
      have : i ≤ m := s.le_max' i (by simp [s, h])
      exact absurd hi (not_lt.2 this)
    have hsplit : ∑ i, g i • bb i =
        g m • bb m + ∑ i ∈ Finset.univ.filter (fun i => i < m), g i • bb i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i < m), add_comm]
      congr 1
      rw [Finset.sum_eq_single m]
      · intro i hi hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have := hgt i (lt_of_le_of_ne hi (Ne.symm hne))
        simp [this]
      · intro h
        simp at h
    have hrest : ∑ i ∈ Finset.univ.filter (fun i => i < m), g i • bb i ∈ U m.castSucc := by
      apply Submodule.sum_mem
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      apply Submodule.smul_mem
      refine hU.1 ?_ (hbU i)
      rw [Fin.le_def]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hi
    have h3 : g m • bb m ∈ U m.castSucc := by
      have h0 : g m • bb m = -(∑ i ∈ Finset.univ.filter (fun i => i < m), g i • bb i) := by
        rw [hsplit] at hg
        exact eq_neg_of_add_eq_zero_left hg
      rw [h0]
      exact neg_mem hrest
    exact hbn m ((Submodule.smul_mem_iff _ hm).1 h3)
  let B := basisOfLinearIndependentOfCardEqFinrank' bb K5 (by simp)
  let g : (Fin n → K) ≃ₗ[K] (Fin n → K) := (Pi.basisFun K (Fin n)).equiv B (Equiv.refl _)
  have hg : ∀ i, g (Pi.single i 1) = bb i := by
    intro i
    rw [← Pi.basisFun_apply K (Fin n) i]
    simp only [g, Module.Basis.equiv_apply, Equiv.refl_apply, B,
      coe_basisOfLinearIndependentOfCardEqFinrank']
  let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj)).symm
  have hσ : ∀ i, σ.symm i = π i := fun i => rfl
  have hcard1 : ∀ k : Fin (n + 1), (Finset.univ.filter (fun i : Fin n => i.1 < k.1)).card = k.1 := by
    intro k
    rw [Fin.card_filter_val_lt]
    omega
  have hcard2 : ∀ k : Fin (n + 1),
      (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)).card = k.1 := by
    intro k
    refine Eq.trans ?_ (hcard1 k)
    apply Finset.card_bij (fun i _ => σ.symm i)
    · intro i hi
      simpa using hi
    · intro a _ a' _ h
      exact σ.symm.injective h
    · intro j hj
      exact ⟨σ j, by simpa using hj, by simp⟩
  refine ⟨g, σ, fun k => ⟨?_, ?_⟩⟩
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.map_le_iff_le_comap]
      apply w22a_coord_le
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, hg]
      refine hU.1 ?_ (hbU i)
      rw [Fin.le_def]
      simp only [Fin.val_succ]
      omega
    · rw [LinearEquiv.finrank_map_eq, w22a_finrank_coord, hcard1, hU.2]
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.map_le_iff_le_comap]
      apply w22a_coord_le
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ] at hi
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, hg]
      refine hV.1 ?_ (hbV i)
      rw [Fin.le_def]
      simp only [Fin.val_succ]
      omega
    · rw [LinearEquiv.finrank_map_eq, w22a_finrank_coord, hcard2, hV.2]

theorem OMA.solution : type_of% @OMA.S_mo_91580.main := by
  refine ⟨fun K _ hK n => w22a_part1 K hK n, fun K _ n g U => w22a_part2 K n g U,
    fun K _ hK n U hU => w22a_part3 K hK n U hU, fun K _ n U V hU hV => w22a_part4 K n U V hU hV⟩
