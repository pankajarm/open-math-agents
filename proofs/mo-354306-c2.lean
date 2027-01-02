import OMAStatements.S_mo_354306_c2

/-!
# Proof of `mo-354306-c2` (Tensor-indecomposable modules — complete edition)

Credit: @pankajarm; reusing the 1-vertex counterexample of @Aryan-Poonacha (PR 87478) and
@adamwoodland-personal (PR 212400) for the first conjunct.
-/

open OMA.S_mo_354306_c2

section Helpers

private lemma exists_dual_ne_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : ∃ f : Module.Dual K V, f v ≠ 0 := by
  let B := Module.Basis.ofVectorSpace K V
  have hrepr : B.repr v ≠ 0 := by
    intro h0
    exact hv ((B.repr.map_eq_zero_iff).mp h0)
  have hex : ∃ i, B.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  exact ⟨(Finsupp.lapply i).comp B.repr.toLinearMap, hi⟩

private lemma tmul_ne_zero {K X Y : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    {x : X} {y : Y} (hx : x ≠ 0) (hy : y ≠ 0) :
    TensorProduct.tmul K x y ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_dual_ne_zero (K := K) hx
  obtain ⟨g, hg⟩ := exists_dual_ne_zero (K := K) hy
  intro h0
  let φ : TensorProduct K X Y →ₗ[K] K :=
    (LinearMap.mul' K K).comp (TensorProduct.map f g)
  have hval : φ (TensorProduct.tmul K x y) = f x * g y := by
    simp [φ]
  rw [h0, map_zero] at hval
  exact mul_ne_zero hf hg hval.symm

private lemma path_eq_nil_of_length_zero {V : Type} [Quiver.{0} V] {i j : V}
    (p : Quiver.Path i j) (h0 : p.length = 0) :
    i = j ∧ HEq p (Quiver.Path.nil : Quiver.Path i i) := by
  cases p with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons _ _ => simp [Quiver.Path.length] at h0

private lemma exists_no_path_pair {n : ℕ} [Quiver.{0} (Fin n)] (hn : 2 ≤ n)
    (hacyc : ∀ (i : Fin n) (p : Quiver.Path i i), p.length = 0) :
    ∃ a b : Fin n, IsEmpty (Quiver.Path a b) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  by_cases h01 : Nonempty (Quiver.Path i₀ i₁)
  · refine ⟨i₁, i₀, ⟨fun r => ?_⟩⟩
    obtain ⟨p⟩ := h01
    have hlen := hacyc i₀ (p.comp r)
    rw [Quiver.Path.length_comp] at hlen
    have hp0 : p.length = 0 := by omega
    exact hne (path_eq_nil_of_length_zero p hp0).1
  · exact ⟨i₀, i₁, ⟨fun p => h01 ⟨p⟩⟩⟩

private lemma part1 :
    ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
        (n : ℕ) [Quiver.{0} (Fin n)], 0 < n →
      (∀ i j : Fin n, Relation.EqvGen (fun a b : Fin n => Nonempty (Quiver.Hom a b)) i j) →
      (∀ (i : Fin n) (p : Quiver.Path i i), p.length = 0) → presented K A n →
      (¬ tensorForm K A A (fun a b z w => w = a * z * b)) ∧
      (¬ tensorForm K A (Module.Dual K A) (fun a b z w => ∀ c : A, w c = z (b * c * a)))) :=
  fun h =>
    let _ : Quiver (Fin 1) := ⟨fun _ _ => Empty⟩
    have : Unique (Σ i j : Fin 1, Quiver.Path i j) :=
      ⟨⟨⟨0, 0, .nil⟩⟩, by rintro ⟨i, _, _ | ⟨_, ⟨⟩⟩⟩; fin_cases i; rfl⟩
    (h ℝ ℝ 1 one_pos (fun i j => Subsingleton.elim i j ▸ .refl _)
      (by rintro _ (_ | ⟨_, ⟨⟩⟩); rfl)
      (by
        delta presented Paths
        exact ⟨Finsupp.linearCombination ℝ 1, fun x => ⟨.single default x, by simp⟩,
          by simp, by simp,
          fun c hc p _ => by
            simpa [Finsupp.linearCombination_unique, Unique.eq_default p] using hc⟩)).1
      ⟨.of ℝ ℝ, .of ℝ ℝ, Algebra.lsmul _ _ _, Algebra.lsmul _ _ _,
        TensorProduct.lid _ _, by simp [mul_assoc]⟩

private lemma part2 (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (n : ℕ) [Quiver.{0} (Fin n)] (hn : 0 < n)
    (hacyc : ∀ (i : Fin n) (p : Quiver.Path i i), p.length = 0)
    (hpres : presented K A n) :
    (1 < Module.finrank K A ↔ 2 ≤ n) ∧
    (1 < Module.finrank K A →
      (¬ tensorForm K A A (fun a b z w => w = a * z * b)) ∧
      (¬ tensorForm K A (Module.Dual K A) (fun a b z w => ∀ c : A, w c = z (b * c * a)))) := by
  classical
  rcases hpres with ⟨q, hq_surj, _, hq_zero, hq_adm⟩
  let e : Fin n → A := fun i => q (Finsupp.single ⟨i, i, Quiver.Path.nil⟩ 1)
  have he_ne_zero : ∀ i : Fin n, e i ≠ 0 := by
    intro i hi
    let pi : Paths n := ⟨i, i, Quiver.Path.nil⟩
    have h1 := hq_adm (Finsupp.single pi 1) hi pi (by simp [pi, Quiver.Path.length])
    rw [Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hiff : 1 < Module.finrank K A ↔ 2 ≤ n := by
    constructor
    · intro hdim
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have huniq : Unique (Paths 1) :=
        { default := ⟨0, 0, Quiver.Path.nil⟩
          uniq := by
            rintro ⟨i, j, p⟩
            have hi : i = 0 := Subsingleton.elim i 0
            have hj : j = 0 := Subsingleton.elim j 0
            subst hi
            subst hj
            have h0 := hacyc 0 p
            have hp : p = Quiver.Path.nil := eq_of_heq (path_eq_nil_of_length_zero p h0).2
            subst hp
            rfl }
      let equivK : (Paths 1 →₀ K) ≃ₗ[K] K :=
        (Finsupp.linearEquivFunOnFinite K K (Paths 1)).trans
          (LinearEquiv.funUnique (Paths 1) K K)
      have hfdP : FiniteDimensional K (Paths 1 →₀ K) := equivK.symm.finiteDimensional
      have hfinP : Module.finrank K (Paths 1 →₀ K) = 1 := by
        rw [equivK.finrank_eq, Module.finrank_self]
      have hle : Module.finrank K A ≤ Module.finrank K (Paths 1 →₀ K) := by
        have htop : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hq_surj
        have := Submodule.finrank_mono (le_of_eq htop.symm)
        have hr := LinearMap.finrank_range_le q
        rw [finrank_top] at this
        exact le_trans this hr
      omega
    · intro hn2
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have hne : i₀ ≠ i₁ := by
        intro h
        have := congrArg Fin.val h
        simp [i₀, i₁] at this
      let v : Fin 2 → A := ![e i₀, e i₁]
      have hli : LinearIndependent K v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let p₀ : Paths n := ⟨i₀, i₀, Quiver.Path.nil⟩
        let p₁ : Paths n := ⟨i₁, i₁, Quiver.Path.nil⟩
        have hpne : p₀ ≠ p₁ := by
          intro h
          exact hne (congrArg Sigma.fst h)
        let c : Paths n →₀ K := Finsupp.single p₀ (g 0) + Finsupp.single p₁ (g 1)
        have hqc : q c = 0 := by
          have hsum : ∑ k : Fin 2, g k • v k = g 0 • e i₀ + g 1 • e i₁ := by
            simp [Fin.sum_univ_two, v]
          rw [hsum] at hg
          have hsingle : ∀ (p : Paths n) (a : K),
              Finsupp.single p a = a • Finsupp.single p (1 : K) := by
            intro p a
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          simp only [c, map_add, hsingle p₀ (g 0), hsingle p₁ (g 1), map_smul]
          exact hg
        have hg0 : g 0 = 0 := by
          have h0 := hq_adm c hqc p₀ (by simp [p₀, Quiver.Path.length])
          simpa [c, Finsupp.single_eq_of_ne hpne] using h0
        have hg1 : g 1 = 0 := by
          have h1 := hq_adm c hqc p₁ (by simp [p₁, Quiver.Path.length])
          simpa [c, Finsupp.single_eq_of_ne hpne.symm] using h1
        intro k
        fin_cases k
        · exact hg0
        · exact hg1
      have hcard := hli.fintype_card_le_finrank
      simp at hcard
      omega
  refine ⟨hiff, fun hdim => ?_⟩
  have hn2 : 2 ≤ n := hiff.mp hdim
  obtain ⟨a, b, hab⟩ := exists_no_path_pair hn2 hacyc
  have hvanish : ∀ z : A, e a * z * e b = 0 := by
    intro z
    obtain ⟨c, rfl⟩ := hq_surj z
    induction c using Finsupp.induction with
    | zero => simp
    | single_add p k c' _ _ ih =>
      rw [map_add, mul_add, add_mul, ih, add_zero]
      have hk : Finsupp.single p k = k • Finsupp.single p (1 : K) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hk, map_smul, mul_smul_comm, smul_mul_assoc]
      rcases p with ⟨i, j, γ⟩
      have hterm : e a * q (Finsupp.single ⟨i, j, γ⟩ 1) * e b = 0 := by
        by_cases hai : a = i
        · subst hai
          by_cases hjb : j = b
          · subst hjb
            exact False.elim (hab.false γ)
          · rw [mul_assoc, hq_zero a j b b γ Quiver.Path.nil hjb, mul_zero]
        · rw [hq_zero a a i j Quiver.Path.nil γ hai, zero_mul]
      rw [hterm, smul_zero]
  constructor
  · rintro ⟨X, Y, l, r, eIso, hact⟩
    have hl_ne : ∃ x : X, (l (e a)) x ≠ 0 := by
      by_contra hall
      push Not at hall
      let F : TensorProduct K X Y →ₗ[K] A :=
        (LinearMap.mulLeft K (e a)).comp eIso.toLinearMap
      have hF : F = 0 := by
        apply TensorProduct.ext'
        intro x y
        change e a * eIso (TensorProduct.tmul K x y) = 0
        have h1 := hact (e a) 1 x y
        simp only [mul_one, hall x, TensorProduct.zero_tmul, map_zero] at h1
        exact h1.symm
      have h0 : F (eIso.symm 1) = 0 := by rw [hF]; rfl
      change e a * eIso (eIso.symm 1) = 0 at h0
      rw [LinearEquiv.apply_symm_apply, mul_one] at h0
      exact he_ne_zero a h0
    have hr_ne : ∃ y : Y, (r (MulOpposite.op (e b))) y ≠ 0 := by
      by_contra hall
      push Not at hall
      let F : TensorProduct K X Y →ₗ[K] A :=
        (LinearMap.mulRight K (e b)).comp eIso.toLinearMap
      have hF : F = 0 := by
        apply TensorProduct.ext'
        intro x y
        change eIso (TensorProduct.tmul K x y) * e b = 0
        have h1 := hact 1 (e b) x y
        simp only [one_mul, hall y, TensorProduct.tmul_zero, map_zero] at h1
        exact h1.symm
      have h0 : F (eIso.symm 1) = 0 := by rw [hF]; rfl
      change eIso (eIso.symm 1) * e b = 0 at h0
      rw [LinearEquiv.apply_symm_apply, one_mul] at h0
      exact he_ne_zero b h0
    obtain ⟨x, hx⟩ := hl_ne
    obtain ⟨y, hy⟩ := hr_ne
    have ht_ne : eIso (TensorProduct.tmul K ((l (e a)) x) ((r (MulOpposite.op (e b))) y)) ≠ 0 := by
      intro h0
      exact tmul_ne_zero hx hy ((map_eq_zero_iff eIso eIso.injective).mp h0)
    have ht_eq : eIso (TensorProduct.tmul K ((l (e a)) x) ((r (MulOpposite.op (e b))) y)) = 0 := by
      rw [hact (e a) (e b) x y, hvanish]
    exact ht_ne ht_eq
  · rintro ⟨X, Y, l, r, eIso, hact⟩
    have hl_ne : ∃ x : X, (l (e b)) x ≠ 0 := by
      by_contra hall
      push Not at hall
      let F : TensorProduct K X Y →ₗ[K] K :=
        (Module.Dual.eval K A (e b)).comp eIso.toLinearMap
      have hF : F = 0 := by
        apply TensorProduct.ext'
        intro x y
        change (eIso (TensorProduct.tmul K x y)) (e b) = 0
        have h1 := hact (e b) 1 x y 1
        simp only [one_mul, hall x, TensorProduct.zero_tmul, map_zero,
          LinearMap.zero_apply] at h1
        exact h1.symm
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := K) (he_ne_zero b)
      have h0 : F (eIso.symm φ) = 0 := by rw [hF]; rfl
      change (eIso (eIso.symm φ)) (e b) = 0 at h0
      rw [LinearEquiv.apply_symm_apply] at h0
      exact hφ h0
    have hr_ne : ∃ y : Y, (r (MulOpposite.op (e a))) y ≠ 0 := by
      by_contra hall
      push Not at hall
      let F : TensorProduct K X Y →ₗ[K] K :=
        (Module.Dual.eval K A (e a)).comp eIso.toLinearMap
      have hF : F = 0 := by
        apply TensorProduct.ext'
        intro x y
        change (eIso (TensorProduct.tmul K x y)) (e a) = 0
        have h1 := hact 1 (e a) x y 1
        simp only [mul_one, hall y, TensorProduct.tmul_zero, map_zero,
          LinearMap.zero_apply] at h1
        exact h1.symm
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := K) (he_ne_zero a)
      have h0 : F (eIso.symm φ) = 0 := by rw [hF]; rfl
      change (eIso (eIso.symm φ)) (e a) = 0 at h0
      rw [LinearEquiv.apply_symm_apply] at h0
      exact hφ h0
    obtain ⟨x, hx⟩ := hl_ne
    obtain ⟨y, hy⟩ := hr_ne
    have ht_ne : eIso (TensorProduct.tmul K ((l (e b)) x) ((r (MulOpposite.op (e a))) y)) ≠ 0 := by
      intro h0
      exact tmul_ne_zero hx hy ((map_eq_zero_iff eIso eIso.injective).mp h0)
    have ht_eq : eIso (TensorProduct.tmul K ((l (e b)) x) ((r (MulOpposite.op (e a))) y)) = 0 := by
      ext c
      rw [hact (e b) (e a) x y c, hvanish c, map_zero, LinearMap.zero_apply]
    exact ht_ne ht_eq

private lemma isCompl_range_ker_of_idem {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (P : W →ₗ[K] W) (hP : ∀ w, P (P w) = P w) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  constructor
  · rw [disjoint_iff]
    ext w
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨u, rfl⟩, h0⟩
      rw [hP] at h0
      exact h0
    · rintro rfl
      exact ⟨⟨0, map_zero P⟩, map_zero P⟩
  · rw [codisjoint_iff]
    ext w
    simp only [Submodule.mem_sup, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_top,
      iff_true]
    refine ⟨P w, ⟨w, rfl⟩, w - P w, ?_, add_sub_cancel _ _⟩
    rw [map_sub, hP, sub_self]

private lemma part3a (K A W : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup W] [Module K W]
    (lW : A →ₐ[K] Module.End K W) (rW : Aᵐᵒᵖ →ₐ[K] Module.End K W)
    (_hcomm : ∀ a b z, lW a (rW b z) = rW b (lW a z))
    (hdim : 1 < Module.finrank K A)
    (hlInd : IsIndecomposableAction lW)
    (hrInd : IsIndecomposableAction rW)
    (hfaith : Function.Injective lW ∨ Function.Injective rW) :
    ¬ tensorForm K A W (fun a b z w => w = lW a (rW (MulOpposite.op b) z)) := by
  rintro ⟨X, Y, l, r, eIso, hact⟩
  have hWnt : Nontrivial W := hlInd.1
  have hXnt : ∃ x₀ : X, x₀ ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨w₁, w₂, hne⟩ := hWnt
    have hzero : ∀ t : TensorProduct K X Y, t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [h x, TensorProduct.zero_tmul]
      | add t₁ t₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    apply hne
    calc
      w₁ = eIso (eIso.symm w₁) := (eIso.apply_symm_apply w₁).symm
      _ = eIso 0 := by rw [hzero (eIso.symm w₁)]
      _ = eIso (eIso.symm w₂) := by rw [hzero (eIso.symm w₂)]
      _ = w₂ := eIso.apply_symm_apply w₂
  have hYnt : ∃ y₀ : Y, y₀ ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨w₁, w₂, hne⟩ := hWnt
    have hzero : ∀ t : TensorProduct K X Y, t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [h y, TensorProduct.tmul_zero]
      | add t₁ t₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    apply hne
    calc
      w₁ = eIso (eIso.symm w₁) := (eIso.apply_symm_apply w₁).symm
      _ = eIso 0 := by rw [hzero (eIso.symm w₁)]
      _ = eIso (eIso.symm w₂) := by rw [hzero (eIso.symm w₂)]
      _ = w₂ := eIso.apply_symm_apply w₂
  obtain ⟨x₀, hx₀⟩ := hXnt
  obtain ⟨y₀, hy₀⟩ := hYnt
  have hleft_intertwine : ∀ (a : A) (t : TensorProduct K X Y),
      eIso ((TensorProduct.map (l a) LinearMap.id) t) = lW a (eIso t) := by
    intro a
    have heq : eIso.toLinearMap.comp (TensorProduct.map (l a) LinearMap.id) =
        (lW a).comp eIso.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change eIso (TensorProduct.tmul K ((l a) x) y) = lW a (eIso (TensorProduct.tmul K x y))
      have h1 := hact a 1 x y
      simp only [MulOpposite.op_one, map_one, Module.End.one_apply] at h1
      exact h1
    intro t
    exact LinearMap.congr_fun heq t
  have hright_intertwine : ∀ (b : A) (t : TensorProduct K X Y),
      eIso ((TensorProduct.map LinearMap.id (r (MulOpposite.op b))) t) =
        rW (MulOpposite.op b) (eIso t) := by
    intro b
    have heq : eIso.toLinearMap.comp (TensorProduct.map LinearMap.id (r (MulOpposite.op b))) =
        (rW (MulOpposite.op b)).comp eIso.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change eIso (TensorProduct.tmul K x ((r (MulOpposite.op b)) y)) =
        rW (MulOpposite.op b) (eIso (TensorProduct.tmul K x y))
      have h1 := hact 1 b x y
      simp only [map_one, Module.End.one_apply] at h1
      exact h1
    intro t
    exact LinearMap.congr_fun heq t
  have hY_span : ∀ y : Y, ∃ c : K, y = c • y₀ := by
    intro y
    by_contra hnot
    push Not at hnot
    let Y₁ : Submodule K Y := Submodule.span K {y₀}
    obtain ⟨Y₂, hcompl⟩ := Submodule.exists_isCompl Y₁
    let p : Y →ₗ[K] Y := Y₁.subtype.comp (Y₁.projectionOnto Y₂ hcompl)
    have hp_y₀ : p y₀ = y₀ := by
      have hy₀_mem : y₀ ∈ Y₁ := Submodule.subset_span (Set.mem_singleton y₀)
      change (Y₁.projectionOnto Y₂ hcompl (⟨y₀, hy₀_mem⟩ : Y₁) : Y) = y₀
      rw [Submodule.projectionOnto_apply_left hcompl ⟨y₀, hy₀_mem⟩]
    have hp_idem : ∀ u : Y, p (p u) = p u := by
      intro u
      change (Y₁.projectionOnto Y₂ hcompl (Y₁.projectionOnto Y₂ hcompl u : Y) : Y) =
        (Y₁.projectionOnto Y₂ hcompl u : Y)
      rw [Submodule.projectionOnto_apply_left hcompl]
    let y' : Y := y - p y
    have hy'_ne : y' ≠ 0 := by
      intro h0
      have hmem : p y ∈ Y₁ := (Y₁.projectionOnto Y₂ hcompl y).2
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact hnot c ((sub_eq_zero.mp h0).trans hc.symm)
    have hp_y' : p y' = 0 := by
      simp [y', map_sub, hp_idem]
    let P : W →ₗ[K] W :=
      eIso.toLinearMap.comp ((TensorProduct.map LinearMap.id p).comp eIso.symm.toLinearMap)
    have hP_idem : ∀ w : W, P (P w) = P w := by
      intro w
      change eIso ((TensorProduct.map LinearMap.id p)
        (eIso.symm (eIso ((TensorProduct.map LinearMap.id p) (eIso.symm w))))) =
        eIso ((TensorProduct.map LinearMap.id p) (eIso.symm w))
      rw [eIso.symm_apply_apply]
      congr 1
      have hcomp : (TensorProduct.map (LinearMap.id : X →ₗ[K] X) p).comp
            (TensorProduct.map (LinearMap.id : X →ₗ[K] X) p) =
          TensorProduct.map (LinearMap.id : X →ₗ[K] X) p := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp]
        congr 1
        ext u
        exact hp_idem u
      exact LinearMap.congr_fun hcomp (eIso.symm w)
    have hP_comm : ∀ (a : A) (w : W), lW a (P w) = P (lW a w) := by
      intro a w
      have h1 : lW a (P w) = eIso ((TensorProduct.map (l a) LinearMap.id)
          ((TensorProduct.map LinearMap.id p) (eIso.symm w))) :=
        (hleft_intertwine a _).symm
      have h2 : P (lW a w) = eIso ((TensorProduct.map LinearMap.id p)
          ((TensorProduct.map (l a) LinearMap.id) (eIso.symm w))) := by
        have ht : eIso.symm (lW a w) = (TensorProduct.map (l a) LinearMap.id) (eIso.symm w) := by
          apply eIso.injective
          rw [eIso.apply_symm_apply, hleft_intertwine, eIso.apply_symm_apply]
        change eIso ((TensorProduct.map LinearMap.id p) (eIso.symm (lW a w))) = _
        rw [ht]
      rw [h1, h2]
      congr 1
      have hc : (TensorProduct.map (l a) LinearMap.id).comp (TensorProduct.map LinearMap.id p) =
          (TensorProduct.map LinearMap.id p).comp (TensorProduct.map (l a) LinearMap.id) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp]
      exact LinearMap.congr_fun hc (eIso.symm w)
    have hrange_inv : ∀ (a : A), ∀ u ∈ LinearMap.range P, lW a u ∈ LinearMap.range P := by
      rintro a _ ⟨w, rfl⟩
      exact ⟨lW a w, (hP_comm a w).symm⟩
    have hker_inv : ∀ (a : A), ∀ v ∈ LinearMap.ker P, lW a v ∈ LinearMap.ker P := by
      intro a v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hP_comm, hv, map_zero]
    rcases hlInd.2 (LinearMap.range P) (LinearMap.ker P) hrange_inv hker_inv
        (isCompl_range_ker_of_idem P hP_idem) with hbot | hbot
    · have hmem : eIso (TensorProduct.tmul K x₀ y₀) ∈ LinearMap.range P := by
        refine ⟨eIso (TensorProduct.tmul K x₀ y₀), ?_⟩
        change eIso ((TensorProduct.map LinearMap.id p)
          (eIso.symm (eIso (TensorProduct.tmul K x₀ y₀)))) = _
        rw [eIso.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply, hp_y₀]
      rw [hbot, Submodule.mem_bot] at hmem
      exact tmul_ne_zero hx₀ hy₀ ((map_eq_zero_iff eIso eIso.injective).mp hmem)
    · have hmem : eIso (TensorProduct.tmul K x₀ y') ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker]
        change eIso ((TensorProduct.map LinearMap.id p)
          (eIso.symm (eIso (TensorProduct.tmul K x₀ y')))) = 0
        rw [eIso.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply, hp_y',
          TensorProduct.tmul_zero, map_zero]
      rw [hbot, Submodule.mem_bot] at hmem
      exact tmul_ne_zero hx₀ hy'_ne ((map_eq_zero_iff eIso eIso.injective).mp hmem)
  have hX_span : ∀ x : X, ∃ c : K, x = c • x₀ := by
    intro x
    by_contra hnot
    push Not at hnot
    let X₁ : Submodule K X := Submodule.span K {x₀}
    obtain ⟨X₂, hcompl⟩ := Submodule.exists_isCompl X₁
    let p : X →ₗ[K] X := X₁.subtype.comp (X₁.projectionOnto X₂ hcompl)
    have hp_x₀ : p x₀ = x₀ := by
      have hx₀_mem : x₀ ∈ X₁ := Submodule.subset_span (Set.mem_singleton x₀)
      change (X₁.projectionOnto X₂ hcompl (⟨x₀, hx₀_mem⟩ : X₁) : X) = x₀
      rw [Submodule.projectionOnto_apply_left hcompl ⟨x₀, hx₀_mem⟩]
    have hp_idem : ∀ u : X, p (p u) = p u := by
      intro u
      change (X₁.projectionOnto X₂ hcompl (X₁.projectionOnto X₂ hcompl u : X) : X) =
        (X₁.projectionOnto X₂ hcompl u : X)
      rw [Submodule.projectionOnto_apply_left hcompl]
    let x' : X := x - p x
    have hx'_ne : x' ≠ 0 := by
      intro h0
      have hmem : p x ∈ X₁ := (X₁.projectionOnto X₂ hcompl x).2
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact hnot c ((sub_eq_zero.mp h0).trans hc.symm)
    have hp_x' : p x' = 0 := by
      simp [x', map_sub, hp_idem]
    let P : W →ₗ[K] W :=
      eIso.toLinearMap.comp ((TensorProduct.map p LinearMap.id).comp eIso.symm.toLinearMap)
    have hP_idem : ∀ w : W, P (P w) = P w := by
      intro w
      change eIso ((TensorProduct.map p LinearMap.id)
        (eIso.symm (eIso ((TensorProduct.map p LinearMap.id) (eIso.symm w))))) =
        eIso ((TensorProduct.map p LinearMap.id) (eIso.symm w))
      rw [eIso.symm_apply_apply]
      congr 1
      have hcomp : (TensorProduct.map p (LinearMap.id : Y →ₗ[K] Y)).comp
            (TensorProduct.map p (LinearMap.id : Y →ₗ[K] Y)) =
          TensorProduct.map p (LinearMap.id : Y →ₗ[K] Y) := by
        rw [← TensorProduct.map_comp, LinearMap.id_comp]
        congr 1
        ext u
        exact hp_idem u
      exact LinearMap.congr_fun hcomp (eIso.symm w)
    have hP_comm : ∀ (b : Aᵐᵒᵖ) (w : W), rW b (P w) = P (rW b w) := by
      intro b w
      rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
      have h1 : rW (MulOpposite.op b') (P w) =
          eIso ((TensorProduct.map LinearMap.id (r (MulOpposite.op b')))
            ((TensorProduct.map p LinearMap.id) (eIso.symm w))) :=
        (hright_intertwine b' _).symm
      have h2 : P (rW (MulOpposite.op b') w) =
          eIso ((TensorProduct.map p LinearMap.id)
            ((TensorProduct.map LinearMap.id (r (MulOpposite.op b'))) (eIso.symm w))) := by
        have ht : eIso.symm (rW (MulOpposite.op b') w) =
            (TensorProduct.map LinearMap.id (r (MulOpposite.op b'))) (eIso.symm w) := by
          apply eIso.injective
          rw [eIso.apply_symm_apply, hright_intertwine, eIso.apply_symm_apply]
        change eIso ((TensorProduct.map p LinearMap.id)
          (eIso.symm (rW (MulOpposite.op b') w))) = _
        rw [ht]
      rw [h1, h2]
      congr 1
      have hc : (TensorProduct.map LinearMap.id (r (MulOpposite.op b'))).comp
            (TensorProduct.map p LinearMap.id) =
          (TensorProduct.map p LinearMap.id).comp
            (TensorProduct.map LinearMap.id (r (MulOpposite.op b'))) := by
        rw [← TensorProduct.map_comp, ← TensorProduct.map_comp,
          LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp]
      exact LinearMap.congr_fun hc (eIso.symm w)
    have hrange_inv : ∀ (b : Aᵐᵒᵖ), ∀ u ∈ LinearMap.range P, rW b u ∈ LinearMap.range P := by
      rintro b _ ⟨w, rfl⟩
      exact ⟨rW b w, (hP_comm b w).symm⟩
    have hker_inv : ∀ (b : Aᵐᵒᵖ), ∀ v ∈ LinearMap.ker P, rW b v ∈ LinearMap.ker P := by
      intro b v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← hP_comm, hv, map_zero]
    rcases hrInd.2 (LinearMap.range P) (LinearMap.ker P) hrange_inv hker_inv
        (isCompl_range_ker_of_idem P hP_idem) with hbot | hbot
    · have hmem : eIso (TensorProduct.tmul K x₀ y₀) ∈ LinearMap.range P := by
        refine ⟨eIso (TensorProduct.tmul K x₀ y₀), ?_⟩
        change eIso ((TensorProduct.map p LinearMap.id)
          (eIso.symm (eIso (TensorProduct.tmul K x₀ y₀)))) = _
        rw [eIso.symm_apply_apply, TensorProduct.map_tmul, hp_x₀, LinearMap.id_apply]
      rw [hbot, Submodule.mem_bot] at hmem
      exact tmul_ne_zero hx₀ hy₀ ((map_eq_zero_iff eIso eIso.injective).mp hmem)
    · have hmem : eIso (TensorProduct.tmul K x' y₀) ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker]
        change eIso ((TensorProduct.map p LinearMap.id)
          (eIso.symm (eIso (TensorProduct.tmul K x' y₀)))) = 0
        rw [eIso.symm_apply_apply, TensorProduct.map_tmul, hp_x', LinearMap.id_apply,
          TensorProduct.zero_tmul, map_zero]
      rw [hbot, Submodule.mem_bot] at hmem
      exact tmul_ne_zero hx'_ne hy₀ ((map_eq_zero_iff eIso eIso.injective).mp hmem)
  let w₀ : W := eIso (TensorProduct.tmul K x₀ y₀)
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    exact tmul_ne_zero hx₀ hy₀ ((map_eq_zero_iff eIso eIso.injective).mp h0)
  have hW_span : ∀ w : W, ∃ c : K, w = c • w₀ := by
    have hT_span : ∀ t : TensorProduct K X Y, ∃ c : K, t = c • TensorProduct.tmul K x₀ y₀ := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul x y =>
        obtain ⟨c₁, rfl⟩ := hX_span x
        obtain ⟨c₂, rfl⟩ := hY_span y
        exact ⟨c₁ * c₂, by rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]⟩
      | add t₁ t₂ ih₁ ih₂ =>
        obtain ⟨c₁, rfl⟩ := ih₁
        obtain ⟨c₂, rfl⟩ := ih₂
        exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
    intro w
    obtain ⟨c, hc⟩ := hT_span (eIso.symm w)
    refine ⟨c, ?_⟩
    calc
      w = eIso (eIso.symm w) := (eIso.apply_symm_apply w).symm
      _ = eIso (c • TensorProduct.tmul K x₀ y₀) := by rw [hc]
      _ = c • w₀ := map_smul eIso c _
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (K := K) hw₀
  let ev : Module.End K W →ₗ[K] K :=
    { toFun := fun T => φ (T w₀)
      map_add' := fun T₁ T₂ => by simp
      map_smul' := fun c T => by simp }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    obtain ⟨c, hc⟩ := hW_span (T w₀)
    have hcw : c = 0 := by
      have h0 : φ (c • w₀) = 0 := by simpa [ev, hc] using hT
      rw [map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right hφ
    have hTw₀ : T w₀ = 0 := by rw [hc, hcw, zero_smul]
    ext w
    obtain ⟨d, rfl⟩ := hW_span w
    rw [map_smul, hTw₀, smul_zero, LinearMap.zero_apply]
  have hle1 : Module.finrank K A ≤ 1 := by
    rcases hfaith with hlInj | hrInj
    · have hinj : Function.Injective (ev.comp lW.toLinearMap) := hev_inj.comp hlInj
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa using this
    · let f : A →ₗ[K] K :=
        ev.comp (rW.toLinearMap.comp (MulOpposite.opLinearEquiv K).toLinearMap)
      have hinj : Function.Injective f :=
        hev_inj.comp (hrInj.comp (MulOpposite.opLinearEquiv K).injective)
      have := LinearMap.finrank_le_finrank_of_injective hinj
      simpa using this
  omega

private lemma part3b (K : Type) [Field K] :
    let A := Matrix (Fin 2) (Fin 2) K
    1 < Module.finrank K A ∧
    Nontrivial A ∧
    (∀ U : Submodule K A,
      (∀ a x, x ∈ U → a * x ∈ U) →
      (∀ b x, x ∈ U → x * b ∈ U) →
      U = ⊥ ∨ U = ⊤) ∧
    tensorForm K A A (fun a b z w => w = a * z * b) := by
  dsimp only
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · rw [Module.finrank_matrix]
    norm_num
  · intro U hL hR
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ M ∈ U, M ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext M
        simp only [Submodule.mem_bot]
        exact ⟨fun hM => h M hM, fun h0 => h0 ▸ U.zero_mem⟩
      obtain ⟨M, hMU, hM0⟩ := hex
      have hentry : ∃ i₀ j₀ : Fin 2, M i₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hM0
        ext i j
        exact h i j
      obtain ⟨i₀, j₀, hMij⟩ := hentry
      have hbasis : ∀ i j : Fin 2, Matrix.single i j (1 : K) ∈ U := by
        intro i j
        have hmul : Matrix.single i i₀ (1 : K) * M * Matrix.single j₀ j (1 : K) ∈ U :=
          hR _ _ (hL _ _ hMU)
        have heq : Matrix.single i i₀ (1 : K) * M * Matrix.single j₀ j (1 : K) =
            M i₀ j₀ • Matrix.single i j (1 : K) := by
          ext r s
          simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
          fin_cases r <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
            fin_cases i₀ <;> fin_cases j₀ <;> simp
        rw [heq] at hmul
        have hsmul := U.smul_mem (M i₀ j₀)⁻¹ hmul
        rwa [smul_smul, inv_mul_cancel₀ hMij, one_smul] at hsmul
      ext N
      simp only [Submodule.mem_top, iff_true]
      have hN : N = ∑ i : Fin 2, ∑ j : Fin 2, N i j • Matrix.single i j (1 : K) := by
        ext r s
        simp [Matrix.single, Fin.sum_univ_two]
        fin_cases r <;> fin_cases s <;> simp
      rw [hN]
      exact U.sum_mem fun i _ => U.sum_mem fun j _ => U.smul_mem (N i j) (hbasis i j)
  · let X : ModuleCat.{0} K := ModuleCat.of K (Fin 2 → K)
    let Y : ModuleCat.{0} K := ModuleCat.of K (Fin 2 → K)
    let l : Matrix (Fin 2) (Fin 2) K →ₐ[K] Module.End K X :=
      { toFun := fun a => Matrix.mulVecLin a
        map_one' := LinearMap.ext fun v => by simp
        map_mul' := fun a b => LinearMap.ext fun v => by
          change Matrix.mulVec (a * b) v = Matrix.mulVec a (Matrix.mulVec b v)
          exact (Matrix.mulVec_mulVec v a b).symm
        map_zero' := LinearMap.ext fun v => by simp
        map_add' := fun a b => LinearMap.ext fun v => by
          change Matrix.mulVec (a + b) v = Matrix.mulVec a v + Matrix.mulVec b v
          exact Matrix.add_mulVec a b v
        commutes' := fun c => LinearMap.ext fun v => by
          change Matrix.mulVec (algebraMap K (Matrix (Fin 2) (Fin 2) K) c) v = c • v
          rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] }
    let r : (Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ →ₐ[K] Module.End K Y :=
      { toFun := fun b => Matrix.mulVecLin (Matrix.transpose (MulOpposite.unop b))
        map_one' := LinearMap.ext fun w => by simp
        map_mul' := fun b₁ b₂ => LinearMap.ext fun w => by
          change Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₂ * MulOpposite.unop b₁)) w =
            Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₁))
              (Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₂)) w)
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
        map_zero' := LinearMap.ext fun w => by simp
        map_add' := fun b₁ b₂ => LinearMap.ext fun w => by
          change Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₁ + MulOpposite.unop b₂)) w =
            Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₁)) w +
            Matrix.mulVec (Matrix.transpose (MulOpposite.unop b₂)) w
          rw [Matrix.transpose_add, Matrix.add_mulVec]
        commutes' := fun c => LinearMap.ext fun w => by
          change Matrix.mulVec (Matrix.transpose (algebraMap K (Matrix (Fin 2) (Fin 2) K) c)) w =
            c • w
          rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
            Matrix.smul_mulVec, Matrix.one_mulVec] }
    let toF : TensorProduct K X Y →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
      TensorProduct.lift
        { toFun := fun v =>
            { toFun := fun w => Matrix.of (fun i j => v i * w j)
              map_add' := fun w₁ w₂ => Matrix.ext fun i j => by
                change v i * (w₁ j + w₂ j) = v i * w₁ j + v i * w₂ j
                ring
              map_smul' := fun c w => Matrix.ext fun i j => by
                change v i * (c * w j) = c * (v i * w j)
                ring }
          map_add' := fun v₁ v₂ => LinearMap.ext fun w => Matrix.ext fun i j => by
            change (v₁ i + v₂ i) * w j = v₁ i * w j + v₂ i * w j
            ring
          map_smul' := fun c v => LinearMap.ext fun w => Matrix.ext fun i j => by
            change (c * v i) * w j = c * (v i * w j)
            ring }
    let invF : Matrix (Fin 2) (Fin 2) K →ₗ[K] TensorProduct K X Y :=
      { toFun := fun M =>
          ∑ i : Fin 2, ∑ j : Fin 2,
            M i j • TensorProduct.tmul K (Pi.single i (1 : K)) (Pi.single j (1 : K))
        map_add' := fun M₁ M₂ => by
          simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c M => by
          simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hleft : invF.comp toF = LinearMap.id := by
      apply TensorProduct.ext'
      intro v w
      change invF (Matrix.of (fun i j => v i * w j)) = TensorProduct.tmul K v w
      have hv : v = ∑ i : Fin 2, v i • Pi.single i (1 : K) := by
        ext k; simp [Fin.sum_univ_two]; fin_cases k <;> simp
      have hw : w = ∑ j : Fin 2, w j • Pi.single j (1 : K) := by
        ext k; simp [Fin.sum_univ_two]; fin_cases k <;> simp
      conv_rhs => rw [hv, hw]
      simp only [invF, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      rw [Finset.sum_comm]
      simp only [Finset.smul_sum, smul_smul, mul_comm]
    have hright : toF.comp invF = LinearMap.id := by
      apply LinearMap.ext
      intro M
      apply Matrix.ext
      intro i j
      change (toF (invF M)) i j = M i j
      simp only [invF, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
      have htmul : ∀ r s : Fin 2,
          toF (TensorProduct.tmul K (Pi.single r (1 : K) : Fin 2 → K)
            (Pi.single s (1 : K) : Fin 2 → K)) =
            Matrix.of (fun a b => (Pi.single r (1 : K) : Fin 2 → K) a *
              (Pi.single s (1 : K) : Fin 2 → K) b) := by
        intro r s; rfl
      simp only [map_add, map_smul, htmul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp
    let eIso : TensorProduct K X Y ≃ₗ[K] Matrix (Fin 2) (Fin 2) K :=
      LinearEquiv.ofLinearMap toF invF hright hleft
    refine ⟨X, Y, l, r, eIso, fun a b v w => ?_⟩
    apply Matrix.ext
    intro i j
    change (Matrix.mulVec a v i) * (Matrix.mulVec (Matrix.transpose b) w j) =
      (a * Matrix.of (fun r s => v r * w s) * b) i j
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_354306_c2.main :=
  ⟨part1, part2, part3a, part3b⟩
