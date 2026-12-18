import OMAStatements.S_mo_359524
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Basic

namespace OMA.S_mo_359524

private lemma finite_of_subsingleton {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Finite R M :=
  ⟨⟨∅, by
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _⟩⟩

private lemma part1a (R : Type) [CommRing R] [IsNoetherianRing R]
    (M₁ M₂ M₃ : Type) [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hex : LinearMap.range f = LinearMap.ker g)
    (h1 : Module.Finite R M₁) (h3 : Module.Finite R M₃) :
    Module.Finite R M₂ := by
  have hker : Module.Finite R (LinearMap.ker g) := by
    rw [← hex]
    exact Module.Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hnoeth3 : IsNoetherian R M₃ := isNoetherian_of_isNoetherianRing_of_finite R M₃
  have hrange : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
  have hquot : Module.Finite R (M₂ ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private lemma part1b (R : Type) [CommRing R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (d : ℕ) (fil : Fin (d + 1) → Submodule R M)
    (h0 : fil 0 = ⊥) (htop : fil (Fin.last d) = ⊤) (hmono : Monotone fil)
    (hgr : ∀ i : Fin d,
      Module.Finite R (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype)) :
    Module.Finite R M := by
  have hfin : ∀ (k : ℕ) (hk : k ≤ d), Module.Finite R (fil ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hbot : fil ⟨0, Nat.lt_succ_of_le hk⟩ = ⊥ := h0
      have hsub : Subsingleton (fil ⟨0, Nat.lt_succ_of_le hk⟩) := by
        rw [hbot]; infer_instance
      exact finite_of_subsingleton
    | succ k ih =>
      intro hk
      let i : Fin d := ⟨k, Nat.lt_of_succ_le hk⟩
      have hprev : Module.Finite R (fil i.castSucc) := ih (Nat.le_of_succ_le hk)
      have hle : fil i.castSucc ≤ fil i.succ := hmono (Fin.castSucc_le_succ i)
      let inc : fil i.castSucc →ₗ[R] fil i.succ := Submodule.inclusion hle
      let qmap : fil i.succ →ₗ[R]
          (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype) :=
        Submodule.mkQ _
      have hex : LinearMap.range inc = LinearMap.ker qmap := by
        ext ⟨x, hx⟩
        simp only [qmap, Submodule.ker_mkQ, LinearMap.mem_range, Submodule.mem_comap,
          Submodule.coe_subtype, inc]
        constructor
        · rintro ⟨⟨y, hy⟩, hyx⟩
          have : y = x := congrArg Subtype.val hyx
          rwa [← this]
        · intro hx'
          exact ⟨⟨x, hx'⟩, rfl⟩
      exact part1a R _ _ _ inc qmap hex hprev (hgr i)
  have hlast : Module.Finite R (fil (Fin.last d)) := hfin d (le_refl d)
  have heq : fil (Fin.last d) ≃ₗ[R] M :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  exact Module.Finite.equiv heq

-- =========================================================================
-- Part 2: Finite-window truncation stability & unbounded D_coh preservation
-- =========================================================================

private lemma part2 (R : Type) [CommRing R] [IsNoetherianRing R]
    (D : Type) (HasCohZero HasCohFinite : D → ℤ → Prop)
    (truncLE truncGT : ℤ → D → D)
    (F : ℤ → D → Type) [∀ n A, AddCommGroup (F n A)] [∀ n A, Module R (F n A)]
    (iMap : ∀ A k n, F n (truncLE k A) →ₗ[R] F n A)
    (pMap : ∀ A k n, F n A →ₗ[R] F n (truncGT k A))
    (δMap : ∀ A k n, F n (truncGT k A) →ₗ[R] F (n + 1) (truncLE k A))
    (d : ℕ)
    (htrunc : HasCanonicalTruncations HasCohZero HasCohFinite truncLE truncGT)
    (hlex : HasTruncLongExact truncLE truncGT F iMap pMap δMap)
    (hamp : HasFiniteAmplitude HasCohZero F d)
    (hsingle : ∀ B q, (∀ j, j ≠ q → HasCohZero B j) → HasCohFinite B q →
      ∀ n, Module.Finite R (F n B)) :
    (∀ (A : D) (n : ℤ),
      Nonempty (F n A ≃ₗ[R] F n (truncGT (n - (d : ℤ) - 1) (truncLE n A)))) ∧
    (∀ (A : D), (∀ q, HasCohFinite A q) → ∀ n, Module.Finite R (F n A)) := by
  rcases htrunc with ⟨htLE_gt, htLE_zero, htGT_le, htGT_zero, htLE_fin, htGT_fin⟩
  rcases hlex with ⟨hex_ip, hex_pδ, hex_δi⟩
  rcases hamp with ⟨hleft, hright⟩
  have h2a : ∀ (A : D) (n : ℤ),
      Nonempty (F n A ≃ₗ[R] F n (truncGT (n - (d : ℤ) - 1) (truncLE n A))) := by
    intro A n
    -- Step 1: iMap A n n : F n (truncLE n A) ≃ₗ[R] F n A
    have hsub1 : Subsingleton (F (n - 1) (truncGT n A)) :=
      hleft (truncGT n A) n (fun q hq => htGT_le A n q hq) (n - 1) (by omega)
    have hsub2 : Subsingleton (F n (truncGT n A)) :=
      hleft (truncGT n A) n (fun q hq => htGT_le A n q hq) n (le_refl n)
    have hi_inj : Function.Injective (iMap A n n) := by
      have hgen : ∀ m : ℤ, Subsingleton (F m (truncGT (m + 1) A)) →
          Function.Injective (iMap A (m + 1) (m + 1)) := by
        intro m hsub
        rw [← LinearMap.ker_eq_bot, ← hex_δi A (m + 1) m, eq_bot_iff]
        rintro x ⟨y, rfl⟩
        rw [Subsingleton.elim y 0, map_zero]
        rfl
      have hsub1' : Subsingleton (F (n - 1) (truncGT (n - 1 + 1) A)) := by
        rwa [sub_add_cancel]
      have hinj' := hgen (n - 1) hsub1'
      rwa [sub_add_cancel] at hinj'
    have hi_surj : Function.Surjective (iMap A n n) := by
      rw [← LinearMap.range_eq_top, hex_ip A n n, eq_top_iff]
      intro x _
      exact Subsingleton.elim (pMap A n n x) 0
    let e1 : F n (truncLE n A) ≃ₗ[R] F n A :=
      LinearEquiv.ofBijective (iMap A n n) ⟨hi_inj, hi_surj⟩
    -- Step 2: pMap B (n - d - 1) n : F n B ≃ₗ[R] F n (truncGT (n - d - 1) B)
    let B : D := truncLE n A
    let k : ℤ := n - (d : ℤ) - 1
    have hsub3 : Subsingleton (F n (truncLE k B)) :=
      hright (truncLE k B) k (fun q hq => htLE_gt B k q hq) n (by omega)
    have hsub4 : Subsingleton (F (n + 1) (truncLE k B)) :=
      hright (truncLE k B) k (fun q hq => htLE_gt B k q hq) (n + 1) (by omega)
    have hp_inj : Function.Injective (pMap B k n) := by
      rw [← LinearMap.ker_eq_bot, ← hex_ip B k n, eq_bot_iff]
      rintro x ⟨y, rfl⟩
      have hy0 : y = 0 := Subsingleton.elim y 0
      rw [hy0, map_zero]
      rfl
    have hp_surj : Function.Surjective (pMap B k n) := by
      rw [← LinearMap.range_eq_top, hex_pδ B k n, eq_top_iff]
      intro x _
      exact Subsingleton.elim (δMap B k n x) 0
    let e2 : F n B ≃ₗ[R] F n (truncGT k B) :=
      LinearEquiv.ofBijective (pMap B k n) ⟨hp_inj, hp_surj⟩
    exact ⟨e1.symm.trans e2⟩
  refine ⟨h2a, ?_⟩
  -- Part 2b: induction on window length m
  have hwindow : ∀ (m : ℕ) (a : ℤ) (B : D),
      (∀ q, q < a ∨ a + (m : ℤ) ≤ q → HasCohZero B q) →
      (∀ q, HasCohFinite B q) →
      ∀ n, Module.Finite R (F n B) := by
    intro m
    induction m with
    | zero =>
      intro a B hzero _ n
      have hsub : Subsingleton (F n B) :=
        hleft B n (fun q _ => hzero q (by omega)) n (le_refl n)
      exact finite_of_subsingleton
    | succ m ih =>
      intro a B hzero hfin n
      have hLE : Module.Finite R (F n (truncLE a B)) := by
        refine hsingle (truncLE a B) a (fun j hj => ?_) (htLE_fin B a a (hfin a)) n
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact htLE_zero B a j (hzero j (Or.inl hlt))
        · exact htLE_gt B a j hgt
      have hGT : Module.Finite R (F n (truncGT a B)) := by
        refine ih (a + 1) (truncGT a B) (fun q hq => ?_) (fun q => htGT_fin B a q (hfin q)) n
        rcases hq with hlt | hge
        · exact htGT_le B a q (by omega)
        · exact htGT_zero B a q (hzero q (Or.inr (by omega)))
      exact part1a R _ _ _ (iMap B a n) (pMap B a n) (hex_ip B a n) hLE hGT
  intro A hAfin n
  obtain ⟨e⟩ := h2a A n
  let B : D := truncGT (n - (d : ℤ) - 1) (truncLE n A)
  have hBfin : Module.Finite R (F n B) := by
    refine hwindow (d + 1) (n - (d : ℤ)) B (fun q hq => ?_) (fun q => ?_) n
    · rcases hq with hlt | hge
      · exact htGT_le (truncLE n A) (n - (d : ℤ) - 1) q (by omega)
      · exact htGT_zero (truncLE n A) (n - (d : ℤ) - 1) q (htLE_gt A n q (by omega))
    · exact htGT_fin (truncLE n A) (n - (d : ℤ) - 1) q (htLE_fin A n q (hAfin q))
  exact Module.Finite.equiv e.symm

-- =========================================================================
-- Part 3: Infinite exhaustive filtration obstruction
-- =========================================================================

private def finsuppFil (R : Type) [CommRing R] (k : ℕ) : Submodule R (ℕ →₀ R) where
  carrier := {f : ℕ →₀ R | ∀ j, k ≤ j → f j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg j hj => by simp [hf j hj, hg j hj]
  smul_mem' := fun r {f} hf j hj => by simp [hf j hj]

private lemma part3 (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (fil : ℕ → Submodule R M),
      fil 0 = ⊥ ∧
      Monotone fil ∧
      (⨆ k : ℕ, fil k) = ⊤ ∧
      (∀ k : ℕ,
        Nonempty ((fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype) ≃ₗ[R] R)) ∧
      (∀ k : ℕ,
        Module.Finite R (fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype)) ∧
      ¬ Module.Finite R M := by
  let fil := finsuppFil R
  have h0 : fil 0 = ⊥ := by
    ext f
    simp only [Submodule.mem_bot, fil, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hf
      ext j
      exact hf j (Nat.zero_le j)
    · rintro rfl j _
      rfl
  have hmono : Monotone fil := by
    intro k₁ k₂ hle f hf j hj
    exact hf j (le_trans hle hj)
  have hsup : (⨆ k : ℕ, fil k) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let k : ℕ := f.support.sup id + 1
    refine Submodule.mem_iSup_of_mem k ?_
    intro j hj
    by_contra hne
    have hmem : j ∈ f.support := Finsupp.mem_support_iff.mpr hne
    have hle : j ≤ f.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hfin_eq : ∀ k : ℕ,
      let ev : fil (k + 1) →ₗ[R] R :=
        { toFun := fun f => f.1 k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      Function.Surjective ev ∧ LinearMap.ker ev = (fil k).comap (fil (k + 1)).subtype := by
    intro k
    refine ⟨fun r => ⟨⟨Finsupp.single k r, fun j hj => Finsupp.single_eq_of_ne (by omega)⟩,
      Finsupp.single_eq_same⟩, ?_⟩
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hfk j hj
      by_cases hjk : j = k
      · subst hjk; exact hfk
      · exact hf j (by omega)
    · intro hfk
      exact hfk k (le_refl k)
  refine ⟨ℕ →₀ R, inferInstance, inferInstance, fil, h0, hmono, hsup, ?_, ?_, ?_⟩
  · intro k
    let ev : fil (k + 1) →ₗ[R] R :=
      { toFun := fun f => f.1 k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have ⟨hsurj, hker⟩ := hfin_eq k
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      (ev.quotKerEquivOfSurjective hsurj)⟩
  · intro k
    let ev : fil (k + 1) →ₗ[R] R :=
      { toFun := fun f => f.1 k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have ⟨hsurj, hker⟩ := hfin_eq k
    exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (ev.quotKerEquivOfSurjective hsurj)).symm
  · intro hfin
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ℕ →₀ R)
    let N : ℕ := (s.biUnion fun f => f.support).sup id + 1
    have hvanish : ∀ f ∈ Submodule.span R (s : Set (ℕ →₀ R)), f N = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · intro g hg
        by_contra hne
        have hmem : N ∈ g.support := Finsupp.mem_support_iff.mpr hne
        have hmem' : N ∈ s.biUnion fun f => f.support :=
          Finset.mem_biUnion.mpr ⟨g, hg, hmem⟩
        have hle : N ≤ (s.biUnion fun f => f.support).sup id :=
          Finset.le_sup (f := id) hmem'
        omega
      · rfl
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro r x _ hx
        simp [hx]
    have hmem : Finsupp.single N (1 : R) ∈ Submodule.span R (s : Set (ℕ →₀ R)) := by
      rw [hs]; trivial
    have h10 : (1 : R) = 0 := by
      have := hvanish _ hmem
      rwa [Finsupp.single_eq_same] at this
    exact one_ne_zero h10

end OMA.S_mo_359524

theorem OMA.solution : type_of% @OMA.S_mo_359524.main :=
  ⟨⟨OMA.S_mo_359524.part1a, OMA.S_mo_359524.part1b⟩,
   OMA.S_mo_359524.part2,
   OMA.S_mo_359524.part3⟩
