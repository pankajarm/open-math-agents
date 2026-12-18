import OMAStatements.S_mo_81460

open OMA.S_mo_81460

private def twoAdicRat : ValuationSubring ℚ where
  carrier := {q : ℚ | q.den % 2 ≠ 0}
  mul_mem' {a b} ha hb := by
    intro h
    have hdiv : 2 ∣ (a * b).den := Nat.dvd_of_mod_eq_zero h
    have hmul : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
    have h2 : 2 ∣ a.den * b.den := dvd_trans hdiv hmul
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h1 | h1
    · exact ha (Nat.mod_eq_zero_of_dvd h1)
    · exact hb (Nat.mod_eq_zero_of_dvd h1)
  one_mem' := by decide
  add_mem' {a b} ha hb := by
    intro h
    have hdiv : 2 ∣ (a + b).den := Nat.dvd_of_mod_eq_zero h
    have hmul : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
    have h2 : 2 ∣ a.den * b.den := dvd_trans hdiv hmul
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2 with h1 | h1
    · exact ha (Nat.mod_eq_zero_of_dvd h1)
    · exact hb (Nat.mod_eq_zero_of_dvd h1)
  zero_mem' := by decide
  neg_mem' {a} ha := by
    simpa [Rat.neg_den] using ha
  mem_or_inv_mem' q := by
    by_cases h : q.den % 2 ≠ 0
    · exact Or.inl h
    · push Not at h
      right
      intro hinv
      have hden2 : 2 ∣ q.den := Nat.dvd_of_mod_eq_zero h
      have hqne : q ≠ 0 := by
        intro hq0; subst hq0; norm_num at h
      have hnum2 : 2 ∣ q.num.natAbs := by
        have h1 : 2 ∣ q⁻¹.den := Nat.dvd_of_mod_eq_zero hinv
        have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hqne
        have hinv_den : q⁻¹.den = q.num.natAbs := by
          rcases q with ⟨n, d, hd, hcop⟩
          dsimp only at hnum_ne ⊢
          change (Rat.inv ⟨n, d, hd, hcop⟩).den = n.natAbs
          unfold Rat.inv
          split_ifs with h1 h2
          · rfl
          · rfl
          · exfalso; dsimp only at h1 h2; exact hnum_ne (by omega)
        rwa [hinv_den] at h1
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have h2dvd1 : 2 ∣ 1 := by
        rw [← hcop]
        exact Nat.dvd_gcd hnum2 hden2
      norm_num at h2dvd1

private lemma twoAdicRat_ne_top : twoAdicRat ≠ ⊤ := by
  intro h
  have hmem : (1 / 2 : ℚ) ∈ twoAdicRat := h ▸ trivial
  have : ((1 / 2 : ℚ).den) % 2 ≠ 0 := hmem
  norm_num at this

private lemma zr_isOpen_basic {K : Type} [Field K] (x : K) :
    @IsOpen _ (zariskiRiemannTopology K) {V : ValuationSubring K | x ∈ V} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

private lemma zr_closure_singleton {K : Type} [Field K] (V₁ V₂ : ValuationSubring K) :
    V₂ ∈ @closure _ (zariskiRiemannTopology K) {V₁} ↔ V₂ ≤ V₁ := by
  let : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
  constructor
  · intro hcl x hx
    have hopen : IsOpen {V : ValuationSubring K | x ∈ V} := zr_isOpen_basic x
    have hne := mem_closure_iff.mp hcl {V | x ∈ V} hopen hx
    obtain ⟨V, hVx, hV1⟩ := hne
    rw [Set.mem_singleton_iff] at hV1
    exact hV1 ▸ hVx
  · intro hle
    rw [mem_closure_iff]
    intro U hU hV₂U
    have hsub : ∀ W, IsOpen W → V₂ ∈ W → V₁ ∈ W := by
      intro W hW
      induction hW with
      | basic s hs =>
        obtain ⟨x, rfl⟩ := hs
        exact fun hx => hle hx
      | univ => exact fun _ => trivial
      | inter s t _ _ ihs iht => exact fun ⟨h1, h2⟩ => ⟨ihs h1, iht h2⟩
      | sUnion S _ ih =>
        rintro ⟨s, hs, hV₂s⟩
        exact ⟨s, hs, ih s hs hV₂s⟩
    exact ⟨V₁, hsub U hU hV₂U, Set.mem_singleton V₁⟩

private def ultrafilterLimit {K : Type} [Field K] (u : Ultrafilter (ValuationSubring K)) :
    ValuationSubring K where
  carrier := {x : K | {V : ValuationSubring K | x ∈ V} ∈ u}
  mul_mem' {a b} ha hb :=
    Filter.mem_of_superset (Filter.inter_mem ha hb) fun V ⟨hVa, hVb⟩ => V.mul_mem _ _ hVa hVb
  one_mem' := by
    change {V : ValuationSubring K | (1 : K) ∈ V} ∈ u
    have : {V : ValuationSubring K | (1 : K) ∈ V} = Set.univ := Set.eq_univ_of_forall fun V => V.one_mem
    rw [this]; exact Filter.univ_mem
  add_mem' {a b} ha hb :=
    Filter.mem_of_superset (Filter.inter_mem ha hb) fun V ⟨hVa, hVb⟩ => V.add_mem _ _ hVa hVb
  zero_mem' := by
    change {V : ValuationSubring K | (0 : K) ∈ V} ∈ u
    have : {V : ValuationSubring K | (0 : K) ∈ V} = Set.univ := Set.eq_univ_of_forall fun V => V.zero_mem
    rw [this]; exact Filter.univ_mem
  neg_mem' {a} ha :=
    Filter.mem_of_superset ha fun V hVa => V.neg_mem _ hVa
  mem_or_inv_mem' x := by
    have huniv : {V : ValuationSubring K | x ∈ V} ∪ {V : ValuationSubring K | x⁻¹ ∈ V} = Set.univ :=
      Set.eq_univ_of_forall fun V => V.mem_or_inv_mem x
    exact (Ultrafilter.union_mem_iff.mp (huniv ▸ Filter.univ_mem))

private lemma ultrafilter_le_nhds_limit {K : Type} [Field K] (u : Ultrafilter (ValuationSubring K)) :
    (u : Filter (ValuationSubring K)) ≤ @nhds _ (zariskiRiemannTopology K) (ultrafilterLimit u) := by
  let : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
  have hopen : ∀ W, IsOpen W → ultrafilterLimit u ∈ W → W ∈ u := by
    intro W hW
    induction hW with
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      exact fun hx => hx
    | univ => exact fun _ => Filter.univ_mem
    | inter s t _ _ ihs iht => exact fun ⟨h1, h2⟩ => Filter.inter_mem (ihs h1) (iht h2)
    | sUnion S _ ih =>
      rintro ⟨s, hs, hmem⟩
      exact Filter.mem_of_superset (ih s hs hmem) (Set.subset_sUnion_of_mem hs)
  intro s hs
  obtain ⟨W, hWs, hWopen, hWmem⟩ := mem_nhds_iff.mp hs
  exact Filter.mem_of_superset (hopen W hWopen hWmem) hWs

theorem OMA.solution : type_of% @OMA.S_mo_81460.main := by
  have hmain : ∀ (K : Type) [Field K],
      (∀ V₁ V₂ : ValuationSubring K,
        V₂ ∈ @closure _ (zariskiRiemannTopology K) {V₁} ↔ V₂ ≤ V₁) ∧
      @T0Space (ValuationSubring K) (zariskiRiemannTopology K) ∧
      @closure _ (zariskiRiemannTopology K) {⊤} = Set.univ ∧
      ((∃ V : ValuationSubring K, V ≠ ⊤) →
        ¬ @T2Space (ValuationSubring K) (zariskiRiemannTopology K)) ∧
      @CompactSpace (ValuationSubring K) (zariskiRiemannTopology K) ∧
      (∀ x : K, @IsCompact (ValuationSubring K) (zariskiRiemannTopology K) {V | x ∈ V}) := by
    intro K _
    let : TopologicalSpace (ValuationSubring K) := zariskiRiemannTopology K
    have hcl := zr_closure_singleton (K := K)
    have ht0 : T0Space (ValuationSubring K) := by
      refine ⟨fun V₁ V₂ h => ?_⟩
      have hle1 : V₁ ≤ V₂ := by
        rw [← hcl V₂ V₁, mem_closure_iff]
        intro U hU hV₁U
        have hU_nhds : U ∈ nhds V₂ := h ▸ hU.mem_nhds hV₁U
        exact ⟨V₂, mem_of_mem_nhds hU_nhds, Set.mem_singleton V₂⟩
      have hle2 : V₂ ≤ V₁ := by
        rw [← hcl V₁ V₂, mem_closure_iff]
        intro U hU hV₂U
        have hU_nhds : U ∈ nhds V₁ := h.symm ▸ hU.mem_nhds hV₂U
        exact ⟨V₁, mem_of_mem_nhds hU_nhds, Set.mem_singleton V₁⟩
      exact le_antisymm hle1 hle2
    have htop : closure ({⊤} : Set (ValuationSubring K)) = Set.univ := by
      ext V
      simp only [hcl, le_top, Set.mem_univ]
    have hnot_t2 : (∃ V : ValuationSubring K, V ≠ ⊤) → ¬ T2Space (ValuationSubring K) := by
      rintro ⟨V, hV⟩ ht2
      have hclosed : IsClosed ({⊤} : Set (ValuationSubring K)) := isClosed_singleton
      have heq : ({⊤} : Set (ValuationSubring K)) = Set.univ := by
        rw [← hclosed.closure_eq, htop]
      have hVmem : V ∈ ({⊤} : Set (ValuationSubring K)) := heq ▸ Set.mem_univ V
      exact hV (Set.mem_singleton_iff.mp hVmem)
    have hcomp_basic : ∀ x : K, IsCompact {V : ValuationSubring K | x ∈ V} := by
      intro x
      rw [isCompact_iff_ultrafilter_le_nhds]
      intro u hu
      refine ⟨ultrafilterLimit u, ?_, ultrafilter_le_nhds_limit u⟩
      exact Filter.le_principal_iff.mp hu
    have hcomp_univ : CompactSpace (ValuationSubring K) := by
      rw [← isCompact_univ_iff]
      have huniv : (Set.univ : Set (ValuationSubring K)) = {V | (0 : K) ∈ V} :=
        (Set.eq_univ_of_forall fun V => V.zero_mem).symm
      rw [huniv]
      exact hcomp_basic 0
    exact ⟨hcl, ht0, htop, hnot_t2, hcomp_univ, hcomp_basic⟩
  exact ⟨hmain, (hmain ℚ).2.2.2.1 ⟨twoAdicRat, twoAdicRat_ne_top⟩⟩
