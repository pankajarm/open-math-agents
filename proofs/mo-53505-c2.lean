import OMAStatements.S_mo_53505_c2

namespace OMA.S_mo_53505_c2.Proof

open Classical

/-! ### Part (i): Parent statement (periodic subgroup of `ℕ → ZMod 2`) -/

private lemma per_iter (f : ℕ → ZMod 2) (m : ℕ) (hf : ∀ n, f (n + m) = f n) :
    ∀ k n, f (n + k * m) = f n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ k ih => intro n; rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]

private lemma parent_part1 : ∀ f ∈ periodic, f ∈ finSupp → f = 0 := by
  rintro f ⟨m, hm, hf⟩ ⟨N, hN⟩
  funext n
  rw [← per_iter f m hf N n]
  exact hN _ (by nlinarith)

private noncomputable def hsq (n : ℕ) : ZMod 2 :=
  if ∃ t, t * t = n then 1 else 0

private lemma hsq_not_eventually_periodic (N m : ℕ) (hm : 1 ≤ m)
    (h : ∀ n, N ≤ n → hsq (n + m) = hsq n) : False := by
  set s := N + m with hs
  have h1 : hsq (s * s) = 1 := by
    unfold hsq; rw [if_pos ⟨s, rfl⟩]
  have h2 := h (s * s) (by nlinarith)
  rw [h1] at h2
  unfold hsq at h2
  split_ifs at h2 with hc
  · exact Nat.not_exists_sq (m := s) (by omega) (by nlinarith) hc
  · exact absurd h2 (by decide)

private lemma per_add {f g : ℕ → ZMod 2} (hf : f ∈ periodic) (hg : g ∈ periodic) :
    f + g ∈ periodic := by
  obtain ⟨m1, hm1, h1⟩ := hf
  obtain ⟨m2, hm2, h2⟩ := hg
  refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (by positivity), fun n => ?_⟩
  simp only [Pi.add_apply]
  rw [show m1 * m2 = m2 * m1 from Nat.mul_comm _ _, per_iter f m1 h1 m2 n,
    Nat.mul_comm, per_iter g m2 h2 m1 n]

private lemma per_zero : (0 : ℕ → ZMod 2) ∈ periodic := ⟨1, le_rfl, fun _ => rfl⟩

private lemma two_eq (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private noncomputable def parentK : AddSubgroup (ℕ → ZMod 2) where
  carrier := {f | ∃ p ∈ periodic, f = p ∨ f = p + hsq}
  zero_mem' := ⟨0, per_zero, Or.inl rfl⟩
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    rcases hf with hf | hf <;> rcases hg with hg | hg <;> subst f g
    · exact ⟨p + q, per_add hp hq, Or.inl rfl⟩
    · exact ⟨p + q, per_add hp hq, Or.inr (by abel)⟩
    · exact ⟨p + q, per_add hp hq, Or.inr (by abel)⟩
    · refine ⟨p + q, per_add hp hq, Or.inl ?_⟩
      funext n; simp only [Pi.add_apply]
      linear_combination two_eq (hsq n)
  neg_mem' := by
    rintro f ⟨p, hp, hf⟩
    rcases hf with hf | hf <;> subst f
    · refine ⟨p, hp, Or.inl ?_⟩; funext n; simp only [Pi.neg_apply]
      linear_combination -(two_eq (p n))
    · refine ⟨p, hp, Or.inr ?_⟩; funext n; simp only [Pi.neg_apply, Pi.add_apply]
      linear_combination -(two_eq (p n)) - two_eq (hsq n)

private theorem part1_parent :
    (∀ f ∈ periodic, f ∈ finSupp → f = 0) ∧
    ∃ K : AddSubgroup (ℕ → ZMod 2), periodic ⊆ (K : Set (ℕ → ZMod 2)) ∧
      (∃ h ∈ K, h ∉ periodic) ∧ ∀ f ∈ K, f ∈ finSupp → f = 0 := by
  refine ⟨parent_part1, parentK, fun f hf => ⟨f, hf, Or.inl rfl⟩,
    ⟨hsq, ⟨0, per_zero, Or.inr (by simp)⟩, ?_⟩, ?_⟩
  · rintro ⟨m, hm, h⟩
    exact hsq_not_eventually_periodic 0 m hm (fun n _ => h n)
  · rintro f ⟨p, hp, hf⟩ hfs
    rcases hf with hf | hf <;> subst f
    · exact parent_part1 p hp hfs
    · exfalso
      obtain ⟨m, hm, hpm⟩ := hp
      obtain ⟨N, hN⟩ := hfs
      apply hsq_not_eventually_periodic N m hm
      intro n hn
      have e1 := hN n hn
      have e2 := hN (n + m) (by omega)
      simp only [Pi.add_apply] at e1 e2
      rw [hpm] at e2
      linear_combination e2 - e1

/-! ### Shared helper: `partSubgroup` always meets `finSuppProd` trivially -/

private lemma partSubgroup_triv_inter {I G : Type*} [Group G] (F : InfinitePartFamily I) :
    ∀ f ∈ partSubgroup I G F, f ∈ finSuppProd I G → f = 1 := by
  rintro f ⟨P, hP, hf⟩ hfin
  funext i
  by_contra hne
  have hsub : {j : I | P.r i j} ⊆ {j : I | f j ≠ 1} := by
    intro j hj
    rw [Set.mem_ofPred_eq, ← hf i j hj]
    exact hne
  exact F.inf_classes P hP i (hfin.subset hsub)

/-! ### Part (ii): Non-maximality for every group with nontrivial center -/

/-- Every function `f : ℕ → ℕ` admits an infinite set `C ⊆ ℕ` avoiding all directed edges `j ↦ f j`. -/
private lemma exists_infinite_indep_nat (f : ℕ → ℕ) :
    ∃ C : Set ℕ, C.Infinite ∧ ∀ j ∈ C, ∀ k ∈ C, j ≠ k → f j ≠ k := by
  by_cases hinf_fib : ∃ k₀ : ℕ, Set.Infinite {j : ℕ | f j = k₀}
  · obtain ⟨k₀, hk₀⟩ := hinf_fib
    refine ⟨{j : ℕ | f j = k₀} \ {k₀}, hk₀.sdiff (Set.finite_singleton k₀), ?_⟩
    intro j hj k hk _ hfj
    exact hk.2 (hfj ▸ hj.1)
  · push Not at hinf_fib
    -- Build a strictly increasing sequence avoiding previous values, their images, and preimages.
    have hstep : ∀ s : Finset ℕ,
        ∃ n : ℕ, ∀ m ∈ s, m < n ∧ f m ≠ n ∧ f n ≠ m := by
      intro s
      let forb : Set ℕ :=
        (s : Set ℕ) ∪ (f '' (s : Set ℕ)) ∪ (⋃ m ∈ s, {j : ℕ | f j = m}) ∪
          {j : ℕ | j ≤ s.sup id}
      have hforb_fin : forb.Finite := by
        refine (((s.finite_toSet.union (s.finite_toSet.image f)).union ?_).union ?_)
        · exact s.finite_toSet.biUnion fun m _ => hinf_fib m
        · exact Set.finite_le_nat (s.sup id)
      have hcompl_inf : (Set.univ \ forb).Infinite := Set.infinite_univ.sdiff hforb_fin
      obtain ⟨n, _, hn⟩ := hcompl_inf.nonempty
      refine ⟨n, fun m hm => ?_⟩
      have hn1 : ¬ n ≤ s.sup id := fun h => hn (Or.inr h)
      have hm_le : m ≤ s.sup id := Finset.le_sup (f := id) hm
      have hlt : m < n := by omega
      have hne1 : f m ≠ n := fun h =>
        hn (Or.inl (Or.inl (Or.inr ⟨m, hm, h⟩)))
      have hne2 : f n ≠ m := fun h =>
        hn (Or.inl (Or.inr (Set.mem_biUnion hm h)))
      exact ⟨hlt, hne1, hne2⟩
    let seqFin : ℕ → Finset ℕ := Nat.rec ∅ fun _ s =>
      insert (Classical.choose (hstep s)) s
    let seq : ℕ → ℕ := fun k => Classical.choose (hstep (seqFin k))
    have hmem_prev : ∀ {j k : ℕ}, j < k → seq j ∈ seqFin k := by
      intro j k hjk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · exact Finset.mem_insert_of_mem (ih hlt)
        · exact Finset.mem_insert_self _ _
    have hlt_seq : ∀ {j k : ℕ}, j < k → seq j < seq k ∧ f (seq j) ≠ seq k ∧ f (seq k) ≠ seq j := by
      intro j k hjk
      exact Classical.choose_spec (hstep (seqFin k)) (seq j) (hmem_prev hjk)
    have hseq_inj : Function.Injective seq := by
      intro j k hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd hjk (ne_of_lt (hlt_seq hlt).1)
      · rfl
      · exact absurd hjk.symm (ne_of_lt (hlt_seq hgt).1)
    refine ⟨Set.range seq, Set.infinite_range_of_injective hseq_inj, ?_⟩
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (hlt_seq hlt).2.1
    · exact absurd rfl hne
    · exact (hlt_seq hgt).2.2

/-- No family `U : I → Set (Set I)` of nonprincipal ultrafilters on an infinite type `I` can satisfy
`∀ A, {i | (A ∈ U i) ↔ (i ∈ A)}ᶜ.Finite`. -/
private lemma no_cofinite_ultrafilter_family {I : Type*} [Infinite I]
    (U : I → Set (Set I))
    (hnonprinc : ∀ i : I, ∀ F : Set I, F.Finite → F ∉ U i)
    (huniv : ∀ i : I, Set.univ ∈ U i)
    (hinter : ∀ i : I, ∀ A B : Set I, A ∈ U i → B ∈ U i → A ∩ B ∈ U i)
    (hmono : ∀ i : I, ∀ A B : Set I, A ⊆ B → A ∈ U i → B ∈ U i)
    (hcompl : ∀ i : I, ∀ A : Set I, A ∈ U i ↔ Aᶜ ∉ U i)
    (hcofin : ∀ A : Set I, Set.Finite {i : I | ¬ (A ∈ U i ↔ i ∈ A)}) :
    False := by
  by_cases hinf_fiber : ∃ u : Set (Set I), Set.Infinite {i : I | U i = u}
  · -- Case 1: some ultrafilter `u` appears on an infinite set `T`; split `T = T₁ ⊔ T₂`.
    obtain ⟨u, hu⟩ := hinf_fiber
    let T : Set I := {i : I | U i = u}
    have hTinf : T.Infinite := hu
    have _ : Infinite ↥T := Set.infinite_coe_iff.mpr hTinf
    let e : ℕ ↪ ↥T := Infinite.natEmbedding ↥T
    let T₁ : Set I := {i : I | ∃ k : ℕ, (e (2 * k) : I) = i}
    let T₂ : Set I := {i : I | ∃ k : ℕ, (e (2 * k + 1) : I) = i}
    have hT₁_sub : T₁ ⊆ T := by rintro _ ⟨k, rfl⟩; exact (e (2 * k)).2
    have hT₂_sub : T₂ ⊆ T := by rintro _ ⟨k, rfl⟩; exact (e (2 * k + 1)).2
    have hT₁_inf : T₁.Infinite := by
      have hinj : Function.Injective (fun k : ℕ => (e (2 * k) : I)) := by
        intro a b hab
        have h1 : e (2 * a) = e (2 * b) := Subtype.ext hab
        have h2 : 2 * a = 2 * b := e.injective h1
        omega
      exact Set.infinite_range_of_injective hinj
    have hT₂_inf : T₂.Infinite := by
      have hinj : Function.Injective (fun k : ℕ => (e (2 * k + 1) : I)) := by
        intro a b hab
        have h1 : e (2 * a + 1) = e (2 * b + 1) := Subtype.ext hab
        have h2 : 2 * a + 1 = 2 * b + 1 := e.injective h1
        omega
      exact Set.infinite_range_of_injective hinj
    have hdisj : Disjoint T₁ T₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have h1 : e (2 * b + 1) = e (2 * a) := Subtype.ext hb
      have h2 : 2 * b + 1 = 2 * a := e.injective h1
      omega
    by_cases hmem : T₁ ∈ u
    · have hbad : T₂ ⊆ {i : I | ¬ (T₁ ∈ U i ↔ i ∈ T₁)} := by
        intro i hi hiff
        have hUi : U i = u := hT₂_sub hi
        have hiT₁ : i ∈ T₁ := hiff.mp (hUi ▸ hmem)
        exact Set.disjoint_left.mp hdisj hiT₁ hi
      exact hT₂_inf ((hcofin T₁).subset hbad)
    · have hbad : T₁ ⊆ {i : I | ¬ (T₁ ∈ U i ↔ i ∈ T₁)} := by
        intro i hi hiff
        have hUi : U i = u := hT₁_sub hi
        have hmem' : T₁ ∈ u := hUi ▸ (hiff.mpr hi)
        exact hmem hmem'
      exact hT₁_inf ((hcofin T₁).subset hbad)
  · -- Case 2: every fiber `{i | U i = u}` is finite, so pick pairwise distinct ultrafilters.
    push Not at hinf_fiber
    have hstep_x : ∀ s : Finset I, ∃ i : I, ∀ j ∈ s, U i ≠ U j := by
      intro s
      have hfin_u : (⋃ j ∈ s, {i : I | U i = U j}).Finite :=
        s.finite_toSet.biUnion fun j _ => hinf_fiber (U j)
      obtain ⟨i, _, hi⟩ := (Set.infinite_univ.sdiff hfin_u).nonempty
      refine ⟨i, fun j hj hEq => hi (Set.mem_biUnion hj hEq)⟩
    let xFin : ℕ → Finset I := Nat.rec ∅ fun _ s => insert (Classical.choose (hstep_x s)) s
    let x : ℕ → I := fun k => Classical.choose (hstep_x (xFin k))
    have hx_mem : ∀ {j k : ℕ}, j < k → x j ∈ xFin k := by
      intro j k hjk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
        · exact Finset.mem_insert_of_mem (ih hlt)
        · exact Finset.mem_insert_self _ _
    have hU_inj : Function.Injective (fun k => U (x k)) := by
      intro j k hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd hjk.symm (Classical.choose_spec (hstep_x (xFin k)) (x j) (hx_mem hlt))
      · rfl
      · exact absurd hjk (Classical.choose_spec (hstep_x (xFin j)) (x k) (hx_mem hgt))
    -- Extract a Hausdorff-separated sequence `(y_k, E_k)` with `E_k` pairwise disjoint and `E_k ∈ U (y_k)`.
    have hsplit : ∀ (S : Set ℕ) (R : Set I), S.Infinite →
        (∀ m ∈ S, R ∈ U (x m)) →
        ∃ (m₀ : ℕ) (E : Set I) (S' : Set ℕ),
          m₀ ∈ S ∧ E ⊆ R ∧ E ∈ U (x m₀) ∧ S' ⊆ S ∧ S'.Infinite ∧
          ∀ m ∈ S', (R \ E) ∈ U (x m) := by
      intro S R hSinf hR
      obtain ⟨m₁, hm₁⟩ := hSinf.nonempty
      obtain ⟨m₂, hm₂, hne⟩ := (hSinf.sdiff (Set.finite_singleton m₁)).nonempty
      have hne_u : U (x m₁) ≠ U (x m₂) := fun h => hne (hU_inj h).symm
      have hsep : ∃ B : Set I, B ∈ U (x m₁) ∧ Bᶜ ∈ U (x m₂) := by
        by_contra hall
        push Not at hall
        apply hne_u
        ext B
        constructor
        · intro hB1
          exact (hcompl (x m₂) B).mpr (hall B hB1)
        · intro hB2
          by_contra hnot1
          have hc1 : Bᶜ ∈ U (x m₁) := (hcompl (x m₁) Bᶜ).mpr (by rwa [compl_compl])
          have hnot2 : Bᶜᶜ ∉ U (x m₂) := hall Bᶜ hc1
          rw [compl_compl] at hnot2
          exact hnot2 hB2
      obtain ⟨B, hB1, hB2⟩ := hsep
      let S₁ : Set ℕ := {m ∈ S | B ∈ U (x m)}
      let S₂ : Set ℕ := {m ∈ S | Bᶜ ∈ U (x m)}
      have hunion : S ⊆ S₁ ∪ S₂ := by
        intro m hm
        by_cases hBm : B ∈ U (x m)
        · exact Or.inl ⟨hm, hBm⟩
        · exact Or.inr ⟨hm, (hcompl (x m) Bᶜ).mpr (by rwa [compl_compl])⟩
      by_cases hS₂inf : S₂.Infinite
      · refine ⟨m₁, R ∩ B, S₂, hm₁, Set.inter_subset_left, hinter (x m₁) R B (hR m₁ hm₁) hB1,
          fun _ h => h.1, hS₂inf, fun m hm => ?_⟩
        refine hmono (x m) (R ∩ Bᶜ) (R \ (R ∩ B)) ?_ (hinter (x m) R Bᶜ (hR m hm.1) hm.2)
        intro i ⟨hiR, hiBc⟩
        exact ⟨hiR, fun h => hiBc h.2⟩
      · have hS₁inf : S₁.Infinite := by
          intro hS₁fin
          exact hSinf ((hS₁fin.union (Set.not_infinite.mp hS₂inf)).subset hunion)
        refine ⟨m₂, R ∩ Bᶜ, S₁, hm₂, Set.inter_subset_left, hinter (x m₂) R Bᶜ (hR m₂ hm₂) hB2,
          fun _ h => h.1, hS₁inf, fun m hm => ?_⟩
        refine hmono (x m) (R ∩ B) (R \ (R ∩ Bᶜ)) ?_ (hinter (x m) R B (hR m hm.1) hm.2)
        intro i ⟨hiR, hiB⟩
        exact ⟨hiR, fun h => h.2 hiB⟩
    -- Build the recursive state `(S_k, R_k)` maintaining `S_k.Infinite` and `∀ m ∈ S_k, R_k ∈ U (x m)`.
    let State := { p : Set ℕ × Set I // p.1.Infinite ∧ ∀ m ∈ p.1, p.2 ∈ U (x m) }
    let init : State := ⟨(Set.univ, Set.univ), Set.infinite_univ, fun m _ => huniv (x m)⟩
    let next : State → State := fun st =>
      let h := hsplit st.1.1 st.1.2 st.2.1 st.2.2
      let m₀ := Classical.choose h
      let h1 := Classical.choose_spec h
      let E := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let S' := Classical.choose h2
      let h3 := Classical.choose_spec h2
      ⟨(S', st.1.2 \ E), h3.2.2.2.2.1, h3.2.2.2.2.2⟩
    let stSeq : ℕ → State := Nat.rec init fun _ s => next s
    let mSeq : ℕ → ℕ := fun k =>
      Classical.choose (hsplit (stSeq k).1.1 (stSeq k).1.2 (stSeq k).2.1 (stSeq k).2.2)
    let ESeq : ℕ → Set I := fun k =>
      Classical.choose (Classical.choose_spec
        (hsplit (stSeq k).1.1 (stSeq k).1.2 (stSeq k).2.1 (stSeq k).2.2))
    let y : ℕ → I := fun k => x (mSeq k)
    have hE_mem : ∀ k : ℕ, ESeq k ∈ U (y k) := fun k =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hsplit (stSeq k).1.1 (stSeq k).1.2 (stSeq k).2.1 (stSeq k).2.2)))).2.2.1
    have hE_sub_R : ∀ k : ℕ, ESeq k ⊆ (stSeq k).1.2 := fun k =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hsplit (stSeq k).1.1 (stSeq k).1.2 (stSeq k).2.1 (stSeq k).2.2)))).2.1
    have hR_step : ∀ k : ℕ, (stSeq (k + 1)).1.2 = (stSeq k).1.2 \ ESeq k := fun _ => rfl
    have hR_anti : ∀ {j k : ℕ}, j ≤ k → (stSeq k).1.2 ⊆ (stSeq j).1.2 := by
      intro j k hjk
      induction k with
      | zero =>
        have hj : j = 0 := by omega
        rw [hj]
      | succ k ih =>
        rcases Nat.le_succ_iff.mp hjk with hle | rfl
        · exact (hR_step k ▸ Set.sdiff_subset).trans (ih hle)
        · exact Set.Subset.rfl
    have hE_disj : Pairwise fun j k => Disjoint (ESeq j) (ESeq k) := by
      intro j k hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.disjoint_left]
        intro a haj hak
        have hsub : ESeq k ⊆ (stSeq (j + 1)).1.2 := (hE_sub_R k).trans (hR_anti (Nat.succ_le_of_lt hlt))
        have ha_diff : a ∈ (stSeq j).1.2 \ ESeq j := hR_step j ▸ hsub hak
        exact ha_diff.2 haj
      · rw [Set.disjoint_left]
        intro a haj hak
        have hsub : ESeq j ⊆ (stSeq (k + 1)).1.2 := (hE_sub_R j).trans (hR_anti (Nat.succ_le_of_lt hgt))
        have ha_diff : a ∈ (stSeq k).1.2 \ ESeq k := hR_step k ▸ hsub haj
        exact ha_diff.2 hak
    have hy_inj : Function.Injective y := by
      intro j k hjk
      by_contra hne
      have hEj : ESeq j ∈ U (y j) := hE_mem j
      have hEk : ESeq k ∈ U (y j) := hjk ▸ hE_mem k
      have hinter_empty : ESeq j ∩ ESeq k = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hE_disj hne)
      have hempty_mem : (∅ : Set I) ∈ U (y j) := hinter_empty ▸ hinter (y j) _ _ hEj hEk
      exact hnonprinc (y j) ∅ Set.finite_empty hempty_mem
    -- Thin to an infinite `C ⊆ ℕ` with `∀ j ∈ C, ∀ k ∈ C, j ≠ k → y j ∉ ESeq k`.
    let hit : ℕ → ℕ := fun j => if h : ∃ k : ℕ, y j ∈ ESeq k then Classical.choose h else j
    obtain ⟨C, hCinf, hCindep⟩ := exists_infinite_indep_nat hit
    have hno_hit : ∀ j ∈ C, ∀ k ∈ C, j ≠ k → y j ∉ ESeq k := by
      intro j hj k hk hne hmem
      have hex : ∃ t : ℕ, y j ∈ ESeq t := ⟨k, hmem⟩
      have hhit_eq : hit j = Classical.choose hex := dif_pos hex
      have hmem_choose : y j ∈ ESeq (Classical.choose hex) := Classical.choose_spec hex
      have hchoose_eq : Classical.choose hex = k := by
        by_contra hne'
        exact Set.disjoint_left.mp (hE_disj hne') hmem_choose hmem
      exact hCindep j hj k hk hne (hhit_eq.trans hchoose_eq)
    -- Set `A := ⋃ k ∈ C, (ESeq k \ {y k})`.
    let A : Set I := ⋃ k ∈ C, (ESeq k \ {y k})
    have hbad : (y '' C) ⊆ {i : I | ¬ (A ∈ U i ↔ i ∈ A)} := by
      rintro _ ⟨k, hk, rfl⟩ hiff
      have hFk_mem : ESeq k \ {y k} ∈ U (y k) := by
        have hcomp_mem : ({y k} : Set I)ᶜ ∈ U (y k) :=
          (hcompl (y k) ({y k}ᶜ)).mpr (by rw [compl_compl]; exact hnonprinc (y k) {y k} (Set.finite_singleton _))
        exact hinter (y k) (ESeq k) ({y k}ᶜ) (hE_mem k) hcomp_mem
      have hA_mem : A ∈ U (y k) :=
        hmono (y k) (ESeq k \ {y k}) A
          (Set.subset_biUnion_of_mem (u := fun j => ESeq j \ {y j}) hk) hFk_mem
      have hyk_in_A : y k ∈ A := hiff.mp hA_mem
      simp only [A, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hyk_in_A
      obtain ⟨j, hj, hyk_Ej, hyk_ne⟩ := hyk_in_A
      by_cases hkj : k = j
      · subst hkj
        exact hyk_ne rfl
      · exact hno_hit k hk j hj hkj hyk_Ej
    exact hCinf.image hy_inj.injOn ((hcofin A).subset hbad)

private theorem part2_center_not_maximal :
    ∀ (I G : Type*) [Infinite I] [Group G],
      (∃ g₀ : G, g₀ ≠ 1 ∧ ∀ g : G, g₀ * g = g * g₀) →
      ∀ F : InfinitePartFamily I,
        (∀ f ∈ partSubgroup I G F, f ∈ finSuppProd I G → f = 1) ∧
        ∃ K : Subgroup (I → G), partSubgroup I G F ≤ K ∧
          (∃ h ∈ K, h ∉ partSubgroup I G F) ∧
          ∀ f ∈ K, f ∈ finSuppProd I G → f = 1 := by
  intro I G _ _ ⟨g₀, hg₀_ne, hg₀_comm⟩ F
  refine ⟨partSubgroup_triv_inter F, ?_⟩
  by_contra hmax
  push Not at hmax
  -- For any `A : Set I`, `χ_A` commutes with every element of `I → G`.
  let chi : Set I → (I → G) := fun A i => if i ∈ A then g₀ else 1
  have hchi_comm : ∀ (A : Set I) (f : I → G), chi A * f = f * chi A := by
    intro A f
    funext i
    simp only [Pi.mul_apply, chi]
    split_ifs
    · exact hg₀_comm (f i)
    · rw [one_mul, mul_one]
  have hchi_zpow_comm : ∀ (A : Set I) (k : ℤ) (f : I → G), (chi A) ^ k * f = f * (chi A) ^ k := by
    intro A k f
    funext i
    simp only [Pi.mul_apply, Pi.pow_apply, chi]
    have hpow : (if i ∈ A then g₀ else (1 : G)) ^ k = if i ∈ A then g₀ ^ k else 1 := by
      split_ifs <;> simp
    rw [hpow]
    split_ifs
    · exact Commute.zpow_left (hg₀_comm (f i)) k
    · rw [one_mul, mul_one]
  -- Subgroup `K_A = {f * (chi A)^k | f ∈ H, k : ℤ}`.
  let KA : Set I → Subgroup (I → G) := fun A =>
    { carrier := {w | ∃ f ∈ partSubgroup I G F, ∃ k : ℤ, w = f * (chi A) ^ k}
      one_mem' := ⟨1, (partSubgroup I G F).one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨f₁, hf₁, k₁, rfl⟩ ⟨f₂, hf₂, k₂, rfl⟩
        refine ⟨f₁ * f₂, (partSubgroup I G F).mul_mem hf₁ hf₂, k₁ + k₂, ?_⟩
        rw [zpow_add, mul_assoc f₁ ((chi A) ^ k₁), ← mul_assoc ((chi A) ^ k₁) f₂,
          hchi_zpow_comm A k₁ f₂, mul_assoc f₁ f₂, mul_assoc]
      inv_mem' := by
        rintro _ ⟨f, hf, k, rfl⟩
        refine ⟨f⁻¹, (partSubgroup I G F).inv_mem hf, -k, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, hchi_zpow_comm A (-k) f⁻¹] }
  -- Maximality of `partSubgroup I G F` forces an `F`-constant Bool approximation `ψ_A` for every `A`.
  have hex_approx : ∀ A : Set I,
      ∃ (ψ : I → Bool), (∃ P ∈ F.parts, ∀ i j : I, P.r i j → ψ i = ψ j) ∧
        Set.Finite {i : I | ψ i ≠ decide (i ∈ A)} := by
    intro A
    by_cases hchi_in : chi A ∈ partSubgroup I G F
    · obtain ⟨P, hP, hPconst⟩ := hchi_in
      refine ⟨fun i => decide (chi A i ≠ 1),
        ⟨P, hP, fun i j hij => by dsimp only; rw [hPconst i j hij]⟩, ?_⟩
      have hempty : {i : I | decide (chi A i ≠ 1) ≠ decide (i ∈ A)} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, chi]
        split_ifs with hi <;> simp [hg₀_ne, hi]
      rw [hempty]
      exact Set.finite_empty
    · have hle : partSubgroup I G F ≤ KA A := fun f hf => ⟨f, hf, 0, by simp⟩
      have hchi_mem : chi A ∈ KA A := ⟨1, (partSubgroup I G F).one_mem, 1, by simp⟩
      obtain ⟨w, hwKA, hwfin, hwne⟩ := hmax (KA A) hle ⟨chi A, hchi_mem, hchi_in⟩
      obtain ⟨f, hfH, k, rfl⟩ := hwKA
      have hgk_ne : g₀ ^ k ≠ 1 := by
        intro hgk1
        have hchik1 : (chi A) ^ k = 1 := by
          funext i
          simp only [Pi.pow_apply, Pi.one_apply, chi]
          split_ifs <;> simp [hgk1]
        rw [hchik1, mul_one] at hwfin hwne
        exact hwne (partSubgroup_triv_inter F f hfH hwfin)
      have hf_invH : f⁻¹ ∈ partSubgroup I G F := (partSubgroup I G F).inv_mem hfH
      obtain ⟨P, hP, hPconst⟩ := hf_invH
      refine ⟨fun i => decide (f⁻¹ i ≠ 1),
        ⟨P, hP, fun i j hij => by dsimp only; rw [hPconst i j hij]⟩, ?_⟩
      refine hwfin.subset fun i hi => ?_
      intro hw1
      apply hi
      have hfi : f⁻¹ i = ((chi A) ^ k) i := by
        have h1 : f i * ((chi A) ^ k) i = 1 := hw1
        have h2 : f⁻¹ i * (f i * ((chi A) ^ k) i) = f⁻¹ i * 1 := congrArg (f⁻¹ i * ·) h1
        simp only [Pi.inv_apply, ← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
        exact h2.symm
      dsimp only
      rw [hfi]
      simp only [Pi.pow_apply, chi]
      split_ifs with hiA
      · simp [hgk_ne, hiA]
      · simp [hiA]
  -- Uniqueness of `F`-constant Bool approximations agreeing cofinitely.
  have huniq : ∀ {ψ₁ ψ₂ : I → Bool} {A : Set I},
      (∃ P ∈ F.parts, ∀ i j : I, P.r i j → ψ₁ i = ψ₁ j) →
      (∃ P ∈ F.parts, ∀ i j : I, P.r i j → ψ₂ i = ψ₂ j) →
      Set.Finite {i : I | ψ₁ i ≠ decide (i ∈ A)} →
      Set.Finite {i : I | ψ₂ i ≠ decide (i ∈ A)} →
      ψ₁ = ψ₂ := by
    rintro ψ₁ ψ₂ A ⟨P₁, hP₁, h1⟩ ⟨P₂, hP₂, h2⟩ hfin₁ hfin₂
    funext i
    by_contra hne
    have hinf_cls : Set.Infinite {j : I | (P₁ ⊓ P₂).r i j} :=
      F.inf_classes (P₁ ⊓ P₂) (F.inf_closed P₁ hP₁ P₂ hP₂) i
    have hsub : {j : I | (P₁ ⊓ P₂).r i j} ⊆
        {j : I | ψ₁ j ≠ decide (j ∈ A)} ∪ {j : I | ψ₂ j ≠ decide (j ∈ A)} := by
      intro j hj
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      have h1j : ψ₁ i = ψ₁ j := h1 i j hj.1
      have h2j : ψ₂ i = ψ₂ j := h2 i j hj.2
      exact hne (by rw [h1j, h2j, hnot.1, hnot.2])
    exact hinf_cls ((hfin₁.union hfin₂).subset hsub)
  let psi : Set I → (I → Bool) := fun A => Classical.choose (hex_approx A)
  have hpsi_const : ∀ A : Set I, ∃ P ∈ F.parts, ∀ i j : I, P.r i j → psi A i = psi A j :=
    fun A => (Classical.choose_spec (hex_approx A)).1
  have hpsi_cofin : ∀ A : Set I, Set.Finite {i : I | psi A i ≠ decide (i ∈ A)} :=
    fun A => (Classical.choose_spec (hex_approx A)).2
  -- Define `U i := {A | psi A i = true}` and verify all ultrafilter axioms!
  let U : I → Set (Set I) := fun i => {A : Set I | psi A i = true}
  have hpsi_fin : ∀ (A : Set I), A.Finite → psi A = fun _ => false := by
    intro A hAfin
    obtain ⟨P₀, hP₀⟩ := F.nonempty
    refine huniq (hpsi_const A) ⟨P₀, hP₀, fun _ _ _ => rfl⟩ (hpsi_cofin A) ?_
    refine hAfin.subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hi
    by_contra hnot
    exact hi (by simp [hnot])
  have hpsi_univ : psi Set.univ = fun _ => true := by
    obtain ⟨P₀, hP₀⟩ := F.nonempty
    refine huniq (hpsi_const Set.univ) ⟨P₀, hP₀, fun _ _ _ => rfl⟩ (hpsi_cofin Set.univ) ?_
    simp
  have hpsi_inter : ∀ A B : Set I, psi (A ∩ B) = fun i => psi A i && psi B i := by
    intro A B
    obtain ⟨P₁, hP₁, h1⟩ := hpsi_const A
    obtain ⟨P₂, hP₂, h2⟩ := hpsi_const B
    refine huniq (hpsi_const (A ∩ B))
      ⟨P₁ ⊓ P₂, F.inf_closed P₁ hP₁ P₂ hP₂, fun i j hij => by rw [h1 i j hij.1, h2 i j hij.2]⟩
      (hpsi_cofin (A ∩ B)) ?_
    refine ((hpsi_cofin A).union (hpsi_cofin B)).subset fun i hi => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    apply hi
    rw [hnot.1, hnot.2]
    simp [Set.mem_inter_iff]
  have hpsi_compl : ∀ A : Set I, psi Aᶜ = fun i => !(psi A i) := by
    intro A
    obtain ⟨P, hP, h1⟩ := hpsi_const A
    refine huniq (hpsi_const Aᶜ) ⟨P, hP, fun i j hij => by rw [h1 i j hij]⟩ (hpsi_cofin Aᶜ) ?_
    refine (hpsi_cofin A).subset fun i hi => ?_
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    apply hi
    rw [hnot]
    simp [Set.mem_compl_iff]
  exact no_cofinite_ultrafilter_family U
    (fun i A hAfin hmem => by
      have h1 : psi A i = false := congrFun (hpsi_fin A hAfin) i
      change psi A i = true at hmem
      rw [h1] at hmem
      exact Bool.false_ne_true hmem)
    (fun i => congrFun hpsi_univ i)
    (fun i A B hA hB => by
      change psi (A ∩ B) i = true
      rw [congrFun (hpsi_inter A B) i, hA, hB]
      rfl)
    (fun i A B hAB hA => by
      have hEq : A ∩ B = A := Set.inter_eq_left.mpr hAB
      have h1 : (psi A i && psi B i) = true := by
        rw [← congrFun (hpsi_inter A B) i, hEq]
        exact hA
      exact (Bool.and_eq_true _ _).mp h1 |>.2)
    (fun i A => by
      change psi A i = true ↔ ¬ (psi Aᶜ i = true)
      rw [congrFun (hpsi_compl A) i]
      cases psi A i <;> decide)
    (fun A => by
      refine (hpsi_cofin A).subset fun i hi => ?_
      intro heq
      apply hi
      change psi A i = true ↔ i ∈ A
      rw [heq]
      exact decide_eq_true_iff)

/-! ### Part (iii): Maximality for every finite non-abelian simple group (including `A_5`) -/

private inductive GWord (G : Type*)
  | const : G → GWord G
  | var : GWord G
  | mul : GWord G → GWord G → GWord G
  | inv : GWord G → GWord G

private def GWord.eval {G : Type*} [Group G] : GWord G → G → G
  | .const c, _ => c
  | .var, x => x
  | .mul w₁ w₂, x => w₁.eval x * w₂.eval x
  | .inv w, x => (w.eval x)⁻¹

private noncomputable def GWord.evalOn {I G : Type*} [Group G] (C : Set I) :
    GWord G → (I → G) → (I → G)
  | .const c, _ => fun i => if i ∈ C then c else 1
  | .var, x => x
  | .mul w₁ w₂, x => w₁.evalOn C x * w₂.evalOn C x
  | .inv w, x => (w.evalOn C x)⁻¹

private lemma GWord.evalOn_of_mem {I G : Type*} [Group G] {C : Set I} (w : GWord G) (x : I → G)
    {i : I} (hi : i ∈ C) : w.evalOn C x i = w.eval (x i) := by
  induction w with
  | const c => simp [GWord.evalOn, GWord.eval, hi]
  | var => rfl
  | mul w₁ w₂ ih₁ ih₂ => simp only [GWord.evalOn, GWord.eval, Pi.mul_apply, ih₁, ih₂]
  | inv w ih => simp only [GWord.evalOn, GWord.eval, Pi.inv_apply, ih]

private lemma GWord.evalOn_mem_subgroup {I G : Type*} [Group G] {K : Subgroup (I → G)}
    {C : Set I} (hC : ∀ c : G, (fun i => if i ∈ C then c else 1) ∈ K)
    {x : I → G} (hx : x ∈ K) (w : GWord G) : w.evalOn C x ∈ K := by
  induction w with
  | const c => exact hC c
  | var => exact hx
  | mul w₁ w₂ ih₁ ih₂ => exact K.mul_mem ih₁ ih₂
  | inv w ih => exact K.inv_mem ih

private def GWord.shift {G : Type*} [Group G] (g : G) : GWord G → GWord G
  | .const c => .const c
  | .var => .mul (.const g⁻¹) .var
  | .mul w₁ w₂ => .mul (w₁.shift g) (w₂.shift g)
  | .inv w => .inv (w.shift g)

private lemma GWord.eval_shift {G : Type*} [Group G] (g : G) (w : GWord G) (x : G) :
    (w.shift g).eval x = w.eval (g⁻¹ * x) := by
  induction w with
  | const c => rfl
  | var => rfl
  | mul w₁ w₂ ih₁ ih₂ => simp only [GWord.shift, GWord.eval, ih₁, ih₂]
  | inv w ih => simp only [GWord.shift, GWord.eval, ih]

private lemma simple_nonabelian_exists_noncomm_conj {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ c : G, a * (c * b * c⁻¹) * a⁻¹ * (c * b * c⁻¹)⁻¹ ≠ 1 := by
  by_contra hall
  push Not at hall
  have hcomm_conj : ∀ c : G, c * b * c⁻¹ ∈ Subgroup.centralizer ({a} : Set G) := by
    intro c
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 := hall c
    have h2 : a * (c * b * c⁻¹) * a⁻¹ = c * b * c⁻¹ := eq_of_mul_inv_eq_one h1
    have h3 := congrArg (· * a) h2
    simpa [mul_assoc] using h3.symm
  have hnc_le : Subgroup.normalClosure ({b} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    rintro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hconj⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rcases isConj_iff.mp hconj with ⟨c, rfl⟩
    exact hcomm_conj c
  have hnc_ne : Subgroup.normalClosure ({b} : Set G) ≠ ⊥ := by
    intro hbot
    have hb_mem : b ∈ Subgroup.normalClosure ({b} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton b)
    rw [hbot, Subgroup.mem_bot] at hb_mem
    exact hb hb_mem
  have hnc_top : Subgroup.normalClosure ({b} : Set G) = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left hnc_ne
  have hcent_top : Subgroup.centralizer ({a} : Set G) = ⊤ :=
    top_unique (hnc_top ▸ hnc_le)
  have ha_center : a ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({a} : Set G) := by rw [hcent_top]; trivial
    exact Subgroup.mem_centralizer_singleton_iff.mp hg
  have hcenter_ne : Subgroup.center G ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.mem_bot] at ha_center
    exact ha ha_center
  have hcenter_top : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left hcenter_ne
  obtain ⟨x, y, hxy⟩ := hnonab
  have hx_center : x ∈ Subgroup.center G := by rw [hcenter_top]; trivial
  exact hxy ((Subgroup.mem_center_iff.mp hx_center y).symm)

private lemma exists_indicator_word_simple {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (g : G) :
    ∃ w : GWord G, w.eval g ≠ 1 ∧ ∀ h : G, h ≠ g → w.eval h = 1 := by
  have haux : ∀ S : Finset G, (1 : G) ∉ S →
      ∃ w : GWord G, w.eval 1 ≠ 1 ∧ ∀ h ∈ S, w.eval h = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨a, b, hab⟩ := hnonab
      have ha : a ≠ 1 := by intro h; subst h; simp at hab
      exact ⟨GWord.const a, ha, by simp⟩
    | insert h s hhs ih =>
      intro h1_not
      have hne1 : h ≠ 1 := fun heq => h1_not (heq ▸ Finset.mem_insert_self h s)
      have h1_not_s : (1 : G) ∉ s := fun hm => h1_not (Finset.mem_insert_of_mem hm)
      obtain ⟨w₁, hw₁_1, hw₁_s⟩ := ih h1_not_s
      let w₂ : GWord G := GWord.mul (GWord.const h⁻¹) GWord.var
      have hw₂_1 : w₂.eval 1 ≠ 1 := by
        simp only [w₂, GWord.eval, mul_one, ne_eq, inv_eq_one]
        exact hne1
      have hw₂_h : w₂.eval h = 1 := by simp [w₂, GWord.eval]
      obtain ⟨c, hc⟩ := simple_nonabelian_exists_noncomm_conj hnonab hw₁_1 hw₂_1
      let conjW₂ : GWord G := GWord.mul (GWord.mul (GWord.const c) w₂) (GWord.const c⁻¹)
      let w : GWord G := GWord.mul (GWord.mul w₁ conjW₂) (GWord.mul (GWord.inv w₁) (GWord.inv conjW₂))
      refine ⟨w, ?_, ?_⟩
      · simpa [w, conjW₂, GWord.eval, mul_assoc] using hc
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxs
        · simp [w, conjW₂, GWord.eval, hw₂_h]
        · simp [w, conjW₂, GWord.eval, hw₁_s x hxs]
  obtain ⟨w₀, hw₀_1, hw₀_rest⟩ := haux (Finset.univ.erase 1) (Finset.notMem_erase 1 _)
  refine ⟨w₀.shift g, ?_, ?_⟩
  · rw [GWord.eval_shift, inv_mul_cancel]
    exact hw₀_1
  · intro h hne
    rw [GWord.eval_shift]
    apply hw₀_rest
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h1
    apply hne
    have := congrArg (g * ·) h1
    simpa [mul_assoc] using this

private theorem part3_simple_maximal_general :
    ∀ (I G : Type*) [Infinite I] [Group G] [Fintype G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) →
      ∃ F : InfinitePartFamily I,
        (∀ f ∈ partSubgroup I G F, f ∈ finSuppProd I G → f = 1) ∧
        ∀ K : Subgroup (I → G), partSubgroup I G F ≤ K →
          (∀ f ∈ K, f ∈ finSuppProd I G → f = 1) → K = partSubgroup I G F := by
  intro I G _ _ _ _ hnonab
  let Adm : Set (Set (Setoid I)) :=
    { S | S.Nonempty ∧ (∀ P ∈ S, ∀ i : I, Set.Infinite {j : I | P.r i j}) ∧
          ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ⊓ P₂ ∈ S }
  have htop_mem : ({⊤} : Set (Setoid I)) ∈ Adm := by
    refine ⟨⟨⊤, Set.mem_singleton ⊤⟩, ?_, ?_⟩
    · rintro P rfl i
      have huniv : {j : I | (⊤ : Setoid I).r i j} = Set.univ := by ext j; simp
      rw [huniv]
      exact Set.infinite_univ
    · rintro P₁ rfl P₂ rfl
      simp
  have hzorn : ∃ M ∈ Adm, ∀ S ∈ Adm, M ⊆ S → S = M := by
    obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty Adm (by
      intro c hc hchain hcn
      refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨S₀, hS₀c⟩ := hcn
        obtain ⟨P₀, hP₀⟩ := (hc hS₀c).1
        exact ⟨P₀, Set.mem_sUnion.mpr ⟨S₀, hS₀c, hP₀⟩⟩
      · rintro P ⟨S, hSc, hPS⟩ i
        exact (hc hSc).2.1 P hPS i
      · rintro P₁ ⟨S₁, hS₁c, hP₁⟩ P₂ ⟨S₂, hS₂c, hP₂⟩
        rcases hchain.total hS₁c hS₂c with h12 | h21
        · exact Set.mem_sUnion.mpr ⟨S₂, hS₂c, (hc hS₂c).2.2 P₁ (h12 hP₁) P₂ hP₂⟩
        · exact Set.mem_sUnion.mpr ⟨S₁, hS₁c, (hc hS₁c).2.2 P₁ hP₁ P₂ (h21 hP₂)⟩)
      ({⊤} : Set (Setoid I)) htop_mem
    exact ⟨M, hMmax.prop, fun S hSadm hMS => (hMmax.eq_of_subset hSadm hMS).symm⟩
  obtain ⟨M, ⟨hMne, hMinf, hMclosed⟩, hMmax⟩ := hzorn
  let F : InfinitePartFamily I := ⟨M, hMne, hMinf, hMclosed⟩
  refine ⟨F, partSubgroup_triv_inter F, ?_⟩
  intro K hFK hKtriv
  apply le_antisymm _ hFK
  intro x hxK
  by_contra hx_notF
  let Qx : Setoid I := Setoid.ker x
  have hex_fin : ∃ P ∈ M, ∃ i₀ : I, Set.Finite {j : I | P.r i₀ j ∧ x i₀ = x j} := by
    by_contra hall_inf
    push Not at hall_inf
    let M' : Set (Setoid I) := M ∪ { R | ∃ P ∈ M, R = P ⊓ Qx }
    have hM'adm : M' ∈ Adm := by
      refine ⟨hMne.mono Set.subset_union_left, ?_, ?_⟩
      · rintro R (hRM | ⟨P, hPM, rfl⟩) i
        · exact hMinf R hRM i
        · exact hall_inf P hPM i
      · rintro R₁ (hR₁ | ⟨P₁, hP₁, rfl⟩) R₂ (hR₂ | ⟨P₂, hP₂, rfl⟩)
        · exact Or.inl (hMclosed R₁ hR₁ R₂ hR₂)
        · exact Or.inr ⟨R₁ ⊓ P₂, hMclosed R₁ hR₁ P₂ hP₂, (inf_assoc R₁ P₂ Qx).symm⟩
        · exact Or.inr ⟨P₁ ⊓ R₂, hMclosed P₁ hP₁ R₂ hR₂, by
            rw [inf_assoc, inf_comm Qx R₂, ← inf_assoc]⟩
        · exact Or.inr ⟨P₁ ⊓ P₂, hMclosed P₁ hP₁ P₂ hP₂, by
            rw [inf_assoc, ← inf_assoc Qx P₂ Qx, inf_comm Qx P₂, inf_assoc P₂ Qx Qx, inf_idem,
              ← inf_assoc]⟩
    have hM'eq : M' = M := hMmax M' hM'adm Set.subset_union_left
    obtain ⟨P₀, hP₀⟩ := hMne
    have hP₀Qx : P₀ ⊓ Qx ∈ M := hM'eq ▸ Or.inr ⟨P₀, hP₀, rfl⟩
    have hxF : x ∈ partSubgroup I G F :=
      ⟨P₀ ⊓ Qx, hP₀Qx, fun i j hij => hij.2⟩
    exact hx_notF hxF
  obtain ⟨P, hPM, i₀, hFin⟩ := hex_fin
  let g : G := x i₀
  let C : Set I := {j : I | P.r i₀ j}
  let Fset : Set I := {j : I | P.r i₀ j ∧ g = x j}
  have hC_mem : ∀ c : G, (fun i => if i ∈ C then c else 1) ∈ K := by
    intro c
    apply hFK
    refine ⟨P, hPM, fun i j hij => ?_⟩
    have hiff : i ∈ C ↔ j ∈ C :=
      ⟨fun hi => P.trans hi hij, fun hj => P.trans hj (P.symm hij)⟩
    simp only [hiff]
  obtain ⟨w, hwg_ne, hw_rest⟩ := exists_indicator_word_simple hnonab g
  obtain ⟨b, hb⟩ := simple_nonabelian_exists_noncomm_conj hnonab hwg_ne hwg_ne
  let b₀ : G := b * w.eval g * b⁻¹
  have hcomm_ne : b₀ * w.eval g * b₀⁻¹ * (w.eval g)⁻¹ ≠ 1 := by
    intro heq
    have h1 : b₀ * w.eval g = w.eval g * b₀ := by
      have h2 := eq_of_mul_inv_eq_one heq
      have h3 := congrArg (· * b₀) h2
      simpa [mul_assoc] using h3
    have h4 : w.eval g * b₀ * (w.eval g)⁻¹ * b₀⁻¹ = 1 := by
      rw [← h1]
      group
    exact hb h4
  let w' : GWord G := GWord.mul (GWord.mul (GWord.const b₀) w)
    (GWord.mul (GWord.inv (GWord.const b₀)) (GWord.inv w))
  let z : I → G := w'.evalOn C x
  have hzK : z ∈ K := w'.evalOn_mem_subgroup hC_mem hxK
  have hz_supp : {i : I | z i ≠ 1} ⊆ Fset := by
    intro i hi
    by_cases hiC : i ∈ C
    · refine ⟨hiC, ?_⟩
      by_contra hne
      apply hi
      rw [show z i = w'.eval (x i) from w'.evalOn_of_mem x hiC]
      simp [w', GWord.eval, hw_rest (x i) (Ne.symm hne)]
    · exfalso
      apply hi
      simp only [z, w', GWord.evalOn, Pi.mul_apply, Pi.inv_apply, hiC, ↓reduceIte,
        one_mul, inv_one, mul_inv_cancel]
  have hz_fin : z ∈ finSuppProd I G := hFin.subset hz_supp
  have hz_eq1 : z = 1 := hKtriv z hzK hz_fin
  have hzi₀ : z i₀ = 1 := congrFun hz_eq1 i₀
  have hi₀C : i₀ ∈ C := P.refl i₀
  rw [show z i₀ = w'.eval (x i₀) from w'.evalOn_of_mem x hi₀C] at hzi₀
  simp only [w', GWord.eval, mul_assoc] at hzi₀
  exact hcomm_ne (by simpa [mul_assoc] using hzi₀)

private theorem part3_simple_maximal :
    (∀ (I G : Type*) [Infinite I] [Group G] [Fintype G] [IsSimpleGroup G],
        (∃ a b : G, a * b ≠ b * a) →
        ∃ F : InfinitePartFamily I,
          (∀ f ∈ partSubgroup I G F, f ∈ finSuppProd I G → f = 1) ∧
          ∀ K : Subgroup (I → G), partSubgroup I G F ≤ K →
            (∀ f ∈ K, f ∈ finSuppProd I G → f = 1) → K = partSubgroup I G F) ∧
      ∀ (I : Type*) [Infinite I],
        ∃ F : InfinitePartFamily I,
          (∀ f ∈ partSubgroup I (alternatingGroup (Fin 5)) F,
            f ∈ finSuppProd I (alternatingGroup (Fin 5)) → f = 1) ∧
          ∀ K : Subgroup (I → alternatingGroup (Fin 5)),
            partSubgroup I (alternatingGroup (Fin 5)) F ≤ K →
            (∀ f ∈ K, f ∈ finSuppProd I (alternatingGroup (Fin 5)) → f = 1) →
            K = partSubgroup I (alternatingGroup (Fin 5)) F := by
  refine ⟨part3_simple_maximal_general, fun I _ =>
    part3_simple_maximal_general I (alternatingGroup (Fin 5)) ?_⟩
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
  have hσ : σ ∈ alternatingGroup (Fin 5) := by
    change Equiv.Perm.sign σ = 1
    simp [σ, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
  have hτ : τ ∈ alternatingGroup (Fin 5) := by
    change Equiv.Perm.sign τ = 1
    simp [τ, map_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
  refine ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩, ?_⟩
  intro heq
  have hval : σ * τ = τ * σ := congrArg Subtype.val heq
  have h0 : (σ * τ) 0 = (τ * σ) 0 := congrArg (fun f => f 0) hval
  revert h0
  decide

end OMA.S_mo_53505_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_53505_c2.main :=
  ⟨OMA.S_mo_53505_c2.Proof.part1_parent,
   OMA.S_mo_53505_c2.Proof.part2_center_not_maximal,
   OMA.S_mo_53505_c2.Proof.part3_simple_maximal⟩
