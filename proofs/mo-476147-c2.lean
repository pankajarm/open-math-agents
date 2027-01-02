import OMAStatements.S_mo_476147_c2

/-!
Proof of `OMA.S_mo_476147_c2.main` (full topological classification of the space `OrderSpace k` of
monomial orders on `ℕ^k`: not a closed `k`-ball for `k ≥ 1`, singleton for `k = 1`, and Sikora's
theorem `OrderSpace k ≃ₜ (ℕ → Bool)` for all `k ≥ 2`).

Credit: @pankajarm (corrected edition and Sikora classification); preserves the non-ball proof
from `proofs/mo-476147.lean` by @xor2k (PR #194531).
-/

noncomputable section

namespace OMA.Mo476147C2

open OMA.S_mo_476147_c2

private lemma part1 :
    ∀ k : ℕ, 1 ≤ k →
      ¬ Nonempty (OrderSpace k ≃ₜ
        ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) := by
  intro k hk ⟨e⟩
  have _ : TotallyDisconnectedSpace
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := e.totallyDisconnectedSpace
  have _ : PreconnectedSpace
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hs := subsingleton_of_preconnected_totallyDisconnected
    (α := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1))
  let i : Fin k := ⟨0, hk⟩
  have h1 : (EuclideanSpace.single i (1 : ℝ)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    simp
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    simp
  have := congrArg Subtype.val (hs.elim ⟨_, h1⟩ ⟨_, h0⟩)
  have h2 := congrArg (fun v => v i) this
  simp at h2

private lemma part2 : Nonempty (OrderSpace 1 ≃ₜ Unit) := by
  have hne : Nonempty (OrderSpace 1) :=
    ⟨⟨comparisons (MonomialOrder.lex (σ := Fin 1)), MonomialOrder.lex, rfl⟩⟩
  have hsub : Subsingleton (OrderSpace 1) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a.2 with ⟨m₁, hm₁⟩
    rcases b.2 with ⟨m₂, hm₂⟩
    rw [← hm₁, ← hm₂]
    funext ⟨u, v⟩
    have hlt : ∀ m : MonomialOrder (Fin 1), m.toSyn u < m.toSyn v ↔ u 0 < v 0 := by
      intro m
      constructor
      · intro h
        by_contra hle
        push Not at hle
        have hpt : v ≤ u := fun i => by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; exact hle
        exact not_le_of_gt h (m.toSyn_monotone hpt)
      · intro h
        have hpt : u ≤ v := fun i => by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; exact h.le
        have hne_uv : u ≠ v := fun heq => ne_of_lt h (congrArg (fun f : Fin 1 →₀ ℕ => f 0) heq)
        exact lt_of_le_of_ne (m.toSyn_monotone hpt) fun heq => hne_uv (m.toSyn.injective heq)
    simp only [comparisons]
    rw [decide_eq_decide, hlt m₁, hlt m₂]
  obtain ⟨x₀⟩ := hne
  refine ⟨{ toFun := fun _ => ()
            invFun := fun _ => x₀
            left_inv := fun x => Subsingleton.elim x₀ x
            right_inv := fun _ => rfl
            continuous_toFun := continuous_const
            continuous_invFun := continuous_const }⟩

/-! ### Section 1: Brouwer's characterization for closed perfect subsets of `ℕ → Bool` -/

private lemma exists_cylinder_subset {K : Set (ℕ → Bool)} {A : Set K}
    (hA : IsOpen A) {x : K} (hx : x ∈ A) :
    ∃ n : ℕ, ∀ y : K, (∀ i < n, y.1 i = x.1 i) → y ∈ A := by
  rw [isOpen_induced_iff] at hA
  obtain ⟨U, hU_open, hUA⟩ := hA
  have hxU : x.1 ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := hUA.symm ▸ hx
    exact this
  rw [isOpen_pi_iff] at hU_open
  obtain ⟨I, u, hu, hI_sub⟩ := hU_open x.1 hxU
  let n : ℕ := (I.sup id) + 1
  refine ⟨n, fun y hy => ?_⟩
  rw [← hUA]
  change y.1 ∈ U
  apply hI_sub
  intro i hi
  have hilt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [hy i hilt]
  exact (hu i hi).2

private def cantorCell {K : Set (ℕ → Bool)} : (n : ℕ) → (Fin n → Bool) → Set K
  | 0, _ => Set.univ
  | n + 1, f => by
    classical
    let A : Set K := @cantorCell K n (Fin.init f)
    exact if h : ∃ m : ℕ, ∃ x ∈ A, ∃ y ∈ A, x.1 m ≠ y.1 m then
      {x ∈ A | x.1 (Nat.find h) = f (Fin.last n)}
    else (∅ : Set K)

private lemma cantorCell_succ_pos {K : Set (ℕ → Bool)} {n : ℕ} {f : Fin (n + 1) → Bool}
    (h : ∃ m : ℕ, ∃ x ∈ @cantorCell K n (Fin.init f), ∃ y ∈ @cantorCell K n (Fin.init f), x.1 m ≠ y.1 m) :
    @cantorCell K (n + 1) f =
      {x ∈ @cantorCell K n (Fin.init f) | x.1 (@Nat.find _ (Classical.decPred _) h) = f (Fin.last n)} := by
  classical
  change (if h' : _ then _ else (∅ : Set K)) = _
  rw [dif_pos h]

private lemma cantorCell_sub {K : Set (ℕ → Bool)} (n : ℕ) (f : Fin (n + 1) → Bool) :
    @cantorCell K (n + 1) f ⊆ @cantorCell K n (Fin.init f) := by
  classical
  intro x hx
  change x ∈ (if h : _ then _ else (∅ : Set K)) at hx
  split_ifs at hx with h
  · exact hx.1
  · exact hx.elim

private lemma brouwer_cantor {K : Set (ℕ → Bool)} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_perf : ∀ x ∈ K, ∀ n : ℕ, ∃ y ∈ K, (∀ i < n, y i = x i) ∧ y ≠ x) :
    Nonempty (K ≃ₜ (ℕ → Bool)) := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have hdiff_of_open : ∀ {A : Set K}, IsOpen A → A.Nonempty →
      ∃ m : ℕ, ∃ x ∈ A, ∃ y ∈ A, x.1 m ≠ y.1 m := by
    intro A hA ⟨x, hxA⟩
    obtain ⟨n, hn⟩ := exists_cylinder_subset hA hxA
    obtain ⟨y, hyK, hy_eq, hy_ne⟩ := hK_perf x.1 x.2 n
    have hyA : ⟨y, hyK⟩ ∈ A := hn ⟨y, hyK⟩ hy_eq
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hy_ne
    exact ⟨m, x, hxA, ⟨y, hyK⟩, hyA, hm.symm⟩
  let cell : (n : ℕ) → (Fin n → Bool) → Set K := cantorCell
  have hcell_props : ∀ (n : ℕ) (f : Fin n → Bool),
      (cell n f).Nonempty ∧ IsClopen (cell n f) ∧
      (∀ j < n, ∀ x ∈ cell n f, ∀ y ∈ cell n f, x.1 j = y.1 j) := by
    intro n
    induction n with
    | zero =>
      intro f
      obtain ⟨x₀, hx₀⟩ := hK_ne
      exact ⟨⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩, isClopen_univ, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      intro f
      obtain ⟨hAne, hAcl, hAconst⟩ := ih (Fin.init f)
      let A := cell n (Fin.init f)
      have hdiff : ∃ m : ℕ, ∃ x ∈ A, ∃ y ∈ A, x.1 m ≠ y.1 m := hdiff_of_open hAcl.isOpen hAne
      have hcell_eq : cell (n + 1) f = {x ∈ A | x.1 (Nat.find hdiff) = f (Fin.last n)} :=
        cantorCell_succ_pos hdiff
      rw [hcell_eq]
      let m := Nat.find hdiff
      obtain ⟨x₁, hx₁A, y₁, hy₁A, hne₁⟩ := Nat.find_spec hdiff
      have hne_out : {x ∈ A | x.1 m = f (Fin.last n)}.Nonempty := by
        cases hb : f (Fin.last n) <;> cases hx : x₁.1 m <;> cases hy : y₁.1 m
        · exact ⟨x₁, hx₁A, by rw [hx]⟩
        · exact ⟨x₁, hx₁A, by rw [hx]⟩
        · exact ⟨y₁, hy₁A, by rw [hy]⟩
        · exact absurd (hx.trans hy.symm) hne₁
        · exact absurd (hx.trans hy.symm) hne₁
        · exact ⟨y₁, hy₁A, by rw [hy]⟩
        · exact ⟨x₁, hx₁A, by rw [hx]⟩
        · exact ⟨x₁, hx₁A, by rw [hx]⟩
      have hcl_coord : IsClopen {x : K | x.1 m = f (Fin.last n)} := by
        have hcont : Continuous (fun x : K => x.1 m) :=
          (continuous_apply m).comp continuous_subtype_val
        have hpre : {x : K | x.1 m = f (Fin.last n)} =
            (fun x : K => x.1 m) ⁻¹' {f (Fin.last n)} := by
          ext x; simp
        rw [hpre]
        exact ⟨isClosed_singleton.preimage hcont, (isOpen_discrete _).preimage hcont⟩
      have hcl_out : IsClopen {x ∈ A | x.1 m = f (Fin.last n)} := hAcl.inter hcl_coord
      have hconst_out : ∀ j < n + 1, ∀ x ∈ {x ∈ A | x.1 m = f (Fin.last n)},
          ∀ y ∈ {x ∈ A | x.1 m = f (Fin.last n)}, x.1 j = y.1 j := by
        intro j hj x hx y hy
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
        · exact hAconst j hjlt x hx.1 y hy.1
        · by_cases hjm : j < m
          · by_contra hneq
            exact Nat.find_min hdiff hjm ⟨x, hx.1, y, hy.1, hneq⟩
          · have hm_ge : j ≤ m := by
              by_contra hlt
              push Not at hlt
              exact hne₁ (hAconst m hlt x₁ hx₁A y₁ hy₁A)
            have hm_eq : m = j := le_antisymm (le_of_not_gt hjm) hm_ge
            rw [← hm_eq, hx.2, hy.2]
      exact ⟨hne_out, hcl_out, hconst_out⟩
  have hcell_sub : ∀ (n : ℕ) (f : Fin (n + 1) → Bool), cell (n + 1) f ⊆ cell n (Fin.init f) :=
    cantorCell_sub
  have hcell_disj : ∀ (n : ℕ) (f₁ f₂ : Fin n → Bool), f₁ ≠ f₂ → Disjoint (cell n f₁) (cell n f₂) := by
    intro n
    induction n with
    | zero =>
      intro f₁ f₂ hne
      exact absurd (Subsingleton.elim f₁ f₂) hne
    | succ n ih =>
      intro f₁ f₂ hne
      by_cases hinit : Fin.init f₁ = Fin.init f₂
      · have hlast : f₁ (Fin.last n) ≠ f₂ (Fin.last n) := by
          intro hl
          apply hne
          ext i
          refine Fin.lastCases hl (fun j => ?_) i
          exact congrFun hinit j
        obtain ⟨hAne, hAcl, _⟩ := hcell_props n (Fin.init f₁)
        have hdiff : ∃ m : ℕ, ∃ x ∈ cell n (Fin.init f₁), ∃ y ∈ cell n (Fin.init f₁), x.1 m ≠ y.1 m :=
          hdiff_of_open hAcl.isOpen hAne
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have heq₁ : cell (n + 1) f₁ = {x ∈ cell n (Fin.init f₁) | x.1 (Nat.find hdiff) = f₁ (Fin.last n)} :=
          cantorCell_succ_pos hdiff
        have hdiff₂ : ∃ m : ℕ, ∃ x ∈ cell n (Fin.init f₂), ∃ y ∈ cell n (Fin.init f₂), x.1 m ≠ y.1 m := by
          rw [← hinit]; exact hdiff
        have heq₂ : cell (n + 1) f₂ = {x ∈ cell n (Fin.init f₁) | x.1 (Nat.find hdiff) = f₂ (Fin.last n)} := by
          dsimp only [cell]
          rw [cantorCell_succ_pos hdiff₂]
          have hm_eq : Nat.find hdiff₂ = Nat.find hdiff := by
            congr 1; funext m; simp [hinit, cell]
          rw [hm_eq]
          conv_lhs => rw [← hinit]
        rw [heq₁] at hx₁
        rw [heq₂] at hx₂
        exact hlast (hx₁.2.symm.trans hx₂.2)
      · exact (ih (Fin.init f₁) (Fin.init f₂) hinit).mono
          (hcell_sub n f₁) (hcell_sub n f₂)
  let seq : (ℕ → Bool) → ℕ → Set K := fun b n => cell n (fun i : Fin n => b i.1)
  have hseq_init : ∀ (b : ℕ → Bool) (n : ℕ),
      Fin.init (fun i : Fin (n + 1) => b i.1) = (fun i : Fin n => b i.1) := by
    intro b n; ext i; rfl
  have hseq_anti : ∀ (b : ℕ → Bool) (n : ℕ), seq b (n + 1) ⊆ seq b n := by
    intro b n
    simpa [seq, hseq_init b n] using hcell_sub n (fun i : Fin (n + 1) => b i.1)
  have hseq_iInter_ne : ∀ b : ℕ → Bool, (⋂ n : ℕ, seq b n).Nonempty := fun b =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (seq b) (hseq_anti b) (fun n => (hcell_props n _).1)
      ((hcell_props 0 _).2.1.isClosed.isCompact) (fun n => (hcell_props n _).2.1.isClosed)
  let φ : (ℕ → Bool) → K := fun b => Classical.choose (hseq_iInter_ne b)
  have hφ_mem : ∀ (b : ℕ → Bool) (n : ℕ), φ b ∈ seq b n := fun b n =>
    Set.mem_iInter.mp (Classical.choose_spec (hseq_iInter_ne b)) n
  have hφ_uniq : ∀ (b : ℕ → Bool) (x : K), (∀ n : ℕ, x ∈ seq b n) → x = φ b := by
    intro b x hx
    apply Subtype.ext
    funext j
    exact (hcell_props (j + 1) _).2.2 j (Nat.lt_succ_self j) x (hx (j + 1)) (φ b) (hφ_mem b (j + 1))
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h
    funext k
    by_contra hne
    have hf_ne : (fun i : Fin (k + 1) => b₁ i.1) ≠ (fun i : Fin (k + 1) => b₂ i.1) := by
      intro heq
      exact hne (congrFun heq (Fin.last k))
    have hdisj := hcell_disj (k + 1) _ _ hf_ne
    have hm1 := hφ_mem b₁ (k + 1)
    have hm2 := hφ_mem b₂ (k + 1)
    rw [h] at hm1
    exact Set.disjoint_left.mp hdisj hm1 hm2
  have hφ_surj : Function.Surjective φ := by
    intro x
    let step : ∀ n : ℕ, { f : Fin n → Bool // x ∈ cell n f } → { f : Fin (n + 1) → Bool // x ∈ cell (n + 1) f } :=
      fun n p =>
        let A := cell n p.1
        have hprops := hcell_props n p.1
        have hdiff : ∃ m : ℕ, ∃ a ∈ A, ∃ b ∈ A, a.1 m ≠ b.1 m :=
          hdiff_of_open hprops.2.1.isOpen hprops.1
        let f' : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) p.1 (x.1 (Nat.find hdiff))
        have hf'_init : Fin.init f' = p.1 := Fin.init_snoc (α := fun _ => Bool) _ _
        have hf'_last : f' (Fin.last n) = x.1 (Nat.find hdiff) := Fin.snoc_last (α := fun _ => Bool) _ _
        have hdiff' : ∃ m : ℕ, ∃ a ∈ cell n (Fin.init f'), ∃ b ∈ cell n (Fin.init f'), a.1 m ≠ b.1 m := by
          rw [hf'_init]; exact hdiff
        ⟨f', by
          dsimp only [cell]
          rw [cantorCell_succ_pos hdiff']
          have hm_eq : Nat.find hdiff' = Nat.find hdiff := by
            congr 1; funext m; simp [hf'_init, A, cell]
          rw [hm_eq, hf'_init, hf'_last]
          exact ⟨p.2, rfl⟩⟩
    let pref : ∀ n : ℕ, { f : Fin n → Bool // x ∈ cell n f } :=
      Nat.rec ⟨Fin.elim0, Set.mem_univ x⟩ step
    have hpref_init : ∀ n : ℕ, Fin.init (pref (n + 1)).1 = (pref n).1 := fun n =>
      Fin.init_snoc (α := fun _ => Bool) _ (pref n).1
    let b : ℕ → Bool := fun k => (pref (k + 1)).1 (Fin.last k)
    have hpref_eq : ∀ n : ℕ, (pref n).1 = fun i : Fin n => b i.1 := by
      intro n
      induction n with
      | zero => ext i; exact Fin.elim0 i
      | succ n ih =>
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · have h1 : (pref (n + 1)).1 j.castSucc = Fin.init (pref (n + 1)).1 j := rfl
          rw [h1, hpref_init n, ih]
          rfl
    refine ⟨b, (hφ_uniq b x fun n => ?_).symm⟩
    change x ∈ cell n (fun i : Fin n => b i.1)
    rw [← hpref_eq n]
    exact (pref n).2
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    rw [continuous_iff_continuousAt]
    intro b
    have hopen : IsOpen {b' : ℕ → Bool | ∀ i < j + 1, b' i = b i} := by
      have heq : {b' : ℕ → Bool | ∀ i < j + 1, b' i = b i} =
          ⋂ i : Fin (j + 1), {b' : ℕ → Bool | b' i.1 = b i.1} := by
        ext b'
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
      rw [heq]
      exact isOpen_iInter_of_finite fun i => by
        have hpre : {b' : ℕ → Bool | b' i.1 = b i.1} =
            (fun p : ℕ → Bool => p i.1) ⁻¹' {b i.1} := by
          ext p; simp
        rw [hpre]
        exact (isOpen_discrete _).preimage (continuous_apply i.1)
    have hconst : ∀ b' ∈ {b' : ℕ → Bool | ∀ i < j + 1, b' i = b i},
        (φ b').1 j = (φ b).1 j := by
      intro b' hb'
      have hfeq : (fun i : Fin (j + 1) => b' i.1) = (fun i : Fin (j + 1) => b i.1) := by
        ext i; exact hb' i.1 i.2
      have hm' : φ b' ∈ seq b (j + 1) := by
        change φ b' ∈ cell (j + 1) (fun i : Fin (j + 1) => b i.1)
        rw [← hfeq]
        exact hφ_mem b' (j + 1)
      exact (hcell_props (j + 1) _).2.2 j (Nat.lt_succ_self j) (φ b') hm' (φ b) (hφ_mem b (j + 1))
    rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
    exact Filter.mem_of_superset (hopen.mem_nhds fun _ _ => rfl) hconst
  exact ⟨(hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm⟩

/-! ### Section 2: Closedness of `Set.range comparisons` via Dickson's lemma -/

private def IsValidCmp (k : ℕ) (f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool) : Prop :=
  (∀ u, f (u, u) = false) ∧
  (∀ u v, u ≠ v → (f (u, v) = true ↔ f (v, u) = false)) ∧
  (∀ u v w, f (u, v) = true → f (v, w) = true → f (u, w) = true) ∧
  (∀ u v w, f (u, v) = true → f (u + w, v + w) = true) ∧
  (∀ u, u ≠ 0 → f (0, u) = true)

private def SynOf (k : ℕ) := Fin k →₀ ℕ

private lemma monomialOrder_of_isValidCmp {k : ℕ}
    {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool} (hf : IsValidCmp k f) :
    ∃ m : MonomialOrder.{0, 0} (Fin k), comparisons m = f := by
  classical
  obtain ⟨hirr, htot, htrans, hadd, hpos⟩ := hf
  have hasym : ∀ u v, f (u, v) = true → f (v, u) = false := by
    intro u v huv
    by_cases h : u = v
    · subst h; rw [hirr] at huv; cases huv
    · exact (htot u v h).mp huv
  let leR : SynOf k → SynOf k → Prop := fun u v => u = v ∨ f (u, v) = true
  let ltR : SynOf k → SynOf k → Prop := fun u v => f (u, v) = true
  have hle_refl : ∀ u : SynOf k, leR u u := fun _ => Or.inl rfl
  have hle_trans : ∀ u v w : SynOf k, leR u v → leR v w → leR u w := by
    intro u v w huv hvw
    rcases huv with rfl | huv
    · exact hvw
    · rcases hvw with rfl | hvw
      · exact Or.inr huv
      · exact Or.inr (htrans u v w huv hvw)
  have hle_antisymm : ∀ u v : SynOf k, leR u v → leR v u → u = v := by
    intro u v huv hvu
    rcases huv with rfl | huv
    · rfl
    · rcases hvu with rfl | hvu
      · rfl
      · have := hasym u v huv
        rw [hvu] at this
        cases this
  have hle_total : ∀ u v : SynOf k, leR u v ∨ leR v u := by
    intro u v
    by_cases h : u = v
    · exact Or.inl (Or.inl h)
    · cases hfv : f (v, u)
      · exact Or.inl (Or.inr ((htot u v h).mpr hfv))
      · exact Or.inr (Or.inr hfv)
  have hlt_iff : ∀ u v : SynOf k, ltR u v ↔ leR u v ∧ ¬ leR v u := by
    intro u v
    constructor
    · intro huv
      refine ⟨Or.inr huv, ?_⟩
      rintro (rfl | hvu)
      · have hv0 : f (v, v) = false := hirr v
        dsimp only [ltR] at huv
        rw [hv0] at huv; cases huv
      · have := hasym u v huv; rw [hvu] at this; cases this
    · rintro ⟨rfl | huv, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact huv
  let addMon : AddCommMonoid (SynOf k) := inferInstanceAs (AddCommMonoid (Fin k →₀ ℕ))
  let linOrd : LinearOrder (SynOf k) :=
    { le := leR
      lt := ltR
      le_refl := hle_refl
      le_trans := hle_trans
      le_antisymm := hle_antisymm
      le_total := hle_total
      lt_iff_le_not_ge := hlt_iff
      toDecidableLE := Classical.decRel leR
      toDecidableEq := Classical.decEq (SynOf k)
      toDecidableLT := Classical.decRel ltR }
  let ordAdd : @IsOrderedAddMonoid (SynOf k) addMon linOrd.toPreorder :=
    { add_le_add_left := fun u v huv w => by
        rcases huv with rfl | huv
        · exact Or.inl rfl
        · exact Or.inr (hadd u v w huv) }
  let toSynEquiv : (Fin k →₀ ℕ) ≃+ SynOf k := AddEquiv.refl (Fin k →₀ ℕ)
  have hmono : @Monotone (Fin k →₀ ℕ) (SynOf k) _ linOrd.toPreorder toSynEquiv := by
    intro u v huv
    by_cases heq : u = v
    · exact Or.inl heq
    · have hsub : u + (v - u) = v := add_tsub_cancel_of_le huv
      have hd_ne : v - u ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hsub
        exact heq hsub
      have h0d : f (0, v - u) = true := hpos (v - u) hd_ne
      have h1 := hadd 0 (v - u) u h0d
      rw [zero_add, add_comm (v - u) u, hsub] at h1
      exact Or.inr h1
  have hwf : @WellFoundedLT (SynOf k) linOrd.toLT := by
    refine ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩⟩
    have hpwo : (Set.univ : Set (Fin k → ℕ)).IsPWO :=
      Set.isPWO_of_wellQuasiOrderedLE Set.univ
    obtain ⟨i, j, hij, hle_pt⟩ :=
      hpwo (fun n => ⟨fun a => (toSynEquiv.symm (g n)) a, Set.mem_univ _⟩)
    have hpt : toSynEquiv.symm (g i) ≤ toSynEquiv.symm (g j) := fun a => hle_pt a
    have hge : leR (g i) (g j) := hmono hpt
    have hlt_ji : ltR (g j) (g i) := by
      have hstep : ∀ d : ℕ, ltR (g (i + d + 1)) (g i) := by
        intro d
        induction d with
        | zero => exact hg i
        | succ d ih => exact htrans _ _ _ (hg (i + d + 1)) ih
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact hstep d
    exact ((hlt_iff (g j) (g i)).mp hlt_ji).2 hge
  let m : MonomialOrder (Fin k) :=
    { syn := SynOf k
      addCommMonoidSyn := addMon
      linearOrderSyn := linOrd
      isOrderedAddMonoid_syn := ordAdd
      toSyn := toSynEquiv
      toSyn_monotone := hmono
      wellFoundedLT_syn := hwf }
  refine ⟨m, ?_⟩
  funext ⟨u, v⟩
  cases hfuv : f (u, v)
  · simp only [comparisons, decide_eq_false_iff_not]
    change ¬ (f (u, v) = true)
    rw [hfuv]; simp
  · simp only [comparisons, decide_eq_true_eq]
    change f (u, v) = true
    exact hfuv

private lemma isValidCmp_of_comparisons {k : ℕ} (m : MonomialOrder (Fin k)) :
    IsValidCmp k (comparisons m) := by
  refine ⟨fun u => by simp [comparisons], ?_, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [comparisons, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun heq => huv (m.toSyn.injective heq)⟩
  · intro u v w huv hvw
    simp only [comparisons, decide_eq_true_eq] at huv hvw ⊢
    exact lt_trans huv hvw
  · intro u v w huv
    simp only [comparisons, decide_eq_true_eq] at huv ⊢
    rw [map_add, map_add]
    exact add_lt_add_of_lt_of_le huv le_rfl
  · intro u hu
    simp only [comparisons, decide_eq_true_eq]
    have h0 : (0 : Fin k →₀ ℕ) ≤ u := fun _ => Nat.zero_le _
    exact lt_of_le_of_ne (m.toSyn_monotone h0) fun heq => hu (m.toSyn.injective heq).symm

private lemma isClosed_range_comparisons (k : ℕ) :
    IsClosed (Set.range (@comparisons.{0} k)) := by
  have heq : Set.range (@comparisons.{0} k) = {f | IsValidCmp k f} := by
    ext f
    exact ⟨fun ⟨m, hm⟩ => hm ▸ isValidCmp_of_comparisons m, monomialOrder_of_isValidCmp⟩
  rw [heq]
  have h1 : IsClosed {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool | ∀ u, f (u, u) = false} := by
    have : {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool | ∀ u, f (u, u) = false} =
        ⋂ u : Fin k →₀ ℕ, {f | f (u, u) = false} := by ext f; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq (continuous_apply (u, u)) continuous_const
  have h2 : IsClosed {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
      ∀ u v, u ≠ v → (f (u, v) = true ↔ f (v, u) = false)} := by
    have : {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
        ∀ u v, u ≠ v → (f (u, v) = true ↔ f (v, u) = false)} =
        ⋂ (u : Fin k →₀ ℕ) (v : Fin k →₀ ℕ) (_ : u ≠ v),
          ({f | f (u, v) = true} ∩ {f | f (v, u) = false}) ∪
          ({f | f (u, v) = false} ∩ {f | f (v, u) = true}) := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro hf u v huv
        cases h1 : f (u, v)
        · right
          refine ⟨rfl, ?_⟩
          cases h2 : f (v, u)
          · have := (hf u v huv).mpr h2; rw [h1] at this; cases this
          · rfl
        · exact Or.inl ⟨rfl, (hf u v huv).mp h1⟩
      · intro hf u v huv
        rcases hf u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, h2]
    rw [this]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact ((isClosed_eq (continuous_apply (u, v)) continuous_const).inter
      (isClosed_eq (continuous_apply (v, u)) continuous_const)).union
      ((isClosed_eq (continuous_apply (u, v)) continuous_const).inter
      (isClosed_eq (continuous_apply (v, u)) continuous_const))
  have h3 : IsClosed {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
      ∀ u v w, f (u, v) = true → f (v, w) = true → f (u, w) = true} := by
    have : {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
        ∀ u v w, f (u, v) = true → f (v, w) = true → f (u, w) = true} =
        ⋂ (u : Fin k →₀ ℕ) (v : Fin k →₀ ℕ) (w : Fin k →₀ ℕ),
          {f | f (u, v) = false} ∪ {f | f (v, w) = false} ∪ {f | f (u, w) = true} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro hf u v w
        cases h1 : f (u, v)
        · exact Or.inl (Or.inl rfl)
        · cases h2 : f (v, w)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (hf u v w h1 h2)
      · intro hf u v w h1 h2
        rcases hf u v w with (h | h) | h
        · rw [h1] at h; cases h
        · rw [h2] at h; cases h
        · exact h
    rw [this]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_
    exact ((isClosed_eq (continuous_apply (u, v)) continuous_const).union
      (isClosed_eq (continuous_apply (v, w)) continuous_const)).union
      (isClosed_eq (continuous_apply (u, w)) continuous_const)
  have h4 : IsClosed {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
      ∀ u v w, f (u, v) = true → f (u + w, v + w) = true} := by
    have : {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
        ∀ u v w, f (u, v) = true → f (u + w, v + w) = true} =
        ⋂ (u : Fin k →₀ ℕ) (v : Fin k →₀ ℕ) (w : Fin k →₀ ℕ),
          {f | f (u, v) = false} ∪ {f | f (u + w, v + w) = true} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro hf u v w
        cases h1 : f (u, v)
        · exact Or.inl rfl
        · exact Or.inr (hf u v w h1)
      · intro hf u v w h1
        rcases hf u v w with h | h
        · rw [h1] at h; cases h
        · exact h
    rw [this]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_
    exact (isClosed_eq (continuous_apply (u, v)) continuous_const).union
      (isClosed_eq (continuous_apply (u + w, v + w)) continuous_const)
  have h5 : IsClosed {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool |
      ∀ u, u ≠ 0 → f (0, u) = true} := by
    have : {f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool | ∀ u, u ≠ 0 → f (0, u) = true} =
        ⋂ (u : Fin k →₀ ℕ) (_ : u ≠ 0), {f | f (0, u) = true} := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply (0, u)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-! ### Section 3: Rational separation and no isolated points for `k ≥ 2` -/

private lemma zero_not_mem_convexHull_real_of_rat {k m : ℕ} (V : Fin m → (Fin k → ℚ))
    (hno : ∀ c : Fin m → ℚ, (∀ j, 0 ≤ c j) → (∑ j : Fin m, c j • V j = 0) → ∀ j, c j = 0) :
    (0 : Fin k → ℝ) ∉ convexHull ℝ (Set.range fun j : Fin m => fun i : Fin k => (V j i : ℝ)) := by
  classical
  intro h0
  rw [convexHull_range_eq_exists_affineCombination] at h0
  obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := h0
  let c : Fin m → ℝ := fun j => if j ∈ s then w j else 0
  have hc_nn : ∀ j : Fin m, 0 ≤ c j := fun j => by
    dsimp only [c]; split_ifs with h; exact hw_nn j h; exact le_rfl
  have hc_sum : ∑ j : Fin m, c j = 1 := by
    rw [← hw_sum]
    dsimp only [c]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ s) = s := by
      ext j; simp
    rw [hfilt]
  have hc_zero : ∀ i : Fin k, ∑ j : Fin m, c j * (V j i : ℝ) = 0 := by
    intro i
    have h1 := congrFun hcomb i
    simp only [Finset.affineCombination_eq_linear_combination s _ _ hw_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1]
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · refine Finset.sum_congr rfl fun j hj => by simp [c, hj]
    · intro j _ hj; simp [c, hj]
  let S : Finset (Fin m) := Finset.univ.filter fun j => 0 < c j
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ j : Fin m, c j = 0 := fun j => by
      have hnot : ¬ (0 < c j) := fun hpos => by
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      exact le_antisymm (not_lt.mp hnot) (hc_nn j)
    have h01 : (0 : ℝ) = 1 := by
      rw [← hc_sum]
      exact (Finset.sum_eq_zero fun j _ => hall0 j).symm
    exact zero_ne_one h01
  let AQ : (S → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun d i => ∑ j : S, d j * V j.1 i
      map_add' := fun d₁ d₂ => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r d => by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  let K : Submodule ℚ (S → ℚ) := LinearMap.ker AQ
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  have hinjC : Function.Injective (AQ.comp C.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hvC⟩ hv
    have hvK : v ∈ K := hv
    have hv0 : v = 0 := by
      have hmem : v ∈ K ⊓ C := ⟨hvK, hvC⟩
      rw [hKC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact hmem
    exact Subtype.ext hv0
  obtain ⟨LQ, hLQ⟩ := LinearMap.exists_leftInverse_of_injective (AQ.comp C.subtype)
    (LinearMap.ker_eq_bot.mpr hinjC)
  let LQ' : (Fin k → ℚ) →ₗ[ℚ] (S → ℚ) := C.subtype.comp LQ
  let PQ : (S → ℚ) →ₗ[ℚ] (S → ℚ) := LQ'.comp AQ
  have hLA_eq_P : LQ'.comp AQ = PQ := rfl
  have hA_id_sub_P : ∀ v : S → ℚ, AQ (v - PQ v) = 0 := by
    intro v
    have hv_mem : v ∈ K ⊔ C := by rw [hKC.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨k₁, hk₁, c₁, hc₁, rfl⟩ := Submodule.mem_sup.mp hv_mem
    have hk0 : AQ k₁ = 0 := hk₁
    have hPQ_kc : PQ (k₁ + c₁) = c₁ := by
      change (LQ (AQ (k₁ + c₁)) : S → ℚ) = c₁
      rw [map_add, hk0, zero_add]
      have hC : LQ (AQ (C.subtype ⟨c₁, hc₁⟩)) = ⟨c₁, hc₁⟩ :=
        LinearMap.congr_fun hLQ ⟨c₁, hc₁⟩
      exact congrArg Subtype.val hC
    rw [hPQ_kc, add_sub_cancel_right]
    exact hk0
  let matP : S → S → ℚ := fun a b => PQ (Pi.single b 1) a
  let matL : S → Fin k → ℚ := fun a i => LQ' (Pi.single i 1) a
  have hPQ_mat : ∀ (v : S → ℚ) (a : S), PQ v a = ∑ b : S, matP a b * v b := by
    intro v a
    have hv : v = ∑ b : S, v b • Pi.single b (1 : ℚ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, matP, mul_comm]
  have hmat_LA : ∀ (a b : S), ∑ i : Fin k, matL a i * V b.1 i = matP a b := by
    intro a b
    have h1 := congrFun (LinearMap.congr_fun hLA_eq_P (Pi.single b (1 : ℚ))) a
    have hAQb : AQ (Pi.single b (1 : ℚ)) = V b.1 := by
      ext i
      simp only [AQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hLQ'_mat : ∀ (w : Fin k → ℚ) (a : S), LQ' w a = ∑ i : Fin k, matL a i * w i := by
      intro w a
      have hw : w = ∑ i : Fin k, w i • Pi.single i (1 : ℚ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, matL, mul_comm]
    change LQ' (AQ (Pi.single b 1)) a = matP a b at h1
    rw [hAQb, hLQ'_mat] at h1
    exact h1
  let cS : S → ℝ := fun j => c j.1
  have hcS_pos : ∀ j : S, 0 < cS j := fun j => (Finset.mem_filter.mp j.2).2
  have hcS_ker : ∀ i : Fin k, ∑ j : S, cS j * (V j.1 i : ℝ) = 0 := by
    intro i
    rw [← hc_zero i]
    change ∑ j : S, c j.1 * (V j.1 i : ℝ) = ∑ j : Fin m, c j * (V j i : ℝ)
    rw [Finset.sum_coe_sort S (fun j => c j * (V j i : ℝ))]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
    have hnot : ¬ (0 < c j) := fun hpos => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    have hcj0 : c j = 0 := le_antisymm (not_lt.mp hnot) (hc_nn j)
    rw [hcj0, zero_mul]
  let PR : (S → ℝ) → (S → ℝ) := fun x a => ∑ b : S, (matP a b : ℝ) * x b
  have hPR_cS : PR cS = 0 := by
    ext a
    calc PR cS a = ∑ b : S, (matP a b : ℝ) * cS b := rfl
      _ = ∑ b : S, (∑ i : Fin k, (matL a i : ℝ) * (V b.1 i : ℝ)) * cS b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          have hcast := congrArg (Rat.cast : ℚ → ℝ) (hmat_LA a b)
          simpa using hcast.symm
      _ = ∑ i : Fin k, (matL a i : ℝ) * (∑ b : S, cS b * (V b.1 i : ℝ)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcS_ker i, mul_zero]
  let F : (S → ℝ) → (S → ℝ) := fun x => x - PR x
  have hF_cont : Continuous F := by
    refine continuous_id.sub (continuous_pi fun a => ?_)
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_apply b)
  have hF_cS : F cS = cS := by
    dsimp only [F]; rw [hPR_cS, sub_zero]
  let U : Set (S → ℝ) := {x : S → ℝ | ∀ j : S, 0 < x j}
  have hU_open : IsOpen U := by
    have : U = ⋂ j : S, {x : S → ℝ | 0 < x j} := by ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hopen_pre : IsOpen (F ⁻¹' U) := hU_open.preimage hF_cont
  have hcS_mem : cS ∈ F ⁻¹' U := by
    change F cS ∈ U
    rw [hF_cS]
    exact hcS_pos
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre cS hcS_mem
  have hr_ex : ∀ j : S, ∃ q : ℚ, dist (q : ℝ) (cS j) < δ := fun j => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show cS j - δ < cS j + δ by linarith)
    refine ⟨q, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  choose r hr using hr_ex
  have hr_ball : (fun j : S => (r j : ℝ)) ∈ Metric.ball cS δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    exact hr
  have hFr_pos : ∀ j : S, 0 < F (fun j : S => (r j : ℝ)) j := hball hr_ball
  let d : S → ℚ := r - PQ r
  have hd_pos : ∀ j : S, 0 < d j := fun j => by
    have hcast : (d j : ℝ) = F (fun b : S => (r b : ℝ)) j := by
      dsimp only [d, F, PR]
      rw [Pi.sub_apply, Rat.cast_sub, hPQ_mat r j]
      simp
    have hposR : (0 : ℝ) < (d j : ℝ) := hcast ▸ hFr_pos j
    exact_mod_cast hposR
  have hd_ker : AQ d = 0 := hA_id_sub_P r
  let cQ : Fin m → ℚ := fun j => if hj : j ∈ S then d ⟨j, hj⟩ else 0
  have hcQ_nn : ∀ j : Fin m, 0 ≤ cQ j := fun j => by
    dsimp only [cQ]; split_ifs with hj; exact (hd_pos ⟨j, hj⟩).le; exact le_rfl
  have hcQ_sum : ∑ j : Fin m, cQ j • V j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 := congrFun hd_ker i
    simp only [AQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    have h2 : ∑ j : Fin m, cQ j * V j i = ∑ j ∈ S, cQ j * V j i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
      simp [cQ, hjS]
    rw [h2, ← Finset.sum_coe_sort S (fun j => cQ j * V j i), ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [cQ, j.2]
  obtain ⟨j₀, hj₀⟩ := hS_ne
  have hzero := hno cQ hcQ_nn hcQ_sum j₀
  have hpos0 : 0 < cQ j₀ := by simp [cQ, hj₀, hd_pos ⟨j₀, hj₀⟩]
  linarith

private lemma exists_positive_weight {k : ℕ} (m : MonomialOrder (Fin k))
    (F : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ))) :
    ∃ w : Fin k → ℝ, (∀ i : Fin k, 0 < w i) ∧
      ∀ p ∈ F, m.toSyn p.1 < m.toSyn p.2 →
        ∑ i : Fin k, w i * (p.1 i : ℝ) < ∑ i : Fin k, w i * (p.2 i : ℝ) := by
  classical
  let F0 : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) :=
    F.filter fun p => m.toSyn p.1 < m.toSyn p.2
  let eF0 : Fin F0.card ≃ F0 := F0.equivFin.symm
  let N : ℕ := k + F0.card
  let V : Fin N → (Fin k → ℚ) := fun j =>
    if hj : j.1 < k then Pi.single ⟨j.1, hj⟩ (1 : ℚ)
    else
      let p := (eF0 ⟨j.1 - k, by omega⟩).1
      fun i => (p.2 i : ℚ) - (p.1 i : ℚ)
  have hno : ∀ c : Fin N → ℚ, (∀ j, 0 ≤ c j) → (∑ j : Fin N, c j • V j = 0) → ∀ j, c j = 0 := by
    intro c hc_nn hc_sum
    by_contra hne_all
    push Not at hne_all
    obtain ⟨j₀, hj₀⟩ := hne_all
    have hD_pos : 0 < ∏ j : Fin N, (c j).den :=
      Finset.prod_pos fun j _ => (c j).pos
    let D : ℕ := ∏ j : Fin N, (c j).den
    let a : Fin N → ℕ := fun j => (c j * (D : ℚ)).num.toNat
    have ha_cast : ∀ j : Fin N, (a j : ℚ) = c j * (D : ℚ) := by
      intro j
      have hdvd : ((c j).den : ℕ) ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨q, hq⟩ := hdvd
      have hmul : c j * (D : ℚ) = ((c j).num * (q : ℤ) : ℤ) := by
        have h1 : (D : ℚ) = ((c j).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [h1, ← mul_assoc, Rat.mul_den_eq_num]
        push_cast
        rfl
      have hnn : (0 : ℚ) ≤ c j * (D : ℚ) := mul_nonneg (hc_nn j) (Nat.cast_nonneg D)
      have hnum_nn : 0 ≤ (c j * (D : ℚ)).num := Rat.num_nonneg.mpr hnn
      have hden1 : (c j * (D : ℚ)).den = 1 := by
        rw [hmul]; exact Rat.den_intCast _
      have hrat_eq : c j * (D : ℚ) = ((c j * (D : ℚ)).num : ℚ) := by
        have hdef := (Rat.num_div_den (c j * (D : ℚ))).symm
        rw [hden1, Nat.cast_one, div_one] at hdef
        exact hdef
      have htoNat : ((a j : ℕ) : ℤ) = (c j * (D : ℚ)).num := Int.toNat_of_nonneg hnum_nn
      calc (a j : ℚ) = (((a j : ℕ) : ℤ) : ℚ) := by norm_cast
        _ = ((c j * (D : ℚ)).num : ℚ) := by rw [htoNat]
        _ = c j * (D : ℚ) := hrat_eq.symm
    have ha_sum : ∀ i : Fin k, ∑ j : Fin N, (a j : ℚ) * V j i = 0 := by
      intro i
      have h1 := congrFun hc_sum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      calc ∑ j : Fin N, (a j : ℚ) * V j i
          = ∑ j : Fin N, (c j * (D : ℚ)) * V j i :=
              Finset.sum_congr rfl fun j _ => by rw [ha_cast j]
        _ = (D : ℚ) * ∑ j : Fin N, c j * V j i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [h1, mul_zero]
    have ha_pos_j0 : 0 < a j₀ := by
      have hc0 : 0 < c j₀ := lt_of_le_of_ne (hc_nn j₀) (Ne.symm hj₀)
      have hposQ : (0 : ℚ) < (a j₀ : ℚ) := by
        rw [ha_cast j₀]; exact mul_pos hc0 (Nat.cast_pos.mpr hD_pos)
      exact_mod_cast hposQ
    let lhs_mon : Fin k →₀ ℕ :=
      ∑ j : Fin N, if hj : j.1 < k then 0 else a j • (eF0 ⟨j.1 - k, by omega⟩).1.1
    let rhs_mon : Fin k →₀ ℕ :=
      ∑ j : Fin N,
        if hj : j.1 < k then a j • Finsupp.single ⟨j.1, hj⟩ 1
        else a j • (eF0 ⟨j.1 - k, by omega⟩).1.2
    have hmon_eq : lhs_mon = rhs_mon := by
      ext i
      have hQ : (rhs_mon i : ℚ) - (lhs_mon i : ℚ) = 0 := by
        rw [← ha_sum i]
        dsimp only [lhs_mon, rhs_mon]
        simp only [Finsupp.finsetSum_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [V]
        split_ifs with hj
        · simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
        · simp only [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
          ring
      have hQ' : (lhs_mon i : ℚ) = (rhs_mon i : ℚ) := by linarith
      exact_mod_cast hQ'
    have hterm_le : ∀ j : Fin N,
        m.toSyn (if hj : j.1 < k then 0 else a j • (eF0 ⟨j.1 - k, by omega⟩).1.1) ≤
        m.toSyn (if hj : j.1 < k then a j • Finsupp.single ⟨j.1, hj⟩ 1
                 else a j • (eF0 ⟨j.1 - k, by omega⟩).1.2) := by
      intro j
      split_ifs with hj
      · exact m.toSyn_monotone (fun _ => Nat.zero_le _)
      · have hp : m.toSyn (eF0 ⟨j.1 - k, by omega⟩).1.1 < m.toSyn (eF0 ⟨j.1 - k, by omega⟩).1.2 :=
          (Finset.mem_filter.mp (eF0 ⟨j.1 - k, by omega⟩).2).2
        rw [map_nsmul, map_nsmul]
        exact nsmul_le_nsmul_right hp.le (a j)
    have hterm_lt_j0 :
        m.toSyn (if hj : j₀.1 < k then 0 else a j₀ • (eF0 ⟨j₀.1 - k, by omega⟩).1.1) <
        m.toSyn (if hj : j₀.1 < k then a j₀ • Finsupp.single ⟨j₀.1, hj⟩ 1
                 else a j₀ • (eF0 ⟨j₀.1 - k, by omega⟩).1.2) := by
      split_ifs with hj
      · have hne0 : a j₀ • Finsupp.single (⟨j₀.1, hj⟩ : Fin k) (1 : ℕ) ≠ 0 := by
          intro h0
          have := congrArg (fun f : Fin k →₀ ℕ => f ⟨j₀.1, hj⟩) h0
          simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
            Finsupp.coe_zero, Pi.zero_apply] at this
          omega
        exact lt_of_le_of_ne (m.toSyn_monotone (fun _ => Nat.zero_le _)) fun heq =>
          hne0 (m.toSyn.injective heq).symm
      · have hp : m.toSyn (eF0 ⟨j₀.1 - k, by omega⟩).1.1 < m.toSyn (eF0 ⟨j₀.1 - k, by omega⟩).1.2 :=
          (Finset.mem_filter.mp (eF0 ⟨j₀.1 - k, by omega⟩).2).2
        rw [map_nsmul, map_nsmul]
        exact nsmul_lt_nsmul_right ha_pos_j0.ne' hp
    have hlt_total : m.toSyn lhs_mon < m.toSyn rhs_mon := by
      dsimp only [lhs_mon, rhs_mon]
      rw [map_sum, map_sum]
      exact Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨j₀, Finset.mem_univ j₀, hterm_lt_j0⟩
    rw [hmon_eq] at hlt_total
    exact lt_irrefl _ hlt_total
  let VR : Fin N → (Fin k → ℝ) := fun j i => (V j i : ℝ)
  have h0_not : (0 : Fin k → ℝ) ∉ convexHull ℝ (Set.range VR) :=
    zero_not_mem_convexHull_real_of_rat V hno
  have hcomp : IsCompact (convexHull ℝ (Set.range VR)) :=
    (Set.finite_range VR).isCompact_convexHull ℝ
  obtain ⟨φ, u, hu0, huC⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (Set.range VR)) hcomp.isClosed h0_not
  rw [map_zero] at hu0
  let w : Fin k → ℝ := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ y : Fin k → ℝ, φ y = ∑ i : Fin k, w i * y i := by
    intro y
    have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, fun i => ?_, fun p hpF hp_lt => ?_⟩
  · let j : Fin N := ⟨i.1, by omega⟩
    have hj_mem : VR j ∈ convexHull ℝ (Set.range VR) :=
      subset_convexHull ℝ _ ⟨j, rfl⟩
    have hgt : 0 < φ (VR j) := lt_trans hu0 (huC _ hj_mem)
    have hVRj : VR j = Pi.single i (1 : ℝ) := by
      ext a
      dsimp only [VR, V, j]
      rw [dif_pos i.2]
      by_cases h : a = i <;> simp [h]
    rwa [hVRj] at hgt
  · have hpF0 : p ∈ F0 := Finset.mem_filter.mpr ⟨hpF, hp_lt⟩
    let idx : Fin F0.card := eF0.symm ⟨p, hpF0⟩
    let j : Fin N := ⟨k + idx.1, by omega⟩
    have hj_mem : VR j ∈ convexHull ℝ (Set.range VR) :=
      subset_convexHull ℝ _ ⟨j, rfl⟩
    have hgt : 0 < φ (VR j) := lt_trans hu0 (huC _ hj_mem)
    have hVRj : VR j = fun i => (p.2 i : ℝ) - (p.1 i : ℝ) := by
      ext i
      dsimp only [VR, V, j]
      have hnot : ¬ (k + idx.1 < k) := by omega
      rw [dif_neg hnot]
      have hidx : (⟨k + idx.1 - k, by omega⟩ : Fin F0.card) = idx := by
        ext; dsimp only; omega
      rw [hidx, eF0.apply_symm_apply]
      push_cast
      rfl
    rw [hφ_eq, hVRj] at hgt
    have hsub : ∑ i : Fin k, w i * ((p.2 i : ℝ) - (p.1 i : ℝ)) =
        (∑ i : Fin k, w i * (p.2 i : ℝ)) - (∑ i : Fin k, w i * (p.1 i : ℝ)) := by
      simp_rw [mul_sub]
      exact Finset.sum_sub_distrib _ _
    linarith

private lemma monomialOrder_of_weight {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ m : MonomialOrder.{0, 0} (Fin k),
      ∀ u v : Fin k →₀ ℕ,
        (∑ i : Fin k, w i * (u i : ℝ) < ∑ i : Fin k, w i * (v i : ℝ) →
          m.toSyn u < m.toSyn v) ∧
        (∑ i : Fin k, w i * (u i : ℝ) = ∑ i : Fin k, w i * (v i : ℝ) →
          (m.toSyn u < m.toSyn v ↔
            (MonomialOrder.lex (σ := Fin k)).toSyn u < (MonomialOrder.lex (σ := Fin k)).toSyn v)) := by
  classical
  let dot : (Fin k →₀ ℕ) → ℝ := fun u => ∑ i : Fin k, w i * (u i : ℝ)
  have hdot_add : ∀ u v : Fin k →₀ ℕ, dot (u + v) = dot u + dot v := by
    intro u v
    dsimp only [dot]
    simp only [Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have hdot_zero : dot 0 = 0 := by simp [dot]
  have hdot_pos : ∀ u : Fin k →₀ ℕ, u ≠ 0 → 0 < dot u := by
    intro u hu
    have hex : ∃ i : Fin k, 0 < u i := by
      by_contra hall
      push Not at hall
      apply hu
      ext i
      exact Nat.eq_zero_of_le_zero (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (Nat.cast_pos.mpr hi₀)⟩
  let lex := MonomialOrder.lex (σ := Fin k)
  let f : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool := fun p =>
    decide (dot p.1 < dot p.2 ∨ (dot p.1 = dot p.2 ∧ lex.toSyn p.1 < lex.toSyn p.2))
  have hvalid : IsValidCmp k f := by
    refine ⟨fun u => by simp [f], ?_, ?_, ?_, ?_⟩
    · intro u v huv
      simp only [f, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro (hlt | ⟨heq, hlex⟩) (hlt' | ⟨heq', hlex'⟩)
        · exact lt_asymm hlt hlt'
        · exact ne_of_lt hlt heq'.symm
        · exact ne_of_lt hlt' heq.symm
        · exact lt_asymm hlex hlex'
      · intro hnot
        rcases lt_trichotomy (dot u) (dot v) with hlt | heq | hgt
        · exact Or.inl hlt
        · right
          refine ⟨heq, ?_⟩
          rcases lt_trichotomy (lex.toSyn u) (lex.toSyn v) with h1 | h2 | h3
          · exact h1
          · exact absurd (lex.toSyn.injective h2) huv
          · exact absurd (Or.inr ⟨heq.symm, h3⟩) hnot
        · exact absurd (Or.inl hgt) hnot
    · intro u v w' huv hvw
      simp only [f, decide_eq_true_eq] at huv hvw ⊢
      rcases huv with h1 | ⟨heq1, hlex1⟩ <;> rcases hvw with h2 | ⟨heq2, hlex2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (heq2 ▸ h1)
      · exact Or.inl (heq1.symm ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, lt_trans hlex1 hlex2⟩
    · intro u v w' huv
      simp only [f, decide_eq_true_eq] at huv ⊢
      rw [hdot_add, hdot_add, map_add, map_add]
      rcases huv with h1 | ⟨heq1, hlex1⟩
      · exact Or.inl (add_lt_add_of_lt_of_le h1 le_rfl)
      · exact Or.inr ⟨by rw [heq1], add_lt_add_of_lt_of_le hlex1 le_rfl⟩
    · intro u hu
      simp only [f, decide_eq_true_eq]
      exact Or.inl (by rw [hdot_zero]; exact hdot_pos u hu)
  obtain ⟨m, hm⟩ := monomialOrder_of_isValidCmp hvalid
  refine ⟨m, fun u v => ?_⟩
  have hcmp : decide (m.toSyn u < m.toSyn v) = f (u, v) := congrFun hm (u, v)
  have hiff : m.toSyn u < m.toSyn v ↔
      dot u < dot v ∨ (dot u = dot v ∧ lex.toSyn u < lex.toSyn v) := by
    have := congrArg (· = true) hcmp
    simpa [f] using this
  exact ⟨fun hlt => hiff.mpr (Or.inl hlt), fun heq => by
    rw [hiff]
    exact ⟨fun h => by rcases h with hlt | ⟨_, hl⟩; exact absurd heq (ne_of_lt hlt); exact hl,
           fun hl => Or.inr ⟨heq, hl⟩⟩⟩

private lemma no_isolated_monomialOrder {k : ℕ} (hk : 2 ≤ k) (m : MonomialOrder.{0, 0} (Fin k))
    (F : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ))) :
    ∃ m' : MonomialOrder.{0, 0} (Fin k),
      (∀ p ∈ F, comparisons m' p = comparisons m p) ∧ comparisons m' ≠ comparisons m := by
  classical
  let F_sym : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) :=
    F ∪ F.image Prod.swap
  obtain ⟨w, hw_pos, hw_sep⟩ := exists_positive_weight m F_sym
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let F0 : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) :=
    F_sym.filter fun p => m.toSyn p.1 < m.toSyn p.2
  have hgap : ∃ δ : ℝ, 0 < δ ∧ δ < w i0 ∧
      ∀ p ∈ F0, δ * (|(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| + 1) <
        (∑ i : Fin k, w i * (p.2 i : ℝ)) - (∑ i : Fin k, w i * (p.1 i : ℝ)) := by
    let g : ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → ℝ := fun p =>
      ((∑ i : Fin k, w i * (p.2 i : ℝ)) - (∑ i : Fin k, w i * (p.1 i : ℝ))) /
        (|(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| + 1)
    by_cases hF0 : F0.Nonempty
    · let dmin : ℝ := (F0.image g).min' (hF0.image g)
      have hdmin_pos : 0 < dmin := by
        obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp (Finset.min'_mem (F0.image g) (hF0.image g))
        dsimp only [dmin]
        rw [← hpg]
        have hlt := hw_sep p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        exact div_pos (sub_pos.mpr hlt) (by positivity)
      let δ : ℝ := min (w i0 / 2) (dmin / 2)
      refine ⟨δ, lt_min (half_pos (hw_pos i0)) (half_pos hdmin_pos),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hw_pos i0)), fun p hp => ?_⟩
      have hle_dmin : dmin ≤ g p := Finset.min'_le _ _ (Finset.mem_image_of_mem g hp)
      have hδ_lt : δ < g p := lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hdmin_pos) hle_dmin)
      have hden : 0 < |(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| + 1 := by positivity
      exact (lt_div_iff₀ hden).mp hδ_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hF0
      exact ⟨w i0 / 2, half_pos (hw_pos i0), half_lt_self (hw_pos i0),
        fun p hp => by rw [hF0] at hp; exact (Finset.notMem_empty p hp).elim⟩
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_sep⟩ := hgap
  let w1 : Fin k → ℝ := fun i => if i = i0 then w i0 - δ / 2 else w i
  let w2 : Fin k → ℝ := fun i => if i = i0 then w i0 + δ / 2 else w i
  have hw1_pos : ∀ i, 0 < w1 i := fun i => by
    dsimp only [w1]; split_ifs with h; linarith; exact hw_pos i
  have hw2_pos : ∀ i, 0 < w2 i := fun i => by
    dsimp only [w2]; split_ifs with h; linarith [hw_pos i0]; exact hw_pos i
  have hw_perturb : ∀ (w' : Fin k → ℝ), (∀ i, i ≠ i0 → w' i = w i) → |w' i0 - w i0| < δ →
      ∀ p ∈ F0, ∑ i : Fin k, w' i * (p.1 i : ℝ) < ∑ i : Fin k, w' i * (p.2 i : ℝ) := by
    intro w' hother hclose p hp
    have hdiff : ((∑ i : Fin k, w' i * (p.2 i : ℝ)) - (∑ i : Fin k, w' i * (p.1 i : ℝ))) -
        ((∑ i : Fin k, w i * (p.2 i : ℝ)) - (∑ i : Fin k, w i * (p.1 i : ℝ))) =
        (w' i0 - w i0) * ((p.2 i0 : ℝ) - (p.1 i0 : ℝ)) := by
      have h1 : ∀ u : Fin k →₀ ℕ,
          (∑ i : Fin k, w' i * (u i : ℝ)) - (∑ i : Fin k, w i * (u i : ℝ)) =
          (w' i0 - w i0) * (u i0 : ℝ) := by
        intro u
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
        · ring
        · intro i _ hi; rw [hother i hi, sub_self]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have h2 := h1 p.2
      have h3 := h1 p.1
      linarith
    have hbound : |(w' i0 - w i0) * ((p.2 i0 : ℝ) - (p.1 i0 : ℝ))| ≤
        δ * (|(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| + 1) := by
      rw [abs_mul]
      calc |w' i0 - w i0| * |(p.2 i0 : ℝ) - (p.1 i0 : ℝ)|
          ≤ δ * |(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| :=
              mul_le_mul_of_nonneg_right hclose.le (abs_nonneg _)
        _ ≤ δ * (|(p.2 i0 : ℝ) - (p.1 i0 : ℝ)| + 1) := by nlinarith
    have hsep := hδ_sep p hp
    have hneg := (abs_le.mp hbound).1
    linarith
  obtain ⟨m1, hm1⟩ := monomialOrder_of_weight w1 hw1_pos
  obtain ⟨m2, hm2⟩ := monomialOrder_of_weight w2 hw2_pos
  have hagree : ∀ (m' : MonomialOrder (Fin k)) (w' : Fin k → ℝ),
      (∀ u v, ∑ i, w' i * (u i : ℝ) < ∑ i, w' i * (v i : ℝ) → m'.toSyn u < m'.toSyn v) →
      (∀ p ∈ F0, ∑ i, w' i * (p.1 i : ℝ) < ∑ i, w' i * (p.2 i : ℝ)) →
      ∀ p ∈ F, comparisons m' p = comparisons m p := by
    intro m' w' hlt_imp hsep' p hpF
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn p.2) with h1 | h2 | h3
    · have hpF0 : p ∈ F0 := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpF, h1⟩
      have h1' : m'.toSyn p.1 < m'.toSyn p.2 := hlt_imp p.1 p.2 (hsep' p hpF0)
      simp [comparisons, h1, h1']
    · have hp_eq : p.1 = p.2 := m.toSyn.injective h2
      simp [comparisons, hp_eq]
    · have hswap_mem : (p.2, p.1) ∈ F_sym :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpF, rfl⟩)
      have hpF0 : (p.2, p.1) ∈ F0 := Finset.mem_filter.mpr ⟨hswap_mem, h3⟩
      have h3' : m'.toSyn p.2 < m'.toSyn p.1 := hlt_imp p.2 p.1 (hsep' (p.2, p.1) hpF0)
      simp [comparisons, not_lt_of_gt h3, not_lt_of_gt h3']
  have hagree1 : ∀ p ∈ F, comparisons m1 p = comparisons m p :=
    hagree m1 w1 (fun u v => (hm1 u v).1)
      (hw_perturb w1 (fun i hi => by simp [w1, hi]) (by
        simp only [w1, if_pos rfl, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith))
  have hagree2 : ∀ p ∈ F, comparisons m2 p = comparisons m p :=
    hagree m2 w2 (fun u v => (hm2 u v).1)
      (hw_perturb w2 (fun i hi => by simp [w2, hi]) (by
        simp only [w2, if_pos rfl, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        linarith))
  have hdiff12 : comparisons m1 ≠ comparisons m2 := by
    have hlt_ratio : (w i0 - δ / 2) / w i1 < (w i0 + δ / 2) / w i1 :=
      div_lt_div_of_pos_right (by linarith) (hw_pos i1)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_ratio
    have hq_pos : (0 : ℚ) < q := by
      have h0lt : (0 : ℝ) < (q : ℝ) := lt_trans (div_pos (by linarith) (hw_pos i1)) hq1
      exact_mod_cast h0lt
    let num : ℕ := q.num.toNat
    let den : ℕ := q.den
    have hq_eq : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
      have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
      have htoNat : ((num : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnn
      have hrat : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      rw [hrat, ← htoNat]
      simp [den]
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr q.pos
    let u : Fin k →₀ ℕ := den • Finsupp.single i0 1
    let v : Fin k →₀ ℕ := num • Finsupp.single i1 1
    have hdot_u : ∀ w' : Fin k → ℝ, ∑ i : Fin k, w' i * (u i : ℝ) = w' i0 * (den : ℝ) := by
      intro w'
      rw [Finset.sum_eq_single i0]
      · simp [u]
      · intro i _ hi; simp [u, hi.symm]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hdot_v : ∀ w' : Fin k → ℝ, ∑ i : Fin k, w' i * (v i : ℝ) = w' i1 * (num : ℝ) := by
      intro w'
      rw [Finset.sum_eq_single i1]
      · simp [v]
      · intro i _ hi; simp [v, hi.symm]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have h1_lt : m1.toSyn u < m1.toSyn v := by
      apply (hm1 u v).1
      rw [hdot_u, hdot_v]
      simp only [w1, if_pos rfl, if_neg hi01.symm]
      rw [hq_eq] at hq1
      have h1 : w i0 - δ / 2 < (num : ℝ) / (den : ℝ) * w i1 := (div_lt_iff₀ (hw_pos i1)).mp hq1
      have h2 : (w i0 - δ / 2) * (den : ℝ) < (num : ℝ) / (den : ℝ) * w i1 * (den : ℝ) :=
        mul_lt_mul_of_pos_right h1 hden_pos
      have h3 : (num : ℝ) / (den : ℝ) * w i1 * (den : ℝ) = w i1 * (num : ℝ) := by
        field_simp [hden_pos.ne']
      linarith
    have h2_gt : m2.toSyn v < m2.toSyn u := by
      apply (hm2 v u).1
      rw [hdot_u, hdot_v]
      simp only [w2, if_pos rfl, if_neg hi01.symm]
      rw [hq_eq] at hq2
      have h1 : (num : ℝ) / (den : ℝ) * w i1 < w i0 + δ / 2 := (lt_div_iff₀ (hw_pos i1)).mp hq2
      have h2 : (num : ℝ) / (den : ℝ) * w i1 * (den : ℝ) < (w i0 + δ / 2) * (den : ℝ) :=
        mul_lt_mul_of_pos_right h1 hden_pos
      have h3 : (num : ℝ) / (den : ℝ) * w i1 * (den : ℝ) = w i1 * (num : ℝ) := by
        field_simp [hden_pos.ne']
      linarith
    intro heq
    have hpair := congrFun heq (u, v)
    simp only [comparisons, h1_lt, not_lt_of_gt h2_gt] at hpair
    cases hpair
  by_cases h1 : comparisons m1 = comparisons m
  · exact ⟨m2, hagree2, fun h2 => hdiff12 (h1.trans h2.symm)⟩
  · exact ⟨m1, hagree1, h1⟩

private lemma part3 : ∀ k : ℕ, 2 ≤ k → Nonempty (OrderSpace k ≃ₜ (ℕ → Bool)) := by
  intro k hk
  let Idx := (Fin k →₀ ℕ) × (Fin k →₀ ℕ)
  have hInf : Infinite Idx := by
    refine Infinite.of_injective (fun n : ℕ => (Finsupp.single (⟨0, by omega⟩ : Fin k) n, 0)) ?_
    intro a b h
    have h1 := congrArg (fun p : Idx => p.1 ⟨0, by omega⟩) h
    simpa using h1
  have hCnt : Countable Idx := inferInstance
  have hcard : Cardinal.mk Idx = Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact le_antisymm (Cardinal.mk_le_aleph0) (Cardinal.aleph0_le_mk Idx)
  let eIdx : Idx ≃ ℕ := Classical.choice (Cardinal.eq.mp hcard)
  let eSpace : (Idx → Bool) ≃ₜ (ℕ → Bool) :=
    { toFun := fun f n => f (eIdx.symm n)
      invFun := fun g p => g (eIdx p)
      left_inv := fun f => by ext p; simp
      right_inv := fun g => by ext n; simp
      continuous_toFun := continuous_pi fun n => continuous_apply (eIdx.symm n)
      continuous_invFun := continuous_pi fun p => continuous_apply (eIdx p) }
  let K : Set (ℕ → Bool) := eSpace '' Set.range (@comparisons.{0} k)
  have hK_ne : K.Nonempty := ⟨eSpace (comparisons (MonomialOrder.lex (σ := Fin k))),
    ⟨comparisons (MonomialOrder.lex (σ := Fin k)), ⟨MonomialOrder.lex, rfl⟩, rfl⟩⟩
  have hK_closed : IsClosed K :=
    eSpace.isClosed_image.mpr (isClosed_range_comparisons k)
  have hK_perf : ∀ x ∈ K, ∀ n : ℕ, ∃ y ∈ K, (∀ i < n, y i = x i) ∧ y ≠ x := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩ n
    let F : Finset Idx := (Finset.range n).image eIdx.symm
    obtain ⟨m', hagree, hne⟩ := no_isolated_monomialOrder hk m F
    refine ⟨eSpace (comparisons m'), ⟨comparisons m', ⟨m', rfl⟩, rfl⟩, ?_, ?_⟩
    · intro i hi
      change comparisons m' (eIdx.symm i) = comparisons m (eIdx.symm i)
      exact hagree (eIdx.symm i) (Finset.mem_image_of_mem eIdx.symm (Finset.mem_range.mpr hi))
    · intro heq
      exact hne (eSpace.injective heq)
  obtain ⟨eCantor⟩ := brouwer_cantor hK_ne hK_closed hK_perf
  let eSub : OrderSpace k ≃ₜ K := eSpace.image (Set.range (@comparisons.{0} k))
  exact ⟨eSub.trans eCantor⟩

end OMA.Mo476147C2

theorem OMA.solution : type_of% @OMA.S_mo_476147_c2.main :=
  ⟨OMA.Mo476147C2.part1, OMA.Mo476147C2.part2, OMA.Mo476147C2.part3⟩
