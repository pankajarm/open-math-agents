import OMAStatements.S_mo_428361

open Set Topology

namespace OMA.S_mo_428361

-- ============================================================================
-- Section 1: Norm uniqueness and contractivity from the sup-norm hypothesis
-- ============================================================================

section NormHelpers

private lemma norm_pi_le {X A : Type*} {B : X → Type*} [CStarAlgebra A] [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x)
    (hnorm : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (a : A) (x : X) : ‖π x a‖ ≤ ‖a‖ :=
  ((hnorm a ‖a‖ (norm_nonneg a)).mp le_rfl) x

private lemma eq_of_pi_eq {X A : Type*} {B : X → Type*} [CStarAlgebra A] [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x)
    (hnorm : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    {a₁ a₂ : A} (h : ∀ x, π x a₁ = π x a₂) : a₁ = a₂ := by
  have h0 : ‖a₁ - a₂‖ ≤ 0 := (hnorm (a₁ - a₂) 0 le_rfl).mpr fun x => by
    rw [map_sub, h x, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end NormHelpers

-- ============================================================================
-- Section 2: Part 1 — Canonical test topology
-- ============================================================================

section Part1

private lemma part1_proof {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x) (hsurj : ∀ x, Function.Surjective (π x))
    (hnorm : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r)) :
    (∃ τ, realizes π τ) ↔ realizes π (tests π (Set.range fun a : A => fun _ : X => a)) := by
  let F₀ : Set (X → A) := Set.range fun a : A => fun _ : X => a
  let τ₀ := tests π F₀
  constructor
  · rintro ⟨τ, hfst_cont, hfst_open, hind, hsec⟩
    -- τ₀ is finer than τ: every τ-open set is τ₀-open
    have hle : τ₀ ≤ τ := by
      intro U hU
      refine ⟨fun x => (hind x).continuous.isOpen_preimage U hU, ?_⟩
      rintro _ ⟨a, rfl⟩
      have hcont : @Continuous X _ _ τ (graphOf (fun x => π x a)) :=
        (hsec (fun x => π x a)).mpr ⟨a, fun _ => rfl, fun a' ha' => eq_of_pi_eq π hnorm ha'⟩
      exact hcont.isOpen_preimage U hU
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Continuous[τ₀] Sigma.fst
      exact continuous_def.mpr fun V hV => hle _ (hfst_cont.isOpen_preimage V hV)
    · -- IsOpenMap[τ₀] Sigma.fst
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨⟨y, b⟩, hyU, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj y b
      refine ⟨graphOf (fun z => π z a) ⁻¹' U, ?_, hU.2 (fun _ => a) ⟨a, rfl⟩, hyU⟩
      intro z hz
      exact ⟨⟨z, π z a⟩, hz, rfl⟩
    · -- ∀ x, IsInducing[τ₀] (Sigma.mk x)
      intro x
      rw [@isInducing_iff _ _ _ τ₀]
      apply le_antisymm
      · intro V hV
        rw [@isOpen_induced_iff _ _ τ₀] at hV
        rcases hV with ⟨U, hU, rfl⟩
        exact hU.1 x
      · intro V hV
        rw [@isOpen_induced_iff _ _ τ₀]
        have hV' : IsOpen[TopologicalSpace.induced (Sigma.mk x) τ] V := by
          rw [← (hind x).eq_induced]; exact hV
        rw [@isOpen_induced_iff _ _ τ] at hV'
        rcases hV' with ⟨U, hU, rfl⟩
        exact ⟨U, hle U hU, rfl⟩
    · -- ∀ s, Continuous[τ₀] (graphOf s) ↔ ∃! a, ∀ x, π x a = s x
      intro s
      constructor
      · intro hs
        exact (hsec s).mp ((@continuous_def _ _ _ τ _).mpr fun U hU =>
          (@Continuous.isOpen_preimage _ _ _ τ₀ _ hs) U (hle U hU))
      · rintro ⟨a, ha, _⟩
        have hs : s = fun x => π x a := funext fun x => (ha x).symm
        rw [hs]
        rw [continuous_def]
        intro U hU
        exact hU.2 (fun _ => a) ⟨a, rfl⟩
  · intro h; exact ⟨τ₀, h⟩

end Part1

-- ============================================================================
-- Section 3: Part 2 — Tube topology and partition of unity
-- ============================================================================

section Part2

private def tube {X A : Type*} {B : X → Type*} [CStarAlgebra A] [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x) (V : Set X) (a : A) (ε : ℝ) : Set (Σ x, B x) :=
  { z | z.1 ∈ V ∧ ‖z.2 - π z.1 a‖ < ε }

private def tubeTopology {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x)
    (hsurj : ∀ x, Function.Surjective (π x))
    (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) :
    TopologicalSpace (Σ x, B x) where
  IsOpen U := ∀ z ∈ U, ∃ (V : Set X) (a : A) (ε : ℝ),
    IsOpen V ∧ 0 < ε ∧ z ∈ tube π V a ε ∧ tube π V a ε ⊆ U
  isOpen_univ := by
    intro ⟨x, b⟩ _
    obtain ⟨a, rfl⟩ := hsurj x b
    refine ⟨univ, a, 1, isOpen_univ, zero_lt_one, ?_, subset_univ _⟩
    simp [tube]
  isOpen_inter := by
    intro U₁ U₂ hU₁ hU₂ ⟨x, b⟩ ⟨h1, h2⟩
    rcases hU₁ ⟨x, b⟩ h1 with ⟨V₁, a₁, ε₁, hV₁, _, ⟨hxV₁, hx1⟩, hsub1⟩
    rcases hU₂ ⟨x, b⟩ h2 with ⟨V₂, a₂, ε₂, hV₂, _, ⟨hxV₂, hx2⟩, hsub2⟩
    obtain ⟨a, rfl⟩ := hsurj x b
    let δ := min ((ε₁ - ‖π x a - π x a₁‖) / 2) ((ε₂ - ‖π x a - π x a₂‖) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let W₁ := { y : X | ‖π y (a - a₁)‖ < ε₁ - δ }
    let W₂ := { y : X | ‖π y (a - a₂)‖ < ε₂ - δ }
    have hW₁ : IsOpen W₁ := husc (a - a₁) (ε₁ - δ)
    have hW₂ : IsOpen W₂ := husc (a - a₂) (ε₂ - δ)
    have hxW₁ : x ∈ W₁ := by
      show ‖π x (a - a₁)‖ < ε₁ - δ
      rw [map_sub]
      have : δ ≤ (ε₁ - ‖π x a - π x a₁‖) / 2 := min_le_left _ _
      linarith
    have hxW₂ : x ∈ W₂ := by
      show ‖π x (a - a₂)‖ < ε₂ - δ
      rw [map_sub]
      have : δ ≤ (ε₂ - ‖π x a - π x a₂‖) / 2 := min_le_right _ _
      linarith
    refine ⟨V₁ ∩ V₂ ∩ W₁ ∩ W₂, a, δ, ((hV₁.inter hV₂).inter hW₁).inter hW₂, hδ, ?_, ?_⟩
    · refine ⟨⟨⟨⟨hxV₁, hxV₂⟩, hxW₁⟩, hxW₂⟩, ?_⟩
      simp [hδ]
    · rintro ⟨y, w⟩ ⟨⟨⟨⟨hyV₁, hyV₂⟩, hyW₁⟩, hyW₂⟩, hw⟩
      refine ⟨hsub1 ⟨hyV₁, ?_⟩, hsub2 ⟨hyV₂, ?_⟩⟩
      · calc ‖w - π y a₁‖ = ‖(w - π y a) + π y (a - a₁)‖ := by rw [map_sub]; abel_nf
          _ ≤ ‖w - π y a‖ + ‖π y (a - a₁)‖ := norm_add_le _ _
          _ < δ + (ε₁ - δ) := add_lt_add hw hyW₁
          _ = ε₁ := by ring
      · calc ‖w - π y a₂‖ = ‖(w - π y a) + π y (a - a₂)‖ := by rw [map_sub]; abel_nf
          _ ≤ ‖w - π y a‖ + ‖π y (a - a₂)‖ := norm_add_le _ _
          _ < δ + (ε₂ - δ) := add_lt_add hw hyW₂
          _ = ε₂ := by ring
  isOpen_sUnion := by
    intro S hS z ⟨U, hUS, hzU⟩
    rcases hS U hUS z hzU with ⟨V, a, ε, hV, hε, hz, hsub⟩
    exact ⟨V, a, ε, hV, hε, hz, hsub.trans (subset_sUnion_of_mem hUS)⟩

private lemma tube_isOpen {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
    {B : X → Type*} [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x) (hsurj : ∀ x, Function.Surjective (π x))
    (husc : ∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r})
    {V : Set X} (hV : IsOpen V) (a : A) {ε : ℝ} (hε : 0 < ε) :
    IsOpen[tubeTopology π hsurj husc] (tube π V a ε) :=
  fun _ hz => ⟨V, a, ε, hV, hε, hz, Subset.rfl⟩

private lemma part2_proof {X A : Type*} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [CStarAlgebra A] {B : X → Type*} [∀ x, CStarAlgebra (B x)]
    (π : ∀ x, A →⋆ₐ[ℂ] B x) (hsurj : ∀ x, Function.Surjective (π x))
    (hnorm : ∀ (a : A) (r : ℝ), 0 ≤ r → (‖a‖ ≤ r ↔ ∀ x, ‖π x a‖ ≤ r))
    (hnt : ∀ x, Nontrivial (B x))
    (hsep : ∀ x y : X, x ≠ y → ∃ a : A, π x a = 0 ∧ π y a = 1) :
    (∃ τ, realizes π τ ∧
      (∀ f : C(X, A), @Continuous X _ _ τ (graphOf (fun x => π x (f x)))) ∧
      ∀ r : ℝ, IsOpen[τ] {z : Σ x, B x | ‖z.2‖ < r}) ↔
     (∀ (a : A) (r : ℝ), IsOpen {x | ‖π x a‖ < r}) ∧
     ∀ (c : C(X, ℝ)) (a : A), ∃ b : A, ∀ x, π x b = c x • π x a := by
  constructor
  · rintro ⟨τ, ⟨_, _, _, hsec⟩, hcont, hopen⟩
    refine ⟨?_, ?_⟩
    · intro a r
      have h1 := hcont (ContinuousMap.const X a)
      exact h1.isOpen_preimage {z : Σ x, B x | ‖z.2‖ < r} (hopen r)
    · intro c a
      let f : C(X, A) := ⟨fun x => (c x : ℝ) • a, c.continuous.smul continuous_const⟩
      have hf := hcont f
      have hsmul : ∀ x, π x (f x) = c x • π x a := fun x => by
        change π x ((c x : ℝ) • a) = c x • π x a
        rw [← Complex.coe_smul (c x) a, map_smul, Complex.coe_smul]
      have hcont' : @Continuous X _ _ τ (graphOf (fun x => c x • π x a)) := by
        have heq : (fun x => π x (f x)) = fun x => c x • π x a := funext hsmul
        rwa [heq] at hf
      obtain ⟨b, hb, _⟩ := (hsec _).mp hcont'
      exact ⟨b, hb⟩
  · rintro ⟨husc, hmod⟩
    let τ := tubeTopology π hsurj husc
    -- First show X is T2Space (hence NormalSpace since CompactSpace X)
    have : T2Space X := by
      refine ⟨fun x y hxy => ?_⟩
      obtain ⟨a, hxa, hya⟩ := hsep x y hxy
      refine ⟨{ z | ‖π z a‖ < 1 / 2 }, { z | ‖π z (1 - a)‖ < 1 / 2 },
        husc a (1 / 2), husc (1 - a) (1 / 2), ?_, ?_, ?_⟩
      · show ‖π x a‖ < 1 / 2; rw [hxa, norm_zero]; norm_num
      · show ‖π y (1 - a)‖ < 1 / 2; rw [map_sub, map_one, hya, sub_self, norm_zero]; norm_num
      · rw [Set.disjoint_left]
        intro z hz1 hz2
        have h1 : ‖(1 : B z)‖ = 1 := norm_one
        have h2 : ‖(1 : B z)‖ ≤ ‖π z a‖ + ‖π z (1 - a)‖ := by
          calc ‖(1 : B z)‖ = ‖π z a + π z (1 - a)‖ := by rw [← map_add, add_sub_cancel, map_one]
            _ ≤ ‖π z a‖ + ‖π z (1 - a)‖ := norm_add_le _ _
        linarith [show ‖π z a‖ < 1 / 2 from hz1, show ‖π z (1 - a)‖ < 1 / 2 from hz2]
    -- Helper: every f : C(X, A) gives a τ-continuous section
    have hcont_C : ∀ f : C(X, A), @Continuous X _ _ τ (graphOf (fun x => π x (f x))) := by
      intro f
      rw [continuous_def]
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      rcases hU ⟨x, π x (f x)⟩ hx with ⟨V, a, ε, hV, _, ⟨hxV, hxε⟩, hsub⟩
      let δ := (ε - ‖π x (f x) - π x a‖) / 2
      have hδ : 0 < δ := by dsimp only at hxε; dsimp [δ]; linarith
      let W₁ := { y : X | ‖π y (f x - a)‖ < ε - δ }
      let W₂ := { y : X | ‖f y - f x‖ < δ }
      have hW₁ : IsOpen W₁ := husc (f x - a) (ε - δ)
      have hW₂ : IsOpen W₂ := isOpen_lt ((f.continuous.sub continuous_const).norm) continuous_const
      have hxW₁ : x ∈ W₁ := by
        show ‖π x (f x - a)‖ < ε - δ
        dsimp only at hxε
        rw [map_sub]; dsimp [δ]; linarith
      have hxW₂ : x ∈ W₂ := by
        show ‖f x - f x‖ < δ
        rw [sub_self, norm_zero]; exact hδ
      refine ⟨V ∩ W₁ ∩ W₂, ?_, (hV.inter hW₁).inter hW₂, ⟨⟨hxV, hxW₁⟩, hxW₂⟩⟩
      intro y ⟨⟨hyV, hyW₁⟩, hyW₂⟩
      apply hsub
      refine ⟨hyV, ?_⟩
      calc ‖π y (f y) - π y a‖ = ‖π y (f y - f x) + π y (f x - a)‖ := by
            rw [map_sub, map_sub]; abel_nf
        _ ≤ ‖π y (f y - f x)‖ + ‖π y (f x - a)‖ := norm_add_le _ _
        _ ≤ ‖f y - f x‖ + ‖π y (f x - a)‖ := add_le_add (norm_pi_le π hnorm _ y) le_rfl
        _ < δ + (ε - δ) := add_lt_add hyW₂ hyW₁
        _ = ε := by ring
    refine ⟨τ, ⟨?_, ?_, ?_, ?_⟩, hcont_C, ?_⟩
    · -- Continuous[τ] Sigma.fst
      rw [continuous_def]
      intro V hV ⟨x, b⟩ hxV
      obtain ⟨a, rfl⟩ := hsurj x b
      refine ⟨V, a, 1, hV, zero_lt_one, ⟨hxV, by simp⟩, fun z hz => hz.1⟩
    · -- IsOpenMap[τ] Sigma.fst
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨⟨y, b⟩, hyU, rfl⟩
      rcases hU ⟨y, b⟩ hyU with ⟨V, a, ε, hV, hε, ⟨hyV, _⟩, hsub⟩
      refine ⟨V, ?_, hV, hyV⟩
      intro z hzV
      exact ⟨⟨z, π z a⟩, hsub ⟨hzV, by simp [hε]⟩, rfl⟩
    · -- ∀ x, IsInducing[τ] (Sigma.mk x)
      intro x
      rw [isInducing_iff]
      apply le_antisymm
      · intro W hW
        rw [isOpen_induced_iff] at hW
        rcases hW with ⟨U, hU, rfl⟩
        rw [Metric.isOpen_iff]
        intro b hb
        rcases hU ⟨x, b⟩ hb with ⟨V, a, ε, _, _, ⟨hxV, hbx⟩, hsub⟩
        refine ⟨ε - ‖b - π x a‖, by linarith, fun b' hb' => hsub ⟨hxV, ?_⟩⟩
        rw [Metric.mem_ball, dist_eq_norm] at hb'
        calc ‖b' - π x a‖ = ‖(b' - b) + (b - π x a)‖ := by abel_nf
          _ ≤ ‖b' - b‖ + ‖b - π x a‖ := norm_add_le _ _
          _ < (ε - ‖b - π x a‖) + ‖b - π x a‖ := by linarith
          _ = ε := by ring
      · intro W hW
        rw [isOpen_induced_iff]
        -- Build U = ⋃ b ∈ W, tube univ a_b ε_b where ball b ε_b ⊆ W
        let U : Set (Σ y, B y) :=
          ⋃ (p : { p : B x × ℝ // p.1 ∈ W ∧ 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ W }),
            tube π univ (Classical.choose (hsurj x p.1.1)) p.1.2
        have hU_open : IsOpen[τ] U := isOpen_iUnion fun p =>
          tube_isOpen π hsurj husc isOpen_univ _ p.2.2.1
        refine ⟨U, hU_open, ?_⟩
        ext b
        simp only [mem_preimage, U, mem_iUnion]
        constructor
        · rintro ⟨⟨⟨b0, ε⟩, hb0W, hε, hball⟩, _, hdist⟩
          have hchoose := Classical.choose_spec (hsurj x b0)
          rw [hchoose] at hdist
          exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)
        · intro hbW
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW b hbW
          refine ⟨⟨⟨b, ε⟩, hbW, hε, hball⟩, mem_univ x, ?_⟩
          rw [Classical.choose_spec (hsurj x b), sub_self, norm_zero]
          exact hε
    · -- ∀ s, Continuous[τ] (graphOf s) ↔ ∃! a, ∀ x, π x a = s x
      intro s
      constructor
      · intro hs
        -- For every ε > 0, approximate s uniformly within ε using a partition of unity
        have happrox : ∀ ε : ℝ, 0 < ε → ∃ a : A, ∀ x, ‖s x - π x a‖ ≤ ε := by
          intro ε hε
          -- Open cover of X by V_x = { y | ‖s y - π y a_x‖ < ε }
          let aOf : X → A := fun x => Classical.choose (hsurj x (s x))
          let V : X → Set X := fun x => graphOf s ⁻¹' tube π univ (aOf x) ε
          have hV_open : ∀ x, IsOpen (V x) := fun x =>
            hs.isOpen_preimage _ (tube_isOpen π hsurj husc isOpen_univ (aOf x) hε)
          have hV_mem : ∀ x, x ∈ V x := fun x => by
            show x ∈ univ ∧ ‖s x - π x (aOf x)‖ < ε
            refine ⟨mem_univ x, ?_⟩
            rw [Classical.choose_spec (hsurj x (s x)), sub_self, norm_zero]
            exact hε
          obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open (fun x _ => mem_iUnion.mpr ⟨x, hV_mem x⟩)
          -- Partition of unity subordinate to { V x | x ∈ t }
          have hcov : (⋃ i : t, V i.1) = univ := by
            ext y; simp only [mem_iUnion, mem_univ, iff_true]
            have := ht (mem_univ y)
            simp only [mem_iUnion] at this
            rcases this with ⟨x, hxt, hy⟩
            exact ⟨⟨x, hxt⟩, hy⟩
          obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) (X := X)
            isClosed_univ (fun i : t => V i.1) (fun i => hV_open i.1) (by rw [hcov])
          -- For each i : t, pick b i : A representing ρ i • π _ (aOf i)
          have hb_ex : ∀ i : t, ∃ b : A, ∀ y, π y b = ρ i y • π y (aOf i.1) :=
            fun i => hmod (ρ i) (aOf i.1)
          let b : t → A := fun i => Classical.choose (hb_ex i)
          have hb_spec : ∀ i : t, ∀ y, π y (b i) = ρ i y • π y (aOf i.1) :=
            fun i => Classical.choose_spec (hb_ex i)
          refine ⟨∑ i : t, b i, fun y => ?_⟩
          have hsum1 : ∑ i : t, ρ i y = 1 := by
            have := ρ.sum_eq_one (mem_univ y)
            simpa [finsum_eq_sum_of_fintype] using this
          have hdiff : s y - π y (∑ i : t, b i) = ∑ i : t, ρ i y • (s y - π y (aOf i.1)) := by
            rw [map_sum]
            simp_rw [hb_spec, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
          rw [hdiff]
          calc ‖∑ i : t, ρ i y • (s y - π y (aOf i.1))‖
              ≤ ∑ i : t, ‖ρ i y • (s y - π y (aOf i.1))‖ := norm_sum_le _ _
            _ = ∑ i : t, ρ i y * ‖s y - π y (aOf i.1)‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i y)]
            _ ≤ ∑ i : t, ρ i y * ε := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h0 : ρ i y = 0
                · rw [h0, zero_mul, zero_mul]
                · have hyV : y ∈ V i.1 := hρ_sub i (subset_tsupport _ h0)
                  exact mul_le_mul_of_nonneg_left (le_of_lt hyV.2) (ρ.nonneg i y)
            _ = (∑ i : t, ρ i y) * ε := (Finset.sum_mul _ _ _).symm
            _ = ε := by rw [hsum1, one_mul]
        -- Take a_n with ∀ x, ‖s x - π x (a n)‖ ≤ 1 / (n + 1)
        let a : ℕ → A := fun n => Classical.choose (happrox (1 / (n + 1 : ℝ)) (by positivity))
        have ha : ∀ (n : ℕ) (x : X), ‖s x - π x (a n)‖ ≤ 1 / (n + 1 : ℝ) :=
          fun n => Classical.choose_spec (happrox (1 / (n + 1 : ℝ)) (by positivity))
        have hcauchy : CauchySeq a := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
          refine ⟨N, fun m hm n hn => ?_⟩
          rw [dist_eq_norm]
          have hbound : ‖a m - a n‖ ≤ 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := by
            refine (hnorm (a m - a n) _ (by positivity)).mpr fun x => ?_
            calc ‖π x (a m - a n)‖ = ‖(π x (a m) - s x) + (s x - π x (a n))‖ := by
                  rw [map_sub]; abel_nf
              _ ≤ ‖π x (a m) - s x‖ + ‖s x - π x (a n)‖ := norm_add_le _ _
              _ = ‖s x - π x (a m)‖ + ‖s x - π x (a n)‖ := by rw [norm_sub_rev]
              _ ≤ 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_le_add (ha m x) (ha n x)
          have hm1 : 1 / (m + 1 : ℝ) < ε / 2 := by
            rw [div_lt_div_iff₀ (by positivity) two_pos]
            have hN' : 2 / ε < (N : ℝ) := hN
            have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            have : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN'
            nlinarith
          have hn1 : 1 / (n + 1 : ℝ) < ε / 2 := by
            rw [div_lt_div_iff₀ (by positivity) two_pos]
            have hN' : 2 / ε < (N : ℝ) := hN
            have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN'
            nlinarith
          linarith
        obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hcauchy
        have ha₀_eq : ∀ x, π x a₀ = s x := fun x => by
          have h0 : ‖π x a₀ - s x‖ ≤ 0 := by
            by_contra hpos
            push Not at hpos
            obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha₀ (‖π x a₀ - s x‖ / 2) (by linarith)
            obtain ⟨M, hM⟩ := exists_nat_gt (2 / ‖π x a₀ - s x‖)
            let n := max N M
            have h1 : ‖a n - a₀‖ < ‖π x a₀ - s x‖ / 2 := by
              simpa [dist_eq_norm] using hN n (le_max_left N M)
            have h2 : 1 / (n + 1 : ℝ) < ‖π x a₀ - s x‖ / 2 := by
              rw [div_lt_div_iff₀ (by positivity) two_pos]
              have hM' : 2 < (M : ℝ) * ‖π x a₀ - s x‖ := (div_lt_iff₀ hpos).mp hM
              have hn' : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N M)
              nlinarith
            have h3 : ‖π x a₀ - s x‖ ≤ ‖a n - a₀‖ + 1 / (n + 1 : ℝ) := by
              calc ‖π x a₀ - s x‖ = ‖π x (a₀ - a n) + (π x (a n) - s x)‖ := by rw [map_sub]; abel_nf
                _ ≤ ‖π x (a₀ - a n)‖ + ‖π x (a n) - s x‖ := norm_add_le _ _
                _ ≤ ‖a₀ - a n‖ + ‖s x - π x (a n)‖ := by
                    rw [norm_sub_rev (π x (a n)) (s x)]
                    exact add_le_add (norm_pi_le π hnorm _ x) le_rfl
                _ ≤ ‖a n - a₀‖ + 1 / (n + 1 : ℝ) := by
                    rw [norm_sub_rev a₀ (a n)]
                    exact add_le_add le_rfl (ha n x)
            linarith
          exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
        exact ⟨a₀, ha₀_eq, fun a' ha' => eq_of_pi_eq π hnorm fun x => (ha' x).trans (ha₀_eq x).symm⟩
      · rintro ⟨a, ha, _⟩
        have hs : s = fun x => π x a := funext fun x => (ha x).symm
        rw [hs]
        exact hcont_C (ContinuousMap.const X a)
    · -- ∀ r, IsOpen[τ] { z | ‖z.2‖ < r }
      intro r ⟨x, b⟩ hb
      have hr : 0 < r := lt_of_le_of_lt (norm_nonneg b) hb
      refine ⟨univ, 0, r, isOpen_univ, hr, ⟨mem_univ x, by simpa using hb⟩, ?_⟩
      rintro ⟨y, w⟩ ⟨_, hw⟩
      simpa using hw

end Part2

end OMA.S_mo_428361

theorem OMA.solution : type_of% @OMA.S_mo_428361.main := by
  intro X A _ _ _ _ B _ π hsurj hnorm
  exact ⟨OMA.S_mo_428361.part1_proof π hsurj hnorm,
         fun hnt hsep => OMA.S_mo_428361.part2_proof π hsurj hnorm hnt hsep⟩
