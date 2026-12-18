import OMAStatements.S_mo_103646

open OMA.S_mo_103646 Metric Set Topology

namespace OMA.P_mo_103646

/-! ### Householder reflection sending unit vector `n` to unit vector `m` -/

private noncomputable def householderCLM (v : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    ((2 / (‖v‖ ^ 2)) • (innerSL ℝ v)).smulRight v

private lemma householderCLM_apply (v x : Space) :
    householderCLM v x = x - (2 / ‖v‖ ^ 2 * inner ℝ v x) • v := by
  simp only [householderCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]

private lemma householderCLM_invol {v : Space} (hv : v ≠ 0) (x : Space) :
    householderCLM v (householderCLM v x) = x := by
  have hnorm2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [householderCLM_apply, householderCLM_apply, inner_sub_right, inner_smul_right, hvv]
  have hcoeff : 2 / ‖v‖ ^ 2 * (inner ℝ v x - 2 / ‖v‖ ^ 2 * inner ℝ v x * ‖v‖ ^ 2) =
      -(2 / ‖v‖ ^ 2 * inner ℝ v x) := by
    field_simp [hnorm2]
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderCLM_inner {v : Space} (hv : v ≠ 0) (x y : Space) :
    inner ℝ (householderCLM v x) (householderCLM v y) = inner ℝ x y := by
  have hnorm2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [householderCLM_apply, householderCLM_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hvv,
    real_inner_comm x v]
  simp only [conj_trivial]
  field_simp [hnorm2]
  ring

private lemma householderCLM_swap (n m : Direction) (hnm : n.val ≠ m.val) :
    householderCLM (n.val - m.val) n.val = m.val := by
  have hv : n.val - m.val ≠ 0 := sub_ne_zero.mpr hnm
  have hn : ‖n.val‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp n.2]
  have hm : ‖m.val‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp m.2]
  have hnn : inner ℝ n.val n.val = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hmm : inner ℝ m.val m.val = 1 := by rw [real_inner_self_eq_norm_sq, hm, one_pow]
  have hnorm2 : ‖n.val - m.val‖ ^ 2 = 2 * (1 - inner ℝ m.val n.val) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hnn, hmm, real_inner_comm n.val m.val]
    ring
  have hinner : inner ℝ (n.val - m.val) n.val = 1 - inner ℝ m.val n.val := by
    rw [inner_sub_left, hnn]
  have h1 : 1 - inner ℝ m.val n.val ≠ 0 := by
    intro h0
    have h2 : ‖n.val - m.val‖ ^ 2 = 0 := by rw [hnorm2, h0, mul_zero]
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  rw [householderCLM_apply, hnorm2, hinner]
  have hcoeff : 2 / (2 * (1 - inner ℝ m.val n.val)) * (1 - inner ℝ m.val n.val) = 1 := by
    field_simp [h1]
  rw [hcoeff, one_smul, sub_sub_cancel]

private noncomputable def householderHomeo (n m : Direction) (hnm : n.val ≠ m.val) :
    Space ≃ₜ Space where
  toFun := householderCLM (n.val - m.val)
  invFun := householderCLM (n.val - m.val)
  left_inv := householderCLM_invol (sub_ne_zero.mpr hnm)
  right_inv := householderCLM_invol (sub_ne_zero.mpr hnm)
  continuous_toFun := (householderCLM (n.val - m.val)).continuous
  continuous_invFun := (householderCLM (n.val - m.val)).continuous

private lemma householderHomeo_plane (n m : Direction) (hnm : n.val ≠ m.val) :
    householderHomeo n m hnm '' plane n = plane m := by
  have hv : n.val - m.val ≠ 0 := sub_ne_zero.mpr hnm
  ext y
  simp only [mem_image, plane, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change inner ℝ m.val (householderCLM (n.val - m.val) x) = 0
    calc inner ℝ m.val (householderCLM (n.val - m.val) x)
        = inner ℝ (householderCLM (n.val - m.val) n.val) (householderCLM (n.val - m.val) x) := by
          rw [householderCLM_swap n m hnm]
      _ = inner ℝ n.val x := householderCLM_inner hv _ _
      _ = 0 := hx
  · intro hy
    refine ⟨householderCLM (n.val - m.val) y, ?_, householderCLM_invol hv y⟩
    rw [← householderCLM_inner hv n.val (householderCLM (n.val - m.val) y),
      householderCLM_swap n m hnm, householderCLM_invol hv y]
    exact hy

private lemma one_lt_rank_space : 1 < Module.rank ℝ Space := by
  have h : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  rw [← Module.finrank_eq_rank, h]
  norm_num

/-! ### Part 1: General properties of `Quotient (types f k)` -/

private theorem part1 (f : Space → ℝ) (_ : RegularLevel f) (k : WithTop ℕ∞) :
    CompactSpace (Quotient (types f k)) ∧ PathConnectedSpace (Quotient (types f k)) ∧
    (T1Space (Quotient (types f k)) ↔
      ∀ n : Direction, IsClosed {m | (types f k).r m n}) ∧
    ∀ j ≤ k, ∃ q : Quotient (types f k) → Quotient (types f j),
      Topology.IsQuotientMap q ∧
      ∀ n, q (Quotient.mk (types f k) n) = Quotient.mk (types f j) n := by
  have : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  have : PathConnectedSpace Direction :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere one_lt_rank_space (0 : Space) zero_le_one)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- CompactSpace
    rw [← isCompact_univ_iff]
    have hsurj : Function.Surjective (Quotient.mk (types f k)) := Quotient.mk_surjective
    rw [← hsurj.range_eq, ← image_univ]
    exact isCompact_univ.image continuous_quotient_mk'
  · -- PathConnectedSpace
    have hsurj : Function.Surjective (Quotient.mk (types f k)) := Quotient.mk_surjective
    have hpc : IsPathConnected (univ : Set (Quotient (types f k))) := by
      rw [← hsurj.range_eq, ← image_univ]
      exact isPathConnected_univ.image continuous_quotient_mk'
    exact ⟨⟨Quotient.mk (types f k) ⟨EuclideanSpace.single 0 1, by simp⟩⟩,
      fun x y => by
        obtain ⟨p, _⟩ := hpc.joinedIn x (mem_univ x) y (mem_univ y)
        exact ⟨p⟩⟩
  · -- T1Space iff equivalence classes are closed
    constructor
    · intro hT1 n
      have hcl : IsClosed ({Quotient.mk (types f k) n} : Set (Quotient (types f k))) := hT1.t1 _
      have hpre : (Quotient.mk (types f k)) ⁻¹' {Quotient.mk (types f k) n} =
          {m | (types f k).r m n} := by
        ext m
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨Quotient.exact, Quotient.sound⟩
      rw [← hpre]
      exact hcl.preimage continuous_quotient_mk'
    · intro hcl
      refine ⟨fun q => ?_⟩
      induction q using Quotient.ind with
      | _ n =>
        rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
        have hpre : (Quotient.mk (types f k)) ⁻¹' {Quotient.mk (types f k) n} =
            {m | (types f k).r m n} := by
          ext m
          simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
          exact ⟨Quotient.exact, Quotient.sound⟩
        change IsClosed (Quotient.mk (types f k) ⁻¹' {Quotient.mk (types f k) n})
        rw [hpre]
        exact hcl n
  · -- Quotient map from k to j ≤ k
    intro j hjk
    let q : Quotient (types f k) → Quotient (types f j) :=
      Quotient.lift (Quotient.mk (types f j)) (fun n m ⟨h, hs, ht, hp, hc⟩ =>
        Quotient.sound ⟨h, hs.of_le hjk, ht.of_le hjk, hp, hc⟩)
    have hq_cont : Continuous q := continuous_quot_lift _ continuous_quotient_mk'
    have hq_comp : q ∘ Quotient.mk (types f k) = Quotient.mk (types f j) := rfl
    refine ⟨q, ?_, fun _ => rfl⟩
    exact Topology.IsQuotientMap.of_comp (f := Quotient.mk (types f k)) (g := q)
      continuous_quotient_mk' hq_cont (by rw [hq_comp]; exact isQuotientMap_quotient_mk')

/-! ### Part 2: Explicit 2-point Sierpiński example via `f x = x 0` -/

private theorem part2 :
    ∃ f : Space → ℝ, RegularLevel f ∧ ∀ k : WithTop ℕ∞,
      ∃ a b : Quotient (types f k), a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧
        IsOpen ({a} : Set (Quotient (types f k))) ∧
        ¬ IsOpen ({b} : Set (Quotient (types f k))) ∧
        ∀ n, Quotient.mk (types f k) n = a ↔ contour f n = ∅ := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let f : Space → ℝ := L
  have hf_fderiv : ∀ x : Space, fderiv ℝ f x = L := fun x => L.fderiv
  have hf_reg : RegularLevel f := by
    refine ⟨L.contDiff, fun x _ => ?_⟩
    rw [hf_fderiv x]
    intro r
    refine ⟨r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_⟩
    simp [L]
  have hcontour_eq : ∀ n : Direction,
      (n.val 0 ≠ 0 → contour f n = ∅) ∧
      (n.val 0 = 0 → contour f n = {x : Space | x 0 = 0 ∧ inner ℝ n.val x = 0}) := by
    intro n
    have hn1 : ‖n.val‖ = 1 := by simp [← dist_zero_right, Metric.mem_sphere.mp n.2]
    have hnn : inner ℝ n.val n.val = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
    constructor
    · intro hne
      ext y
      simp only [contour, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro x ⟨_, hfd⟩ _
      rw [hf_fderiv x] at hfd
      exact hne hfd
    · intro h0
      ext y
      simp only [contour, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hx0, _⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · change (x - inner ℝ n.val x • n.val) 0 = 0
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero]
          exact hx0
        · change inner ℝ n.val (x - inner ℝ n.val x • n.val) = 0
          rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
      · rintro ⟨hy0, hyn⟩
        refine ⟨y, ⟨hy0, ?_⟩, ?_⟩
        · rw [hf_fderiv y]; exact h0
        · change y - inner ℝ n.val y • n.val = y
          rw [hyn, zero_smul, sub_zero]
  let nA : Direction := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  let nB : Direction := ⟨EuclideanSpace.single (1 : Fin 3) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right]
    simp⟩
  have hnA0 : nA.val 0 ≠ 0 := by simp [nA]
  have hnB0 : nB.val 0 = 0 := by simp [nB]
  have : ConnectedSpace Direction :=
    isConnected_iff_connectedSpace.mp
      (isPathConnected_sphere one_lt_rank_space (0 : Space) zero_le_one).isConnected
  refine ⟨f, hf_reg, fun k => ?_⟩
  let a : Quotient (types f k) := Quotient.mk (types f k) nA
  let b : Quotient (types f k) := Quotient.mk (types f k) nB
  have hmk_a : ∀ n : Direction, Quotient.mk (types f k) n = a ↔ n.val 0 ≠ 0 := by
    intro n
    constructor
    · intro h
      rcases Quotient.exact h with ⟨hhomeo, _, _, _, hc⟩
      intro h0
      have hne : (contour f n).Nonempty := by
        rw [(hcontour_eq n).2 h0]
        exact ⟨0, by simp⟩
      have hemp : contour f nA = ∅ := (hcontour_eq nA).1 hnA0
      rw [hemp] at hc
      rcases hne with ⟨x, hx⟩
      have : hhomeo x ∈ (∅ : Set Space) := hc ▸ ⟨x, hx, rfl⟩
      exact this
    · intro hne
      apply Quotient.sound
      by_cases heq : n.val = nA.val
      · have : n = nA := Subtype.ext heq
        subst this
        exact (types f k).iseqv.1 nA
      · refine ⟨householderHomeo n nA heq,
          (householderCLM (n.val - nA.val)).contDiff,
          (householderCLM (n.val - nA.val)).contDiff,
          householderHomeo_plane n nA heq, ?_⟩
        rw [(hcontour_eq n).1 hne, (hcontour_eq nA).1 hnA0, image_empty]
  have hmk_b : ∀ n : Direction, Quotient.mk (types f k) n = b ↔ n.val 0 = 0 := by
    intro n
    constructor
    · intro h
      rcases Quotient.exact h with ⟨hhomeo, _, _, _, hc⟩
      by_contra hne
      have hemp : contour f n = ∅ := (hcontour_eq n).1 hne
      rw [hemp, image_empty] at hc
      have hmem : (0 : Space) ∈ contour f nB := by
        rw [(hcontour_eq nB).2 hnB0]; simp
      rw [← hc] at hmem
      exact hmem
    · intro h0
      apply Quotient.sound
      by_cases heq : n.val = nB.val
      · have : n = nB := Subtype.ext heq
        subst this
        exact (types f k).iseqv.1 nB
      · have hv0 : (n.val - nB.val) 0 = 0 := by simp [h0, hnB0]
        have hv : n.val - nB.val ≠ 0 := sub_ne_zero.mpr heq
        refine ⟨householderHomeo n nB heq,
          (householderCLM (n.val - nB.val)).contDiff,
          (householderCLM (n.val - nB.val)).contDiff,
          householderHomeo_plane n nB heq, ?_⟩
        rw [(hcontour_eq n).2 h0, (hcontour_eq nB).2 hnB0]
        ext y
        simp only [mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨x, ⟨hx0, hxn⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · change (householderCLM (n.val - nB.val) x) 0 = 0
            rw [householderCLM_apply]
            simp [hx0, hv0]
          · change inner ℝ nB.val (householderCLM (n.val - nB.val) x) = 0
            calc inner ℝ nB.val (householderCLM (n.val - nB.val) x)
                = inner ℝ (householderCLM (n.val - nB.val) n.val) (householderCLM (n.val - nB.val) x) := by
                  rw [householderCLM_swap n nB heq]
              _ = inner ℝ n.val x := householderCLM_inner hv _ _
              _ = 0 := hxn
        · rintro ⟨hy0, hynB⟩
          refine ⟨householderCLM (n.val - nB.val) y, ⟨?_, ?_⟩, householderCLM_invol hv y⟩
          · rw [householderCLM_apply]; simp [hy0, hv0]
          · rw [← householderCLM_inner hv n.val (householderCLM (n.val - nB.val) y),
              householderCLM_swap n nB heq, householderCLM_invol hv y]
            exact hynB
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro hab
    exact hnA0 ((hmk_b nA).mp hab)
  · intro c
    induction c using Quotient.ind with
    | _ n =>
      by_cases h0 : n.val 0 = 0
      · exact Or.inr ((hmk_b n).mpr h0)
      · exact Or.inl ((hmk_a n).mpr h0)
  · rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    have hpre : (Quotient.mk (types f k)) ⁻¹' {a} = {n : Direction | n.val 0 ≠ 0} := by
      ext n; exact hmk_a n
    change IsOpen (Quotient.mk (types f k) ⁻¹' {a})
    rw [hpre]
    exact isOpen_ne_fun (L.continuous.comp continuous_subtype_val) continuous_const
  · intro hopen
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage] at hopen
    have hpre : (Quotient.mk (types f k)) ⁻¹' {b} = {n : Direction | n.val 0 = 0} := by
      ext n; exact hmk_b n
    change IsOpen (Quotient.mk (types f k) ⁻¹' {b}) at hopen
    rw [hpre] at hopen
    have hclosed : IsClosed {n : Direction | n.val 0 = 0} :=
      isClosed_eq (L.continuous.comp continuous_subtype_val) continuous_const
    have hclopen : IsClopen {n : Direction | n.val 0 = 0} := ⟨hclosed, hopen⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · have : nB ∈ (∅ : Set Direction) := hemp ▸ hnB0
      exact this
    · have : nA ∈ {n : Direction | n.val 0 = 0} := huniv.symm ▸ trivial
      exact hnA0 this
  · intro n
    rw [hmk_a n]
    constructor
    · exact (hcontour_eq n).1
    · intro hemp h0
      have hmem : (0 : Space) ∈ contour f n := by rw [(hcontour_eq n).2 h0]; simp
      rw [hemp] at hmem
      exact hmem

theorem proof : type_of% @OMA.S_mo_103646.main :=
  ⟨part1, part2⟩

end OMA.P_mo_103646

theorem OMA.solution : type_of% @OMA.S_mo_103646.main :=
  OMA.P_mo_103646.proof
