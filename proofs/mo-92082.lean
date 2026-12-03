import OMAStatements.S_mo_92082
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_92082.main := by
  intro m n k a _ _ _ _ F
  set P := OMA.S_mo_92082.polyhedron k a with hP
  set b : Fin n → ℝ := fun i => OMA.S_mo_92082.bound k i with hb
  have memP : ∀ x, x ∈ P ↔ ∀ i, dotProduct (a i) x ≤ b i := fun x => Iff.rfl
  have dcomb : ∀ (i : Fin n) (x y : Fin m → ℝ) (α β : ℝ),
      dotProduct (a i) (α • x + β • y) = α * dotProduct (a i) x + β * dotProduct (a i) y := by
    intro i x y α β
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro ⟨hc, he⟩
    rcases Set.eq_empty_or_nonempty F with h0 | hne
    · exact Or.inl h0
    right
    classical
    let I : Finset (Fin n) := Finset.univ.filter (fun i => ∀ y ∈ F, dotProduct (a i) y = b i)
    refine ⟨I, ?_⟩
    -- a point of F strict in all non-tight constraints
    have hT : ∀ T : Finset (Fin n), (∀ i ∈ T, i ∉ I) →
        ∃ x ∈ F, ∀ i ∈ T, dotProduct (a i) x < b i := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp⟩
      | insert j T hj ih =>
        intro hTI
        obtain ⟨x, hxF, hx⟩ := ih (fun i hi => hTI i (Finset.mem_insert_of_mem hi))
        have hjI := hTI j (Finset.mem_insert_self j T)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hjI
        obtain ⟨y, hyF, hy⟩ := hjI
        have hyP := (memP y).1 (he.subset hyF)
        have hxP := (memP x).1 (he.subset hxF)
        have hyj : dotProduct (a j) y < b j := lt_of_le_of_ne (hyP j) hy
        refine ⟨(1/2 : ℝ) • x + (1/2 : ℝ) • y,
          hc hxF hyF (by norm_num) (by norm_num) (by norm_num), ?_⟩
        intro i hi
        rw [dcomb]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · linarith [hxP i]
        · linarith [hx i hi, hyP i]
    obtain ⟨x, hxF, hx⟩ := hT (Finset.univ.filter (fun i => i ∉ I)) (by simp)
    have hxs : ∀ i, i ∉ I → dotProduct (a i) x < b i := fun i hi => hx i (by simp [hi])
    ext y
    constructor
    · intro hyF
      refine ⟨he.subset hyF, fun i hi => ?_⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi y hyF
    · rintro ⟨hyP, hyI⟩
      have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, i ∉ I →
          dotProduct (a i) x + ε * (dotProduct (a i) x - dotProduct (a i) y) < b i := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : i ∈ I
        · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
        · have ht : Tendsto (fun ε : ℝ =>
              dotProduct (a i) x + ε * (dotProduct (a i) x - dotProduct (a i) y))
              (𝓝 0) (𝓝 (dotProduct (a i) x + 0 * (dotProduct (a i) x - dotProduct (a i) y))) :=
            ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0)
          rw [zero_mul, add_zero] at ht
          exact (ht.eventually (gt_mem_nhds (hxs i hi))).mono (fun _ h _ => h)
      obtain ⟨ε, hε, hεpos⟩ := ((hev.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
      have hεpos' : (0 : ℝ) < ε := hεpos
      set z : Fin m → ℝ := (1 + ε) • x + (-ε) • y with hz
      have hzP : z ∈ P := by
        rw [memP]
        intro i
        rw [hz, dcomb]
        by_cases hi : i ∈ I
        · have e1 := hyI i hi
          have e2 : dotProduct (a i) x = b i := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi x hxF
          rw [e1, e2]; exact le_of_eq (by ring)
        · have := hε i hi
          linarith
      have hseg : x ∈ openSegment ℝ y z := by
        refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by
          rw [← add_div, add_comm, div_self (by positivity)], ?_⟩
        rw [hz]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      exact he.left_mem_of_mem_openSegment hyP hzP hxF hseg
  · rintro (h0 | ⟨I, rfl⟩)
    · subst h0
      exact ⟨convex_empty, ⟨Set.empty_subset _, fun _ _ _ _ _ h _ => absurd h (by simp)⟩⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy α β hα hβ hαβ
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · show dotProduct (a i) (α • x + β • y) ≤ b i
        rw [dcomb]
        have h1 := hx.1 i
        have h2 := hy.1 i
        change dotProduct (a i) x ≤ b i at h1
        change dotProduct (a i) y ≤ b i at h2
        have := mul_le_mul_of_nonneg_left h1 hα
        have := mul_le_mul_of_nonneg_left h2 hβ
        have : (α + β) * b i = b i := by rw [hαβ, one_mul]
        nlinarith
      · rw [dcomb, hx.2 i hi, hy.2 i hi]
        have : α * OMA.S_mo_92082.bound k i + β * OMA.S_mo_92082.bound k i =
            (α + β) * OMA.S_mo_92082.bound k i := by ring
        rw [this, hαβ, one_mul]
    · refine ⟨fun x hx => hx.1, ?_⟩
      intro x1 hx1 x2 hx2 x hx hseg
      refine ⟨hx1, fun i hi => ?_⟩
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hseg
      have e := hx.2 i hi
      rw [dcomb] at e
      have h1 : dotProduct (a i) x1 ≤ b i := hx1 i
      have h2 : dotProduct (a i) x2 ≤ b i := hx2 i
      change α * dotProduct (a i) x1 + β * dotProduct (a i) x2 = b i at e
      by_contra hne
      have hlt : dotProduct (a i) x1 < b i := lt_of_le_of_ne h1 hne
      have := mul_lt_mul_of_pos_left hlt hα
      have := mul_le_mul_of_nonneg_left h2 hβ.le
      have : (α + β) * b i = b i := by rw [hαβ, one_mul]
      nlinarith
