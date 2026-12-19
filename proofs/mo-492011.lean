import OMAStatements.S_mo_492011
import Mathlib

namespace OMA.W3012

/-- The square-zero extension of the integers by an uncountable power of the integers. -/
abbrev Rg : Type := TrivSqZeroExt ℤ (ℝ → ℤ)

/-- Functions that differ from `n` in at most `n` coordinates. -/
def A (n : ℕ) : Set (ℝ → ℤ) :=
  {x | ∀ G : Finset ℝ, G.card = n + 1 → ∃ a ∈ G, x a = n}

lemma A_eq (n : ℕ) : A n = ⋂ (G : Finset ℝ) (_ : G.card = n + 1),
    ⋃ a ∈ G, (fun x : ℝ → ℤ => x a) ⁻¹' {(n : ℤ)} := by
  ext x
  simp [A]

lemma A_closed (n : ℕ) : IsClosed (A n) := by
  rw [A_eq]
  refine isClosed_iInter fun G => isClosed_iInter fun _ => ?_
  exact isClosed_biUnion_finset fun a _ => isClosed_singleton.preimage (continuous_apply a)

/-- The test set. -/
def S : Set Rg := {r | r.snd ∈ ⋃ n, A n}

/-- The point outside the test set. -/
def z : Rg := TrivSqZeroExt.inr (fun _ => -1)

lemma not_mem_S : z ∉ S := by
  intro h
  simp only [S, Set.mem_iUnion] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨G, hG⟩ := Infinite.exists_subset_card_eq ℝ (n + 1)
  obtain ⟨a, _, ha⟩ := hn G hG
  have h' : (-1 : ℤ) = n := ha
  omega

lemma mem_closure_S : z ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [TrivSqZeroExt.nhds_def] at ht
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp ht
  rw [nhds_pi] at hv
  obtain ⟨I, w, hw, hIw⟩ := Filter.mem_pi'.mp hv
  refine ⟨TrivSqZeroExt.inr (fun a => if a ∈ I then -1 else (I.card : ℤ)), huv ⟨?_, ?_⟩, ?_⟩
  · change TrivSqZeroExt.fst (TrivSqZeroExt.inr _ : Rg) ∈ u
    have := mem_of_mem_nhds hu
    simpa [z] using this
  · apply hIw
    intro a ha
    have ha' : a ∈ I := ha
    change TrivSqZeroExt.snd (TrivSqZeroExt.inr _ : Rg) a ∈ w a
    have := mem_of_mem_nhds (hw a)
    simpa [z, ha'] using this
  · simp only [S, Set.mem_iUnion]
    refine ⟨I.card, ?_⟩
    intro G hG
    have hlt : I.card < G.card := by omega
    obtain ⟨a, haG, haI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, haG, by simp [haI]⟩

lemma compact_bound (K : Set Rg) (hK : IsCompact K) :
    ∃ f : ℝ → ℤ, ∀ r ∈ K, ∀ a, r.snd a ≤ f a := by
  have hb : ∀ a : ℝ, BddAbove ((fun r : Rg => r.snd a) '' K) := by
    intro a
    have hc : IsCompact ((fun r : Rg => r.snd a) '' K) :=
      hK.image ((continuous_apply a).comp TrivSqZeroExt.continuous_snd)
    exact (hc.finite_of_discrete).bddAbove
  choose f hf using hb
  exact ⟨f, fun r hr a => hf a ⟨r, hr, rfl⟩⟩

lemma exists_infinite_level (f : ℝ → ℤ) : ∃ m : ℕ, {a | f a ≤ m}.Infinite := by
  by_contra h
  push Not at h
  apply Cardinal.not_countable_real
  have : (Set.univ : Set ℝ) = ⋃ m : ℕ, {a | f a ≤ m} := by
    ext a
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨(f a).toNat, Int.self_le_toNat (f a)⟩
  rw [this]
  exact Set.countable_iUnion fun m => (h m).countable

lemma S_inter_closed (K : Set Rg) (hK : IsCompact K) : IsClosed (S ∩ K) := by
  obtain ⟨f, hf⟩ := compact_bound K hK
  obtain ⟨m, hm⟩ := exists_infinite_level f
  have heq : S ∩ K = {r : Rg | r.snd ∈ ⋃ n ∈ Finset.range (m + 1), A n} ∩ K := by
    ext r
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    constructor
    · rintro ⟨⟨n, hn⟩, hr⟩
      refine ⟨⟨n, ?_, hn⟩, hr⟩
      by_contra hnm
      push Not at hnm
      obtain ⟨G, hGsub, hGcard⟩ := hm.exists_subset_card_eq (n + 1)
      obtain ⟨a, haG, ha⟩ := hn G hGcard
      have h1 : f a ≤ m := hGsub haG
      have h2 := hf r hr a
      omega
    · rintro ⟨⟨n, _, hn⟩, hr⟩
      exact ⟨⟨n, hn⟩, hr⟩
  rw [heq]
  refine IsClosed.inter ?_ hK.isClosed
  have hc : IsClosed (⋃ n ∈ Finset.range (m + 1), A n) :=
    isClosed_biUnion_finset fun n _ => A_closed n
  exact hc.preimage TrivSqZeroExt.continuous_snd

lemma not_cg : ¬ CompactlyGeneratedSpace Rg := by
  intro h
  have hS : IsClosed S := CompactlyGeneratedSpace.isClosed fun K hK => S_inter_closed K hK
  exact not_mem_S (hS.closure_subset mem_closure_S)

/-- The open ideals cutting out finitely many coordinates. -/
def J (I : Finset ℝ) : Ideal Rg where
  carrier := {r | r.fst = 0 ∧ ∀ a ∈ I, r.snd a = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by simp [hx1, hy1], fun a ha => ?_⟩
    simp [hx2 a ha, hy2 a ha]
  zero_mem' := by
    refine ⟨rfl, fun a _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨?_, fun a ha => ?_⟩
    · change (c * x).fst = 0
      simp [hx1]
    · change (c * x).snd a = 0
      simp [hx1, hx2 a ha]

lemma J_open (I : Finset ℝ) : IsOpen (J I : Set Rg) := by
  have : (J I : Set Rg) = (fun r : Rg => r.fst) ⁻¹' {0} ∩
      ⋂ a ∈ I, (fun r : Rg => r.snd a) ⁻¹' {0} := by
    ext r
    simp [J]
  rw [this]
  refine IsOpen.inter ((isOpen_discrete _).preimage TrivSqZeroExt.continuous_fst) ?_
  exact isOpen_biInter_finset fun a _ =>
    (isOpen_discrete _).preimage ((continuous_apply a).comp TrivSqZeroExt.continuous_snd)

lemma J_sq (r s : Rg) (hr : r ∈ J ∅) (hs : s ∈ J ∅) : r * s = 0 := by
  obtain ⟨hr1, _⟩ := hr
  obtain ⟨hs1, _⟩ := hs
  ext
  · simp [hr1]
  · simp [hr1, hs1]

lemma admissible : OMA.S_mo_492011.Admissible Rg := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro U hU
    rw [TrivSqZeroExt.nhds_def] at hU
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp hU
    rw [nhds_pi] at hv
    obtain ⟨I, w, hw, hIw⟩ := Filter.mem_pi'.mp hv
    refine ⟨J I, J_open I, ?_⟩
    rintro r ⟨hr1, hr2⟩
    apply huv
    refine ⟨?_, ?_⟩
    · change TrivSqZeroExt.fst r ∈ u
      have : r.fst = 0 := hr1
      rw [this]
      exact mem_of_mem_nhds hu
    · apply hIw
      intro a ha
      have : r.snd a = 0 := hr2 a ha
      change r.snd a ∈ w a
      rw [this]
      exact mem_of_mem_nhds (hw a)
  · refine ⟨J ∅, J_open ∅, fun U hU => ⟨2, ?_⟩⟩
    have hle : J ∅ ^ 2 ≤ ⊥ := by
      rw [sq, Ideal.mul_le]
      intro r hr s hs
      rw [J_sq r s hr hs]
      exact Submodule.zero_mem _
    intro x hx
    have hx0 : x = 0 := by
      have := hle hx
      simpa using this
    rw [hx0]
    exact mem_of_mem_nhds hU

end OMA.W3012

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492011.main) := by
  intro h
  exact OMA.W3012.not_cg (h OMA.W3012.Rg OMA.W3012.admissible)
