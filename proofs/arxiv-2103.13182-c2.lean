import OMAStatements.S_arxiv_2103_13182_c2
import Mathlib

namespace SAPairsW17

open OMA.S_arxiv_2103_13182_c2 Filter Topology
open scoped RealInnerProductSpace

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A strictly exposing vector for each point. -/
lemma exposed {d : ℕ} (S : Finset (E d)) (hS : StrictlyConvexPosition S) (x : E d) (hx : x ∈ S) :
    ∃ u : E d, ∀ z ∈ S, z ≠ x → ⟪u, z⟫ < ⟪u, x⟫ := by
  have hfin : ((S : Set (E d)) \ {x}).Finite := S.finite_toSet.sdiff
  obtain ⟨f, c, hf, hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull ℝ) (hS x hx)
  refine ⟨(InnerProductSpace.toDual ℝ (E d)).symm f, fun z hz hzx => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  have : z ∈ convexHull ℝ ((S : Set (E d)) \ {x}) :=
    subset_convexHull ℝ _ ⟨hz, by simpa using hzx⟩
  exact (hf z this).trans hc

lemma antipode {d : ℕ} (S : Finset (E d)) (h2 : 2 ≤ S.card) (hS : StrictlyConvexPosition S)
    (x : E d) (hx : x ∈ S) : ∃ y ∈ S, StrictlyAntipodal S x y := by
  obtain ⟨u, hu⟩ := exposed S hS x hx
  -- F = minimisers of ⟪u,·⟫ on S
  have hne : S.Nonempty := ⟨x, hx⟩
  obtain ⟨m, hmS, hm⟩ := S.exists_min_image (fun z => ⟪u, z⟫) hne
  set F := S.filter (fun z => ⟪u, z⟫ = ⟪u, m⟫) with hF
  have hFne : F.Nonempty := ⟨m, by simp [hF, hmS]⟩
  obtain ⟨y, hyF, hy⟩ := F.exists_max_image (fun z => ‖z‖) hFne
  have hyS : y ∈ S := (Finset.mem_filter.1 hyF).1
  have hyu : ⟪u, y⟫ = ⟪u, m⟫ := (Finset.mem_filter.1 hyF).2
  -- y ≠ x
  obtain ⟨w, hwS, hwx⟩ : ∃ w ∈ S, w ≠ x := by
    by_contra hcon
    push Not at hcon
    have : S ⊆ {x} := fun z hz => by simp [hcon z hz]
    have := Finset.card_le_card this
    simp at this; omega
  have hxy : x ≠ y := by
    intro hxy
    have h1 := hu w hwS hwx
    have h2 := hm w hwS
    rw [← hxy] at hyu
    linarith
  -- y is the unique maximiser of ⟪y,·⟫ on F
  have hyuniq : ∀ z ∈ F, z ≠ y → ⟪y, z⟫ < ⟪y, y⟫ := by
    intro z hz hzy
    by_contra hcon
    push Not at hcon
    have hn := hy z hz
    have hsq : ‖z - y‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm, real_inner_self_eq_norm_sq] at *
      have : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith
    have : z - y = 0 := by
      have := sq_nonneg ‖z - y‖
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (z - y)])
    exact hzy (sub_eq_zero.1 this)
  -- perturb
  have key : ∀ z ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (z ≠ x → ⟪u - ε • y, z⟫ < ⟪u - ε • y, x⟫) ∧
      (z ≠ y → ⟪u - ε • y, y⟫ < ⟪u - ε • y, z⟫) := by
    intro z hz
    have e : ∀ ε : ℝ, ∀ a : E d, ⟪u - ε • y, a⟫ = ⟪u, a⟫ - ε * ⟪y, a⟫ := by
      intro ε a; rw [inner_sub_left, real_inner_smul_left]
    simp only [e]
    refine Filter.Eventually.and ?_ ?_
    · by_cases hzx : z = x
      · exact Filter.Eventually.of_forall (fun _ h => absurd hzx h)
      · have hlt := hu z hz hzx
        have ht : Tendsto (fun ε : ℝ => (⟪u, z⟫ - ε * ⟪y, z⟫) - (⟪u, x⟫ - ε * ⟪y, x⟫))
            (𝓝[>] 0) (𝓝 ((⟪u, z⟫ - 0 * ⟪y, z⟫) - (⟪u, x⟫ - 0 * ⟪y, x⟫))) := by
          apply Tendsto.mono_left _ nhdsWithin_le_nhds
          exact ((tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)).sub
            (tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)))
        have := ht.eventually_lt_const (by linarith : _ < (0 : ℝ))
        filter_upwards [this] with ε hε _
        linarith
    · by_cases hzy : z = y
      · exact Filter.Eventually.of_forall (fun _ h => absurd hzy h)
      · have hle : ⟪u, y⟫ ≤ ⟪u, z⟫ := hyu ▸ hm z hz
        rcases hle.lt_or_eq with hlt | heq
        · have ht : Tendsto (fun ε : ℝ => (⟪u, y⟫ - ε * ⟪y, y⟫) - (⟪u, z⟫ - ε * ⟪y, z⟫))
              (𝓝[>] 0) (𝓝 ((⟪u, y⟫ - 0 * ⟪y, y⟫) - (⟪u, z⟫ - 0 * ⟪y, z⟫))) := by
            apply Tendsto.mono_left _ nhdsWithin_le_nhds
            exact ((tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)).sub
              (tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)))
          have := ht.eventually_lt_const (by linarith : _ < (0 : ℝ))
          filter_upwards [this] with ε hε _
          linarith
        · have hzF : z ∈ F := Finset.mem_filter.2 ⟨hz, by rw [← heq, hyu]⟩
          have hl := hyuniq z hzF hzy
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _
          have := mul_lt_mul_of_pos_left hl hε
          linarith
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S,
      (z ≠ x → ⟪u - ε • y, z⟫ < ⟪u - ε • y, x⟫) ∧
      (z ≠ y → ⟪u - ε • y, y⟫ < ⟪u - ε • y, z⟫) :=
    (Finset.eventually_all S).2 key
  obtain ⟨ε, hε⟩ := hall.exists
  exact ⟨y, hyS, hxy, u - ε • y, hε⟩

end SAPairsW17

open SAPairsW17 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_13182_c2.main := by
  intro d S h2 hS
  have hA : ∀ x ∈ S, ∃ y ∈ S, OMA.S_arxiv_2103_13182_c2.StrictlyAntipodal S x y :=
    fun x hx => antipode S h2 hS x hx
  refine ⟨hA, ?_⟩
  classical
  choose! g hgS hg using hA
  let φ : EuclideanSpace ℝ (Fin d) → Sym2 (EuclideanSpace ℝ (Fin d)) := fun x => s(x, g x)
  have hmap : ∀ x ∈ S, φ x ∈ OMA.S_arxiv_2103_13182_c2.saPairs S := by
    intro x hx
    unfold OMA.S_arxiv_2103_13182_c2.saPairs
    rw [Finset.mem_filter, Finset.mk_mem_sym2_iff]
    exact ⟨⟨hx, hgS x hx⟩, x, g x, rfl, hg x hx⟩
  have h := Finset.card_le_mul_card_image S 2 (f := φ) (by
    intro b _
    induction b using Sym2.ind with
    | h a c =>
      have hsub : S.filter (fun x => φ x = s(a, c)) ⊆ {a, c} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have : x ∈ s(a, c) := by rw [← hx.2]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 this with h | h <;> simp [h]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two))
  have himg : S.image φ ⊆ OMA.S_arxiv_2103_13182_c2.saPairs S := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact hmap x hx
  have := Finset.card_le_card himg
  omega
