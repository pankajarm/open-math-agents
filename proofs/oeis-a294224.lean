import OMAStatements.S_oeis_a294224
import Mathlib

namespace OMA.W230

open OMA.S_oeis_a294224

theorem spokes_card (f : Face) (z : ℕ) (hz : z ∉ f) : (spokes f z).card = f.card := by
  unfold spokes
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have : x ∈ ({z, y} : Finset ℕ) := by
    have h : x ∈ ({z, x} : Finset ℕ) := by simp
    simpa [hxy] using h
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h
  · exact absurd (h ▸ hx) hz
  · exact h

theorem move_card {K L : Mesh} (h : Move K L) :
    (K.edges.card + 6 = 3 * K.vertices.card ↔ L.edges.card + 6 = 3 * L.vertices.card) := by
  cases h with
  | split f z hf h3 hv hz fresh =>
    have hzf : z ∉ f := fun h => hz (hv h)
    have h1 : (splitFace K f z).vertices.card = K.vertices.card + 1 := by
      simp [splitFace, Finset.card_insert_of_notMem hz]
    have h2 : (splitFace K f z).edges.card = K.edges.card + 3 := by
      simp only [splitFace]
      rw [Finset.card_union_of_disjoint fresh, spokes_card f z hzf, h3]
    rw [h1, h2]; omega
  | flip d e hd he hs ht disj adjacent =>
    have h2 : (flipEdge K d e).edges.card = K.edges.card := by
      simp only [flipEdge]
      rw [Finset.card_insert_of_notMem (by simp [he]), Finset.card_erase_of_mem hd]
      have := Finset.card_pos.mpr ⟨d, hd⟩
      omega
    simp only [flipEdge] at h2 ⊢
    rw [h2]

theorem sphere_card {K : Mesh} (h : Sphere K) : K.edges.card + 6 = 3 * K.vertices.card := by
  induction h with
  | tetra v hv =>
    simp [tetrahedron, Finset.card_powersetCard, hv]; decide
  | forward h step ih => exact (move_card step).1 ih
  | backward h step valid ih => exact (move_card step).2 ih

theorem construct (m : ℕ) (hm : 4 ≤ m) : ∃ K : Mesh, Sphere K ∧ K.vertices = Finset.range m ∧
    ({0, 1, m - 1} : Finset ℕ) ∈ K.faces ∧ ∀ e ∈ K.edges, e.card = 2 ∧ e ⊆ Finset.range m := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨tetrahedron (Finset.range 4), Sphere.tetra _ (by simp), rfl, ?_, ?_⟩
    · simp only [tetrahedron, Finset.mem_powersetCard]
      refine ⟨?_, by decide⟩
      intro x hx; simp at hx; simp; omega
    · intro e he
      simp only [tetrahedron, Finset.mem_powersetCard] at he
      exact ⟨he.2, he.1⟩
  | succ m hm ih =>
    obtain ⟨K, hK, hv, hf, he⟩ := ih
    have hz : m ∉ K.vertices := by simp [hv]
    have h3 : ({0, 1, m - 1} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    have hsub : ({0, 1, m - 1} : Finset ℕ) ⊆ K.vertices := by
      intro x hx; simp at hx; rw [hv]; simp; omega
    have fresh : Disjoint K.edges (spokes {0, 1, m - 1} m) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [spokes, Finset.mem_image] at he2
      obtain ⟨x, _, rfl⟩ := he2
      have := (he _ he1).2 (by simp : m ∈ ({m, x} : Finset ℕ))
      simp at this
    refine ⟨_, Sphere.forward hK (Move.split K _ m hf h3 hsub hz fresh), ?_, ?_, ?_⟩
    · simp [splitFace, hv, Finset.range_add_one]
    · simp only [splitFace, Finset.mem_union, cone, Finset.mem_image]
      right
      refine ⟨{0, 1}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx; simp at hx; simp; omega
        · rw [Finset.card_pair (by decide)]
      · ext x; simp; omega
    · intro e he'
      simp only [splitFace, Finset.mem_union] at he'
      rcases he' with h | h
      · obtain ⟨h1, h2⟩ := he e h
        exact ⟨h1, fun y hy => by have := h2 hy; simp only [Finset.mem_range] at this ⊢; omega⟩
      · simp only [spokes, Finset.mem_image] at h
        obtain ⟨x, hx, rfl⟩ := h
        have hxm : x < m := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
        refine ⟨Finset.card_pair (by omega), ?_⟩
        intro y hy; simp at hy; simp; omega

theorem arith (n : ℕ) (hn : 3 < n) :
    n.choose 2 - (3 * n - 6) = (n - 4) * ((n - 4) + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.choose_two_right]
  have h2 : (m * (m + 1)) % 2 = 0 := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
  have h3 : (m + 4) * (m + 4 - 1) = m * (m + 1) + 6 * m + 12 := by
    rw [show m + 4 - 1 = m + 3 by omega]; ring
  rw [h3, show m + 4 - 4 = m by omega]
  omega

theorem aux : ∀ n : ℕ, 3<n →
    IsGreatest {len : ℕ | ∃ g ⊆ (Finset.range n).powersetCard 2,
      ∃ k, IsLeast (deletionCounts (Finset.range n) g) k ∧ len=k+1}
      (1+(n-4)*((n-4)+1)/2) := by
  intro n hn
  obtain ⟨K, hK, hv, -, he⟩ := construct n (by omega)
  have hc := sphere_card hK
  rw [hv, Finset.card_range] at hc
  have hKP : K.edges ⊆ (Finset.range n).powersetCard 2 := by
    intro e h; rw [Finset.mem_powersetCard]; exact ⟨(he e h).2, (he e h).1⟩
  have hP : ((Finset.range n).powersetCard 2).card = n.choose 2 := by simp
  have hKc : K.edges.card = 3 * n - 6 := by omega
  -- every planar edge set has at most 3n-6 edges
  have hplan : ∀ e, planar (Finset.range n) e → e.card ≤ 3 * n - 6 := by
    rintro e ⟨L, hL, hLv, hLe⟩
    have := sphere_card hL
    rw [hLv, Finset.card_range] at this
    have := Finset.card_le_card hLe
    omega
  -- every graph has a deletion set of size at most the bound
  have hub : ∀ g ⊆ (Finset.range n).powersetCard 2, (g \ (g ∩ K.edges)).card ≤ n.choose 2 - (3 * n - 6) := by
    intro g hg
    have : g \ (g ∩ K.edges) ⊆ (Finset.range n).powersetCard 2 \ K.edges := by
      intro x hx; simp only [Finset.mem_sdiff, Finset.mem_inter, not_and] at hx ⊢
      exact ⟨hg hx.1, fun h => hx.2 hx.1 h⟩
    have h1 := Finset.card_le_card this
    rw [Finset.card_sdiff_of_subset hKP, hP, hKc] at h1
    exact h1
  have hplanK : ∀ g, planar (Finset.range n) (g ∩ K.edges) :=
    fun g => ⟨K, hK, hv, Finset.inter_subset_right⟩
  rw [← arith n hn]
  constructor
  · refine ⟨(Finset.range n).powersetCard 2, subset_rfl, n.choose 2 - (3 * n - 6), ⟨?_, ?_⟩, by omega⟩
    · refine ⟨K.edges, hKP, ⟨K, hK, hv, subset_rfl⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hKP, hP, hKc]
    · rintro s ⟨e, he1, he2, rfl⟩
      rw [Finset.card_sdiff_of_subset he1, hP]
      have := hplan e he2
      omega
  · rintro len ⟨g, hg, k, hk, rfl⟩
    have := hk.2 ⟨g ∩ K.edges, Finset.inter_subset_left, hplanK g, rfl⟩
    have := hub g hg
    omega

end OMA.W230

theorem OMA.solution : type_of% @OMA.S_oeis_a294224.main := OMA.W230.aux
