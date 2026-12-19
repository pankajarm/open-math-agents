import OMAStatements.S_mo_489206
import Mathlib
-- Credit: @pankajarm

namespace OMA.X278w3B

open OMA.S_mo_489206

lemma frame_map_iff {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (p : Submodule R M) (π : M →ₗ[R] p) (hπ : ∀ x : p, π x = x) (d : ℕ)
    (W : Submodule R p) : Frame R d (W.map p.subtype) ↔ Frame R d W := by
  constructor
  · rintro ⟨u, q, hqu, hW⟩
    have hu : ∀ x, u x ∈ p := by
      intro x
      have : u x ∈ W.map p.subtype := (hW _).2 ⟨x, rfl⟩
      obtain ⟨z, _, hz⟩ := this
      rw [← hz]; exact z.2
    refine ⟨LinearMap.codRestrict p u hu, q ∘ₗ p.subtype, ?_, ?_⟩
    · intro x; simpa using hqu x
    · intro y
      have h1 := hW (y : M)
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := h1.1 ⟨y, hy, rfl⟩
        exact ⟨x, Subtype.ext (by simpa using hx)⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨z, hz, hz'⟩ := h1.2 ⟨x, rfl⟩
        have : z = LinearMap.codRestrict p u hu x := Subtype.ext (by simpa using hz')
        rw [← this]; exact hz
  · rintro ⟨u, q, hqu, hW⟩
    refine ⟨p.subtype ∘ₗ u, q ∘ₗ π, ?_, ?_⟩
    · intro x; simp [hπ, hqu]
    · intro y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := (hW z).1 hz
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨u x, (hW _).2 ⟨x, rfl⟩, rfl⟩

variable {n : ℕ} (R : Type) [CommRing R] (a : Fin n → ℕ)

noncomputable def blockProj (i : Node n) : V R a →ₗ[R] block R a i where
  toFun x := ⟨fun t => if i.l ≤ t ∧ t ≤ i.r then x t else 0, by
    intro t ht
    simp only [ht, if_false]⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    funext t
    by_cases h : i.l ≤ t ∧ t ≤ i.r <;> simp [h]

lemma blockProj_id (i : Node n) (x : block R a i) : blockProj R a i x = x := by
  apply Subtype.ext
  funext t
  show (if i.l ≤ t ∧ t ≤ i.r then (x : V R a) t else 0) = (x : V R a) t
  by_cases h : i.l ≤ t ∧ t ≤ i.r
  · simp [h]
  · simp only [h, if_false]; exact (x.2 t h).symm

lemma mem_ambient (U : Diagram R a) (i : Node n) (y : V R a) :
    y ∈ ambient R a U i ↔ ∃ h : y ∈ block R a i, (⟨y, h⟩ : block R a i) ∈ U i := by
  unfold ambient
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨h, hy⟩
    exact ⟨_, hy, rfl⟩

lemma part1 (U : Diagram R a) : QuiverGrass R a U ↔ ArrayLocus R a (ambient R a U) := by
  have hF : ∀ i, Frame R (size a i) (ambient R a U i) ↔ Frame R (size a i) (U i) :=
    fun i => frame_map_iff _ (blockProj R a i) (blockProj_id R a i) _ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (hF i).2 (h1 i), ?_, ?_, ?_⟩
    · intro i j hij y hy
      obtain ⟨hb, hy⟩ := (mem_ambient R a U i y).1 hy
      have := h2 i j hij _ hy
      exact (mem_ambient R a U j y).2 ⟨_, this⟩
    · intro i _ x hx t ht
      obtain ⟨hb, _⟩ := (mem_ambient R a U i x).1 hx
      exact hb t (fun h => absurd h.2 (not_le.2 ht))
    · intro i _ x hx t ht
      obtain ⟨hb, _⟩ := (mem_ambient R a U i x).1 hx
      exact hb t (fun h => absurd h.1 (not_le.2 ht))
  · rintro ⟨h1, h2, _, _⟩
    refine ⟨fun i => (hF i).1 (h1 i), ?_⟩
    intro i j hij x hx
    have hy : (x : V R a) ∈ ambient R a U i := (mem_ambient R a U i x).2 ⟨x.2, hx⟩
    obtain ⟨hb, hy'⟩ := (mem_ambient R a U j x).1 (h2 i j hij hy)
    exact hy'

lemma le_block (W : Node n → Submodule R (V R a)) (hW : ArrayLocus R a W) (i : Node n) :
    W i ≤ block R a i := by
  obtain ⟨_, h2, h3, h4⟩ := hW
  intro x hx t ht
  have hn : 0 < n := by have := i.l.2; omega
  by_cases hlt : t < i.l
  · let j : Node n := ⟨i.l, ⟨n - 1, by omega⟩, by
      have := i.lt; have := i.r.2
      rw [Fin.lt_def] at *; simp; omega⟩
    have hij : Arrow i j := ⟨le_refl _, by rw [Fin.le_def]; have := i.r.2; simp [j]; omega⟩
    exact h4 j (by simp [j]; omega) x (h2 i j hij hx) t hlt
  · have hrt : i.r < t := by
      by_contra hc
      exact ht ⟨not_lt.1 hlt, not_lt.1 hc⟩
    let j : Node n := ⟨⟨0, hn⟩, i.r, by
      have := i.lt; rw [Fin.lt_def] at *; simp; omega⟩
    have hij : Arrow i j := ⟨by rw [Fin.le_def]; simp [j], le_refl _⟩
    exact h3 j rfl x (h2 i j hij hx) t hrt

end OMA.X278w3B

open OMA.S_mo_489206 in
theorem OMA.solution : type_of% @OMA.S_mo_489206.main := by
  intro n R _ a
  refine ⟨OMA.X278w3B.part1 R a, ?_⟩
  intro W hW
  refine ⟨fun i => (W i).comap (block R a i).subtype, ?_, ?_⟩
  · have hamb : ambient R a (fun i => (W i).comap (block R a i).subtype) = W := by
      funext i
      ext y
      rw [OMA.X278w3B.mem_ambient]
      constructor
      · rintro ⟨_, hy⟩; exact hy
      · intro hy; exact ⟨OMA.X278w3B.le_block R a W hW i hy, hy⟩
    refine ⟨?_, hamb⟩
    rw [OMA.X278w3B.part1, hamb]; exact hW
  · rintro U ⟨_, hU⟩
    funext i
    ext y
    have := congrFun hU i
    rw [← this]
    simp only [Submodule.mem_comap, Submodule.subtype_apply]
    rw [OMA.X278w3B.mem_ambient]
    constructor
    · intro hy; exact ⟨y.2, hy⟩
    · rintro ⟨_, hy⟩; exact hy
