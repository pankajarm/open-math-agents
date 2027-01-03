import OMAStatements.S_oeis_a346370_c2

/-!
Proof of OMA.S_oeis_a346370_c2.main.
Credit: @pankajarm (corrected edition oeis-a346370-c2).
Conjunct (i) (Kurkov's identity `a n = A008733 (n - 1) + A093907 n`) is adapted from the
shortest proof of oeis-a346370 on upstream main by @V16-git (PR 270956), extending earlier
proofs by @yhay81 (PR 51128; parent statement PR 51123) and @colorcatalyst (PR 62666).
Review status on upstream main: oeis-a346370 has no entry in content/open_review.json and no
entry in content/community_review.json.

Proof of conjunct (ii) (Question 1: at most `n + 2` different part-count tuples for the
TRINTUM `n x 1 x 1` cuboid puzzle):
For any valid assembly `assign : CuboidFace n → Part × Orient`:
1. Every dihedral orientation preserves the sets of corner cells and non-corner edge cells on
   `Fin 5 × Fin 5`, so every oriented piece `p` contributes `cornerWeight p` corner cells
   (`A, H, Fish ↦ 0`, `Rooster ↦ 2`, `Tower ↦ 4`) and `edgeWeight p` edge cells
   (`A ↦ 5`, `H, Fish ↦ 6`, `Rooster ↦ 6`, `Tower ↦ 7`).
2. `faceVoxel n f r c` is a vertex voxel iff `(r, c)` is a corner cell, and an edge voxel iff
   `(r, c)` is a non-corner edge cell. By unique coverage in `IsValidAssembly`, the occupied
   corner slots across all `4n + 2` faces biject onto the `4n + 4` vertex voxels, and the
   occupied edge slots biject onto the `24n + 12` edge voxels.
3. This yields `x + y + z + w = 4n + 2`, `2z + 4w = 4n + 4`, and
   `5x + 6y + 6z + 7w = 24n + 12`, which force `x = w`, `y = 2n`, `z = 2(n + 1 - w)`, and
   `w <= n + 1`. Thus `RealizablePartSets n` is contained in a set of size at most `n + 2`.
-/

namespace OMA.P_oeis_a346370_c2

open OMA.S_oeis_a346370_c2

/-- Corner cells of the 5 x 5 plate. -/
def IsCorner (p : Fin 5 × Fin 5) : Prop :=
  (p.1.val = 0 ∨ p.1.val = 4) ∧ (p.2.val = 0 ∨ p.2.val = 4)

/-- Non-corner boundary cells of the 5 x 5 plate. -/
def IsEdgeCell (p : Fin 5 × Fin 5) : Prop :=
  ((p.1.val = 0 ∨ p.1.val = 4) ∧ 1 ≤ p.2.val ∧ p.2.val ≤ 3) ∨
  ((p.2.val = 0 ∨ p.2.val = 4) ∧ 1 ≤ p.1.val ∧ p.1.val ≤ 3)

instance (p : Fin 5 × Fin 5) : Decidable (IsCorner p) := by unfold IsCorner; infer_instance
instance (p : Fin 5 × Fin 5) : Decidable (IsEdgeCell p) := by unfold IsEdgeCell; infer_instance

/-- Number of corner cells occupied by each TRINTUM piece. -/
def cornerWeight : Part → ℕ
  | .A => 0
  | .H => 0
  | .Fish => 0
  | .Rooster => 2
  | .Tower => 4

/-- Number of non-corner edge cells occupied by each TRINTUM piece. -/
def edgeWeight : Part → ℕ
  | .A => 5
  | .H => 6
  | .Fish => 6
  | .Rooster => 6
  | .Tower => 7

lemma corner_count_oriented (p : Part) (rot : Fin 4) (flip : Bool) :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun q => IsCorner q ∧ orientedGrid p ⟨rot, flip⟩ q.1 q.2 = true)).card = cornerWeight p := by
  cases p <;> fin_cases rot <;> cases flip <;> decide

lemma edge_count_oriented (p : Part) (rot : Fin 4) (flip : Bool) :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun q => IsEdgeCell q ∧ orientedGrid p ⟨rot, flip⟩ q.1 q.2 = true)).card = edgeWeight p := by
  cases p <;> fin_cases rot <;> cases flip <;> decide

lemma faceVoxel_inj {n : ℕ} (f : CuboidFace n) (p1 p2 : Fin 5 × Fin 5)
    (h : faceVoxel n f p1.1 p1.2 = faceVoxel n f p2.1 p2.2) : p1 = p2 := by
  cases f with
  | leftEnd =>
    simp only [faceVoxel, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  | rightEnd =>
    simp only [faceVoxel, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2
  | side i s =>
    fin_cases s <;>
      (simp only [faceVoxel, Prod.mk.injEq, Fin.ext_iff] at h;
       exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

lemma faceVoxel_isVertex_iff {n : ℕ} (f : CuboidFace n) (p : Fin 5 × Fin 5) :
    IsVertexVoxel n (faceVoxel n f p.1 p.2) ↔ IsCorner p := by
  cases f with
  | leftEnd =>
    simp [faceVoxel, IsVertexVoxel, IsCorner]
  | rightEnd =>
    simp [faceVoxel, IsVertexVoxel, IsCorner]
  | side i s =>
    have h4 : 4 ∣ (4 * i.val + p.1.val) ↔ p.1.val = 0 ∨ p.1.val = 4 := by
      have hp := p.1.isLt
      constructor
      · rintro ⟨k, hk⟩; omega
      · rintro (h | h)
        · exact ⟨i.val, by omega⟩
        · exact ⟨i.val + 1, by omega⟩
    fin_cases s <;> simp [faceVoxel, IsVertexVoxel, IsCorner, h4]

lemma faceVoxel_isEdge_iff {n : ℕ} (f : CuboidFace n) (p : Fin 5 × Fin 5) :
    IsEdgeVoxel n (faceVoxel n f p.1 p.2) ↔ IsEdgeCell p := by
  cases f with
  | leftEnd =>
    simp [faceVoxel, IsEdgeVoxel, IsEdgeCell]
  | rightEnd =>
    simp [faceVoxel, IsEdgeVoxel, IsEdgeCell]
  | side i s =>
    have h4 : 4 ∣ (4 * i.val + p.1.val) ↔ p.1.val = 0 ∨ p.1.val = 4 := by
      have hp := p.1.isLt
      constructor
      · rintro ⟨k, hk⟩; omega
      · rintro (h | h)
        · exact ⟨i.val, by omega⟩
        · exact ⟨i.val + 1, by omega⟩
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    fin_cases s <;>
      (simp [faceVoxel, IsEdgeVoxel, IsEdgeCell, h4]; omega)

instance (n : ℕ) (v : Fin (4 * n + 1) × Fin 5 × Fin 5) : Decidable (IsVertexVoxel n v) := by
  unfold IsVertexVoxel; infer_instance

instance (n : ℕ) (v : Fin (4 * n + 1) × Fin 5 × Fin 5) : Decidable (IsEdgeVoxel n v) := by
  unfold IsEdgeVoxel; infer_instance

lemma card_vertexVoxels (n : ℕ) :
    ((Finset.univ : Finset (Fin (4 * n + 1) × Fin 5 × Fin 5)).filter (IsVertexVoxel n)).card =
      4 * n + 4 := by
  classical
  let idx : Fin (n + 1) × Bool × Bool → Fin (4 * n + 1) × Fin 5 × Fin 5 :=
    fun ⟨k, by_, bz⟩ =>
      (⟨4 * k.val, by have := k.isLt; omega⟩,
       if by_ then ⟨4, by omega⟩ else ⟨0, by omega⟩,
       if bz then ⟨4, by omega⟩ else ⟨0, by omega⟩)
  have hcard : ((Finset.univ : Finset (Fin (n + 1) × Bool × Bool)).card) = 4 * n + 4 := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [← hcard]
  symm
  refine Finset.card_bij (fun a _ => idx a) ?_ ?_ ?_
  · rintro ⟨k, by_, bz⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx, IsVertexVoxel]
    refine ⟨⟨k.val, rfl⟩, ?_, ?_⟩
    · cases by_ <;> simp
    · cases bz <;> simp
  · rintro ⟨k1, b1, c1⟩ _ ⟨k2, b2, c2⟩ _ heq
    simp only [idx, Prod.mk.injEq, Fin.ext_iff] at heq
    have hk : k1 = k2 := Fin.ext (by omega)
    have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
    have hc : c1 = c2 := by cases c1 <;> cases c2 <;> simp_all
    subst hk hb hc; rfl
  · rintro ⟨x, y, z⟩ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsVertexVoxel] at hv
    obtain ⟨⟨k, hk⟩, hy, hz⟩ := hv
    have hk_lt : k < n + 1 := by have := x.isLt; omega
    refine ⟨(⟨k, hk_lt⟩, decide (y.val = 4), decide (z.val = 4)), Finset.mem_univ _, ?_⟩
    simp only [idx, Prod.mk.injEq, Fin.ext_iff]
    refine ⟨by omega, ?_, ?_⟩
    · rcases hy with hy | hy <;> simp [hy]
    · rcases hz with hz | hz <;> simp [hz]

lemma card_edgeVoxels (n : ℕ) :
    ((Finset.univ : Finset (Fin (4 * n + 1) × Fin 5 × Fin 5)).filter (IsEdgeVoxel n)).card =
      24 * n + 12 := by
  classical
  let idx :
      ((Fin (n + 1) × Bool × Fin 3) ⊕ (Fin (n + 1) × Bool × Fin 3)) ⊕
      (Fin n × Fin 3 × Bool × Bool) → Fin (4 * n + 1) × Fin 5 × Fin 5
    | Sum.inl (Sum.inl (k, b, t)) =>
        (⟨4 * k.val, by have := k.isLt; omega⟩,
         if b then ⟨4, by omega⟩ else ⟨0, by omega⟩,
         ⟨t.val + 1, by have := t.isLt; omega⟩)
    | Sum.inl (Sum.inr (k, b, t)) =>
        (⟨4 * k.val, by have := k.isLt; omega⟩,
         ⟨t.val + 1, by have := t.isLt; omega⟩,
         if b then ⟨4, by omega⟩ else ⟨0, by omega⟩)
    | Sum.inr (i, t, by_, bz) =>
        (⟨4 * i.val + t.val + 1, by have := i.isLt; have := t.isLt; omega⟩,
         if by_ then ⟨4, by omega⟩ else ⟨0, by omega⟩,
         if bz then ⟨4, by omega⟩ else ⟨0, by omega⟩)
  have hcard :
      (Finset.univ : Finset
        (((Fin (n + 1) × Bool × Fin 3) ⊕ (Fin (n + 1) × Bool × Fin 3)) ⊕
         (Fin n × Fin 3 × Bool × Bool))).card = 24 * n + 12 := by
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  rw [← hcard]
  symm
  refine Finset.card_bij (fun a _ => idx a) ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsEdgeVoxel]
    rcases a with (⟨k, b, t⟩ | ⟨k, b, t⟩) | ⟨i, t, by_, bz⟩
    · left
      refine ⟨⟨k.val, rfl⟩, Or.inl ⟨?_, by simp [idx], by have := t.isLt; dsimp [idx]; omega⟩⟩
      cases b <;> simp [idx]
    · left
      refine ⟨⟨k.val, rfl⟩, Or.inr ⟨?_, by simp [idx], by have := t.isLt; dsimp [idx]; omega⟩⟩
      cases b <;> simp [idx]
    · right
      have hn4 : ¬ 4 ∣ (4 * i.val + t.val + 1) := by
        rintro ⟨q, hq⟩; have := t.isLt; omega
      refine ⟨hn4, ?_, ?_⟩
      · cases by_ <;> simp [idx]
      · cases bz <;> simp [idx]
  · intro a1 _ a2 _ heq
    rcases a1 with (⟨k1, b1, t1⟩ | ⟨k1, b1, t1⟩) | ⟨i1, t1, y1, z1⟩ <;>
    rcases a2 with (⟨k2, b2, t2⟩ | ⟨k2, b2, t2⟩) | ⟨i2, t2, y2, z2⟩ <;>
    simp only [idx, Prod.mk.injEq, Fin.ext_iff] at heq
    · have hk : k1 = k2 := Fin.ext (by omega)
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
      have ht : t1 = t2 := Fin.ext (by omega)
      subst hk hb ht; rfl
    · exfalso; have := t2.isLt; cases b1 with | false => simp at heq | true => simp at heq; omega
    · exfalso; have := t2.isLt; omega
    · exfalso; have := t1.isLt; cases b2 with | false => simp at heq | true => simp at heq; omega
    · have hk : k1 = k2 := Fin.ext (by omega)
      have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
      have ht : t1 = t2 := Fin.ext (by omega)
      subst hk hb ht; rfl
    · exfalso; have := t2.isLt; omega
    · exfalso; have := t1.isLt; omega
    · exfalso; have := t1.isLt; omega
    · have hi : i1 = i2 := Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
      have ht : t1 = t2 := Fin.ext (by have := t1.isLt; have := t2.isLt; omega)
      have hy : y1 = y2 := by cases y1 <;> cases y2 <;> simp_all
      have hz : z1 = z2 := by cases z1 <;> cases z2 <;> simp_all
      subst hi ht hy hz; rfl
  · rintro ⟨x, y, z⟩ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsEdgeVoxel] at hv
    rcases hv with ⟨⟨k, hk⟩, ⟨hy, hz1, hz3⟩ | ⟨hz, hy1, hy3⟩⟩ | ⟨hn4, hy, hz⟩
    · have hk_lt : k < n + 1 := by have := x.isLt; omega
      refine ⟨Sum.inl (Sum.inl (⟨k, hk_lt⟩, decide (y.val = 4), ⟨z.val - 1, by omega⟩)),
        Finset.mem_univ _, ?_⟩
      simp only [idx, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨by omega, ?_, by omega⟩
      rcases hy with hy | hy <;> simp [hy]
    · have hk_lt : k < n + 1 := by have := x.isLt; omega
      refine ⟨Sum.inl (Sum.inr (⟨k, hk_lt⟩, decide (z.val = 4), ⟨y.val - 1, by omega⟩)),
        Finset.mem_univ _, ?_⟩
      simp only [idx, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨by omega, by omega, ?_⟩
      rcases hz with hz | hz <;> simp [hz]
    · have hx_lt := x.isLt
      have hmod : x.val % 4 ≠ 0 := fun h => hn4 (Nat.dvd_of_mod_eq_zero h)
      have hi_lt : x.val / 4 < n := by omega
      have ht_lt : x.val % 4 - 1 < 3 := by omega
      refine ⟨Sum.inr (⟨x.val / 4, hi_lt⟩, ⟨x.val % 4 - 1, ht_lt⟩,
        decide (y.val = 4), decide (z.val = 4)), Finset.mem_univ _, ?_⟩
      simp only [idx, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨by omega, ?_, ?_⟩
      · rcases hy with hy | hy <;> simp [hy]
      · rcases hz with hz | hz <;> simp [hz]

lemma assembly_corner_sum {n : ℕ} (assign : CuboidFace n → Part × Orient)
    (h : IsValidAssembly n assign) :
    ∑ f : CuboidFace n, cornerWeight (assign f).1 = 4 * n + 4 := by
  classical
  have hsum :
      ∑ f : CuboidFace n, cornerWeight (assign f).1 =
        ((Finset.univ : Finset (CuboidFace n × (Fin 5 × Fin 5))).filter
          (fun fp => IsCorner fp.2 ∧ orientedGrid (assign fp.1).1 (assign fp.1).2 fp.2.1 fp.2.2 = true)).card := by
    have h1 : ∀ f : CuboidFace n, cornerWeight (assign f).1 =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
          (fun q => IsCorner q ∧ orientedGrid (assign f).1 (assign f).2 q.1 q.2 = true)).card := by
      intro f
      rcases assign f with ⟨p, ⟨rot, flip⟩⟩
      exact (corner_count_oriented p rot flip).symm
    simp_rw [h1]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
    · rintro ⟨f, q⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
      exact hx
    · rintro ⟨f1, q1⟩ _ ⟨f2, q2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨f, q⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨f, q⟩, by simp [hx], rfl⟩
  rw [hsum, ← card_vertexVoxels n]
  refine Finset.card_bij (fun fp _ => faceVoxel n fp.1 fp.2.1 fp.2.2) ?_ ?_ ?_
  · rintro ⟨f, q⟩ hfp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfp ⊢
    exact (faceVoxel_isVertex_iff f q).mpr hfp.1
  · rintro ⟨f1, q1⟩ h1 ⟨f2, q2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hv : IsVertexVoxel n (faceVoxel n f1 q1.1 q1.2) := (faceVoxel_isVertex_iff f1 q1).mpr h1.1
    obtain ⟨f0, -, huniq⟩ := h (faceVoxel n f1 q1.1 q1.2) (Or.inl hv)
    have hf1 : f1 = f0 := huniq f1 ⟨q1.1, q1.2, rfl, h1.2⟩
    have hf2 : f2 = f0 := huniq f2 ⟨q2.1, q2.2, heq.symm, h2.2⟩
    have hff : f1 = f2 := hf1.trans hf2.symm
    subst hff
    exact Prod.ext rfl (faceVoxel_inj f1 q1 q2 heq)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨f, ⟨r, c, hrc, hgrid⟩, -⟩ := h v (Or.inl hv)
    refine ⟨(f, (r, c)), ?_, hrc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(faceVoxel_isVertex_iff f (r, c)).mp (by rwa [hrc]), hgrid⟩

lemma assembly_edge_sum {n : ℕ} (assign : CuboidFace n → Part × Orient)
    (h : IsValidAssembly n assign) :
    ∑ f : CuboidFace n, edgeWeight (assign f).1 = 24 * n + 12 := by
  classical
  have hsum :
      ∑ f : CuboidFace n, edgeWeight (assign f).1 =
        ((Finset.univ : Finset (CuboidFace n × (Fin 5 × Fin 5))).filter
          (fun fp => IsEdgeCell fp.2 ∧ orientedGrid (assign fp.1).1 (assign fp.1).2 fp.2.1 fp.2.2 = true)).card := by
    have h1 : ∀ f : CuboidFace n, edgeWeight (assign f).1 =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
          (fun q => IsEdgeCell q ∧ orientedGrid (assign f).1 (assign f).2 q.1 q.2 = true)).card := by
      intro f
      rcases assign f with ⟨p, ⟨rot, flip⟩⟩
      exact (edge_count_oriented p rot flip).symm
    simp_rw [h1]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
    · rintro ⟨f, q⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
      exact hx
    · rintro ⟨f1, q1⟩ _ ⟨f2, q2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨f, q⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨f, q⟩, by simp [hx], rfl⟩
  rw [hsum, ← card_edgeVoxels n]
  refine Finset.card_bij (fun fp _ => faceVoxel n fp.1 fp.2.1 fp.2.2) ?_ ?_ ?_
  · rintro ⟨f, q⟩ hfp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfp ⊢
    exact (faceVoxel_isEdge_iff f q).mpr hfp.1
  · rintro ⟨f1, q1⟩ h1 ⟨f2, q2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hv : IsEdgeVoxel n (faceVoxel n f1 q1.1 q1.2) := (faceVoxel_isEdge_iff f1 q1).mpr h1.1
    obtain ⟨f0, -, huniq⟩ := h (faceVoxel n f1 q1.1 q1.2) (Or.inr (Or.inl hv))
    have hf1 : f1 = f0 := huniq f1 ⟨q1.1, q1.2, rfl, h1.2⟩
    have hf2 : f2 = f0 := huniq f2 ⟨q2.1, q2.2, heq.symm, h2.2⟩
    have hff : f1 = f2 := hf1.trans hf2.symm
    subst hff
    exact Prod.ext rfl (faceVoxel_inj f1 q1 q2 heq)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨f, ⟨r, c, hrc, hgrid⟩, -⟩ := h v (Or.inr (Or.inl hv))
    refine ⟨(f, (r, c)), ?_, hrc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(faceVoxel_isEdge_iff f (r, c)).mp (by rwa [hrc]), hgrid⟩

lemma card_cuboidFace (n : ℕ) : Fintype.card (CuboidFace n) = 4 * n + 2 := by
  have heq : Fintype.card (CuboidFace n) = Fintype.card (Unit ⊕ Unit ⊕ (Fin n × Fin 4)) := by
    refine Fintype.card_congr
      { toFun := fun
          | .leftEnd => Sum.inl ()
          | .rightEnd => Sum.inr (Sum.inl ())
          | .side i s => Sum.inr (Sum.inr (i, s))
        invFun := fun
          | Sum.inl () => .leftEnd
          | Sum.inr (Sum.inl ()) => .rightEnd
          | Sum.inr (Sum.inr (i, s)) => .side i s
        left_inv := by rintro (_ | _ | ⟨i, s⟩) <;> rfl
        right_inv := by rintro (⟨⟩ | ⟨⟩ | ⟨i, s⟩) <;> rfl }
  rw [heq]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

lemma sum_weight_eq {n : ℕ} (assign : CuboidFace n → Part × Orient) (wt : Part → ℕ)
    (hHF : wt .H = wt .Fish) :
    ∑ f : CuboidFace n, wt (assign f).1 =
      wt .A * (partCounts assign).1 +
      wt .H * (partCounts assign).2.1 +
      wt .Rooster * (partCounts assign).2.2.1 +
      wt .Tower * (partCounts assign).2.2.2 := by
  classical
  have hpart : ∀ f : CuboidFace n,
      wt (assign f).1 =
        (if (assign f).1 = .A then wt .A else 0) +
        (if (assign f).1 = .H ∨ (assign f).1 = .Fish then wt .H else 0) +
        (if (assign f).1 = .Rooster then wt .Rooster else 0) +
        (if (assign f).1 = .Tower then wt .Tower else 0) := by
    intro f
    cases (assign f).1 <;> simp [hHF]
  simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul]
  unfold partCounts
  ring

lemma assembly_partCounts_char {n : ℕ} (assign : CuboidFace n → Part × Orient)
    (h : IsValidAssembly n assign) :
    let t := partCounts assign
    t.1 = t.2.2.2 ∧ t.2.1 = 2 * n ∧ t.2.2.1 = 2 * (n + 1 - t.2.2.2) ∧ t.2.2.2 ≤ n + 1 := by
  have htot : (partCounts assign).1 + (partCounts assign).2.1 +
      (partCounts assign).2.2.1 + (partCounts assign).2.2.2 = 4 * n + 2 := by
    have h1 := sum_weight_eq assign (fun _ => 1) rfl
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_mul,
      card_cuboidFace] at h1
    omega
  have hc := assembly_corner_sum assign h
  rw [sum_weight_eq assign cornerWeight rfl] at hc
  simp only [cornerWeight, zero_mul, zero_add] at hc
  have he := assembly_edge_sum assign h
  rw [sum_weight_eq assign edgeWeight rfl] at he
  simp only [edgeWeight] at he
  dsimp only
  omega

lemma realizable_bound (n : ℕ) :
    ∃ T : Finset (ℕ × ℕ × ℕ × ℕ),
      (∀ t ∈ RealizablePartSets n, t ∈ T) ∧ T.card ≤ n + 2 := by
  refine ⟨(Finset.range (n + 2)).image (fun w => (w, 2 * n, 2 * (n + 1 - w), w)), ?_, ?_⟩
  · rintro ⟨x, y, z, w⟩ ⟨assign, hvalid, hcnt⟩
    have hchar := assembly_partCounts_char assign hvalid
    rw [hcnt] at hchar
    dsimp only at hchar
    obtain ⟨hx, hy, hz, hw⟩ := hchar
    exact Finset.mem_image.mpr ⟨w, Finset.mem_range.mpr (by omega), by simp [hx, hy, hz]⟩
  · exact (Finset.card_image_le).trans (by rw [Finset.card_range])

end OMA.P_oeis_a346370_c2

open OMA.S_oeis_a346370_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a346370_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [A008733, ← (eq_mul_inv_iff_mul_eq (φ₁ := mk fun k => (a (k + 1) - A093907 (k + 1) : ℚ)) (by simp)).2]
    simp [hn]
    ext k
    ring_nf
    obtain _ | _ | _ | _ | _ | _ | _ | k := k <;> simp [coeff_mul_X_pow', coeff_X, a, A093907] <;> norm_num
    obtain ⟨t, rfl | rfl | rfl | rfl⟩ : ∃ t, k = 4 * t ∨ k = 4 * t + 1 ∨ k = 4 * t + 2 ∨ k = 4 * t + 3 :=
      ⟨k / 4, by omega⟩ <;>
    ring_nf <;>
    push_cast [show ∀ m, (m + t * 4) / 2 = m / 2 + t * 2 by omega,
      show ∀ m, (m + t * 2) ^ 2 / 4 = m ^ 2 / 4 + t * (t + m) by
        intro m; rw [← Nat.add_mul_div_left _ _ four_pos]; ring_nf] <;>
    ring
  · intro n _
    exact OMA.P_oeis_a346370_c2.realizable_bound n
