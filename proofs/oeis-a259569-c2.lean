import OMAStatements.S_oeis_a259569_c2
import Mathlib

/-!
Proof of oeis-a259569-c2.

The permutations of (0, 1, ..., 1, 2) are the vectors 1 + e_i - e_j with i different from j. A
linear function l takes the value l(1) + c_i - c_j there, so it is maximal exactly for i in the set
I where c is largest and j in the set J where c is smallest (`face_cases`, `hull_max`); conversely
every pair of disjoint nonempty sets I, J gives a face (`fc_isFace`), different pairs give
different faces (`fc_inj`), and the face has dimension |I| + |J| - 2 (`dim_fc`). Counting pairs
gives the closed form (`T_low`) and the binomial theorem the row identity.
-/

namespace OMA.P_oeis_a259569_c2
open OMA.S_oeis_a259569_c2

section geometry
open Finset

variable {n : ℕ}

/-- the vertex `1 + e_i - e_j` -/
def vert (i j : Fin (n + 1)) : Fin (n + 1) → ℝ := 1 + Pi.single i 1 - Pi.single j 1

lemma vert_apply (i j t : Fin (n + 1)) :
    vert i j t = 1 + (if t = i then 1 else 0) - (if t = j then 1 else 0) := by
  simp [vert, Pi.single_apply]

lemma verts_eq (hn : 1 ≤ n) : {v | ∃ σ : Equiv.Perm (Fin (n + 1)), v = base n ∘ σ} =
    {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = vert i j} := by
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have key : ∀ (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)), σ i = Fin.last n → σ j = 0 →
      base n ∘ σ = vert i j := by
    intro σ i j hi hj
    funext t
    rw [vert_apply, Function.comp_apply, base]
    have e1 : t = i ↔ σ t = Fin.last n := by rw [← hi, σ.injective.eq_iff]
    have e2 : t = j ↔ σ t = 0 := by rw [← hj, σ.injective.eq_iff]
    by_cases a1 : σ t = 0
    · have a2 : σ t ≠ Fin.last n := by rw [a1]; exact h0
      rw [if_pos a1, if_neg (fun h => a2 (e1.1 h)), if_pos (e2.2 a1)]
      norm_num
    · rw [if_neg a1, if_neg (fun h => a1 (e2.1 h))]
      by_cases a2 : σ t = Fin.last n
      · rw [if_pos a2, if_pos (e1.2 a2)]
        norm_num
      · rw [if_neg a2, if_neg (fun h => a2 (e1.1 h))]
        norm_num
  ext v
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm (Fin.last n), σ.symm 0, ?_, key σ _ _ (by simp) (by simp)⟩
    intro h
    exact h0 (σ.symm.injective h).symm
  · rintro ⟨i, j, hij, rfl⟩
    have hj' : Equiv.swap i (Fin.last n) j ≠ Fin.last n := by
      intro h
      apply hij
      apply (Equiv.swap i (Fin.last n)).injective
      rw [h, Equiv.swap_apply_left]
    refine ⟨(Equiv.swap i (Fin.last n)).trans (Equiv.swap (Equiv.swap i (Fin.last n) j) 0), ?_⟩
    refine (key _ i j ?_ ?_).symm
    · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj'.symm h0.symm]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- maximal points of a linear function on a convex hull -/
lemma hull_max {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) (l : E →ₗ[ℝ] ℝ) (v0 : E)
    (h0 : v0 ∈ V) (h : ∀ v ∈ V, l v ≤ l v0) :
    {x ∈ convexHull ℝ V | ∀ y ∈ convexHull ℝ V, l y ≤ l x} =
      convexHull ℝ {v ∈ V | l v = l v0} := by
  have hsub : convexHull ℝ V ⊆ {x | l x ≤ l v0 ∧ (l x = l v0 → x ∈ convexHull ℝ {v ∈ V | l v = l v0})} := by
    apply convexHull_min
    · intro v hv
      exact ⟨h v hv, fun e => subset_convexHull ℝ _ ⟨hv, e⟩⟩
    · rw [convex_iff_forall_pos]
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have e : l (a • x + b • y) = a * l x + b * l y := by simp
      have hle : a * l x + b * l y ≤ l v0 := by
        calc a * l x + b * l y ≤ a * l v0 + b * l v0 := by gcongr
          _ = l v0 := by rw [← add_mul, hab, one_mul]
      refine ⟨by rw [e]; exact hle, ?_⟩
      intro he
      rw [e] at he
      have s : a * (l v0 - l x) + b * (l v0 - l y) = 0 := by
        have : a * (l v0 - l x) + b * (l v0 - l y) = (a + b) * l v0 - (a * l x + b * l y) := by ring
        rw [this, hab, he]
        ring
      have p1 : 0 ≤ a * (l v0 - l x) := mul_nonneg ha.le (by linarith)
      have p2 : 0 ≤ b * (l v0 - l y) := mul_nonneg hb.le (by linarith)
      have q1 : a * (l v0 - l x) = 0 := by linarith
      have q2 : b * (l v0 - l y) = 0 := by linarith
      have r1 : l x = l v0 := by
        rcases mul_eq_zero.1 q1 with h | h <;> linarith
      have r2 : l y = l v0 := by
        rcases mul_eq_zero.1 q2 with h | h <;> linarith
      exact convex_convexHull ℝ _ (hx2 r1) (hy2 r2) ha.le hb.le hab
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hm⟩
    have h1 := hsub hx
    exact h1.2 (le_antisymm h1.1 (hm v0 (subset_convexHull ℝ _ h0)))
  · intro x hx
    have hxV : x ∈ convexHull ℝ V := convexHull_mono (fun v hv => hv.1) hx
    refine ⟨hxV, ?_⟩
    have hval : convexHull ℝ {v ∈ V | l v = l v0} ⊆ {x | l x = l v0} := by
      apply convexHull_min
      · intro v hv
        exact hv.2
      · intro x hx y hy a b _ _ hab
        show l (a • x + b • y) = l v0
        rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
    intro y hy
    rw [hval hx]
    exact (hsub hy).1

/-- the candidate faces -/
def fc (I J : Finset (Fin (n + 1))) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ {v | ∃ i ∈ I, ∃ j ∈ J, v = vert i j}

lemma l_vert (l : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) (i j : Fin (n + 1)) :
    l (vert i j) = l 1 + l (Pi.single i 1) - l (Pi.single j 1) := by
  rw [vert, map_sub, map_add]

lemma face_cases (hn : 1 ≤ n) (F : Set (Fin (n + 1) → ℝ)) (hF : IsFace n F) :
    F = Q n ∨ ∃ I J : Finset (Fin (n + 1)), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ F = fc I J := by
  obtain ⟨-, l, hl⟩ := hF
  set c : Fin (n + 1) → ℝ := fun i => l (Pi.single i 1) with hc
  obtain ⟨i0, hi0⟩ := Finite.exists_max c
  obtain ⟨j0, hj0⟩ := Finite.exists_min c
  by_cases hconst : c i0 = c j0
  · left
    have hall : ∀ x ∈ Q n, l x = l 1 := by
      rw [Q, verts_eq hn]
      have : convexHull ℝ {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = vert i j} ⊆ {x | l x = l 1} := by
        apply convexHull_min
        · rintro v ⟨i, j, -, rfl⟩
          show l (vert i j) = l 1
          rw [l_vert]
          have h1 := hi0 i
          have h2 := hj0 i
          have h3 := hi0 j
          have h4 := hj0 j
          simp only [hc] at h1 h2 h3 h4 hconst
          linarith
        · intro x hx y hy a b _ _ hab
          show l (a • x + b • y) = l 1
          rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
      exact fun x hx => this hx
    rw [hl]
    ext x
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, fun y hy => by rw [hall x h, hall y hy]⟩
  · right
    have hij : i0 ≠ j0 := fun h => hconst (by rw [h])
    refine ⟨univ.filter (fun i => c i = c i0), univ.filter (fun j => c j = c j0),
      ⟨i0, by simp⟩, ⟨j0, by simp⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hconst (h1.symm.trans h2)
    · rw [hl, Q, verts_eq hn, hull_max {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = vert i j} l (vert i0 j0) ⟨i0, j0, hij, rfl⟩, fc]
      · congr 1
        ext v
        constructor
        · rintro ⟨⟨i, j, -, rfl⟩, he⟩
          rw [l_vert, l_vert] at he
          have h1 := hi0 i
          have h2 := hj0 j
          refine ⟨i, ?_, j, ?_, rfl⟩
          · simp only [mem_filter, mem_univ, true_and]
            simp only [hc] at h1 h2 ⊢
            linarith
          · simp only [mem_filter, mem_univ, true_and]
            simp only [hc] at h1 h2 ⊢
            linarith
        · rintro ⟨i, hi, j, hj, rfl⟩
          simp only [mem_filter, mem_univ, true_and] at hi hj
          refine ⟨⟨i, j, ?_, rfl⟩, ?_⟩
          · rintro rfl
            exact hconst (hi.symm.trans hj)
          · rw [l_vert, l_vert]
            simp only [hc] at hi hj
            rw [hi, hj]
      · rintro v ⟨i, j, -, rfl⟩
        rw [l_vert, l_vert]
        have h1 := hi0 i
        have h2 := hj0 j
        simp only [hc] at h1 h2
        linarith

lemma fc_nonempty {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty) :
    (fc I J).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  exact ⟨vert i j, subset_convexHull ℝ _ ⟨i, hi, j, hj, rfl⟩⟩

lemma fc_isFace (hn : 1 ≤ n) {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) : IsFace n (fc I J) := by
  refine ⟨fc_nonempty hI hJ, ?_⟩
  obtain ⟨i0, hi0⟩ := hI
  obtain ⟨j0, hj0⟩ := hJ
  let l : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i ∈ I, LinearMap.proj i - ∑ j ∈ J, LinearMap.proj j
  have hls : ∀ t, l (Pi.single t 1) = (if t ∈ I then 1 else 0) - (if t ∈ J then 1 else 0) := by
    intro t
    simp [l, LinearMap.sub_apply, LinearMap.sum_apply, Pi.single_apply]
  have hIJ : ∀ t, t ∈ I → t ∉ J := fun t h1 h2 => Finset.disjoint_left.1 hd h1 h2
  have hne : i0 ≠ j0 := fun h => hIJ i0 hi0 (h ▸ hj0)
  have v0 : l (vert i0 j0) = l 1 + 2 := by
    rw [l_vert, hls, hls, if_pos hi0, if_neg (hIJ _ hi0), if_neg (fun h => hIJ _ h hj0), if_pos hj0]
    ring
  refine ⟨l, ?_⟩
  rw [Q, verts_eq hn, hull_max {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = vert i j} l (vert i0 j0) ⟨i0, j0, hne, rfl⟩, fc]
  · congr 1
    ext v
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩
      refine ⟨⟨i, j, fun h => hIJ i hi (h ▸ hj), rfl⟩, ?_⟩
      rw [v0, l_vert, hls, hls, if_pos hi, if_neg (hIJ _ hi), if_neg (fun h => hIJ _ h hj), if_pos hj]
      ring
    · rintro ⟨⟨i, j, -, rfl⟩, he⟩
      rw [v0, l_vert, hls, hls] at he
      refine ⟨i, ?_, j, ?_, rfl⟩
      · by_contra hi
        rw [if_neg hi] at he
        split_ifs at he <;> linarith
      · by_contra hj
        rw [if_neg hj] at he
        split_ifs at he <;> linarith
  · rintro v ⟨i, j, -, rfl⟩
    rw [v0, l_vert, hls, hls]
    split_ifs <;> linarith

lemma fc_mem_left {I J : Finset (Fin (n + 1))} (hJ : J.Nonempty) (hd : Disjoint I J)
    (i : Fin (n + 1)) : i ∈ I ↔ ∃ x ∈ fc I J, 1 < x i := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := hJ
    refine ⟨vert i j, subset_convexHull ℝ _ ⟨i, hi, j, hj, rfl⟩, ?_⟩
    have : i ≠ j := fun h => Finset.disjoint_left.1 hd hi (h ▸ hj)
    rw [vert_apply, if_pos rfl, if_neg this]
    norm_num
  · rintro ⟨x, hx, h1⟩
    by_contra hi
    have : fc I J ⊆ {x | x i ≤ 1} := by
      apply convexHull_min
      · rintro v ⟨i', hi', j, _, rfl⟩
        show vert i' j i ≤ 1
        rw [vert_apply, if_neg (fun h : i = i' => hi (h ▸ hi'))]
        split_ifs <;> norm_num
      · exact convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).isLinear 1
    exact absurd (this hx) (not_le.2 h1)

lemma fc_mem_right {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hd : Disjoint I J)
    (j : Fin (n + 1)) : j ∈ J ↔ ∃ x ∈ fc I J, x j < 1 := by
  constructor
  · intro hj
    obtain ⟨i, hi⟩ := hI
    refine ⟨vert i j, subset_convexHull ℝ _ ⟨i, hi, j, hj, rfl⟩, ?_⟩
    have : j ≠ i := fun h => Finset.disjoint_left.1 hd hi (h ▸ hj)
    rw [vert_apply, if_pos rfl, if_neg this]
    norm_num
  · rintro ⟨x, hx, h1⟩
    by_contra hj
    have : fc I J ⊆ {x | 1 ≤ x j} := by
      apply convexHull_min
      · rintro v ⟨i, _, j', hj', rfl⟩
        show 1 ≤ vert i j' j
        rw [vert_apply, if_neg (fun h => hj (h ▸ hj') : ¬ j = j')]
        split_ifs <;> norm_num
      · exact convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).isLinear 1
    exact absurd (this hx) (not_le.2 h1)

lemma fc_inj {I J I' J' : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) (hI' : I'.Nonempty) (hJ' : J'.Nonempty) (hd' : Disjoint I' J')
    (h : fc I J = fc I' J') : I = I' ∧ J = J' := by
  constructor
  · ext i
    rw [fc_mem_left hJ hd, fc_mem_left hJ' hd', h]
  · ext j
    rw [fc_mem_right hI hd, fc_mem_right hI' hd', h]

lemma vspan_hull (s : Set (Fin (n + 1) → ℝ)) :
    vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- the direction space of a face -/
def W (I J : Finset (Fin (n + 1))) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {x | (∀ t, t ∉ I → t ∉ J → x t = 0) ∧ ∑ i ∈ I, x i = 0 ∧ ∑ j ∈ J, x j = 0}
  add_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun t a b => ?_, ?_, ?_⟩
    · rw [Pi.add_apply, h1 t a b, g1 t a b, add_zero]
    · simp only [Pi.add_apply, sum_add_distrib, h2, g2, add_zero]
    · simp only [Pi.add_apply, sum_add_distrib, h3, g3, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    rintro a x ⟨h1, h2, h3⟩
    refine ⟨fun t p q => ?_, ?_, ?_⟩
    · rw [Pi.smul_apply, h1 t p q, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h2, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h3, mul_zero]

lemma mem_W {I J : Finset (Fin (n + 1))} {x : Fin (n + 1) → ℝ} :
    x ∈ W I J ↔ (∀ t, t ∉ I → t ∉ J → x t = 0) ∧ ∑ i ∈ I, x i = 0 ∧ ∑ j ∈ J, x j = 0 := Iff.rfl

lemma finrank_W {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) : Module.finrank ℝ (W I J) + 2 = I.card + J.card := by
  classical
  obtain ⟨i0, hi0⟩ := hI
  obtain ⟨j0, hj0⟩ := hJ
  have hIJ : ∀ t, t ∈ I → t ∉ J := fun t h1 h2 => Finset.disjoint_left.1 hd h1 h2
  let K := {t : Fin (n + 1) // t ∉ I ∪ J}
  let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ((K → ℝ) × ℝ × ℝ) :=
    LinearMap.prod (LinearMap.funLeft ℝ ℝ (fun t : K => t.1))
      (LinearMap.prod (∑ i ∈ I, LinearMap.proj i) (∑ j ∈ J, LinearMap.proj j))
  have hφ : ∀ x, φ x = ((fun t : K => x t.1), ∑ i ∈ I, x i, ∑ j ∈ J, x j) := by
    intro x
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (∑ i ∈ I, LinearMap.proj i : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) x = _
      rw [LinearMap.sum_apply]
      rfl
    · show (∑ j ∈ J, LinearMap.proj j : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ) x = _
      rw [LinearMap.sum_apply]
      rfl
  have hker : LinearMap.ker φ = W I J := by
    ext x
    rw [LinearMap.mem_ker, hφ, mem_W, Prod.mk_eq_zero, Prod.mk_eq_zero]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h t h1 h2
      exact congrFun h ⟨t, by simp [h1, h2]⟩
    · intro h
      funext t
      have := t.2
      simp only [mem_union, not_or] at this
      exact h t.1 this.1 this.2
  have hsurj : Function.Surjective φ := by
    rintro ⟨f, a, b⟩
    refine ⟨fun t => if h : t ∉ I ∪ J then f ⟨t, h⟩ else if t = i0 then a else if t = j0 then b else 0, ?_⟩
    rw [hφ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext t
      exact dif_pos t.2
    · show ∑ i ∈ I, _ = a
      rw [sum_eq_single i0]
      · rw [dif_neg (by simp [hi0]), if_pos rfl]
      · intro t ht hne
        rw [dif_neg (by simp [ht]), if_neg hne, if_neg]
        rintro rfl
        exact hIJ _ ht hj0
      · exact fun h => absurd hi0 h
    · show ∑ j ∈ J, _ = b
      rw [sum_eq_single j0]
      · rw [dif_neg (by simp [hj0]), if_neg, if_pos rfl]
        rintro rfl
        exact hIJ _ hi0 hj0
      · intro t ht hne
        rw [dif_neg (by simp [ht]), if_neg, if_neg hne]
        rintro rfl
        exact hIJ _ hi0 ht
      · exact fun h => absurd hj0 h
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h1
  have h2 : Fintype.card K = n + 1 - (I ∪ J).card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have h3 : (I ∪ J).card ≤ n + 1 := by
    have := card_le_univ (I ∪ J)
    rwa [Fintype.card_fin] at this
  rw [card_union_of_disjoint hd] at h2 h3
  omega

lemma sum_single_mem {x : Fin (n + 1) → ℝ} {I : Finset (Fin (n + 1))} (i0 : Fin (n + 1))
    (h : ∑ i ∈ I, x i = 0) (S : Submodule ℝ (Fin (n + 1) → ℝ))
    (hS : ∀ i ∈ I, (Pi.single i 1 - Pi.single i0 1 : Fin (n + 1) → ℝ) ∈ S) :
    ∑ i ∈ I, x i • (Pi.single i 1 : Fin (n + 1) → ℝ) ∈ S := by
  have e : ∑ i ∈ I, x i • (Pi.single i 1 : Fin (n + 1) → ℝ) =
      ∑ i ∈ I, x i • (Pi.single i 1 - Pi.single i0 1 : Fin (n + 1) → ℝ) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, h, zero_smul, sub_zero]
  rw [e]
  exact S.sum_mem (fun i hi => S.smul_mem _ (hS i hi))

lemma vspan_fc {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) : vectorSpan ℝ (fc I J) = W I J := by
  classical
  rw [fc, vspan_hull]
  have hIJ : ∀ t, t ∈ I → t ∉ J := fun t h1 h2 => Finset.disjoint_left.1 hd h1 h2
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, j, hj, rfl⟩, _, ⟨i', hi', j', hj', rfl⟩, rfl⟩
    show vert i j - vert i' j' ∈ W I J
    rw [mem_W]
    have ap : ∀ t, (vert i j - vert i' j') t = ((if t = i then 1 else 0) - (if t = i' then 1 else 0))
        - ((if t = j then 1 else 0) - (if t = j' then (1 : ℝ) else 0)) := by
      intro t
      rw [Pi.sub_apply, vert_apply, vert_apply]
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro t h1 h2
      rw [ap, if_neg (fun h : t = i => h1 (h ▸ hi)), if_neg (fun h : t = i' => h1 (h ▸ hi')),
        if_neg (fun h : t = j => h2 (h ▸ hj)), if_neg (fun h : t = j' => h2 (h ▸ hj'))]
      ring
    · simp only [ap, sum_sub_distrib, sum_ite_eq', if_pos hi, if_pos hi',
        if_neg (fun h => hIJ _ h hj : j ∉ I), if_neg (fun h => hIJ _ h hj' : j' ∉ I)]
      ring
    · simp only [ap, sum_sub_distrib, sum_ite_eq', if_pos hj, if_pos hj',
        if_neg (hIJ _ hi), if_neg (hIJ _ hi')]
      ring
  · intro x hx
    rw [mem_W] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨i0, hi0⟩ := hI
    obtain ⟨j0, hj0⟩ := hJ
    have dec : x = ∑ i ∈ I, x i • (Pi.single i 1 : Fin (n + 1) → ℝ) +
        ∑ j ∈ J, x j • (Pi.single j 1 : Fin (n + 1) → ℝ) := by
      rw [← sum_union hd]
      funext t
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq]
      by_cases ht : t ∈ I ∪ J
      · rw [if_pos ht]
      · rw [if_neg ht]
        simp only [mem_union, not_or] at ht
        exact h1 t ht.1 ht.2
    rw [dec]
    apply Submodule.add_mem
    · apply sum_single_mem i0 h2
      intro i hi
      have := vsub_mem_vectorSpan ℝ (s := {v | ∃ i ∈ I, ∃ j ∈ J, v = vert i j})
        ⟨i, hi, j0, hj0, rfl⟩ ⟨i0, hi0, j0, hj0, rfl⟩
      convert this using 1
      simp only [vert, vsub_eq_sub]
      abel
    · apply sum_single_mem j0 h3
      intro j hj
      have := vsub_mem_vectorSpan ℝ (s := {v | ∃ i ∈ I, ∃ j ∈ J, v = vert i j})
        ⟨i0, hi0, j0, hj0, rfl⟩ ⟨i0, hi0, j, hj, rfl⟩
      convert this using 1
      simp only [vert, vsub_eq_sub]
      abel

lemma dim_fc {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) : dim (fc I J) + 2 = I.card + J.card := by
  rw [dim, vspan_fc hI hJ hd, finrank_W hI hJ hd]

lemma dim_Q (hn : 1 ≤ n) : dim (Q n) = n := by
  classical
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hψ : ∀ x, ψ x = ∑ i, x i := by
    intro x
    simp [ψ, LinearMap.sum_apply]
  have hsurj : Function.Surjective ψ := by
    intro a
    refine ⟨Pi.single 0 a, ?_⟩
    rw [hψ]
    simp
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have hv : vectorSpan ℝ (Q n) = LinearMap.ker ψ := by
    rw [Q, verts_eq hn, vspan_hull]
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, j, -, rfl⟩, _, ⟨i', j', -, rfl⟩, rfl⟩
      show ψ (vert i j - vert i' j') = 0
      have : ∀ i j : Fin (n + 1), ψ (vert i j) = ψ 1 := by
        intro i j
        rw [l_vert, hψ (Pi.single i 1), hψ (Pi.single j 1)]
        simp
      rw [map_sub, this, this, sub_self]
    · intro x hx
      rw [LinearMap.mem_ker, hψ] at hx
      have dec : x = ∑ i, x i • (Pi.single i 1 : Fin (n + 1) → ℝ) := by
        funext t
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      rw [dec]
      apply sum_single_mem 0 hx
      intro i _
      by_cases hi : i = 0
      · rw [hi, sub_self]
        exact Submodule.zero_mem _
      · have := vsub_mem_vectorSpan ℝ (s := {v | ∃ i j : Fin (n + 1), i ≠ j ∧ v = vert i j})
          ⟨i, 0, hi, rfl⟩ ⟨0, i, fun h => hi h.symm, rfl⟩
        have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) this
        convert h2 using 1
        simp only [vert, vsub_eq_sub]
        module
  rw [dim, hv]
  omega

end geometry

section counting
open Finset

/-- pairs of disjoint nonempty sets with k + 2 elements together -/
def Pk (n k : ℕ) : Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
  univ.filter (fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1.card + p.2.card = k + 2)

lemma card_Pk (n k : ℕ) : (Pk n k).card = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) := by
  have e : (Pk n k).card = ((powersetCard (k + 2) (univ : Finset (Fin (n + 1)))).sigma
      (fun U => U.ssubsets.erase ∅)).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_
    · rintro ⟨I, J⟩ h
      simp only [Pk, mem_filter, mem_univ, true_and] at h
      obtain ⟨hI, hJ, hd, hc⟩ := h
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_erase, mem_ssubsets]
      refine ⟨by rw [card_union_of_disjoint hd, hc], hI.ne_empty, ?_⟩
      rw [Finset.ssubset_iff_of_subset subset_union_left]
      obtain ⟨j, hj⟩ := hJ
      exact ⟨j, mem_union_right _ hj, fun h => Finset.disjoint_left.1 hd h hj⟩
    · rintro ⟨I, J⟩ h ⟨I', J'⟩ h' heq
      simp only [Pk, mem_filter, mem_univ, true_and] at h h'
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      obtain ⟨e1, rfl⟩ := heq
      have : J = J' := by
        rw [← union_sdiff_cancel_left h.2.2.1, e1, union_sdiff_cancel_left h'.2.2.1]
      rw [this]
    · rintro ⟨U, I⟩ h
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_erase, mem_ssubsets] at h
      obtain ⟨hU, hI, hs⟩ := h
      refine ⟨(I, U \ I), ?_, ?_⟩
      · simp only [Pk, mem_filter, mem_univ, true_and]
        refine ⟨Finset.nonempty_iff_ne_empty.2 hI, sdiff_nonempty.2 hs.2, disjoint_sdiff, ?_⟩
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hs.1, hU]
      · simp only [union_sdiff_of_subset hs.1]
  rw [e, card_sigma, sum_congr rfl (g := fun _ => 2 ^ (k + 2) - 2), sum_const, card_powersetCard,
    card_univ, Fintype.card_fin, smul_eq_mul]
  intro U hU
  rw [mem_powersetCard] at hU
  have hne : U.Nonempty := card_pos.1 (by omega)
  rw [card_erase_of_mem (empty_mem_ssubsets hne), ssubsets, card_erase_of_mem (mem_powerset_self U),
    card_powerset, hU.2]
  omega

variable {n : ℕ}

lemma isFace_Q : IsFace n (Q n) :=
  ⟨⟨base n, subset_convexHull ℝ _ ⟨1, rfl⟩⟩, 0, by ext x; simp⟩

lemma faces_low (hn : 1 ≤ n) (k : ℕ) (hk : k < n) :
    {F | IsFace n F ∧ dim F = k} =
    (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) => fc p.1 p.2) ''
      (Pk n k : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) := by
  ext F
  simp only [Set.mem_image, mem_coe, Pk, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨hF, hd⟩
    rcases face_cases hn F hF with rfl | ⟨I, J, hI, hJ, hIJ, rfl⟩
    · rw [dim_Q hn] at hd
      omega
    · have := dim_fc hI hJ hIJ
      exact ⟨I, J, ⟨hI, hJ, hIJ, by omega⟩, rfl⟩
  · rintro ⟨I, J, ⟨hI, hJ, hIJ, hc⟩, rfl⟩
    have := dim_fc hI hJ hIJ
    exact ⟨fc_isFace hn hI hJ hIJ, by omega⟩

lemma fc_injOn (k : ℕ) : Set.InjOn (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) => fc p.1 p.2)
    (Pk n k : Set _) := by
  rintro ⟨I, J⟩ h ⟨I', J'⟩ h' heq
  simp only [Pk, mem_coe, mem_filter, mem_univ, true_and] at h h'
  obtain ⟨e1, e2⟩ := fc_inj h.1 h.2.1 h.2.2.1 h'.1 h'.2.1 h'.2.2.1 heq
  rw [e1, e2]

lemma T_low (hn : 1 ≤ n) (k : ℕ) (hk : k < n) :
    T n k = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) := by
  rw [T, faces_low hn k hk, Set.InjOn.ncard_image (fc_injOn k), Set.ncard_coe_finset, card_Pk]

lemma dim_fc_lt {I J : Finset (Fin (n + 1))} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hd : Disjoint I J) : dim (fc I J) < n := by
  have h1 := dim_fc hI hJ hd
  have h2 := card_le_univ (I ∪ J)
  rw [Fintype.card_fin, card_union_of_disjoint hd] at h2
  omega

lemma faces_top (hn : 1 ≤ n) : {F | IsFace n F ∧ dim F = n} = {Q n} := by
  ext F
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hF, hd⟩
    rcases face_cases hn F hF with h | ⟨I, J, hI, hJ, hIJ, rfl⟩
    · exact h
    · have := dim_fc_lt hI hJ hIJ
      omega
  · rintro rfl
    exact ⟨isFace_Q, dim_Q hn⟩

lemma faces_finite (hn : 1 ≤ n) : {F | IsFace n F}.Finite := by
  have h : {F | IsFace n F} ⊆ insert (Q n) (Set.range
      (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) => fc p.1 p.2)) := by
    intro F hF
    rcases face_cases hn F hF with h | ⟨I, J, -, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(I, J), h.symm⟩
  exact ((Set.finite_range _).insert _).subset h

lemma dim_le (hn : 1 ≤ n) (F : Set (Fin (n + 1) → ℝ)) (hF : IsFace n F) : dim F ≤ n := by
  rcases face_cases hn F hF with rfl | ⟨I, J, hI, hJ, hIJ, rfl⟩
  · exact (dim_Q hn).le
  · exact (dim_fc_lt hI hJ hIJ).le

end counting

section identity
open Finset Polynomial

lemma row_identity (n : ℕ) :
    ∑ k ∈ range n, C ((((n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) : ℕ)) : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  have h1 : (X + 1 : ℤ[X]) ^ (n + 1) =
      ∑ m ∈ range (n + 2), X ^ (n + 1 - m) * ((n + 1).choose m : ℤ[X]) := by
    rw [add_comm, add_pow]
    exact sum_congr rfl (fun m _ => by rw [one_pow, one_mul])
  have h2 : (X + 2 : ℤ[X]) ^ (n + 1) =
      ∑ m ∈ range (n + 2), 2 ^ m * X ^ (n + 1 - m) * ((n + 1).choose m : ℤ[X]) := by
    rw [add_comm, add_pow]
  rw [h1, h2, sum_range_succ', sum_range_succ', sum_range_succ' _ (n + 1), sum_range_succ' _ n]
  have h3 : ∑ k ∈ range n, C ((((n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) : ℕ)) : ℤ) * X ^ (n - k - 1) =
      ∑ k ∈ range n, 2 ^ (k + 1 + 1) * X ^ (n + 1 - (k + 1 + 1)) * ((n + 1).choose (k + 1 + 1) : ℤ[X]) -
      2 * ∑ k ∈ range n, X ^ (n + 1 - (k + 1 + 1)) * ((n + 1).choose (k + 1 + 1) : ℤ[X]) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    have e : n + 1 - (k + 1 + 1) = n - k - 1 := by omega
    have p : 2 ≤ 2 ^ (k + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, Nat.cast_mul, Nat.cast_sub p]
    simp only [map_mul, map_sub, map_natCast, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat]
    ring
  rw [h3]
  simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, pow_zero, pow_one]
  ring

end identity

open Polynomial in
theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    dim (Q n) = n ∧
    {F | IsFace n F}.Finite ∧
    (∀ F, IsFace n F → dim F ≤ n) ∧
    T n n = 1 ∧
    (∀ k, k < n → T n k = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2)) ∧
    ∑ k ∈ Finset.range n, C (T n k : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  intro n hn
  refine ⟨dim_Q hn, faces_finite hn, dim_le hn, ?_, T_low hn, ?_⟩
  · rw [T, faces_top hn, Set.ncard_singleton]
  · rw [← row_identity n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [T_low hn k (Finset.mem_range.1 hk)]

end OMA.P_oeis_a259569_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a259569_c2.main := OMA.P_oeis_a259569_c2.main_proof
