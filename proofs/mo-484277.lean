import OMAStatements.S_mo_484277
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_484277

namespace X91W8b

noncomputable def lenP : List Point → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => dist a b + lenP (b :: t)

lemma lenP_nonneg : ∀ l : List Point, 0 ≤ lenP l
  | [] => le_refl _
  | [_] => le_refl _
  | a :: b :: t => by
    simp only [lenP]; have := lenP_nonneg (b :: t); positivity

lemma lenP_erase : ∀ (X : List Point) (y : Point) (Y : List Point),
    lenP (X ++ Y) ≤ lenP (X ++ y :: Y)
  | [], y, [] => by simp [lenP]
  | [], y, z :: Y => by
    simp only [List.nil_append, lenP]; linarith [dist_nonneg (x := y) (y := z)]
  | [a], y, [] => by simp [lenP]
  | [a], y, z :: Y => by
    simp only [List.cons_append, List.nil_append, lenP]
    linarith [dist_triangle a y z]
  | a :: b :: X, y, Y => by
    simp only [List.cons_append, lenP]
    have := lenP_erase (b :: X) y Y
    simp only [List.cons_append] at this
    linarith

lemma lenP_dup : ∀ (C : List Point) (x : Point) (E : List Point),
    lenP (C ++ x :: x :: E) = lenP (C ++ x :: E)
  | [], x, E => by simp [lenP]
  | [a], x, E => by simp [lenP]
  | a :: b :: C, x, E => by
    simp only [List.cons_append, lenP]
    have := lenP_dup (b :: C) x E
    simp only [List.cons_append] at this
    rw [this]

lemma path_eq : ∀ (n : ℕ) (f : Fin (n + 1) → Point),
    ∑ i : Fin n, dist (f i.castSucc) (f i.succ) = lenP (List.ofFn f)
  | 0, f => by simp [lenP]
  | n + 1, f => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ]
    have := path_eq n (fun i => f i.succ)
    rw [List.ofFn_succ] at this
    simp only [lenP, ← this]
    congr 1

end X91W8b
namespace X91W8b

lemma perm_of_list {N : ℕ} (l : List (Fin N)) (hn : l.Nodup) (hl : l.length = N) :
    ∃ τ : Equiv.Perm (Fin N), List.ofFn τ = l := by
  set f : Fin N → Fin N := fun i => l.get (Fin.cast hl.symm i)
  have hf : Function.Injective f := by
    intro a b h
    have := (List.nodup_iff_injective_get.mp hn) h
    exact Fin.cast_injective _ this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  apply List.ext_get (by simp [hl])
  intro k h1 h2
  simp [f]

lemma pathLength_eq {n : ℕ} (p : Fin (n + 1) → Point) (σ : Equiv.Perm (Fin (n + 1))) :
    pathLength p σ = lenP ((List.ofFn σ).map p) := by
  rw [List.map_ofFn]; exact path_eq n (p ∘ σ)

lemma surgery {n : ℕ} (p : Fin (n + 1) → Point) (i j : Fin (n + 1)) (hij : i ≠ j)
    (he : p i = p j) (w : Point) :
    shortestLength p ≤ shortestLength (Function.update p j w) := by
  set q := Function.update p j w
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pathLength q)
  unfold shortestLength
  rw [hσ]
  set l := List.ofFn σ
  have hnd : l.Nodup := List.nodup_ofFn.mpr σ.injective
  have hmem : ∀ k, k ∈ l := fun k => List.mem_ofFn.mpr ⟨σ.symm k, by simp⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (hmem j)
  have hnd' : (j :: (A ++ B)).Nodup := List.nodup_middle.mp (hAB ▸ hnd)
  have hjn : j ∉ A ++ B := (List.nodup_cons.mp hnd').1
  have hi : i ∈ A ++ B := by
    have := hmem i
    rw [hAB] at this
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h | h
    · exact Or.inl h
    · exact absurd h hij
    · exact Or.inr h
  obtain ⟨C, E, hCE⟩ := List.append_of_mem hi
  set l' := C ++ i :: j :: E
  have hperm : l'.Perm l := by
    rw [hAB]
    refine ((List.Perm.append_left C (List.Perm.swap j i E)).trans List.perm_middle).trans ?_
    rw [← hCE]
    exact List.perm_middle.symm
  obtain ⟨τ, hτ⟩ := perm_of_list l' (hperm.nodup_iff.mpr hnd) (by rw [hperm.length_eq]; simp [l])
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ τ)) ?_
  rw [pathLength_eq, pathLength_eq, hτ]
  have e1 : lenP (l'.map p) = lenP ((A ++ B).map q) := by
    have hq : (A ++ B).map q = (A ++ B).map p := by
      apply List.map_congr_left
      intro k hk
      have : k ≠ j := fun h => hjn (h ▸ hk)
      simp [q, Function.update_of_ne this]
    rw [hq, hCE]
    simp only [l', List.map_append, List.map_cons, ← he]
    exact lenP_dup _ _ _
  rw [e1, show List.ofFn ⇑σ = l from rfl, hAB]
  simp only [List.map_append, List.map_cons]
  exact lenP_erase _ _ _

end X91W8b
namespace X91W8b

lemma disk_infinite : (disk).Infinite :=
  infinite_of_mem_nhds (0 : Point) (Metric.closedBall_mem_nhds 0 one_pos)

lemma exists_inj (n : ℕ) : ∀ m : ℕ, ∀ p : Fin (n + 1) → Point,
    n + 1 - (Finset.univ.image p).card = m → (∀ i, p i ∈ disk) →
    ∃ q : Fin (n + 1) → Point, Function.Injective q ∧ (∀ i, q i ∈ disk) ∧
      shortestLength p ≤ shortestLength q := by
  intro m
  induction m with
  | zero =>
    intro p hm hp
    refine ⟨p, ?_, hp, le_refl _⟩
    have hc : (Finset.univ.image p).card = n + 1 := by
      have := Finset.card_image_le (s := Finset.univ) (f := p)
      simp at this; omega
    have hc' : (Finset.univ.image p).card = (Finset.univ : Finset (Fin (n + 1))).card := by
      simpa using hc
    have := Finset.card_image_iff.mp hc'
    exact fun a b h => this (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) h
  | succ m ih =>
    intro p hm hp
    have hni : ¬ Function.Injective p := by
      intro hinj
      rw [Finset.card_image_of_injective _ hinj] at hm
      simp at hm
    obtain ⟨i, j, he, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hni fun a b hab => h a b hab
    obtain ⟨w, hw, hwn⟩ := disk_infinite.exists_notMem_finset (Finset.univ.image p)
    set q := Function.update p j w
    have himg : Finset.univ.image q = insert w (Finset.univ.image p) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k = j
        · subst hk; left; simp [q]
        · right; exact ⟨k, by simp [q, Function.update_of_ne hk]⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨j, by simp [q]⟩
        · by_cases hk : k = j
          · subst hk; exact ⟨i, by simp [q, Function.update_of_ne hij, he]⟩
          · exact ⟨k, by simp [q, Function.update_of_ne hk]⟩
    have hcard : (Finset.univ.image q).card = (Finset.univ.image p).card + 1 := by
      rw [himg, Finset.card_insert_of_notMem hwn]
    have hq : ∀ k, q k ∈ disk := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [q, hw]
      · simp [q, Function.update_of_ne hk, hp k]
    obtain ⟨r, hr1, hr2, hr3⟩ := ih q (by omega) hq
    exact ⟨r, hr1, hr2, (surgery p i j hij he w).trans hr3⟩

end X91W8b
namespace X91W8b

lemma coord_le_dist (x y : Point) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  have := Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)
  simpa [Real.dist_eq, sq_abs] using this

lemma dist_le_coords (x y : Point) : dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.dist_eq, sq_abs]
  have h1 := abs_nonneg (x 0 - y 0)
  have h2 := abs_nonneg (x 1 - y 1)
  nlinarith [sq_abs (x 0 - y 0), sq_abs (x 1 - y 1)]

lemma coord_le_one (x : Point) (hx : x ∈ disk) (i : Fin 2) : |x i| ≤ 1 := by
  have := coord_le_dist x 0 i
  simp only [disk, Metric.mem_closedBall] at hx
  simpa using this.trans hx

lemma tele : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0
  | 0, f => by simp
  | n + 1, f => by
    have h := tele n (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc] at h ⊢
    rw [h]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

end X91W8b
namespace X91W8b

lemma step_bound (s : ℝ) (hs : 0 < s) (ya yb xa xb : ℝ) (sa sb : ℤ)
    (ha1 : (sa : ℝ) ≤ (ya + 1) * s / 2) (ha2 : (ya + 1) * s / 2 < sa + 1)
    (hb1 : (sb : ℝ) ≤ (yb + 1) * s / 2) (hb2 : (yb + 1) * s / 2 < sb + 1)
    (hxa : |xa| ≤ 1) (hxb : |xb| ≤ 1)
    (hk : sa < sb ∨ sa = sb ∧ xa ≤ xb) :
    |xa - xb| + |ya - yb| ≤ ((4 * sb + xb) + 2 / s * sb) - ((4 * sa + xa) + 2 / s * sa) + 2 / s := by
  have hle : (sa : ℝ) ≤ sb := by
    rcases hk with h | h
    · exact_mod_cast h.le
    · rw [h.1]
  have hy : |ya - yb| ≤ 2 / s * ((sb : ℝ) - sa + 1) := by
    rw [abs_le]
    have e : 2 / s * ((sb : ℝ) - sa + 1) * (s / 2) = (sb : ℝ) - sa + 1 := by field_simp
    constructor
    · by_contra hc
      push Not at hc
      have : 2 / s * ((sb : ℝ) - sa + 1) * (s / 2) < (yb - ya) * (s / 2) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      rw [e] at this; nlinarith
    · by_contra hc
      push Not at hc
      have : 2 / s * ((sb : ℝ) - sa + 1) * (s / 2) < (ya - yb) * (s / 2) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      rw [e] at this; nlinarith
  have hx : |xa - xb| ≤ 4 * ((sb : ℝ) - sa) + (xb - xa) := by
    rcases hk with h | h
    · have h1 : (sa : ℝ) + 1 ≤ sb := by exact_mod_cast h
      rw [abs_le] at hxa hxb ⊢
      constructor <;> linarith [hxa.1, hxa.2, hxb.1, hxb.2]
    · rw [h.1, abs_of_nonpos (by linarith [h.2])]; ring_nf; linarith
  have : 2 / s * ((sb : ℝ) - sa + 1) = 2 / s * sb - 2 / s * sa + 2 / s := by ring
  linarith

end X91W8b
namespace X91W8b

lemma upper (n : ℕ) (p : Fin (n + 1) → Point) (hp : ∀ i, p i ∈ disk) :
    shortestLength p ≤ 14 * Real.sqrt (n + 1) := by
  set r := Real.sqrt ((n : ℝ) + 1)
  have hr1 : 1 ≤ r := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hrr : r * r = n + 1 := Real.mul_self_sqrt (by positivity)
  set s : ℕ := ⌈r⌉₊
  have hs1 : r ≤ s := Nat.le_ceil r
  have hs2 : (s : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs0 : (0 : ℝ) < s := by linarith
  set st : Fin (n + 1) → ℤ := fun k => ⌊(p k 1 + 1) * s / 2⌋
  set key : Fin (n + 1) → ℤ ×ₗ ℝ := fun k => toLex (st k, p k 0)
  set σ := Tuple.sort key
  have mono := Tuple.monotone_sort key
  have hst1 : ∀ k, (st k : ℝ) ≤ (p k 1 + 1) * s / 2 := fun k => Int.floor_le _
  have hst2 : ∀ k, (p k 1 + 1) * s / 2 < st k + 1 := fun k => Int.lt_floor_add_one _
  have hy : ∀ k, |p k 1| ≤ 1 := fun k => coord_le_one _ (hp k) 1
  have hxk : ∀ k, |p k 0| ≤ 1 := fun k => coord_le_one _ (hp k) 0
  have hst0 : ∀ k, (0 : ℝ) ≤ st k := by
    intro k
    have : (0 : ℝ) ≤ (p k 1 + 1) * s / 2 := by
      have := (abs_le.mp (hy k)).1; have : 0 ≤ p k 1 + 1 := by linarith
      positivity
    exact_mod_cast Int.floor_nonneg.mpr this
  have hsts : ∀ k, (st k : ℝ) ≤ s := by
    intro k
    have := (abs_le.mp (hy k)).2
    have : (p k 1 + 1) * s / 2 ≤ s := by nlinarith
    linarith [hst1 k]
  set F : Fin (n + 1) → ℝ := fun k => (4 * st k + p k 0) + 2 / s * st k
  have hF1 : ∀ k, F k ≤ 4 * s + 3 := by
    intro k
    have := (abs_le.mp (hxk k)).2
    have h2 : 2 / (s : ℝ) * st k ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; linarith [hsts k]
    simp only [F]; linarith [hsts k]
  have hF0 : ∀ k, -1 ≤ F k := by
    intro k
    have := (abs_le.mp (hxk k)).1
    have h2 : 0 ≤ 2 / (s : ℝ) * st k := by have := hst0 k; positivity
    simp only [F]; linarith [hst0 k]
  have hstep : ∀ i : Fin n, dist (p (σ i.castSucc)) (p (σ i.succ)) ≤
      F (σ i.succ) - F (σ i.castSucc) + 2 / s := by
    intro i
    have hk := mono (Fin.castSucc_lt_succ (i := i)).le
    simp only [Function.comp, key, Prod.Lex.toLex_le_toLex] at hk
    exact (dist_le_coords _ _).trans (step_bound s hs0 _ _ _ _ _ _ (hst1 _) (hst2 _) (hst1 _)
      (hst2 _) (hxk _) (hxk _) hk)
  have hpath : pathLength p σ ≤ F (σ (Fin.last n)) - F (σ 0) + n * (2 / s) := by
    unfold pathLength
    calc ∑ i : Fin n, dist (p (σ i.castSucc)) (p (σ i.succ))
        ≤ ∑ i : Fin n, (F (σ i.succ) - F (σ i.castSucc) + 2 / s) := Finset.sum_le_sum fun i _ => hstep i
      _ = _ := by
        rw [Finset.sum_add_distrib, tele n (fun i => F (σ i))]
        simp
  have hn : (n : ℝ) * (2 / s) ≤ 2 * r := by
    rw [mul_div_assoc', div_le_iff₀ hs0]
    nlinarith
  calc shortestLength p ≤ pathLength p σ := Finset.inf'_le _ (Finset.mem_univ _)
    _ ≤ 14 * r := by linarith [hF1 (σ (Fin.last n)), hF0 (σ 0)]

end X91W8b
namespace X91W8b

lemma nat_sep (a b : ℕ) (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

lemma lower (n : ℕ) (hn : 1 ≤ n) : ∃ g : Fin (n + 1) → Point, (∀ i, g i ∈ disk) ∧
    Real.sqrt (n + 1) / 8 ≤ shortestLength g := by
  set r := Real.sqrt ((n : ℝ) + 1)
  have hr1 : 1 ≤ r := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hrr : r * r = n + 1 := Real.mul_self_sqrt (by positivity)
  set s : ℕ := ⌈r⌉₊
  have hs1 : r ≤ s := Nat.le_ceil r
  have hs2 : (s : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs0 : (0 : ℝ) < s := by linarith
  have hsN : 0 < s := by exact_mod_cast hs0
  have hss : n + 1 ≤ s * s := by
    have : ((n : ℝ) + 1) ≤ (s : ℝ) * s := by nlinarith
    exact_mod_cast this
  set u : Fin (n + 1) → ℕ := fun k => (k : ℕ) / s
  set v : Fin (n + 1) → ℕ := fun k => (k : ℕ) % s
  have hu : ∀ k, u k < s := fun k => by
    simp only [u]; rw [Nat.div_lt_iff_lt_mul hsN]; have := k.isLt; omega
  have hv : ∀ k, v k < s := fun k => Nat.mod_lt _ hsN
  set g : Fin (n + 1) → Point := fun k =>
    WithLp.toLp 2 ![(u k : ℝ) / (2 * s), (v k : ℝ) / (2 * s)]
  have g0 : ∀ k, g k 0 = (u k : ℝ) / (2 * s) := fun k => rfl
  have g1 : ∀ k, g k 1 = (v k : ℝ) / (2 * s) := fun k => rfl
  have hc : ∀ (m : ℕ), m < s → 0 ≤ (m : ℝ) / (2 * s) ∧ (m : ℝ) / (2 * s) ≤ 1 / 2 := by
    intro m hm
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : (m : ℝ) ≤ s := by exact_mod_cast hm.le
    linarith
  have hdisk : ∀ k, g k ∈ disk := by
    intro k
    simp only [disk, Metric.mem_closedBall]
    refine (dist_le_coords _ _).trans ?_
    have := hc _ (hu k); have := hc _ (hv k)
    simp only [PiLp.zero_apply, sub_zero, g0, g1]
    rw [abs_of_nonneg (hc _ (hu k)).1, abs_of_nonneg (hc _ (hv k)).1]
    linarith
  have hsep : ∀ k k', k ≠ k' → 1 / (2 * s) ≤ dist (g k) (g k') := by
    intro k k' hkk
    by_cases huu : u k = u k'
    · have hvv : v k ≠ v k' := by
        intro hvv; apply hkk; apply Fin.ext
        rw [← Nat.div_add_mod (k : ℕ) s, ← Nat.div_add_mod (k' : ℕ) s]
        simp only [u, v] at huu hvv; rw [huu, hvv]
      refine le_trans ?_ (coord_le_dist _ _ 1)
      rw [g1, g1, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * s)]
      exact div_le_div_of_nonneg_right (nat_sep _ _ hvv) (by positivity)
    · refine le_trans ?_ (coord_le_dist _ _ 0)
      rw [g0, g0, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * s)]
      exact div_le_div_of_nonneg_right (nat_sep _ _ huu) (by positivity)
  refine ⟨g, hdisk, Finset.le_inf' _ _ (fun σ _ => ?_)⟩
  have hsum : (n : ℝ) * (1 / (2 * s)) ≤ pathLength g σ := by
    unfold pathLength
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 1 / (2 * (s : ℝ)))
      (g := fun i => dist (g (σ i.castSucc)) (g (σ i.succ)))
      (fun i _ => hsep _ _ (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne))
    simpa using this
  refine le_trans ?_ hsum
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8), mul_one_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end X91W8b
namespace X91W8b

lemma cont_short (n : ℕ) : Continuous (shortestLength (n := n)) := by
  show Continuous fun p : Fin (n + 1) → Point =>
    Finset.univ.inf' Finset.univ_nonempty fun σ => pathLength p σ
  exact Continuous.finset_inf'_apply Finset.univ_nonempty (fun σ _ => by
    unfold pathLength; fun_prop)

lemma final : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ p : Fin (n + 1) → Point,
          Function.Injective p ∧ (∀ i, p i ∈ disk) ∧
          (∀ q : Fin (n + 1) → Point, Function.Injective q →
            (∀ i, q i ∈ disk) → shortestLength q ≤ shortestLength p) ∧
          c * Real.sqrt (n + 1) ≤ shortestLength p ∧
          shortestLength p ≤ C * Real.sqrt (n + 1) := by
  refine ⟨1 / 8, 14, by norm_num, by norm_num, fun n hn => ?_⟩
  set S : Set (Fin (n + 1) → Point) := Set.univ.pi fun _ => disk
  have hK : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hne : S.Nonempty := ⟨fun _ => 0, fun i _ => by simp [disk]⟩
  obtain ⟨pm, hpm, hmax⟩ := hK.exists_isMaxOn hne (cont_short n).continuousOn
  have hpm' : ∀ i, pm i ∈ disk := fun i => hpm i (Set.mem_univ _)
  obtain ⟨q, hqi, hqd, hle⟩ := exists_inj n _ pm rfl hpm'
  obtain ⟨g, hgd, hg⟩ := lower n hn
  have hgS : g ∈ S := fun i _ => hgd i
  refine ⟨q, hqi, hqd, fun q' _ hq'd => ?_, ?_, upper n q hqd⟩
  · exact (isMaxOn_iff.mp hmax q' (fun i _ => hq'd i)).trans hle
  · have := (isMaxOn_iff.mp hmax g hgS).trans hle
    linarith

end X91W8b

theorem OMA.solution : type_of% @OMA.S_mo_484277.main := X91W8b.final
