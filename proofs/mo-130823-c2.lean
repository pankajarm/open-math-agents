import OMAStatements.S_mo_130823_c2
import Mathlib

namespace OMA.P130823

open OMA.S_mo_130823_c2

lemma face (S : Set (ℝ × ℝ)) (s b : ℝ) (h : ∀ p ∈ S, s * p.1 + b ≤ p.2) :
    {p | p ∈ convexHull ℝ S ∧ s * p.1 + b = p.2} =
      convexHull ℝ {p | p ∈ S ∧ s * p.1 + b = p.2} := by
  have hconv : Convex ℝ {p : ℝ × ℝ | s * p.1 + b = p.2} := by
    intro x hx y hy a c ha hc hac
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    linear_combination a * hx + c * hy - b * hac
  have hZ : convexHull ℝ {p | p ∈ S ∧ s * p.1 + b = p.2} ⊆ {p : ℝ × ℝ | s * p.1 + b = p.2} :=
    convexHull_min (fun x hx => hx.2) hconv
  ext p
  constructor
  · rintro ⟨hp, he⟩
    let T : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | s * p.1 + b < p.2} ∪ convexHull ℝ {p | p ∈ S ∧ s * p.1 + b = p.2}
    have hT : Convex ℝ T := by
      intro x hx y hy a c ha hc hac
      have e : s * (a * x.1 + c * y.1) + b = a * (s * x.1 + b) + c * (s * y.1 + b) := by
        linear_combination -b * hac
      have hfst : (a • x + c • y).1 = a * x.1 + c * y.1 := by simp
      have hsnd : (a • x + c • y).2 = a * x.2 + c * y.2 := by simp
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left
        show s * (a • x + c • y).1 + b < (a • x + c • y).2
        rw [hfst, hsnd, e]
        have hx : s * x.1 + b < x.2 := hx
        have hy : s * y.1 + b < y.2 := hy
        rcases ha.lt_or_eq with ha' | ha'
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left hy.le hc)
        · subst ha'
          have : c = 1 := by linarith
          subst this
          linarith
      · rcases ha.lt_or_eq with ha' | ha'
        · left
          have hy' : s * y.1 + b = y.2 := hZ hy
          have hx : s * x.1 + b < x.2 := hx
          show s * (a • x + c • y).1 + b < (a • x + c • y).2
          rw [hfst, hsnd, e, hy']
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') le_rfl
        · right
          subst ha'
          have : c = 1 := by linarith
          subst this
          simpa using hy
      · rcases hc.lt_or_eq with hc' | hc'
        · left
          have hx' : s * x.1 + b = x.2 := hZ hx
          have hy : s * y.1 + b < y.2 := hy
          show s * (a • x + c • y).1 + b < (a • x + c • y).2
          rw [hfst, hsnd, e, hx']
          exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy hc')
        · right
          subst hc'
          have : a = 1 := by linarith
          subst this
          simpa using hx
      · right
        exact convex_convexHull ℝ _ hx hy ha hc hac
    have hST : S ⊆ T := fun x hx =>
      (h x hx).lt_or_eq.elim (fun hl => Or.inl hl) (fun he => Or.inr (subset_convexHull ℝ _ ⟨hx, he⟩))
    rcases convexHull_min hST hT hp with hl | hr
    · exact absurd he (ne_of_lt hl)
    · exact hr
  · intro hp
    exact ⟨convexHull_mono (fun x hx => hx.1) hp, hZ hp⟩

lemma cells_eq (q : QuadraticForm ℝ ℝ) (s b : ℝ) (hgen : ∀ l : ℤ, s * (l : ℝ) + b ≤ q (l : ℝ)) :
    (∀ p ∈ liftedHull q, s * p.1 + b ≤ p.2) ∧
    Prod.fst '' {p | p ∈ liftedHull q ∧ s * p.1 + b = p.2} =
      convexHull ℝ ((fun l : ℤ => (l : ℝ)) '' {l : ℤ | s * (l : ℝ) + b = q (l : ℝ)}) := by
  have hR : ∀ p ∈ Set.range (fun l : ℤ => ((l : ℝ), q (l : ℝ))), s * p.1 + b ≤ p.2 := by
    rintro _ ⟨l, rfl⟩
    exact hgen l
  refine ⟨?_, ?_⟩
  · have hconv : Convex ℝ {p : ℝ × ℝ | s * p.1 + b ≤ p.2} := by
      intro x hx y hy a c ha hc hac
      simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at *
      have e : s * (a * x.1 + c * y.1) + b = a * (s * x.1 + b) + c * (s * y.1 + b) := by
        linear_combination -b * hac
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    intro p hp
    exact convexHull_min hR hconv hp
  · unfold liftedHull
    rw [face _ s b hR]
    have := LinearMap.image_convexHull (LinearMap.fst ℝ ℝ ℝ)
      {p | p ∈ Set.range (fun l : ℤ => ((l : ℝ), q (l : ℝ))) ∧ s * p.1 + b = p.2}
    simp only [LinearMap.coe_fst] at this
    rw [this]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨p, ⟨⟨l, rfl⟩, hl⟩, rfl⟩
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨_, ⟨⟨l, rfl⟩, hl⟩, rfl⟩

lemma form_eq (q : QuadraticForm ℝ ℝ) (x : ℝ) : q x = q 1 * x ^ 2 := by
  have := QuadraticMap.map_smul q x 1
  simp only [smul_eq_mul, mul_one] at this
  rw [this]
  ring

lemma part1 (q : QuadraticForm ℝ ℝ) (hpos : q.PosDef) : lowerCells q = unitCells := by
  have hq := form_eq q
  have hc : 0 < q 1 := hpos 1 one_ne_zero
  ext P
  constructor
  · rintro ⟨hne, s, b, hsup, rfl⟩
    have hgen : ∀ l : ℤ, s * (l : ℝ) + b ≤ q (l : ℝ) := fun l =>
      hsup _ (subset_convexHull ℝ _ ⟨l, rfl⟩)
    rw [(cells_eq q s b hgen).2] at hne ⊢
    obtain ⟨x, hx⟩ := hne
    obtain ⟨n, hn⟩ : ∃ n : ℤ, s * (n : ℝ) + b = q (n : ℝ) := by
      by_contra hno
      push Not at hno
      have h0 : ((fun l : ℤ => (l : ℝ)) '' {l : ℤ | s * (l : ℝ) + b = q (l : ℝ)}) = ∅ := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨l, hl, -⟩
        exact hno l hl
      rw [h0, convexHull_empty] at hx
      exact hx
    by_cases hall : ∀ m : ℤ, s * (m : ℝ) + b = q (m : ℝ) → m = n
    · refine ⟨n, Or.inl ?_⟩
      have h1 : ((fun l : ℤ => (l : ℝ)) '' {l : ℤ | s * (l : ℝ) + b = q (l : ℝ)}) = {(n : ℝ)} := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨l, hl, rfl⟩
          rw [hall l hl]
        · rintro rfl
          exact ⟨n, hn, rfl⟩
      rw [h1, convexHull_singleton]
    · push Not at hall
      obtain ⟨m, hm, hmn⟩ := hall
      have hn' := hn
      have hm' := hm
      rw [hq] at hn' hm'
      have hnm : (n : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn.symm)
      have hs : s = q 1 * (n + m) := by
        have h2 : (s - q 1 * (n + m)) * ((n : ℝ) - m) = 0 := by linear_combination hn' - hm'
        rcases mul_eq_zero.1 h2 with h | h
        · linarith
        · exact absurd h hnm
      have hb : b = - q 1 * n * m := by rw [hs] at hn'; linear_combination hn'
      have key : ∀ l : ℝ, s * l + b - q l = -q 1 * (l - n) * (l - m) := by
        intro l; rw [hq, hs, hb]; ring
      have hZ : ((fun l : ℤ => (l : ℝ)) '' {l : ℤ | s * (l : ℝ) + b = q (l : ℝ)}) =
          {(n : ℝ), (m : ℝ)} := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨l, hl, rfl⟩
          have h3 := key l
          rw [hl, sub_self] at h3
          rcases mul_eq_zero.1 (show (-q 1 * ((l : ℝ) - n)) * ((l : ℝ) - m) = 0 by linarith)
            with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact absurd h (neg_ne_zero.2 hc.ne')
            · left; linarith
          · right; linarith
        · rintro (rfl | rfl)
          · exact ⟨n, hn, rfl⟩
          · exact ⟨m, hm, rfl⟩
      have hadj : m = n + 1 ∨ m = n - 1 := by
        by_contra hcon
        push Not at hcon
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have hmn2 : m ≤ n - 2 := by omega
          have hmn2' : (m : ℝ) ≤ n - 2 := by exact_mod_cast hmn2
          have h1 := hgen (n - 1)
          have h2 := key ((n - 1 : ℤ) : ℝ)
          push_cast at h1 h2
          nlinarith
        · have hmn2 : n + 2 ≤ m := by omega
          have hmn2' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hmn2
          have h1 := hgen (n + 1)
          have h2 := key ((n + 1 : ℤ) : ℝ)
          push_cast at h1 h2
          nlinarith
      rw [hZ, convexHull_pair]
      rcases hadj with rfl | rfl
      · refine ⟨n, Or.inr ?_⟩
        push_cast
        exact segment_eq_Icc (by linarith)
      · refine ⟨n - 1, Or.inr ?_⟩
        push_cast
        rw [segment_symm, sub_add_cancel]
        exact segment_eq_Icc (by linarith)
  · rintro ⟨n, rfl | rfl⟩
    · have hgen : ∀ l : ℤ, (2 * q 1 * n) * (l : ℝ) + (-q 1 * n ^ 2) ≤ q (l : ℝ) := fun l => by
        rw [hq (l : ℝ)]; nlinarith [mul_nonneg hc.le (sq_nonneg ((l : ℝ) - n))]
      obtain ⟨hsup, heq⟩ := cells_eq q _ _ hgen
      have hZ : ((fun l : ℤ => (l : ℝ)) ''
          {l : ℤ | (2 * q 1 * n) * (l : ℝ) + (-q 1 * n ^ 2) = q (l : ℝ)}) = {(n : ℝ)} := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨l, hl, rfl⟩
          rw [hq (l : ℝ)] at hl
          have h4 : q 1 * (((l : ℝ) - n) ^ 2) = 0 := by linarith
          rcases mul_eq_zero.1 h4 with h | h
          · exact absurd h hc.ne'
          · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
            linarith
        · rintro rfl
          exact ⟨n, by rw [hq (n : ℝ)]; ring, rfl⟩
      refine ⟨Set.singleton_nonempty _, _, _, hsup, ?_⟩
      rw [heq, hZ, convexHull_singleton]
    · have hgen : ∀ l : ℤ, (q 1 * (2 * n + 1)) * (l : ℝ) + (-q 1 * n * (n + 1)) ≤ q (l : ℝ) :=
        fun l => by
          have hi : 0 ≤ (l - n) * (l - n - 1) := by
            rcases le_or_gt l n with h | h
            · nlinarith
            · nlinarith
          have hr : (0 : ℝ) ≤ ((l : ℝ) - n) * ((l : ℝ) - n - 1) := by exact_mod_cast hi
          rw [hq (l : ℝ)]; nlinarith [mul_nonneg hc.le hr]
      obtain ⟨hsup, heq⟩ := cells_eq q _ _ hgen
      have hZ : ((fun l : ℤ => (l : ℝ)) ''
          {l : ℤ | (q 1 * (2 * n + 1)) * (l : ℝ) + (-q 1 * n * (n + 1)) = q (l : ℝ)}) =
            {(n : ℝ), (n : ℝ) + 1} := by
        ext y
        simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨l, hl, rfl⟩
          rw [hq (l : ℝ)] at hl
          have h4 : (q 1 * ((l : ℝ) - n)) * ((l : ℝ) - n - 1) = 0 := by linarith
          rcases mul_eq_zero.1 h4 with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact absurd h hc.ne'
            · left; linarith
          · right; linarith
        · rintro (rfl | rfl)
          · exact ⟨n, by rw [hq (n : ℝ)]; ring, rfl⟩
          · exact ⟨n + 1, by push_cast; rw [hq ((n : ℝ) + 1)]; ring, by push_cast; ring⟩
      refine ⟨Set.nonempty_Icc.2 (by linarith), _, _, hsup, ?_⟩
      rw [heq, hZ, convexHull_pair, segment_eq_Icc (by linarith)]

lemma poly (V : Finset ℤ) (hV : V.Nonempty) :
    convexHull ℝ ((fun l : ℤ => (l : ℝ)) '' (V : Set ℤ)) =
      Set.Icc ((V.min' hV : ℤ) : ℝ) ((V.max' hV : ℤ) : ℝ) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨l, hl, rfl⟩
    have h1 := V.min'_le l hl
    have h2 := V.le_max' l hl
    exact ⟨by simp only; exact_mod_cast h1, by simp only; exact_mod_cast h2⟩
  · rw [← segment_eq_Icc (by exact_mod_cast V.min'_le _ (V.max'_mem hV))]
    exact segment_subset_convexHull ⟨_, V.min'_mem hV, rfl⟩ ⟨_, V.max'_mem hV, rfl⟩

lemma sq_posDef : (QuadraticMap.sq : QuadraticForm ℝ ℝ).PosDef := by
  intro x hx
  simp only [QuadraticMap.sq_apply]
  exact mul_self_pos.2 hx

lemma unit_cover : ⋃₀ unitCells = Set.univ := by
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  exact ⟨Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), ⟨⌊x⌋, Or.inr rfl⟩, Int.floor_le x,
    (Int.lt_floor_add_one x).le⟩

lemma part2 (pav : Set (Set ℝ)) (hpav : IsIntegralPaving pav) (hinv : IsLInvariant pav) :
    ⋃₀ pav = Set.univ → pav \ {∅} = unitCells := by
  obtain ⟨hint, hinter, hdisj, -, -⟩ := hpav
  have hform : ∀ P ∈ pav, P = ∅ ∨ ∃ m M : ℤ, m ≤ M ∧ P = Set.Icc (m : ℝ) (M : ℝ) := by
    intro P hP
    obtain ⟨V, rfl⟩ := hint P hP
    by_cases hV : V.Nonempty
    · right
      exact ⟨V.min' hV, V.max' hV, V.min'_le _ (V.max'_mem hV), poly V hV⟩
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hV
      subst hV
      simp
  have hshort : ∀ m M : ℤ, Set.Icc (m : ℝ) (M : ℝ) ∈ pav → M ≤ m + 1 := by
    intro m M hA
    by_contra hlt
    push Not at hlt
    have hM2 : (m : ℝ) + 2 ≤ M := by exact_mod_cast (show m + 2 ≤ M by omega)
    have hB : Set.Icc ((m : ℝ) + 1) ((M : ℝ) + 1) ∈ pav := by
      have := (hinv 1 (Set.Icc (m : ℝ) (M : ℝ))).2 hA
      rwa [Set.image_add_const_Icc, Int.cast_one] at this
    have hne : Set.Icc (m : ℝ) (M : ℝ) ≠ Set.Icc ((m : ℝ) + 1) ((M : ℝ) + 1) := by
      intro h
      have hm : (m : ℝ) ∈ Set.Icc (m : ℝ) (M : ℝ) := ⟨le_rfl, by linarith⟩
      rw [h] at hm
      linarith [hm.1]
    have hx1 : (m : ℝ) + 3 / 2 ∈ intrinsicInterior ℝ (Set.Icc (m : ℝ) (M : ℝ)) := by
      apply interior_subset_intrinsicInterior
      rw [interior_Icc]
      constructor <;> linarith
    have hx2 : (m : ℝ) + 3 / 2 ∈ intrinsicInterior ℝ (Set.Icc ((m : ℝ) + 1) ((M : ℝ) + 1)) := by
      apply interior_subset_intrinsicInterior
      rw [interior_Icc]
      constructor <;> linarith
    have h := hdisj _ hA _ hB hne
    have hx : (m : ℝ) + 3 / 2 ∈ intrinsicInterior ℝ (Set.Icc (m : ℝ) (M : ℝ)) ∩
        intrinsicInterior ℝ (Set.Icc ((m : ℝ) + 1) ((M : ℝ) + 1)) := ⟨hx1, hx2⟩
    rw [h] at hx
    exact hx
  intro hcov
  have h12 : (1 / 2 : ℝ) ∈ ⋃₀ pav := by rw [hcov]; exact Set.mem_univ _
  obtain ⟨A, hA, hxA⟩ := h12
  rcases hform A hA with rfl | ⟨m, M, hmM, rfl⟩
  · exact absurd hxA (Set.notMem_empty _)
  have hM := hshort m M hA
  have hm0 : m ≤ 0 := by
    by_contra h
    push Not at h
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith [hxA.1]
  have hM1 : 1 ≤ M := by
    by_contra h
    push Not at h
    have h1 : (M : ℝ) ≤ 0 := by exact_mod_cast (show M ≤ 0 by omega)
    linarith [hxA.2]
  obtain rfl : m = 0 := by omega
  obtain rfl : M = 1 := by omega
  have h01 : Set.Icc (0 : ℝ) 1 ∈ pav := by simpa using hA
  have hunit : ∀ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1) ∈ pav := by
    intro n
    have := (hinv n (Set.Icc (0 : ℝ) 1)).2 h01
    rw [Set.image_add_const_Icc] at this
    rwa [zero_add, add_comm (1 : ℝ)] at this
  have hpt : ∀ n : ℤ, ({(n : ℝ)} : Set ℝ) ∈ pav := by
    intro n
    have := hinter _ (hunit (n - 1)) _ (hunit n)
    rw [Set.Icc_inter_Icc, Int.cast_sub, Int.cast_one, sub_add_cancel,
      max_eq_right (by linarith), min_eq_left (by linarith), Set.Icc_self] at this
    exact this
  ext P
  constructor
  · rintro ⟨hP, hP0⟩
    rcases hform P hP with rfl | ⟨a, c, hac, rfl⟩
    · exact absurd rfl hP0
    have := hshort a c hP
    rcases (show c = a ∨ c = a + 1 by omega) with rfl | rfl
    · exact ⟨c, Or.inl (Set.Icc_self _)⟩
    · exact ⟨a, Or.inr (by push_cast; rfl)⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact ⟨hpt n, Set.singleton_ne_empty _⟩
    · exact ⟨hunit n, (Set.nonempty_Icc.2 (by linarith)).ne_empty⟩

end OMA.P130823

theorem OMA.solution : type_of% @OMA.S_mo_130823_c2.main := by
  refine ⟨OMA.P130823.part1, ?_⟩
  intro pav hpav hinv
  have hreg : OMA.S_mo_130823_c2.IsRegular pav ↔ pav \ {∅} = OMA.S_mo_130823_c2.unitCells := by
    constructor
    · rintro ⟨q, hq, h⟩
      exact h.trans (OMA.P130823.part1 q hq)
    · intro h
      exact ⟨QuadraticMap.sq, OMA.P130823.sq_posDef, h.trans (OMA.P130823.part1 _ OMA.P130823.sq_posDef).symm⟩
  have hcov : pav \ {∅} = OMA.S_mo_130823_c2.unitCells ↔ ⋃₀ pav = Set.univ := by
    constructor
    · intro h
      apply Set.eq_univ_of_univ_subset
      rw [← OMA.P130823.unit_cover, ← h]
      exact Set.sUnion_mono Set.diff_subset
    · exact OMA.P130823.part2 pav hpav hinv
  exact ⟨hreg.trans hcov, hreg⟩

