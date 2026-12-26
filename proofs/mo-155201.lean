import OMAStatements.S_mo_155201

namespace OMA.P_mo_155201

open Manifold Set Filter Topology
open scoped ContDiff
open OMA.S_mo_155201

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev H2 := EuclideanHalfSpace 2
abbrev S1 := AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-! ### Section 1: 1D Monotonicity and `S1 = AddCircle 1` Homeomorphisms -/

lemma strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  by_cases hab : a < b
  · have hne : f a ≠ f b := fun h => hab.ne (hi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      intro x hx y hy hxy
      by_contra hge
      push_neg at hge
      have hne_xy : f x ≠ f y := fun h => hxy.ne (hi hx hy h)
      have hfy_lt_fx : f y < f x := lt_of_le_of_ne hge hne_xy.symm
      by_cases hfx_gt : f b < f x
      · have hmem : f b ∈ Icc (f y) (f x) := ⟨by
          by_contra hby
          push_neg at hby
          -- f y > f b, so between y and b? Wait: use a < x < y <= b
          have hmem2 : f b ∈ Icc (f a) (f x) := ⟨hlt.le, hfx_gt.le⟩
          rcases intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hmem2 with ⟨c, hcI, hfc⟩
          have hc_eq : c = b := hi ⟨hcI.1, hcI.2.trans hx.2⟩ (right_mem_Icc.mpr hab.le) hfc
          linarith [hcI.2, hy.2], hfx_gt.le⟩
        have hmem2 : f b ∈ Icc (f a) (f x) := ⟨hlt.le, hfx_gt.le⟩
        rcases intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hmem2 with ⟨c, hcI, hfc⟩
        have hc_eq : c = b := hi ⟨hcI.1, hcI.2.trans hx.2⟩ (right_mem_Icc.mpr hab.le) hfc
        linarith [hcI.2, hy.2]
      · push_neg at hfx_gt
        by_cases hfy_lt : f y < f a
        · have hmem2 : f a ∈ Icc (f y) (f b) := ⟨hfy_lt.le, hlt.le⟩
          rcases intermediate_value_Icc hy.2 (hc.mono (Icc_subset_Icc_left hy.1)) hmem2 with ⟨c, hcI, hfc⟩
          have hc_eq : c = a := hi ⟨hy.1.trans hcI.1, hcI.2⟩ (left_mem_Icc.mpr hab.le) hfc
          linarith [hcI.1, hx.1]
        · push_neg at hfy_lt
          have hmem1 : f y ∈ Icc (f a) (f x) := ⟨hfy_lt, hfy_lt_fx.le⟩
          rcases intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hmem1 with ⟨c, hcI, hfc⟩
          have hc_eq : c = y := hi ⟨hcI.1, hcI.2.trans hx.2⟩ hy hfc
          linarith [hcI.2]
    · right
      intro x hx y hy hxy
      by_contra hle
      push_neg at hle
      have hne_xy : f x ≠ f y := fun h => hxy.ne (hi hx hy h)
      have hfx_lt_fy : f x < f y := lt_of_le_of_ne hle hne_xy
      by_cases hfx_lt : f x < f b
      · have hmem2 : f b ∈ Icc (f x) (f a) := ⟨hfx_lt.le, hgt.le⟩
        rcases intermediate_value_Icc' hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hmem2 with ⟨c, hcI, hfc⟩
        have hc_eq : c = b := hi ⟨hcI.1, hcI.2.trans hx.2⟩ (right_mem_Icc.mpr hab.le) hfc
        linarith [hcI.2, hy.2]
      · push_neg at hfx_lt
        by_cases hfy_gt : f a < f y
        · have hmem2 : f a ∈ Icc (f b) (f y) := ⟨hgt.le, hfy_gt.le⟩
          rcases intermediate_value_Icc' hy.2 (hc.mono (Icc_subset_Icc_left hy.1)) hmem2 with ⟨c, hcI, hfc⟩
          have hc_eq : c = a := hi ⟨hy.1.trans hcI.1, hcI.2⟩ (left_mem_Icc.mpr hab.le) hfc
          linarith [hcI.1, hx.1]
        · push_neg at hfy_gt
          have hmem1 : f y ∈ Icc (f x) (f a) := ⟨hfx_lt_fy.le, hfy_gt⟩
          rcases intermediate_value_Icc' hx.1 (hc.mono (Icc_subset_Icc_right hx.2)) hmem1 with ⟨c, hcI, hfc⟩
          have hc_eq : c = y := hi ⟨hcI.1, hcI.2.trans hx.2⟩ hy hfc
          linarith [hcI.2]
  · left
    intro x hx y hy hxy
    exfalso
    linarith [hx.1, hy.2]

lemma strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo a b)) (hi : InjOn f (Ioo a b)) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  by_cases hab : a < b
  · let m := (a + b) / 2
    let m1 := (a + m) / 2
    let m2 := (m + b) / 2
    have hm1 : m1 ∈ Ioo a b := ⟨by dsimp [m1, m]; linarith, by dsimp [m1, m]; linarith⟩
    have hm2 : m2 ∈ Ioo a b := ⟨by dsimp [m2, m]; linarith, by dsimp [m2, m]; linarith⟩
    have hm12 : m1 < m2 := by dsimp [m1, m2, m]; linarith
    have hne : f m1 ≠ f m2 := fun h => hm12.ne (hi hm1 hm2 h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      intro x hx y hy hxy
      set u := min x m1
      set v := max y m2
      have huv : Icc u v ⊆ Ioo a b := by
        intro z hz
        exact ⟨lt_of_lt_of_le (lt_min hx.1 hm1.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hy.2 hm2.2)⟩
      rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc (hc.mono huv) (hi.mono huv) with hM | hA
      · exact hM ⟨min_le_left _ _, le_trans hxy.le (le_max_left _ _)⟩
          ⟨le_trans (min_le_left _ _) hxy.le, le_max_left _ _⟩ hxy
      · exfalso
        have := hA ⟨min_le_right _ _, le_trans hm12.le (le_max_right _ _)⟩
          ⟨le_trans (min_le_right _ _) hm12.le, le_max_right _ _⟩ hm12
        linarith
    · right
      intro x hx y hy hxy
      set u := min x m1
      set v := max y m2
      have huv : Icc u v ⊆ Ioo a b := by
        intro z hz
        exact ⟨lt_of_lt_of_le (lt_min hx.1 hm1.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hy.2 hm2.2)⟩
      rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc (hc.mono huv) (hi.mono huv) with hM | hA
      · exfalso
        have := hM ⟨min_le_right _ _, le_trans hm12.le (le_max_right _ _)⟩
          ⟨le_trans (min_le_right _ _) hm12.le, le_max_right _ _⟩ hm12
        linarith
      · exact hA ⟨min_le_left _ _, le_trans hxy.le (le_max_left _ _)⟩
          ⟨le_trans (min_le_left _ _) hxy.le, le_max_left _ _⟩ hxy
  · left
    intro x hx y hy hxy
    exfalso
    linarith [hx.1, hy.2]

lemma strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ico {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ico a b)) (hi : InjOn f (Ico a b)) :
    StrictMonoOn f (Ico a b) ∨ StrictAntiOn f (Ico a b) := by
  by_cases hab : a < b
  · rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo
      (hc.mono Ioo_subset_Ico_self) (hi.mono Ioo_subset_Ico_self) with hM | hA
    · left
      intro x hx y hy hxy
      by_cases hxa : x = a
      · let m := (a + y) / 2
        have hmy : m < y := by dsimp [m]; linarith [hxa]
        have ham : a < m := by dsimp [m]; linarith [hxa]
        have hsub : Icc a y ⊆ Ico a b := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hy.2⟩
        rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc (hc.mono hsub) (hi.mono hsub) with h1 | h2
        · rw [hxa]; exact h1 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
        · exfalso
          have := h2 ⟨ham.le, hmy.le⟩ (right_mem_Icc.mpr (by linarith)) hmy
          have := hM ⟨ham, lt_trans hmy hy.2⟩ ⟨by linarith, hy.2⟩ hmy
          linarith
      · exact hM ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), hx.2⟩ ⟨lt_trans (lt_of_le_of_ne hx.1 (Ne.symm hxa)) hxy, hy.2⟩ hxy
    · right
      intro x hx y hy hxy
      by_cases hxa : x = a
      · let m := (a + y) / 2
        have hmy : m < y := by dsimp [m]; linarith [hxa]
        have ham : a < m := by dsimp [m]; linarith [hxa]
        have hsub : Icc a y ⊆ Ico a b := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hy.2⟩
        rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc (hc.mono hsub) (hi.mono hsub) with h1 | h2
        · exfalso
          have := h1 ⟨ham.le, hmy.le⟩ (right_mem_Icc.mpr (by linarith)) hmy
          have := hA ⟨ham, lt_trans hmy hy.2⟩ ⟨by linarith, hy.2⟩ hmy
          linarith
        · rw [hxa]; exact h2 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
      · exact hA ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), hx.2⟩ ⟨lt_trans (lt_of_le_of_ne hx.1 (Ne.symm hxa)) hxy, hy.2⟩ hxy
  · left
    intro x hx y hy hxy
    exfalso
    linarith [hx.1, hy.2]

lemma isOpen_image_Ioo_real {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    IsOpen (f '' Ioo a b) := by
  by_cases hab : a < b
  · rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc hc hi with hM | hA
    · have heq : f '' Ioo a b = Ioo (f a) (f b) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hM (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
            hM (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
        · intro hy
          rcases intermediate_value_Icc hab.le hc (Ioo_subset_Icc_self hy) with ⟨x, hx, rfl⟩
          refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
          · intro h; rw [← h] at hy; exact hy.1.ne rfl
          · intro h; rw [h] at hy; exact hy.2.ne rfl
      rw [heq]; exact isOpen_Ioo
    · have heq : f '' Ioo a b = Ioo (f b) (f a) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hA (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2,
            hA (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1⟩
        · intro hy
          rcases intermediate_value_Icc' hab.le hc (Ioo_subset_Icc_self hy) with ⟨x, hx, rfl⟩
          refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
          · intro h; rw [← h] at hy; exact hy.2.ne rfl
          · intro h; rw [h] at hy; exact hy.1.ne rfl
      rw [heq]; exact isOpen_Ioo
  · have : Ioo a b = ∅ := Ioo_eq_empty hab
    rw [this, image_empty]; exact isOpen_empty

lemma isOpen_image_Ioo_S1 {c d : ℝ} {f : ℝ → S1}
    (hc : ContinuousOn f (Ioo c d)) (hi : InjOn f (Ioo c d)) :
    IsOpen (f '' Ioo c d) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨t0, ht0, rfl⟩
  let c1 := (c + t0) / 2
  let s1 := (c1 + t0) / 2
  let s2 := (t0 + d) / 2
  have hc1 : c1 ∈ Ioo c d := ⟨by dsimp [c1]; linarith [ht0.1], by dsimp [c1]; linarith [ht0.1, ht0.2]⟩
  have hs12 : Icc s1 s2 ⊆ Ioo c d := fun s hs => ⟨by dsimp [s1, c1] at hs; linarith [ht0.1, hs.1], by dsimp [s2] at hs; linarith [ht0.2, hs.2]⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f c1)
  let eS := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hmaps : MapsTo f (Icc s1 s2) eS.target := by
    intro s hs hEq
    have hEq' : f s = f c1 := by
      change f s = (a : S1) at hEq
      exact hEq.trans ha
    have hsc1 : s = c1 := hi (hs12 hs) hc1 hEq'
    dsimp [s1, c1] at hs hsc1
    linarith [hs.1, ht0.1]
  let g : ℝ → ℝ := fun s => eS.symm (f s)
  have hgc : ContinuousOn g (Icc s1 s2) :=
    eS.continuousOn_invFun.comp (hc.mono hs12) hmaps
  have hgi : InjOn g (Icc s1 s2) := by
    intro x hx y hy hxy
    have hfx : f x = eS (g x) := (eS.right_inv (hmaps hx)).symm
    have hfy : f y = eS (g y) := (eS.right_inv (hmaps hy)).symm
    exact hi (hs12 hx) (hs12 hy) (by rw [hfx, hfy, hxy])
  have hopen_g : IsOpen (g '' Ioo s1 s2) := isOpen_image_Ioo_real hgc hgi
  have hsub_src : g '' Ioo s1 s2 ⊆ eS.source := by
    rintro _ ⟨s, hs, rfl⟩
    exact eS.map_target (hmaps (Ioo_subset_Icc_self hs))
  have hopen_eS : IsOpen (eS '' (g '' Ioo s1 s2)) :=
    (eS.isOpen_image_iff_of_subset_source hsub_src).mpr hopen_g
  have heq : eS '' (g '' Ioo s1 s2) = f '' Ioo s1 s2 := by
    rw [← image_comp]
    refine image_congr fun s hs => ?_
    exact eS.right_inv (hmaps (Ioo_subset_Icc_self hs))
  rw [heq] at hopen_eS
  refine ⟨f '' Ioo s1 s2, image_mono (Ioo_subset_Icc_self.trans hs12), hopen_eS,
    ⟨t0, ⟨by dsimp [s1, c1]; linarith [ht0.1], by dsimp [s2]; linarith [ht0.2]⟩, rfl⟩⟩

noncomputable def S1_homeo_Circle : S1 ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

lemma isOpen_image_Ioo_Circle {c d : ℝ} {f : ℝ → Circle}
    (hc : ContinuousOn f (Ioo c d)) (hi : InjOn f (Ioo c d)) :
    IsOpen (f '' Ioo c d) := by
  have h1 : IsOpen ((S1_homeo_Circle.symm ∘ f) '' Ioo c d) :=
    isOpen_image_Ioo_S1 (S1_homeo_Circle.symm.continuous.comp_continuousOn hc)
      (S1_homeo_Circle.symm.injective.injOn.comp hi (mapsTo_univ _ _))
  have h2 : S1_homeo_Circle '' ((S1_homeo_Circle.symm ∘ f) '' Ioo c d) = f '' Ioo c d := by
    rw [← image_comp]
    refine image_congr fun s _ => ?_
    simp
  rw [← h2]
  exact S1_homeo_Circle.isOpenMap _ h1

/-- Orientation-preserving homeomorphism of `S1 = AddCircle 1`. -/
def IsOriPres (g : S1 ≃ₜ S1) : Prop :=
  ∃ G : ℝ → ℝ, Continuous G ∧ StrictMono G ∧ (∀ t, G (t + 1) = G t + 1) ∧
    ∀ t : ℝ, (G t : S1) = g (t : S1)

/-- Orientation-reversing homeomorphism of `S1 = AddCircle 1`. -/
def IsOriRev (g : S1 ≃ₜ S1) : Prop :=
  ∃ G : ℝ → ℝ, Continuous G ∧ StrictAnti G ∧ (∀ t, G (t + 1) = G t - 1) ∧
    ∀ t : ℝ, (G t : S1) = g (t : S1)

lemma addCircle_coe_eq_iff (x y : ℝ) :
    ((x : S1) = (y : S1)) ↔ ∃ k : ℤ, x - y = k := by
  rw [QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith⟩

lemma int_diff_const_on_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (h : ∀ t ∈ Ioo a b, (f t : S1) = (g t : S1)) :
    ∃ k : ℤ, ∀ t ∈ Ioo a b, f t - g t = k := by
  by_cases hab : a < b
  · let m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff (f m) (g m)).mp (h m hm)
    refine ⟨k, fun t ht => ?_⟩
    have hcont : ContinuousOn (fun s => f s - g s) (Ioo a b) := hf.sub hg
    have hint : ∀ s ∈ Ioo a b, ∃ n : ℤ, f s - g s = n := fun s hs =>
      (addCircle_coe_eq_iff (f s) (g s)).mp (h s hs)
    by_contra hne
    obtain ⟨n, hn⟩ := hint t ht
    have hnk : (n : ℝ) ≠ (k : ℝ) := by rw [← hn]; exact hne
    have hsub : Icc (min t m) (max t m) ⊆ Ioo a b := fun z hz =>
      ⟨lt_of_lt_of_le (lt_min ht.1 hm.1) hz.1, lt_of_le_of_lt hz.2 (max_lt ht.2 hm.2)⟩
    have hno_half : ∀ (c : ℝ) (z0 : ℤ), c ∈ Ioo a b → f c - g c ≠ (z0 : ℝ) + 1 / 2 := by
      intro c z0 hc hfc
      obtain ⟨j, hj⟩ := hint c hc
      have h1 : (2 * j : ℤ) = 2 * z0 + 1 := by
        have : ((2 * j : ℤ) : ℝ) = ((2 * z0 + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hleR : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.lt_iff_add_one_le.mp (Int.cast_lt.mp hlt)
      have hmid : ((n : ℝ) + 1 / 2) ∈ Icc (f t - g t) (f m - g m) := by rw [hn, hk]; constructor <;> linarith
      rcases le_total t m with htm | hmt
      · have hsub1 : Icc t m ⊆ Ioo a b := by simpa [min_eq_left htm, max_eq_right htm] using hsub
        rcases intermediate_value_Icc htm (hcont.mono hsub1) hmid with ⟨c, hc, hfc⟩
        exact hno_half c n (hsub1 hc) hfc
      · have hsub1 : Icc m t ⊆ Ioo a b := by simpa [min_eq_right hmt, max_eq_left hmt] using hsub
        rcases intermediate_value_Icc' hmt (hcont.mono hsub1) hmid with ⟨c, hc, hfc⟩
        exact hno_half c n (hsub1 hc) hfc
    · have hleR : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.lt_iff_add_one_le.mp (Int.cast_lt.mp hgt)
      have hmid : ((k : ℝ) + 1 / 2) ∈ Icc (f m - g m) (f t - g t) := by rw [hn, hk]; constructor <;> linarith
      rcases le_total m t with hmt | htm
      · have hsub1 : Icc m t ⊆ Ioo a b := by simpa [min_eq_right hmt, max_eq_left hmt] using hsub
        rcases intermediate_value_Icc hmt (hcont.mono hsub1) hmid with ⟨c, hc, hfc⟩
        exact hno_half c k (hsub1 hc) hfc
      · have hsub1 : Icc t m ⊆ Ioo a b := by simpa [min_eq_left htm, max_eq_right htm] using hsub
        rcases intermediate_value_Icc' htm (hcont.mono hsub1) hmid with ⟨c, hc, hfc⟩
        exact hno_half c k (hsub1 hc) hfc
  · exact ⟨0, fun t ht => by exfalso; linarith [ht.1, ht.2]⟩

lemma oriPres_or_oriRev (g : S1 ≃ₜ S1) : IsOriPres g ∨ IsOriRev g := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (g (0 : S1))
  let eS := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hmaps : MapsTo (fun t : ℝ => g (t : S1)) (Ioo 0 1) eS.target := by
    intro t ht hEq
    change g (t : S1) = (a : S1) at hEq
    have h0 : (t : S1) = (0 : S1) := g.injective (hEq.trans ha)
    have h0' : (t : S1) = ((0 : ℝ) : S1) := by simpa using h0
    have hEq0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨ht.1.le, by linarith [ht.2]⟩ ⟨le_rfl, by norm_num⟩).mp h0'
    linarith [ht.1]
  let h : ℝ → ℝ := fun t => eS.symm (g (t : S1))
  have hhc : ContinuousOn h (Ioo 0 1) :=
    eS.continuousOn_invFun.comp (g.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).continuousOn hmaps
  have hhi : InjOn h (Ioo 0 1) := by
    intro x hx y hy hxy
    have hx' : g (x : S1) = eS (h x) := (eS.right_inv (hmaps hx)).symm
    have hy' : g (y : S1) = eS (h y) := (eS.right_inv (hmaps hy)).symm
    have hcoe : (x : S1) = (y : S1) := g.injective (by rw [hx', hy', hxy])
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (0 : ℝ))
      ⟨hx.1.le, by linarith [hx.2]⟩ ⟨hy.1.le, by linarith [hy.2]⟩).mp hcoe
  have himg : h '' Ioo 0 1 = Ioo a (a + 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact eS.map_target (hmaps ht)
    · intro hy
      have hy_tgt : (y : S1) ∈ eS.target := eS.map_source hy
      set z : S1 := g.symm (y : S1)
      have hz0 : z ≠ (0 : S1) := by
        intro hz
        have : (y : S1) = g (0 : S1) := by rw [← hz, g.apply_symm_apply]
        exact hy_tgt (this.trans ha.symm)
      set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z).1
      have ht_mem : t ∈ Ico (0 : ℝ) 1 := by
        have := (AddCircle.equivIco (1 : ℝ) 0 z).2
        simpa using this
      have ht_coe : (t : S1) = z := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
      have ht_pos : 0 < t := by
        refine lt_of_le_of_ne ht_mem.1 ?_
        intro h0
        apply hz0
        rw [← ht_coe, ← h0]
        simp
      refine ⟨t, ⟨ht_pos, ht_mem.2⟩, ?_⟩
      change eS.symm (g (t : S1)) = y
      rw [ht_coe, g.apply_symm_apply]
      exact eS.left_inv hy
  rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo hhc hhi with hM | hA
  · left
    -- Define G(t) = a + ⌊t⌋ if t = ⌊t⌋ else h(t - ⌊t⌋) + ⌊t⌋
    let G : ℝ → ℝ := fun t =>
      if t = Int.floor t then a + Int.floor t else h (t - Int.floor t) + Int.floor t
    have hG_add : ∀ t, G (t + 1) = G t + 1 := by
      intro t
      have hfl : Int.floor (t + 1) = Int.floor t + 1 := Int.floor_add_one t
      simp only [G, hfl, Int.cast_add, Int.cast_one]
      by_cases ht : t = Int.floor t
      · have ht1 : t + 1 = (Int.floor t : ℝ) + 1 := by linarith
        rw [if_pos ht1, if_pos ht]; ring
      · have ht1 : t + 1 ≠ (Int.floor t : ℝ) + 1 := by intro h0; apply ht; linarith
        rw [if_neg ht1, if_neg ht]
        have hsub : t + 1 - ((Int.floor t : ℝ) + 1) = t - Int.floor t := by ring
        rw [hsub]; ring
    have hG_coe : ∀ t : ℝ, (G t : S1) = g (t : S1) := by
      intro t
      by_cases ht : t = Int.floor t
      · simp only [G, if_pos ht]
        have h1 : ((a + (Int.floor t : ℝ) : ℝ) : S1) = (a : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨Int.floor t, by ring⟩
        have h2 : (t : S1) = (0 : S1) := by
          change (t : S1) = ((0 : ℝ) : S1)
          rw [addCircle_coe_eq_iff]; exact ⟨Int.floor t, by linarith⟩
        rw [h1, ha, h2]
      · simp only [G, if_neg ht]
        have hfr : t - Int.floor t ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le t)) ?_, sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
          intro h0; apply ht; linarith
        have h1 : ((h (t - Int.floor t) + (Int.floor t : ℝ) : ℝ) : S1) = (h (t - Int.floor t) : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨Int.floor t, by ring⟩
        have h2 : (h (t - Int.floor t) : S1) = g ((t - Int.floor t : ℝ) : S1) :=
          eS.right_inv (hmaps hfr)
        have h3 : ((t - Int.floor t : ℝ) : S1) = (t : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨-Int.floor t, by push_cast; ring⟩
        rw [h1, h2, h3]
    have hG_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, G t = h t := by
      intro t ht
      have hfl : Int.floor t = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
      have hne : t ≠ (Int.floor t : ℝ) := by rw [hfl]; simp; exact ne_of_gt ht.1
      change (if t = (Int.floor t : ℝ) then a + Int.floor t else h (t - Int.floor t) + Int.floor t) = h t
      rw [if_neg hne, hfl]; simp
    have hG_0 : G 0 = a := by
      change (if (0 : ℝ) = (Int.floor (0 : ℝ) : ℝ) then a + Int.floor (0 : ℝ) else _) = a
      simp [Int.floor_zero]
    have hG_1 : G 1 = a + 1 := by
      have := hG_add 0
      rw [zero_add, hG_0] at this
      exact this
    have hG_mono_Icc : StrictMonoOn G (Icc (0 : ℝ) 1) := by
      intro x hx y hy hxy
      by_cases hx0 : x = 0
      · subst hx0
        by_cases hy1 : y = 1
        · subst hy1; rw [hG_0, hG_1]; linarith
        · have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hxy, lt_of_le_of_ne hy.2 hy1⟩
          rw [hG_0, hG_Ioo y hyI]
          have : h y ∈ Ioo a (a + 1) := by rw [← himg]; exact ⟨y, hyI, rfl⟩
          exact this.1
      · by_cases hy1 : y = 1
        · subst hy1
          have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hxy⟩
          rw [hG_1, hG_Ioo x hxI]
          have : h x ∈ Ioo a (a + 1) := by rw [← himg]; exact ⟨x, hxI, rfl⟩
          exact this.2
        · have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_trans hxy (lt_of_le_of_ne hy.2 hy1)⟩
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hxI.1 hxy, lt_of_le_of_ne hy.2 hy1⟩
          rw [hG_Ioo x hxI, hG_Ioo y hyI]
          exact hM hxI hyI hxy
    have hG_shift : ∀ (k : ℤ) (t : ℝ), G (t + k) = G t + k := by
      intro k
      refine Int.induction_on k ?_ ?_ ?_
      · intro t; simp
      · intro n ih t
        have h1 : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
        rw [h1, hG_add, ih]; push_cast; ring
      · intro n ih t
        have h1 := hG_add (t + (-(n : ℤ) - 1 : ℤ))
        have h2 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
        rw [h2, ih] at h1
        push_cast at h1 ⊢; linarith
    have hG_mono : StrictMono G := by
      intro x y hxy
      have hfx := Int.floor_le x
      have hfy := Int.floor_le y
      have hfl_le : Int.floor x ≤ Int.floor y := Int.floor_mono hxy.le
      rcases eq_or_lt_of_le hfl_le with hfeq | hflt
      · have hx0 : x - Int.floor x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfx, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
        have hy0 : y - Int.floor y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfy, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le⟩
        have h1 : G x = G (x - Int.floor x) + Int.floor x := by
          have := hG_shift (Int.floor x) (x - Int.floor x); rwa [sub_add_cancel] at this
        have h2 : G y = G (y - Int.floor y) + Int.floor y := by
          have := hG_shift (Int.floor y) (y - Int.floor y); rwa [sub_add_cancel] at this
        have hlt0 : x - Int.floor x < y - Int.floor y := by rw [hfeq]; linarith
        have hgm := hG_mono_Icc hx0 hy0 hlt0
        have hfl_eq : (Int.floor x : ℝ) = (Int.floor y : ℝ) := by exact_mod_cast hfeq
        rw [h1, h2]; linarith
      · have h1 : G x < a + (Int.floor x : ℝ) + 1 := by
          have hx0 : x - Int.floor x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfx, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
          have hlt1 : x - Int.floor x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
          have hm1 := hG_mono_Icc hx0 (right_mem_Icc.mpr zero_le_one) hlt1
          have hs := hG_shift (Int.floor x) (x - Int.floor x)
          rw [sub_add_cancel] at hs
          rw [hG_1] at hm1
          linarith
        have h2 : a + (Int.floor y : ℝ) ≤ G y := by
          have hy0 : y - Int.floor y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfy, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le⟩
          have hs := hG_shift (Int.floor y) (y - Int.floor y)
          rw [sub_add_cancel] at hs
          by_cases hy0eq : y - Int.floor y = 0
          · rw [hs, hy0eq, hG_0]
          · have hpos : 0 < y - Int.floor y := lt_of_le_of_ne hy0.1 (Ne.symm hy0eq)
            have hm2 := hG_mono_Icc (left_mem_Icc.mpr zero_le_one) hy0 hpos
            rw [hG_0] at hm2
            linarith
        have hstep : (Int.floor x : ℝ) + 1 ≤ (Int.floor y : ℝ) := by
          exact_mod_cast Int.lt_iff_add_one_le.mp hflt
        linarith
    have hG_surj : Function.Surjective G := by
      intro y
      let k : ℤ := Int.floor (y - a)
      have hy0 : y - k ∈ Ico a (a + 1) := by
        refine ⟨?_, ?_⟩
        · have := Int.floor_le (y - a); dsimp [k]; linarith
        · have := Int.lt_floor_add_one (y - a); dsimp [k]; linarith
      by_cases hya : y - k = a
      · refine ⟨(k : ℝ), ?_⟩
        have := hG_shift k 0
        rw [zero_add, hG_0] at this
        linarith
      · have hyI : y - k ∈ Ioo a (a + 1) := ⟨lt_of_le_of_ne hy0.1 (Ne.symm hya), hy0.2⟩
        rw [← himg] at hyI
        rcases hyI with ⟨t, ht, hht⟩
        refine ⟨t + k, ?_⟩
        rw [hG_shift, hG_Ioo t ht, hht]; ring
    exact ⟨G, (hG_mono.orderIsoOfSurjective G hG_surj).toHomeomorph.continuous, hG_mono, hG_add, hG_coe⟩
  · right
    let G : ℝ → ℝ := fun t =>
      if t = Int.floor t then a + 1 - Int.floor t else h (t - Int.floor t) - Int.floor t
    have hG_add : ∀ t, G (t + 1) = G t - 1 := by
      intro t
      have hfl : Int.floor (t + 1) = Int.floor t + 1 := Int.floor_add_one t
      simp only [G, hfl, Int.cast_add, Int.cast_one]
      by_cases ht : t = Int.floor t
      · have ht1 : t + 1 = (Int.floor t : ℝ) + 1 := by linarith
        rw [if_pos ht1, if_pos ht]; ring
      · have ht1 : t + 1 ≠ (Int.floor t : ℝ) + 1 := by intro h0; apply ht; linarith
        rw [if_neg ht1, if_neg ht]
        have hsub : t + 1 - ((Int.floor t : ℝ) + 1) = t - Int.floor t := by ring
        rw [hsub]; ring
    have hG_coe : ∀ t : ℝ, (G t : S1) = g (t : S1) := by
      intro t
      by_cases ht : t = Int.floor t
      · simp only [G, if_pos ht]
        have h1 : ((a + 1 - (Int.floor t : ℝ) : ℝ) : S1) = (a : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨1 - Int.floor t, by push_cast; ring⟩
        have h2 : (t : S1) = (0 : S1) := by
          change (t : S1) = ((0 : ℝ) : S1)
          rw [addCircle_coe_eq_iff]; exact ⟨Int.floor t, by linarith⟩
        rw [h1, ha, h2]
      · simp only [G, if_neg ht]
        have hfr : t - Int.floor t ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le t)) ?_, sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
          intro h0; apply ht; linarith
        have h1 : ((h (t - Int.floor t) - (Int.floor t : ℝ) : ℝ) : S1) = (h (t - Int.floor t) : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨-Int.floor t, by push_cast; ring⟩
        have h2 : (h (t - Int.floor t) : S1) = g ((t - Int.floor t : ℝ) : S1) :=
          eS.right_inv (hmaps hfr)
        have h3 : ((t - Int.floor t : ℝ) : S1) = (t : S1) := by
          rw [addCircle_coe_eq_iff]; exact ⟨-Int.floor t, by push_cast; ring⟩
        rw [h1, h2, h3]
    have hG_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, G t = h t := by
      intro t ht
      have hfl : Int.floor t = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
      have hne : t ≠ (Int.floor t : ℝ) := by rw [hfl]; simp; exact ne_of_gt ht.1
      change (if t = (Int.floor t : ℝ) then a + 1 - Int.floor t else h (t - Int.floor t) - Int.floor t) = h t
      rw [if_neg hne, hfl]; simp
    have hG_0 : G 0 = a + 1 := by
      change (if (0 : ℝ) = (Int.floor (0 : ℝ) : ℝ) then a + 1 - Int.floor (0 : ℝ) else _) = a + 1
      simp
    have hG_1 : G 1 = a := by
      have := hG_add 0
      rw [zero_add, hG_0] at this
      linarith
    have hG_anti_Icc : StrictAntiOn G (Icc (0 : ℝ) 1) := by
      intro x hx y hy hxy
      by_cases hx0 : x = 0
      · subst hx0
        by_cases hy1 : y = 1
        · subst hy1; rw [hG_0, hG_1]; linarith
        · have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hxy, lt_of_le_of_ne hy.2 hy1⟩
          rw [hG_0, hG_Ioo y hyI]
          have : h y ∈ Ioo a (a + 1) := by rw [← himg]; exact ⟨y, hyI, rfl⟩
          exact this.2
      · by_cases hy1 : y = 1
        · subst hy1
          have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hxy⟩
          rw [hG_1, hG_Ioo x hxI]
          have : h x ∈ Ioo a (a + 1) := by rw [← himg]; exact ⟨x, hxI, rfl⟩
          exact this.1
        · have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_trans hxy (lt_of_le_of_ne hy.2 hy1)⟩
          have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hxI.1 hxy, lt_of_le_of_ne hy.2 hy1⟩
          rw [hG_Ioo x hxI, hG_Ioo y hyI]
          exact hA hxI hyI hxy
    have hG_shift : ∀ (k : ℤ) (t : ℝ), G (t + k) = G t - k := by
      intro k
      refine Int.induction_on k ?_ ?_ ?_
      · intro t; simp
      · intro n ih t
        have h1 : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
        rw [h1, hG_add, ih]; push_cast; ring
      · intro n ih t
        have h1 := hG_add (t + (-(n : ℤ) - 1 : ℤ))
        have h2 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
        rw [h2, ih] at h1
        push_cast at h1 ⊢; linarith
    have hG_anti : StrictAnti G := by
      intro x y hxy
      have hfx := Int.floor_le x
      have hfy := Int.floor_le y
      have hfl_le : Int.floor x ≤ Int.floor y := Int.floor_mono hxy.le
      rcases eq_or_lt_of_le hfl_le with hfeq | hflt
      · have hx0 : x - Int.floor x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfx, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
        have hy0 : y - Int.floor y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfy, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le⟩
        have h1 : G x = G (x - Int.floor x) - Int.floor x := by
          have := hG_shift (Int.floor x) (x - Int.floor x); rwa [sub_add_cancel] at this
        have h2 : G y = G (y - Int.floor y) - Int.floor y := by
          have := hG_shift (Int.floor y) (y - Int.floor y); rwa [sub_add_cancel] at this
        have hlt0 : x - Int.floor x < y - Int.floor y := by rw [hfeq]; linarith
        have hga := hG_anti_Icc hx0 hy0 hlt0
        have hfl_eq : (Int.floor x : ℝ) = (Int.floor y : ℝ) := by exact_mod_cast hfeq
        rw [h1, h2]; linarith
      · have h1 : a - (Int.floor x : ℝ) < G x := by
          have hx0 : x - Int.floor x ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfx, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
          have hlt1 : x - Int.floor x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
          have hm1 := hG_anti_Icc hx0 (right_mem_Icc.mpr zero_le_one) hlt1
          have hs := hG_shift (Int.floor x) (x - Int.floor x)
          rw [sub_add_cancel] at hs
          rw [hG_1] at hm1
          linarith
        have h2 : G y ≤ a + 1 - (Int.floor y : ℝ) := by
          have hy0 : y - Int.floor y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfy, (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le⟩
          have hs := hG_shift (Int.floor y) (y - Int.floor y)
          rw [sub_add_cancel] at hs
          by_cases hy0eq : y - Int.floor y = 0
          · rw [hs, hy0eq, hG_0]
          · have hpos : 0 < y - Int.floor y := lt_of_le_of_ne hy0.1 (Ne.symm hy0eq)
            have hm2 := hG_anti_Icc (left_mem_Icc.mpr zero_le_one) hy0 hpos
            rw [hG_0] at hm2
            linarith
        have hstep : (Int.floor x : ℝ) + 1 ≤ (Int.floor y : ℝ) := by
          exact_mod_cast Int.lt_iff_add_one_le.mp hflt
        linarith
    have hG_surj : Function.Surjective G := by
      intro y
      let k : ℤ := -Int.floor (y - a)
      have hy0 : y + k ∈ Ico a (a + 1) := by
        have hfl1 := Int.floor_le (y - a)
        have hfl2 := Int.lt_floor_add_one (y - a)
        have hkR : (k : ℝ) = -(Int.floor (y - a) : ℝ) := by simp [k]
        rw [hkR]; constructor <;> linarith
      by_cases hya : y + k = a
      · refine ⟨(k : ℝ) + 1, ?_⟩
        have := hG_shift k 1
        rw [add_comm (1 : ℝ) (k : ℝ), hG_1] at this
        linarith
      · have hyI : y + k ∈ Ioo a (a + 1) := ⟨lt_of_le_of_ne hy0.1 (Ne.symm hya), hy0.2⟩
        rw [← himg] at hyI
        rcases hyI with ⟨t, ht, hht⟩
        refine ⟨t + k, ?_⟩
        rw [hG_shift, hG_Ioo t ht, hht]; ring
    have hneg_cont : Continuous (fun t => -G t) :=
      (hG_anti.neg.orderIsoOfSurjective (fun t => -G t) fun y => by
        obtain ⟨t, ht⟩ := hG_surj (-y); exact ⟨t, by simp [ht]⟩).toHomeomorph.continuous
    have hG_cont : Continuous G := by
      have := hneg_cont.neg
      convert this using 1
      ext t; simp
    exact ⟨G, hG_cont, hG_anti, hG_add, hG_coe⟩

lemma oriPres_of_local_strictMono (g : S1 ≃ₜ S1) {a b : ℝ} (hab : a < b)
    (ℓ : ℝ → ℝ) (hℓc : ContinuousOn ℓ (Ioo a b)) (hℓm : StrictMonoOn ℓ (Ioo a b))
    (hℓ : ∀ t ∈ Ioo a b, (ℓ t : S1) = g (t : S1)) : IsOriPres g := by
  rcases oriPres_or_oriRev g with hP | ⟨G, hGc, hGa, _, hGcoe⟩
  · exact hP
  · exfalso
    obtain ⟨k, hk⟩ := int_diff_const_on_Ioo hGc.continuousOn hℓc
      (fun t ht => (hGcoe t).trans (hℓ t ht).symm)
    let t1 := (2 * a + b) / 3
    let t2 := (a + 2 * b) / 3
    have ht1 : t1 ∈ Ioo a b := ⟨by dsimp [t1]; linarith, by dsimp [t1]; linarith⟩
    have ht2 : t2 ∈ Ioo a b := ⟨by dsimp [t2]; linarith, by dsimp [t2]; linarith⟩
    have h12 : t1 < t2 := by dsimp [t1, t2]; linarith
    have hGlt := hGa h12
    have hℓlt := hℓm ht1 ht2 h12
    have hk1 := hk t1 ht1
    have hk2 := hk t2 ht2
    linarith

lemma oriPres_id : IsOriPres (Homeomorph.refl S1) :=
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩

lemma oriPres_trans {g1 g2 : S1 ≃ₜ S1} (h1 : IsOriPres g1) (h2 : IsOriPres g2) :
    IsOriPres (g1.trans g2) := by
  rcases h1 with ⟨G1, h1c, h1m, h1a, h1e⟩
  rcases h2 with ⟨G2, h2c, h2m, h2a, h2e⟩
  refine ⟨G2 ∘ G1, h2c.comp h1c, h2m.comp h1m, fun t => by simp [h1a, h2a], fun t => ?_⟩
  simp [h2e, h1e]

lemma oriPres_symm {g : S1 ≃ₜ S1} (h : IsOriPres g) : IsOriPres g.symm := by
  rcases h with ⟨G, hGc, hGm, hGa, hGe⟩
  have hG_shift : ∀ (k : ℤ) (t : ℝ), G (t + k) = G t + k := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro t; simp
    · intro n ih t
      have h1 : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
      rw [h1, hGa, ih]; push_cast; ring
    · intro n ih t
      have h1 := hGa (t + (-(n : ℤ) - 1 : ℤ))
      have h2 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
      rw [h2, ih] at h1
      push_cast at h1 ⊢; linarith
  have hG_surj : Function.Surjective G := by
    intro y
    let k1 : ℤ := Int.floor (y - G 0)
    let k2 : ℤ := Int.ceil (y - G 0)
    have hle : G (k1 : ℝ) ≤ y := by
      have := hG_shift k1 0; rw [zero_add] at this; rw [this]
      have := Int.floor_le (y - G 0); dsimp [k1]; linarith
    have hge : y ≤ G (k2 : ℝ) := by
      have := hG_shift k2 0; rw [zero_add] at this; rw [this]
      have := Int.le_ceil (y - G 0); dsimp [k2]; linarith
    have hk12 : (k1 : ℝ) ≤ (k2 : ℝ) := by
      have := Int.floor_le (y - G 0); have := Int.le_ceil (y - G 0); dsimp [k1, k2]; linarith
    rcases intermediate_value_Icc hk12 hGc.continuousOn ⟨hle, hge⟩ with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  let eG : ℝ ≃ₜ ℝ := (hGm.orderIsoOfSurjective G hG_surj).toHomeomorph
  refine ⟨eG.symm, eG.symm.continuous, ?_, ?_, ?_⟩
  · intro x y hxy
    by_contra hle; push_neg at hle
    have := hGm.monotone hle
    have hx : G (eG.symm x) = x := eG.apply_symm_apply x
    have hy : G (eG.symm y) = y := eG.apply_symm_apply y
    linarith
  · intro t
    apply hGm.injective
    have hx : G (eG.symm (t + 1)) = t + 1 := eG.apply_symm_apply (t + 1)
    have hy : G (eG.symm t) = t := eG.apply_symm_apply t
    rw [hx, hGa, hy]
  · intro t
    apply g.injective
    rw [g.apply_symm_apply, ← hGe]
    have hx : G (eG.symm t) = t := eG.apply_symm_apply t
    rw [hx]

def negS1 : S1 ≃ₜ S1 := Homeomorph.neg S1

lemma oriPres_of_local_strictAnti_neg (g : S1 ≃ₜ S1) {a b : ℝ} (hab : a < b)
    (ℓ : ℝ → ℝ) (hℓc : ContinuousOn ℓ (Ioo a b)) (hℓa : StrictAntiOn ℓ (Ioo a b))
    (hℓ : ∀ t ∈ Ioo a b, (ℓ t : S1) = g (t : S1)) : IsOriPres (g.trans negS1) := by
  refine oriPres_of_local_strictMono (g.trans negS1) hab (fun t => -ℓ t) hℓc.neg
    (fun x hx y hy hxy => neg_lt_neg (hℓa hx hy hxy)) ?_
  intro t ht
  change ((-ℓ t : ℝ) : S1) = -(g (t : S1))
  rw [← hℓ t ht]
  rfl

/-- Straight-line isotopy from `id` to an orientation-preserving homeomorphism `g : S1 ≃ₜ S1`. -/
lemma isotopy_of_oriPres {g : S1 ≃ₜ S1} (hg : IsOriPres g) :
    ∃ H : (Icc (0 : ℝ) 1 × S1) ≃ₜ (Icc (0 : ℝ) 1 × S1),
      (∀ p, (H p).1 = p.1) ∧
      (∀ θ, (H (⟨0, left_mem_Icc.mpr zero_le_one⟩, θ)).2 = θ) ∧
      (∀ θ, (H (⟨1, right_mem_Icc.mpr zero_le_one⟩, θ)).2 = g θ) := by
  rcases hg with ⟨G, hGc, hGm, hGa, hGe⟩
  have hG_shift : ∀ (k : ℤ) (s : ℝ), G (s + k) = G s + k := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro s; simp
    · intro n ih s
      have h1 : s + ((n : ℤ) + 1 : ℤ) = (s + (n : ℤ)) + 1 := by push_cast; ring
      rw [h1, hGa, ih]; push_cast; ring
    · intro n ih s
      have h1 := hGa (s + (-(n : ℤ) - 1 : ℤ))
      have h2 : s + (-(n : ℤ) - 1 : ℤ) + 1 = s + (-(n : ℤ) : ℤ) := by push_cast; ring
      rw [h2, ih] at h1
      push_cast at h1 ⊢; linarith
  let Φ : ℝ → ℝ → ℝ := fun t s => (1 - t) * s + t * G s
  have hΦ_shift : ∀ t (k : ℤ) s, Φ t (s + k) = Φ t s + k := by
    intro t k s; simp only [Φ, hG_shift]; ring
  have hΦ_mono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (Φ t) := by
    intro t ht x y hxy
    simp only [Φ]
    have h1 : (1 - t) * x ≤ (1 - t) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith [ht.2])
    have h2 : t * G x ≤ t * G y := mul_le_mul_of_nonneg_left (hGm hxy).le ht.1
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have h2s : t * G x < t * G y := mul_lt_mul_of_pos_left (hGm hxy) htpos
      linarith
  have hΦ_surj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Surjective (Φ t) := by
    intro t ht y
    let k1 : ℤ := Int.floor (y - Φ t 0)
    let k2 : ℤ := Int.ceil (y - Φ t 0)
    have hle : Φ t (k1 : ℝ) ≤ y := by
      have := hΦ_shift t k1 0; rw [zero_add] at this; rw [this]
      have := Int.floor_le (y - Φ t 0); dsimp [k1]; linarith
    have hge : y ≤ Φ t (k2 : ℝ) := by
      have := hΦ_shift t k2 0; rw [zero_add] at this; rw [this]
      have := Int.le_ceil (y - Φ t 0); dsimp [k2]; linarith
    have hk12 : (k1 : ℝ) ≤ (k2 : ℝ) := by
      have := Int.floor_le (y - Φ t 0); have := Int.le_ceil (y - Φ t 0); dsimp [k1, k2]; linarith
    have hcΦ : Continuous (Φ t) := by
      unfold Φ; fun_prop
    rcases intermediate_value_Icc hk12 hcΦ.continuousOn ⟨hle, hge⟩ with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  let h2 : Icc (0 : ℝ) 1 → S1 → S1 := fun t =>
    Quotient.lift (fun s : ℝ => (Φ t.1 s : S1)) fun s1 s2 hrel => by
      have hcoe : (s1 : S1) = (s2 : S1) := Quotient.sound hrel
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff s1 s2).mp hcoe
      have hs1 : s1 = s2 + k := by linarith
      rw [hs1, hΦ_shift, addCircle_coe_eq_iff]
      exact ⟨k, by ring⟩
  let f : Icc (0 : ℝ) 1 × S1 → Icc (0 : ℝ) 1 × S1 := fun p => (p.1, h2 p.1 p.2)
  have hf_cont : Continuous f := by
    refine continuous_fst.prodMk ?_
    have hq : IsQuotientMap (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) ((↑) : ℝ → S1)) :=
      IsOpenMap.isQuotientMap
        (IsOpenMap.id.prodMap (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap)
        (continuous_id.prodMap (AddCircle.continuous_mk' (1 : ℝ)))
        (Function.surjective_id.prodMap QuotientAddGroup.mk_surjective)
    rw [hq.continuous_iff]
    have hcomp : (fun p : Icc (0 : ℝ) 1 × ℝ => h2 p.1 (p.2 : S1)) =
        fun p : Icc (0 : ℝ) 1 × ℝ => (Φ p.1.1 p.2 : S1) := rfl
    change Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => h2 p.1 (p.2 : S1))
    rw [hcomp]
    refine (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
    unfold Φ
    fun_prop
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨t1, θ1⟩ ⟨t2, θ2⟩ heq
      have ht : t1 = t2 := congrArg Prod.fst heq
      subst ht
      have h2eq : h2 t1 θ1 = h2 t1 θ2 := congrArg Prod.snd heq
      obtain ⟨s1, rfl⟩ := QuotientAddGroup.mk_surjective θ1
      obtain ⟨s2, rfl⟩ := QuotientAddGroup.mk_surjective θ2
      change (Φ t1.1 s1 : S1) = (Φ t1.1 s2 : S1) at h2eq
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff _ _).mp h2eq
      have hEqΦ : Φ t1.1 s1 = Φ t1.1 (s2 + k) := by rw [hΦ_shift]; linarith
      have hs : s1 = s2 + k := (hΦ_mono t1.1 t1.2).injective hEqΦ
      congr 1
      rw [addCircle_coe_eq_iff]; exact ⟨k, by linarith⟩
    · rintro ⟨t, θ⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective θ
      obtain ⟨s, hs⟩ := hΦ_surj t.1 t.2 y
      exact ⟨(t, (s : S1)), Prod.ext rfl (by change (Φ t.1 s : S1) = (y : S1); rw [hs])⟩
  let H : (Icc (0 : ℝ) 1 × S1) ≃ₜ (Icc (0 : ℝ) 1 × S1) :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  refine ⟨H, fun _ => rfl, fun θ => ?_, fun θ => ?_⟩
  · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change (Φ 0 s : S1) = (s : S1)
    simp [Φ]
  · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change (Φ 1 s : S1) = g (s : S1)
    simp [Φ, hGe]

/-! ### Section 2: Half-Space Chart Calculus and Positively Oriented Foliated Boxes -/

noncomputable def mkE2 (u v : ℝ) : E2 := WithLp.toLp 2 ![u, v]

@[simp] lemma mkE2_zero (u v : ℝ) : (mkE2 u v) 0 = u := rfl
@[simp] lemma mkE2_one (u v : ℝ) : (mkE2 u v) 1 = v := rfl
@[simp] lemma mkE2_eta (x : E2) : mkE2 (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl

lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mkE2 p.1 p.2) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ (fun p : ℝ × ℝ => ![p.1, p.2]) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i; fin_cases i
  · exact continuous_fst
  · exact continuous_snd

lemma contDiff_mkE2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
  -- mkE2 is a continuous linear map from ℝ × ℝ to E2
  let L : (ℝ × ℝ) →L[ℝ] E2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
        | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : (fun p : ℝ × ℝ => mkE2 p.1 p.2) = L := by
    ext p i; fin_cases i <;> rfl
  rw [hL]
  exact L.contDiff

lemma coord0_clm_eq : (fun x : E2 => x 0) = (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) := rfl
lemma coord1_clm_eq : (fun x : E2 => x 1) = (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) := rfl

noncomputable def mkH2 (u v : ℝ) (hu : 0 ≤ u) : H2 := ⟨mkE2 u v, hu⟩

lemma continuous_mkH2 {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, 0 ≤ p.1) :
    ContinuousOn (fun p : ℝ × ℝ => if h : 0 ≤ p.1 then mkH2 p.1 p.2 h else 0) s := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (if h : 0 ≤ p.1 then mkH2 p.1 p.2 h else 0).1) s := by
    refine continuous_mkE2.continuousOn.congr fun p hp => ?_
    simp [hs p hp, mkH2]
  exact continuousOn_iff_continuous_restrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp h1) _)

lemma hasDerivAt_mkE2_snd (u v : ℝ) : HasDerivAt (fun s => mkE2 u s) (mkE2 0 1) v := by
  let L : ℝ →L[ℝ] E2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (mkE2 0 1)
  have hfun : (fun s => mkE2 u s) = fun s => mkE2 u 0 + L s := by
    ext s i; fin_cases i <;> simp [L, mkE2]
  rw [hfun]
  have h1 : HasDerivAt L (L 1) v := L.hasFDerivAt.hasDerivAt
  have hL1 : L 1 = mkE2 0 1 := by simp [L]
  rw [hL1] at h1
  exact h1.const_add (mkE2 u 0)

lemma hasDerivAt_mkE2_fst (u v : ℝ) : HasDerivAt (fun t => mkE2 t v) (mkE2 1 0) u := by
  let L : ℝ →L[ℝ] E2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (mkE2 1 0)
  have hfun : (fun t => mkE2 t v) = fun t => mkE2 0 v + L t := by
    ext t i; fin_cases i <;> simp [L, mkE2]
  rw [hfun]
  have h1 : HasDerivAt L (L 1) u := L.hasFDerivAt.hasDerivAt
  have hL1 : L 1 = mkE2 1 0 := by simp [L]
  rw [hL1] at h1
  exact h1.const_add (mkE2 0 v)

/-- The reflection `(u, v) ↦ (u, -v)` on `H2`, with Jacobian determinant `-1`. -/
noncomputable def flipY_fun : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) where
  toFun := fun f => ![f 0, -f 1]
  invFun := fun f => ![f 0, -f 1]
  left_inv := fun f => by ext i; fin_cases i <;> simp
  right_inv := fun f => by ext i; fin_cases i <;> simp
  map_add' := fun f g => by ext i; fin_cases i <;> simp <;> ring
  map_smul' := fun c f => by ext i; fin_cases i <;> simp
  continuous_toFun := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
  continuous_invFun := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg

noncomputable def flipY_E2 : E2 ≃L[ℝ] E2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans flipY_fun).trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp] lemma flipY_E2_apply_0 (x : E2) : (flipY_E2 x) 0 = x 0 := rfl
@[simp] lemma flipY_E2_apply_1 (x : E2) : (flipY_E2 x) 1 = -(x 1) := rfl

noncomputable def flipY : OpenPartialHomeomorph H2 H2 where
  toFun p := ⟨flipY_E2 p.1, p.2⟩
  invFun p := ⟨flipY_E2 p.1, p.2⟩
  source := univ
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := trivial
  left_inv' p _ := by ext i; fin_cases i <;> simp
  right_inv' p _ := by ext i; fin_cases i <;> simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (flipY_E2.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousOn
  continuousOn_invFun := (flipY_E2.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousOn

lemma continuous_E2_coord (i : Fin 2) : Continuous (fun x : E2 => x i) :=
  (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous

lemma continuous_H2_coord (i : Fin 2) : Continuous (fun p : H2 => p.1 i) :=
  (continuous_E2_coord i).comp continuous_subtype_val

lemma flipY_mem_groupoid : flipY ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h1 : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ flipY ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' univ ∩ range (𝓡∂ 2)) := by
    refine flipY_E2.contDiff.contDiffOn.congr fun x hx => ?_
    rcases hx.2 with ⟨p, rfl⟩
    change (flipY ((𝓡∂ 2).symm ((𝓡∂ 2) p))).1 = flipY_E2 p.1
    rw [(𝓡∂ 2).left_inv]
    rfl
  exact ⟨h1, h1⟩

lemma det_flipY_E2 : LinearMap.det (flipY_E2.toContinuousLinearMap : E2 →ₗ[ℝ] E2) = -1 := by
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (flipY_E2.toContinuousLinearMap : E2 →ₗ[ℝ] E2) = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, flipY_E2, flipY_fun]
  rw [hM, Matrix.det_fin_two]
  norm_num

/-- The 180-degree rotation `(u, v) ↦ (2*t0 - u, -v)` on `{p : H2 | p.1 0 < 2*t0}`, with det `+1`. -/
noncomputable def flipXY_E2 (t0 : ℝ) (x : E2) : E2 := mkE2 (2 * t0 - x 0) (-(x 1))

lemma flipXY_E2_contDiff (t0 : ℝ) : ContDiff ℝ ∞ (flipXY_E2 t0) := by
  have h : flipXY_E2 t0 = fun x => mkE2 (2 * t0) 0 - x := by
    ext x i; fin_cases i <;> simp [flipXY_E2]
  rw [h]
  exact contDiff_const.sub contDiff_id

noncomputable def flipXY (t0 : ℝ) : OpenPartialHomeomorph H2 H2 where
  toFun p := ⟨mkE2 (max (2 * t0 - p.1 0) 0) (-(p.1 1)), le_max_right _ _⟩
  invFun p := ⟨mkE2 (max (2 * t0 - p.1 0) 0) (-(p.1 1)), le_max_right _ _⟩
  source := {p : H2 | 0 < p.1 0 ∧ p.1 0 < 2 * t0}
  target := {p : H2 | 0 < p.1 0 ∧ p.1 0 < 2 * t0}
  map_source' p hp := by
    change 0 < max (2 * t0 - p.1 0) 0 ∧ max (2 * t0 - p.1 0) 0 < 2 * t0
    have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp.2
    rw [max_eq_left hpos.le]
    exact ⟨hpos, by linarith [hp.1]⟩
  map_target' p hp := by
    change 0 < max (2 * t0 - p.1 0) 0 ∧ max (2 * t0 - p.1 0) 0 < 2 * t0
    have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp.2
    rw [max_eq_left hpos.le]
    exact ⟨hpos, by linarith [hp.1]⟩
  left_inv' p hp := by
    ext i
    have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp.2
    fin_cases i
    · change max (2 * t0 - max (2 * t0 - p.1 0) 0) 0 = p.1 0
      rw [max_eq_left hpos.le]
      have : 2 * t0 - (2 * t0 - p.1 0) = p.1 0 := by ring
      rw [this, max_eq_left hp.1.le]
    · change -(-(p.1 1)) = p.1 1
      ring
  right_inv' p hp := by
    ext i
    have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp.2
    fin_cases i
    · change max (2 * t0 - max (2 * t0 - p.1 0) 0) 0 = p.1 0
      rw [max_eq_left hpos.le]
      have : 2 * t0 - (2 * t0 - p.1 0) = p.1 0 := by ring
      rw [this, max_eq_left hp.1.le]
    · change -(-(p.1 1)) = p.1 1
      ring
  open_source :=
    (isOpen_lt continuous_const (continuous_H2_coord 0)).inter
      (isOpen_lt (continuous_H2_coord 0) continuous_const)
  open_target :=
    (isOpen_lt continuous_const (continuous_H2_coord 0)).inter
      (isOpen_lt (continuous_H2_coord 0) continuous_const)
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkE2.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.sub (continuous_H2_coord 0)).max continuous_const
    · exact (continuous_H2_coord 1).neg
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine continuous_mkE2.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.sub (continuous_H2_coord 0)).max continuous_const
    · exact (continuous_H2_coord 1).neg

lemma flipXY_mem_groupoid (t0 : ℝ) : flipXY t0 ∈ contDiffGroupoid ∞ (𝓡∂ 2) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h1 : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ flipXY t0 ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (flipXY t0).source ∩ range (𝓡∂ 2)) := by
    refine (flipXY_E2_contDiff t0).contDiffOn.congr fun x hx => ?_
    rcases hx.2 with ⟨p, rfl⟩
    have hp : p ∈ (flipXY t0).source := by
      have h := hx.1
      change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (flipXY t0).source at h
      rwa [(𝓡∂ 2).left_inv] at h
    change (flipXY t0 ((𝓡∂ 2).symm ((𝓡∂ 2) p))).1 = flipXY_E2 t0 p.1
    rw [(𝓡∂ 2).left_inv]
    ext i; fin_cases i
    · change max (2 * t0 - p.1 0) 0 = 2 * t0 - p.1 0
      exact max_eq_left (sub_pos.mpr hp.2).le
    · rfl
  exact ⟨h1, h1⟩

lemma det_neg_id_E2 : LinearMap.det ((-ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = 1 := by
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b ((-ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) =
      !![-1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply]
  rw [hM, Matrix.det_fin_two]
  norm_num

section ManifoldFoliation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H2 M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Transition map `(e'.extend (𝓡∂ 2)) ∘ (e.extend (𝓡∂ 2)).symm : E2 → E2`. -/
noncomputable def transMap (e e' : OpenPartialHomeomorph M H2) : E2 → E2 :=
  (e'.extend (𝓡∂ 2)) ∘ (e.extend (𝓡∂ 2)).symm

/-- Jacobian of transition map at `x` within `range (𝓡∂ 2)`. -/
noncomputable def transDeriv (e e' : OpenPartialHomeomorph M H2) (x : M) : E2 →L[ℝ] E2 :=
  fderivWithin ℝ (transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x)

lemma transMap_eq_comp (e e' : OpenPartialHomeomorph M H2) :
    transMap e e' = (𝓡∂ 2) ∘ (e.symm.trans e') ∘ (𝓡∂ 2).symm := by
  ext v; rfl

lemma transMap_contDiffOn {e e' : OpenPartialHomeomorph M H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContDiffOn ℝ ∞ (transMap e e')
      ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2)) := by
  have hcomp := IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  exact hcomp.1

lemma transMap_nhdsWithin {e e' : OpenPartialHomeomorph M H2} {x : M}
    (hx : x ∈ e.source ∩ e'.source) :
    ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2)) ∈
      𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x) := by
  have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source) :=
    (e.symm.trans e').open_source.preimage (𝓡∂ 2).continuous_symm
  have hmem : e.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source := by
    change (𝓡∂ 2).symm ((𝓡∂ 2) (e x)) ∈ (e.symm.trans e').source
    rw [(𝓡∂ 2).left_inv]
    refine ⟨e.map_source hx.1, ?_⟩
    change e.symm (e x) ∈ e'.source
    rw [e.left_inv hx.1]
    exact hx.2
  rw [inter_comm]
  exact inter_mem_nhdsWithin _ (hopen.mem_nhds hmem)

lemma trans_mem_maximalAtlas {e : OpenPartialHomeomorph M H2}
    {f : OpenPartialHomeomorph H2 H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hf : f ∈ contDiffGroupoid ∞ (𝓡∂ 2)) :
    e.trans f ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M := by
  intro e' he'
  have h1 := (contDiffGroupoid ∞ (𝓡∂ 2)).trans ((contDiffGroupoid ∞ (𝓡∂ 2)).symm hf) (he e' he').1
  have h2 := (contDiffGroupoid ∞ (𝓡∂ 2)).trans (he e' he').2 hf
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact h2

lemma transMap_hasFDerivWithinAt {e e' : OpenPartialHomeomorph M H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx : x ∈ e.source ∩ e'.source) :
    HasFDerivWithinAt (transMap e e') (transDeriv e e' x) (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) := by
  have hcd := transMap_contDiffOn he he'
  have hnhds := transMap_nhdsWithin hx
  have hmem : e.extend (𝓡∂ 2) x ∈ (𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2) :=
    mem_of_mem_nhdsWithin (mem_range_self (e x)) hnhds
  have hdiff : DifferentiableWithinAt ℝ (transMap e e')
      ((𝓡∂ 2).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :=
    (hcd.differentiableOn (by simp)) _ hmem
  have hdiff2 : DifferentiableWithinAt ℝ (transMap e e') (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) :=
    hdiff.mono_of_mem_nhdsWithin hnhds
  exact hdiff2.hasFDerivWithinAt

lemma transMap_mapsTo_range (e e' : OpenPartialHomeomorph M H2) :
    MapsTo (transMap e e') (range (𝓡∂ 2)) (range (𝓡∂ 2)) := by
  intro v _; exact mem_range_self _

lemma transMap_comp_eventuallyEq {e1 e2 e3 : OpenPartialHomeomorph M H2} {x : M}
    (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source) (hx3 : x ∈ e3.source) :
    (transMap e2 e3 ∘ transMap e1 e2) =ᶠ[𝓝[range (𝓡∂ 2)] (e1.extend (𝓡∂ 2) x)]
      transMap e1 e3 := by
  have h12 : ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) ∈
      𝓝[range (𝓡∂ 2)] (e1.extend (𝓡∂ 2) x) := transMap_nhdsWithin ⟨hx1, hx2⟩
  filter_upwards [h12] with v hv
  rcases hv.2 with ⟨p, rfl⟩
  have hp : p ∈ (e1.symm.trans e2).source := by
    have h := hv.1
    change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (e1.symm.trans e2).source at h
    rwa [(𝓡∂ 2).left_inv] at h
  have hp2 : e1.symm p ∈ e2.source := hp.2
  change (𝓡∂ 2) (e3 (e2.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e2 (e1.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p)))))))) =
    (𝓡∂ 2) (e3 (e1.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p))))
  rw [(𝓡∂ 2).left_inv, (𝓡∂ 2).left_inv, e2.left_inv hp2]

lemma transDeriv_comp {e1 e2 e3 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he3 : e3 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source) (hx3 : x ∈ e3.source) :
    (transDeriv e2 e3 x).comp (transDeriv e1 e2 x) = transDeriv e1 e3 x := by
  have h12 := transMap_hasFDerivWithinAt he1 he2 ⟨hx1, hx2⟩
  have h23 := transMap_hasFDerivWithinAt he2 he3 ⟨hx2, hx3⟩
  have h13 := transMap_hasFDerivWithinAt he1 he3 ⟨hx1, hx3⟩
  have hpt : transMap e1 e2 (e1.extend (𝓡∂ 2) x) = e2.extend (𝓡∂ 2) x := by
    change (𝓡∂ 2) (e2 (e1.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e1 x))))) = (𝓡∂ 2) (e2 x)
    rw [(𝓡∂ 2).left_inv, e1.left_inv hx1]
  rw [← hpt] at h23
  have hcomp := h23.comp (e1.extend (𝓡∂ 2) x) h12 (transMap_mapsTo_range e1 e2)
  have hcomp2 : HasFDerivWithinAt (transMap e1 e3) ((transDeriv e2 e3 x).comp (transDeriv e1 e2 x))
      (range (𝓡∂ 2)) (e1.extend (𝓡∂ 2) x) :=
    hcomp.congr_of_eventuallyEq (transMap_comp_eventuallyEq hx1 hx2 hx3).symm
      (by
        change (𝓡∂ 2) (e3 (e1.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e1 x))))) =
          (𝓡∂ 2) (e3 (e2.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e2 (e1.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e1 x)))))))))
        rw [(𝓡∂ 2).left_inv, e1.left_inv hx1, (𝓡∂ 2).left_inv, e2.left_inv hx2])
  exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn _ (mem_range_self _)).eq hcomp2 h13

lemma transDeriv_self {e : OpenPartialHomeomorph M H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) {x : M} (hx : x ∈ e.source) :
    transDeriv e e x = ContinuousLinearMap.id ℝ E2 := by
  have hself := transMap_hasFDerivWithinAt he he ⟨hx, hx⟩
  have hid : HasFDerivWithinAt (id : E2 → E2) (ContinuousLinearMap.id ℝ E2)
      (range (𝓡∂ 2)) (e.extend (𝓡∂ 2) x) := hasFDerivWithinAt_id _ _
  have hev : transMap e e =ᶠ[𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x)] id := by
    filter_upwards [transMap_nhdsWithin ⟨hx, hx⟩] with v hv
    rcases hv.2 with ⟨p, rfl⟩
    have hp : p ∈ (e.symm.trans e).source := by
      have h := hv.1
      change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (e.symm.trans e).source at h
      rwa [(𝓡∂ 2).left_inv] at h
    change (𝓡∂ 2) (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p)))) = (𝓡∂ 2) p
    rw [(𝓡∂ 2).left_inv, e.right_inv hp.1]
  have hid2 := hself.congr_of_eventuallyEq hev.symm (by
    change (𝓡∂ 2) (e x) = (𝓡∂ 2) (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e x)))))
    rw [(𝓡∂ 2).left_inv, e.left_inv hx])
  exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn _ (mem_range_self _)).eq hid2 hid

lemma det_transDeriv_comp {e1 e2 e3 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he3 : e3 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source) (hx3 : x ∈ e3.source) :
    LinearMap.det (transDeriv e1 e3 x : E2 →ₗ[ℝ] E2) =
      LinearMap.det (transDeriv e2 e3 x : E2 →ₗ[ℝ] E2) *
        LinearMap.det (transDeriv e1 e2 x : E2 →ₗ[ℝ] E2) := by
  rw [← transDeriv_comp he1 he2 he3 hx1 hx2 hx3]
  exact LinearMap.det_comp _ _

lemma det_transDeriv_mul_symm {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source) :
    LinearMap.det (transDeriv e2 e1 x : E2 →ₗ[ℝ] E2) *
      LinearMap.det (transDeriv e1 e2 x : E2 →ₗ[ℝ] E2) = 1 := by
  rw [← det_transDeriv_comp he1 he2 he1 hx1 hx2 hx1, transDeriv_self he1 hx1]
  exact LinearMap.det_id

lemma det_transDeriv_ne_zero {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source) :
    LinearMap.det (transDeriv e1 e2 x : E2 →ₗ[ℝ] E2) ≠ 0 := by
  intro h0
  have h1 := det_transDeriv_mul_symm he1 he2 hx1 hx2
  rw [h0, mul_zero] at h1
  norm_num at h1

lemma det_transDeriv_pos_symm {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    {x : M} (hx1 : x ∈ e1.source) (hx2 : x ∈ e2.source)
    (hpos : 0 < LinearMap.det (transDeriv e1 e2 x : E2 →ₗ[ℝ] E2)) :
    0 < LinearMap.det (transDeriv e2 e1 x : E2 →ₗ[ℝ] E2) := by
  have h1 := det_transDeriv_mul_symm he1 he2 hx1 hx2
  nlinarith

lemma continuousOn_det_transDeriv {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContinuousOn (fun x => LinearMap.det (transDeriv e1 e2 x : E2 →ₗ[ℝ] E2))
      (e1.source ∩ e2.source) := by
  have hcd := transMap_contDiffOn he1 he2
  have hcd1 : ContDiffOn ℝ 1 (transMap e1 e2)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := hcd.of_le (by simp)
  have hu : UniqueDiffOn ℝ ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := by
    have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source) :=
      (e1.symm.trans e2).open_source.preimage (𝓡∂ 2).continuous_symm
    rw [inter_comm]
    exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn).inter hopen
  have hcf : ContinuousOn (fderivWithin ℝ (transMap e1 e2)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)))
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) :=
    hcd1.continuousOn_fderivWithin hu le_rfl
  have hmaps : MapsTo (e1.extend (𝓡∂ 2)) (e1.source ∩ e2.source)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := by
    intro x hx
    refine ⟨?_, mem_range_self _⟩
    change (𝓡∂ 2).symm ((𝓡∂ 2) (e1 x)) ∈ (e1.symm.trans e2).source
    rw [(𝓡∂ 2).left_inv]
    refine ⟨e1.map_source hx.1, ?_⟩
    change e1.symm (e1 x) ∈ e2.source
    rw [e1.left_inv hx.1]
    exact hx.2
  have hcext : ContinuousOn (e1.extend (𝓡∂ 2)) (e1.source ∩ e2.source) :=
    (𝓡∂ 2).continuous.comp_continuousOn (e1.continuousOn.mono inter_subset_left)
  have hcf_M : ContinuousOn (fun x => transDeriv e1 e2 x) (e1.source ∩ e2.source) := by
    refine (hcf.comp hcext hmaps).congr fun x hx => ?_
    unfold transDeriv
    have h1 := transMap_hasFDerivWithinAt he1 he2 hx
    have hnhds := transMap_nhdsWithin hx
    have h2 : HasFDerivWithinAt (transMap e1 e2) (transDeriv e1 e2 x)
        ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) (e1.extend (𝓡∂ 2) x) :=
      h1.mono inter_subset_right
    exact (h2.fderivWithin (hu _ (hmaps hx))).symm
  -- det on E2 →L[ℝ] E2 is continuous (polynomial in matrix entries)
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_cont : Continuous (fun L : E2 →L[ℝ] E2 => LinearMap.det (L : E2 →ₗ[ℝ] E2)) := by
    have heq : (fun L : E2 →L[ℝ] E2 => LinearMap.det (L : E2 →ₗ[ℝ] E2)) =
        fun L => (L (b 0) 0) * (L (b 1) 1) - (L (b 0) 1) * (L (b 1) 0) := by
      ext L
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      simp [b, LinearMap.toMatrix_apply, mul_comm]
    rw [heq]
    have hc00 : Continuous (fun L : E2 →L[ℝ] E2 => L (b 0) 0) :=
      (continuous_E2_coord 0).comp (ContinuousLinearMap.apply ℝ E2 (b 0) |>.continuous)
    have hc11 : Continuous (fun L : E2 →L[ℝ] E2 => L (b 1) 1) :=
      (continuous_E2_coord 1).comp (ContinuousLinearMap.apply ℝ E2 (b 1) |>.continuous)
    have hc01 : Continuous (fun L : E2 →L[ℝ] E2 => L (b 0) 1) :=
      (continuous_E2_coord 1).comp (ContinuousLinearMap.apply ℝ E2 (b 0) |>.continuous)
    have hc10 : Continuous (fun L : E2 →L[ℝ] E2 => L (b 1) 0) :=
      (continuous_E2_coord 0).comp (ContinuousLinearMap.apply ℝ E2 (b 1) |>.continuous)
    exact (hc00.mul hc11).sub (hc01.mul hc10)
  exact hdet_cont.comp_continuousOn hcf_M

lemma transDeriv_flipY {e : OpenPartialHomeomorph M H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) {x : M} (hx : x ∈ e.source) :
    transDeriv e (e.trans flipY) x = flipY_E2.toContinuousLinearMap := by
  have he' : e.trans flipY ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas he flipY_mem_groupoid
  have hx' : x ∈ (e.trans flipY).source := ⟨hx, trivial⟩
  have h1 := transMap_hasFDerivWithinAt he he' ⟨hx, hx'⟩
  have h2 : HasFDerivWithinAt flipY_E2 flipY_E2.toContinuousLinearMap (range (𝓡∂ 2))
      (e.extend (𝓡∂ 2) x) := flipY_E2.hasFDerivAt.hasFDerivWithinAt
  have hev : transMap e (e.trans flipY) =ᶠ[𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x)] flipY_E2 := by
    filter_upwards [transMap_nhdsWithin ⟨hx, hx'⟩] with v hv
    rcases hv.2 with ⟨p, rfl⟩
    have hp : p ∈ (e.symm.trans (e.trans flipY)).source := by
      have h := hv.1
      change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (e.symm.trans (e.trans flipY)).source at h
      rwa [(𝓡∂ 2).left_inv] at h
    change (flipY (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p))))).1 = flipY_E2 p.1
    rw [(𝓡∂ 2).left_inv, e.right_inv hp.1]
    rfl
  have h2' := h1.congr_of_eventuallyEq hev.symm (by
    change flipY_E2 (e x).1 = (flipY (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e x)))))).1
    rw [(𝓡∂ 2).left_inv, e.left_inv hx]; rfl)
  exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn _ (mem_range_self _)).eq h2' h2

lemma transDeriv_flipXY {e : OpenPartialHomeomorph M H2}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) {t0 : ℝ} {x : M}
    (hx : x ∈ e.source) (hxt : e x ∈ (flipXY t0).source) :
    transDeriv e (e.trans (flipXY t0)) x = -ContinuousLinearMap.id ℝ E2 := by
  have he' : e.trans (flipXY t0) ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas he (flipXY_mem_groupoid t0)
  have hx' : x ∈ (e.trans (flipXY t0)).source := ⟨hx, hxt⟩
  have h1 := transMap_hasFDerivWithinAt he he' ⟨hx, hx'⟩
  have h2 : HasFDerivWithinAt (flipXY_E2 t0) (-ContinuousLinearMap.id ℝ E2) (range (𝓡∂ 2))
      (e.extend (𝓡∂ 2) x) := by
    have hfun : flipXY_E2 t0 = fun v => mkE2 (2 * t0) 0 + (-ContinuousLinearMap.id ℝ E2) v := by
      ext v i; fin_cases i <;> simp [flipXY_E2] <;> ring
    rw [hfun]
    exact ((-ContinuousLinearMap.id ℝ E2).hasFDerivAt.const_add (mkE2 (2 * t0) 0)).hasFDerivWithinAt
  have hev : transMap e (e.trans (flipXY t0)) =ᶠ[𝓝[range (𝓡∂ 2)] (e.extend (𝓡∂ 2) x)] flipXY_E2 t0 := by
    filter_upwards [transMap_nhdsWithin ⟨hx, hx'⟩] with v hv
    rcases hv.2 with ⟨p, rfl⟩
    have hp : p ∈ (e.symm.trans (e.trans (flipXY t0))).source := by
      have h := hv.1
      change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (e.symm.trans (e.trans (flipXY t0))).source at h
      rwa [(𝓡∂ 2).left_inv] at h
    have hp_src : p ∈ (flipXY t0).source := by
      have h := hp.2.2
      change e (e.symm p) ∈ (flipXY t0).source at h
      rwa [e.right_inv hp.1] at h
    change (flipXY t0 (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p))))).1 = flipXY_E2 t0 p.1
    rw [(𝓡∂ 2).left_inv, e.right_inv hp.1]
    ext i; fin_cases i
    · change max (2 * t0 - p.1 0) 0 = 2 * t0 - p.1 0
      exact max_eq_left (sub_pos.mpr hp_src.2).le
    · rfl
  have h2' := h1.congr_of_eventuallyEq hev.symm (by
    change flipXY_E2 t0 (e x).1 = (flipXY t0 (e (e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (e x)))))).1
    rw [(𝓡∂ 2).left_inv, e.left_inv hx]
    ext i; fin_cases i
    · change 2 * t0 - (e x).1 0 = max (2 * t0 - (e x).1 0) 0
      exact (max_eq_left (sub_pos.mpr hxt.2).le).symm
    · rfl)
  exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn _ (mem_range_self _)).eq h2' h2

/-- A positively oriented foliated box chart with respect to an oriented atlas `A`. -/
structure FBox (A : Set (OpenPartialHomeomorph M H2)) (r : Setoid M) where
  e : OpenPartialHomeomorph M H2
  he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  htarget : e.target = {p : H2 | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d}
  hplaque : ∀ y ∈ e.source, ∀ z ∈ e.source, (e y).1 0 = (e z).1 0 → r y z
  hpos : ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
    0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2)

lemma isOpen_box_H2 (a b c d : ℝ) :
    IsOpen ({p : H2 | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d}) :=
  (isOpen_Ioo.preimage (continuous_H2_coord 0)).inter (isOpen_Ioo.preimage (continuous_H2_coord 1))

lemma isPreconnected_box_H2 (a b c d : ℝ) :
    IsPreconnected ({p : H2 | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d}) := by
  have hconv : Convex ℝ ({v : E2 | 0 ≤ v 0 ∧ v 0 ∈ Ioo a b ∧ v 1 ∈ Ioo c d}) := by
    intro x hx y hy s t hs ht hst
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change 0 ≤ s * x 0 + t * y 0; nlinarith [hx.1, hy.1]
    · change a < s * x 0 + t * y 0
      have h1 : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · nlinarith [hy.2.1.1]
      · nlinarith [hx.2.1.1, hy.2.1.1]
    · change s * x 0 + t * y 0 < b
      have h1 : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · nlinarith [hy.2.1.2]
      · nlinarith [hx.2.1.2, hy.2.1.2]
    · change c < s * x 1 + t * y 1
      have h1 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · nlinarith [hy.2.2.1]
      · nlinarith [hx.2.2.1, hy.2.2.1]
    · change s * x 1 + t * y 1 < d
      have h1 : s * d + t * d = d := by rw [← add_mul, hst, one_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · nlinarith [hy.2.2.2]
      · nlinarith [hx.2.2.2, hy.2.2.2]
  have himg : (𝓡∂ 2).symm '' ({v : E2 | 0 ≤ v 0 ∧ v 0 ∈ Ioo a b ∧ v 1 ∈ Ioo c d}) =
      {p : H2 | p.1 0 ∈ Ioo a b ∧ p.1 1 ∈ Ioo c d} := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h0 : ((𝓡∂ 2).symm v).1 0 = v 0 := by
        simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hv.1]
      have h1 : ((𝓡∂ 2).symm v).1 1 = v 1 := by
        simp [modelWithCornersEuclideanHalfSpace_symm_apply]
      exact ⟨by rw [h0]; exact hv.2.1, by rw [h1]; exact hv.2.2⟩
    · intro hp
      exact ⟨p.1, ⟨p.2, hp.1, hp.2⟩, (𝓡∂ 2).left_inv p⟩
  rw [← himg]
  exact hconv.isPreconnected.image _ (𝓡∂ 2).continuous_symm.continuousOn

lemma FBox.det_pos {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source) :
    0 < LinearMap.det (transDeriv B1.e B2.e x : E2 →ₗ[ℝ] E2) := by
  obtain ⟨eA, heA, hxA⟩ := hA_cov x
  have h1 := B1.hpos eA heA x ⟨hx1, hxA⟩
  have h2 := B2.hpos eA heA x ⟨hx2, hxA⟩
  have h2s := det_transDeriv_pos_symm B2.he (hA_sub heA) hx2 hxA h2
  rw [det_transDeriv_comp B1.he (hA_sub heA) B2.he hx1 hxA hx2]
  exact mul_pos h2s h1

/-- Shrink an `FBox` to a smaller box contained inside an open subset `U`. -/
noncomputable def FBox.shrink {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) {a' b' c' d' : ℝ}
    (ha : B.a ≤ a') (hb : b' ≤ B.b) (hc : B.c ≤ c') (hd : d' ≤ B.d) :
    FBox A r where
  e := B.e.trans (OpenPartialHomeomorph.ofSet {p : H2 | p.1 0 ∈ Ioo a' b' ∧ p.1 1 ∈ Ioo c' d'}
    (isOpen_box_H2 a' b' c' d'))
  he := trans_mem_maximalAtlas B.he (ofSet_mem_contDiffGroupoid (isOpen_box_H2 a' b' c' d'))
  a := a'
  b := b'
  c := c'
  d := d'
  htarget := by
    let S : Set H2 := {p : H2 | p.1 0 ∈ Ioo a' b' ∧ p.1 1 ∈ Ioo c' d'}
    have hS_sub : S ⊆ B.e.target := by
      intro p hp
      rw [B.htarget]
      exact ⟨⟨lt_of_le_of_lt ha hp.1.1, lt_of_lt_of_le hp.1.2 hb⟩,
        ⟨lt_of_le_of_lt hc hp.2.1, lt_of_lt_of_le hp.2.2 hd⟩⟩
    rw [OpenPartialHomeomorph.trans_target]
    ext p
    simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply]
    exact ⟨fun h => h.1, fun hp => ⟨hp, hS_sub hp⟩⟩
  hplaque := fun y hy z hz hyz => B.hplaque y hy.1 z hz.1 hyz
  hpos := fun eA heA x hx => B.hpos eA heA x ⟨hx.1.1, hx.2⟩

lemma FBox.shrink_source {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) {a' b' c' d' : ℝ}
    (ha : B.a ≤ a') (hb : b' ≤ B.b) (hc : B.c ≤ c') (hd : d' ≤ B.d) (x : M) :
    x ∈ (B.shrink ha hb hc hd).e.source ↔
      x ∈ B.e.source ∧ (B.e x).1 0 ∈ Ioo a' b' ∧ (B.e x).1 1 ∈ Ioo c' d' :=
  Iff.rfl

lemma FBox.shrink_apply {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) {a' b' c' d' : ℝ}
    (ha : B.a ≤ a') (hb : b' ≤ B.b) (hc : B.c ≤ c') (hd : d' ≤ B.d) (x : M) :
    (B.shrink ha hb hc hd).e x = B.e x := rfl

lemma FBox.shrink_symm_apply {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) {a' b' c' d' : ℝ}
    (ha : B.a ≤ a') (hb : b' ≤ B.b) (hc : B.c ≤ c') (hd : d' ≤ B.d) (p : H2) :
    (B.shrink ha hb hc hd).e.symm p = B.e.symm p := rfl

lemma isOpen_H2_exists_ball {W : Set H2} (hW : IsOpen W) {p : H2} (hp : p ∈ W) :
    ∃ ε > 0, ∀ q : H2, dist q.1 p.1 < ε → q ∈ W := by
  rw [isOpen_induced_iff] at hW
  rcases hW with ⟨V, hV, rfl⟩
  rw [Metric.isOpen_iff] at hV
  obtain ⟨ε, hεpos, hball⟩ := hV p.1 hp
  exact ⟨ε, hεpos, fun q hq => hball hq⟩

/-- Given an open neighborhood `U` of `x` inside `B.e.source`, shrink `B` into a box around `x`
contained in `U`. -/
lemma FBox.exists_shrink_subset {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) {x : M} {U : Set M} (hx : x ∈ B.e.source) (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ B' : FBox A r, x ∈ B'.e.source ∧ B'.e.source ⊆ U ∧ B'.e.source ⊆ B.e.source ∧
      (∀ y, B'.e y = B.e y) ∧ (∀ p, B'.e.symm p = B.e.symm p) := by
  have hopen_tgt : IsOpen (B.e '' (B.e.source ∩ U)) :=
    (B.e.isOpen_image_iff_of_subset_source inter_subset_left).mpr (B.e.open_source.inter hU)
  have hmem_tgt : B.e x ∈ B.e '' (B.e.source ∩ U) := ⟨x, ⟨hx, hxU⟩, rfl⟩
  obtain ⟨ε, hεpos, hball⟩ := isOpen_H2_exists_ball hopen_tgt hmem_tgt
  have hx_tgt : B.e x ∈ B.e.target := B.e.map_source hx
  rw [B.htarget] at hx_tgt
  let δ := min (ε / 2) (min (min ((B.e x).1 0 - B.a) (B.b - (B.e x).1 0))
    (min ((B.e x).1 1 - B.c) (B.d - (B.e x).1 1)))
  have hδpos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨by linarith, ⟨⟨by linarith [hx_tgt.1.1], by linarith [hx_tgt.1.2]⟩,
      ⟨by linarith [hx_tgt.2.1], by linarith [hx_tgt.2.2]⟩⟩⟩
  let a' := (B.e x).1 0 - δ
  let b' := (B.e x).1 0 + δ
  let c' := (B.e x).1 1 - δ
  let d' := (B.e x).1 1 + δ
  have ha : B.a ≤ a' := by
    have : δ ≤ (B.e x).1 0 - B.a := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    dsimp [a']; linarith
  have hb : b' ≤ B.b := by
    have : δ ≤ B.b - (B.e x).1 0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    dsimp [b']; linarith
  have hc : B.c ≤ c' := by
    have : δ ≤ (B.e x).1 1 - B.c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [c']; linarith
  have hd : d' ≤ B.d := by
    have : δ ≤ B.d - (B.e x).1 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [d']; linarith
  let B' := B.shrink ha hb hc hd
  refine ⟨B', ⟨hx, ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩,
    ⟨by dsimp [c']; linarith, by dsimp [d']; linarith⟩⟩, ?_, fun _ h => h.1,
    fun _ => rfl, fun _ => rfl⟩
  intro y hy
  have hdist : dist (B.e y).1 (B.e x).1 < ε := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have h0 : |((B.e y).1 0) - ((B.e x).1 0)| < δ := by
      have ha1 : a' < (B.e y).1 0 := hy.2.1.1
      have hb1 : (B.e y).1 0 < b' := hy.2.1.2
      dsimp [a', b'] at ha1 hb1
      rw [abs_lt]; constructor <;> linarith
    have h1 : |((B.e y).1 1) - ((B.e x).1 1)| < δ := by
      have hc1 : c' < (B.e y).1 1 := hy.2.2.1
      have hd1 : (B.e y).1 1 < d' := hy.2.2.2
      dsimp [c', d'] at hc1 hd1
      rw [abs_lt]; constructor <;> linarith
    have hd_half : δ ≤ ε / 2 := min_le_left _ _
    have hsq0 : dist ((B.e y).1 0) ((B.e x).1 0) ^ 2 < δ ^ 2 := by
      rw [Real.dist_eq]; nlinarith [abs_nonneg (((B.e y).1 0) - ((B.e x).1 0)), sq_abs (((B.e y).1 0) - ((B.e x).1 0))]
    have hsq1 : dist ((B.e y).1 1) ((B.e x).1 1) ^ 2 < δ ^ 2 := by
      rw [Real.dist_eq]; nlinarith [abs_nonneg (((B.e y).1 1) - ((B.e x).1 1)), sq_abs (((B.e y).1 1) - ((B.e x).1 1))]
    have hsum : dist ((B.e y).1 0) ((B.e x).1 0) ^ 2 + dist ((B.e y).1 1) ((B.e x).1 1) ^ 2 < ε ^ 2 := by
      nlinarith
    exact Real.sqrt_lt' hεpos |>.mpr hsum
  obtain ⟨z, ⟨hzB, hzU⟩, hzeq⟩ := hball (B.e y) hdist
  have : y = z := B.e.injOn hy.1 hzB hzeq.symm
  rwa [this]

/-- Existence of a positively oriented foliated box around every point `x : M`. -/
lemma exists_FBox_at {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r) (x : M) :
    ∃ B : FBox A r, x ∈ B.e.source := by
  obtain ⟨e0, he0, hx0, ⟨a0, b0, c0, d0, htgt0⟩, hpl0⟩ := hFol x
  obtain ⟨eA, heA, hxA⟩ := hA_cov x
  have hopen_tgt : IsOpen (e0 '' (e0.source ∩ eA.source)) :=
    (e0.isOpen_image_iff_of_subset_source inter_subset_left).mpr (e0.open_source.inter eA.open_source)
  have hmem_tgt : e0 x ∈ e0 '' (e0.source ∩ eA.source) := ⟨x, ⟨hx0, hxA⟩, rfl⟩
  obtain ⟨ε, hεpos, hball⟩ := isOpen_H2_exists_ball hopen_tgt hmem_tgt
  have hx_tgt : e0 x ∈ e0.target := e0.map_source hx0
  rw [htgt0] at hx_tgt
  let δ := min (ε / 2) (min (min ((e0 x).1 0 - a0) (b0 - (e0 x).1 0))
    (min ((e0 x).1 1 - c0) (d0 - (e0 x).1 1)))
  have hδpos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨by linarith, ⟨⟨by linarith [hx_tgt.1.1], by linarith [hx_tgt.1.2]⟩,
      ⟨by linarith [hx_tgt.2.1], by linarith [hx_tgt.2.2]⟩⟩⟩
  let a1 := (e0 x).1 0 - δ
  let b1 := (e0 x).1 0 + δ
  let c1 := (e0 x).1 1 - δ
  let d1 := (e0 x).1 1 + δ
  let S : Set H2 := {p : H2 | p.1 0 ∈ Ioo a1 b1 ∧ p.1 1 ∈ Ioo c1 d1}
  have hS_open : IsOpen S := isOpen_box_H2 a1 b1 c1 d1
  have hS_sub : S ⊆ e0.target := by
    intro p hp
    rw [htgt0]
    have ha : a0 ≤ a1 := by
      have : δ ≤ (e0 x).1 0 - a0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      dsimp [a1]; linarith
    have hb : b1 ≤ b0 := by
      have : δ ≤ b0 - (e0 x).1 0 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      dsimp [b1]; linarith
    have hc : c0 ≤ c1 := by
      have : δ ≤ (e0 x).1 1 - c0 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp [c1]; linarith
    have hd : d1 ≤ d0 := by
      have : δ ≤ d0 - (e0 x).1 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      dsimp [d1]; linarith
    exact ⟨⟨lt_of_le_of_lt ha hp.1.1, lt_of_lt_of_le hp.1.2 hb⟩,
      ⟨lt_of_le_of_lt hc hp.2.1, lt_of_lt_of_le hp.2.2 hd⟩⟩
  let e1 : OpenPartialHomeomorph M H2 := e0.trans (OpenPartialHomeomorph.ofSet S hS_open)
  have he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas he0 (ofSet_mem_contDiffGroupoid hS_open)
  have he1_tgt : e1.target = S := by
    rw [OpenPartialHomeomorph.trans_target]
    ext p
    simp only [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply]
    exact ⟨fun h => h.1, fun hp => ⟨hp, hS_sub hp⟩⟩
  have he1_sub_eA : e1.source ⊆ eA.source := by
    intro y hy
    have hdist : dist (e0 y).1 (e0 x).1 < ε := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have h0 : |((e0 y).1 0) - ((e0 x).1 0)| < δ := by
        have ha1 : a1 < (e0 y).1 0 := hy.2.1.1
        have hb1 : (e0 y).1 0 < b1 := hy.2.1.2
        dsimp [a1, b1] at ha1 hb1
        rw [abs_lt]; constructor <;> linarith
      have h1 : |((e0 y).1 1) - ((e0 x).1 1)| < δ := by
        have hc1 : c1 < (e0 y).1 1 := hy.2.2.1
        have hd1 : (e0 y).1 1 < d1 := hy.2.2.2
        dsimp [c1, d1] at hc1 hd1
        rw [abs_lt]; constructor <;> linarith
      have hd_half : δ ≤ ε / 2 := min_le_left _ _
      have hsq0 : dist ((e0 y).1 0) ((e0 x).1 0) ^ 2 < δ ^ 2 := by
        rw [Real.dist_eq]; nlinarith [abs_nonneg (((e0 y).1 0) - ((e0 x).1 0)), sq_abs (((e0 y).1 0) - ((e0 x).1 0))]
      have hsq1 : dist ((e0 y).1 1) ((e0 x).1 1) ^ 2 < δ ^ 2 := by
        rw [Real.dist_eq]; nlinarith [abs_nonneg (((e0 y).1 1) - ((e0 x).1 1)), sq_abs (((e0 y).1 1) - ((e0 x).1 1))]
      exact Real.sqrt_lt' hεpos |>.mpr (by nlinarith)
    obtain ⟨z, ⟨hz0, hzA⟩, hzeq⟩ := hball (e0 y) hdist
    have : y = z := e0.injOn hy.1 hz0 hzeq.symm
    rwa [this]
  have hx1 : x ∈ e1.source := ⟨hx0, ⟨by dsimp [a1]; linarith, by dsimp [b1]; linarith⟩,
    ⟨by dsimp [c1]; linarith, by dsimp [d1]; linarith⟩⟩
  have hpre_src : IsPreconnected e1.source := by
    have : e1.source = e1.symm '' e1.target := (e1.symm_image_target_eq_source).symm
    rw [this, he1_tgt]
    exact (isPreconnected_box_H2 a1 b1 c1 d1).image _ (e1.continuousOn_invFun.mono (by rw [he1_tgt]))
  have hdet_cont : ContinuousOn (fun y => LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2)) e1.source :=
    (continuousOn_det_transDeriv he1 (hA_sub heA)).mono (fun y hy => ⟨hy, he1_sub_eA hy⟩)
  have hdet_ne : ∀ y ∈ e1.source, LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2) ≠ 0 :=
    fun y hy => det_transDeriv_ne_zero he1 (hA_sub heA) hy (he1_sub_eA hy)
  rcases lt_or_gt_of_ne (hdet_ne x hx1) with hneg | hpos
  · let e2 := e1.trans flipY
    have he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
      trans_mem_maximalAtlas he1 flipY_mem_groupoid
    have he2_src : e2.source = e1.source := by ext y; simp [e2, flipY]
    have he2_tgt : e2.target = {p : H2 | p.1 0 ∈ Ioo a1 b1 ∧ p.1 1 ∈ Ioo (-d1) (-c1)} := by
      ext p
      change (p ∈ univ ∧ (⟨flipY_E2 p.1, p.2⟩ : H2) ∈ e1.target) ↔ _
      rw [he1_tgt]
      change (p ∈ univ ∧ ((p.1 0 ∈ Ioo a1 b1) ∧ (-(p.1 1) ∈ Ioo c1 d1))) ↔
        (p.1 0 ∈ Ioo a1 b1 ∧ p.1 1 ∈ Ioo (-d1) (-c1))
      simp only [mem_univ, true_and, mem_Ioo]
      constructor
      · rintro ⟨h1, h2a, h2b⟩; exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2a, h2b⟩; exact ⟨h1, by linarith, by linarith⟩
    have hall_neg : ∀ y ∈ e1.source, LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2) < 0 := by
      intro y hy
      by_contra hge; push Not at hge
      have hpos_y : 0 < LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2) :=
        lt_of_le_of_ne hge (hdet_ne y hy).symm
      have h0mem : (0 : ℝ) ∈ (fun z => LinearMap.det (transDeriv e1 eA z : E2 →ₗ[ℝ] E2)) '' e1.source :=
        hpre_src.intermediate_value hx1 hy hdet_cont ⟨hneg.le, hpos_y.le⟩
      rcases h0mem with ⟨z, hz, hz0⟩
      exact hdet_ne z hz hz0
    refine ⟨⟨e2, he2, a1, b1, -d1, -c1, he2_tgt, ?_, ?_⟩, by rwa [he2_src]⟩
    · intro y hy z hz hyz
      rw [he2_src] at hy hz
      exact hpl0 y hy.1 z hz.1 hyz
    · intro e' he' y hy
      have hy1 : y ∈ e1.source := by rw [← he2_src]; exact hy.1
      have hyA : y ∈ eA.source := he1_sub_eA hy1
      have hflip_det : LinearMap.det (transDeriv e1 e2 y : E2 →ₗ[ℝ] E2) = -1 := by
        rw [transDeriv_flipY he1 hy1, det_flipY_E2]
      have hflip_symm : LinearMap.det (transDeriv e2 e1 y : E2 →ₗ[ℝ] E2) = -1 := by
        have hmul := det_transDeriv_mul_symm he1 he2 hy1 hy.1
        rw [hflip_det] at hmul; linarith
      have h2A : 0 < LinearMap.det (transDeriv e2 eA y : E2 →ₗ[ℝ] E2) := by
        rw [det_transDeriv_comp he2 he1 (hA_sub heA) hy.1 hy1 hyA, hflip_symm]
        have := hall_neg y hy1; nlinarith
      rw [det_transDeriv_comp he2 (hA_sub heA) (hA_sub he') hy.1 hyA hy.2]
      exact mul_pos (hA_pos eA heA e' he' y ⟨hyA, hy.2⟩) h2A
  · have hall_pos : ∀ y ∈ e1.source, 0 < LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2) := by
      intro y hy
      by_contra hle; push Not at hle
      have hneg_y : LinearMap.det (transDeriv e1 eA y : E2 →ₗ[ℝ] E2) < 0 :=
        lt_of_le_of_ne hle (hdet_ne y hy)
      have h0mem : (0 : ℝ) ∈ (fun z => LinearMap.det (transDeriv e1 eA z : E2 →ₗ[ℝ] E2)) '' e1.source :=
        hpre_src.intermediate_value hy hx1 hdet_cont ⟨hneg_y.le, hpos.le⟩
      rcases h0mem with ⟨z, hz, hz0⟩
      exact hdet_ne z hz hz0
    refine ⟨⟨e1, he1, a1, b1, c1, d1, he1_tgt, ?_, ?_⟩, hx1⟩
    · intro y hy z hz hyz
      exact hpl0 y hy.1 z hz.1 hyz
    · intro e' he' y hy
      have hyA : y ∈ eA.source := he1_sub_eA hy.1
      rw [det_transDeriv_comp he1 (hA_sub heA) (hA_sub he') hy.1 hyA hy.2]
      exact mul_pos (hA_pos eA heA e' he' y ⟨hyA, hy.2⟩) (hall_pos y hy.1)

/-- Flipping both coordinates of an interior `FBox` preserves positive orientation. -/
noncomputable def FBox.flipBoth {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (B : FBox A r) (t0 : ℝ) (ha0 : 0 ≤ B.a) (hb0 : B.b ≤ 2 * t0) :
    FBox A r := by
  let e' := B.e.trans (flipXY t0)
  have he' : e' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    trans_mem_maximalAtlas B.he (flipXY_mem_groupoid t0)
  have hsub_src : B.e.target ⊆ (flipXY t0).source := by
    intro p hp
    rw [B.htarget] at hp
    exact ⟨lt_of_le_of_lt ha0 hp.1.1, lt_of_lt_of_le hp.1.2 hb0⟩
  have he'_src : e'.source = B.e.source := by
    ext y
    exact ⟨fun h => h.1, fun hy => ⟨hy, hsub_src (B.e.map_source hy)⟩⟩
  have he'_tgt : e'.target = {p : H2 | p.1 0 ∈ Ioo (2 * t0 - B.b) (2 * t0 - B.a) ∧ p.1 1 ∈ Ioo (-B.d) (-B.c)} := by
    rw [OpenPartialHomeomorph.trans_target]
    ext p
    simp only [mem_inter_iff, mem_preimage, B.htarget, mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨hp0, hp2⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
      have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp2
      change B.a < max (2 * t0 - p.1 0) 0 at h1
      change max (2 * t0 - p.1 0) 0 < B.b at h2
      rw [max_eq_left hpos.le] at h1 h2
      change B.c < -p.1 1 at h3
      change -p.1 1 < B.d at h4
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hp0 : 0 < p.1 0 := by linarith
      have hp2 : p.1 0 < 2 * t0 := by linarith
      have hpos : 0 < 2 * t0 - p.1 0 := sub_pos.mpr hp2
      refine ⟨⟨hp0, hp2⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · change B.a < max (2 * t0 - p.1 0) 0; rw [max_eq_left hpos.le]; linarith
      · change max (2 * t0 - p.1 0) 0 < B.b; rw [max_eq_left hpos.le]; linarith
      · change B.c < -p.1 1; linarith
      · change -p.1 1 < B.d; linarith
  refine ⟨e', he', 2 * t0 - B.b, 2 * t0 - B.a, -B.d, -B.c, he'_tgt, ?_, ?_⟩
  · intro y hy z hz hyz
    rw [he'_src] at hy hz
    have hy_t := hsub_src (B.e.map_source hy)
    have hz_t := hsub_src (B.e.map_source hz)
    change max (2 * t0 - (B.e y).1 0) 0 = max (2 * t0 - (B.e z).1 0) 0 at hyz
    rw [max_eq_left (sub_pos.mpr hy_t.2).le, max_eq_left (sub_pos.mpr hz_t.2).le] at hyz
    exact B.hplaque y hy z hz (by linarith)
  · intro eA heA y hy
    have hyB : y ∈ B.e.source := by rw [← he'_src]; exact hy.1
    have hdet_fl : LinearMap.det (transDeriv B.e e' y : E2 →ₗ[ℝ] E2) = 1 := by
      rw [transDeriv_flipXY B.he hyB (hsub_src (B.e.map_source hyB)), det_neg_id_E2]
    have hdet_fls : LinearMap.det (transDeriv e' B.e y : E2 →ₗ[ℝ] E2) = 1 := by
      have hmul := det_transDeriv_mul_symm B.he he' hyB hy.1
      rw [hdet_fl] at hmul; linarith
    rw [det_transDeriv_comp he' B.he (hA_sub heA) hy.1 hyB hy.2, hdet_fls, mul_one]
    exact B.hpos eA heA y ⟨hyB, hy.2⟩

/-- Plaques in an `FBox` are open in the leaf topology when every leaf is homeomorphic to `Circle`. -/
lemma isOpen_plaque_in_leaf {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) {x : M} (hx : x ∈ B.e.source) :
    IsOpen ({y : {z : M | r x z} | y.1 ∈ B.e.source ∧ (B.e y.1).1 0 = (B.e x).1 0}) := by
  obtain ⟨φ⟩ := hLeaf x
  set t0 := (B.e x).1 0
  have ht0_nonneg : 0 ≤ t0 := (B.e x).2
  have ht0_mem : t0 ∈ Ioo B.a B.b := by
    have := B.e.map_source hx; rw [B.htarget] at this; exact this.1
  let γ : ℝ → {z : M | r x z} := fun s =>
    if hs : s ∈ Ioo B.c B.d then
      ⟨B.e.symm (mkH2 t0 s ht0_nonneg), by
        have hmem_tgt : mkH2 t0 s ht0_nonneg ∈ B.e.target := by
          rw [B.htarget]; exact ⟨ht0_mem, hs⟩
        have hsrc : B.e.symm (mkH2 t0 s ht0_nonneg) ∈ B.e.source := B.e.map_target hmem_tgt
        have h0 : (B.e (B.e.symm (mkH2 t0 s ht0_nonneg))).1 0 = t0 := by
          rw [B.e.right_inv hmem_tgt]; rfl
        exact B.hplaque x hx _ hsrc h0.symm⟩
    else ⟨x, Setoid.refl x⟩
  have hγ_cont : ContinuousOn γ (Ioo B.c B.d) := by
    have hcont1 : ContinuousOn (fun s : ℝ => B.e.symm (mkH2 t0 s ht0_nonneg)) (Ioo B.c B.d) := by
      refine B.e.continuousOn_invFun.comp ?_ ?_
      · refine Continuous.continuousOn ?_
        exact Continuous.subtype_mk (continuous_mkE2.comp (continuous_const.prodMk continuous_id)) _
      · intro s hs; rw [B.htarget]; exact ⟨ht0_mem, hs⟩
    have hcont2 : ContinuousOn (fun s => (γ s).1) (Ioo B.c B.d) := by
      refine hcont1.congr fun s hs => ?_
      simp only [γ, dif_pos hs]
    exact continuousOn_iff_continuous_restrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hcont2) _)
  have hγ_inj : InjOn γ (Ioo B.c B.d) := by
    intro s1 hs1 s2 hs2 hEq
    have hEq1 : (γ s1).1 = (γ s2).1 := congrArg Subtype.val hEq
    simp only [γ, dif_pos hs1, dif_pos hs2] at hEq1
    have h1 : mkH2 t0 s1 ht0_nonneg ∈ B.e.target := by rw [B.htarget]; exact ⟨ht0_mem, hs1⟩
    have h2 : mkH2 t0 s2 ht0_nonneg ∈ B.e.target := by rw [B.htarget]; exact ⟨ht0_mem, hs2⟩
    have hH2 : mkH2 t0 s1 ht0_nonneg = mkH2 t0 s2 ht0_nonneg := B.e.symm.injOn h1 h2 hEq1
    exact congrArg (fun p : H2 => p.1 1) hH2
  have himg : γ '' Ioo B.c B.d =
      {y : {z : M | r x z} | y.1 ∈ B.e.source ∧ (B.e y.1).1 0 = t0} := by
    ext ⟨y, hyr⟩
    constructor
    · rintro ⟨s, hs, hEq⟩
      have hEq1 : (γ s).1 = y := congrArg Subtype.val hEq
      simp only [γ, dif_pos hs] at hEq1
      subst hEq1
      have hm : mkH2 t0 s ht0_nonneg ∈ B.e.target := by rw [B.htarget]; exact ⟨ht0_mem, hs⟩
      exact ⟨B.e.map_target hm, by rw [B.e.right_inv hm]; rfl⟩
    · rintro ⟨hyB, hy0⟩
      have hy_tgt : B.e y ∈ B.e.target := B.e.map_source hyB
      rw [B.htarget] at hy_tgt
      refine ⟨(B.e y).1 1, hy_tgt.2, ?_⟩
      ext
      simp only [γ, dif_pos hy_tgt.2]
      have hH2 : mkH2 t0 ((B.e y).1 1) ht0_nonneg = B.e y := by
        ext i; fin_cases i
        · exact hy0.symm
        · rfl
      rw [hH2, B.e.left_inv hyB]
  rw [← himg]
  have hopen_circ : IsOpen ((φ ∘ γ) '' Ioo B.c B.d) :=
    isOpen_image_Ioo_Circle (φ.continuous.comp_continuousOn hγ_cont)
      (φ.injective.injOn.comp hγ_inj (mapsTo_univ _ _))
  have hpre : φ ⁻¹' ((φ ∘ γ) '' Ioo B.c B.d) = γ '' Ioo B.c B.d := by
    ext y; simp [φ.injective.eq_iff]
  rw [← hpre]
  exact hopen_circ.preimage φ.continuous

/-- Every leaf is compact (hence closed in `M`). -/
lemma isCompact_leaf {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x : M) :
    IsCompact ({y : M | r x y}) := by
  obtain ⟨φ⟩ := hLeaf x
  have : CompactSpace {y : M | r x y} := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- Shrink an `FBox` around `x` so that `Leaf x` intersects the shrunk box in a single plaque. -/
lemma exists_single_plaque_FBox {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) {x : M} (hx : x ∈ B.e.source) :
    ∃ B' : FBox A r, x ∈ B'.e.source ∧ B'.e.source ⊆ B.e.source ∧
      (∀ y, B'.e y = B.e y) ∧ (∀ p, B'.e.symm p = B.e.symm p) ∧
      ∀ y ∈ B'.e.source, r x y ↔ (B'.e y).1 0 = (B'.e x).1 0 := by
  let P : Set {z : M | r x z} := {y | y.1 ∈ B.e.source ∧ (B.e y.1).1 0 = (B.e x).1 0}
  have hP_open : IsOpen P := isOpen_plaque_in_leaf hLeaf B hx
  have hcomp_leaf : CompactSpace {z : M | r x z} := by
    obtain ⟨φ⟩ := hLeaf x; exact φ.symm.compactSpace
  have hK_comp : IsCompact (Subtype.val '' Pᶜ) :=
    hP_open.isClosed_compl.isCompact.image continuous_subtype_val
  have hU_open : IsOpen (Subtype.val '' Pᶜ)ᶜ := hK_comp.isClosed.isOpen_compl
  have hxU : x ∈ (Subtype.val '' Pᶜ)ᶜ := by
    rintro ⟨⟨y, hyr⟩, hyP, hyx⟩
    simp only at hyx; subst hyx
    exact hyP ⟨hx, rfl⟩
  obtain ⟨B', hxB', hB'U, hB'B, heq, hsymm⟩ := B.exists_shrink_subset hx hU_open hxU
  refine ⟨B', hxB', hB'B, heq, hsymm, fun y hy => ?_⟩
  constructor
  · intro hr
    by_contra hne
    apply hB'U hy
    refine ⟨⟨y, hr⟩, ?_, rfl⟩
    intro hP
    apply hne
    rw [heq y, heq x]
    exact hP.2
  · intro h0
    exact B'.hplaque x hxB' y hy h0.symm

/-- For any `FBox` `B` and leaf `Leaf x`, the set of first coordinates of plaques of `Leaf x` in `B`
is discrete (every element is isolated). -/
lemma discrete_leaf_uCoords {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) (x : M) :
    ∀ t, (∃ y ∈ B.e.source, r x y ∧ (B.e y).1 0 = t) →
      ∃ δ > 0, ∀ z ∈ B.e.source, r x z → |(B.e z).1 0 - t| < δ → (B.e z).1 0 = t := by
  rintro t ⟨y, hyB, hry, rfl⟩
  obtain ⟨B', hyB', hB'B, heq, _, hsingle⟩ := exists_single_plaque_FBox hLeaf B hyB
  have hyt : B'.e y ∈ B'.e.target := B'.e.map_source hyB'
  rw [B'.htarget] at hyt
  set δ := min ((B.e y).1 0 - B'.a) (B'.b - (B.e y).1 0)
  have hδpos : 0 < δ := lt_min (by rw [← heq y]; linarith [hyt.1.1]) (by rw [← heq y]; linarith [hyt.1.2])
  refine ⟨δ, hδpos, fun z hzB hrz hdist => ?_⟩
  -- Pick the point z' on the same plaque of B as z, with second coordinate (B.e y).1 1!
  have hz_tgt : B.e z ∈ B.e.target := B.e.map_source hzB
  have hy_tgt : B.e y ∈ B.e.target := B.e.map_source hyB
  rw [B.htarget] at hz_tgt hy_tgt
  let p' : H2 := mkH2 ((B.e z).1 0) ((B.e y).1 1) (B.e z).2
  have hp'_B : p' ∈ B.e.target := by rw [B.htarget]; exact ⟨hz_tgt.1, hy_tgt.2⟩
  have hp'_B' : p' ∈ B'.e.target := by
    rw [B'.htarget]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : |(B.e z).1 0 - (B.e y).1 0| < (B.e y).1 0 - B'.a := lt_of_lt_of_le hdist (min_le_left _ _)
      have := (abs_lt.mp this).1
      change B'.a < (B.e z).1 0; linarith
    · have : |(B.e z).1 0 - (B.e y).1 0| < B'.b - (B.e y).1 0 := lt_of_lt_of_le hdist (min_le_right _ _)
      have := (abs_lt.mp this).2
      change (B.e z).1 0 < B'.b; linarith
    · change (B.e y).1 1 ∈ Ioo B'.c B'.d
      rw [← heq y]; exact hyt.2
  let z' : M := B'.e.symm p'
  have hz'B' : z' ∈ B'.e.source := B'.e.map_target hp'_B'
  have hz'B : z' ∈ B.e.source := hB'B hz'B'
  have hz'0 : (B.e z').1 0 = (B.e z).1 0 := by
    rw [← heq z', B'.e.right_inv hp'_B']; rfl
  have hrzz' : r z z' := B.hplaque z hzB z' hz'B hz'0.symm
  have hryz' : r y z' := Setoid.trans (Setoid.symm hry) (Setoid.trans hrz hrzz')
  have hsingle_eq := (hsingle z' hz'B').mp hryz'
  rw [heq z', heq y, hz'0] at hsingle_eq
  exact hsingle_eq

/-- On a connected vertical segment in `B1.e.source ∩ B2.e.source`, the first coordinate of
`transMap B1.e B2.e` is constant. -/
lemma transMap_fst_const_on_plaque {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {u : ℝ} (hu : 0 ≤ u) {v1 v2 : ℝ} (hv12 : v1 ≤ v2)
    (hseg : ∀ v ∈ Icc v1 v2, mkH2 u v hu ∈ B1.e.target ∧ B1.e.symm (mkH2 u v hu) ∈ B2.e.source) :
    ∀ v ∈ Icc v1 v2, (transMap B1.e B2.e (mkE2 u v)) 0 = (transMap B1.e B2.e (mkE2 u v1)) 0 := by
  let g : ℝ → ℝ := fun v => (transMap B1.e B2.e (mkE2 u v)) 0
  have hg_cont : ContinuousOn g (Icc v1 v2) := by
    have h1 : ContinuousOn (fun v => B1.e.symm (mkH2 u v hu)) (Icc v1 v2) :=
      B1.e.continuousOn_invFun.comp
        (Continuous.subtype_mk (continuous_mkE2.comp (continuous_const.prodMk continuous_id)) _).continuousOn
        (fun v hv => (hseg v hv).1)
    have h2 : ContinuousOn (fun v => (B2.e (B1.e.symm (mkH2 u v hu))).1 0) (Icc v1 v2) :=
      (continuous_H2_coord 0).comp_continuousOn
        (B2.e.continuousOn.comp h1 (fun v hv => (hseg v hv).2))
    refine h2.congr fun v hv => ?_
    change ((B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u v)))).1 0) = _
    have hsymm : (𝓡∂ 2).symm (mkE2 u v) = mkH2 u v hu := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsymm]
  let x0 : M := B1.e.symm (mkH2 u v1 hu)
  have hx0_src : x0 ∈ B1.e.source := B1.e.map_target (hseg v1 (left_mem_Icc.mpr hv12)).1
  have hr_all : ∀ v ∈ Icc v1 v2, r x0 (B1.e.symm (mkH2 u v hu)) := by
    intro v hv
    have hv_src : B1.e.symm (mkH2 u v hu) ∈ B1.e.source := B1.e.map_target (hseg v hv).1
    refine B1.hplaque x0 hx0_src _ hv_src ?_
    rw [B1.e.right_inv (hseg v1 (left_mem_Icc.mpr hv12)).1, B1.e.right_inv (hseg v hv).1]; rfl
  have hgv_eq : ∀ v ∈ Icc v1 v2, g v = (B2.e (B1.e.symm (mkH2 u v hu))).1 0 := by
    intro v hv
    change ((B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u v)))).1 0) = _
    have hsymm : (𝓡∂ 2).symm (mkE2 u v) = mkH2 u v hu := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsymm]
  have hloc_const : ∀ v ∈ Icc v1 v2, ∀ᶠ w in 𝓝[Icc v1 v2] v, g w = g v := by
    intro v hv
    have hdisc := discrete_leaf_uCoords hLeaf B2 x0 (g v)
      ⟨B1.e.symm (mkH2 u v hu), (hseg v hv).2, hr_all v hv, (hgv_eq v hv).symm⟩
    obtain ⟨δ, hδpos, hδ⟩ := hdisc
    have hpre : {w | |g w - g v| < δ} ∈ 𝓝[Icc v1 v2] v := by
      have hc := hg_cont v hv
      have hopen : Metric.ball (g v) δ ∈ 𝓝 (g v) := Metric.ball_mem_nhds _ hδpos
      filter_upwards [hc hopen] with w hw
      simpa [Real.dist_eq] using hw
    filter_upwards [hpre, self_mem_nhdsWithin] with w hw hwI
    rw [hgv_eq w hwI]
    exact hδ _ (hseg w hwI).2 (hr_all w hwI) (by rwa [← hgv_eq w hwI])
  let S : Set (Icc v1 v2) := {p | g p.1 = g v1}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, hv⟩ hvS
    have hl : {w | g w = g v} ∈ 𝓝[Icc v1 v2] v := hloc_const v hv
    rw [nhdsWithin_eq_map_subtype_coe hv] at hl
    have hl' : {p : Icc v1 v2 | g p.1 = g v} ∈ 𝓝 (⟨v, hv⟩ : Icc v1 v2) := Filter.mem_map.mp hl
    filter_upwards [hl'] with p hp
    exact hp.trans hvS
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨v, hv⟩ hvS
    have hl : {w | g w = g v} ∈ 𝓝[Icc v1 v2] v := hloc_const v hv
    rw [nhdsWithin_eq_map_subtype_coe hv] at hl
    have hl' : {p : Icc v1 v2 | g p.1 = g v} ∈ 𝓝 (⟨v, hv⟩ : Icc v1 v2) := Filter.mem_map.mp hl
    filter_upwards [hl'] with p hp hpS
    exact hvS (hp.symm.trans hpS)
  have hconn : PreconnectedSpace (Icc v1 v2) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hne : S.Nonempty := ⟨⟨v1, left_mem_Icc.mpr hv12⟩, rfl⟩
  have huniv : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hne
  intro v hv
  have : (⟨v, hv⟩ : Icc v1 v2) ∈ S := by rw [huniv]; trivial
  exact this

/-- The upper-right entry `(transDeriv B1.e B2.e x (mkE2 0 1)) 0` vanishes! -/
lemma transDeriv_upperRight_zero {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source) :
    (transDeriv B1.e B2.e x (mkE2 0 1)) 0 = 0 := by
  obtain ⟨B1', hx1', hsub2, hsub1, heq1, hsymm1⟩ := B1.exists_shrink_subset hx1 B2.e.open_source hx2
  set u := (B1.e x).1 0
  set v := (B1.e x).1 1
  have hu : 0 ≤ u := (B1.e x).2
  have hxt : B1'.e x ∈ B1'.e.target := B1'.e.map_source hx1'
  rw [B1'.htarget, heq1 x] at hxt
  let ε := min (v - B1'.c) (B1'.d - v) / 2
  have hεpos : 0 < ε := by
    dsimp [ε]
    have : 0 < min (v - B1'.c) (B1'.d - v) := lt_min (by linarith [hxt.2.1]) (by linarith [hxt.2.2])
    linarith
  have hconst : ∀ s ∈ Icc (v - ε) (v + ε),
      (transMap B1.e B2.e (mkE2 u s)) 0 = (transMap B1.e B2.e (mkE2 u (v - ε))) 0 := by
    refine transMap_fst_const_on_plaque hLeaf B1 B2 hu (by linarith) ?_
    intro s hs
    have hpB1' : mkH2 u s hu ∈ B1'.e.target := by
      rw [B1'.htarget]
      refine ⟨hxt.1, ?_, ?_⟩
      · change B1'.c < s
        have : ε ≤ (v - B1'.c) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith [hs.1, hxt.2.1]
      · change s < B1'.d
        have : ε ≤ (B1'.d - v) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        linarith [hs.2, hxt.2.2]
    have hy' : B1'.e.symm (mkH2 u s hu) ∈ B1'.e.source := B1'.e.map_target hpB1'
    have hy1 : B1.e.symm (mkH2 u s hu) ∈ B2.e.source := by rw [← hsymm1]; exact hsub2 hy'
    have hpB1 : mkH2 u s hu ∈ B1.e.target := by
      have : B1.e (B1.e.symm (mkH2 u s hu)) = mkH2 u s hu := by
        rw [← heq1, ← hsymm1, B1'.e.right_inv hpB1']
      rw [← this]; exact B1.e.map_source (by rw [← hsymm1]; exact hsub1 hy')
    exact ⟨hpB1, hy1⟩
  -- Differentiate s ↦ (transMap B1.e B2.e (mkE2 u s)) 0 at s = v!
  let γ : ℝ → E2 := fun s => mkE2 u s
  have hγ_deriv : HasDerivAt γ (mkE2 0 1) v := hasDerivAt_mkE2_snd u v
  have hγ_maps : MapsTo γ univ (range (𝓡∂ 2)) := by
    intro s _; exact ⟨mkH2 u s hu, rfl⟩
  have hγ_pt : γ v = B1.e.extend (𝓡∂ 2) x := by
    ext i; fin_cases i <;> rfl
  have hT := transMap_hasFDerivWithinAt B1.he B2.he ⟨hx1, hx2⟩
  rw [← hγ_pt] at hT
  have hcomp : HasDerivAt (fun s => (transMap B1.e B2.e (γ s)) 0)
      ((transDeriv B1.e B2.e x (mkE2 0 1)) 0) v := by
    have hcompE : HasDerivAt (transMap B1.e B2.e ∘ γ) (transDeriv B1.e B2.e x (mkE2 0 1)) v := by
      have := hT.comp_hasDerivWithinAt v (hγ_deriv.hasDerivWithinAt (s := univ)) hγ_maps
      rwa [hasDerivWithinAt_univ] at this
    exact ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt v hcompE)
  have hconst_deriv : HasDerivAt (fun s => (transMap B1.e B2.e (γ s)) 0) 0 v := by
    refine (hasDerivAt_const v ((transMap B1.e B2.e (mkE2 u (v - ε))) 0)).congr_of_eventuallyEq ?_
    have hmem : Icc (v - ε) (v + ε) ∈ 𝓝 v := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with s hs
    exact hconst s hs
  exact hcomp.unique hconst_deriv

/-- Consequently, `det(transDeriv B1.e B2.e x) = (∂_u T_0) * (∂_v T_1)`. -/
lemma det_transDeriv_eq_mul {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source) :
    LinearMap.det (transDeriv B1.e B2.e x : E2 →ₗ[ℝ] E2) =
      (transDeriv B1.e B2.e x (mkE2 1 0)) 0 * (transDeriv B1.e B2.e x (mkE2 0 1)) 1 := by
  let b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = mkE2 1 0 := by ext i; fin_cases i <;> simp [b, mkE2]
  have hb1 : b 1 = mkE2 0 1 := by ext i; fin_cases i <;> simp [b, mkE2]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, hb0, hb1]
  rw [transDeriv_upperRight_zero hLeaf B1 B2 hx1 hx2]
  ring

/-- The diagonal entries `∂_u T_0` and `∂_v T_1` are nonzero and have the same sign! -/
lemma transDeriv_diag_mul_pos {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source) :
    0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 * (transDeriv B1.e B2.e x (mkE2 0 1)) 1 := by
  rw [← det_transDeriv_eq_mul hLeaf B1 B2 hx1 hx2]
  exact FBox.det_pos hA_sub hA_cov B1 B2 hx1 hx2

/-- Boundary invariance: `(B1.e x).1 0 = 0 ↔ (B2.e x).1 0 = 0`, and on boundary points
both `∂_u T_0 > 0` and `∂_v T_1 > 0`! -/
lemma boundary_invariance_dir {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source)
    (hbdy : (B1.e x).1 0 = 0) :
    (B2.e x).1 0 = 0 ∧ 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 ∧
      0 < (transDeriv B1.e B2.e x (mkE2 0 1)) 1 := by
  have hmul := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 hx1 hx2
  -- First show (B2.e x).1 0 = 0!
  have hbdy2 : (B2.e x).1 0 = 0 := by
    by_contra hne
    have hpos2 : 0 < (B2.e x).1 0 := lt_of_le_of_ne (B2.e x).2 (Ne.symm hne)
    -- Look at T_{2→1} along u2 ↦ mkE2 u2 v2 near (B2.e x).1 0 > 0:
    -- Since (B2.e x).1 0 > 0, u2 varies in a FULL neighborhood of (B2.e x).1 0,
    -- while T_{2→1}_0(u2, v2) ≥ 0 with value 0 at u2 = (B2.e x).1 0, forcing ∂_{u2} (T_{2→1}_0) = 0!
    set u2 := (B2.e x).1 0
    set v2 := (B2.e x).1 1
    let γ : ℝ → E2 := fun t => mkE2 t v2
    have hγ_deriv : HasDerivAt γ (mkE2 1 0) u2 := hasDerivAt_mkE2_fst u2 v2
    have hγ_mem : ∀ᶠ t in 𝓝 u2, γ t ∈ range (𝓡∂ 2) := by
      filter_upwards [Ioi_mem_nhds hpos2] with t ht
      exact ⟨mkH2 t v2 (le_of_lt ht), rfl⟩
    have hT21 := transMap_hasFDerivWithinAt B2.he B1.he ⟨hx2, hx1⟩
    have hγ_pt : γ u2 = B2.e.extend (𝓡∂ 2) x := by ext i; fin_cases i <;> rfl
    rw [← hγ_pt] at hT21
    have hcomp : HasDerivAt (fun t => (transMap B2.e B1.e (γ t)) 0)
        ((transDeriv B2.e B1.e x (mkE2 1 0)) 0) u2 := by
      have hcompE : HasDerivAt (transMap B2.e B1.e ∘ γ) (transDeriv B2.e B1.e x (mkE2 1 0)) u2 := by
        have hnhds : range (𝓡∂ 2) ∈ 𝓝 (γ u2) := by
          have : {w : E2 | 0 < w 0} ∈ 𝓝 (γ u2) :=
            (isOpen_lt continuous_const (continuous_E2_coord 0)).mem_nhds hpos2
          exact mem_of_superset this fun w hw => ⟨⟨w, le_of_lt hw⟩, rfl⟩
        exact (hT21.hasFDerivAt hnhds).comp_hasDerivAt u2 hγ_deriv
      exact ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u2 hcompE)
    -- Minimum at u2!
    have hmin : IsLocalMin (fun t => (transMap B2.e B1.e (γ t)) 0) u2 := by
      filter_upwards [Ioi_mem_nhds hpos2] with t ht
      change (transMap B2.e B1.e (γ u2)) 0 ≤ (transMap B2.e B1.e (γ t)) 0
      have h0 : (transMap B2.e B1.e (γ u2)) 0 = 0 := by
        rw [hγ_pt]
        change (B1.e (B2.e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (B2.e x))))).1 0 = 0
        rw [(𝓡∂ 2).left_inv, B2.e.left_inv hx2]; exact hbdy
      rw [h0]
      exact (B1.e (B2.e.symm ((𝓡∂ 2).symm (γ t)))).2
    have hderiv0 : (transDeriv B2.e B1.e x (mkE2 1 0)) 0 = 0 :=
      hmin.hasDerivAt_eq_zero hcomp
    have hmul21 := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B2 B1 hx2 hx1
    rw [hderiv0, zero_mul] at hmul21
    exact lt_irrefl 0 hmul21
  -- Now since (B1.e x).1 0 = 0 and (B2.e x).1 0 = 0, look at right-derivative along t ↦ mkE2 t v1 for t ≥ 0:
  set v1 := (B1.e x).1 1
  let γ : ℝ → E2 := fun t => mkE2 t v1
  have hγ_deriv : HasDerivWithinAt γ (mkE2 1 0) (Ici 0) 0 :=
    (hasDerivAt_mkE2_fst 0 v1).hasDerivWithinAt
  have hγ_maps : MapsTo γ (Ici 0) (range (𝓡∂ 2)) := fun t ht => ⟨mkH2 t v1 ht, rfl⟩
  have hγ_pt : γ 0 = B1.e.extend (𝓡∂ 2) x := by ext i; fin_cases i; exact hbdy.symm; rfl
  have hT12 := transMap_hasFDerivWithinAt B1.he B2.he ⟨hx1, hx2⟩
  rw [← hγ_pt] at hT12
  have hcomp : HasDerivWithinAt (fun t => (transMap B1.e B2.e (γ t)) 0)
      ((transDeriv B1.e B2.e x (mkE2 1 0)) 0) (Ici 0) 0 := by
    have hcompE := hT12.comp_hasDerivWithinAt 0 hγ_deriv hγ_maps
    exact (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hcompE
  have hnonneg : 0 ≤ (transDeriv B1.e B2.e x (mkE2 1 0)) 0 := by
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * ((transMap B1.e B2.e (γ t)) 0 - (transMap B1.e B2.e (γ 0)) 0))
        (𝓝[>] (0 : ℝ)) (𝓝 ((transDeriv B1.e B2.e x (mkE2 1 0)) 0)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hcomp.mono Ioi_subset_Ici_self)
      have hs : Ioi (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
        ext t; simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_gt
      rw [hs] at h1
      refine h1.congr fun t => ?_
      simp [slope_def_field, div_eq_inv_mul]
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : (transMap B1.e B2.e (γ 0)) 0 = 0 := by
      rw [hγ_pt]
      change (B2.e (B1.e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (B1.e x))))).1 0 = 0
      rw [(𝓡∂ 2).left_inv, B1.e.left_inv hx1]; exact hbdy2
    rw [h0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (B2.e (B1.e.symm ((𝓡∂ 2).symm (γ t)))).2
  have hdu_pos : 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 := by
    refine lt_of_le_of_ne hnonneg ?_
    intro h0; rw [← h0, zero_mul] at hmul; exact lt_irrefl 0 hmul
  have hdv_pos : 0 < (transDeriv B1.e B2.e x (mkE2 0 1)) 1 := by
    nlinarith
  exact ⟨hbdy2, hdu_pos, hdv_pos⟩

/-! ### Section 3A: Circle surjectivity, boundary leaves, local monotonicity, and trivial holonomy -/

/-- Any continuous injection `S1 → S1` is automatically surjective. -/
lemma surjective_of_continuous_injective_S1 {f : S1 → S1}
    (hc : Continuous f) (hi : Function.Injective f) : Function.Surjective f := by
  have hclosed : IsClosed (range f) := (isCompact_range hc).isClosed
  have hopen : IsOpen (range f) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hc' : ContinuousOn (fun s : ℝ => f (s : S1)) (Ioo (t - 1 / 4) (t + 1 / 4)) :=
      (hc.comp (continuous_quot_mk)).continuousOn
    have hi' : InjOn (fun s : ℝ => f (s : S1)) (Ioo (t - 1 / 4) (t + 1 / 4)) := by
      intro s1 hs1 s2 hs2 hEq
      have hS1 : (s1 : S1) = (s2 : S1) := hi hEq
      rw [addCircle_coe_eq_iff] at hS1
      rcases hS1 with ⟨k, hk⟩
      have hlt : |(k : ℝ)| < 1 := by
        have h1 : s1 - s2 = (k : ℝ) := by linarith
        rw [← h1, abs_lt]
        constructor <;> linarith [hs1.1, hs1.2, hs2.1, hs2.2]
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
          exact_mod_cast this
        linarith
      subst hk0; simp at hk; linarith
    refine ⟨(fun s : ℝ => f (s : S1)) '' Ioo (t - 1 / 4) (t + 1 / 4), ?_,
      isOpen_image_Ioo_S1 hc' hi', ⟨t, ⟨by linarith, by linarith⟩, rfl⟩⟩
    rintro _ ⟨s, _, rfl⟩
    exact ⟨(s : S1), rfl⟩
  have hne : (range f).Nonempty := ⟨f 0, 0, rfl⟩
  have huniv : range f = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  intro y
  have : y ∈ range f := by rw [huniv]; trivial
  exact this

/-- A point `x : M` is a boundary point if its first coordinate vanishes in some `FBox`. -/
def IsBdyPt (A : Set (OpenPartialHomeomorph M H2)) (r : Setoid M) (x : M) : Prop :=
  ∃ B : FBox A r, x ∈ B.e.source ∧ (B.e x).1 0 = 0

lemma isBdyPt_iff_of_FBox {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) {x : M} (hx : x ∈ B.e.source) :
    IsBdyPt A r x ↔ (B.e x).1 0 = 0 := by
  constructor
  · rintro ⟨B', hx', h0⟩
    exact (boundary_invariance_dir hA_sub hA_cov hLeaf B' B hx' hx h0).1
  · intro h0
    exact ⟨B, hx, h0⟩

lemma isBdyPt_iff_of_rel {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {x y : M} (hxy : r x y) :
    IsBdyPt A r x ↔ IsBdyPt A r y := by
  let S : Set {z : M | r x z} := {z | IsBdyPt A r z.1}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨z, hzr⟩ hzS
    obtain ⟨B, hzB⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol z
    have hz0 : (B.e z).1 0 = 0 := (isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B hzB).mp hzS
    let P : Set {w : M | r x w} := {w | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z).1 0}
    have hP_open : IsOpen P := by
      -- Transfer isOpen_plaque_in_leaf from {w | r z w} to {w | r x w}
      let eL : {w : M | r x w} ≃ₜ {w : M | r z w} :=
        Homeomorph.setCongr (by ext w; exact ⟨fun hw => Setoid.trans (Setoid.symm hzr) hw, fun hw => Setoid.trans hzr hw⟩)
      have hpre : eL ⁻¹' {w : {w' : M | r z w'} | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z).1 0} = P := rfl
      rw [← hpre]
      exact (isOpen_plaque_in_leaf hLeaf B hzB).preimage eL.continuous
    refine ⟨P, fun w hw => ?_, hP_open, ⟨hzB, rfl⟩⟩
    exact (isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B hw.1).mpr (hw.2.trans hz0)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨z, hzr⟩ hzS
    obtain ⟨B, hzB⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol z
    have hz0 : (B.e z).1 0 ≠ 0 := by
      intro h0; exact hzS ((isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B hzB).mpr h0)
    let P : Set {w : M | r x w} := {w | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z).1 0}
    have hP_open : IsOpen P := by
      let eL : {w : M | r x w} ≃ₜ {w : M | r z w} :=
        Homeomorph.setCongr (by ext w; exact ⟨fun hw => Setoid.trans (Setoid.symm hzr) hw, fun hw => Setoid.trans hzr hw⟩)
      have hpre : eL ⁻¹' {w : {w' : M | r z w'} | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z).1 0} = P := rfl
      rw [← hpre]
      exact (isOpen_plaque_in_leaf hLeaf B hzB).preimage eL.continuous
    refine ⟨P, fun w hw hwS => ?_, hP_open, ⟨hzB, rfl⟩⟩
    have hw0 := (isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B hw.1).mp hwS
    exact hz0 (hw.2.symm.trans hw0)
  have hconn : PreconnectedSpace {z : M | r x z} := by
    obtain ⟨φ⟩ := hLeaf x
    have hpre : IsPreconnected (univ : Set {z : M | r x z}) := by
      rw [← φ.symm.surjective.range_eq]
      exact isPreconnected_range φ.symm.continuous
    exact ⟨hpre⟩
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  constructor
  · intro hxS
    have huniv : S = univ := hclopen.eq_univ ⟨⟨x, Setoid.refl x⟩, hxS⟩
    have : (⟨y, hxy⟩ : {z : M | r x z}) ∈ S := by rw [huniv]; trivial
    exact this
  · intro hyS
    have huniv : S = univ := hclopen.eq_univ ⟨⟨y, hxy⟩, hyS⟩
    have : (⟨x, Setoid.refl x⟩ : {z : M | r x z}) ∈ S := by rw [huniv]; trivial
    exact this

lemma strictMonoOn_Icc_of_pos_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x ∧ 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hsub_oo : Ioo x y ⊆ Ioo a b := fun z hz => ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont.mono hsub)
    (fun z hz => (hderiv z (hsub_oo hz)).1)
  have hpos : 0 < f' c := (hderiv c (hsub_oo hc)).2
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  have : 0 < (f y - f x) / (y - x) := by rwa [← hslope]
  have : 0 < f y - f x := (div_pos_iff_of_pos_right hdiff).mp this
  linarith

lemma strictAntiOn_Icc_of_neg_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x ∧ f' x < 0) :
    StrictAntiOn f (Icc a b) := by
  have hm : StrictMonoOn (fun t => -f t) (Icc a b) :=
    strictMonoOn_Icc_of_pos_deriv hcont.neg fun x hx =>
      ⟨(hderiv x hx).1.neg, neg_pos.mpr (hderiv x hx).2⟩
  intro x hx y hy hxy
  have := hm hx hy hxy
  linarith

lemma hasDerivAt_transMap_snd {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source) :
    HasDerivAt (fun s => (transMap B1.e B2.e (mkE2 ((B1.e x).1 0) s)) 1)
      ((transDeriv B1.e B2.e x (mkE2 0 1)) 1) ((B1.e x).1 1) := by
  set u := (B1.e x).1 0
  set v := (B1.e x).1 1
  have hu : 0 ≤ u := (B1.e x).2
  let γ : ℝ → E2 := fun s => mkE2 u s
  have hγ_deriv : HasDerivAt γ (mkE2 0 1) v := hasDerivAt_mkE2_snd u v
  have hγ_maps : MapsTo γ univ (range (𝓡∂ 2)) := fun s _ => ⟨mkH2 u s hu, rfl⟩
  have hγ_pt : γ v = B1.e.extend (𝓡∂ 2) x := by ext i; fin_cases i <;> rfl
  have hT := transMap_hasFDerivWithinAt B1.he B2.he ⟨hx1, hx2⟩
  rw [← hγ_pt] at hT
  have hcompE : HasDerivAt (transMap B1.e B2.e ∘ γ) (transDeriv B1.e B2.e x (mkE2 0 1)) v := by
    have := hT.comp_hasDerivWithinAt v (hγ_deriv.hasDerivWithinAt (s := univ)) hγ_maps
    rwa [hasDerivWithinAt_univ] at this
  exact (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt v hcompE

lemma hasDerivAt_transMap_fst {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B1 B2 : FBox A r) {x : M} (hx1 : x ∈ B1.e.source) (hx2 : x ∈ B2.e.source)
    (hpos : 0 < (B1.e x).1 0) :
    HasDerivAt (fun t => (transMap B1.e B2.e (mkE2 t ((B1.e x).1 1))) 0)
      ((transDeriv B1.e B2.e x (mkE2 1 0)) 0) ((B1.e x).1 0) := by
  set u := (B1.e x).1 0
  set v := (B1.e x).1 1
  let γ : ℝ → E2 := fun t => mkE2 t v
  have hγ_deriv : HasDerivAt γ (mkE2 1 0) u := hasDerivAt_mkE2_fst u v
  have hγ_pt : γ u = B1.e.extend (𝓡∂ 2) x := by ext i; fin_cases i <;> rfl
  have hT := transMap_hasFDerivWithinAt B1.he B2.he ⟨hx1, hx2⟩
  rw [← hγ_pt] at hT
  have hnhds : range (𝓡∂ 2) ∈ 𝓝 (γ u) := by
    have : {w : E2 | 0 < w 0} ∈ 𝓝 (γ u) :=
      (isOpen_lt continuous_const (continuous_E2_coord 0)).mem_nhds hpos
    exact mem_of_superset this fun w hw => ⟨⟨w, le_of_lt hw⟩, rfl⟩
  have hcompE : HasDerivAt (transMap B1.e B2.e ∘ γ) (transDeriv B1.e B2.e x (mkE2 1 0)) u :=
    (hT.hasFDerivAt hnhds).comp_hasDerivAt u hγ_deriv
  exact (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hcompE

lemma continuousOn_transDeriv {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContinuousOn (fun x => transDeriv e1 e2 x) (e1.source ∩ e2.source) := by
  have hcd := transMap_contDiffOn he1 he2
  have hcd1 : ContDiffOn ℝ 1 (transMap e1 e2)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := hcd.of_le (by simp)
  have hu : UniqueDiffOn ℝ ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := by
    have hopen : IsOpen ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source) :=
      (e1.symm.trans e2).open_source.preimage (𝓡∂ 2).continuous_symm
    rw [inter_comm]
    exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn).inter hopen
  have hcf := hcd1.continuousOn_fderivWithin hu le_rfl
  have hmaps : MapsTo (e1.extend (𝓡∂ 2)) (e1.source ∩ e2.source)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) := by
    intro x hx
    refine ⟨?_, mem_range_self _⟩
    change (𝓡∂ 2).symm ((𝓡∂ 2) (e1 x)) ∈ (e1.symm.trans e2).source
    rw [(𝓡∂ 2).left_inv]
    refine ⟨e1.map_source hx.1, ?_⟩
    change e1.symm (e1 x) ∈ e2.source
    rw [e1.left_inv hx.1]
    exact hx.2
  have hcext : ContinuousOn (e1.extend (𝓡∂ 2)) (e1.source ∩ e2.source) :=
    (𝓡∂ 2).continuous.comp_continuousOn (e1.continuousOn.mono inter_subset_left)
  refine (hcf.comp hcext hmaps).congr fun x hx => ?_
  unfold transDeriv
  have h1 := transMap_hasFDerivWithinAt he1 he2 hx
  have h2 : HasFDerivWithinAt (transMap e1 e2) (transDeriv e1 e2 x)
      ((𝓡∂ 2).symm ⁻¹' (e1.symm.trans e2).source ∩ range (𝓡∂ 2)) (e1.extend (𝓡∂ 2) x) :=
    h1.mono inter_subset_right
  exact (h2.fderivWithin (hu _ (hmaps hx))).symm

lemma continuousOn_transDeriv_u0 {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContinuousOn (fun x => (transDeriv e1 e2 x (mkE2 1 0)) 0) (e1.source ∩ e2.source) :=
  ((continuous_E2_coord 0).comp (ContinuousLinearMap.apply ℝ E2 (mkE2 1 0) |>.continuous)).comp_continuousOn
    (continuousOn_transDeriv he1 he2)

lemma continuousOn_transDeriv_v1 {e1 e2 : OpenPartialHomeomorph M H2}
    (he1 : e1 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (he2 : e2 ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M) :
    ContinuousOn (fun x => (transDeriv e1 e2 x (mkE2 0 1)) 1) (e1.source ∩ e2.source) :=
  ((continuous_E2_coord 1).comp (ContinuousLinearMap.apply ℝ E2 (mkE2 0 1) |>.continuous)).comp_continuousOn
    (continuousOn_transDeriv he1 he2)

lemma transDeriv_pos_on_preconnected {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 : FBox A r) {W : Set M} (hW_conn : IsPreconnected W)
    (hW_sub : W ⊆ B1.e.source ∩ B2.e.source)
    {x0 : M} (hx0 : x0 ∈ W) (hpos0 : 0 < (transDeriv B1.e B2.e x0 (mkE2 1 0)) 0) :
    ∀ x ∈ W, 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 ∧
      0 < (transDeriv B1.e B2.e x (mkE2 0 1)) 1 := by
  have hne : ∀ x ∈ W, (transDeriv B1.e B2.e x (mkE2 1 0)) 0 ≠ 0 := by
    intro x hx h0
    have hm := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 (hW_sub hx).1 (hW_sub hx).2
    rw [h0, zero_mul] at hm; exact lt_irrefl 0 hm
  have hc := (continuousOn_transDeriv_u0 B1.he B2.he).mono hW_sub
  intro x hx
  have hux : 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 := by
    by_contra hle; push Not at hle
    have hneg : (transDeriv B1.e B2.e x (mkE2 1 0)) 0 < 0 := lt_of_le_of_ne hle (hne x hx)
    have h0mem : (0 : ℝ) ∈ (fun z => (transDeriv B1.e B2.e z (mkE2 1 0)) 0) '' W :=
      hW_conn.intermediate_value hx hx0 hc ⟨hneg.le, hpos0.le⟩
    rcases h0mem with ⟨z, hz, hz0⟩
    exact hne z hz hz0
  have hm := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 (hW_sub hx).1 (hW_sub hx).2
  exact ⟨hux, by nlinarith⟩

/-- On a shrunk box `B1'` of `B1` contained in `B2.e.source` where `∂_u T_0 > 0` at one point,
the transition map `B1 → B2` is strictly increasing in both `u` and `v`. -/
lemma strictMono_transMap_on_shrink {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 B1' : FBox A r)
    (hsub1 : B1'.e.source ⊆ B1.e.source) (hsub2 : B1'.e.source ⊆ B2.e.source)
    (heq1 : ∀ y, B1'.e y = B1.e y) (hsymm1 : ∀ p, B1'.e.symm p = B1.e.symm p)
    {x0 : M} (hx0 : x0 ∈ B1'.e.source)
    (hpos0 : 0 < (transDeriv B1.e B2.e x0 (mkE2 1 0)) 0) :
    (∀ u (hu : 0 ≤ u), u ∈ Ioo B1'.a B1'.b →
      StrictMonoOn (fun v => (transMap B1.e B2.e (mkE2 u v)) 1) (Ioo B1'.c B1'.d)) ∧
    (∀ v ∈ Ioo B1'.c B1'.d,
      StrictMonoOn (fun u => (transMap B1.e B2.e (mkE2 u v)) 0) {u | 0 ≤ u ∧ u ∈ Ioo B1'.a B1'.b}) := by
  have hpre : IsPreconnected B1'.e.source := by
    have : B1'.e.source = B1'.e.symm '' B1'.e.target := (B1'.e.symm_image_target_eq_source).symm
    rw [this, B1'.htarget]
    exact (isPreconnected_box_H2 B1'.a B1'.b B1'.c B1'.d).image _
      (B1'.e.continuousOn_invFun.mono (by rw [B1'.htarget]))
  have hpos_all := transDeriv_pos_on_preconnected hA_sub hA_cov hLeaf B1 B2 hpre
    (fun y hy => ⟨hsub1 hy, hsub2 hy⟩) hx0 hpos0
  constructor
  · intro u hu huI v1 hv1 v2 hv2 hv12
    have hseg : ∀ v ∈ Icc v1 v2, mkH2 u v hu ∈ B1'.e.target := fun v hv => by
      rw [B1'.htarget]; exact ⟨huI, ⟨lt_of_lt_of_le hv1.1 hv.1, lt_of_le_of_lt hv.2 hv2.2⟩⟩
    have hcont : ContinuousOn (fun v => (transMap B1.e B2.e (mkE2 u v)) 1) (Icc v1 v2) := by
      have h1 : ContinuousOn (fun v => B1'.e.symm (mkH2 u v hu)) (Icc v1 v2) :=
        B1'.e.continuousOn_invFun.comp
          (Continuous.subtype_mk (continuous_mkE2.comp (continuous_const.prodMk continuous_id)) _).continuousOn hseg
      have h2 : ContinuousOn (fun v => (B2.e (B1'.e.symm (mkH2 u v hu))).1 1) (Icc v1 v2) :=
        (continuous_H2_coord 1).comp_continuousOn (B2.e.continuousOn.comp h1 fun v hv => hsub2 (B1'.e.map_target (hseg v hv)))
      refine h2.congr fun v _ => ?_
      change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u v)))).1 1 = _
      have hsym : (𝓡∂ 2).symm (mkE2 u v) = mkH2 u v hu := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      dsimp only
      rw [hsym, hsymm1]
    have hsm := strictMonoOn_Icc_of_pos_deriv (f' := fun v =>
        (transDeriv B1.e B2.e (B1'.e.symm (mkH2 u v hu)) (mkE2 0 1)) 1) hcont fun v hv => by
      have hm := hseg v (Ioo_subset_Icc_self hv)
      have hx' : B1'.e.symm (mkH2 u v hu) ∈ B1'.e.source := B1'.e.map_target hm
      have h1 := hasDerivAt_transMap_snd B1 B2 (hsub1 hx') (hsub2 hx')
      have hcoord : B1.e (B1'.e.symm (mkH2 u v hu)) = mkH2 u v hu := by
        rw [← heq1, B1'.e.right_inv hm]
      rw [hcoord] at h1
      exact ⟨h1, (hpos_all _ hx').2⟩
    exact hsm (left_mem_Icc.mpr hv12.le) (right_mem_Icc.mpr hv12.le) hv12
  · intro v hv u1 hu1 u2 hu2 hu12
    have hseg : ∀ u ∈ Icc u1 u2, 0 ≤ u ∧ u ∈ Ioo B1'.a B1'.b := fun u hu =>
      ⟨le_trans hu1.1 hu.1, lt_of_lt_of_le hu1.2.1 hu.1, lt_of_le_of_lt hu.2 hu2.2.2⟩
    have hcont : ContinuousOn (fun u => (transMap B1.e B2.e (mkE2 u v)) 0) (Icc u1 u2) := by
      have hmk : ContinuousOn (fun u : ℝ => (𝓡∂ 2).symm (mkE2 u v)) (Icc u1 u2) :=
        (𝓡∂ 2).continuous_symm.comp_continuousOn
          (continuous_mkE2.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hmaps : MapsTo (fun u : ℝ => (𝓡∂ 2).symm (mkE2 u v)) (Icc u1 u2) B1'.e.target := by
        intro u hu
        have hsym : (𝓡∂ 2).symm (mkE2 u v) = mkH2 u v (hseg u hu).1 := by
          ext i; fin_cases i
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hseg u hu).1, mkH2]
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
        dsimp only
        rw [hsym, B1'.htarget]; exact ⟨(hseg u hu).2, hv⟩
      have h1 : ContinuousOn (fun u => B1'.e.symm ((𝓡∂ 2).symm (mkE2 u v))) (Icc u1 u2) :=
        B1'.e.continuousOn_invFun.comp hmk hmaps
      have h2 : ContinuousOn (fun u => (B2.e (B1'.e.symm ((𝓡∂ 2).symm (mkE2 u v)))).1 0) (Icc u1 u2) :=
        (continuous_H2_coord 0).comp_continuousOn (B2.e.continuousOn.comp h1 fun u hu => hsub2 (B1'.e.map_target (hmaps hu)))
      refine h2.congr fun u _ => ?_
      change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u v)))).1 0 = _
      dsimp only
      rw [hsymm1]
    have hsm := strictMonoOn_Icc_of_pos_deriv (f' := fun u =>
        (transDeriv B1.e B2.e (B1'.e.symm ((𝓡∂ 2).symm (mkE2 u v))) (mkE2 1 0)) 0) hcont fun u hu => by
      have hupos : 0 < u := lt_of_le_of_lt hu1.1 hu.1
      have hsym : (𝓡∂ 2).symm (mkE2 u v) = mkH2 u v hupos.le := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hupos.le, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hm : (𝓡∂ 2).symm (mkE2 u v) ∈ B1'.e.target := by
        rw [hsym, B1'.htarget]; exact ⟨(hseg u (Ioo_subset_Icc_self hu)).2, hv⟩
      have hx' : B1'.e.symm ((𝓡∂ 2).symm (mkE2 u v)) ∈ B1'.e.source := B1'.e.map_target hm
      have hcoord : B1.e (B1'.e.symm ((𝓡∂ 2).symm (mkE2 u v))) = mkH2 u v hupos.le := by
        rw [← heq1, B1'.e.right_inv hm, hsym]
      have h1 := hasDerivAt_transMap_fst B1 B2 (hsub1 hx') (hsub2 hx') (by rw [hcoord]; exact hupos)
      rw [hcoord] at h1
      exact ⟨h1, (hpos_all _ hx').1⟩
    exact hsm (left_mem_Icc.mpr hu12.le) (right_mem_Icc.mpr hu12.le) hu12

/-- Right-sided trivial holonomy: a strictly increasing continuous leaf-preserving map on `[u0, b]`
fixing `u0` must be the identity on `[u0, b]`. -/
lemma holonomy_eq_id_right {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) {u0 b v0 : ℝ} (hu0 : 0 ≤ u0) (hub : u0 ≤ b)
    (hI : Icc u0 b ⊆ Ioo B.a B.b) (hv0 : v0 ∈ Ioo B.c B.d)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Icc u0 b)) (hmono : StrictMonoOn h (Icc u0 b))
    (hfix : h u0 = u0)
    (hleaf : ∀ (u : ℝ) (hu : u ∈ Icc u0 b), ∃ hu' : 0 ≤ h u, h u ∈ Ioo B.a B.b ∧
      r (B.e.symm (mkH2 u v0 (le_trans hu0 hu.1))) (B.e.symm (mkH2 (h u) v0 hu'))) :
    ∀ u ∈ Icc u0 b, h u = u := by
  -- Clean helper for monotone convergent sequence on a single leaf:
  have hno_mono_seq : ∀ (s : ℕ → ℝ) (hsI : ∀ n, s n ∈ Icc u0 b),
      (StrictAnti s ∨ StrictMono s) →
      (∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans hu0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans hu0 (hsI n).1)))) → False := by
    intro s hsI hsm hrel
    have hlim : ∃ L ∈ Icc u0 b, Tendsto s atTop (𝓝 L) := by
      rcases hsm with ha | hm
      · refine ⟨⨅ n, s n, ⟨le_ciInf fun n => (hsI n).1, ciInf_le ⟨u0, by rintro _ ⟨n, rfl⟩; exact (hsI n).1⟩ 0 |>.trans (hsI 0).2⟩, ?_⟩
        exact tendsto_atTop_ciInf ha.antitone ⟨u0, by rintro _ ⟨n, rfl⟩; exact (hsI n).1⟩
      · refine ⟨⨆ n, s n, ⟨(hsI 0).1.trans (le_ciSup ⟨b, by rintro _ ⟨n, rfl⟩; exact (hsI n).2⟩ 0), ciSup_le fun n => (hsI n).2⟩, ?_⟩
        exact tendsto_atTop_ciSup hm.monotone ⟨b, by rintro _ ⟨n, rfl⟩; exact (hsI n).2⟩
    rcases hlim with ⟨L, hLI, hLtend⟩
    have hL0 : 0 ≤ L := le_trans hu0 hLI.1
    let x0 : M := B.e.symm (mkH2 (s 0) v0 (le_trans hu0 (hsI 0).1))
    let z : M := B.e.symm (mkH2 L v0 hL0)
    have hL_tgt : mkH2 L v0 hL0 ∈ B.e.target := by rw [B.htarget]; exact ⟨hI hLI, hv0⟩
    have hz_src : z ∈ B.e.source := B.e.map_target hL_tgt
    have hz_u : (B.e z).1 0 = L := by rw [B.e.right_inv hL_tgt]; rfl
    have hseq_tend : Tendsto (fun n => B.e.symm (mkH2 (s n) v0 (le_trans hu0 (hsI n).1))) atTop (𝓝 z) := by
      have hcont_seg : ContinuousOn (fun t => B.e.symm ((𝓡∂ 2).symm (mkE2 t v0))) (Icc u0 b) := by
        refine B.e.continuousOn_invFun.comp
          ((𝓡∂ 2).continuous_symm.comp_continuousOn
            (continuous_mkE2.comp (continuous_id.prodMk continuous_const)).continuousOn) ?_
        intro t ht
        have hsym : (𝓡∂ 2).symm (mkE2 t v0) = mkH2 t v0 (le_trans hu0 ht.1) := by
          ext i; fin_cases i
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (le_trans hu0 ht.1), mkH2]
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
        dsimp only
        rw [hsym, B.htarget]; exact ⟨hI ht, hv0⟩
      have h1 : Tendsto (fun n => B.e.symm ((𝓡∂ 2).symm (mkE2 (s n) v0))) atTop
          (𝓝 (B.e.symm ((𝓡∂ 2).symm (mkE2 L v0)))) :=
        (hcont_seg.continuousWithinAt hLI).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hLtend (Filter.Eventually.of_forall hsI))
      have hsymL : (𝓡∂ 2).symm (mkE2 L v0) = mkH2 L v0 hL0 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hL0, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsymL] at h1
      refine h1.congr fun n => ?_
      have hsymn : (𝓡∂ 2).symm (mkE2 (s n) v0) = mkH2 (s n) v0 (le_trans hu0 (hsI n).1) := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (le_trans hu0 (hsI n).1), mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsymn]
    have hclosed : IsClosed {y : M | r x0 y} := (isCompact_leaf hLeaf x0).isClosed
    have hrz : r x0 z := hclosed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hrel)
    obtain ⟨δ, hδpos, hδ⟩ := discrete_leaf_uCoords hLeaf B x0 L ⟨z, hz_src, hrz, hz_u⟩
    have hev : ∀ᶠ n in atTop, |s n - L| < δ := by
      have := hLtend (Metric.ball_mem_nhds L hδpos)
      filter_upwards [this] with n hn
      simpa [Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have heqN : s N = L := by
      have hmN : mkH2 (s N) v0 (le_trans hu0 (hsI N).1) ∈ B.e.target := by rw [B.htarget]; exact ⟨hI (hsI N), hv0⟩
      have hsrcN := B.e.map_target hmN
      have huN : (B.e (B.e.symm (mkH2 (s N) v0 (le_trans hu0 (hsI N).1)))).1 0 = s N := by rw [B.e.right_inv hmN]; rfl
      have := hδ _ hsrcN (hrel N) (by rw [huN]; exact hN N le_rfl)
      rwa [huN] at this
    have heqN1 : s (N + 1) = L := by
      have hmN : mkH2 (s (N + 1)) v0 (le_trans hu0 (hsI (N + 1)).1) ∈ B.e.target := by rw [B.htarget]; exact ⟨hI (hsI (N + 1)), hv0⟩
      have hsrcN := B.e.map_target hmN
      have huN : (B.e (B.e.symm (mkH2 (s (N + 1)) v0 (le_trans hu0 (hsI (N + 1)).1)))).1 0 = s (N + 1) := by rw [B.e.right_inv hmN]; rfl
      have := hδ _ hsrcN (hrel (N + 1)) (by rw [huN]; exact hN (N + 1) (Nat.le_succ N))
      rwa [huN] at this
    rcases hsm with ha | hm
    · exact ne_of_lt (ha (Nat.lt_succ_self N)) (heqN1.trans heqN.symm)
    · exact ne_of_lt (hm (Nat.lt_succ_self N)) (heqN.trans heqN1.symm)
  -- Now prove h u = u by ruling out h u < u and u < h u!
  intro u hu
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case 1: h u < u. Iterate s n = h^[n] u!
    have hmaps : ∀ t ∈ Icc u0 u, h t ∈ Icc u0 u := by
      intro t ht
      have htI : t ∈ Icc u0 b := ⟨ht.1, le_trans ht.2 hu.2⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le ht.1 with rfl | hgt0
        · rw [hfix]
        · exact (hfix ▸ hmono (left_mem_Icc.mpr hub) htI hgt0).le
      · rcases eq_or_lt_of_le ht.2 with rfl | hltu
        · exact hlt.le
        · exact (hmono htI hu hltu).le.trans hlt.le
    let s : ℕ → ℝ := fun n => h^[n] u
    have hs_succ : ∀ n, s (n + 1) = h (s n) := fun n => Function.iterate_succ_apply' h n u
    have hs_in : ∀ n, s n ∈ Icc u0 u := by
      intro n; induction n with
      | zero => exact ⟨hu.1, le_rfl⟩
      | succ n ih => rw [hs_succ]; exact hmaps (s n) ih
    have hs_decr : ∀ n, s (n + 1) < s n := by
      intro n; induction n with
      | zero => exact hlt
      | succ n ih =>
        have h1 := hmono ⟨(hs_in (n + 1)).1, (hs_in (n + 1)).2.trans hu.2⟩
          ⟨(hs_in n).1, (hs_in n).2.trans hu.2⟩ ih
        rwa [← hs_succ (n + 1), ← hs_succ n] at h1
    have hsI : ∀ n, s n ∈ Icc u0 b := fun n => ⟨(hs_in n).1, (hs_in n).2.trans hu.2⟩
    have hrel : ∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans hu0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans hu0 (hsI n).1))) := by
      intro n; induction n with
      | zero => exact Setoid.refl _
      | succ n ih =>
        obtain ⟨hu', _, hrstep⟩ := hleaf (s n) (hsI n)
        have heq_pt : mkH2 (h (s n)) v0 hu' = mkH2 (s (n + 1)) v0 (le_trans hu0 (hsI (n + 1)).1) := by
          ext i; fin_cases i; exact (hs_succ n).symm; rfl
        rw [heq_pt] at hrstep
        exact Setoid.trans ih hrstep
    exact hno_mono_seq s hsI (Or.inl (strictAnti_nat_of_succ_lt hs_decr)) hrel
  · -- Case 2: u < h u. Build inverse orbit directly by recursion using IVT!
    have hstep : ∀ t ∈ Icc u0 u, t < h t → ∃ t' ∈ Icc u0 u, h t' = t ∧ t' < t ∧ t' < h t' := by
      intro t ht hlt_t
      have hsub : Icc u0 t ⊆ Icc u0 b := Icc_subset_Icc_right (ht.2.trans hu.2)
      have ht_img : t ∈ Icc (h u0) (h t) := ⟨by rw [hfix]; exact ht.1, hlt_t.le⟩
      obtain ⟨t', ht', hht'⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) ht_img
      have ht'_lt : t' < t := lt_of_le_of_ne ht'.2 (fun heq => by rw [heq] at hht'; exact ne_of_lt hlt_t hht'.symm)
      exact ⟨t', ⟨ht'.1, ht'.2.trans ht.2⟩, hht', ht'_lt, by rwa [hht']⟩
    -- Build sequence (s n, proofs) via Nat.rec!
    let P (t : ℝ) : Prop := t ∈ Icc u0 u ∧ t < h t
    let hstepP : ∀ x : Subtype P, Subtype P := fun x =>
      let ex := hstep x.1 x.2.1 x.2.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.2.2⟩
    let seq : ℕ → Subtype P := fun n => Nat.rec ⟨u, ⟨hu.1, le_rfl⟩, hgt⟩ (fun _ cur => hstepP cur) n
    let s : ℕ → ℝ := fun n => (seq n).1
    have hs_eq : ∀ n, h (s (n + 1)) = s n := fun n => by
      dsimp only [s, seq, hstepP]
      exact (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.1
    have hs_decr : ∀ n, s (n + 1) < s n := fun n => by
      dsimp only [s, seq, hstepP]
      exact (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.2.1
    have hsI : ∀ n, s n ∈ Icc u0 b := fun n => ⟨(seq n).2.1.1, (seq n).2.1.2.trans hu.2⟩
    have hrel : ∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans hu0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans hu0 (hsI n).1))) := by
      intro n; induction n with
      | zero => exact Setoid.refl _
      | succ n ih =>
        obtain ⟨hu', _, hrstep⟩ := hleaf (s (n + 1)) (hsI (n + 1))
        have heq_pt : mkH2 (h (s (n + 1))) v0 hu' = mkH2 (s n) v0 (le_trans hu0 (hsI n).1) := by
          ext i; fin_cases i; exact hs_eq n; rfl
        rw [heq_pt] at hrstep
        exact Setoid.trans ih (Setoid.symm hrstep)
    exact hno_mono_seq s hsI (Or.inl (strictAnti_nat_of_succ_lt hs_decr)) hrel

/-- Left-sided trivial holonomy on `[a, u0]` (for interior leaves). -/
lemma holonomy_eq_id_left {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B : FBox A r) {a u0 v0 : ℝ} (ha0 : 0 ≤ a) (hau : a ≤ u0)
    (hI : Icc a u0 ⊆ Ioo B.a B.b) (hv0 : v0 ∈ Ioo B.c B.d)
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Icc a u0)) (hmono : StrictMonoOn h (Icc a u0))
    (hfix : h u0 = u0)
    (hleaf : ∀ (u : ℝ) (hu : u ∈ Icc a u0), ∃ hu' : 0 ≤ h u, h u ∈ Ioo B.a B.b ∧
      r (B.e.symm (mkH2 u v0 (le_trans ha0 hu.1)))
        (B.e.symm (mkH2 (h u) v0 hu'))) :
    ∀ u ∈ Icc a u0, h u = u := by
  -- Clean helper for monotone convergent sequence on a single leaf:
  have hno_mono_seq : ∀ (s : ℕ → ℝ) (hsI : ∀ n, s n ∈ Icc a u0),
      (StrictAnti s ∨ StrictMono s) →
      (∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans ha0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans ha0 (hsI n).1)))) → False := by
    intro s hsI hsm hrel
    have hlim : ∃ L ∈ Icc a u0, Tendsto s atTop (𝓝 L) := by
      rcases hsm with ha | hm
      · refine ⟨⨅ n, s n, ⟨le_ciInf fun n => (hsI n).1, ciInf_le ⟨a, by rintro _ ⟨n, rfl⟩; exact (hsI n).1⟩ 0 |>.trans (hsI 0).2⟩, ?_⟩
        exact tendsto_atTop_ciInf ha.antitone ⟨a, by rintro _ ⟨n, rfl⟩; exact (hsI n).1⟩
      · refine ⟨⨆ n, s n, ⟨(hsI 0).1.trans (le_ciSup ⟨u0, by rintro _ ⟨n, rfl⟩; exact (hsI n).2⟩ 0), ciSup_le fun n => (hsI n).2⟩, ?_⟩
        exact tendsto_atTop_ciSup hm.monotone ⟨u0, by rintro _ ⟨n, rfl⟩; exact (hsI n).2⟩
    rcases hlim with ⟨L, hLI, hLtend⟩
    have hL0 : 0 ≤ L := le_trans ha0 hLI.1
    let x0 : M := B.e.symm (mkH2 (s 0) v0 (le_trans ha0 (hsI 0).1))
    let z : M := B.e.symm (mkH2 L v0 hL0)
    have hL_tgt : mkH2 L v0 hL0 ∈ B.e.target := by rw [B.htarget]; exact ⟨hI hLI, hv0⟩
    have hz_src : z ∈ B.e.source := B.e.map_target hL_tgt
    have hz_u : (B.e z).1 0 = L := by rw [B.e.right_inv hL_tgt]; rfl
    have hseq_tend : Tendsto (fun n => B.e.symm (mkH2 (s n) v0 (le_trans ha0 (hsI n).1))) atTop (𝓝 z) := by
      have hcont_seg : ContinuousOn (fun t => B.e.symm ((𝓡∂ 2).symm (mkE2 t v0))) (Icc a u0) := by
        refine B.e.continuousOn_invFun.comp
          ((𝓡∂ 2).continuous_symm.comp_continuousOn
            (continuous_mkE2.comp (continuous_id.prodMk continuous_const)).continuousOn) ?_
        intro t ht
        have hsym : (𝓡∂ 2).symm (mkE2 t v0) = mkH2 t v0 (le_trans ha0 ht.1) := by
          ext i; fin_cases i
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (le_trans ha0 ht.1), mkH2]
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
        dsimp only
        rw [hsym, B.htarget]; exact ⟨hI ht, hv0⟩
      have h1 : Tendsto (fun n => B.e.symm ((𝓡∂ 2).symm (mkE2 (s n) v0))) atTop
          (𝓝 (B.e.symm ((𝓡∂ 2).symm (mkE2 L v0)))) :=
        (hcont_seg.continuousWithinAt hLI).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hLtend (Filter.Eventually.of_forall hsI))
      have hsymL : (𝓡∂ 2).symm (mkE2 L v0) = mkH2 L v0 hL0 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hL0, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsymL] at h1
      refine h1.congr fun n => ?_
      have hsymn : (𝓡∂ 2).symm (mkE2 (s n) v0) = mkH2 (s n) v0 (le_trans ha0 (hsI n).1) := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (le_trans ha0 (hsI n).1), mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsymn]
    have hclosed : IsClosed {y : M | r x0 y} := (isCompact_leaf hLeaf x0).isClosed
    have hrz : r x0 z := hclosed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hrel)
    obtain ⟨δ, hδpos, hδ⟩ := discrete_leaf_uCoords hLeaf B x0 L ⟨z, hz_src, hrz, hz_u⟩
    have hev : ∀ᶠ n in atTop, |s n - L| < δ := by
      have := hLtend (Metric.ball_mem_nhds L hδpos)
      filter_upwards [this] with n hn
      simpa [Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have heqN : s N = L := by
      have hmN : mkH2 (s N) v0 (le_trans ha0 (hsI N).1) ∈ B.e.target := by rw [B.htarget]; exact ⟨hI (hsI N), hv0⟩
      have hsrcN := B.e.map_target hmN
      have huN : (B.e (B.e.symm (mkH2 (s N) v0 (le_trans ha0 (hsI N).1)))).1 0 = s N := by rw [B.e.right_inv hmN]; rfl
      have := hδ _ hsrcN (hrel N) (by rw [huN]; exact hN N le_rfl)
      rwa [huN] at this
    have heqN1 : s (N + 1) = L := by
      have hmN : mkH2 (s (N + 1)) v0 (le_trans ha0 (hsI (N + 1)).1) ∈ B.e.target := by rw [B.htarget]; exact ⟨hI (hsI (N + 1)), hv0⟩
      have hsrcN := B.e.map_target hmN
      have huN : (B.e (B.e.symm (mkH2 (s (N + 1)) v0 (le_trans ha0 (hsI (N + 1)).1)))).1 0 = s (N + 1) := by rw [B.e.right_inv hmN]; rfl
      have := hδ _ hsrcN (hrel (N + 1)) (by rw [huN]; exact hN (N + 1) (Nat.le_succ N))
      rwa [huN] at this
    rcases hsm with ha | hm
    · exact ne_of_lt (ha (Nat.lt_succ_self N)) (heqN1.trans heqN.symm)
    · exact ne_of_lt (hm (Nat.lt_succ_self N)) (heqN.trans heqN1.symm)
  intro u hu
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Case 1: h u < u < u0. Use inverse of h on [u, u0] via IVT!
    have hstep : ∀ t ∈ Icc u u0, h t < t → ∃ t' ∈ Icc u u0, h t' = t ∧ t < t' ∧ h t' < t' := by
      intro t ht hlt_t
      have hsub : Icc t u0 ⊆ Icc a u0 := Icc_subset_Icc_left (hu.1.trans ht.1)
      have ht_img : t ∈ Icc (h t) (h u0) := ⟨hlt_t.le, by rw [hfix]; exact ht.2⟩
      obtain ⟨t', ht', hht'⟩ := intermediate_value_Icc ht.2 (hcont.mono hsub) ht_img
      have ht'_gt : t < t' := lt_of_le_of_ne ht'.1 (fun heq => by rw [← heq] at hht'; exact ne_of_lt hlt_t hht')
      exact ⟨t', ⟨ht.1.trans ht'.1, ht'.2⟩, hht', ht'_gt, by rwa [hht']⟩
    let P (t : ℝ) : Prop := t ∈ Icc u u0 ∧ h t < t
    let hstepP : ∀ x : Subtype P, Subtype P := fun x =>
      let ex := hstep x.1 x.2.1 x.2.2
      ⟨Classical.choose ex, (Classical.choose_spec ex).1, (Classical.choose_spec ex).2.2.2⟩
    let seq : ℕ → Subtype P := fun n => Nat.rec ⟨u, ⟨le_rfl, hu.2⟩, hlt⟩ (fun _ cur => hstepP cur) n
    let s : ℕ → ℝ := fun n => (seq n).1
    have hs_eq : ∀ n, h (s (n + 1)) = s n := fun n => by
      dsimp only [s, seq, hstepP]
      exact (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.1
    have hs_incr : ∀ n, s n < s (n + 1) := fun n => by
      dsimp only [s, seq, hstepP]
      exact (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.2.1
    have hsI : ∀ n, s n ∈ Icc a u0 := fun n => ⟨hu.1.trans (seq n).2.1.1, (seq n).2.1.2⟩
    have hrel : ∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans ha0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans ha0 (hsI n).1))) := by
      intro n; induction n with
      | zero => exact Setoid.refl _
      | succ n ih =>
        obtain ⟨hu', _, hrstep⟩ := hleaf (s (n + 1)) (hsI (n + 1))
        have heq_pt : mkH2 (h (s (n + 1))) v0 hu' = mkH2 (s n) v0 (le_trans ha0 (hsI n).1) := by
          ext i; fin_cases i; exact hs_eq n; rfl
        rw [heq_pt] at hrstep
        exact Setoid.trans ih (Setoid.symm hrstep)
    exact hno_mono_seq s hsI (Or.inr (strictMono_nat_of_lt_succ hs_incr)) hrel
  · -- Case 2: u < h u ≤ u0. Iterate s n = h^[n] u!
    have hmaps : ∀ t ∈ Icc u u0, h t ∈ Icc u u0 := by
      intro t ht
      have htI : t ∈ Icc a u0 := ⟨hu.1.trans ht.1, ht.2⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le ht.1 with rfl | hgtu
        · exact hgt.le
        · exact hgt.le.trans (hmono hu htI hgtu).le
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt0
        · rw [hfix]
        · exact (hfix ▸ hmono htI (right_mem_Icc.mpr hau) hlt0).le
    let s : ℕ → ℝ := fun n => h^[n] u
    have hs_succ : ∀ n, s (n + 1) = h (s n) := fun n => Function.iterate_succ_apply' h n u
    have hs_in : ∀ n, s n ∈ Icc u u0 := by
      intro n; induction n with
      | zero => exact ⟨le_rfl, hu.2⟩
      | succ n ih => rw [hs_succ]; exact hmaps (s n) ih
    have hs_incr : ∀ n, s n < s (n + 1) := by
      intro n; induction n with
      | zero => exact hgt
      | succ n ih =>
        have h1 := hmono ⟨hu.1.trans (hs_in n).1, (hs_in n).2⟩
          ⟨hu.1.trans (hs_in (n + 1)).1, (hs_in (n + 1)).2⟩ ih
        rwa [← hs_succ (n + 1), ← hs_succ n] at h1
    have hsI : ∀ n, s n ∈ Icc a u0 := fun n => ⟨hu.1.trans (hs_in n).1, (hs_in n).2⟩
    have hrel : ∀ n, r (B.e.symm (mkH2 (s 0) v0 (le_trans ha0 (hsI 0).1)))
        (B.e.symm (mkH2 (s n) v0 (le_trans ha0 (hsI n).1))) := by
      intro n; induction n with
      | zero => exact Setoid.refl _
      | succ n ih =>
        obtain ⟨hu', _, hrstep⟩ := hleaf (s n) (hsI n)
        have heq_pt : mkH2 (h (s n)) v0 hu' = mkH2 (s (n + 1)) v0 (le_trans ha0 (hsI (n + 1)).1) := by
          ext i; fin_cases i; exact (hs_succ n).symm; rfl
        rw [heq_pt] at hrstep
        exact Setoid.trans ih hrstep
    exact hno_mono_seq s hsI (Or.inr (strictMono_nat_of_lt_succ hs_incr)) hrel

/-! ### Section 3B: Cyclic positively-oriented `FBox` cover of any leaf -/

/-- Direct Lebesgue-number covering of `[0, 1]` by uniform subintervals of length `1 / k` (`k ≥ 3`). -/
lemma lebesgue_Icc01 {ι : Type*} (U : ι → Set ℝ) (hopen : ∀ i, IsOpen (U i))
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, U i) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ j : Fin k, ∃ i : ι,
      Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) ⊆ U i := by
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, ∃ r > 0, Ioo (t - r) (t + r) ⊆ U i := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ht)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hopen i) t hi
    exact ⟨i, r, hr, fun s hs => hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩
  let rOf (t : Icc (0 : ℝ) 1) : ℝ := Classical.choose (Classical.choose_spec (hex t.1 t.2))
  let iOf (t : Icc (0 : ℝ) 1) : ι := Classical.choose (hex t.1 t.2)
  have hrPos : ∀ t : Icc (0 : ℝ) 1, 0 < rOf t := fun t =>
    (Classical.choose_spec (Classical.choose_spec (hex t.1 t.2))).1
  have hrSub : ∀ t : Icc (0 : ℝ) 1, Ioo (t.1 - rOf t) (t.1 + rOf t) ⊆ U (iOf t) := fun t =>
    (Classical.choose_spec (Classical.choose_spec (hex t.1 t.2))).2
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 => Ioo (t.1 - rOf t / 2) (t.1 + rOf t / 2))
    (fun _ => isOpen_Ioo)
    (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, by have := hrPos ⟨t, ht⟩; exact ⟨by linarith, by linarith⟩⟩)
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hFcov (left_mem_Icc.mpr zero_le_one)
    simp [hempty] at h0
  let δ : ℝ := F.inf' hFne (fun t => rOf t / 2)
  have hδpos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro t _; have := hrPos t; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let k : ℕ := max 3 m
  have hk3 : 3 ≤ k := le_max_left 3 m
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hk3)
  have hk_lt : (1 : ℝ) / k < δ := by
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 m
    have h1 : 1 / δ < (k : ℝ) := lt_of_lt_of_le hm hmk
    exact (div_lt_iff₀ hkpos).mpr ((div_lt_iff₀ hδpos).mp h1 |>.trans_eq (mul_comm _ _))
  refine ⟨k, hk3, fun j => ?_⟩
  have hj_mem : (j : ℝ) / k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, (div_le_one hkpos).mpr ?_⟩
    exact_mod_cast j.isLt.le
  obtain ⟨t, htF, hjt⟩ := mem_iUnion₂.mp (hFcov hj_mem)
  have hδle : δ ≤ rOf t / 2 := Finset.inf'_le (fun t => rOf t / 2) htF
  refine ⟨iOf t, fun s hs => hrSub t ⟨?_, ?_⟩⟩
  · linarith [hjt.1, hs.1, hδle, hk_lt]
  · have hlen : ((j : ℕ) + 1 : ℝ) / k = (j : ℝ) / k + 1 / k := by ring
    linarith [hjt.2, hs.2, hlen, hδle, hk_lt]

/-- If `HasDerivAt f d x` with `d < 0` (resp. `0 < d`), `f` cannot be locally monotone in the opposite direction. -/
lemma not_strictMonoOn_of_hasDerivAt_neg {f : ℝ → ℝ} {d x a b : ℝ}
    (hx : x ∈ Ioo a b) (hd : HasDerivAt f d x) (hneg : d < 0)
    (hm : StrictMonoOn f (Ioo a b)) : False := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi x))
  have hs : Ioi x \ {x} = Ioi x := by
    ext t; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_gt
  rw [hs] at hslope
  have hge : 0 ≤ d := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx.2)] with t ht_gt ht_lt
    rw [slope_def_field]
    have hnum : 0 < f t - f x := sub_pos.mpr (hm hx ⟨lt_trans hx.1 ht_gt, ht_lt⟩ ht_gt)
    have hden : 0 < t - x := sub_pos.mpr ht_gt
    exact (div_pos hnum hden).le
  linarith

lemma not_strictAntiOn_of_hasDerivAt_pos {f : ℝ → ℝ} {d x a b : ℝ}
    (hx : x ∈ Ioo a b) (hd : HasDerivAt f d x) (hpos : 0 < d)
    (ha : StrictAntiOn f (Ioo a b)) : False := by
  have hm : StrictMonoOn (fun t => -f t) (Ioo a b) := fun u hu v hv huv => neg_lt_neg (ha hu hv huv)
  exact not_strictMonoOn_of_hasDerivAt_neg hx hd.neg (neg_lt_zero.mpr hpos) hm

/-- Shrink a single-plaque `FBox` around `y ∈ Leaf x0` so the plaque lifts to a monotone/antitone
function `ℓ : Ioo c d → ℝ` of diameter `< 1/2`. -/
lemma local_lift_of_FBox {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    {x0 : M} (φ : {y : M | r x0 y} ≃ₜ S1)
    (B : FBox A r) {y : {z : M | r x0 z}} (hy : y.1 ∈ B.e.source)
    (hsingle : ∀ z ∈ B.e.source, r x0 z ↔ (B.e z).1 0 = (B.e y.1).1 0) :
    ∃ (B' : FBox A r) (ℓ : ℝ → ℝ),
      y.1 ∈ B'.e.source ∧ B'.e.source ⊆ B.e.source ∧ B.a ≤ B'.a ∧ B'.b ≤ B.b ∧
      (∀ z, B'.e z = B.e z) ∧ (∀ p, B'.e.symm p = B.e.symm p) ∧
      (∀ z ∈ B'.e.source, r x0 z ↔ (B'.e z).1 0 = (B'.e y.1).1 0) ∧
      ContinuousOn ℓ (Ioo B'.c B'.d) ∧
      (StrictMonoOn ℓ (Ioo B'.c B'.d) ∨ StrictAntiOn ℓ (Ioo B'.c B'.d)) ∧
      (∀ s ∈ Ioo B'.c B'.d,
        ∃ hr : r x0 (B'.e.symm (mkH2 ((B'.e y.1).1 0) s (B'.e y.1).2)),
          (ℓ s : S1) = φ ⟨B'.e.symm (mkH2 ((B'.e y.1).1 0) s (B'.e y.1).2), hr⟩) ∧
      (∀ s ∈ Ioo B'.c B'.d, |ℓ s - ℓ ((B'.e y.1).1 1)| < 1 / 4) := by
  set u := (B.e y.1).1 0
  set v0 := (B.e y.1).1 1
  have hu : 0 ≤ u := (B.e y.1).2
  have hyt : B.e y.1 ∈ B.e.target := B.e.map_source hy
  rw [B.htarget] at hyt
  obtain ⟨a0, ha0⟩ := QuotientAddGroup.mk_surjective (φ y)
  let eS := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a0 - 1 / 2)
  have ha0_src : a0 ∈ eS.source := by
    change a0 ∈ Ioo (a0 - 1 / 2) (a0 - 1 / 2 + 1); constructor <;> linarith
  have ha0_tgt : φ y ∈ eS.target := by
    rw [← ha0]; exact eS.map_source ha0_src
  have ha0_symm : eS.symm (φ y) = a0 := by
    rw [← ha0]; exact eS.left_inv ha0_src
  -- Continuous plaque map γ : ℝ → {z | r x0 z} on Ioo B.c B.d
  let γ : ℝ → {z : M | r x0 z} := fun s =>
    if hs : s ∈ Ioo B.c B.d then
      ⟨B.e.symm (mkH2 u s hu), by
        have hm : mkH2 u s hu ∈ B.e.target := by rw [B.htarget]; exact ⟨hyt.1, hs⟩
        have hsrc := B.e.map_target hm
        have h0 : (B.e (B.e.symm (mkH2 u s hu))).1 0 = u := by rw [B.e.right_inv hm]; rfl
        exact (hsingle _ hsrc).mpr h0⟩
    else y
  have hγ_cont : ContinuousOn γ (Ioo B.c B.d) := by
    have h1 : ContinuousOn (fun s => B.e.symm (mkH2 u s hu)) (Ioo B.c B.d) :=
      B.e.continuousOn_invFun.comp
        (Continuous.subtype_mk (continuous_mkE2.comp (continuous_const.prodMk continuous_id)) _).continuousOn
        (fun s hs => by rw [B.htarget]; exact ⟨hyt.1, hs⟩)
    have h2 : ContinuousOn (fun s => (γ s).1) (Ioo B.c B.d) :=
      h1.congr fun s hs => by simp only [γ, dif_pos hs]
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h2) _)
  have hγ_v0 : γ v0 = y := by
    ext
    dsimp only [γ]
    rw [dif_pos hyt.2]
    change B.e.symm (mkH2 u v0 hu) = y.1
    have hH2 : mkH2 u v0 hu = B.e y.1 := by ext i; fin_cases i <;> rfl
    rw [hH2, B.e.left_inv hy]
  -- Pull back eS.target and Ioo (a0 - 1/4) (a0 + 1/4) around v0!
  have hφγ_cont : ContinuousAt (fun s => φ (γ s)) v0 :=
    (φ.continuous.comp_continuousOn hγ_cont).continuousAt (isOpen_Ioo.mem_nhds hyt.2)
  have hmem_tgt : (fun s => φ (γ s)) ⁻¹' eS.target ∈ 𝓝 v0 :=
    hφγ_cont.preimage_mem_nhds (eS.open_target.mem_nhds (by rw [hγ_v0]; exact ha0_tgt))
  have hℓ_cont_at : ContinuousAt (fun s => eS.symm (φ (γ s))) v0 :=
    (eS.continuousOn_invFun.continuousAt (eS.open_target.mem_nhds (by rw [hγ_v0]; exact ha0_tgt))).comp hφγ_cont
  have hmem_ball : (fun s => eS.symm (φ (γ s))) ⁻¹' Ioo (a0 - 1 / 4) (a0 + 1 / 4) ∈ 𝓝 v0 :=
    hℓ_cont_at.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hγ_v0, ha0_symm]; constructor <;> linarith))
  have hmem_all : (Ioo B.c B.d) ∩ ((fun s => φ (γ s)) ⁻¹' eS.target) ∩
      ((fun s => eS.symm (φ (γ s))) ⁻¹' Ioo (a0 - 1 / 4) (a0 + 1 / 4)) ∈ 𝓝 v0 :=
    Filter.inter_mem (Filter.inter_mem (isOpen_Ioo.mem_nhds hyt.2) hmem_tgt) hmem_ball
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hmem_all
  have hδsub : Ioo (v0 - δ) (v0 + δ) ⊆ Ioo B.c B.d := fun s hs =>
    (hδball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])).1.1
  have hc' : B.c ≤ v0 - δ := by
    by_contra hlt; push Not at hlt
    have hlt_min : v0 - δ < min B.c v0 := lt_min hlt (by linarith)
    have hmid : (v0 - δ + min B.c v0) / 2 ∈ Ioo (v0 - δ) (v0 + δ) := by
      have : min B.c v0 ≤ v0 := min_le_right _ _
      constructor <;> linarith
    have := (hδsub hmid).1
    have : min B.c v0 ≤ B.c := min_le_left _ _
    linarith
  have hd' : v0 + δ ≤ B.d := by
    by_contra hlt; push Not at hlt
    have hmax_lt : max B.d v0 < v0 + δ := max_lt hlt (by linarith)
    have hmid : (max B.d v0 + (v0 + δ)) / 2 ∈ Ioo (v0 - δ) (v0 + δ) := by
      have : v0 ≤ max B.d v0 := le_max_right _ _
      constructor <;> linarith
    have := (hδsub hmid).2
    have : B.d ≤ max B.d v0 := le_max_left _ _
    linarith
  let B' := B.shrink le_rfl le_rfl hc' hd'
  let ℓ : ℝ → ℝ := fun s => eS.symm (φ (γ s))
  have hB'_Ioo : Ioo B'.c B'.d = Ioo (v0 - δ) (v0 + δ) := rfl
  have hmem_of_Ioo : ∀ s ∈ Ioo B'.c B'.d, s ∈ Metric.ball v0 δ := fun s hs => by
    rw [hB'_Ioo] at hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hℓ_cont : ContinuousOn ℓ (Ioo B'.c B'.d) :=
    eS.continuousOn_invFun.comp (φ.continuous.comp_continuousOn (hγ_cont.mono hδsub))
      (fun s hs => (hδball (hmem_of_Ioo s hs)).1.2)
  have hℓ_inj : InjOn ℓ (Ioo B'.c B'.d) := by
    intro s1 hs1 s2 hs2 hEq
    have hm1 : φ (γ s1) ∈ eS.target := (hδball (hmem_of_Ioo s1 hs1)).1.2
    have hm2 : φ (γ s2) ∈ eS.target := (hδball (hmem_of_Ioo s2 hs2)).1.2
    have hφeq : φ (γ s1) = φ (γ s2) := by
      rw [← eS.right_inv hm1, ← eS.right_inv hm2]; exact congrArg eS hEq
    have hγeq : (γ s1).1 = (γ s2).1 := congrArg Subtype.val (φ.injective hφeq)
    simp only [γ, dif_pos (hδsub hs1), dif_pos (hδsub hs2)] at hγeq
    have ht1 : mkH2 u s1 hu ∈ B.e.target := by rw [B.htarget]; exact ⟨hyt.1, hδsub hs1⟩
    have ht2 : mkH2 u s2 hu ∈ B.e.target := by rw [B.htarget]; exact ⟨hyt.1, hδsub hs2⟩
    exact congrArg (fun p : H2 => p.1 1) (B.e.symm.injOn ht1 ht2 hγeq)
  refine ⟨B', ℓ, ⟨hy, hyt.1, by change v0 ∈ Ioo (v0 - δ) (v0 + δ); constructor <;> linarith⟩,
    fun _ h => h.1, le_rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun z hz => hsingle z hz.1,
    hℓ_cont, strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Ioo hℓ_cont hℓ_inj, ?_, ?_⟩
  · intro s hs
    have hsB : s ∈ Ioo B.c B.d := hδsub hs
    have hm : φ (γ s) ∈ eS.target := (hδball (hmem_of_Ioo s hs)).1.2
    refine ⟨by
      have ht : mkH2 u s hu ∈ B.e.target := by rw [B.htarget]; exact ⟨hyt.1, hsB⟩
      exact (hsingle _ (B.e.map_target ht)).mpr (by rw [B.e.right_inv ht]; rfl), ?_⟩
    change eS (eS.symm (φ (γ s))) = _
    rw [eS.right_inv hm]
    congr 1; ext; dsimp only [γ]; rw [dif_pos hsB]; rfl
  · intro s hs
    have hb : ℓ s ∈ Ioo (a0 - 1 / 4) (a0 + 1 / 4) := (hδball (hmem_of_Ioo s hs)).2
    have hv0_eq : ℓ ((B'.e y.1).1 1) = a0 := by change eS.symm (φ (γ v0)) = a0; rw [hγ_v0, ha0_symm]
    rw [hv0_eq, abs_lt]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Comparing plaque lifts of two overlapping `FBox`es at a common leaf point `y`:
the signs of `ℓ1`, `ℓ2` agree iff `∂_v T_1(y) > 0` (iff `∂_u T_0(y) > 0`). -/
lemma plaque_lifts_vs_transDeriv {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    {x0 : M} (φ : {y : M | r x0 y} ≃ₜ S1)
    (B1 B2 : FBox A r) {y : {z : M | r x0 z}}
    (hy1 : y.1 ∈ B1.e.source) (hy2 : y.1 ∈ B2.e.source)
    {ℓ1 ℓ2 : ℝ → ℝ}
    (h1c : ContinuousOn ℓ1 (Ioo B1.c B1.d)) (h2c : ContinuousOn ℓ2 (Ioo B2.c B2.d))
    (h1coe : ∀ s ∈ Ioo B1.c B1.d,
      ∃ hr : r x0 (B1.e.symm (mkH2 ((B1.e y.1).1 0) s (B1.e y.1).2)),
        (ℓ1 s : S1) = φ ⟨B1.e.symm (mkH2 ((B1.e y.1).1 0) s (B1.e y.1).2), hr⟩)
    (h2coe : ∀ s ∈ Ioo B2.c B2.d,
      ∃ hr : r x0 (B2.e.symm (mkH2 ((B2.e y.1).1 0) s (B2.e y.1).2)),
        (ℓ2 s : S1) = φ ⟨B2.e.symm (mkH2 ((B2.e y.1).1 0) s (B2.e y.1).2), hr⟩) :
    (StrictMonoOn ℓ1 (Ioo B1.c B1.d) → StrictMonoOn ℓ2 (Ioo B2.c B2.d) →
      0 < (transDeriv B1.e B2.e y.1 (mkE2 1 0)) 0 ∧ 0 < (transDeriv B1.e B2.e y.1 (mkE2 0 1)) 1) ∧
    (0 < (transDeriv B1.e B2.e y.1 (mkE2 0 1)) 1 →
      StrictMonoOn ℓ1 (Ioo B1.c B1.d) → ¬ StrictAntiOn ℓ2 (Ioo B2.c B2.d)) := by
  -- Shrink B1 around y.1 inside B2.e.source so the plaque segment stays in B1 ∩ B2!
  obtain ⟨B1', hy1', hsub2, hsub1, heq1, hsymm1⟩ := B1.exists_shrink_subset hy1 B2.e.open_source hy2
  set u1 := (B1.e y.1).1 0
  set v1 := (B1.e y.1).1 1
  have hu1 : 0 ≤ u1 := (B1.e y.1).2
  set u2 := (B2.e y.1).1 0
  have hu2 : 0 ≤ u2 := (B2.e y.1).2
  have hy1'_t : B1'.e y.1 ∈ B1'.e.target := B1'.e.map_source hy1'
  rw [B1'.htarget, heq1 y.1] at hy1'_t
  let τ : ℝ → ℝ := fun s => (transMap B1.e B2.e (mkE2 u1 s)) 1
  have hτ_deriv : HasDerivAt τ ((transDeriv B1.e B2.e y.1 (mkE2 0 1)) 1) v1 :=
    hasDerivAt_transMap_snd B1 B2 hy1 hy2
  have hsub_cd : Ioo B1'.c B1'.d ⊆ Ioo B1.c B1.d := by
    intro s hs
    have hp : mkH2 u1 s hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨hy1'_t.1, hs⟩
    have hx := hsub1 (B1'.e.map_target hp)
    have hpt := B1.e.map_source hx
    rw [← heq1, B1'.e.right_inv hp, B1.htarget] at hpt
    exact hpt.2
  have hτ_maps : ∀ s ∈ Ioo B1'.c B1'.d,
      B1.e.symm (mkH2 u1 s hu1) ∈ B2.e.source ∧
      (B2.e (B1.e.symm (mkH2 u1 s hu1))).1 0 = u2 ∧
      τ s ∈ Ioo B2.c B2.d ∧
      B1.e.symm (mkH2 u1 s hu1) = B2.e.symm (mkH2 u2 (τ s) hu2) := by
    intro s hs
    have hp : mkH2 u1 s hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨hy1'_t.1, hs⟩
    have hx' : B1'.e.symm (mkH2 u1 s hu1) ∈ B1'.e.source := B1'.e.map_target hp
    have hx2 : B1.e.symm (mkH2 u1 s hu1) ∈ B2.e.source := by rw [← hsymm1]; exact hsub2 hx'
    have hconst : (transMap B1.e B2.e (mkE2 u1 s)) 0 = (transMap B1.e B2.e (mkE2 u1 v1)) 0 := by
      rcases le_total v1 s with hle | hle
      · exact transMap_fst_const_on_plaque hLeaf B1 B2 hu1 hle (fun t ht => by
          have htI : t ∈ Ioo B1'.c B1'.d := ⟨lt_of_lt_of_le hy1'_t.2.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩
          have htp : mkH2 u1 t hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨hy1'_t.1, htI⟩
          have htx := B1'.e.map_target htp
          have htp1 : mkH2 u1 t hu1 ∈ B1.e.target := by
            have := B1.e.map_source (hsub1 htx); rwa [← heq1, B1'.e.right_inv htp] at this
          exact ⟨htp1, by rw [← hsymm1]; exact hsub2 htx⟩) s (right_mem_Icc.mpr hle)
      · exact (transMap_fst_const_on_plaque hLeaf B1 B2 hu1 hle (fun t ht => by
          have htI : t ∈ Ioo B1'.c B1'.d := ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 hy1'_t.2.2⟩
          have htp : mkH2 u1 t hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨hy1'_t.1, htI⟩
          have htx := B1'.e.map_target htp
          have htp1 : mkH2 u1 t hu1 ∈ B1.e.target := by
            have := B1.e.map_source (hsub1 htx); rwa [← heq1, B1'.e.right_inv htp] at this
          exact ⟨htp1, by rw [← hsymm1]; exact hsub2 htx⟩) v1 (right_mem_Icc.mpr hle)).symm
    have hsym : ∀ t : ℝ, (𝓡∂ 2).symm (mkE2 u1 t) = mkH2 u1 t hu1 := fun t => by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu1, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    have hu2_eq : (B2.e (B1.e.symm (mkH2 u1 s hu1))).1 0 = u2 := by
      change (transMap B1.e B2.e (mkE2 u1 s)) 0 = _ at hconst
      have h1 : (transMap B1.e B2.e (mkE2 u1 s)) 0 = (B2.e (B1.e.symm (mkH2 u1 s hu1))).1 0 := by
        change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u1 s)))).1 0 = _; rw [hsym]
      have h2 : (transMap B1.e B2.e (mkE2 u1 v1)) 0 = u2 := by
        change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u1 v1)))).1 0 = u2
        rw [hsym]
        have hH2 : mkH2 u1 v1 hu1 = B1.e y.1 := by ext i; fin_cases i <;> rfl
        rw [hH2, B1.e.left_inv hy1]
      linarith
    have hτ_eq : τ s = (B2.e (B1.e.symm (mkH2 u1 s hu1))).1 1 := by
      change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u1 s)))).1 1 = _; rw [hsym]
    have h2t : B2.e (B1.e.symm (mkH2 u1 s hu1)) ∈ B2.e.target := B2.e.map_source hx2
    rw [B2.htarget] at h2t
    refine ⟨hx2, hu2_eq, by rw [hτ_eq]; exact h2t.2, ?_⟩
    have hH2 : mkH2 u2 (τ s) hu2 = B2.e (B1.e.symm (mkH2 u1 s hu1)) := by
      ext i; fin_cases i
      · exact hu2_eq.symm
      · exact hτ_eq
    rw [hH2, B2.e.left_inv hx2]
  have hτ_cont : ContinuousOn τ (Ioo B1'.c B1'.d) := by
    have h1 : ContinuousOn (fun s => B1.e.symm (mkH2 u1 s hu1)) (Ioo B1'.c B1'.d) :=
      B1.e.continuousOn_invFun.comp
        (Continuous.subtype_mk (continuous_mkE2.comp (continuous_const.prodMk continuous_id)) _).continuousOn
        (fun s hs => by
          have hp : mkH2 u1 s hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨hy1'_t.1, hs⟩
          have hx := hsub1 (B1'.e.map_target hp)
          have := B1.e.map_source hx; rwa [← heq1, B1'.e.right_inv hp] at this)
    have h2 : ContinuousOn (fun s => (B2.e (B1.e.symm (mkH2 u1 s hu1))).1 1) (Ioo B1'.c B1'.d) :=
      (continuous_H2_coord 1).comp_continuousOn (B2.e.continuousOn.comp h1 fun s hs => (hτ_maps s hs).1)
    refine h2.congr fun s hs => ?_
    change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u1 s)))).1 1 = _
    have hsym : (𝓡∂ 2).symm (mkE2 u1 s) = mkH2 u1 s hu1 := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu1, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsym]
  have hℓ_eq : ∀ s ∈ Ioo B1'.c B1'.d, (ℓ2 (τ s) : S1) = (ℓ1 s : S1) := by
    intro s hs
    obtain ⟨hr1, hcoe1⟩ := h1coe s (hsub_cd hs)
    obtain ⟨hr2, hcoe2⟩ := h2coe (τ s) (hτ_maps s hs).2.2.1
    rw [hcoe1, hcoe2]
    congr 1; ext; exact (hτ_maps s hs).2.2.2.symm
  obtain ⟨k, hk⟩ := int_diff_const_on_Ioo (h2c.comp hτ_cont fun s hs => (hτ_maps s hs).2.2.1)
    (h1c.mono hsub_cd) hℓ_eq
  have hmul := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 hy1 hy2
  constructor
  · intro hm1 hm2
    have hτ_mono : StrictMonoOn τ (Ioo B1'.c B1'.d) := by
      intro s1 hs1 s2 hs2 h12
      have h1s := hk s1 hs1
      have h2s := hk s2 hs2
      dsimp only [Function.comp] at h1s h2s
      have h1 : ℓ2 (τ s1) < ℓ2 (τ s2) := by
        linarith [hm1 (hsub_cd hs1) (hsub_cd hs2) h12]
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at h1; exact lt_irrefl _ h1
      · exact lt_asymm h1 (hm2 (hτ_maps s2 hs2).2.2.1 (hτ_maps s1 hs1).2.2.1 hlt)
    have hdv_nonneg : 0 ≤ (transDeriv B1.e B2.e y.1 (mkE2 0 1)) 1 := by
      by_contra hlt; push Not at hlt
      exact not_strictMonoOn_of_hasDerivAt_neg hy1'_t.2 hτ_deriv hlt hτ_mono
    have hdv_pos : 0 < (transDeriv B1.e B2.e y.1 (mkE2 0 1)) 1 :=
      lt_of_le_of_ne hdv_nonneg (fun h0 => by rw [← h0, mul_zero] at hmul; exact lt_irrefl 0 hmul)
    exact ⟨by nlinarith, hdv_pos⟩
  · intro hdv_pos hm1 ha2
    have hτ_anti : StrictAntiOn τ (Ioo B1'.c B1'.d) := by
      intro s1 hs1 s2 hs2 h12
      have h1s := hk s1 hs1
      have h2s := hk s2 hs2
      dsimp only [Function.comp] at h1s h2s
      have h1 : ℓ2 (τ s1) < ℓ2 (τ s2) := by
        linarith [hm1 (hsub_cd hs1) (hsub_cd hs2) h12]
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at h1; exact lt_irrefl _ h1
      · exact lt_asymm h1 (ha2 (hτ_maps s1 hs1).2.2.1 (hτ_maps s2 hs2).2.2.1 hlt)
    exact not_strictAntiOn_of_hasDerivAt_pos hy1'_t.2 hτ_deriv hdv_pos hτ_anti

/-- Every leaf `Leaf x0` admits a circle homeomorphism `φ : Leaf x0 ≃ₜ S1` such that every point
on `Leaf x0` has a single-plaque positively-oriented `FBox` moving strictly increasingly along `φ`. -/
lemma exists_oriented_leaf_homeo {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x0 : M) :
    ∃ φ : {y : M | r x0 y} ≃ₜ S1,
      ∀ y : {z : M | r x0 z}, ∃ (B : FBox A r) (ℓ : ℝ → ℝ),
        y.1 ∈ B.e.source ∧ (¬ IsBdyPt A r x0 → 0 < B.a) ∧
        (∀ z ∈ B.e.source, r x0 z ↔ (B.e z).1 0 = (B.e y.1).1 0) ∧
        ContinuousOn ℓ (Ioo B.c B.d) ∧ StrictMonoOn ℓ (Ioo B.c B.d) ∧
        (∀ s ∈ Ioo B.c B.d,
          ∃ hr : r x0 (B.e.symm (mkH2 ((B.e y.1).1 0) s (B.e y.1).2)),
            (ℓ s : S1) = φ ⟨B.e.symm (mkH2 ((B.e y.1).1 0) s (B.e y.1).2), hr⟩) ∧
        (∀ s ∈ Ioo B.c B.d, |ℓ s - ℓ ((B.e y.1).1 1)| < 1 / 4) := by
  let φ0 : {y : M | r x0 y} ≃ₜ S1 := (Classical.choice (hLeaf x0)).trans S1_homeo_Circle.symm
  by_cases hbdy : IsBdyPt A r x0
  · -- Boundary leaf: pick φ to align with one FBox at x0, then all FBoxes agree by boundary_invariance_dir!
    obtain ⟨B0, hx0B⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol x0
    obtain ⟨B1, hx0B1, _, _, _, hsing1⟩ := exists_single_plaque_FBox hLeaf B0 hx0B
    obtain ⟨B2, ℓ0, hx0B2, _, _, _, _, _, hsing2, hℓ0c, hℓ0ma, hℓ0coe, hℓ0diam⟩ :=
      local_lift_of_FBox φ0 B1 (y := ⟨x0, Setoid.refl x0⟩) hx0B1 hsing1
    have hφ_ex : ∃ φ : {y : M | r x0 y} ≃ₜ S1,
        ∃ (Bx : FBox A r) (ℓx : ℝ → ℝ),
          x0 ∈ Bx.e.source ∧ (∀ z ∈ Bx.e.source, r x0 z ↔ (Bx.e z).1 0 = (Bx.e x0).1 0) ∧
          ContinuousOn ℓx (Ioo Bx.c Bx.d) ∧ StrictMonoOn ℓx (Ioo Bx.c Bx.d) ∧
          (∀ s ∈ Ioo Bx.c Bx.d,
            ∃ hr : r x0 (Bx.e.symm (mkH2 ((Bx.e x0).1 0) s (Bx.e x0).2)),
              (ℓx s : S1) = φ ⟨Bx.e.symm (mkH2 ((Bx.e x0).1 0) s (Bx.e x0).2), hr⟩) := by
      rcases hℓ0ma with hm | ha
      · exact ⟨φ0, B2, ℓ0, hx0B2, hsing2, hℓ0c, hm, hℓ0coe⟩
      · refine ⟨φ0.trans (Homeomorph.neg S1), B2, fun s => -ℓ0 s, hx0B2, hsing2,
          hℓ0c.neg, fun u hu v hv huv => neg_lt_neg (ha hu hv huv), fun s hs => ?_⟩
        obtain ⟨hr, hcoe⟩ := hℓ0coe s hs
        refine ⟨hr, ?_⟩
        change ((-ℓ0 s : ℝ) : S1) = -(φ0 _)
        rw [← hcoe]; rfl
    obtain ⟨φ, Bx, ℓx, hx0Bx, hsingx, hℓxc, hℓxm, hℓxcoe⟩ := hφ_ex
    refine ⟨φ, fun y => ?_⟩
    -- Show every y on Leaf x0 has a StrictMonoOn lift via clopenness on connected Leaf x0!
    let Good (z : {w : M | r x0 w}) : Prop :=
      ∃ (B : FBox A r) (ℓ : ℝ → ℝ),
        z.1 ∈ B.e.source ∧ (∀ w ∈ B.e.source, r x0 w ↔ (B.e w).1 0 = (B.e z.1).1 0) ∧
        ContinuousOn ℓ (Ioo B.c B.d) ∧ StrictMonoOn ℓ (Ioo B.c B.d) ∧
        (∀ s ∈ Ioo B.c B.d,
          ∃ hr : r x0 (B.e.symm (mkH2 ((B.e z.1).1 0) s (B.e z.1).2)),
            (ℓ s : S1) = φ ⟨B.e.symm (mkH2 ((B.e z.1).1 0) s (B.e z.1).2), hr⟩)
    let Bad (z : {w : M | r x0 w}) : Prop :=
      ∃ (B : FBox A r) (ℓ : ℝ → ℝ),
        z.1 ∈ B.e.source ∧ (∀ w ∈ B.e.source, r x0 w ↔ (B.e w).1 0 = (B.e z.1).1 0) ∧
        ContinuousOn ℓ (Ioo B.c B.d) ∧ StrictAntiOn ℓ (Ioo B.c B.d) ∧
        (∀ s ∈ Ioo B.c B.d,
          ∃ hr : r x0 (B.e.symm (mkH2 ((B.e z.1).1 0) s (B.e z.1).2)),
            (ℓ s : S1) = φ ⟨B.e.symm (mkH2 ((B.e z.1).1 0) s (B.e z.1).2), hr⟩)
    have hdisj : ∀ z, Good z → ¬ Bad z := by
      rintro z ⟨B1, ℓ1, hz1, _, h1c, h1m, h1coe⟩ ⟨B2, ℓ2, hz2, _, h2c, h2a, h2coe⟩
      have hzbdy : IsBdyPt A r z.1 := (isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf z.2).mp hbdy
      have hz0 : (B1.e z.1).1 0 = 0 := (isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B1 hz1).mp hzbdy
      have hdv := (boundary_invariance_dir hA_sub hA_cov hLeaf B1 B2 hz1 hz2 hz0).2.2
      exact (plaque_lifts_vs_transDeriv hA_sub hA_cov hLeaf φ B1 B2 hz1 hz2 h1c h2c h1coe h2coe).2 hdv h1m h2a
    have hGood_open : IsOpen {z | Good z} := by
      rw [isOpen_iff_forall_mem_open]
      rintro z ⟨B, ℓ, hzB, hsing, hℓc, hℓm, hℓcoe⟩
      let eL : {w : M | r x0 w} ≃ₜ {w : M | r z.1 w} :=
        Homeomorph.setCongr (by ext w; exact ⟨fun hw => Setoid.trans (Setoid.symm z.2) hw, fun hw => Setoid.trans z.2 hw⟩)
      let P : Set {w : M | r x0 w} := {w | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z.1).1 0}
      have hP_open : IsOpen P := (isOpen_plaque_in_leaf hLeaf B hzB).preimage eL.continuous
      refine ⟨P, fun w hw => ⟨B, ℓ, hw.1, fun q hq => by rw [hw.2]; exact hsing q hq, hℓc, hℓm, fun s hs => ?_⟩, hP_open, ⟨hzB, rfl⟩⟩
      obtain ⟨hr, hcoe⟩ := hℓcoe s hs
      have hH2 : mkH2 ((B.e w.1).1 0) s (B.e w.1).2 = mkH2 ((B.e z.1).1 0) s (B.e z.1).2 := by
        ext i; fin_cases i; exact hw.2; rfl
      refine ⟨by rw [hH2]; exact hr, by simp only [hH2]; exact hcoe⟩
    have hBad_open : IsOpen {z | Bad z} := by
      rw [isOpen_iff_forall_mem_open]
      rintro z ⟨B, ℓ, hzB, hsing, hℓc, hℓa, hℓcoe⟩
      let eL : {w : M | r x0 w} ≃ₜ {w : M | r z.1 w} :=
        Homeomorph.setCongr (by ext w; exact ⟨fun hw => Setoid.trans (Setoid.symm z.2) hw, fun hw => Setoid.trans z.2 hw⟩)
      let P : Set {w : M | r x0 w} := {w | w.1 ∈ B.e.source ∧ (B.e w.1).1 0 = (B.e z.1).1 0}
      have hP_open : IsOpen P := (isOpen_plaque_in_leaf hLeaf B hzB).preimage eL.continuous
      refine ⟨P, fun w hw => ⟨B, ℓ, hw.1, fun q hq => by rw [hw.2]; exact hsing q hq, hℓc, hℓa, fun s hs => ?_⟩, hP_open, ⟨hzB, rfl⟩⟩
      obtain ⟨hr, hcoe⟩ := hℓcoe s hs
      have hH2 : mkH2 ((B.e w.1).1 0) s (B.e w.1).2 = mkH2 ((B.e z.1).1 0) s (B.e z.1).2 := by
        ext i; fin_cases i; exact hw.2; rfl
      refine ⟨by rw [hH2]; exact hr, by simp only [hH2]; exact hcoe⟩
    have hcov_GB : ∀ z, Good z ∨ Bad z := by
      intro z
      obtain ⟨Bz0, hzB0⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol z.1
      obtain ⟨Bz1, hzB1, _, _, _, hsingz1⟩ := exists_single_plaque_FBox hLeaf Bz0 hzB0
      have hsingz0 : ∀ w ∈ Bz1.e.source, r x0 w ↔ (Bz1.e w).1 0 = (Bz1.e z.1).1 0 := fun w hw =>
        ⟨fun h => (hsingz1 w hw).mp (Setoid.trans (Setoid.symm z.2) h), fun h => Setoid.trans z.2 ((hsingz1 w hw).mpr h)⟩
      obtain ⟨Bz2, ℓz, hzB2, _, _, _, _, _, hsingz2, hℓzc, hma, hℓzcoe, _⟩ :=
        local_lift_of_FBox φ Bz1 hzB1 hsingz0
      rcases hma with hm | ha
      · exact Or.inl ⟨Bz2, ℓz, hzB2, hsingz2, hℓzc, hm, hℓzcoe⟩
      · exact Or.inr ⟨Bz2, ℓz, hzB2, hsingz2, hℓzc, ha, hℓzcoe⟩
    have hGood_closed : IsClosed {z | Good z} := by
      have heq : ({z | Good z})ᶜ = {z | Bad z} := by
        ext z; simp only [mem_compl_iff, mem_setOf_eq]
        exact ⟨fun hng => (hcov_GB z).resolve_left hng, fun hb hg => hdisj z hg hb⟩
      rw [← isOpen_compl_iff, heq]; exact hBad_open
    have hconn : PreconnectedSpace {w : M | r x0 w} := by
      have hpre : IsPreconnected (univ : Set {w : M | r x0 w}) := by
        rw [← φ.symm.surjective.range_eq]; exact isPreconnected_range φ.symm.continuous
      exact ⟨hpre⟩
    have hGood_univ : {z | Good z} = univ :=
      IsClopen.eq_univ ⟨hGood_closed, hGood_open⟩ ⟨⟨x0, Setoid.refl x0⟩, ⟨Bx, ℓx, hx0Bx, hsingx, hℓxc, hℓxm, hℓxcoe⟩⟩
    -- Now get a small-diameter lift at y and verify it is StrictMonoOn (cannot be StrictAntiOn by hdisj)!
    obtain ⟨By0, hyB0⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol y.1
    obtain ⟨By1, hyB1, _, _, _, hsingy1⟩ := exists_single_plaque_FBox hLeaf By0 hyB0
    have hsingy0 : ∀ w ∈ By1.e.source, r x0 w ↔ (By1.e w).1 0 = (By1.e y.1).1 0 := fun w hw =>
      ⟨fun h => (hsingy1 w hw).mp (Setoid.trans (Setoid.symm y.2) h), fun h => Setoid.trans y.2 ((hsingy1 w hw).mpr h)⟩
    obtain ⟨By2, ℓy, hyB2, _, _, _, _, _, hsingy2, hℓyc, hma, hℓycoe, hℓydiam⟩ :=
      local_lift_of_FBox φ By1 hyB1 hsingy0
    have hℓym : StrictMonoOn ℓy (Ioo By2.c By2.d) := by
      rcases hma with hm | ha
      · exact hm
      · exfalso
        have hGy : y ∈ {z | Good z} := by rw [hGood_univ]; trivial
        exact hdisj y hGy ⟨By2, ℓy, hyB2, hsingy2, hℓyc, ha, hℓycoe⟩
    exact ⟨By2, ℓy, hyB2, fun hnb => absurd hbdy hnb, hsingy2, hℓyc, hℓym, hℓycoe, hℓydiam⟩
  · -- Interior leaf: use φ0 directly, and flipBoth if a box is StrictAntiOn!
    refine ⟨φ0, fun y => ?_⟩
    obtain ⟨By0, hyB0⟩ := exists_FBox_at hA_sub hA_cov hA_pos hFol y.1
    obtain ⟨By1, hyB1, _, _, _, hsingy1⟩ := exists_single_plaque_FBox hLeaf By0 hyB0
    have hnb_y : ¬ IsBdyPt A r y.1 := fun h => hbdy ((isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf y.2).mpr h)
    have hu_pos : 0 < (By1.e y.1).1 0 :=
      lt_of_le_of_ne (By1.e y.1).2 (fun h => hnb_y ((isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf By1 hyB1).mpr h.symm))
    have hyt1 : By1.e y.1 ∈ By1.e.target := By1.e.map_source hyB1
    rw [By1.htarget] at hyt1
    let a1 := max By1.a ((By1.e y.1).1 0 / 2)
    have ha1_pos : 0 < a1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let By1p := By1.shrink (a' := a1) (le_max_left _ _) le_rfl le_rfl le_rfl
    have hyB1p : y.1 ∈ By1p.e.source := ⟨hyB1, ⟨by
      change a1 < (By1.e y.1).1 0
      dsimp [a1]
      exact max_lt hyt1.1.1 (by linarith), hyt1.1.2⟩, hyt1.2⟩
    have hsingy0 : ∀ w ∈ By1p.e.source, r x0 w ↔ (By1p.e w).1 0 = (By1p.e y.1).1 0 := fun w hw =>
      ⟨fun h => (hsingy1 w hw.1).mp (Setoid.trans (Setoid.symm y.2) h), fun h => Setoid.trans y.2 ((hsingy1 w hw.1).mpr h)⟩
    obtain ⟨By2, ℓy, hyB2, hsub2, ha2_le, _, heq2, _, hsingy2, hℓyc, hma, hℓycoe, hℓydiam⟩ :=
      local_lift_of_FBox φ0 By1p hyB1p hsingy0
    have hBy2_apos : 0 < By2.a := lt_of_lt_of_le ha1_pos ha2_le
    rcases hma with hm | ha
    · exact ⟨By2, ℓy, hyB2, fun _ => hBy2_apos, hsingy2, hℓyc, hm, hℓycoe, hℓydiam⟩
    · -- Flip both coordinates with t0 := By2.b (so new a = 2*By2.b - By2.b = By2.b > 0)!
      have hBy2_bpos : 0 < By2.b := lt_trans hBy2_apos (by
        have ht := By2.e.map_source hyB2; rw [By2.htarget] at ht; exact lt_trans ht.1.1 ht.1.2)
      let Bf := By2.flipBoth hA_sub By2.b hBy2_apos.le (by linarith)
      have hBf_apos : 0 < Bf.a := by change 0 < 2 * By2.b - By2.b; linarith
      have hyBf : y.1 ∈ Bf.e.source := by
        refine ⟨hyB2, ?_⟩
        have ht := By2.e.map_source hyB2; rw [By2.htarget] at ht
        have hlt : (By2.e y.1).1 0 < By2.b := ht.1.2
        exact ⟨lt_trans hBy2_apos ht.1.1, lt_trans hlt (by linarith)⟩
      have hBf_apply : ∀ w ∈ By2.e.source, (Bf.e w).1 0 = 2 * By2.b - (By2.e w).1 0 ∧ (Bf.e w).1 1 = -(By2.e w).1 1 := by
        intro w hw
        have ht := By2.e.map_source hw; rw [By2.htarget] at ht
        have hpos : 0 < 2 * By2.b - (By2.e w).1 0 := by linarith [ht.1.2, hBy2_bpos]
        exact ⟨by change max (2 * By2.b - (By2.e w).1 0) 0 = _; exact max_eq_left hpos.le, rfl⟩
      have hBf_symm : ∀ s ∈ Ioo Bf.c Bf.d,
          Bf.e.symm (mkH2 ((Bf.e y.1).1 0) s (Bf.e y.1).2) = By2.e.symm (mkH2 ((By2.e y.1).1 0) (-s) (By2.e y.1).2) := by
        intro s hs
        have hy_app := hBf_apply y.1 hyB2
        change By2.e.symm ((flipXY By2.b).symm (mkH2 ((Bf.e y.1).1 0) s (Bf.e y.1).2)) =
          By2.e.symm (mkH2 ((By2.e y.1).1 0) (-s) (By2.e y.1).2)
        congr 1; ext i; fin_cases i
        · change max (2 * By2.b - (Bf.e y.1).1 0) 0 = (By2.e y.1).1 0
          rw [hy_app.1]
          have : 2 * By2.b - (2 * By2.b - (By2.e y.1).1 0) = (By2.e y.1).1 0 := by ring
          rw [this, max_eq_left (By2.e y.1).2]
        · rfl
      refine ⟨Bf, fun s => ℓy (-s), hyBf, fun _ => hBf_apos, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        have hw2 : w ∈ By2.e.source := hw.1
        rw [hsingy2 w hw2, (hBf_apply w hw2).1, (hBf_apply y.1 hyB2).1]
        constructor <;> (intro h; linarith)
      · exact hℓyc.comp continuous_neg.continuousOn fun s hs => by
          change s ∈ Ioo (-By2.d) (-By2.c) at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · intro s1 hs1 s2 hs2 h12
        have h1' : -s1 ∈ Ioo By2.c By2.d := by change s1 ∈ Ioo (-By2.d) (-By2.c) at hs1; exact ⟨by linarith [hs1.2], by linarith [hs1.1]⟩
        have h2' : -s2 ∈ Ioo By2.c By2.d := by change s2 ∈ Ioo (-By2.d) (-By2.c) at hs2; exact ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
        exact ha h2' h1' (by linarith)
      · intro s hs
        have hneg_s : -s ∈ Ioo By2.c By2.d := by change s ∈ Ioo (-By2.d) (-By2.c) at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        obtain ⟨hr, hcoe⟩ := hℓycoe (-s) hneg_s
        refine ⟨by rw [hBf_symm s hs]; exact hr, ?_⟩
        simp only [hBf_symm s hs]; exact hcoe
      · intro s hs
        have hneg_s : -s ∈ Ioo By2.c By2.d := by change s ∈ Ioo (-By2.d) (-By2.c) at hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hy1_eq : -((Bf.e y.1).1 1) = (By2.e y.1).1 1 := by rw [(hBf_apply y.1 hyB2).2]; ring
        dsimp only
        rw [hy1_eq]; exact hℓydiam (-s) hneg_s

/-- Cyclic cover of any leaf `Leaf x0` by `k ≥ 3` positively-oriented single-plaque `FBox`es
indexed by `Fin k`, covering uniform `1/k` arcs of `φ : Leaf x0 ≃ₜ S1` with positive seam Jacobians. -/
structure CyclicCover (A : Set (OpenPartialHomeomorph M H2)) (r : Setoid M) (x0 : M) where
  φ : {y : M | r x0 y} ≃ₜ S1
  k : ℕ
  hk : 3 ≤ k
  B : Fin k → FBox A r
  u0 : Fin k → ℝ
  hu0_nonneg : ∀ j, 0 ≤ u0 j
  hu0_mem : ∀ j, u0 j ∈ Ioo (B j).a (B j).b
  hu0_bdy : ∀ j, u0 j = 0 ↔ IsBdyPt A r x0
  ha_pos : ¬ IsBdyPt A r x0 → ∀ j, 0 < (B j).a
  vm : Fin k → ℝ
  vp : Fin k → ℝ
  hvm : ∀ j, vm j ∈ Ioo (B j).c (B j).d
  hvp : ∀ j, vp j ∈ Ioo (B j).c (B j).d
  hvmp : ∀ j, vm j < vp j
  ℓ : Fin k → ℝ → ℝ
  hℓc : ∀ j, ContinuousOn (ℓ j) (Ioo (B j).c (B j).d)
  hℓm : ∀ j, StrictMonoOn (ℓ j) (Ioo (B j).c (B j).d)
  hℓ_vm : ∀ j, ℓ j (vm j) = (j : ℝ) / k
  hℓ_vp : ∀ j, ℓ j (vp j) = ((j : ℕ) + 1 : ℝ) / k
  hℓ_coe : ∀ j, ∀ s ∈ Ioo (B j).c (B j).d,
    ∃ hr : r x0 ((B j).e.symm (mkH2 (u0 j) s (hu0_nonneg j))),
      (ℓ j s : S1) = φ ⟨(B j).e.symm (mkH2 (u0 j) s (hu0_nonneg j)), hr⟩
  hsing : ∀ j, ∀ z ∈ (B j).e.source, r x0 z ↔ ((B j).e z).1 0 = u0 j
  hseam_eq : ∀ j : Fin k,
    let j' : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    (B j).e.symm (mkH2 (u0 j) (vp j) (hu0_nonneg j)) =
      (B j').e.symm (mkH2 (u0 j') (vm j') (hu0_nonneg j'))
  hseam_pos : ∀ j : Fin k,
    let j' : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    let p := (B j).e.symm (mkH2 (u0 j) (vp j) (hu0_nonneg j))
    0 < (transDeriv (B j).e (B j').e p (mkE2 1 0)) 0 ∧
      0 < (transDeriv (B j).e (B j').e p (mkE2 0 1)) 1

lemma exists_cyclicCover {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x0 : M) :
    Nonempty (CyclicCover A r x0) := by
  obtain ⟨φ, hφ⟩ := exists_oriented_leaf_homeo hA_sub hA_cov hA_pos hFol hLeaf x0
  let yOf (t : Icc (0 : ℝ) 1) : {z : M | r x0 z} := φ.symm (t.1 : S1)
  let BOf (t : Icc (0 : ℝ) 1) : FBox A r := Classical.choose (hφ (yOf t))
  let ℓ0Of (t : Icc (0 : ℝ) 1) : ℝ → ℝ := Classical.choose (Classical.choose_spec (hφ (yOf t)))
  have hspec (t : Icc (0 : ℝ) 1) := Classical.choose_spec (Classical.choose_spec (hφ (yOf t)))
  -- Shift ℓ0Of t by an integer mOf t so that LOf t v_t = t.1!
  have hm_ex (t : Icc (0 : ℝ) 1) : ∃ m : ℤ, ℓ0Of t (((BOf t).e (yOf t).1).1 1) = t.1 + (m : ℝ) := by
    have hyt := (BOf t).e.map_source (hspec t).1
    rw [(BOf t).htarget] at hyt
    obtain ⟨hr, hcoe⟩ := (hspec t).2.2.2.2.2.1 (((BOf t).e (yOf t).1).1 1) hyt.2
    have hH2 : mkH2 (((BOf t).e (yOf t).1).1 0) (((BOf t).e (yOf t).1).1 1) ((BOf t).e (yOf t).1).2 =
        (BOf t).e (yOf t).1 := by ext i; fin_cases i <;> rfl
    have hpt : (BOf t).e.symm (mkH2 (((BOf t).e (yOf t).1).1 0) (((BOf t).e (yOf t).1).1 1) ((BOf t).e (yOf t).1).2) =
        (yOf t).1 := by rw [hH2, (BOf t).e.left_inv (hspec t).1]
    have hφeq : φ ⟨_, hr⟩ = (t.1 : S1) := by
      have : (⟨_, hr⟩ : {z : M | r x0 z}) = yOf t := Subtype.ext hpt
      rw [this]; exact φ.apply_symm_apply _
    rw [hφeq, addCircle_coe_eq_iff] at hcoe
    obtain ⟨m, hm⟩ := hcoe
    exact ⟨m, by linarith⟩
  let mOf (t : Icc (0 : ℝ) 1) : ℤ := Classical.choose (hm_ex t)
  let LOf (t : Icc (0 : ℝ) 1) (s : ℝ) : ℝ := ℓ0Of t s - (mOf t : ℝ)
  let cOf (t : Icc (0 : ℝ) 1) : ℝ := ((BOf t).c + ((BOf t).e (yOf t).1).1 1) / 2
  let dOf (t : Icc (0 : ℝ) 1) : ℝ := (((BOf t).e (yOf t).1).1 1 + (BOf t).d) / 2
  have hcd_in (t : Icc (0 : ℝ) 1) :
      cOf t ∈ Ioo (BOf t).c (BOf t).d ∧ dOf t ∈ Ioo (BOf t).c (BOf t).d ∧
      cOf t < ((BOf t).e (yOf t).1).1 1 ∧ ((BOf t).e (yOf t).1).1 1 < dOf t := by
    have hyt := (BOf t).e.map_source (hspec t).1
    rw [(BOf t).htarget] at hyt
    exact ⟨⟨by dsimp [cOf]; linarith [hyt.2.1], by dsimp [cOf]; linarith [hyt.2.1, hyt.2.2]⟩,
      ⟨by dsimp [dOf]; linarith [hyt.2.1, hyt.2.2], by dsimp [dOf]; linarith [hyt.2.2]⟩,
      by dsimp [cOf]; linarith [hyt.2.1], by dsimp [dOf]; linarith [hyt.2.2]⟩
  have hL_val (t : Icc (0 : ℝ) 1) : LOf t (((BOf t).e (yOf t).1).1 1) = t.1 := by
    dsimp [LOf]; linarith [Classical.choose_spec (hm_ex t)]
  have hL_mono (t : Icc (0 : ℝ) 1) : StrictMonoOn (LOf t) (Ioo (BOf t).c (BOf t).d) :=
    fun s1 hs1 s2 hs2 h12 => by dsimp [LOf]; linarith [(hspec t).2.2.2.2.1 hs1 hs2 h12]
  have hL_cont (t : Icc (0 : ℝ) 1) : ContinuousOn (LOf t) (Ioo (BOf t).c (BOf t).d) :=
    (hspec t).2.2.2.1.sub continuousOn_const
  let U (t : Icc (0 : ℝ) 1) : Set ℝ := Ioo (LOf t (cOf t)) (LOf t (dOf t))
  have hU_cov : Icc (0 : ℝ) 1 ⊆ ⋃ t, U t := by
    intro t ht
    refine mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    have hyt := (BOf ⟨t, ht⟩).e.map_source (hspec ⟨t, ht⟩).1
    rw [(BOf ⟨t, ht⟩).htarget] at hyt
    have hc := hcd_in ⟨t, ht⟩
    have h1 := hL_mono ⟨t, ht⟩ hc.1 hyt.2 hc.2.2.1
    have h2 := hL_mono ⟨t, ht⟩ hyt.2 hc.2.1 hc.2.2.2
    rw [hL_val ⟨t, ht⟩] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨k, hk, hleb⟩ := lebesgue_Icc01 U (fun _ => isOpen_Ioo) hU_cov
  let tOf (j : Fin k) : Icc (0 : ℝ) 1 := Classical.choose (hleb j)
  have htOf_sub (j : Fin k) : Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) ⊆ U (tOf j) :=
    Classical.choose_spec (hleb j)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hk)
  have hvm_ex (j : Fin k) : ∃ v ∈ Icc (cOf (tOf j)) (dOf (tOf j)), LOf (tOf j) v = (j : ℝ) / k := by
    have hsub_cd : Icc (cOf (tOf j)) (dOf (tOf j)) ⊆ Ioo (BOf (tOf j)).c (BOf (tOf j)).d := fun s hs =>
      ⟨lt_of_lt_of_le (hcd_in (tOf j)).1.1 hs.1, lt_of_le_of_lt hs.2 (hcd_in (tOf j)).2.1.2⟩
    have hmemU := htOf_sub j (left_mem_Icc.mpr (by
      apply div_le_div_of_nonneg_right _ hkpos.le; linarith))
    exact intermediate_value_Icc ((hcd_in (tOf j)).2.2.1.trans (hcd_in (tOf j)).2.2.2).le
      ((hL_cont (tOf j)).mono hsub_cd) ⟨hmemU.1.le, hmemU.2.le⟩
  have hvp_ex (j : Fin k) : ∃ v ∈ Icc (cOf (tOf j)) (dOf (tOf j)), LOf (tOf j) v = ((j : ℕ) + 1 : ℝ) / k := by
    have hsub_cd : Icc (cOf (tOf j)) (dOf (tOf j)) ⊆ Ioo (BOf (tOf j)).c (BOf (tOf j)).d := fun s hs =>
      ⟨lt_of_lt_of_le (hcd_in (tOf j)).1.1 hs.1, lt_of_le_of_lt hs.2 (hcd_in (tOf j)).2.1.2⟩
    have hmemU := htOf_sub j (right_mem_Icc.mpr (by
      apply div_le_div_of_nonneg_right _ hkpos.le; linarith))
    exact intermediate_value_Icc ((hcd_in (tOf j)).2.2.1.trans (hcd_in (tOf j)).2.2.2).le
      ((hL_cont (tOf j)).mono hsub_cd) ⟨hmemU.1.le, hmemU.2.le⟩
  let vm (j : Fin k) : ℝ := Classical.choose (hvm_ex j)
  let vp (j : Fin k) : ℝ := Classical.choose (hvp_ex j)
  have hvm_Ioo (j : Fin k) : vm j ∈ Ioo (BOf (tOf j)).c (BOf (tOf j)).d := by
    have h := (Classical.choose_spec (hvm_ex j)).1
    exact ⟨lt_of_lt_of_le (hcd_in (tOf j)).1.1 h.1, lt_of_le_of_lt h.2 (hcd_in (tOf j)).2.1.2⟩
  have hvp_Ioo (j : Fin k) : vp j ∈ Ioo (BOf (tOf j)).c (BOf (tOf j)).d := by
    have h := (Classical.choose_spec (hvp_ex j)).1
    exact ⟨lt_of_lt_of_le (hcd_in (tOf j)).1.1 h.1, lt_of_le_of_lt h.2 (hcd_in (tOf j)).2.1.2⟩
  have hvm_eq (j : Fin k) : LOf (tOf j) (vm j) = (j : ℝ) / k := (Classical.choose_spec (hvm_ex j)).2
  have hvp_eq (j : Fin k) : LOf (tOf j) (vp j) = ((j : ℕ) + 1 : ℝ) / k := (Classical.choose_spec (hvp_ex j)).2
  have hvmp (j : Fin k) : vm j < vp j := by
    by_contra hge; push Not at hge
    have hlt : LOf (tOf j) (vm j) < LOf (tOf j) (vp j) := by
      rw [hvm_eq, hvp_eq]; apply div_lt_div_of_pos_right _ hkpos; linarith
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hL_mono (tOf j) (hvp_Ioo j) (hvm_Ioo j) hgt)
  have hL_coe (j : Fin k) (s : ℝ) (hs : s ∈ Ioo (BOf (tOf j)).c (BOf (tOf j)).d) :
      ∃ hr : r x0 ((BOf (tOf j)).e.symm (mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) s
        ((BOf (tOf j)).e (yOf (tOf j)).1).2)),
        (LOf (tOf j) s : S1) = φ ⟨(BOf (tOf j)).e.symm (mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) s
          ((BOf (tOf j)).e (yOf (tOf j)).1).2), hr⟩ := by
    obtain ⟨hr, hcoe⟩ := (hspec (tOf j)).2.2.2.2.2.1 s hs
    refine ⟨hr, ?_⟩
    have hshift : ((LOf (tOf j) s : ℝ) : S1) = (ℓ0Of (tOf j) s : S1) := by
      rw [addCircle_coe_eq_iff]; exact ⟨-mOf (tOf j), by dsimp [LOf]; push_cast; ring⟩
    exact hshift.trans hcoe
  have hseam_eq : ∀ j : Fin k,
      let j' : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      (BOf (tOf j)).e.symm (mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) (vp j) ((BOf (tOf j)).e (yOf (tOf j)).1).2) =
      (BOf (tOf j')).e.symm (mkH2 (((BOf (tOf j')).e (yOf (tOf j')).1).1 0) (vm j') ((BOf (tOf j')).e (yOf (tOf j')).1).2) := by
    intro j
    let j' : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    obtain ⟨hr1, hcoe1⟩ := hL_coe j (vp j) (hvp_Ioo j)
    obtain ⟨hr2, hcoe2⟩ := hL_coe j' (vm j') (hvm_Ioo j')
    have hS1_eq : (LOf (tOf j) (vp j) : S1) = (LOf (tOf j') (vm j') : S1) := by
      rw [hvp_eq j, hvm_eq j', addCircle_coe_eq_iff]
      by_cases hj1 : j.1 + 1 < k
      · refine ⟨0, ?_⟩
        have hmod : (j' : ℕ) = j.1 + 1 := Nat.mod_eq_of_lt hj1
        rw [hmod]; push_cast; ring
      · have hjeq : j.1 + 1 = k := by omega
        have hmod : (j' : ℕ) = 0 := by change (j.1 + 1) % k = 0; rw [hjeq, Nat.mod_self]
        refine ⟨1, ?_⟩
        rw [hmod, Nat.cast_zero, zero_div, sub_zero]
        have : ((j : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hjeq
        rw [this, div_self hkpos.ne']
        norm_num
    have hφ_eq : φ ⟨_, hr1⟩ = φ ⟨_, hr2⟩ := hcoe1.symm.trans (hS1_eq.trans hcoe2)
    exact congrArg Subtype.val (φ.injective hφ_eq)
  refine ⟨⟨φ, k, hk, fun j => BOf (tOf j), fun j => ((BOf (tOf j)).e (yOf (tOf j)).1).1 0,
    fun j => ((BOf (tOf j)).e (yOf (tOf j)).1).2,
    fun j => by have := (BOf (tOf j)).e.map_source (hspec (tOf j)).1; rw [(BOf (tOf j)).htarget] at this; exact this.1,
    fun j => by
      rw [← isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf (BOf (tOf j)) (hspec (tOf j)).1]
      exact (isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf (yOf (tOf j)).2).symm,
    fun hnb j => (hspec (tOf j)).2.1 hnb,
    vm, vp, hvm_Ioo, hvp_Ioo, hvmp, fun j => LOf (tOf j),
    fun j => hL_cont (tOf j), fun j => hL_mono (tOf j), hvm_eq, hvp_eq, hL_coe,
    fun j => (hspec (tOf j)).2.2.1, hseam_eq, fun j => ?_⟩⟩
  let j' : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let p := (BOf (tOf j)).e.symm (mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) (vp j) ((BOf (tOf j)).e (yOf (tOf j)).1).2)
  have hpm1 : mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) (vp j) ((BOf (tOf j)).e (yOf (tOf j)).1).2 ∈ (BOf (tOf j)).e.target := by
    rw [(BOf (tOf j)).htarget]
    have ht := (BOf (tOf j)).e.map_source (hspec (tOf j)).1; rw [(BOf (tOf j)).htarget] at ht
    exact ⟨ht.1, hvp_Ioo j⟩
  have hpm2 : mkH2 (((BOf (tOf j')).e (yOf (tOf j')).1).1 0) (vm j') ((BOf (tOf j')).e (yOf (tOf j')).1).2 ∈ (BOf (tOf j')).e.target := by
    rw [(BOf (tOf j')).htarget]
    have ht := (BOf (tOf j')).e.map_source (hspec (tOf j')).1; rw [(BOf (tOf j')).htarget] at ht
    exact ⟨ht.1, hvm_Ioo j'⟩
  have hp1 : p ∈ (BOf (tOf j)).e.source := (BOf (tOf j)).e.map_target hpm1
  have hp2 : p ∈ (BOf (tOf j')).e.source := by dsimp [p]; rw [hseam_eq j]; exact (BOf (tOf j')).e.map_target hpm2
  have hp_r : r x0 p := (hL_coe j (vp j) (hvp_Ioo j)).1
  have hp_u1 : ((BOf (tOf j)).e p).1 0 = ((BOf (tOf j)).e (yOf (tOf j)).1).1 0 := by
    dsimp [p]; rw [(BOf (tOf j)).e.right_inv hpm1]; rfl
  have hp_u2 : ((BOf (tOf j')).e p).1 0 = ((BOf (tOf j')).e (yOf (tOf j')).1).1 0 := by
    dsimp [p]; rw [hseam_eq j, (BOf (tOf j')).e.right_inv hpm2]; rfl
  refine (plaque_lifts_vs_transDeriv hA_sub hA_cov hLeaf φ (BOf (tOf j)) (BOf (tOf j'))
    (y := ⟨p, hp_r⟩) hp1 hp2 (hL_cont (tOf j)) (hL_cont (tOf j')) ?_ ?_).1
    (hL_mono (tOf j)) (hL_mono (tOf j'))
  · intro s hs
    have hH2 : mkH2 (((BOf (tOf j)).e p).1 0) s ((BOf (tOf j)).e p).2 =
        mkH2 (((BOf (tOf j)).e (yOf (tOf j)).1).1 0) s ((BOf (tOf j)).e (yOf (tOf j)).1).2 := by
      ext i; fin_cases i; exact hp_u1; rfl
    obtain ⟨hr, hcoe⟩ := hL_coe j s hs
    exact ⟨by rw [hH2]; exact hr, by simp only [hH2]; exact hcoe⟩
  · intro s hs
    have hH2 : mkH2 (((BOf (tOf j')).e p).1 0) s ((BOf (tOf j')).e p).2 =
        mkH2 (((BOf (tOf j')).e (yOf (tOf j')).1).1 0) s ((BOf (tOf j')).e (yOf (tOf j')).1).2 := by
      ext i; fin_cases i; exact hp_u2; rfl
    obtain ⟨hr, hcoe⟩ := hL_coe j' s hs
    exact ⟨by rw [hH2]; exact hr, by simp only [hH2]; exact hcoe⟩

/-! ### Section 3C: `OrientedCyl` structure and basic operations (`flip`, `compOriPres`) -/

/-- A positively-oriented saturated cylinder/tube `Φ : [a, b] × S1 → M`. -/
structure OrientedCyl (A : Set (OpenPartialHomeomorph M H2)) (r : Setoid M) where
  a : ℝ
  b : ℝ
  hab : a < b
  leftBdy : Bool
  rightBdy : Bool
  toFun : ℝ × S1 → M
  hcont : ContinuousOn toFun (Icc a b ×ˢ univ)
  hinj : InjOn toFun (Icc a b ×ˢ univ)
  hleaf : ∀ t ∈ Icc a b, ∀ θ : S1, ∀ y : M, r (toFun (t, θ)) y ↔ ∃ θ' : S1, toFun (t, θ') = y
  hopen_int : IsOpen (toFun '' (Ioo a b ×ˢ univ))
  hopen_left : leftBdy = true → IsOpen (toFun '' (Ico a b ×ˢ univ))
  hopen_right : rightBdy = true → IsOpen (toFun '' (Ioc a b ×ˢ univ))
  hbdy_iff : ∀ t ∈ Icc a b, ∀ θ : S1, IsBdyPt A r (toFun (t, θ)) ↔
    (leftBdy = true ∧ t = a) ∨ (rightBdy = true ∧ t = b)
  hpos : ∀ t ∈ Icc a b, ¬ IsBdyPt A r (toFun (t, 0)) → ∀ θ : S1,
    ∃ B : FBox A r, toFun (t, θ) ∈ B.e.source ∧
      (∃ δ > 0, (∀ t' ∈ Icc a b ∩ Ioo (t - δ) (t + δ), toFun (t', θ) ∈ B.e.source) ∧
        StrictMonoOn (fun t' => (B.e (toFun (t', θ))).1 0) (Icc a b ∩ Ioo (t - δ) (t + δ))) ∧
      (∃ (u0 : ℝ) (ε : ℝ), 0 < ε ∧ (u0 : S1) = θ ∧
        (∀ s ∈ Ioo (u0 - ε) (u0 + ε), toFun (t, (s : S1)) ∈ B.e.source) ∧
        StrictMonoOn (fun s : ℝ => (B.e (toFun (t, (s : S1)))).1 1) (Ioo (u0 - ε) (u0 + ε)))

/-- Flipping both parameters `(t, θ) ↦ (-t, -θ)` preserves positive orientation (`OrientedCyl`). -/
noncomputable def OrientedCyl.flip {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (C : OrientedCyl A r) : OrientedCyl A r where
  a := -C.b
  b := -C.a
  hab := by linarith [C.hab]
  leftBdy := C.rightBdy
  rightBdy := C.leftBdy
  toFun p := C.toFun (-p.1, -p.2)
  hcont := C.hcont.comp (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
    (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩)
  hinj := by
    intro p1 hp1 p2 hp2 hEq
    have hp1' : (-p1.1, -p1.2) ∈ Icc C.a C.b ×ˢ (univ : Set S1) :=
      ⟨⟨by linarith [hp1.1.2], by linarith [hp1.1.1]⟩, trivial⟩
    have hp2' : (-p2.1, -p2.2) ∈ Icc C.a C.b ×ˢ (univ : Set S1) :=
      ⟨⟨by linarith [hp2.1.2], by linarith [hp2.1.1]⟩, trivial⟩
    have h := C.hinj hp1' hp2' hEq
    refine Prod.ext ?_ ?_
    · have := congrArg Prod.fst h; linarith
    · have := congrArg Prod.snd h; exact neg_inj.mp this
  hleaf := fun t ht θ y => by
    have ht' : -t ∈ Icc C.a C.b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [C.hleaf (-t) ht' (-θ) y]
    constructor
    · rintro ⟨θ', hθ'⟩; exact ⟨-θ', by simpa using hθ'⟩
    · rintro ⟨θ', hθ'⟩; exact ⟨-θ', hθ'⟩
  hopen_int := by
    have heq : (fun p : ℝ × S1 => C.toFun (-p.1, -p.2)) '' (Ioo (-C.b) (-C.a) ×ˢ univ) =
        C.toFun '' (Ioo C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_int
  hopen_left := fun hrb => by
    have heq : (fun p : ℝ × S1 => C.toFun (-p.1, -p.2)) '' (Ico (-C.b) (-C.a) ×ˢ univ) =
        C.toFun '' (Ioc C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_right hrb
  hopen_right := fun hlb => by
    have heq : (fun p : ℝ × S1 => C.toFun (-p.1, -p.2)) '' (Ioc (-C.b) (-C.a) ×ˢ univ) =
        C.toFun '' (Ico C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩; exact ⟨(-t, -θ), ⟨⟨by linarith, by linarith⟩, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_left hlb
  hbdy_iff := fun t ht θ => by
    have ht' : -t ∈ Icc C.a C.b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [C.hbdy_iff (-t) ht' (-θ)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨h1, by linarith⟩
      · left; exact ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨h1, by linarith⟩
      · left; exact ⟨h1, by linarith⟩
  hpos := fun t ht hnb θ => by
    have ht' : -t ∈ Icc C.a C.b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnb' : ¬ IsBdyPt A r (C.toFun (-t, 0)) := by simpa using hnb
    obtain ⟨B, hxB, ⟨δ, hδpos, hδ, hmono_u⟩, ⟨u0, ε, hεpos, hu0, hε, hmono_v⟩⟩ :=
      C.hpos (-t) ht' hnb' (-θ)
    have hnb_θ : ¬ IsBdyPt A r (C.toFun (-t, -θ)) := by
      intro hb
      have hr : r (C.toFun (-t, 0)) (C.toFun (-t, -θ)) := (C.hleaf (-t) ht' 0 _).mpr ⟨-θ, rfl⟩
      exact hnb' ((isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf hr).mpr hb)
    have hupos : 0 < (B.e (C.toFun (-t, -θ))).1 0 :=
      lt_of_le_of_ne (B.e (C.toFun (-t, -θ))).2
        (fun h => hnb_θ ((isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B hxB).mpr h.symm))
    have hxt := B.e.map_source hxB; rw [B.htarget] at hxt
    let a1 := max B.a ((B.e (C.toFun (-t, -θ))).1 0 / 2)
    have ha1_pos : 0 < a1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let B1 := B.shrink (a' := a1) (le_max_left _ _) le_rfl le_rfl le_rfl
    have hxB1 : C.toFun (-t, -θ) ∈ B1.e.source := ⟨hxB, ⟨by
      change a1 < (B.e (C.toFun (-t, -θ))).1 0
      dsimp [a1]
      exact max_lt hxt.1.1 (by linarith), hxt.1.2⟩, hxt.2⟩
    have hB1_bpos : 0 < B1.b := by
      change 0 < B.b
      exact lt_trans hupos hxt.1.2
    let Bf := B1.flipBoth hA_sub B1.b ha1_pos.le (by linarith)
    have hBf_src : Bf.e.source = B1.e.source := by
      ext y; constructor
      · exact fun h => h.1
      · intro hy
        have hyt := B1.e.map_source hy; rw [B1.htarget] at hyt
        have hlt : (B1.e y).1 0 < B1.b := hyt.1.2
        exact ⟨hy, lt_trans ha1_pos hyt.1.1, lt_trans hlt (by linarith)⟩
    have hBf_apply : ∀ y ∈ B1.e.source, (Bf.e y).1 0 = 2 * B1.b - (B.e y).1 0 ∧ (Bf.e y).1 1 = -(B.e y).1 1 := by
      intro y hy
      have hyt := B1.e.map_source hy; rw [B1.htarget] at hyt
      have hlt : (B.e y).1 0 < B1.b := hyt.1.2
      have hpos : 0 < 2 * B1.b - (B.e y).1 0 := by linarith
      exact ⟨by change max (2 * B1.b - (B.e y).1 0) 0 = _; exact max_eq_left hpos.le, rfl⟩
    refine ⟨Bf, by rw [hBf_src]; exact hxB1, ?_, ?_⟩
    · -- Shrink δ so C.toFun (-t', -θ) stays in B1.e.source and within δ of -t!
      have hcont_t : ContinuousOn (fun s => C.toFun (-s, -θ)) (Icc (-C.b) (-C.a)) :=
        C.hcont.comp (continuous_id.neg.prodMk continuous_const).continuousOn
          (fun s hs => ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, trivial⟩)
      have hnhds := (hcont_t.continuousWithinAt ht).preimage_mem_nhdsWithin (B1.e.open_source.mem_nhds hxB1)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ1, hδ1pos, hδ1⟩ := hnhds
      let δ' := min δ δ1
      have hδ'pos : 0 < δ' := lt_min hδpos hδ1pos
      have hin_B1 : ∀ t' ∈ Icc (-C.b) (-C.a) ∩ Ioo (t - δ') (t + δ'), C.toFun (-t', -θ) ∈ B1.e.source := by
        intro t' ht'
        exact hδ1 ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : δ' ≤ δ1 := min_le_right _ _
          constructor <;> linarith [ht'.2.1, ht'.2.2], ht'.1⟩
      refine ⟨δ', hδ'pos, fun t' ht' => by rw [hBf_src]; exact hin_B1 t' ht', fun t1 ht1 t2 ht2 h12 => ?_⟩
      dsimp only
      rw [(hBf_apply _ (hin_B1 t1 ht1)).1, (hBf_apply _ (hin_B1 t2 ht2)).1]
      have hδ'le : δ' ≤ δ := min_le_left _ _
      have hm1 : -t2 ∈ Icc C.a C.b ∩ Ioo (-t - δ) (-t + δ) :=
        ⟨⟨by linarith [ht2.1.2], by linarith [ht2.1.1]⟩, ⟨by linarith [ht2.2.2], by linarith [ht2.2.1]⟩⟩
      have hm2 : -t1 ∈ Icc C.a C.b ∩ Ioo (-t - δ) (-t + δ) :=
        ⟨⟨by linarith [ht1.1.2], by linarith [ht1.1.1]⟩, ⟨by linarith [ht1.2.2], by linarith [ht1.2.1]⟩⟩
      linarith [hmono_u hm1 hm2 (by linarith)]
    · -- Fiber orientation near -u0!
      have hcont_s : Continuous (fun s : ℝ => C.toFun (-t, (-s : S1))) := by
        have hc : Continuous (fun s : ℝ => ((-t, (-s : S1)) : ℝ × S1)) :=
          continuous_const.prodMk (continuous_quot_mk.comp continuous_neg)
        exact C.hcont.comp_continuous hc fun s => ⟨ht', trivial⟩
      have hmem_s : (fun s : ℝ => C.toFun (-t, (-s : S1))) ⁻¹' B1.e.source ∈ 𝓝 (-u0) := by
        refine hcont_s.continuousAt.preimage_mem_nhds (B1.e.open_source.mem_nhds ?_)
        change C.toFun (-t, ((-(-u0) : ℝ) : S1)) ∈ B1.e.source
        rw [neg_neg, hu0]; exact hxB1
      obtain ⟨ε1, hε1pos, hε1⟩ := Metric.mem_nhds_iff.mp hmem_s
      let ε' := min ε ε1
      have hε'pos : 0 < ε' := lt_min hεpos hε1pos
      have hu0_neg : ((-u0 : ℝ) : S1) = θ := by
        have : ((-u0 : ℝ) : S1) = -((u0 : ℝ) : S1) := rfl
        rw [this, hu0, neg_neg]
      refine ⟨-u0, ε', hε'pos, hu0_neg, fun s hs => ?_, fun s1 hs1 s2 hs2 h12 => ?_⟩
      · rw [hBf_src]
        have hball : s ∈ Metric.ball (-u0) ε1 := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : ε' ≤ ε1 := min_le_right _ _
          constructor <;> linarith [hs.1, hs.2]
        have hcoe_neg : -((s : ℝ) : S1) = ((-s : ℝ) : S1) := rfl
        change C.toFun (-t, -((s : ℝ) : S1)) ∈ B1.e.source
        rw [hcoe_neg]; exact hε1 hball
      · have hball1 : C.toFun (-t, ((-s1 : ℝ) : S1)) ∈ B1.e.source := hε1 (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : ε' ≤ ε1 := min_le_right _ _
          constructor <;> linarith [hs1.1, hs1.2])
        have hball2 : C.toFun (-t, ((-s2 : ℝ) : S1)) ∈ B1.e.source := hε1 (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have : ε' ≤ ε1 := min_le_right _ _
          constructor <;> linarith [hs2.1, hs2.2])
        have hcoe1 : -((s1 : ℝ) : S1) = ((-s1 : ℝ) : S1) := rfl
        have hcoe2 : -((s2 : ℝ) : S1) = ((-s2 : ℝ) : S1) := rfl
        dsimp only
        rw [hcoe1, hcoe2, (hBf_apply _ hball1).2, (hBf_apply _ hball2).2]
        have h1' : -s1 ∈ Ioo (u0 - ε) (u0 + ε) := by
          have : ε' ≤ ε := min_le_left _ _
          constructor <;> linarith [hs1.1, hs1.2]
        have h2' : -s2 ∈ Ioo (u0 - ε) (u0 + ε) := by
          have : ε' ≤ ε := min_le_left _ _
          constructor <;> linarith [hs2.1, hs2.2]
        linarith [hmono_v h2' h1' (by linarith)]

/-- Composing the fiber of an `OrientedCyl` with an orientation-preserving `g : S1 ≃ₜ S1`
preserves `OrientedCyl`. -/
noncomputable def OrientedCyl.compOriPres {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (C : OrientedCyl A r) (g : S1 ≃ₜ S1) (hg : IsOriPres g) : OrientedCyl A r where
  a := C.a
  b := C.b
  hab := C.hab
  leftBdy := C.leftBdy
  rightBdy := C.rightBdy
  toFun p := C.toFun (p.1, g p.2)
  hcont := C.hcont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, trivial⟩)
  hinj := fun p1 hp1 p2 hp2 hEq => by
    have hEq' : C.toFun (p1.1, g p1.2) = C.toFun (p2.1, g p2.2) := hEq
    have hp1' : (p1.1, g p1.2) ∈ Icc C.a C.b ×ˢ (univ : Set S1) := ⟨hp1.1, trivial⟩
    have hp2' : (p2.1, g p2.2) ∈ Icc C.a C.b ×ˢ (univ : Set S1) := ⟨hp2.1, trivial⟩
    have h := C.hinj hp1' hp2' hEq'
    have h1 : p1.1 = p2.1 := (Prod.mk.inj h).1
    have h2 : g p1.2 = g p2.2 := (Prod.mk.inj h).2
    exact Prod.ext h1 (g.injective h2)
  hleaf := fun t ht θ y => by
    rw [C.hleaf t ht (g θ) y]
    constructor
    · rintro ⟨θ', hθ'⟩; exact ⟨g.symm θ', by simpa using hθ'⟩
    · rintro ⟨θ', hθ'⟩; exact ⟨g θ', hθ'⟩
  hopen_int := by
    have heq : (fun p : ℝ × S1 => C.toFun (p.1, g p.2)) '' (Ioo C.a C.b ×ˢ univ) =
        C.toFun '' (Ioo C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g θ), ⟨ht, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g.symm θ), ⟨ht, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_int
  hopen_left := fun hlb => by
    have heq : (fun p : ℝ × S1 => C.toFun (p.1, g p.2)) '' (Ico C.a C.b ×ˢ univ) =
        C.toFun '' (Ico C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g θ), ⟨ht, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g.symm θ), ⟨ht, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_left hlb
  hopen_right := fun hrb => by
    have heq : (fun p : ℝ × S1 => C.toFun (p.1, g p.2)) '' (Ioc C.a C.b ×ˢ univ) =
        C.toFun '' (Ioc C.a C.b ×ˢ univ) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g θ), ⟨ht, trivial⟩, rfl⟩
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩; exact ⟨(t, g.symm θ), ⟨ht, trivial⟩, by simp⟩
    rw [heq]; exact C.hopen_right hrb
  hbdy_iff := fun t ht θ => C.hbdy_iff t ht (g θ)
  hpos := fun t ht hnb θ => by
    have hnb' : ¬ IsBdyPt A r (C.toFun (t, 0)) := by
      intro hb
      have h1 := (C.hbdy_iff t ht 0).mp hb
      exact hnb ((C.hbdy_iff t ht (g 0)).mpr h1)
    obtain ⟨B, hxB, hδ, ⟨v0, ε, hεpos, hv0, hε, hmono_v⟩⟩ := C.hpos t ht hnb' (g θ)
    obtain ⟨G, hGc, hGm, _, hGcoe⟩ := hg
    obtain ⟨u0, hu0⟩ := QuotientAddGroup.mk_surjective θ
    have hshift_ex : ∃ k : ℤ, G u0 = v0 + (k : ℝ) := by
      have h1 : (G u0 : S1) = (v0 : S1) := by rw [hGcoe, hu0, hv0]
      rw [addCircle_coe_eq_iff] at h1
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, by linarith⟩
    obtain ⟨k, hk⟩ := hshift_ex
    let G' : ℝ → ℝ := fun s => G s - (k : ℝ)
    have hG'c : Continuous G' := hGc.sub continuous_const
    have hG'm : StrictMono G' := fun s1 s2 h12 => by dsimp [G']; linarith [hGm h12]
    have hG'u0 : G' u0 = v0 := by dsimp [G']; linarith
    have hG'coe : ∀ s : ℝ, (G' s : S1) = g (s : S1) := fun s => by
      have h1 : (G' s : S1) = (G s : S1) := by rw [addCircle_coe_eq_iff]; exact ⟨-k, by dsimp [G']; push_cast; ring⟩
      exact h1.trans (hGcoe s)
    have hpre : G' ⁻¹' Ioo (v0 - ε) (v0 + ε) ∈ 𝓝 u0 :=
      hG'c.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hG'u0]; constructor <;> linarith))
    obtain ⟨ε', hε'pos, hε'⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨B, hxB, hδ, u0, ε', hε'pos, hu0, fun s hs => ?_, fun s1 hs1 s2 hs2 h12 => ?_⟩
    · have hG'in : G' s ∈ Ioo (v0 - ε) (v0 + ε) :=
        hε' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      simpa [← hG'coe s] using hε (G' s) hG'in
    · have h1 : G' s1 ∈ Ioo (v0 - ε) (v0 + ε) :=
        hε' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs1.1, hs1.2])
      have h2 : G' s2 ∈ Ioo (v0 - ε) (v0 + ε) :=
        hε' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.1, hs2.2])
      dsimp only
      rw [← hG'coe s1, ← hG'coe s2]
      exact hmono_v h1 h2 (hG'm h12)

/-! ### Section 3D: Constructing a local `OrientedCyl` around any leaf -/

/-- Descend a continuous map `f : [a, b] × [0, 1] → M` with `f (u, 1) = f (u, 0)` to a continuous map
`F : ℝ × S1 → M` on `[a, b] × S1`. -/
lemma descend_S1_of_periodic {a b : ℝ} {f : ℝ × ℝ → M}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hper : ∀ u ∈ Icc a b, f (u, 1) = f (u, 0)) :
    ∃ F : ℝ × S1 → M,
      ContinuousOn F (Icc a b ×ˢ univ) ∧
      ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, F (u, (t : S1)) = f (u, t) := by
  let F : ℝ × S1 → M := fun p =>
    Quotient.liftOn' p.2 (fun t : ℝ => f (p.1, t - Int.floor t)) (fun t1 t2 hrel => by
      -- t1 ≈ t2 in AddCircle 1 means (t1 : S1) = (t2 : S1), so t1 - t2 ∈ ℤ, hence same fractional part!
      have hS1 : (t1 : S1) = (t2 : S1) := Quotient.sound' hrel
      rw [addCircle_coe_eq_iff] at hS1
      rcases hS1 with ⟨k, hk⟩
      have h1 : t1 = t2 + (k : ℝ) := by linarith
      have hfr : t1 - (Int.floor t1 : ℝ) = t2 - (Int.floor t2 : ℝ) := by
        rw [h1, Int.floor_add_intCast]; push_cast; ring
      rw [hfr])
  have hF_eq : ∀ u ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, F (u, (t : S1)) = f (u, t) := by
    intro u hu t ht
    change f (u, t - (Int.floor t : ℝ)) = f (u, t)
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp only [Int.floor_one, Int.cast_one, sub_self]
      exact (hper u hu).symm
    · have hfl : Int.floor t = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1, hlt⟩
      simp [hfl]
  -- Continuity via quotient map q : Icc a b × Icc 0 1 → Icc a b × S1 (continuous surjection from compact to T2)!
  have hF_cont : ContinuousOn F (Icc a b ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (Icc a b × Icc (0 : ℝ) 1) → ↑(Icc a b ×ˢ (univ : Set S1)) :=
      fun p => ⟨(p.1.1, (p.2.1 : S1)), ⟨p.1.2, trivial⟩⟩
    have hq_cont : Continuous q :=
      Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_quot_mk.comp (continuous_subtype_val.comp continuous_snd))) _
    have hq_surj : Function.Surjective q := by
      rintro ⟨⟨u, θ⟩, hu, _⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hfr : t - (Int.floor t : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le t), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le⟩
      refine ⟨(⟨u, hu⟩, ⟨t - Int.floor t, hfr⟩), Subtype.ext (Prod.ext rfl ?_)⟩
      rw [addCircle_coe_eq_iff]; exact ⟨-Int.floor t, by push_cast; ring⟩
    have hq_quot : Topology.IsQuotientMap q :=
      (hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj)
    refine hq_quot.continuous_iff.mpr ?_
    have hcomp_eq : ((Icc a b ×ˢ (univ : Set S1)).domRestrict F) ∘ q =
        fun p : Icc a b × Icc (0 : ℝ) 1 => f (p.1.1, p.2.1) := by
      ext p; exact hF_eq p.1.1 p.1.2 p.2.1 p.2.2
    rw [hcomp_eq]
    exact hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.2, p.2.2⟩)
  exact ⟨F, hF_cont, hF_eq⟩

/-- Openness helper: if `F` maps `[u1, u2] × [t1, t2]` into an `FBox` `B` with first coordinate
`α u` (continuous, strictly increasing) and second coordinate `v u t` (continuous, straddling
`v u* t*`), then `F (u*, (t* : S1))` lies in the interior of `F '' (J ×ˢ univ)`. -/
lemma mem_open_subset_of_local_box {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (B : FBox A r) (F : ℝ × S1 → M) (J : Set ℝ)
    {u1 ustar u2 t1 tstar t2 : ℝ}
    (hu1s : u1 ≤ ustar) (hus2 : ustar < u2) (ht1s : t1 < tstar) (hts2 : tstar < t2)
    (hJ_oo : Ioo u1 u2 ⊆ J) (hJ_left : u1 = ustar → u1 ∈ J)
    {α : ℝ → ℝ} (hαc : ContinuousOn α (Icc u1 u2)) (hαm : StrictMonoOn α (Icc u1 u2))
    (hα_bdy : u1 = ustar → α u1 = 0)
    (hα_lt : u1 < ustar → α u1 < α ustar)
    {v : ℝ → ℝ → ℝ} (hvc : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (Icc u1 u2 ×ˢ Icc t1 t2))
    (hv1 : v ustar t1 < v ustar tstar) (hv2 : v ustar tstar < v ustar t2)
    (hF_in : ∀ u ∈ Icc u1 u2, ∀ t ∈ Icc t1 t2,
      F (u, (t : S1)) ∈ B.e.source ∧ (B.e (F (u, (t : S1)))).1 0 = α u ∧
        (B.e (F (u, (t : S1)))).1 1 = v u t) :
    ∃ W : Set M, IsOpen W ∧ F (ustar, (tstar : S1)) ∈ W ∧ W ⊆ F '' (J ×ˢ univ) := by
  let v_lo := (v ustar t1 + v ustar tstar) / 2
  let v_hi := (v ustar tstar + v ustar t2) / 2
  have hv_lo_lt : v ustar t1 < v_lo := by dsimp [v_lo]; linarith
  have hv_mid1 : v_lo < v ustar tstar := by dsimp [v_lo]; linarith
  have hv_mid2 : v ustar tstar < v_hi := by dsimp [v_hi]; linarith
  have hv_hi_gt : v_hi < v ustar t2 := by dsimp [v_hi]; linarith
  have hc1 : ContinuousOn (fun u => v u t1) (Icc u1 u2) :=
    hvc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu, left_mem_Icc.mpr (ht1s.trans hts2).le⟩)
  have hc2 : ContinuousOn (fun u => v u t2) (Icc u1 u2) :=
    hvc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu, right_mem_Icc.mpr (ht1s.trans hts2).le⟩)
  have hus_mem : ustar ∈ Icc u1 u2 := ⟨hu1s, hus2.le⟩
  have hnh1 := (hc1.continuousWithinAt hus_mem).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hv_lo_lt)
  have hnh2 := (hc2.continuousWithinAt hus_mem).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hv_hi_gt)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hnh1 hnh2)
  let u1' := max u1 (ustar - δ / 2)
  let u2' := min u2 (ustar + δ / 2)
  have hu1'_le : u1' ≤ ustar := max_le hu1s (by linarith)
  have hus_lt_u2' : ustar < u2' := lt_min hus2 (by linarith)
  have hsub_u : Icc u1' u2' ⊆ Icc u1 u2 :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hv_straddle : ∀ u ∈ Icc u1' u2', v u t1 < v_lo ∧ v_hi < v u t2 := by
    intro u hu
    have hball : u ∈ Metric.ball ustar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : ustar - δ / 2 ≤ u := (le_max_right _ _).trans hu.1
      have h2 : u ≤ ustar + δ / 2 := hu.2.trans (min_le_right _ _)
      constructor <;> linarith
    exact hδ ⟨hball, hsub_u hu⟩
  -- Pick open box in B.e.target!
  have hstar_tgt : B.e (F (ustar, (tstar : S1))) ∈ B.e.target :=
    B.e.map_source (hF_in ustar hus_mem tstar ⟨ht1s.le, hts2.le⟩).1
  rw [B.htarget] at hstar_tgt
  have hαstar_eq : (B.e (F (ustar, (tstar : S1)))).1 0 = α ustar :=
    (hF_in ustar hus_mem tstar ⟨ht1s.le, hts2.le⟩).2.1
  have hvstar_eq : (B.e (F (ustar, (tstar : S1)))).1 1 = v ustar tstar :=
    (hF_in ustar hus_mem tstar ⟨ht1s.le, hts2.le⟩).2.2
  -- Shrink v_lo, v_hi inside (B.c, B.d) if needed:
  let w_lo := max v_lo ((B.c + v ustar tstar) / 2)
  let w_hi := min v_hi ((v ustar tstar + B.d) / 2)
  have hw_lo_gt : B.c < w_lo := lt_of_lt_of_le (by rw [← hvstar_eq]; linarith [hstar_tgt.2.1]) (le_max_right _ _)
  have hw_hi_lt : w_hi < B.d := lt_of_le_of_lt (min_le_right _ _) (by rw [← hvstar_eq]; linarith [hstar_tgt.2.2])
  have hw_mid1 : w_lo < v ustar tstar := max_lt hv_mid1 (by rw [← hvstar_eq]; linarith [hstar_tgt.2.1])
  have hw_mid2 : v ustar tstar < w_hi := lt_min hv_mid2 (by rw [← hvstar_eq]; linarith [hstar_tgt.2.2])
  let lo_u : ℝ := if u1 = ustar then B.a else α u1'
  let hi_u : ℝ := α u2'
  have hlo_lt_star : lo_u < α ustar := by
    by_cases h : u1 = ustar
    · simp only [lo_u, if_pos h]; rw [← hαstar_eq]; exact hstar_tgt.1.1
    · simp only [lo_u, if_neg h]
      have hu1'_lt : u1' < ustar := max_lt (lt_of_le_of_ne hu1s h) (by linarith)
      exact hαm (hsub_u (left_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) hus_mem hu1'_lt
  have hstar_lt_hi : α ustar < hi_u :=
    hαm hus_mem (hsub_u (right_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) hus_lt_u2'
  have hB_lo : B.a ≤ lo_u := by
    by_cases h : u1 = ustar
    · simp only [lo_u, if_pos h]; exact le_rfl
    · simp only [lo_u, if_neg h]
      have ht := B.e.map_source (hF_in u1' (hsub_u (left_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) tstar ⟨ht1s.le, hts2.le⟩).1
      rw [B.htarget] at ht
      have h1 : B.a < (B.e (F (u1', (tstar : S1)))).1 0 := ht.1.1
      rw [(hF_in u1' (hsub_u (left_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) tstar ⟨ht1s.le, hts2.le⟩).2.1] at h1
      exact h1.le
  have hB_hi : hi_u ≤ B.b := by
    have ht := B.e.map_source (hF_in u2' (hsub_u (right_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) tstar ⟨ht1s.le, hts2.le⟩).1
    rw [B.htarget] at ht
    have h1 : (B.e (F (u2', (tstar : S1)))).1 0 < B.b := ht.1.2
    rw [(hF_in u2' (hsub_u (right_mem_Icc.mpr (hu1'_le.trans hus_lt_u2'.le))) tstar ⟨ht1s.le, hts2.le⟩).2.1] at h1
    exact h1.le
  let S_box : Set H2 := {p : H2 | p.1 0 ∈ Ioo lo_u hi_u ∧ p.1 1 ∈ Ioo w_lo w_hi}
  have hS_sub : S_box ⊆ B.e.target := fun p hp => by
    rw [B.htarget]
    exact ⟨⟨lt_of_le_of_lt hB_lo hp.1.1, lt_of_lt_of_le hp.1.2 hB_hi⟩,
      ⟨lt_trans hw_lo_gt hp.2.1, lt_trans hp.2.2 hw_hi_lt⟩⟩
  refine ⟨B.e.symm '' S_box,
    (B.e.symm.isOpen_image_iff_of_subset_source hS_sub).mpr (isOpen_box_H2 lo_u hi_u w_lo w_hi), ?_, ?_⟩
  · refine ⟨B.e (F (ustar, (tstar : S1))), ?_, B.e.left_inv (hF_in ustar hus_mem tstar ⟨ht1s.le, hts2.le⟩).1⟩
    exact ⟨by rw [hαstar_eq]; exact ⟨hlo_lt_star, hstar_lt_hi⟩, by rw [hvstar_eq]; exact ⟨hw_mid1, hw_mid2⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp0 : p.1 0 ∈ Ioo lo_u hi_u := hp.1
    have hp1 : p.1 1 ∈ Ioo w_lo w_hi := hp.2
    have hp0_in : p.1 0 ∈ Icc (α u1') (α u2') := by
      refine ⟨?_, hp0.2.le⟩
      by_cases h : u1 = ustar
      · have hu1'_eq : u1' = u1 := max_eq_left (by linarith)
        rw [hu1'_eq, hα_bdy h]; exact p.2
      · simp only [lo_u, if_neg h] at hp0; exact hp0.1.le
    obtain ⟨u, huI, hαu⟩ := intermediate_value_Icc (hu1'_le.trans hus_lt_u2'.le) (hαc.mono hsub_u) hp0_in
    have hu_lt2 : u < u2 := lt_of_lt_of_le (lt_of_le_of_ne huI.2 (fun h => by
      rw [h] at hαu; exact ne_of_lt hp0.2 hαu.symm)) (min_le_left _ _)
    have huJ : u ∈ J := by
      by_cases h1 : u = u1
      · by_cases hs : u1 = ustar
        · rw [h1]; exact hJ_left hs
        · exfalso
          have hu1'_gt : u1 < u1' := by
            have : u1 < ustar := lt_of_le_of_ne hu1s hs
            by_cases hlt : u1 < ustar - δ / 2
            · exact lt_of_lt_of_le hlt (le_max_right _ _)
            · push Not at hlt
              have hu1'_eq : u1' = u1 := max_eq_left hlt
              rw [h1, ← hu1'_eq] at hαu
              simp only [lo_u, if_neg hs] at hp0
              exact absurd hαu.symm (ne_of_gt hp0.1)
          linarith [huI.1]
      · exact hJ_oo ⟨lt_of_le_of_ne ((le_max_left _ _).trans huI.1) (Ne.symm h1), hu_lt2⟩
    have hvs := hv_straddle u huI
    have hp1_in : p.1 1 ∈ Icc (v u t1) (v u t2) :=
      ⟨hvs.1.le.trans ((le_max_left _ _).trans hp1.1.le),
        hp1.2.le.trans ((min_le_left _ _).trans hvs.2.le)⟩
    have hv_cont_t : ContinuousOn (fun t => v u t) (Icc t1 t2) :=
      hvc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hsub_u huI, ht⟩)
    obtain ⟨t, htI, hvt⟩ := intermediate_value_Icc (ht1s.trans hts2).le hv_cont_t hp1_in
    refine ⟨(u, (t : S1)), ⟨huJ, trivial⟩, ?_⟩
    have hF_prop := hF_in u (hsub_u huI) t htI
    have hBe_eq : B.e (F (u, (t : S1))) = p := by
      ext i; fin_cases i
      · exact hF_prop.2.1.trans hαu
      · exact hF_prop.2.2.trans hvt
    rw [← hBe_eq, B.e.left_inv hF_prop.1]

-- Main local structure theorem (Reeb stability for compact circle leaves on orientable surfaces):
-- every leaf `Leaf x0` has a positively-oriented saturated product tube `OrientedCyl`.
set_option maxHeartbeats 800000 in
lemma exists_orientedCyl_at {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) (x0 : M) :
    ∃ (C : OrientedCyl A r) (t0 : ℝ),
      t0 ∈ Icc C.a C.b ∧ r x0 (C.toFun (t0, 0)) ∧ C.rightBdy = false ∧
      (IsBdyPt A r x0 → C.leftBdy = true ∧ t0 = C.a) ∧
      (¬ IsBdyPt A r x0 → C.leftBdy = false ∧ t0 ∈ Ioo C.a C.b) := by
  classical
  obtain ⟨cc⟩ := exists_cyclicCover hA_sub hA_cov hA_pos hFol hLeaf x0
  let k := cc.k
  have hk : 3 ≤ k := cc.hk
  have hkpos_nat : 0 < k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hkpos_nat
  let jNext (j : Fin k) : Fin k := ⟨(j.1 + 1) % k, Nat.mod_lt _ hkpos_nat⟩
  let jPrev (j : Fin k) : Fin k := ⟨(j.1 + k - 1) % k, Nat.mod_lt _ hkpos_nat⟩
  have hjNext_prev : ∀ j : Fin k, jNext (jPrev j) = j := fun j => by
    apply Fin.ext; dsimp [jNext, jPrev]
    have hj := j.isLt
    by_cases h0 : j.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      have h1 : k - 1 + 1 = k := by omega
      rw [h1, Nat.mod_self]
    · have h1 : j.1 + k - 1 = k + (j.1 - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.1 - 1 < k)]
      have h2 : j.1 - 1 + 1 = j.1 := by omega
      rw [h2, Nat.mod_eq_of_lt hj]
  have hjPrev_next : ∀ j : Fin k, jPrev (jNext j) = j := fun j => by
    apply Fin.ext; dsimp [jNext, jPrev]
    have hj := j.isLt
    by_cases h1 : j.1 + 1 < k
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : j.1 + 1 + k - 1 = k + j.1 := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    · have hjeq : j.1 + 1 = k := by omega
      rw [hjeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
  -- 1. Seam boxes S j around each seam point p j = (B j).symm (u0 j, vp j) inside B j ∩ B (jNext j)
  let pSeam (j : Fin k) : M := (cc.B j).e.symm (mkH2 (cc.u0 j) (cc.vp j) (cc.hu0_nonneg j))
  have hp_tgt (j : Fin k) : mkH2 (cc.u0 j) (cc.vp j) (cc.hu0_nonneg j) ∈ (cc.B j).e.target := by
    rw [(cc.B j).htarget]; exact ⟨cc.hu0_mem j, cc.hvp j⟩
  have hp_tgt_next (j : Fin k) : mkH2 (cc.u0 (jNext j)) (cc.vm (jNext j)) (cc.hu0_nonneg (jNext j)) ∈ (cc.B (jNext j)).e.target := by
    rw [(cc.B (jNext j)).htarget]; exact ⟨cc.hu0_mem (jNext j), cc.hvm (jNext j)⟩
  have hp_src1 (j : Fin k) : pSeam j ∈ (cc.B j).e.source := (cc.B j).e.map_target (hp_tgt j)
  have hp_src2 (j : Fin k) : pSeam j ∈ (cc.B (jNext j)).e.source := by
    dsimp [pSeam]; rw [cc.hseam_eq j]; exact (cc.B (jNext j)).e.map_target (hp_tgt_next j)
  have hS_ex (j : Fin k) : ∃ S : FBox A r,
      pSeam j ∈ S.e.source ∧ S.e.source ⊆ (cc.B j).e.source ∧ S.e.source ⊆ (cc.B (jNext j)).e.source ∧
      (∀ y, S.e y = (cc.B j).e y) ∧ (∀ p, S.e.symm p = (cc.B j).e.symm p) ∧
      (cc.vm j + cc.vp j) / 2 ≤ S.c := by
    obtain ⟨S0, hpS0, hsub2, hsub1, heq, hsymm⟩ :=
      (cc.B j).exists_shrink_subset (hp_src1 j) (cc.B (jNext j)).e.open_source (hp_src2 j)
    have hpt : S0.e (pSeam j) ∈ S0.e.target := S0.e.map_source hpS0
    rw [S0.htarget, heq, (cc.B j).e.right_inv (hp_tgt j)] at hpt
    let c1 := max S0.c ((cc.vm j + cc.vp j) / 2)
    let S1 := S0.shrink le_rfl le_rfl (c' := c1) (le_max_left _ _) le_rfl
    have hvp_gt : c1 < cc.vp j := max_lt hpt.2.1 (by linarith [cc.hvmp j])
    refine ⟨S1, ⟨hpS0, by
        change (S0.e (pSeam j)).1 0 ∈ Ioo S0.a S0.b
        rw [heq, (cc.B j).e.right_inv (hp_tgt j)]; exact hpt.1,
      by
        change (S0.e (pSeam j)).1 1 ∈ Ioo c1 S0.d
        rw [heq, (cc.B j).e.right_inv (hp_tgt j)]; exact ⟨hvp_gt, hpt.2.2⟩⟩,
      fun y hy => hsub1 hy.1, fun y hy => hsub2 hy.1, fun y => heq y, fun p => hsymm p, le_max_right _ _⟩
  let S (j : Fin k) : FBox A r := Classical.choose (hS_ex j)
  have hS_spec (j : Fin k) := Classical.choose_spec (hS_ex j)
  have hS_mono (j : Fin k) := strictMono_transMap_on_shrink hA_sub hA_cov hLeaf
    (cc.B j) (cc.B (jNext j)) (S j) (hS_spec j).2.1 (hS_spec j).2.2.1
    (hS_spec j).2.2.2.1 (hS_spec j).2.2.2.2.1 (hS_spec j).1 (cc.hseam_pos j).1
  -- 2. Seam maps tMap j, wMap j and cumulative transport α m
  let tMap (j : Fin k) (u : ℝ) : ℝ := (transMap (cc.B j).e (cc.B (jNext j)).e (mkE2 u (cc.vp j))) 0
  let wMap (j : Fin k) (u : ℝ) : ℝ := (transMap (cc.B j).e (cc.B (jNext j)).e (mkE2 u (cc.vp j))) 1
  let α : ℕ → ℝ → ℝ := fun m => Nat.rec id (fun n prev u => tMap ⟨n % k, Nat.mod_lt _ hkpos_nat⟩ (prev u)) m
  have hα_zero : ∀ u, α 0 u = u := fun _ => rfl
  have hα_succ : ∀ m u, α (m + 1) u = tMap ⟨m % k, Nat.mod_lt _ hkpos_nat⟩ (α m u) := fun _ _ => rfl
  have hτ_u0 (j : Fin k) : tMap j (cc.u0 j) = cc.u0 (jNext j) := by
    change ((cc.B (jNext j)).e ((cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j))))).1 0 = _
    have hsym : (𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j)) = mkH2 (cc.u0 j) (cc.vp j) (cc.hu0_nonneg j) := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (cc.hu0_nonneg j), mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsym, cc.hseam_eq j, (cc.B (jNext j)).e.right_inv (hp_tgt_next j)]; rfl
  have hω_u0 (j : Fin k) : wMap j (cc.u0 j) = cc.vm (jNext j) := by
    change ((cc.B (jNext j)).e ((cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j))))).1 1 = _
    have hsym : (𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j)) = mkH2 (cc.u0 j) (cc.vp j) (cc.hu0_nonneg j) := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (cc.hu0_nonneg j), mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsym, cc.hseam_eq j, (cc.B (jNext j)).e.right_inv (hp_tgt_next j)]; rfl
  have hα_u0 : ∀ m, α m (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 ⟨m % k, Nat.mod_lt _ hkpos_nat⟩ := by
    intro m; induction m with
    | zero => simp [hα_zero]
    | succ m ih =>
      rw [hα_succ, ih, hτ_u0]
      congr 1; apply Fin.ext; dsimp [jNext]; exact Nat.mod_add_mod m k 1
  -- Continuity of tMap j and wMap j at u0 j:
  have hτω_cont (j : Fin k) : ContinuousAt (tMap j) (cc.u0 j) ∧ ContinuousAt (wMap j) (cc.u0 j) := by
    have hpt_S : (S j).e (pSeam j) ∈ (S j).e.target := (S j).e.map_source (hS_spec j).1
    rw [(S j).htarget, (hS_spec j).2.2.2.1, (cc.B j).e.right_inv (hp_tgt j)] at hpt_S
    let U_u : Set ℝ := (fun u : ℝ => (𝓡∂ 2).symm (mkE2 u (cc.vp j))) ⁻¹' (S j).e.target
    have hU_open : IsOpen U_u :=
      (S j).e.open_target.preimage ((𝓡∂ 2).continuous_symm.comp (continuous_mkE2.comp (continuous_id.prodMk continuous_const)))
    have hU_mem : cc.u0 j ∈ U_u := by
      change (𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j)) ∈ (S j).e.target
      have hsym : (𝓡∂ 2).symm (mkE2 (cc.u0 j) (cc.vp j)) = mkH2 (cc.u0 j) (cc.vp j) (cc.hu0_nonneg j) := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (cc.hu0_nonneg j), mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsym, (S j).htarget]; exact ⟨hpt_S.1, hpt_S.2⟩
    have hcomp_cont : ContinuousOn (fun u : ℝ => (cc.B (jNext j)).e ((cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 u (cc.vp j))))) U_u := by
      have h1 : ContinuousOn (fun u : ℝ => (S j).e.symm ((𝓡∂ 2).symm (mkE2 u (cc.vp j)))) U_u :=
        (S j).e.continuousOn_invFun.comp
          ((𝓡∂ 2).continuous_symm.comp (continuous_mkE2.comp (continuous_id.prodMk continuous_const))).continuousOn
          (fun u hu => hu)
      have h2 := (cc.B (jNext j)).e.continuousOn.comp h1 (fun u hu => (hS_spec j).2.2.1 ((S j).e.map_target hu))
      refine h2.congr fun u _ => ?_
      dsimp only [Function.comp]
      rw [(hS_spec j).2.2.2.2.1]
    exact ⟨((continuous_H2_coord 0).comp_continuousOn hcomp_cont).continuousAt (hU_open.mem_nhds hU_mem),
      ((continuous_H2_coord 1).comp_continuousOn hcomp_cont).continuousAt (hU_open.mem_nhds hU_mem)⟩
  have hα_cont : ∀ m, ContinuousAt (α m) (cc.u0 ⟨0, hkpos_nat⟩) := by
    intro m; induction m with
    | zero => exact continuousAt_id
    | succ m ih =>
      have h := (hτω_cont ⟨m % k, Nat.mod_lt _ hkpos_nat⟩).1
      rw [← hα_u0 m] at h
      exact h.comp ih
  -- 3. Choose δ0 > 0 so all α j u stay inside (S j).a..(S j).b and wMap j (α j u) stay in (B (jNext j)).c..mid!
  have hgood_nhds : ∀ j : Fin k,
      {u : ℝ | α j.1 u ∈ Ioo (S j).a (S j).b ∧
        wMap j (α j.1 u) ∈ Ioo (cc.B (jNext j)).c ((cc.vm (jNext j) + cc.vp (jNext j)) / 2)} ∈
        𝓝 (cc.u0 ⟨0, hkpos_nat⟩) := by
    intro j
    have hpt_S : (S j).e (pSeam j) ∈ (S j).e.target := (S j).e.map_source (hS_spec j).1
    rw [(S j).htarget, (hS_spec j).2.2.2.1, (cc.B j).e.right_inv (hp_tgt j)] at hpt_S
    have hαj_eq : α j.1 (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 j := by
      rw [hα_u0]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    have h1 : (α j.1) ⁻¹' Ioo (S j).a (S j).b ∈ 𝓝 (cc.u0 ⟨0, hkpos_nat⟩) :=
      (hα_cont j.1).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hαj_eq]; exact hpt_S.1))
    have hωα_cont : ContinuousAt (fun u => wMap j (α j.1 u)) (cc.u0 ⟨0, hkpos_nat⟩) := by
      have h := (hτω_cont j).2; rw [← hαj_eq] at h; exact h.comp (hα_cont j.1)
    have h2 : (fun u => wMap j (α j.1 u)) ⁻¹' Ioo (cc.B (jNext j)).c ((cc.vm (jNext j) + cc.vp (jNext j)) / 2) ∈
        𝓝 (cc.u0 ⟨0, hkpos_nat⟩) :=
      hωα_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        change wMap j (α j.1 (cc.u0 ⟨0, hkpos_nat⟩)) ∈ _
        rw [hαj_eq, hω_u0 j]
        exact ⟨(cc.hvm (jNext j)).1, by linarith [cc.hvmp (jNext j)]⟩))
    exact Filter.inter_mem h1 h2
  have hall_nhds : (⋂ j : Fin k, {u : ℝ | α j.1 u ∈ Ioo (S j).a (S j).b ∧
      wMap j (α j.1 u) ∈ Ioo (cc.B (jNext j)).c ((cc.vm (jNext j) + cc.vp (jNext j)) / 2)}) ∈
      𝓝 (cc.u0 ⟨0, hkpos_nat⟩) :=
    Filter.iInter_mem.mpr hgood_nhds
  obtain ⟨δ0', hδ0'pos, hδ0'ball⟩ := Metric.mem_nhds_iff.mp hall_nhds
  let δ0 : ℝ := if IsBdyPt A r x0 then δ0' / 2 else min (δ0' / 2) (cc.u0 ⟨0, hkpos_nat⟩ / 2)
  have hδ0pos : 0 < δ0 := by
    by_cases hb : IsBdyPt A r x0
    · simp only [δ0, if_pos hb]; linarith
    · simp only [δ0, if_neg hb]
      have hu0_pos : 0 < cc.u0 ⟨0, hkpos_nat⟩ :=
        lt_of_le_of_ne (cc.hu0_nonneg _) (fun h => hb ((cc.hu0_bdy _).mp h.symm))
      exact lt_min (by linarith) (by linarith)
  let a0 : ℝ := if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0
  let b0 : ℝ := cc.u0 ⟨0, hkpos_nat⟩ + δ0
  have ha0_nonneg : 0 ≤ a0 := by
    by_cases hb : IsBdyPt A r x0
    · simp only [a0, if_pos hb]; exact le_rfl
    · simp only [a0, if_neg hb]
      have : δ0 ≤ cc.u0 ⟨0, hkpos_nat⟩ / 2 := by simp only [δ0, if_neg hb]; exact min_le_right _ _
      linarith [cc.hu0_nonneg ⟨0, hkpos_nat⟩]
  have ha0_pos_int : ¬ IsBdyPt A r x0 → 0 < a0 := fun hb => by
    simp only [a0, if_neg hb]
    have hu0_pos : 0 < cc.u0 ⟨0, hkpos_nat⟩ :=
      lt_of_le_of_ne (cc.hu0_nonneg _) (fun h => hb ((cc.hu0_bdy _).mp h.symm))
    have : δ0 ≤ cc.u0 ⟨0, hkpos_nat⟩ / 2 := by simp only [δ0, if_neg hb]; exact min_le_right _ _
    linarith
  have hu0_in_I0 : cc.u0 ⟨0, hkpos_nat⟩ ∈ Icc a0 b0 := by
    by_cases hb : IsBdyPt A r x0
    · have h0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
      simp only [a0, b0, if_pos hb, h0]; exact ⟨le_rfl, by linarith⟩
    · simp only [a0, b0, if_neg hb]; exact ⟨by linarith, by linarith⟩
  have hI0_ball : ∀ u ∈ Icc a0 b0, u ∈ Metric.ball (cc.u0 ⟨0, hkpos_nat⟩) δ0' := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ0_le : δ0 ≤ δ0' / 2 := by
      by_cases hb : IsBdyPt A r x0
      · simp only [δ0, if_pos hb]; exact le_rfl
      · simp only [δ0, if_neg hb]; exact min_le_left _ _
    by_cases hb : IsBdyPt A r x0
    · have h0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
      simp only [a0, b0, if_pos hb, h0] at hu
      rw [h0]; constructor <;> linarith [hu.1, hu.2]
    · simp only [a0, b0, if_neg hb] at hu
      constructor <;> linarith [hu.1, hu.2]
  have hgood_I0 : ∀ u ∈ Icc a0 b0, ∀ j : Fin k,
      0 ≤ α j.1 u ∧ α j.1 u ∈ Ioo (S j).a (S j).b ∧
      α j.1 u ∈ Ioo (cc.B j).a (cc.B j).b ∧
      wMap j (α j.1 u) ∈ Ioo (cc.B (jNext j)).c ((cc.vm (jNext j) + cc.vp (jNext j)) / 2) := by
    intro u hu j
    have hmem := mem_iInter.mp (hδ0'ball (hI0_ball u hu)) j
    have hnonneg : 0 ≤ α j.1 u := by
      cases hjn : j.1 with
      | zero => rw [hα_zero]; exact le_trans ha0_nonneg hu.1
      | succ m =>
        rw [hα_succ]
        exact ((cc.B (jNext ⟨m % k, Nat.mod_lt _ hkpos_nat⟩)).e
          ((cc.B ⟨m % k, Nat.mod_lt _ hkpos_nat⟩).e.symm ((𝓡∂ 2).symm (mkE2 (α m u) (cc.vp _))))).2
    have hB_in : α j.1 u ∈ Ioo (cc.B j).a (cc.B j).b := by
      have hpt_S : (S j).e (pSeam j) ∈ (S j).e.target := (S j).e.map_source (hS_spec j).1
      rw [(S j).htarget, (hS_spec j).2.2.2.1, (cc.B j).e.right_inv (hp_tgt j)] at hpt_S
      have hpS : mkH2 (α j.1 u) (cc.vp j) hnonneg ∈ (S j).e.target := by
        rw [(S j).htarget]; exact ⟨hmem.1, hpt_S.2⟩
      have hx := (hS_spec j).2.1 ((S j).e.map_target hpS)
      have ht := (cc.B j).e.map_source hx
      rw [← (hS_spec j).2.2.2.1, (S j).e.right_inv hpS, (cc.B j).htarget] at ht
      exact ht.1
    exact ⟨hnonneg, hmem.1, hB_in, hmem.2⟩
  -- 4. α m is ContinuousOn, StrictMonoOn, and preserves leaves for all m ≤ k!
  have hα_props : ∀ m, m ≤ k →
      ContinuousOn (α m) (Icc a0 b0) ∧ StrictMonoOn (α m) (Icc a0 b0) ∧
      ∀ (u : ℝ) (hu : u ∈ Icc a0 b0), ∃ hαn : 0 ≤ α m u,
        α m u ∈ Ioo (cc.B ⟨m % k, Nat.mod_lt _ hkpos_nat⟩).a (cc.B ⟨m % k, Nat.mod_lt _ hkpos_nat⟩).b ∧
        r ((cc.B ⟨0, hkpos_nat⟩).e.symm (mkH2 u (cc.vp ⟨0, hkpos_nat⟩) (le_trans ha0_nonneg hu.1)))
          ((cc.B ⟨m % k, Nat.mod_lt _ hkpos_nat⟩).e.symm (mkH2 (α m u) (cc.vp ⟨m % k, Nat.mod_lt _ hkpos_nat⟩) hαn)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨continuousOn_id, strictMonoOn_id, fun u hu => ?_⟩
      exact ⟨le_trans ha0_nonneg hu.1, (hgood_I0 u hu ⟨0, hkpos_nat⟩).2.2.1, Setoid.refl _⟩
    | succ m ih =>
      have hmlt : m < k := Nat.lt_of_succ_le hm
      obtain ⟨ih_c, ih_m, ih_r⟩ := ih hmlt.le
      let jm : Fin k := ⟨m, hmlt⟩
      have hmod_m : (⟨m % k, Nat.mod_lt _ hkpos_nat⟩ : Fin k) = jm := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hmlt
      have hmod_m1 : (⟨(m + 1) % k, Nat.mod_lt _ hkpos_nat⟩ : Fin k) = jNext jm := rfl
      have hS_vp : cc.vp jm ∈ Ioo (S jm).c (S jm).d := by
        have hpt_S := (S jm).e.map_source (hS_spec jm).1
        rw [(S jm).htarget, (hS_spec jm).2.2.2.1, (cc.B jm).e.right_inv (hp_tgt jm)] at hpt_S
        exact hpt_S.2
      have hτ_cont_on : ContinuousOn (tMap jm) {v | 0 ≤ v ∧ v ∈ Ioo (S jm).a (S jm).b} := by
        have h1 : ContinuousOn (fun v => (S jm).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jm))))
            {v | 0 ≤ v ∧ v ∈ Ioo (S jm).a (S jm).b} := by
          refine (S jm).e.continuousOn_invFun.comp
            ((𝓡∂ 2).continuous_symm.comp (continuous_mkE2.comp (continuous_id.prodMk continuous_const))).continuousOn ?_
          intro v hv
          have hsym : (𝓡∂ 2).symm (mkE2 v (cc.vp jm)) = mkH2 v (cc.vp jm) hv.1 := by
            ext i; fin_cases i
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hv.1, mkH2]
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
          dsimp only; rw [hsym, (S jm).htarget]; exact ⟨hv.2, hS_vp⟩
        have h2 : ContinuousOn (fun v => ((cc.B (jNext jm)).e ((S jm).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jm))))).1 0)
            {v | 0 ≤ v ∧ v ∈ Ioo (S jm).a (S jm).b} :=
          (continuous_H2_coord 0).comp_continuousOn ((cc.B (jNext jm)).e.continuousOn.comp h1
            (fun v hv => by
              have hsym : (𝓡∂ 2).symm (mkE2 v (cc.vp jm)) = mkH2 v (cc.vp jm) hv.1 := by
                ext i; fin_cases i
                · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hv.1, mkH2]
                · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
              exact (hS_spec jm).2.2.1 ((S jm).e.map_target (by rw [hsym, (S jm).htarget]; exact ⟨hv.2, hS_vp⟩))))
        refine h2.congr fun v _ => ?_
        change ((cc.B (jNext jm)).e ((cc.B jm).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jm))))).1 0 = _
        dsimp only; rw [(hS_spec jm).2.2.2.2.1]
      have hmaps_m : MapsTo (α m) (Icc a0 b0) {v | 0 ≤ v ∧ v ∈ Ioo (S jm).a (S jm).b} := fun u hu =>
        ⟨(hgood_I0 u hu jm).1, (hgood_I0 u hu jm).2.1⟩
      have hα_eq : α (m + 1) = tMap jm ∘ α m := by
        ext u; rw [hα_succ, hmod_m]; rfl
      refine ⟨by rw [hα_eq]; exact hτ_cont_on.comp ih_c hmaps_m,
        by
          rw [hα_eq]
          intro u1 hu1 u2 hu2 h12
          exact (hS_mono jm).2 (cc.vp jm) hS_vp (hmaps_m hu1) (hmaps_m hu2) (ih_m hu1 hu2 h12),
        fun u hu => ?_⟩
      obtain ⟨hαmn, _, hrm⟩ := ih_r u hu
      have hnonneg_next : 0 ≤ α (m + 1) u := by
        rw [hα_eq]
        exact ((cc.B (jNext jm)).e ((cc.B jm).e.symm ((𝓡∂ 2).symm (mkE2 (α m u) (cc.vp jm))))).2
      have hsym : (𝓡∂ 2).symm (mkE2 (α m u) (cc.vp jm)) = mkH2 (α m u) (cc.vp jm) hαmn := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hαmn, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hpS : mkH2 (α m u) (cc.vp jm) hαmn ∈ (S jm).e.target := by
        rw [(S jm).htarget]; exact ⟨(hgood_I0 u hu jm).2.1, hS_vp⟩
      let q1 : M := (cc.B jm).e.symm (mkH2 (α m u) (cc.vp jm) hαmn)
      have hq1_in_next : q1 ∈ (cc.B (jNext jm)).e.source := by
        dsimp [q1]; rw [← (hS_spec jm).2.2.2.2.1]; exact (hS_spec jm).2.2.1 ((S jm).e.map_target hpS)
      have hq1_u : ((cc.B (jNext jm)).e q1).1 0 = α (m + 1) u := by
        rw [hα_eq]; change ((cc.B (jNext jm)).e q1).1 0 = ((cc.B (jNext jm)).e ((cc.B jm).e.symm ((𝓡∂ 2).symm (mkE2 (α m u) (cc.vp jm))))).1 0
        rw [hsym]
      have hq1_tgt := (cc.B (jNext jm)).e.map_source hq1_in_next
      rw [(cc.B (jNext jm)).htarget] at hq1_tgt
      have hq1_0 : α (m + 1) u ∈ Ioo (cc.B (jNext jm)).a (cc.B (jNext jm)).b := by
        rw [← hq1_u]; exact hq1_tgt.1
      have hp2_tgt : mkH2 (α (m + 1) u) (cc.vp (jNext jm)) hnonneg_next ∈ (cc.B (jNext jm)).e.target := by
        rw [(cc.B (jNext jm)).htarget]; exact ⟨hq1_0, cc.hvp (jNext jm)⟩
      let q2 : M := (cc.B (jNext jm)).e.symm (mkH2 (α (m + 1) u) (cc.vp (jNext jm)) hnonneg_next)
      have hq2_src : q2 ∈ (cc.B (jNext jm)).e.source := (cc.B (jNext jm)).e.map_target hp2_tgt
      have hq2_u : ((cc.B (jNext jm)).e q2).1 0 = α (m + 1) u := by
        dsimp [q2]; rw [(cc.B (jNext jm)).e.right_inv hp2_tgt]; rfl
      have hr12 : r q1 q2 := (cc.B (jNext jm)).hplaque q1 hq1_in_next q2 hq2_src (hq1_u.trans hq2_u.symm)
      have hrm' : r ((cc.B ⟨0, hkpos_nat⟩).e.symm (mkH2 u (cc.vp ⟨0, hkpos_nat⟩) (le_trans ha0_nonneg hu.1))) q1 := by
        simpa [hmod_m, q1] using hrm
      refine ⟨hnonneg_next, by simpa [hmod_m1] using hq1_0, ?_⟩
      simpa [hmod_m1, q2] using Setoid.trans hrm' hr12
  -- 5. Trivial holonomy: α k u = u for all u ∈ Icc a0 b0!
  have hα_hol : ∀ u ∈ Icc a0 b0, α k u = u := by
    obtain ⟨hk_c, hk_m, hk_r⟩ := hα_props k le_rfl
    have hk_mod : (⟨k % k, Nat.mod_lt _ hkpos_nat⟩ : Fin k) = ⟨0, hkpos_nat⟩ := by
      apply Fin.ext; exact Nat.mod_self k
    have hk_fix : α k (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 ⟨0, hkpos_nat⟩ := by
      rw [hα_u0 k, hk_mod]
    have hI0_sub_B0 : Icc a0 b0 ⊆ Ioo (cc.B ⟨0, hkpos_nat⟩).a (cc.B ⟨0, hkpos_nat⟩).b :=
      fun u hu => (hgood_I0 u hu ⟨0, hkpos_nat⟩).2.2.1
    have hright : ∀ u ∈ Icc (cc.u0 ⟨0, hkpos_nat⟩) b0, α k u = u :=
      holonomy_eq_id_right hLeaf (cc.B ⟨0, hkpos_nat⟩) (cc.hu0_nonneg _) hu0_in_I0.2
        ((Icc_subset_Icc_left hu0_in_I0.1).trans hI0_sub_B0) (cc.hvp ⟨0, hkpos_nat⟩)
        (hk_c.mono (Icc_subset_Icc_left hu0_in_I0.1)) (hk_m.mono (Icc_subset_Icc_left hu0_in_I0.1)) hk_fix
        (fun u hu => by
          have hu0' : u ∈ Icc a0 b0 := Icc_subset_Icc_left hu0_in_I0.1 hu
          obtain ⟨hαn, hαB, hr⟩ := hk_r u hu0'
          refine ⟨hαn, by simpa [hk_mod] using hαB, ?_⟩
          simpa [hk_mod] using hr)
    intro u hu
    rcases le_total (cc.u0 ⟨0, hkpos_nat⟩) u with hge | hle
    · exact hright u ⟨hge, hu.2⟩
    · exact holonomy_eq_id_left hLeaf (cc.B ⟨0, hkpos_nat⟩) ha0_nonneg hu0_in_I0.1
        ((Icc_subset_Icc_right hu0_in_I0.2).trans hI0_sub_B0) (cc.hvp ⟨0, hkpos_nat⟩)
        (hk_c.mono (Icc_subset_Icc_right hu0_in_I0.2)) (hk_m.mono (Icc_subset_Icc_right hu0_in_I0.2)) hk_fix
        (fun u' hu' => by
          have hu0' : u' ∈ Icc a0 b0 := Icc_subset_Icc_right hu0_in_I0.2 hu'
          obtain ⟨hαn, hαB, hr⟩ := hk_r u' hu0'
          refine ⟨hαn, by simpa [hk_mod] using hαB, ?_⟩
          simpa [hk_mod] using hr) u ⟨hu.1, hle⟩
  -- 6. Seam matching & piecewise tube map Ψ : ℝ × S1 → M
  let w_minus (j : Fin k) (u : ℝ) : ℝ := wMap (jPrev j) (α (jPrev j).1 u)
  have hw_minus_in : ∀ u ∈ Icc a0 b0, ∀ j : Fin k,
      w_minus j u ∈ Ioo (cc.B j).c ((cc.vm j + cc.vp j) / 2) ∧ w_minus j u < cc.vp j := by
    intro u hu j
    have h := (hgood_I0 u hu (jPrev j)).2.2.2
    rw [hjNext_prev j] at h
    exact ⟨h, lt_trans h.2 (by linarith [cc.hvmp j])⟩
  have hw_minus_cont (j : Fin k) : ContinuousOn (w_minus j) (Icc a0 b0) := by
    let jp := jPrev j
    have hS_vp : cc.vp jp ∈ Ioo (S jp).c (S jp).d := by
      have hpt_S := (S jp).e.map_source (hS_spec jp).1
      rw [(S jp).htarget, (hS_spec jp).2.2.2.1, (cc.B jp).e.right_inv (hp_tgt jp)] at hpt_S
      exact hpt_S.2
    have hω_cont_on : ContinuousOn (wMap jp) {v | 0 ≤ v ∧ v ∈ Ioo (S jp).a (S jp).b} := by
      have h1 : ContinuousOn (fun v => (S jp).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jp))))
          {v | 0 ≤ v ∧ v ∈ Ioo (S jp).a (S jp).b} := by
        refine (S jp).e.continuousOn_invFun.comp
          ((𝓡∂ 2).continuous_symm.comp (continuous_mkE2.comp (continuous_id.prodMk continuous_const))).continuousOn ?_
        intro v hv
        have hsym : (𝓡∂ 2).symm (mkE2 v (cc.vp jp)) = mkH2 v (cc.vp jp) hv.1 := by
          ext i; fin_cases i
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hv.1, mkH2]
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
        dsimp only; rw [hsym, (S jp).htarget]; exact ⟨hv.2, hS_vp⟩
      have h2 : ContinuousOn (fun v => ((cc.B (jNext jp)).e ((S jp).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jp))))).1 1)
          {v | 0 ≤ v ∧ v ∈ Ioo (S jp).a (S jp).b} :=
        (continuous_H2_coord 1).comp_continuousOn ((cc.B (jNext jp)).e.continuousOn.comp h1
          (fun v hv => by
            have hsym : (𝓡∂ 2).symm (mkE2 v (cc.vp jp)) = mkH2 v (cc.vp jp) hv.1 := by
              ext i; fin_cases i
              · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hv.1, mkH2]
              · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
            exact (hS_spec jp).2.2.1 ((S jp).e.map_target (by rw [hsym, (S jp).htarget]; exact ⟨hv.2, hS_vp⟩))))
      refine h2.congr fun v _ => ?_
      change ((cc.B (jNext jp)).e ((cc.B jp).e.symm ((𝓡∂ 2).symm (mkE2 v (cc.vp jp))))).1 1 = _
      dsimp only; rw [(hS_spec jp).2.2.2.2.1]
    exact hω_cont_on.comp (hα_props jp.1 jp.isLt.le).1 (fun u hu => ⟨(hgood_I0 u hu jp).1, (hgood_I0 u hu jp).2.1⟩)
  have hseam_u : ∀ u ∈ Icc a0 b0, ∀ j : Fin k,
      (cc.B (jNext j)).e.symm ((𝓡∂ 2).symm (mkE2 (α (jNext j).1 u) (w_minus (jNext j) u))) =
        (cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (α j.1 u) (cc.vp j))) := by
    intro u hu j
    have hαj_n := (hgood_I0 u hu j).1
    have hαjn_n := (hgood_I0 u hu (jNext j)).1
    have hS_vp : cc.vp j ∈ Ioo (S j).c (S j).d := by
      have hpt_S := (S j).e.map_source (hS_spec j).1
      rw [(S j).htarget, (hS_spec j).2.2.2.1, (cc.B j).e.right_inv (hp_tgt j)] at hpt_S
      exact hpt_S.2
    have hsym1 : (𝓡∂ 2).symm (mkE2 (α j.1 u) (cc.vp j)) = mkH2 (α j.1 u) (cc.vp j) hαj_n := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hαj_n, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    have hsym2 : (𝓡∂ 2).symm (mkE2 (α (jNext j).1 u) (w_minus (jNext j) u)) =
        mkH2 (α (jNext j).1 u) (w_minus (jNext j) u) hαjn_n := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hαjn_n, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    rw [hsym1, hsym2]
    have hpS : mkH2 (α j.1 u) (cc.vp j) hαj_n ∈ (S j).e.target := by
      rw [(S j).htarget]; exact ⟨(hgood_I0 u hu j).2.1, hS_vp⟩
    have hsrc_next : (cc.B j).e.symm (mkH2 (α j.1 u) (cc.vp j) hαj_n) ∈ (cc.B (jNext j)).e.source := by
      rw [← (hS_spec j).2.2.2.2.1]; exact (hS_spec j).2.2.1 ((S j).e.map_target hpS)
    have hτ_eq : tMap j (α j.1 u) = α (jNext j).1 u := by
      have h1 : α (j.1 + 1) u = tMap j (α j.1 u) := by
        rw [hα_succ]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
      rw [← h1]
      by_cases hlt : j.1 + 1 < k
      · have hmod : (jNext j).1 = j.1 + 1 := Nat.mod_eq_of_lt hlt
        rw [hmod]
      · have hjeq : j.1 + 1 = k := by omega
        have hmod : (jNext j).1 = 0 := by change (j.1 + 1) % k = 0; rw [hjeq, Nat.mod_self]
        rw [hjeq, hmod, hα_zero, hα_hol u hu]
    have hH2_eq : mkH2 (α (jNext j).1 u) (w_minus (jNext j) u) hαjn_n =
        (cc.B (jNext j)).e ((cc.B j).e.symm (mkH2 (α j.1 u) (cc.vp j) hαj_n)) := by
      ext i; fin_cases i
      · change α (jNext j).1 u = _
        rw [← hτ_eq]
        change ((cc.B (jNext j)).e ((cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (α j.1 u) (cc.vp j))))).1 0 = _
        rw [hsym1]; rfl
      · change wMap (jPrev (jNext j)) (α (jPrev (jNext j)).1 u) = _
        rw [hjPrev_next j]
        change ((cc.B (jNext j)).e ((cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (α j.1 u) (cc.vp j))))).1 1 = _
        rw [hsym1]; rfl
    rw [hH2_eq, (cc.B (jNext j)).e.left_inv hsrc_next]
  let vPiece (j : Fin k) (u t : ℝ) : ℝ :=
    (1 - ((k : ℝ) * t - (j : ℝ))) * w_minus j u + ((k : ℝ) * t - (j : ℝ)) * cc.vp j
  let Ψ_piece (j : Fin k) (u t : ℝ) : M :=
    (cc.B j).e.symm ((𝓡∂ 2).symm (mkE2 (α j.1 u) (vPiece j u t)))
  have hvPiece_in : ∀ u ∈ Icc a0 b0, ∀ j : Fin k, ∀ t ∈ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k),
      vPiece j u t ∈ Icc (w_minus j u) (cc.vp j) ∧ vPiece j u t ∈ Ioo (cc.B j).c (cc.B j).d := by
    intro u hu j t ht
    have hs0 : 0 ≤ (k : ℝ) * t - (j : ℝ) := by
      have : (j : ℝ) ≤ (k : ℝ) * t := (div_le_iff₀ hkpos).mp ht.1 |>.trans_eq (mul_comm _ _)
      linarith
    have hs1 : (k : ℝ) * t - (j : ℝ) ≤ 1 := by
      have : (k : ℝ) * t ≤ (j : ℝ) + 1 := by
        have := (le_div_iff₀ hkpos).mp ht.2; linarith
      linarith
    have hw := hw_minus_in u hu j
    have hle1 : w_minus j u ≤ vPiece j u t := by dsimp [vPiece]; nlinarith [hw.2]
    have hle2 : vPiece j u t ≤ cc.vp j := by dsimp [vPiece]; nlinarith [hw.2]
    exact ⟨⟨hle1, hle2⟩, ⟨lt_of_lt_of_le hw.1.1 hle1, lt_of_le_of_lt hle2 (cc.hvp j).2⟩⟩
  have hΨ_piece_cont (j : Fin k) :
      ContinuousOn (fun p : ℝ × ℝ => Ψ_piece j p.1 p.2) (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) := by
    have hαc : ContinuousOn (fun p : ℝ × ℝ => α j.1 p.1) (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) :=
      (hα_props j.1 j.isLt.le).1.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hvc : ContinuousOn (fun p : ℝ × ℝ => vPiece j p.1 p.2) (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) := by
      have hwc : ContinuousOn (fun p : ℝ × ℝ => w_minus j p.1) (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) :=
        (hw_minus_cont j).comp continuous_fst.continuousOn (fun p hp => hp.1)
      have hsc : ContinuousOn (fun p : ℝ × ℝ => (k : ℝ) * p.2 - (j : ℝ)) (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) :=
        ((continuous_const.mul continuous_snd).sub continuous_const).continuousOn
      exact ((continuousOn_const.sub hsc).mul hwc).add (hsc.mul continuousOn_const)
    refine (cc.B j).e.continuousOn_invFun.comp
      ((𝓡∂ 2).continuous_symm.comp_continuousOn (continuous_mkE2.comp_continuousOn (hαc.prodMk hvc))) ?_
    intro p hp
    have hsym : (𝓡∂ 2).symm (mkE2 (α j.1 p.1) (vPiece j p.1 p.2)) =
        mkH2 (α j.1 p.1) (vPiece j p.1 p.2) (hgood_I0 p.1 hp.1 j).1 := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 p.1 hp.1 j).1, mkH2]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
    dsimp only; rw [hsym, (cc.B j).htarget]
    exact ⟨(hgood_I0 p.1 hp.1 j).2.2.1, (hvPiece_in p.1 hp.1 j p.2 hp.2).2⟩
  let Ψ_raw (p : ℝ × ℝ) : M :=
    let idx : Fin k := ⟨min (Nat.floor ((k : ℝ) * p.2)) (k - 1), by omega⟩
    Ψ_piece idx p.1 p.2
  have hΨ_raw_eq_piece : ∀ (j : Fin k) (u : ℝ) (hu : u ∈ Icc a0 b0) (t : ℝ)
      (ht : t ∈ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)),
      Ψ_raw (u, t) = Ψ_piece j u t := by
    intro j u hu t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · -- Right endpoint t = (j + 1) / k!
      have hkt : (k : ℝ) * (((j : ℕ) + 1 : ℝ) / k) = ((j.1 + 1 : ℕ) : ℝ) := by
        rw [mul_div_cancel₀ _ hkpos.ne']; push_cast; ring
      have hfl : Nat.floor ((k : ℝ) * (((j : ℕ) + 1 : ℝ) / k)) = j.1 + 1 := by
        rw [hkt, Nat.floor_natCast]
      by_cases hj1 : j.1 + 1 < k
      · have hidx : (⟨min (Nat.floor ((k : ℝ) * (((j : ℕ) + 1 : ℝ) / k))) (k - 1), by omega⟩ : Fin k) = jNext j := by
          apply Fin.ext
          change min (Nat.floor ((k : ℝ) * (((j : ℕ) + 1 : ℝ) / k))) (k - 1) = (j.1 + 1) % k
          rw [hfl, min_eq_left (by omega), Nat.mod_eq_of_lt hj1]
        change Ψ_piece _ u _ = _
        rw [hidx]
        have hv1 : vPiece (jNext j) u (((j : ℕ) + 1 : ℝ) / k) = w_minus (jNext j) u := by
          dsimp [vPiece]; rw [hkt]
          have hmod : ((jNext j : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mod_eq_of_lt hj1
          rw [hmod]; ring
        have hv2 : vPiece j u (((j : ℕ) + 1 : ℝ) / k) = cc.vp j := by
          dsimp [vPiece]; rw [hkt]; push_cast; ring
        dsimp only [Ψ_piece]; rw [hv1, hv2]; exact hseam_u u hu j
      · have hjeq : j.1 + 1 = k := by omega
        have hidx : (⟨min (Nat.floor ((k : ℝ) * (((j : ℕ) + 1 : ℝ) / k))) (k - 1), by omega⟩ : Fin k) = j := by
          apply Fin.ext
          change min (Nat.floor ((k : ℝ) * (((j : ℕ) + 1 : ℝ) / k))) (k - 1) = j.1
          rw [hfl, min_eq_right (by omega)]; omega
        change Ψ_piece _ u _ = _; rw [hidx]
    · -- Strictly inside [j/k, (j+1)/k): floor (k * t) = j!
      have hkt1 : (j : ℝ) ≤ (k : ℝ) * t := (div_le_iff₀ hkpos).mp ht.1 |>.trans_eq (mul_comm _ _)
      have hkt2 : (k : ℝ) * t < (j : ℝ) + 1 := by
        have := (lt_div_iff₀ hkpos).mp hlt; linarith
      have hfl : Nat.floor ((k : ℝ) * t) = j.1 :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hkt1)).mpr ⟨hkt1, hkt2⟩
      have hidx : (⟨min (Nat.floor ((k : ℝ) * t)) (k - 1), by omega⟩ : Fin k) = j := by
        apply Fin.ext
        change min (Nat.floor ((k : ℝ) * t)) (k - 1) = j.1
        rw [hfl, min_eq_left (by omega)]
      change Ψ_piece _ u _ = _; rw [hidx]
  have hΨ_raw_cont : ContinuousOn Ψ_raw (Icc a0 b0 ×ˢ Icc (0 : ℝ) 1) := by
    -- Cover Icc a0 b0 × Icc 0 1 by finite union of closed pieces!
    have hcov : Icc a0 b0 ×ˢ Icc (0 : ℝ) 1 =
        ⋃ j : Fin k, Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) := by
      ext ⟨u, t⟩; simp only [mem_prod, mem_iUnion, mem_Icc]
      constructor
      · rintro ⟨hu, ht0, ht1⟩
        let idx : Fin k := ⟨min (Nat.floor ((k : ℝ) * t)) (k - 1), by omega⟩
        refine ⟨idx, hu, ?_, ?_⟩
        · rw [div_le_iff₀ hkpos]
          have hle1 : (idx.1 : ℝ) ≤ (Nat.floor ((k : ℝ) * t) : ℝ) := by exact_mod_cast min_le_left _ _
          have hle2 : (Nat.floor ((k : ℝ) * t) : ℝ) ≤ (k : ℝ) * t := Nat.floor_le (mul_nonneg hkpos.le ht0)
          linarith
        · rw [le_div_iff₀ hkpos]
          by_cases hlt : Nat.floor ((k : ℝ) * t) < k - 1
          · have hidx_eq : idx.1 = Nat.floor ((k : ℝ) * t) := min_eq_left hlt.le
            rw [hidx_eq]
            have := Nat.lt_floor_add_one ((k : ℝ) * t); linarith
          · have hidx_eq : idx.1 = k - 1 := min_eq_right (by omega)
            have : ((idx.1 : ℝ) + 1) = (k : ℝ) := by rw [hidx_eq]; exact_mod_cast Nat.sub_add_cancel hkpos_nat
            rw [this]; nlinarith
      · rintro ⟨j, hu, ht1, ht2⟩
        refine ⟨hu, le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) ht1,
          ht2.trans ((div_le_one hkpos).mpr (by exact_mod_cast j.isLt))⟩
    rw [hcov]
    -- ContinuousOn on finite union of closed sets:
    have hfin : ∀ (Sfin : Finset (Fin k)),
        ContinuousOn Ψ_raw (⋃ j ∈ Sfin, Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) := by
      intro Sfin
      induction Sfin using Finset.induction_on with
      | empty => simp
      | @insert j S' hj ih =>
        rw [Finset.set_biUnion_insert]
        have hc1 : ContinuousOn Ψ_raw (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) :=
          (hΨ_piece_cont j).congr (fun p hp => hΨ_raw_eq_piece j p.1 hp.1 p.2 hp.2)
        have hcl1 : IsClosed (Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) :=
          isClosed_Icc.prod isClosed_Icc
        have hcl2 : IsClosed (⋃ i ∈ S', Icc a0 b0 ×ˢ Icc ((i : ℝ) / k) (((i : ℕ) + 1 : ℝ) / k)) :=
          isClosed_biUnion_finset fun i _ => isClosed_Icc.prod isClosed_Icc
        exact hc1.union_of_isClosed ih hcl1 hcl2
    have huniv : (⋃ j : Fin k, Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k)) =
        ⋃ j ∈ (Finset.univ : Finset (Fin k)), Icc a0 b0 ×ˢ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) := by
      ext p; simp
    rw [huniv]; exact hfin Finset.univ
  have hΨ_raw_per : ∀ u ∈ Icc a0 b0, Ψ_raw (u, 1) = Ψ_raw (u, 0) := by
    intro u hu
    let jLast : Fin k := ⟨k - 1, by omega⟩
    let jZero : Fin k := ⟨0, hkpos_nat⟩
    have h1_mem : (1 : ℝ) ∈ Icc ((jLast : ℝ) / k) (((jLast : ℕ) + 1 : ℝ) / k) := by
      have heq : (((jLast : ℕ) + 1 : ℝ) / k) = 1 := by
        have : ((jLast : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkpos_nat
        rw [this, div_self hkpos.ne']
      rw [heq]; exact ⟨(div_le_one hkpos).mpr (by exact_mod_cast jLast.isLt.le), le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Icc ((jZero : ℝ) / k) (((jZero : ℕ) + 1 : ℝ) / k) := by
      simp [jZero]
    rw [hΨ_raw_eq_piece jLast u hu 1 h1_mem, hΨ_raw_eq_piece jZero u hu 0 h0_mem]
    have hv1 : vPiece jLast u 1 = cc.vp jLast := by
      dsimp [vPiece, jLast]
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkpos_nat
      have : (k : ℝ) * 1 - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
      rw [this]; ring
    have hv0 : vPiece jZero u 0 = w_minus jZero u := by dsimp [vPiece, jZero]; ring
    have hjNext_last : jNext jLast = jZero := by
      apply Fin.ext; dsimp [jNext, jLast, jZero]
      have : k - 1 + 1 = k := Nat.sub_add_cancel hkpos_nat
      rw [this, Nat.mod_self]
    dsimp only [Ψ_piece]; rw [hv1, hv0, ← hjNext_last]
    exact (hseam_u u hu jLast).symm
  obtain ⟨Ψ, hΨ_cont, hΨ_eq⟩ := descend_S1_of_periodic hΨ_raw_cont hΨ_raw_per
  -- 7. Uniform seam window ε_s > 0 so near every seam, Ψ lies in B (jNext j) with first coord α (jNext j) u
  --    and strictly increasing second coord!
  have hε_ex : ∃ ε_s : ℝ, 0 < ε_s ∧ ε_s < 1 / (4 * (k : ℝ)) ∧
      ∀ j : Fin k, (k : ℝ) * ε_s * (cc.vp j - (cc.B j).c) < cc.vp j - (S j).c := by
    have hpos_j : ∀ j : Fin k, 0 < (cc.vp j - (S j).c) / ((k : ℝ) * (cc.vp j - (cc.B j).c)) := by
      intro j
      have hpt_S := (S j).e.map_source (hS_spec j).1
      rw [(S j).htarget, (hS_spec j).2.2.2.1, (cc.B j).e.right_inv (hp_tgt j)] at hpt_S
      exact div_pos (sub_pos.mpr hpt_S.2.1) (mul_pos hkpos (sub_pos.mpr (cc.hvp j).1))
    let Ffin : Finset (Fin k) := Finset.univ
    have hFne : Ffin.Nonempty := ⟨⟨0, hkpos_nat⟩, Finset.mem_univ _⟩
    let m0 := min (1 / (4 * (k : ℝ))) (Ffin.inf' hFne (fun j => (cc.vp j - (S j).c) / ((k : ℝ) * (cc.vp j - (cc.B j).c))))
    have hm0_pos : 0 < m0 := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ => hpos_j j)
    refine ⟨m0 / 2, by linarith, lt_of_lt_of_le (half_lt_self hm0_pos) (min_le_left _ _), fun j => ?_⟩
    have hle : m0 ≤ (cc.vp j - (S j).c) / ((k : ℝ) * (cc.vp j - (cc.B j).c)) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
    have hden : 0 < (k : ℝ) * (cc.vp j - (cc.B j).c) := mul_pos hkpos (sub_pos.mpr (cc.hvp j).1)
    have hlt : m0 / 2 < (cc.vp j - (S j).c) / ((k : ℝ) * (cc.vp j - (cc.B j).c)) := by linarith
    have := (lt_div_iff₀ hden).mp hlt
    have hmul : (k : ℝ) * (m0 / 2) * (cc.vp j - (cc.B j).c) = (m0 / 2) * ((k : ℝ) * (cc.vp j - (cc.B j).c)) := by ring
    linarith
  obtain ⟨ε_s, hε_pos, hε_lt, hε_bound⟩ := hε_ex
  -- Helper: coordinates of Ψ(u, (t : S1)) in B j on the seam window (j/k - ε_s, j/k + ε_s)!
  have hseam_chart : ∀ (j : Fin k) (u : ℝ) (hu : u ∈ Icc a0 b0),
      let t0 := (j : ℝ) / k
      (∀ t ∈ Icc (t0 - ε_s) (t0 + ε_s),
        Ψ (u, (t : S1)) ∈ (cc.B j).e.source ∧ ((cc.B j).e (Ψ (u, (t : S1)))).1 0 = α j.1 u) ∧
      StrictMonoOn (fun t : ℝ => ((cc.B j).e (Ψ (u, (t : S1)))).1 1) (Icc (t0 - ε_s) (t0 + ε_s)) := by
    intro j u hu
    set t0 := (j : ℝ) / k
    let jp := jPrev j
    have hjn_jp : jNext jp = j := hjNext_prev j
    have hS_vp : cc.vp jp ∈ Ioo (S jp).c (S jp).d := by
      have hpt_S := (S jp).e.map_source (hS_spec jp).1
      rw [(S jp).htarget, (hS_spec jp).2.2.2.1, (cc.B jp).e.right_inv (hp_tgt jp)] at hpt_S
      exact hpt_S.2
    -- Map t ∈ [t0 - ε_s, t0] to t' ∈ [(jp+1)/k - ε_s, (jp+1)/k] (same mod 1)!
    let t_shift (t : ℝ) : ℝ := if j.1 = 0 then t + 1 else t
    have hts_S1 : ∀ t : ℝ, ((t_shift t : ℝ) : S1) = (t : S1) := fun t => by
      by_cases h0 : j.1 = 0
      · simp only [t_shift, if_pos h0]; rw [addCircle_coe_eq_iff]; exact ⟨1, by ring⟩
      · simp only [t_shift, if_neg h0]
    have hts_eq_jp : t_shift t0 = ((jp : ℕ) + 1 : ℝ) / k := by
      by_cases h0 : j.1 = 0
      · have hj0R : (j : ℝ) = 0 := by exact_mod_cast h0
        simp only [t_shift, if_pos h0, t0, hj0R, zero_div, zero_add]
        have hjp : jp.1 = k - 1 := by
          dsimp [jp, jPrev]; rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hjp]; have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hkpos_nat
        rw [this, div_self hkpos.ne']
      · simp only [t_shift, if_neg h0, t0]
        have hjp : jp.1 + 1 = j.1 := by
          dsimp [jp, jPrev]
          have : j.1 + k - 1 = k + (j.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        congr 1; exact_mod_cast hjp.symm
    have hleft_in_S : ∀ t ∈ Icc (t0 - ε_s) t0,
        t_shift t ∈ Icc ((jp : ℝ) / k) (((jp : ℕ) + 1 : ℝ) / k) ∧
        vPiece jp u (t_shift t) ∈ Ioo (S jp).c (S jp).d ∧
        vPiece jp u (t_shift t) ≤ cc.vp jp ∧
        Ψ (u, (t : S1)) = Ψ_piece jp u (t_shift t) ∧
        Ψ (u, (t : S1)) ∈ (S jp).e.source := by
      intro t ht
      have hts_le : t_shift t ≤ ((jp : ℕ) + 1 : ℝ) / k := by
        rw [← hts_eq_jp]; by_cases h0 : j.1 = 0 <;> simp only [t_shift, h0, ↓reduceIte] <;> linarith [ht.2]
      have hts_ge_eps : ((jp : ℕ) + 1 : ℝ) / k - ε_s ≤ t_shift t := by
        rw [← hts_eq_jp]; by_cases h0 : j.1 = 0 <;> simp only [t_shift, h0, ↓reduceIte] <;> linarith [ht.1]
      have hts_ge : (jp : ℝ) / k ≤ t_shift t := by
        have h1 : ((jp : ℕ) + 1 : ℝ) / k - (jp : ℝ) / k = 1 / k := by ring
        have h2 : ε_s < 1 / k := lt_trans hε_lt (by
          rw [div_lt_div_iff₀ (by positivity) hkpos]; linarith)
        linarith
      have hts_I01 : t_shift t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hts_ge,
          hts_le.trans ((div_le_one hkpos).mpr (by exact_mod_cast jp.isLt))⟩
      have hΨ_eq_p : Ψ (u, (t : S1)) = Ψ_piece jp u (t_shift t) := by
        rw [← hts_S1 t, hΨ_eq u hu (t_shift t) hts_I01, hΨ_raw_eq_piece jp u hu (t_shift t) ⟨hts_ge, hts_le⟩]
      have hv_in := hvPiece_in u hu jp (t_shift t) ⟨hts_ge, hts_le⟩
      have hv_gt_Sc : (S jp).c < vPiece jp u (t_shift t) := by
        have hs_diff : 1 - ((k : ℝ) * t_shift t - (jp : ℝ)) ≤ (k : ℝ) * ε_s := by
          have : (k : ℝ) * (((jp : ℕ) + 1 : ℝ) / k - t_shift t) ≤ (k : ℝ) * ε_s :=
            mul_le_mul_of_nonneg_left (by linarith) hkpos.le
          have hmul : (k : ℝ) * (((jp : ℕ) + 1 : ℝ) / k) = (jp : ℝ) + 1 := by
            rw [mul_div_cancel₀ _ hkpos.ne']
          linarith
        have hgap : cc.vp jp - w_minus jp u < cc.vp jp - (cc.B jp).c := by
          linarith [(hw_minus_in u hu jp).1.1]
        have hgap_pos : 0 < cc.vp jp - w_minus jp u := sub_pos.mpr (hw_minus_in u hu jp).2
        have hdiff_nonneg : 0 ≤ 1 - ((k : ℝ) * t_shift t - (jp : ℝ)) := by
          have : (k : ℝ) * t_shift t ≤ (jp : ℝ) + 1 := by
            have := (le_div_iff₀ hkpos).mp hts_le; linarith
          linarith
        have hmul_le : (1 - ((k : ℝ) * t_shift t - (jp : ℝ))) * (cc.vp jp - w_minus jp u) ≤
            (k : ℝ) * ε_s * (cc.vp jp - (cc.B jp).c) :=
          mul_le_mul hs_diff hgap.le hgap_pos.le (mul_nonneg hkpos.le hε_pos.le)
        have hv_eq : vPiece jp u (t_shift t) = cc.vp jp - (1 - ((k : ℝ) * t_shift t - (jp : ℝ))) * (cc.vp jp - w_minus jp u) := by
          dsimp [vPiece]; ring
        linarith [hε_bound jp]
      have hv_lt_Sd : vPiece jp u (t_shift t) < (S jp).d := lt_of_le_of_lt hv_in.1.2 hS_vp.2
      have hsym : (𝓡∂ 2).symm (mkE2 (α jp.1 u) (vPiece jp u (t_shift t))) =
          mkH2 (α jp.1 u) (vPiece jp u (t_shift t)) (hgood_I0 u hu jp).1 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u hu jp).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hpS : mkH2 (α jp.1 u) (vPiece jp u (t_shift t)) (hgood_I0 u hu jp).1 ∈ (S jp).e.target := by
        rw [(S jp).htarget]; exact ⟨(hgood_I0 u hu jp).2.1, hv_gt_Sc, hv_lt_Sd⟩
      have hsrcS : Ψ (u, (t : S1)) ∈ (S jp).e.source := by
        rw [hΨ_eq_p]; dsimp only [Ψ_piece]; rw [hsym, ← (hS_spec jp).2.2.2.2.1]; exact (S jp).e.map_target hpS
      exact ⟨⟨hts_ge, hts_le⟩, ⟨hv_gt_Sc, hv_lt_Sd⟩, hv_in.1.2, hΨ_eq_p, hsrcS⟩
    have hright_in_B : ∀ t ∈ Icc t0 (t0 + ε_s),
        t ∈ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) ∧
        Ψ (u, (t : S1)) = Ψ_piece j u t ∧
        Ψ (u, (t : S1)) ∈ (cc.B j).e.source ∧
        ((cc.B j).e (Ψ (u, (t : S1)))).1 0 = α j.1 u ∧
        ((cc.B j).e (Ψ (u, (t : S1)))).1 1 = vPiece j u t := by
      intro t ht
      have hle_next : t ≤ ((j : ℕ) + 1 : ℝ) / k := by
        have : ε_s < 1 / k := lt_trans hε_lt (by rw [div_lt_div_iff₀ (by positivity) hkpos]; linarith)
        have : ((j : ℕ) + 1 : ℝ) / k = t0 + 1 / k := by dsimp [t0]; ring
        linarith [ht.2]
      have ht_I01 : t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) ht.1,
          hle_next.trans ((div_le_one hkpos).mpr (by exact_mod_cast j.isLt))⟩
      have hΨ_eq_p : Ψ (u, (t : S1)) = Ψ_piece j u t := by
        rw [hΨ_eq u hu t ht_I01, hΨ_raw_eq_piece j u hu t ⟨ht.1, hle_next⟩]
      have hsym : (𝓡∂ 2).symm (mkE2 (α j.1 u) (vPiece j u t)) =
          mkH2 (α j.1 u) (vPiece j u t) (hgood_I0 u hu j).1 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u hu j).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hpB : mkH2 (α j.1 u) (vPiece j u t) (hgood_I0 u hu j).1 ∈ (cc.B j).e.target := by
        rw [(cc.B j).htarget]; exact ⟨(hgood_I0 u hu j).2.2.1, (hvPiece_in u hu j t ⟨ht.1, hle_next⟩).2⟩
      refine ⟨⟨ht.1, hle_next⟩, hΨ_eq_p, ?_, ?_, ?_⟩
      · rw [hΨ_eq_p]; dsimp only [Ψ_piece]; rw [hsym]; exact (cc.B j).e.map_target hpB
      · rw [hΨ_eq_p]; dsimp only [Ψ_piece]; rw [hsym, (cc.B j).e.right_inv hpB]; rfl
      · rw [hΨ_eq_p]; dsimp only [Ψ_piece]; rw [hsym, (cc.B j).e.right_inv hpB]; rfl
    have hleft_B : ∀ t ∈ Icc (t0 - ε_s) t0,
        Ψ (u, (t : S1)) ∈ (cc.B j).e.source ∧
        ((cc.B j).e (Ψ (u, (t : S1)))).1 0 = α j.1 u ∧
        ((cc.B j).e (Ψ (u, (t : S1)))).1 1 = (transMap (cc.B jp).e (cc.B j).e (mkE2 (α jp.1 u) (vPiece jp u (t_shift t)))) 1 := by
      intro t ht
      obtain ⟨htsI, hvS, hvle, hΨeq, hsrcS⟩ := hleft_in_S t ht
      have hsrcB : Ψ (u, (t : S1)) ∈ (cc.B j).e.source := by
        rw [← hjn_jp]; exact (hS_spec jp).2.2.1 hsrcS
      have hsym : ∀ v : ℝ, (𝓡∂ 2).symm (mkE2 (α jp.1 u) v) = mkH2 (α jp.1 u) v (hgood_I0 u hu jp).1 := fun v => by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u hu jp).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hconst := transMap_fst_const_on_plaque hLeaf (cc.B jp) (cc.B j) (hgood_I0 u hu jp).1 hvle
        (fun v hv => by
          have hvS' : v ∈ Ioo (S jp).c (S jp).d := ⟨lt_of_lt_of_le hvS.1 hv.1, lt_of_le_of_lt hv.2 hS_vp.2⟩
          have hpS : mkH2 (α jp.1 u) v (hgood_I0 u hu jp).1 ∈ (S jp).e.target := by
            rw [(S jp).htarget]; exact ⟨(hgood_I0 u hu jp).2.1, hvS'⟩
          have h1 := (hS_spec jp).2.1 ((S jp).e.map_target hpS)
          have h2 : (cc.B jp).e.symm (mkH2 (α jp.1 u) v (hgood_I0 u hu jp).1) ∈ (cc.B j).e.source := by
            rw [← hjn_jp, ← (hS_spec jp).2.2.2.2.1]; exact (hS_spec jp).2.2.1 ((S jp).e.map_target hpS)
          have hp1 : mkH2 (α jp.1 u) v (hgood_I0 u hu jp).1 ∈ (cc.B jp).e.target := by
            have := (cc.B jp).e.map_source h1; rwa [← (hS_spec jp).2.2.2.1, (S jp).e.right_inv hpS] at this
          exact ⟨hp1, h2⟩) (cc.vp jp) (right_mem_Icc.mpr hvle)
      have ht0_coord : (transMap (cc.B jp).e (cc.B j).e (mkE2 (α jp.1 u) (cc.vp jp))) 0 = α j.1 u := by
        have := hseam_u u hu jp
        rw [hjn_jp] at this
        have h1 : (cc.B j).e ((cc.B jp).e.symm ((𝓡∂ 2).symm (mkE2 (α jp.1 u) (cc.vp jp)))) =
            mkH2 (α j.1 u) (w_minus j u) (hgood_I0 u hu j).1 := by
          rw [← this]
          have hsymj : (𝓡∂ 2).symm (mkE2 (α j.1 u) (w_minus j u)) = mkH2 (α j.1 u) (w_minus j u) (hgood_I0 u hu j).1 := by
            ext i; fin_cases i
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u hu j).1, mkH2]
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
          rw [hsymj, (cc.B j).e.right_inv (by rw [(cc.B j).htarget]; exact ⟨(hgood_I0 u hu j).2.2.1, (hw_minus_in u hu j).1.1, lt_trans (hw_minus_in u hu j).2 (cc.hvp j).2⟩)]
        exact congrArg (fun p : H2 => p.1 0) h1
      refine ⟨hsrcB, ?_, ?_⟩
      · rw [hΨeq]; change (transMap (cc.B jp).e (cc.B j).e (mkE2 (α jp.1 u) (vPiece jp u (t_shift t)))) 0 = α j.1 u
        linarith
      · rw [hΨeq]; rfl
    refine ⟨fun t ht => ?_, fun t1 ht1 t2 ht2 h12 => ?_⟩
    · rcases le_total t t0 with hle | hge
      · exact ⟨(hleft_B t ⟨ht.1, hle⟩).1, (hleft_B t ⟨ht.1, hle⟩).2.1⟩
      · exact ⟨(hright_in_B t ⟨hge, ht.2⟩).2.2.1, (hright_in_B t ⟨hge, ht.2⟩).2.2.2.1⟩
    · -- Strict monotonicity across t0: left ≤ t0 < right, left < left, right < right!
      have ht0_val : ((cc.B j).e (Ψ (u, (t0 : S1)))).1 1 = w_minus j u := by
        rw [(hright_in_B t0 ⟨le_rfl, by linarith⟩).2.2.2.2]
        dsimp [vPiece, t0]; rw [mul_div_cancel₀ _ hkpos.ne']; ring
      have hleft_lt : ∀ s1 ∈ Icc (t0 - ε_s) t0, ∀ s2 ∈ Icc (t0 - ε_s) t0, s1 < s2 →
          ((cc.B j).e (Ψ (u, (s1 : S1)))).1 1 < ((cc.B j).e (Ψ (u, (s2 : S1)))).1 1 := by
        intro s1 hs1 s2 hs2 hs12
        rw [(hleft_B s1 hs1).2.2, (hleft_B s2 hs2).2.2]
        have hts12 : t_shift s1 < t_shift s2 := by
          by_cases h0 : j.1 = 0 <;> simp only [t_shift, h0, ↓reduceIte] <;> linarith
        have hv12 : vPiece jp u (t_shift s1) < vPiece jp u (t_shift s2) := by
          dsimp [vPiece]
          have hwlt := (hw_minus_in u hu jp).2
          have hks : (k : ℝ) * t_shift s1 < (k : ℝ) * t_shift s2 := mul_lt_mul_of_pos_left hts12 hkpos
          nlinarith
        have hm := (hS_mono jp).1 (α jp.1 u) (hgood_I0 u hu jp).1 (hgood_I0 u hu jp).2.1
        rw [hjn_jp] at hm
        exact hm (hleft_in_S s1 hs1).2.1 (hleft_in_S s2 hs2).2.1 hv12
      have hright_lt : ∀ s1 ∈ Icc t0 (t0 + ε_s), ∀ s2 ∈ Icc t0 (t0 + ε_s), s1 < s2 →
          ((cc.B j).e (Ψ (u, (s1 : S1)))).1 1 < ((cc.B j).e (Ψ (u, (s2 : S1)))).1 1 := by
        intro s1 hs1 s2 hs2 hs12
        rw [(hright_in_B s1 hs1).2.2.2.2, (hright_in_B s2 hs2).2.2.2.2]
        dsimp [vPiece]
        have hwlt := (hw_minus_in u hu j).2
        have hks : (k : ℝ) * s1 < (k : ℝ) * s2 := mul_lt_mul_of_pos_left hs12 hkpos
        nlinarith
      rcases le_total t2 t0 with h2le | h2ge
      · exact hleft_lt t1 ⟨ht1.1, h12.le.trans h2le⟩ t2 ⟨ht2.1, h2le⟩ h12
      · rcases le_total t0 t1 with h1ge | h1le
        · exact hright_lt t1 ⟨h1ge, ht1.2⟩ t2 ⟨h1ge.trans h12.le, ht2.2⟩ h12
        · rcases eq_or_lt_of_le h1le with rfl | h1lt
          · exact hright_lt t0 ⟨le_rfl, by linarith [hε_pos]⟩ t2 ⟨h2ge, ht2.2⟩ h12
          · rcases eq_or_lt_of_le h2ge with rfl | h2gt
            · exact hleft_lt t1 ⟨ht1.1, h1lt.le⟩ t0 ⟨by linarith [hε_pos], le_rfl⟩ h1lt
            · exact lt_trans (hleft_lt t1 ⟨ht1.1, h1lt.le⟩ t0 ⟨by linarith [hε_pos], le_rfl⟩ h1lt)
                (hright_lt t0 ⟨le_rfl, by linarith [hε_pos]⟩ t2 ⟨h2gt.le, ht2.2⟩ h2gt)
  -- 8. Local injectivity of Ψ around EVERY θ ∈ S1 on Icc a0 b0 ×ˢ V_θ!
  have hlocal_inj : ∀ θ : S1, ∃ V : Set S1, IsOpen V ∧ θ ∈ V ∧ InjOn Ψ (Icc a0 b0 ×ˢ V) := by
    intro θ
    obtain ⟨t_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let t := t_raw - (Int.floor t_raw : ℝ)
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t_raw), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t_raw)⟩
    have ht_S1 : (t : S1) = (t_raw : S1) := by
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t_raw, ?_⟩
      change (t_raw - (Int.floor t_raw : ℝ)) - t_raw = ((-Int.floor t_raw : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    rw [← ht_S1]
    let idx : Fin k := ⟨min (Nat.floor ((k : ℝ) * t)) (k - 1), by omega⟩
    have hidx_fl : idx.1 = Nat.floor ((k : ℝ) * t) := by
      dsimp [idx]; apply min_eq_left
      have hkt : (k : ℝ) * t < (k : ℝ) := by nlinarith [ht_Ico.2]
      have hfl_lt : Nat.floor ((k : ℝ) * t) < k := (Nat.floor_lt (mul_nonneg hkpos.le ht_Ico.1)).mpr hkt
      omega
    have ht_lo : (idx : ℝ) / k ≤ t := by
      rw [div_le_iff₀ hkpos, hidx_fl]; exact (Nat.floor_le (mul_nonneg hkpos.le ht_Ico.1)).trans_eq (mul_comm _ _)
    have ht_hi : t < ((idx : ℕ) + 1 : ℝ) / k := by
      have h1 := Nat.lt_floor_add_one ((k : ℝ) * t)
      rw [lt_div_iff₀ hkpos, hidx_fl, mul_comm]; exact h1
    by_cases hseam : t = (idx : ℝ) / k
    · -- Seam neighborhood V = ((· : ℝ → S1) '' Ioo (t - ε_s) (t + ε_s))!
      rw [hseam]
      let V : Set S1 := (fun s : ℝ => (s : S1)) '' Ioo ((idx : ℝ) / k - ε_s) ((idx : ℝ) / k + ε_s)
      have hV_inj : InjOn (fun s : ℝ => (s : S1)) (Ioo ((idx : ℝ) / k - ε_s) ((idx : ℝ) / k + ε_s)) := by
        intro s1 hs1 s2 hs2 hEq
        rw [addCircle_coe_eq_iff] at hEq
        rcases hEq with ⟨m, hm⟩
        have hlt : |(m : ℝ)| < 1 := by
          have : (m : ℝ) = s1 - s2 := by linarith
          rw [this, abs_lt]
          have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h2eps : 2 * ε_s < 1 := by
            have : (1 : ℝ) / (4 * (k : ℝ)) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
            linarith [hε_lt]
          constructor <;> linarith [hs1.1, hs1.2, hs2.1, hs2.2]
        have hm0 : m = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          linarith
        subst hm0; simp only [Int.cast_zero] at hm; linarith
      refine ⟨V, isOpen_image_Ioo_S1 continuous_quot_mk.continuousOn hV_inj,
        ⟨(idx : ℝ) / k, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rintro ⟨u1, θ1⟩ ⟨hu1, ⟨s1, hs1, rfl⟩⟩ ⟨u2, θ2⟩ ⟨hu2, ⟨s2, hs2, rfl⟩⟩ hEq
      have hc1 := (hseam_chart idx u1 hu1).1 s1 (Ioo_subset_Icc_self hs1)
      have hc2 := (hseam_chart idx u2 hu2).1 s2 (Ioo_subset_Icc_self hs2)
      have hαeq : α idx.1 u1 = α idx.1 u2 := by
        rw [← hc1.2, ← hc2.2, hEq]
      have hu_eq : u1 = u2 := (hα_props idx.1 idx.isLt.le).2.1.injOn hu1 hu2 hαeq
      subst hu_eq
      have hv_eq : ((cc.B idx).e (Ψ (u1, (s1 : S1)))).1 1 = ((cc.B idx).e (Ψ (u1, (s2 : S1)))).1 1 :=
        congrArg (fun x => ((cc.B idx).e x).1 1) hEq
      have hs_eq : s1 = s2 := (hseam_chart idx u1 hu1).2.injOn (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self hs2) hv_eq
      rw [hs_eq]
    · -- Piece interior V = ((· : ℝ → S1) '' Ioo (idx/k) ((idx+1)/k))!
      have ht_gt : (idx : ℝ) / k < t := lt_of_le_of_ne ht_lo (Ne.symm hseam)
      let V : Set S1 := (fun s : ℝ => (s : S1)) '' Ioo ((idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k)
      have hV_inj : InjOn (fun s : ℝ => (s : S1)) (Ioo ((idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k)) := by
        intro s1 hs1 s2 hs2 hEq
        rw [addCircle_coe_eq_iff] at hEq
        rcases hEq with ⟨m, hm⟩
        have hlt : |(m : ℝ)| < 1 := by
          have : (m : ℝ) = s1 - s2 := by linarith
          rw [this, abs_lt]
          have hlen : ((idx : ℕ) + 1 : ℝ) / k - (idx : ℝ) / k = 1 / k := by ring
          have h1k : 1 / (k : ℝ) < 1 := (div_lt_one hkpos).mpr (by exact_mod_cast (by omega : 1 < k))
          constructor <;> linarith [hs1.1, hs1.2, hs2.1, hs2.2]
        have hm0 : m = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          linarith
        subst hm0; simp only [Int.cast_zero] at hm; linarith
      refine ⟨V, isOpen_image_Ioo_S1 continuous_quot_mk.continuousOn hV_inj, ⟨t, ⟨ht_gt, ht_hi⟩, rfl⟩, ?_⟩
      rintro ⟨u1, θ1⟩ ⟨hu1, ⟨s1, hs1, rfl⟩⟩ ⟨u2, θ2⟩ ⟨hu2, ⟨s2, hs2, rfl⟩⟩ hEq
      have hs1_I01 : s1 ∈ Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hs1.1.le,
        hs1.2.le.trans ((div_le_one hkpos).mpr (by exact_mod_cast idx.isLt))⟩
      have hs2_I01 : s2 ∈ Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hs2.1.le,
        hs2.2.le.trans ((div_le_one hkpos).mpr (by exact_mod_cast idx.isLt))⟩
      rw [hΨ_eq u1 hu1 s1 hs1_I01, hΨ_raw_eq_piece idx u1 hu1 s1 (Ioo_subset_Icc_self hs1),
        hΨ_eq u2 hu2 s2 hs2_I01, hΨ_raw_eq_piece idx u2 hu2 s2 (Ioo_subset_Icc_self hs2)] at hEq
      have hsym1 : (𝓡∂ 2).symm (mkE2 (α idx.1 u1) (vPiece idx u1 s1)) =
          mkH2 (α idx.1 u1) (vPiece idx u1 s1) (hgood_I0 u1 hu1 idx).1 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u1 hu1 idx).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      have hsym2 : (𝓡∂ 2).symm (mkE2 (α idx.1 u2) (vPiece idx u2 s2)) =
          mkH2 (α idx.1 u2) (vPiece idx u2 s2) (hgood_I0 u2 hu2 idx).1 := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u2 hu2 idx).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      dsimp only [Ψ_piece] at hEq
      rw [hsym1, hsym2] at hEq
      have hp1 : mkH2 (α idx.1 u1) (vPiece idx u1 s1) (hgood_I0 u1 hu1 idx).1 ∈ (cc.B idx).e.target := by
        rw [(cc.B idx).htarget]; exact ⟨(hgood_I0 u1 hu1 idx).2.2.1, (hvPiece_in u1 hu1 idx s1 (Ioo_subset_Icc_self hs1)).2⟩
      have hp2 : mkH2 (α idx.1 u2) (vPiece idx u2 s2) (hgood_I0 u2 hu2 idx).1 ∈ (cc.B idx).e.target := by
        rw [(cc.B idx).htarget]; exact ⟨(hgood_I0 u2 hu2 idx).2.2.1, (hvPiece_in u2 hu2 idx s2 (Ioo_subset_Icc_self hs2)).2⟩
      have hH2 := (cc.B idx).e.symm.injOn hp1 hp2 hEq
      have hαeq : α idx.1 u1 = α idx.1 u2 := congrArg (fun p : H2 => p.1 0) hH2
      have hu_eq : u1 = u2 := (hα_props idx.1 idx.isLt.le).2.1.injOn hu1 hu2 hαeq
      subst hu_eq
      have hv_eq : vPiece idx u1 s1 = vPiece idx u1 s2 := congrArg (fun p : H2 => p.1 1) hH2
      have hs_eq : s1 = s2 := by
        dsimp [vPiece] at hv_eq
        have hwlt := (hw_minus_in u1 hu1 idx).2
        have : ((k : ℝ) * (s1 - s2)) * (cc.vp idx - w_minus idx u1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · rcases mul_eq_zero.mp h1 with hk0 | hs0
          · exact absurd hk0 hkpos.ne'
          · linarith
        · linarith
      rw [hs_eq]
  -- 9. Central leaf injectivity: θ ↦ Ψ (u0 0, θ) is injective on S1!
  have hcentral_inj : Function.Injective (fun θ : S1 => Ψ (cc.u0 ⟨0, hkpos_nat⟩, θ)) := by
    intro θ1 θ2 hEq
    obtain ⟨t1_r, rfl⟩ := QuotientAddGroup.mk_surjective θ1
    obtain ⟨t2_r, rfl⟩ := QuotientAddGroup.mk_surjective θ2
    let t1 := t1_r - (Int.floor t1_r : ℝ)
    let t2 := t2_r - (Int.floor t2_r : ℝ)
    have ht1 : t1 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t1_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t1_r)⟩
    have ht2 : t2 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t2_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t2_r)⟩
    have ht1_S1 : (t1 : S1) = (t1_r : S1) := by
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t1_r, ?_⟩
      change (t1_r - (Int.floor t1_r : ℝ)) - t1_r = ((-Int.floor t1_r : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    have ht2_S1 : (t2 : S1) = (t2_r : S1) := by
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t2_r, ?_⟩
      change (t2_r - (Int.floor t2_r : ℝ)) - t2_r = ((-Int.floor t2_r : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    rw [← ht1_S1, ← ht2_S1] at hEq ⊢
    -- Compute cc.φ of Ψ (u0 0, t_i): on piece j_i, vPiece j_i (u0 0) t_i ∈ [vm j_i, vp j_i), so cc.ℓ j_i gives [j_i/k, (j_i+1)/k)!
    have hφ_of : ∀ t ∈ Ico (0 : ℝ) 1, ∃ (j : Fin k) (s : ℝ),
        t ∈ Ico ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) ∧
        s ∈ Ico ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) ∧
        (∃ hr : r x0 (Ψ (cc.u0 ⟨0, hkpos_nat⟩, (t : S1))),
          cc.φ ⟨Ψ (cc.u0 ⟨0, hkpos_nat⟩, (t : S1)), hr⟩ = (s : S1)) ∧
        s = cc.ℓ j (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) := by
      intro t ht
      let j : Fin k := ⟨min (Nat.floor ((k : ℝ) * t)) (k - 1), by omega⟩
      have hj_fl : j.1 = Nat.floor ((k : ℝ) * t) := by
        dsimp [j]; apply min_eq_left
        have : Nat.floor ((k : ℝ) * t) < k := (Nat.floor_lt (mul_nonneg hkpos.le ht.1)).mpr (by nlinarith [ht.2])
        omega
      have ht_lo : (j : ℝ) / k ≤ t := by
        rw [div_le_iff₀ hkpos, hj_fl]; exact (Nat.floor_le (mul_nonneg hkpos.le ht.1)).trans_eq (mul_comm _ _)
      have ht_hi : t < ((j : ℕ) + 1 : ℝ) / k := by
        have h1 := Nat.lt_floor_add_one ((k : ℝ) * t)
        rw [lt_div_iff₀ hkpos, hj_fl, mul_comm]; exact h1
      have hαj : α j.1 (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 j := by
        rw [hα_u0]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
      have hwj : w_minus j (cc.u0 ⟨0, hkpos_nat⟩) = cc.vm j := by
        dsimp [w_minus]
        have hαp : α (jPrev j).1 (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 (jPrev j) := by
          rw [hα_u0]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (jPrev j).isLt
        rw [hαp, hω_u0, hjNext_prev]
      have hv_in := hvPiece_in (cc.u0 ⟨0, hkpos_nat⟩) hu0_in_I0 j t ⟨ht_lo, ht_hi.le⟩
      have hv_lt_vp : vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t < cc.vp j := by
        dsimp [vPiece]; rw [hwj]
        have hs1 : (k : ℝ) * t - (j : ℝ) < 1 := by
          have := (lt_div_iff₀ hkpos).mp ht_hi; linarith
        nlinarith [cc.hvmp j]
      have hℓ_lo : (j : ℝ) / k ≤ cc.ℓ j (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) := by
        rw [← cc.hℓ_vm j]
        have hv_ge : cc.vm j ≤ vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t := by rw [← hwj]; exact hv_in.1.1
        rcases eq_or_lt_of_le hv_ge with heq | hgt
        · rw [heq]
        · exact (cc.hℓm j (cc.hvm j) hv_in.2 hgt).le
      have hℓ_hi : cc.ℓ j (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) < ((j : ℕ) + 1 : ℝ) / k := by
        rw [← cc.hℓ_vp j]; exact cc.hℓm j hv_in.2 (cc.hvp j) hv_lt_vp
      obtain ⟨hr, hcoe⟩ := cc.hℓ_coe j (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) hv_in.2
      have hΨ_pt : Ψ (cc.u0 ⟨0, hkpos_nat⟩, (t : S1)) =
          (cc.B j).e.symm (mkH2 (cc.u0 j) (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) (cc.hu0_nonneg j)) := by
        rw [hΨ_eq _ hu0_in_I0 t ⟨ht.1, ht.2.le⟩, hΨ_raw_eq_piece j _ hu0_in_I0 t ⟨ht_lo, ht_hi.le⟩]
        dsimp only [Ψ_piece]; rw [hαj]
        have hsym : (𝓡∂ 2).symm (mkE2 (cc.u0 j) (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t)) =
            mkH2 (cc.u0 j) (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t) (cc.hu0_nonneg j) := by
          ext i; fin_cases i
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (cc.hu0_nonneg j), mkH2]
          · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
        rw [hsym]
      refine ⟨j, cc.ℓ j (vPiece j (cc.u0 ⟨0, hkpos_nat⟩) t), ⟨ht_lo, ht_hi⟩, ⟨hℓ_lo, hℓ_hi⟩,
        ⟨by rw [hΨ_pt]; exact hr, by simp only [hΨ_pt]; exact hcoe.symm⟩, rfl⟩
    obtain ⟨j1, s1, ht1j, hs1j, ⟨hr1, hφ1⟩, hs1_eq⟩ := hφ_of t1 ht1
    obtain ⟨j2, s2, ht2j, hs2j, ⟨hr2, hφ2⟩, hs2_eq⟩ := hφ_of t2 ht2
    have hs1_Ico : s1 ∈ Ico (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hs1j.1,
      lt_of_lt_of_le hs1j.2 ((div_le_one hkpos).mpr (by exact_mod_cast j1.isLt))⟩
    have hs2_Ico : s2 ∈ Ico (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hs2j.1,
      lt_of_lt_of_le hs2j.2 ((div_le_one hkpos).mpr (by exact_mod_cast j2.isLt))⟩
    have hS1_eq : (s1 : S1) = (s2 : S1) := by
      rw [← hφ1, ← hφ2]; congr 1; exact Subtype.ext hEq
    rw [addCircle_coe_eq_iff] at hS1_eq
    rcases hS1_eq with ⟨m, hm⟩
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |(s1 - s2)| < 1 := abs_lt.mpr ⟨by linarith [hs1_Ico.1, hs2_Ico.2], by linarith [hs1_Ico.2, hs2_Ico.1]⟩
      rw [hm] at h2; linarith
    subst hm0; simp at hm
    have hs_eq : s1 = s2 := by linarith
    have hj_eq : j1 = j2 := by
      apply Fin.ext
      have h1 : (j1 : ℝ) < (j2 : ℝ) + 1 := by
        have := (div_lt_div_iff_of_pos_right hkpos).mp (lt_of_le_of_lt hs1j.1 (hs_eq ▸ hs2j.2)); linarith
      have h2 : (j2 : ℝ) < (j1 : ℝ) + 1 := by
        have := (div_lt_div_iff_of_pos_right hkpos).mp (lt_of_le_of_lt hs2j.1 (hs_eq ▸ hs1j.2)); linarith
      have h1n : j1.1 < j2.1 + 1 := by exact_mod_cast h1
      have h2n : j2.1 < j1.1 + 1 := by exact_mod_cast h2
      omega
    subst hj_eq
    have hv_eq : vPiece j1 (cc.u0 ⟨0, hkpos_nat⟩) t1 = vPiece j1 (cc.u0 ⟨0, hkpos_nat⟩) t2 :=
      cc.hℓm j1 |>.injOn (hvPiece_in _ hu0_in_I0 j1 t1 ⟨ht1j.1, ht1j.2.le⟩).2
        (hvPiece_in _ hu0_in_I0 j1 t2 ⟨ht2j.1, ht2j.2.le⟩).2 (hs1_eq.symm.trans (hs_eq.trans hs2_eq))
    have ht_eq : t1 = t2 := by
      dsimp [vPiece] at hv_eq
      have hwlt := (hw_minus_in _ hu0_in_I0 j1).2
      have : ((k : ℝ) * (t1 - t2)) * (cc.vp j1 - w_minus j1 (cc.u0 ⟨0, hkpos_nat⟩)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · rcases mul_eq_zero.mp h1 with hk0 | ht0
        · exact absurd hk0 hkpos.ne'
        · linarith
      · linarith
    rw [ht_eq]
  -- 10. Global injectivity on a shrunk interval Icc a1 b1 via compactness contradiction!
  have hglob_inj : ∃ δ1 ∈ Ioc (0 : ℝ) δ0,
      let a1 := if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ1
      let b1 := cc.u0 ⟨0, hkpos_nat⟩ + δ1
      InjOn Ψ (Icc a1 b1 ×ˢ univ) := by
    by_contra hno; push Not at hno
    have hex_n : ∀ n : ℕ, ∃ p1 p2 : ℝ × S1,
        p1.1 ∈ Icc (if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0 / (n + 1)) (cc.u0 ⟨0, hkpos_nat⟩ + δ0 / (n + 1)) ∧
        p2.1 ∈ Icc (if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0 / (n + 1)) (cc.u0 ⟨0, hkpos_nat⟩ + δ0 / (n + 1)) ∧
        Ψ p1 = Ψ p2 ∧ p1 ≠ p2 := by
      intro n
      have hδn : δ0 / (n + 1 : ℝ) ∈ Ioc (0 : ℝ) δ0 :=
        ⟨div_pos hδ0pos (by positivity), div_le_self hδ0pos.le (by linarith)⟩
      have hnot := hno (δ0 / (n + 1 : ℝ)) hδn
      dsimp only at hnot
      unfold InjOn at hnot; push Not at hnot
      rcases hnot with ⟨p1, hp1, p2, hp2, hEq, hne⟩
      exact ⟨p1, p2, hp1.1, hp2.1, hEq, hne⟩
    let p1 (n : ℕ) : ℝ × S1 := Classical.choose (hex_n n)
    let p2 (n : ℕ) : ℝ × S1 := Classical.choose (Classical.choose_spec (hex_n n))
    have hp_spec (n : ℕ) := Classical.choose_spec (Classical.choose_spec (hex_n n))
    have hsub_I0 : ∀ n, (p1 n).1 ∈ Icc a0 b0 ∧ (p2 n).1 ∈ Icc a0 b0 := fun n => by
      have hle : δ0 / (n + 1 : ℝ) ≤ δ0 := div_le_self hδ0pos.le (by linarith)
      have h1 : (p1 n).1 ∈ Icc (if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0 / (n + 1)) (cc.u0 ⟨0, hkpos_nat⟩ + δ0 / (n + 1)) := (hp_spec n).1
      have h2 : (p2 n).1 ∈ Icc (if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0 / (n + 1)) (cc.u0 ⟨0, hkpos_nat⟩ + δ0 / (n + 1)) := (hp_spec n).2.1
      by_cases hb : IsBdyPt A r x0
      · rw [if_pos hb] at h1 h2; simp only [a0, b0, if_pos hb]
        exact ⟨⟨h1.1, h1.2.trans (by linarith)⟩, ⟨h2.1, h2.2.trans (by linarith)⟩⟩
      · rw [if_neg hb] at h1 h2; simp only [a0, b0, if_neg hb]
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    -- Extract convergent subsequence of (p1 n).2, (p2 n).2 in compact S1 × S1!
    have hcomp_S1 : IsCompact (univ : Set (S1 × S1)) := isCompact_univ
    obtain ⟨⟨θ1, θ2⟩, _, φn, hφ_mono, hφ_tend⟩ := hcomp_S1.tendsto_subseq (fun n => mem_univ ((p1 n).2, (p2 n).2))
    have hu_tend : ∀ (seq : ℕ → ℝ),
        (∀ n : ℕ, seq n ∈ Icc (if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ0 / ((n : ℝ) + 1)) (cc.u0 ⟨0, hkpos_nat⟩ + δ0 / ((n : ℝ) + 1))) →
        Tendsto (fun n => seq (φn n)) atTop (𝓝 (cc.u0 ⟨0, hkpos_nat⟩)) := by
      intro seq hseq
      have hdiv_tend : Tendsto (fun n : ℕ => δ0 / ((φn n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiv_tend) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hδ0pos (by positivity))] at hdist
      rw [Real.dist_eq, abs_lt]
      have hmem := hseq (φn n)
      by_cases hb : IsBdyPt A r x0
      · have h0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
        simp only [if_pos hb, h0] at hmem; rw [h0]
        constructor <;> linarith [hmem.1, hmem.2]
      · simp only [if_neg hb] at hmem
        constructor <;> linarith [hmem.1, hmem.2]
    have hu1_tend := hu_tend (fun n => (p1 n).1) (fun n => (hp_spec n).1)
    have hu2_tend := hu_tend (fun n => (p2 n).1) (fun n => (hp_spec n).2.1)
    have hp1_tend : Tendsto (fun n => p1 (φn n)) atTop (𝓝 (cc.u0 ⟨0, hkpos_nat⟩, θ1)) :=
      hu1_tend.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp hφ_tend)
    have hp2_tend : Tendsto (fun n => p2 (φn n)) atTop (𝓝 (cc.u0 ⟨0, hkpos_nat⟩, θ2)) :=
      hu2_tend.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hφ_tend)
    have hΨ1_tend : Tendsto (fun n => Ψ (p1 (φn n))) atTop (𝓝 (Ψ (cc.u0 ⟨0, hkpos_nat⟩, θ1))) :=
      (hΨ_cont.continuousWithinAt ⟨hu0_in_I0, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp1_tend
          (Filter.Eventually.of_forall fun n => ⟨(hsub_I0 (φn n)).1, trivial⟩))
    have hΨ2_tend : Tendsto (fun n => Ψ (p2 (φn n))) atTop (𝓝 (Ψ (cc.u0 ⟨0, hkpos_nat⟩, θ2))) :=
      (hΨ_cont.continuousWithinAt ⟨hu0_in_I0, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp2_tend
          (Filter.Eventually.of_forall fun n => ⟨(hsub_I0 (φn n)).2, trivial⟩))
    have hΨ_lim_eq : Ψ (cc.u0 ⟨0, hkpos_nat⟩, θ1) = Ψ (cc.u0 ⟨0, hkpos_nat⟩, θ2) :=
      tendsto_nhds_unique hΨ1_tend (hΨ2_tend.congr fun n => ((hp_spec (φn n)).2.2.1).symm)
    have hθ_eq : θ1 = θ2 := hcentral_inj hΨ_lim_eq
    subst hθ_eq
    obtain ⟨V, hV_open, hθV, hV_inj⟩ := hlocal_inj θ1
    have hev1 : ∀ᶠ n in atTop, (p1 (φn n)).2 ∈ V :=
      (continuous_fst.continuousAt.tendsto.comp hφ_tend) (hV_open.mem_nhds hθV)
    have hev2 : ∀ᶠ n in atTop, (p2 (φn n)).2 ∈ V :=
      (continuous_snd.continuousAt.tendsto.comp hφ_tend) (hV_open.mem_nhds hθV)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    exact (hp_spec (φn n)).2.2.2 (hV_inj ⟨(hsub_I0 (φn n)).1, hn1⟩ ⟨(hsub_I0 (φn n)).2, hn2⟩ (hp_spec (φn n)).2.2.1)
  obtain ⟨δ1, ⟨hδ1pos, hδ1le⟩, hΨ_inj⟩ := hglob_inj
  let a1 : ℝ := if IsBdyPt A r x0 then 0 else cc.u0 ⟨0, hkpos_nat⟩ - δ1
  let b1 : ℝ := cc.u0 ⟨0, hkpos_nat⟩ + δ1
  have hab1 : a1 < b1 := by
    by_cases hb : IsBdyPt A r x0
    · have h0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
      simp only [a1, b1, if_pos hb, h0]; linarith
    · simp only [a1, b1, if_neg hb]; linarith
  have hsub10 : Icc a1 b1 ⊆ Icc a0 b0 := by
    intro u hu
    by_cases hb : IsBdyPt A r x0
    · simp only [a1, b1, if_pos hb] at hu; simp only [a0, b0, if_pos hb]
      exact ⟨hu.1, by linarith [hu.2]⟩
    · simp only [a1, b1, if_neg hb] at hu; simp only [a0, b0, if_neg hb]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu0_in_I1 : cc.u0 ⟨0, hkpos_nat⟩ ∈ Icc a1 b1 := by
    by_cases hb : IsBdyPt A r x0
    · have h0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
      simp only [a1, b1, if_pos hb, h0]; exact ⟨le_rfl, by linarith⟩
    · simp only [a1, b1, if_neg hb]; exact ⟨by linarith, by linarith⟩
  -- 11. Leaf saturation: for every u ∈ Icc a1 b1, Ψ (u, ·) maps S1 bijectively onto Leaf (Ψ (u, 0))!
  have hΨ_same_leaf : ∀ u ∈ Icc a1 b1, ∀ θ : S1, r (Ψ (u, 0)) (Ψ (u, θ)) := by
    intro u hu θ
    have hu0' := hsub10 hu
    -- First show Ψ (u, (j/k : S1)) is r-related to Ψ (u, 0) for all j : Fin k by induction on j.1!
    have hpiece_rel : ∀ (j : Fin k) (t : ℝ), t ∈ Icc ((j : ℝ) / k) (((j : ℕ) + 1 : ℝ) / k) →
        r (Ψ_piece j u ((j : ℝ) / k)) (Ψ_piece j u t) := by
      intro j t ht
      have h1 : mkH2 (α j.1 u) (vPiece j u ((j : ℝ) / k)) (hgood_I0 u hu0' j).1 ∈ (cc.B j).e.target := by
        rw [(cc.B j).htarget]
        exact ⟨(hgood_I0 u hu0' j).2.2.1, (hvPiece_in u hu0' j ((j : ℝ) / k) (left_mem_Icc.mpr (by apply div_le_div_of_nonneg_right _ hkpos.le; linarith))).2⟩
      have h2 : mkH2 (α j.1 u) (vPiece j u t) (hgood_I0 u hu0' j).1 ∈ (cc.B j).e.target := by
        rw [(cc.B j).htarget]; exact ⟨(hgood_I0 u hu0' j).2.2.1, (hvPiece_in u hu0' j t ht).2⟩
      have hsym : ∀ v, (𝓡∂ 2).symm (mkE2 (α j.1 u) v) = mkH2 (α j.1 u) v (hgood_I0 u hu0' j).1 := fun v => by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u hu0' j).1, mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      dsimp only [Ψ_piece]; rw [hsym, hsym]
      refine (cc.B j).hplaque _ ((cc.B j).e.map_target h1) _ ((cc.B j).e.map_target h2) ?_
      rw [(cc.B j).e.right_inv h1, (cc.B j).e.right_inv h2]; rfl
    have hseam_rel : ∀ m (hm : m < k), r (Ψ (u, 0)) (Ψ_piece ⟨m, hm⟩ u ((m : ℝ) / k)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0_mem : (0 : ℝ) ∈ Icc ((⟨0, hm⟩ : Fin k).1 / (k : ℝ)) (((⟨0, hm⟩ : Fin k).1 + 1 : ℝ) / k) := by
          simp
        have hΨ0 : Ψ (u, 0) = Ψ_piece ⟨0, hm⟩ u (((0 : ℕ) : ℝ) / k) := by
          change Ψ (u, ((0 : ℝ) : S1)) = _
          rw [hΨ_eq u hu0' 0 (left_mem_Icc.mpr zero_le_one), hΨ_raw_eq_piece ⟨0, hm⟩ u hu0' 0 h0_mem]
          simp
        rw [hΨ0]
      | succ m ih =>
        intro hm
        have hmlt : m < k := Nat.lt_of_succ_le hm.le
        have hstep1 := hpiece_rel ⟨m, hmlt⟩ (((m : ℕ) + 1 : ℝ) / k)
          (right_mem_Icc.mpr (by apply div_le_div_of_nonneg_right _ hkpos.le; linarith))
        have hstep2 : Ψ_piece ⟨m, hmlt⟩ u (((m : ℕ) + 1 : ℝ) / k) =
            Ψ_piece ⟨m + 1, hm⟩ u (((m + 1 : ℕ) : ℝ) / k) := by
          have hv1 : vPiece ⟨m, hmlt⟩ u (((m : ℕ) + 1 : ℝ) / k) = cc.vp ⟨m, hmlt⟩ := by
            dsimp [vPiece]; rw [mul_div_cancel₀ _ hkpos.ne']; ring
          have hv2 : vPiece ⟨m + 1, hm⟩ u (((m + 1 : ℕ) : ℝ) / k) = w_minus ⟨m + 1, hm⟩ u := by
            dsimp only [vPiece]; rw [mul_div_cancel₀ _ hkpos.ne']; simp only [Nat.cast_add, Nat.cast_one]; ring
          have hjn : jNext ⟨m, hmlt⟩ = ⟨m + 1, hm⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt hm
          dsimp only [Ψ_piece]; rw [hv1, hv2]
          exact (hjn ▸ hseam_u u hu0' ⟨m, hmlt⟩).symm
        exact Setoid.trans (ih hmlt) (by rw [← hstep2]; exact hstep1)
    obtain ⟨t_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let t := t_raw - (Int.floor t_raw : ℝ)
    have ht_Ico : t ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le t_raw), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t_raw)⟩
    have ht_S1 : (t : S1) = (t_raw : S1) := by
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t_raw, ?_⟩
      change (t_raw - (Int.floor t_raw : ℝ)) - t_raw = ((-Int.floor t_raw : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    rw [← ht_S1]
    let j : Fin k := ⟨min (Nat.floor ((k : ℝ) * t)) (k - 1), by omega⟩
    have hj_fl : j.1 = Nat.floor ((k : ℝ) * t) := by
      dsimp [j]; apply min_eq_left
      have : Nat.floor ((k : ℝ) * t) < k := (Nat.floor_lt (mul_nonneg hkpos.le ht_Ico.1)).mpr (by nlinarith [ht_Ico.2])
      omega
    have ht_lo : (j : ℝ) / k ≤ t := by
      rw [div_le_iff₀ hkpos, hj_fl]; exact (Nat.floor_le (mul_nonneg hkpos.le ht_Ico.1)).trans_eq (mul_comm _ _)
    have ht_hi : t < ((j : ℕ) + 1 : ℝ) / k := by
      have h1 := Nat.lt_floor_add_one ((k : ℝ) * t)
      rw [lt_div_iff₀ hkpos, hj_fl, mul_comm]; exact h1
    rw [hΨ_eq u hu0' t ⟨ht_Ico.1, ht_Ico.2.le⟩, hΨ_raw_eq_piece j u hu0' t ⟨ht_lo, ht_hi.le⟩]
    exact Setoid.trans (hseam_rel j.1 j.isLt) (hpiece_rel j t ⟨ht_lo, ht_hi.le⟩)
  have hΨ_leaf : ∀ u ∈ Icc a1 b1, ∀ θ : S1, ∀ y : M, r (Ψ (u, θ)) y ↔ ∃ θ' : S1, Ψ (u, θ') = y := by
    intro u hu θ y
    constructor
    · intro hry
      have hru : r (Ψ (u, 0)) y := Setoid.trans (hΨ_same_leaf u hu θ) hry
      let φu : {z : M | r (Ψ (u, 0)) z} ≃ₜ S1 := (Classical.choice (hLeaf (Ψ (u, 0)))).trans S1_homeo_Circle.symm
      let f : S1 → S1 := fun θ' => φu ⟨Ψ (u, θ'), hΨ_same_leaf u hu θ'⟩
      have hfc : Continuous f :=
        φu.continuous.comp (Continuous.subtype_mk (hΨ_cont.comp_continuous (continuous_const.prodMk continuous_id)
          (fun θ' => ⟨hsub10 hu, trivial⟩)) _)
      have hfi : Function.Injective f := fun θ1 θ2 hEq => by
        have h1 : Ψ (u, θ1) = Ψ (u, θ2) := congrArg Subtype.val (φu.injective hEq)
        exact congrArg Prod.snd (hΨ_inj ⟨hu, trivial⟩ ⟨hu, trivial⟩ h1)
      obtain ⟨θ', hθ'⟩ := surjective_of_continuous_injective_S1 hfc hfi (φu ⟨y, hru⟩)
      exact ⟨θ', congrArg Subtype.val (φu.injective hθ')⟩
    · rintro ⟨θ', rfl⟩
      exact Setoid.trans (Setoid.symm (hΨ_same_leaf u hu θ)) (hΨ_same_leaf u hu θ')
  -- 12. Openness helper for J = Ioo a1 b1 or J = Ico a1 b1 (when boundary)!
  have hopen_of_J : ∀ (J : Set ℝ), J ⊆ Icc a1 b1 → Ioo a1 b1 ⊆ J → b1 ∉ J →
      (a1 ∈ J → IsBdyPt A r x0) → IsOpen (Ψ '' (J ×ˢ univ)) := by
    intro J hJsub hJoo hb1J hJbdy
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨⟨ustar, θ⟩, ⟨huJ, _⟩, rfl⟩
    obtain ⟨t_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let tstar := t_raw - (Int.floor t_raw : ℝ)
    have ht_Ico : tstar ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t_raw), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t_raw)⟩
    have ht_S1 : (tstar : S1) = (t_raw : S1) := by
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t_raw, ?_⟩
      change (t_raw - (Int.floor t_raw : ℝ)) - t_raw = ((-Int.floor t_raw : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    rw [← ht_S1]
    have hus_lt_b1 : ustar < b1 := lt_of_le_of_ne (hJsub huJ).2 (fun h => hb1J (h ▸ huJ))
    let idx : Fin k := ⟨min (Nat.floor ((k : ℝ) * tstar)) (k - 1), by omega⟩
    have hidx_fl : idx.1 = Nat.floor ((k : ℝ) * tstar) := by
      dsimp [idx]; apply min_eq_left
      have : Nat.floor ((k : ℝ) * tstar) < k := (Nat.floor_lt (mul_nonneg hkpos.le ht_Ico.1)).mpr (by nlinarith [ht_Ico.2])
      omega
    have ht_lo : (idx : ℝ) / k ≤ tstar := by
      rw [div_le_iff₀ hkpos, hidx_fl]; exact (Nat.floor_le (mul_nonneg hkpos.le ht_Ico.1)).trans_eq (mul_comm _ _)
    have ht_hi : tstar < ((idx : ℕ) + 1 : ℝ) / k := by
      have h1 := Nat.lt_floor_add_one ((k : ℝ) * tstar)
      rw [lt_div_iff₀ hkpos, hidx_fl, mul_comm]; exact h1
    have hα_bdy : a1 = ustar → α idx.1 a1 = 0 := fun haeq => by
      have hb : IsBdyPt A r x0 := hJbdy (haeq.symm ▸ huJ)
      have ha10 : a1 = 0 := by simp only [a1, if_pos hb]
      have hu00 : cc.u0 ⟨0, hkpos_nat⟩ = 0 := (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
      rw [ha10, ← hu00, hα_u0, (cc.hu0_bdy _).mpr hb, hu00]
    by_cases hseam : tstar = (idx : ℝ) / k
    · -- Seam case: use cc.B idx on [tstar - ε_s, tstar + ε_s]!
      have hv_cont : ContinuousOn (fun p : ℝ × ℝ => ((cc.B idx).e (Ψ (p.1, (p.2 : S1)))).1 1)
          (Icc a1 b1 ×ˢ Icc (tstar - ε_s) (tstar + ε_s)) := by
        have hΨc : ContinuousOn (fun p : ℝ × ℝ => Ψ (p.1, (p.2 : S1))) (Icc a1 b1 ×ˢ Icc (tstar - ε_s) (tstar + ε_s)) :=
          hΨ_cont.comp (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)).continuousOn
            (fun p hp => ⟨hsub10 hp.1, trivial⟩)
        refine (continuous_H2_coord 1).comp_continuousOn ((cc.B idx).e.continuousOn.comp hΨc ?_)
        intro p hp
        have h1 := (hseam_chart idx p.1 (hsub10 hp.1)).1 p.2 (by rw [← hseam]; exact hp.2)
        exact h1.1
      have hsm_t := (hseam_chart idx ustar (hsub10 (hJsub huJ))).2
      dsimp only at hsm_t
      rw [← hseam] at hsm_t
      have hv1_lt : ((cc.B idx).e (Ψ (ustar, ((tstar - ε_s : ℝ) : S1)))).1 1 <
          ((cc.B idx).e (Ψ (ustar, (tstar : S1)))).1 1 :=
        hsm_t (a := tstar - ε_s) (b := tstar)
          (left_mem_Icc.mpr (by linarith [hε_pos])) ⟨by linarith [hε_pos], by linarith [hε_pos]⟩ (by linarith [hε_pos])
      have hv2_lt : ((cc.B idx).e (Ψ (ustar, (tstar : S1)))).1 1 <
          ((cc.B idx).e (Ψ (ustar, ((tstar + ε_s : ℝ) : S1)))).1 1 :=
        hsm_t (a := tstar) (b := tstar + ε_s)
          ⟨by linarith [hε_pos], by linarith [hε_pos]⟩ (right_mem_Icc.mpr (by linarith [hε_pos])) (by linarith [hε_pos])
      obtain ⟨W, hWo, hWm, hWs⟩ := mem_open_subset_of_local_box (cc.B idx) Ψ J (hJsub huJ).1 hus_lt_b1
        (by linarith [hε_pos] : tstar - ε_s < tstar) (by linarith [hε_pos] : tstar < tstar + ε_s)
        hJoo (fun h => h ▸ huJ)
        ((hα_props idx.1 idx.isLt.le).1.mono hsub10) ((hα_props idx.1 idx.isLt.le).2.1.mono hsub10)
        hα_bdy
        (fun hlt => (hα_props idx.1 idx.isLt.le).2.1 (hsub10 (left_mem_Icc.mpr hab1.le)) (hsub10 (hJsub huJ)) hlt)
        hv_cont hv1_lt hv2_lt
        (fun u hu t ht => by
          have h1 := (hseam_chart idx u (hsub10 hu)).1 t (by rw [← hseam]; exact ht)
          exact ⟨h1.1, h1.2, rfl⟩)
      exact ⟨W, hWs, hWo, hWm⟩
    · -- Piece interior case: use cc.B idx on [(idx/k + tstar)/2, (tstar + (idx+1)/k)/2]!
      have ht_gt : (idx : ℝ) / k < tstar := lt_of_le_of_ne ht_lo (Ne.symm hseam)
      let t1 := ((idx : ℝ) / k + tstar) / 2
      let t2 := (tstar + ((idx : ℕ) + 1 : ℝ) / k) / 2
      have ht1s : t1 < tstar := by dsimp [t1]; linarith
      have hts2 : tstar < t2 := by dsimp [t2]; linarith
      have hsub_piece : Icc t1 t2 ⊆ Icc ((idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k) := fun t ht =>
        ⟨by dsimp [t1] at ht; linarith [ht.1], by dsimp [t2] at ht; linarith [ht.2]⟩
      have hvc : ContinuousOn (fun p : ℝ × ℝ => vPiece idx p.1 p.2) (Icc a1 b1 ×ˢ Icc t1 t2) := by
        have hwc : ContinuousOn (fun p : ℝ × ℝ => w_minus idx p.1) (Icc a1 b1 ×ˢ Icc t1 t2) :=
          (hw_minus_cont idx).comp continuous_fst.continuousOn (fun p hp => hsub10 hp.1)
        have hsc : ContinuousOn (fun p : ℝ × ℝ => (k : ℝ) * p.2 - (idx : ℝ)) (Icc a1 b1 ×ˢ Icc t1 t2) :=
          ((continuous_const.mul continuous_snd).sub continuous_const).continuousOn
        exact ((continuousOn_const.sub hsc).mul hwc).add (hsc.mul continuousOn_const)
      have hwlt := (hw_minus_in ustar (hsub10 (hJsub huJ)) idx).2
      obtain ⟨W, hWo, hWm, hWs⟩ := mem_open_subset_of_local_box (cc.B idx) Ψ J (hJsub huJ).1 hus_lt_b1 ht1s hts2
        hJoo (fun h => h ▸ huJ)
        ((hα_props idx.1 idx.isLt.le).1.mono hsub10) ((hα_props idx.1 idx.isLt.le).2.1.mono hsub10)
        hα_bdy
        (fun hlt => (hα_props idx.1 idx.isLt.le).2.1 (hsub10 (left_mem_Icc.mpr hab1.le)) (hsub10 (hJsub huJ)) hlt)
        hvc
        (by dsimp [vPiece]; have : (k : ℝ) * t1 < (k : ℝ) * tstar := mul_lt_mul_of_pos_left ht1s hkpos; nlinarith [hwlt])
        (by dsimp [vPiece]; have : (k : ℝ) * tstar < (k : ℝ) * t2 := mul_lt_mul_of_pos_left hts2 hkpos; nlinarith [hwlt])
        (fun u hu t ht => by
          have htP := hsub_piece ht
          have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) htP.1,
            htP.2.trans ((div_le_one hkpos).mpr (by exact_mod_cast idx.isLt))⟩
          have hΨeq : Ψ (u, (t : S1)) = Ψ_piece idx u t := by
            rw [hΨ_eq u (hsub10 hu) t ht01, hΨ_raw_eq_piece idx u (hsub10 hu) t htP]
          have hsym : (𝓡∂ 2).symm (mkE2 (α idx.1 u) (vPiece idx u t)) =
              mkH2 (α idx.1 u) (vPiece idx u t) (hgood_I0 u (hsub10 hu) idx).1 := by
            ext i; fin_cases i
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 u (hsub10 hu) idx).1, mkH2]
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
          have hpB : mkH2 (α idx.1 u) (vPiece idx u t) (hgood_I0 u (hsub10 hu) idx).1 ∈ (cc.B idx).e.target := by
            rw [(cc.B idx).htarget]; exact ⟨(hgood_I0 u (hsub10 hu) idx).2.2.1, (hvPiece_in u (hsub10 hu) idx t htP).2⟩
          rw [hΨeq]; dsimp only [Ψ_piece]; rw [hsym]
          exact ⟨(cc.B idx).e.map_target hpB, by rw [(cc.B idx).e.right_inv hpB]; rfl,
            by rw [(cc.B idx).e.right_inv hpB]; rfl⟩)
      exact ⟨W, hWs, hWo, hWm⟩
  -- 13. Assemble the OrientedCyl!
  let isBdyBool : Bool := decide (IsBdyPt A r x0)
  have hisBdy_true : isBdyBool = true ↔ IsBdyPt A r x0 := decide_eq_true_iff
  have hΨ_bdy_iff : ∀ u ∈ Icc a1 b1, ∀ θ : S1, IsBdyPt A r (Ψ (u, θ)) ↔ (isBdyBool = true ∧ u = a1) ∨ (false = true ∧ u = b1) := by
    intro u hu θ
    have hr0 : r (Ψ (u, 0)) (Ψ (u, θ)) := hΨ_same_leaf u hu θ
    rw [← isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf hr0]
    have h0_in : Ψ (u, 0) ∈ (cc.B ⟨0, hkpos_nat⟩).e.source ∧ ((cc.B ⟨0, hkpos_nat⟩).e (Ψ (u, 0))).1 0 = u := by
      have h1 := (hseam_chart ⟨0, hkpos_nat⟩ u (hsub10 hu)).1 0 (by
        simp only [Nat.cast_zero, zero_div, zero_sub, zero_add, mem_Icc]
        exact ⟨by linarith [hε_pos], hε_pos.le⟩)
      simpa [hα_zero] using h1
    rw [isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf (cc.B ⟨0, hkpos_nat⟩) h0_in.1, h0_in.2]
    simp only [Bool.false_eq_true, false_and, or_false, hisBdy_true]
    by_cases hb : IsBdyPt A r x0
    · simp only [a1, if_pos hb, hb, true_and]
    · simp only [hb, false_and, iff_false]
      have ha1_pos : 0 < a1 := lt_of_lt_of_le (ha0_pos_int hb) (hsub10 (left_mem_Icc.mpr hab1.le)).1
      linarith [hu.1]
  let C : OrientedCyl A r :=
    { a := a1
      b := b1
      hab := hab1
      leftBdy := isBdyBool
      rightBdy := false
      toFun := Ψ
      hcont := hΨ_cont.mono (prod_mono hsub10 Subset.rfl)
      hinj := hΨ_inj
      hleaf := hΨ_leaf
      hopen_int := hopen_of_J (Ioo a1 b1) Ioo_subset_Icc_self Subset.rfl (fun h => lt_irrefl b1 h.2)
        (fun h => absurd h.1 (lt_irrefl a1))
      hopen_left := fun hlb => hopen_of_J (Ico a1 b1) Ico_subset_Icc_self Ioo_subset_Ico_self
        (fun h => lt_irrefl b1 h.2) (fun _ => hisBdy_true.mp hlb)
      hopen_right := fun h => absurd h (by decide)
      hbdy_iff := hΨ_bdy_iff
      hpos := fun u hu _ θ => by
        obtain ⟨t_raw, rfl⟩ := QuotientAddGroup.mk_surjective θ
        let tstar := t_raw - (Int.floor t_raw : ℝ)
        have ht_Ico : tstar ∈ Ico (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le t_raw), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t_raw)⟩
        have ht_S1 : (tstar : S1) = (t_raw : S1) := by
          rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor t_raw, ?_⟩
          change (t_raw - (Int.floor t_raw : ℝ)) - t_raw = ((-Int.floor t_raw : ℤ) : ℝ)
          rw [Int.cast_neg]; ring
        let idx : Fin k := ⟨min (Nat.floor ((k : ℝ) * tstar)) (k - 1), by omega⟩
        have hidx_fl : idx.1 = Nat.floor ((k : ℝ) * tstar) := by
          dsimp [idx]; apply min_eq_left
          have : Nat.floor ((k : ℝ) * tstar) < k := (Nat.floor_lt (mul_nonneg hkpos.le ht_Ico.1)).mpr (by nlinarith [ht_Ico.2])
          omega
        have ht_lo : (idx : ℝ) / k ≤ tstar := by
          rw [div_le_iff₀ hkpos, hidx_fl]; exact (Nat.floor_le (mul_nonneg hkpos.le ht_Ico.1)).trans_eq (mul_comm _ _)
        have ht_hi : tstar < ((idx : ℕ) + 1 : ℝ) / k := by
          have h1 := Nat.lt_floor_add_one ((k : ℝ) * tstar)
          rw [lt_div_iff₀ hkpos, hidx_fl, mul_comm]; exact h1
        by_cases hseam : tstar = (idx : ℝ) / k
        · refine ⟨cc.B idx, ?_, ⟨1, zero_lt_one, fun t' ht' => ?_, fun t1 ht1 t2 ht2 h12 => ?_⟩,
            tstar, ε_s, hε_pos, ht_S1, fun s hs => ?_, fun s1 hs1 s2 hs2 h12 => ?_⟩
          · rw [← ht_S1]; exact ((hseam_chart idx u (hsub10 hu)).1 tstar (by rw [hseam]; exact ⟨by linarith [hε_pos], by linarith [hε_pos]⟩)).1
          · rw [← ht_S1]; exact ((hseam_chart idx t' (hsub10 ht'.1)).1 tstar (by rw [hseam]; exact ⟨by linarith [hε_pos], by linarith [hε_pos]⟩)).1
          · dsimp only
            rw [← ht_S1,
              ((hseam_chart idx t1 (hsub10 ht1.1)).1 tstar (by rw [hseam]; exact ⟨by linarith [hε_pos], by linarith [hε_pos]⟩)).2,
              ((hseam_chart idx t2 (hsub10 ht2.1)).1 tstar (by rw [hseam]; exact ⟨by linarith [hε_pos], by linarith [hε_pos]⟩)).2]
            exact (hα_props idx.1 idx.isLt.le).2.1 (hsub10 ht1.1) (hsub10 ht2.1) h12
          · exact ((hseam_chart idx u (hsub10 hu)).1 s (by rw [← hseam]; exact Ioo_subset_Icc_self hs)).1
          · exact (hseam_chart idx u (hsub10 hu)).2 (by rw [← hseam]; exact Ioo_subset_Icc_self hs1)
              (by rw [← hseam]; exact Ioo_subset_Icc_self hs2) h12
        · have ht_gt : (idx : ℝ) / k < tstar := lt_of_le_of_ne ht_lo (Ne.symm hseam)
          let ε := min (tstar - (idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k - tstar) / 2
          have hεp : 0 < ε := by dsimp [ε]; have := lt_min (sub_pos.mpr ht_gt) (sub_pos.mpr ht_hi); linarith
          have hsub_oo : Ioo (tstar - ε) (tstar + ε) ⊆ Icc ((idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k) := fun s hs => by
            have h1 : ε ≤ (tstar - (idx : ℝ) / k) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            have h2 : ε ≤ (((idx : ℕ) + 1 : ℝ) / k - tstar) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hpiece_at : ∀ t' ∈ Icc a1 b1, ∀ s ∈ Icc ((idx : ℝ) / k) (((idx : ℕ) + 1 : ℝ) / k),
              Ψ (t', (s : S1)) ∈ (cc.B idx).e.source ∧
              ((cc.B idx).e (Ψ (t', (s : S1)))).1 0 = α idx.1 t' ∧
              ((cc.B idx).e (Ψ (t', (s : S1)))).1 1 = vPiece idx t' s := by
            intro t' ht' s hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hkpos.le) hs.1,
              hs.2.trans ((div_le_one hkpos).mpr (by exact_mod_cast idx.isLt))⟩
            have hΨeq : Ψ (t', (s : S1)) = Ψ_piece idx t' s := by
              rw [hΨ_eq t' (hsub10 ht') s hs01, hΨ_raw_eq_piece idx t' (hsub10 ht') s hs]
            have hsym : (𝓡∂ 2).symm (mkE2 (α idx.1 t') (vPiece idx t' s)) =
                mkH2 (α idx.1 t') (vPiece idx t' s) (hgood_I0 t' (hsub10 ht') idx).1 := by
              ext i; fin_cases i
              · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (hgood_I0 t' (hsub10 ht') idx).1, mkH2]
              · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
            have hpB : mkH2 (α idx.1 t') (vPiece idx t' s) (hgood_I0 t' (hsub10 ht') idx).1 ∈ (cc.B idx).e.target := by
              rw [(cc.B idx).htarget]; exact ⟨(hgood_I0 t' (hsub10 ht') idx).2.2.1, (hvPiece_in t' (hsub10 ht') idx s hs).2⟩
            rw [hΨeq]; dsimp only [Ψ_piece]; rw [hsym]
            exact ⟨(cc.B idx).e.map_target hpB, by rw [(cc.B idx).e.right_inv hpB]; rfl,
              by rw [(cc.B idx).e.right_inv hpB]; rfl⟩
          refine ⟨cc.B idx, ?_, ⟨1, zero_lt_one, fun t' ht' => ?_, fun t1 ht1 t2 ht2 h12 => ?_⟩,
            tstar, ε, hεp, ht_S1, fun s hs => (hpiece_at u hu s (hsub_oo hs)).1, fun s1 hs1 s2 hs2 h12 => ?_⟩
          · rw [← ht_S1]; exact (hpiece_at u hu tstar ⟨ht_lo, ht_hi.le⟩).1
          · rw [← ht_S1]; exact (hpiece_at t' ht'.1 tstar ⟨ht_lo, ht_hi.le⟩).1
          · dsimp only
            rw [← ht_S1, (hpiece_at t1 ht1.1 tstar ⟨ht_lo, ht_hi.le⟩).2.1,
              (hpiece_at t2 ht2.1 tstar ⟨ht_lo, ht_hi.le⟩).2.1]
            exact (hα_props idx.1 idx.isLt.le).2.1 (hsub10 ht1.1) (hsub10 ht2.1) h12
          · dsimp only
            rw [(hpiece_at u hu s1 (hsub_oo hs1)).2.2, (hpiece_at u hu s2 (hsub_oo hs2)).2.2]
            dsimp [vPiece]
            have hwlt := (hw_minus_in u (hsub10 hu) idx).2
            have hks : (k : ℝ) * s1 < (k : ℝ) * s2 := mul_lt_mul_of_pos_left h12 hkpos
            nlinarith }
  refine ⟨C, cc.u0 ⟨0, hkpos_nat⟩, hu0_in_I1, ?_, rfl, ?_, ?_⟩
  · -- r x0 (Ψ (u0 0, 0)):
    have h0_mem : (0 : ℝ) ∈ Icc ((⟨0, hkpos_nat⟩ : Fin k).1 / (k : ℝ)) (((⟨0, hkpos_nat⟩ : Fin k).1 + 1 : ℝ) / k) := by
      simp
    have hΨ0 : C.toFun (cc.u0 ⟨0, hkpos_nat⟩, 0) =
        (cc.B ⟨0, hkpos_nat⟩).e.symm (mkH2 (cc.u0 ⟨0, hkpos_nat⟩) (cc.vm ⟨0, hkpos_nat⟩) (cc.hu0_nonneg _)) := by
      change Ψ (cc.u0 ⟨0, hkpos_nat⟩, ((0 : ℝ) : S1)) = _
      rw [hΨ_eq _ hu0_in_I0 0 (left_mem_Icc.mpr zero_le_one), hΨ_raw_eq_piece ⟨0, hkpos_nat⟩ _ hu0_in_I0 0 h0_mem]
      dsimp only [Ψ_piece]
      have hv0 : vPiece ⟨0, hkpos_nat⟩ (cc.u0 ⟨0, hkpos_nat⟩) 0 = cc.vm ⟨0, hkpos_nat⟩ := by
        dsimp [vPiece, w_minus]
        have hαp : α (jPrev ⟨0, hkpos_nat⟩).1 (cc.u0 ⟨0, hkpos_nat⟩) = cc.u0 (jPrev ⟨0, hkpos_nat⟩) := by
          rw [hα_u0]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt (jPrev ⟨0, hkpos_nat⟩).isLt
        rw [hαp, hω_u0, hjNext_prev]; ring
      rw [hα_zero, hv0]
      have hsym : (𝓡∂ 2).symm (mkE2 (cc.u0 ⟨0, hkpos_nat⟩) (cc.vm ⟨0, hkpos_nat⟩)) =
          mkH2 (cc.u0 ⟨0, hkpos_nat⟩) (cc.vm ⟨0, hkpos_nat⟩) (cc.hu0_nonneg _) := by
        ext i; fin_cases i
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (cc.hu0_nonneg _), mkH2]
        · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
      rw [hsym]
    rw [hΨ0]
    exact (cc.hℓ_coe ⟨0, hkpos_nat⟩ (cc.vm ⟨0, hkpos_nat⟩) (cc.hvm ⟨0, hkpos_nat⟩)).1
  · intro hb
    refine ⟨hisBdy_true.mpr hb, ?_⟩
    change cc.u0 ⟨0, hkpos_nat⟩ = a1
    simp only [a1, if_pos hb]
    exact (cc.hu0_bdy ⟨0, hkpos_nat⟩).mpr hb
  · intro hnb
    refine ⟨by simp only [C, isBdyBool, decide_eq_false hnb], ?_⟩
    change cc.u0 ⟨0, hkpos_nat⟩ ∈ Ioo a1 b1
    simp only [a1, b1, if_neg hnb]
    exact ⟨by linarith, by linarith⟩

/-! ### Section 4: Overlap orientation (`cyl_overlap_ori`), restriction, and cylinder gluing (`glueRight`) -/

/-- On a shrunk `FBox` `B1' ⊆ B1 ∩ B2` with `∂_u T_0 > 0` at one point, `B1 → B2` strictly preserves
the ordering of first coordinates across the entire box `B1'`. -/
lemma transMap_fst_strictMono_of_pos {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (B1 B2 B1' : FBox A r)
    (hsub1 : B1'.e.source ⊆ B1.e.source) (hsub2 : B1'.e.source ⊆ B2.e.source)
    (heq1 : ∀ y, B1'.e y = B1.e y) (hsymm1 : ∀ p, B1'.e.symm p = B1.e.symm p)
    {x0 : M} (hx0 : x0 ∈ B1'.e.source)
    (hpos0 : 0 < (transDeriv B1.e B2.e x0 (mkE2 1 0)) 0)
    {y1 y2 : M} (hy1 : y1 ∈ B1'.e.source) (hy2 : y2 ∈ B1'.e.source)
    (hlt : (B1.e y1).1 0 < (B1.e y2).1 0) :
    (B2.e y1).1 0 < (B2.e y2).1 0 := by
  have h1t := B1'.e.map_source hy1; rw [B1'.htarget, heq1] at h1t
  have h2t := B1'.e.map_source hy2; rw [B1'.htarget, heq1] at h2t
  set u1 := (B1.e y1).1 0
  set v1 := (B1.e y1).1 1
  set u2 := (B1.e y2).1 0
  set v2 := (B1.e y2).1 1
  have hu1 : 0 ≤ u1 := (B1.e y1).2
  have hu2 : 0 ≤ u2 := (B1.e y2).2
  have hsym1 : ∀ v, (𝓡∂ 2).symm (mkE2 u1 v) = mkH2 u1 v hu1 := fun v => by
    ext i; fin_cases i
    · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu1, mkH2]
    · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
  have hsym2 : (𝓡∂ 2).symm (mkE2 u2 v2) = mkH2 u2 v2 hu2 := by
    ext i; fin_cases i
    · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hu2, mkH2]
    · simp [modelWithCornersEuclideanHalfSpace_symm_apply, mkH2]
  have hconst : (transMap B1.e B2.e (mkE2 u1 v1)) 0 = (transMap B1.e B2.e (mkE2 u1 v2)) 0 := by
    have hseg : ∀ v ∈ Icc (min v1 v2) (max v1 v2),
        mkH2 u1 v hu1 ∈ B1.e.target ∧ B1.e.symm (mkH2 u1 v hu1) ∈ B2.e.source := by
      intro v hv
      have hvI : v ∈ Ioo B1'.c B1'.d :=
        ⟨lt_of_lt_of_le (lt_min h1t.2.1 h2t.2.1) hv.1, lt_of_le_of_lt hv.2 (max_lt h1t.2.2 h2t.2.2)⟩
      have hp' : mkH2 u1 v hu1 ∈ B1'.e.target := by rw [B1'.htarget]; exact ⟨h1t.1, hvI⟩
      have hx' := B1'.e.map_target hp'
      have hp1 : mkH2 u1 v hu1 ∈ B1.e.target := by
        have := B1.e.map_source (hsub1 hx'); rwa [← heq1, B1'.e.right_inv hp'] at this
      exact ⟨hp1, by rw [← hsymm1]; exact hsub2 hx'⟩
    have hc := transMap_fst_const_on_plaque hLeaf B1 B2 hu1 (min_le_max) hseg
    exact (hc v1 ⟨min_le_left _ _, le_max_left _ _⟩).trans (hc v2 ⟨min_le_right _ _, le_max_right _ _⟩).symm
  have hsm := (strictMono_transMap_on_shrink hA_sub hA_cov hLeaf B1 B2 B1' hsub1 hsub2 heq1 hsymm1 hx0 hpos0).2
    v2 h2t.2 ⟨hu1, h1t.1⟩ ⟨hu2, h2t.1⟩ hlt
  have hval1 : (transMap B1.e B2.e (mkE2 u1 v1)) 0 = (B2.e y1).1 0 := by
    change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u1 v1)))).1 0 = _
    rw [hsym1]
    have hH2 : mkH2 u1 v1 hu1 = B1.e y1 := by ext i; fin_cases i <;> rfl
    rw [hH2, B1.e.left_inv (hsub1 hy1)]
  have hval2 : (transMap B1.e B2.e (mkE2 u2 v2)) 0 = (B2.e y2).1 0 := by
    change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 u2 v2)))).1 0 = _
    rw [hsym2]
    have hH2 : mkH2 u2 v2 hu2 = B1.e y2 := by ext i; fin_cases i <;> rfl
    rw [hH2, B1.e.left_inv (hsub1 hy2)]
  linarith

/-- Unique fiber homeomorphism `g : S1 ≃ₜ S1` between two `OrientedCyl`s sharing a leaf. -/
lemma exists_cyl_fiber_homeo {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (C T : OrientedCyl A r) {tC tT : ℝ} (htC : tC ∈ Icc C.a C.b) (htT : tT ∈ Icc T.a T.b)
    (hrel : r (C.toFun (tC, 0)) (T.toFun (tT, 0))) :
    ∃ g : S1 ≃ₜ S1, ∀ θ : S1, T.toFun (tT, g θ) = C.toFun (tC, θ) := by
  let L := {y : M | r (T.toFun (tT, 0)) y}
  let fC : S1 → L := fun θ => ⟨C.toFun (tC, θ),
    Setoid.trans (Setoid.symm hrel) ((C.hleaf tC htC 0 _).mpr ⟨θ, rfl⟩)⟩
  let fT : S1 → L := fun θ => ⟨T.toFun (tT, θ), (T.hleaf tT htT 0 _).mpr ⟨θ, rfl⟩⟩
  have hfC_cont : Continuous fC :=
    Continuous.subtype_mk (C.hcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨htC, trivial⟩)) _
  have hfT_cont : Continuous fT :=
    Continuous.subtype_mk (T.hcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨htT, trivial⟩)) _
  have hfC_bij : Function.Bijective fC := by
    refine ⟨fun θ1 θ2 hEq => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have h1 : C.toFun (tC, θ1) = C.toFun (tC, θ2) := congrArg Subtype.val hEq
      exact (Prod.mk.inj (C.hinj ⟨htC, trivial⟩ ⟨htC, trivial⟩ h1)).2
    · obtain ⟨θ, hθ⟩ := (C.hleaf tC htC 0 y).mp (Setoid.trans hrel hy)
      exact ⟨θ, Subtype.ext hθ⟩
  have hfT_bij : Function.Bijective fT := by
    refine ⟨fun θ1 θ2 hEq => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have h1 : T.toFun (tT, θ1) = T.toFun (tT, θ2) := congrArg Subtype.val hEq
      exact (Prod.mk.inj (T.hinj ⟨htT, trivial⟩ ⟨htT, trivial⟩ h1)).2
    · obtain ⟨θ, hθ⟩ := (T.hleaf tT htT 0 y).mp hy
      exact ⟨θ, Subtype.ext hθ⟩
  let eC : S1 ≃ₜ L := hfC_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fC hfC_bij)
  let eT : S1 ≃ₜ L := hfT_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fT hfT_bij)
  refine ⟨eC.trans eT.symm, fun θ => ?_⟩
  have h1 : fT (eT.symm (eC θ)) = eC θ := eT.apply_symm_apply (eC θ)
  exact congrArg Subtype.val h1

-- Overlap orientation theorem: when a cylinder `C` meets an open tube `T` at an interior leaf
-- `tT ∈ Ioo T.a T.b`, the local leaf-parameter map `η` is strictly monotone or antitone near `tC`,
-- and if `η` is strictly increasing then the fiber transition `g : S1 ≃ₜ S1` is orientation-preserving!
set_option maxHeartbeats 600000 in
lemma cyl_overlap_ori {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (C T : OrientedCyl A r) {tC tT : ℝ}
    (htC : tC ∈ Icc C.a C.b) (hnb : ¬ IsBdyPt A r (C.toFun (tC, 0)))
    (htT : tT ∈ Ioo T.a T.b) (hrel : r (C.toFun (tC, 0)) (T.toFun (tT, 0))) :
    ∃ (c1 c2 : ℝ) (η : ℝ → ℝ) (g : S1 ≃ₜ S1),
      c1 < c2 ∧ tC ∈ Icc c1 c2 ∧ Icc c1 c2 ⊆ Icc C.a C.b ∧
      (C.a < tC → c1 < tC) ∧ (tC < C.b → tC < c2) ∧
      ContinuousOn η (Icc c1 c2) ∧ η tC = tT ∧
      (∀ t ∈ Icc c1 c2, η t ∈ Ioo T.a T.b ∧ r (C.toFun (t, 0)) (T.toFun (η t, 0))) ∧
      (∀ θ : S1, T.toFun (tT, g θ) = C.toFun (tC, θ)) ∧
      (StrictMonoOn η (Icc c1 c2) ∨ StrictAntiOn η (Icc c1 c2)) ∧
      (StrictMonoOn η (Icc c1 c2) → IsOriPres g) := by
  classical
  obtain ⟨g, hg⟩ := exists_cyl_fiber_homeo C T htC (Ioo_subset_Icc_self htT) hrel
  -- Build homeomorphism eT : (Icc T.a T.b × S1) ≃ₜ K_T!
  let K_T : Set M := T.toFun '' (Icc T.a T.b ×ˢ univ)
  let fT : (Icc T.a T.b × S1) → K_T := fun p => ⟨T.toFun (p.1.1, p.2), ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩, rfl⟩⟩
  have hfT_cont : Continuous fT :=
    Continuous.subtype_mk (T.hcont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, trivial⟩)) _
  have hfT_bij : Function.Bijective fT := by
    refine ⟨fun p1 p2 hEq => ?_, ?_⟩
    · have h1 : T.toFun (p1.1.1, p1.2) = T.toFun (p2.1.1, p2.2) := congrArg Subtype.val hEq
      have hp := T.hinj ⟨p1.1.2, trivial⟩ ⟨p2.1.2, trivial⟩ h1
      exact Prod.ext (Subtype.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
    · rintro ⟨y, ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩⟩
      exact ⟨(⟨s, hs⟩, θ), rfl⟩
  let eT : (Icc T.a T.b × S1) ≃ₜ K_T := hfT_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fT hfT_bij)
  let U_T : Set M := T.toFun '' (Ioo T.a T.b ×ˢ univ)
  have hx_in_UT : C.toFun (tC, 0) ∈ U_T := ⟨(tT, g 0), ⟨htT, trivial⟩, hg 0⟩
  have hC0_cont : ContinuousOn (fun t => C.toFun (t, 0)) (Icc C.a C.b) :=
    C.hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  have hnh := (hC0_cont.continuousWithinAt htC).preimage_mem_nhdsWithin (T.hopen_int.mem_nhds hx_in_UT)
  obtain ⟨δ0, hδ0pos, hδ0⟩ := Metric.mem_nhdsWithin_iff.mp hnh
  let c1 := max C.a (tC - δ0 / 2)
  let c2 := min C.b (tC + δ0 / 2)
  have hc1_le : c1 ≤ tC := max_le htC.1 (by linarith)
  have hc2_ge : tC ≤ c2 := le_min htC.2 (by linarith)
  have hc1_lt_c2 : c1 < c2 := by
    rcases eq_or_lt_of_le htC.1 with rfl | hgt
    · exact lt_of_le_of_lt hc1_le (lt_min C.hab (by linarith))
    · exact lt_of_lt_of_le (max_lt hgt (by linarith)) hc2_ge
  have hsub_C : Icc c1 c2 ⊆ Icc C.a C.b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_UT : ∀ t ∈ Icc c1 c2, C.toFun (t, 0) ∈ U_T := by
    intro t ht
    refine hδ0 ⟨?_, hsub_C ht⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : tC - δ0 / 2 ≤ t := (le_max_right _ _).trans ht.1
    have h2 : t ≤ tC + δ0 / 2 := ht.2.trans (min_le_right _ _)
    constructor <;> linarith
  let η : ℝ → ℝ := fun t => if h : C.toFun (t, 0) ∈ K_T then (eT.symm ⟨C.toFun (t, 0), h⟩).1.1 else tT
  have hη_prop : ∀ t ∈ Icc c1 c2, η t ∈ Ioo T.a T.b ∧ r (C.toFun (t, 0)) (T.toFun (η t, 0)) := by
    intro t ht
    obtain ⟨⟨s, θ⟩, ⟨hs, _⟩, hsEq⟩ := hsub_UT t ht
    have hmemK : C.toFun (t, 0) ∈ K_T := ⟨(s, θ), ⟨Ioo_subset_Icc_self hs, trivial⟩, hsEq⟩
    have heq_eT : eT.symm ⟨C.toFun (t, 0), hmemK⟩ = (⟨s, Ioo_subset_Icc_self hs⟩, θ) := by
      apply eT.injective
      rw [eT.apply_symm_apply]
      exact Subtype.ext hsEq.symm
    have hη_eq : η t = s := by
      dsimp only [η]; rw [dif_pos hmemK, heq_eT]
    rw [hη_eq]
    exact ⟨hs, by rw [← hsEq]; exact (T.hleaf s (Ioo_subset_Icc_self hs) θ _).mpr ⟨0, rfl⟩⟩
  have hη_tC : η tC = tT := by
    obtain ⟨hs, hrt⟩ := hη_prop tC ⟨hc1_le, hc2_ge⟩
    have hr' : r (T.toFun (η tC, 0)) (T.toFun (tT, 0)) := Setoid.trans (Setoid.symm hrt) hrel
    obtain ⟨θ', hθ'⟩ := (T.hleaf (η tC) (Ioo_subset_Icc_self hs) 0 _).mp hr'
    exact (Prod.mk.inj (T.hinj ⟨Ioo_subset_Icc_self hs, trivial⟩ ⟨Ioo_subset_Icc_self htT, trivial⟩ hθ')).1
  have hη_cont : ContinuousOn η (Icc c1 c2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let mapK : Icc c1 c2 → K_T := fun t =>
      ⟨C.toFun (t.1, 0), by
        obtain ⟨⟨s, θ⟩, ⟨hs, _⟩, hsEq⟩ := hsub_UT t.1 t.2
        exact ⟨(s, θ), ⟨Ioo_subset_Icc_self hs, trivial⟩, hsEq⟩⟩
    have hmapK_cont : Continuous mapK :=
      Continuous.subtype_mk ((hC0_cont.mono hsub_C).comp_continuous continuous_subtype_val fun t => t.2) _
    have hcomp_eq : (Icc c1 c2).domRestrict η = fun t => (eT.symm (mapK t)).1.1 := by
      ext t; dsimp only [Set.domRestrict, η, mapK]
      rw [dif_pos]
    rw [hcomp_eq]
    exact (continuous_subtype_val.comp continuous_fst).comp (eT.symm.continuous.comp hmapK_cont)
  have hη_inj : InjOn η (Icc c1 c2) := by
    intro t1 ht1 t2 ht2 hEq
    have hr12 : r (C.toFun (t1, 0)) (C.toFun (t2, 0)) :=
      Setoid.trans (hη_prop t1 ht1).2 (by rw [hEq]; exact Setoid.symm (hη_prop t2 ht2).2)
    obtain ⟨θ', hθ'⟩ := (C.hleaf t1 (hsub_C ht1) 0 _).mp hr12
    exact (Prod.mk.inj (C.hinj ⟨hsub_C ht1, trivial⟩ ⟨hsub_C ht2, trivial⟩ hθ')).1
  have hη_ma := strictMonoOn_or_strictAntiOn_of_continuousOn_injOn_Icc hη_cont hη_inj
  refine ⟨c1, c2, η, g, hc1_lt_c2, ⟨hc1_le, hc2_ge⟩, hsub_C,
    fun h => max_lt h (by linarith), fun h => lt_min h (by linarith),
    hη_cont, hη_tC, hη_prop, hg, hη_ma, fun hη_mono => ?_⟩
  -- Prove IsOriPres g from StrictMonoOn η (Icc c1 c2)!
  have hnbT : ¬ IsBdyPt A r (T.toFun (tT, 0)) := fun hb =>
    hnb ((isBdyPt_iff_of_rel hA_sub hA_cov hA_pos hFol hLeaf hrel).mpr hb)
  obtain ⟨B1, hxB1, ⟨δ1, hδ1pos, hδ1_in, hδ1_mono⟩, ⟨u1_0, ε1, hε1pos, hu1_0, hε1_in, hε1_mono⟩⟩ :=
    C.hpos tC htC hnb 0
  obtain ⟨B2_0, hxB2_0, ⟨δ2, hδ2pos, hδ2_in, hδ2_mono⟩, ⟨u2_0, ε2, hε2pos, hu2_0, hε2_in, hε2_mono⟩⟩ :=
    T.hpos tT (Ioo_subset_Icc_self htT) hnbT (g 0)
  let x : M := C.toFun (tC, 0)
  have hx_eq : T.toFun (tT, g 0) = x := hg 0
  rw [hx_eq] at hxB2_0
  obtain ⟨B2, hxB2, hB2_sub, heq2, hsymm2, hsing2⟩ := exists_single_plaque_FBox hLeaf B2_0 hxB2_0
  have hmul := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 hxB1 hxB2
  -- First show 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0!
  have hdu_pos : 0 < (transDeriv B1.e B2.e x (mkE2 1 0)) 0 := by
    by_contra hle; push Not at hle
    have hdu_neg : (transDeriv B1.e B2.e x (mkE2 1 0)) 0 < 0 :=
      lt_of_le_of_ne hle (fun h0 => by rw [h0, zero_mul] at hmul; exact lt_irrefl 0 hmul)
    have hx_upos : 0 < (B2.e x).1 0 :=
      lt_of_le_of_ne (B2.e x).2 (fun h0 => hnb ((isBdyPt_iff_of_FBox hA_sub hA_cov hLeaf B2 hxB2).mpr h0.symm))
    have hx2t := B2.e.map_source hxB2; rw [B2.htarget] at hx2t
    let a2 := max B2.a ((B2.e x).1 0 / 2)
    have ha2_pos : 0 < a2 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let B2p := B2.shrink (a' := a2) (le_max_left _ _) le_rfl le_rfl le_rfl
    have hxB2p : x ∈ B2p.e.source := ⟨hxB2, ⟨by change a2 < (B2.e x).1 0; dsimp [a2]; exact max_lt hx2t.1.1 (by linarith), hx2t.1.2⟩, hx2t.2⟩
    have hB2p_bpos : 0 < B2p.b := by change 0 < B2.b; exact lt_trans hx_upos hx2t.1.2
    let B2f := B2p.flipBoth hA_sub B2p.b ha2_pos.le (by linarith [hB2p_bpos])
    have hB2f_src : B2f.e.source = B2p.e.source := by
      ext y; constructor
      · exact fun h => h.1
      · intro hy
        have hyt := B2p.e.map_source hy; rw [B2p.htarget] at hyt
        have hlt : (B2p.e y).1 0 < B2p.b := hyt.1.2
        exact ⟨hy, lt_trans ha2_pos hyt.1.1, lt_trans hlt (by linarith [hB2p_bpos])⟩
    have hxB2f : x ∈ B2f.e.source := by rw [hB2f_src]; exact hxB2p
    have hB2f_u : ∀ y ∈ B2p.e.source, (B2f.e y).1 0 = 2 * B2p.b - (B2.e y).1 0 := by
      intro y hy
      have hyt := B2p.e.map_source hy; rw [B2p.htarget] at hyt
      have hlt : (B2.e y).1 0 < B2p.b := hyt.1.2
      have hpos : 0 < 2 * B2p.b - (B2.e y).1 0 := by linarith
      change max (2 * B2p.b - (B2.e y).1 0) 0 = _; exact max_eq_left hpos.le
    have hdu_f_pos : 0 < (transDeriv B1.e B2f.e x (mkE2 1 0)) 0 := by
      have hcomp := transDeriv_comp B1.he B2p.he B2f.he hxB1 hxB2p hxB2f
      have hfl := transDeriv_flipXY (t0 := B2p.b) B2p.he hxB2p (by
        have hyt := B2p.e.map_source hxB2p; rw [B2p.htarget] at hyt
        have hlt : (B2p.e x).1 0 < B2p.b := hyt.1.2
        exact ⟨lt_trans ha2_pos hyt.1.1, lt_trans hlt (by linarith [hB2p_bpos])⟩)
      have hB2p_eq : transDeriv B1.e B2p.e x = transDeriv B1.e B2.e x := by
        have h2 := transDeriv_comp B1.he B2p.he B2.he hxB1 hxB2p hxB2
        have hid : transDeriv B2p.e B2.e x = ContinuousLinearMap.id ℝ E2 := by
          have h1 := transMap_hasFDerivWithinAt B2p.he B2.he ⟨hxB2p, hxB2⟩
          have hid0 : HasFDerivWithinAt (id : E2 → E2) (ContinuousLinearMap.id ℝ E2) (range (𝓡∂ 2)) (B2p.e.extend (𝓡∂ 2) x) :=
            hasFDerivWithinAt_id _ _
          have hev : transMap B2p.e B2.e =ᶠ[𝓝[range (𝓡∂ 2)] (B2p.e.extend (𝓡∂ 2) x)] id := by
            filter_upwards [transMap_nhdsWithin ⟨hxB2p, hxB2⟩] with v hv
            rcases hv.2 with ⟨p, rfl⟩
            have hp : p ∈ (B2p.e.symm.trans B2.e).source := by
              have h := hv.1; change (𝓡∂ 2).symm ((𝓡∂ 2) p) ∈ (B2p.e.symm.trans B2.e).source at h; rwa [(𝓡∂ 2).left_inv] at h
            change (B2.e (B2p.e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) p)))).1 = p.1
            rw [(𝓡∂ 2).left_inv]; change (B2p.e (B2p.e.symm p)).1 = p.1; rw [B2p.e.right_inv hp.1]
          have h1' := h1.congr_of_eventuallyEq hev.symm (by
            change (B2p.e x).1 = (B2.e (B2p.e.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (B2p.e x))))).1
            rw [(𝓡∂ 2).left_inv, B2p.e.left_inv hxB2p]; rfl)
          exact (modelWithCornersEuclideanHalfSpace 2 |>.uniqueDiffOn _ (mem_range_self _)).eq h1' hid0
        rw [hid, ContinuousLinearMap.id_comp] at h2; exact h2
      rw [← hcomp]
      change 0 < ((transDeriv B2p.e (B2p.e ≫ₕ flipXY B2p.b) x ∘SL transDeriv B1.e B2p.e x) (mkE2 1 0)).ofLp 0
      rw [hfl, hB2p_eq]
      change (-(transDeriv B1.e B2.e x (mkE2 1 0))) 0 > 0
      change -((transDeriv B1.e B2.e x (mkE2 1 0)) 0) > 0
      linarith
    obtain ⟨B1f, hxB1f, hB1f_2, hB1f_1, heq1f, hsymm1f⟩ := B1.exists_shrink_subset hxB1 B2f.e.open_source hxB2f
    -- Shrink δ2 around tT so T.toFun (s, g 0) stays in B2.e.source!
    have hT0_cont : ContinuousOn (fun s => T.toFun (s, g 0)) (Icc T.a T.b) :=
      T.hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, trivial⟩)
    have hnhT := (hT0_cont.continuousWithinAt (Ioo_subset_Icc_self htT)).preimage_mem_nhdsWithin
      (B2.e.open_source.mem_nhds (by rw [hx_eq]; exact hxB2))
    obtain ⟨δ2a, hδ2apos, hδ2a⟩ := Metric.mem_nhdsWithin_iff.mp hnhT
    let δ2' := min (min δ2 δ2a / 2) (min (tT - T.a) (T.b - tT) / 2)
    have hδ2'pos : 0 < δ2' := lt_min (by have := lt_min hδ2pos hδ2apos; linarith)
      (by have := lt_min (sub_pos.mpr htT.1) (sub_pos.mpr htT.2); linarith)
    have hI2'_sub : Icc (tT - δ2') (tT + δ2') ⊆ Icc T.a T.b ∩ Ioo (tT - δ2) (tT + δ2) := by
      intro s hs
      have h1 : δ2' ≤ (tT - T.a) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have h2 : δ2' ≤ (T.b - tT) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      have h3 : δ2' ≤ δ2 / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hI2'_in_B2 : ∀ s ∈ Icc (tT - δ2') (tT + δ2'), T.toFun (s, g 0) ∈ B2.e.source := by
      intro s hs
      have h3 : δ2' ≤ δ2a / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      exact hδ2a ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2], (hI2'_sub hs).1⟩
    let φT (s : ℝ) : ℝ := (B2.e (T.toFun (s, g 0))).1 0
    have hφT_cont : ContinuousOn φT (Icc (tT - δ2') (tT + δ2')) :=
      (continuous_H2_coord 0).comp_continuousOn
        (B2.e.continuousOn.comp (hT0_cont.mono fun s hs => (hI2'_sub hs).1) hI2'_in_B2)
    have hφT_mono : StrictMonoOn φT (Icc (tT - δ2') (tT + δ2')) := by
      intro s1 hs1 s2 hs2 h12
      dsimp only [φT]; rw [heq2, heq2]
      exact hδ2_mono (hI2'_sub hs1) (hI2'_sub hs2) h12
    have hφT_lo : φT (tT - δ2') < (B2.e x).1 0 := by
      have : φT tT = (B2.e x).1 0 := by dsimp [φT]; rw [hx_eq]
      rw [← this]; exact hφT_mono (left_mem_Icc.mpr (by linarith)) ⟨by linarith, by linarith⟩ (by linarith)
    have hφT_hi : (B2.e x).1 0 < φT (tT + δ2') := by
      have : φT tT = (B2.e x).1 0 := by dsimp [φT]; rw [hx_eq]
      rw [← this]; exact hφT_mono ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr (by linarith)) (by linarith)
    -- Pick t ≠ tC in Icc c1 c2 close to tC so C.toFun (t, 0) ∈ B1f.e.source and (B2.e (C.toFun (t, 0))).1 0 ∈ (φT(tT-δ2'), φT(tT+δ2'))!
    have hnhC1 := (hC0_cont.continuousWithinAt htC).preimage_mem_nhdsWithin (B1f.e.open_source.mem_nhds hxB1f)
    have hB2C_cont : ContinuousWithinAt (fun t => (B2.e (C.toFun (t, 0))).1 0) (Icc C.a C.b) tC := by
      have h1 : ContinuousAt (fun y : M => (B2.e y).1 0) (C.toFun (tC, 0)) :=
        ((continuous_H2_coord 0).comp_continuousOn B2.e.continuousOn).continuousAt (B2.e.open_source.mem_nhds hxB2)
      exact h1.comp_continuousWithinAt (f := fun t => C.toFun (t, 0)) (hC0_cont.continuousWithinAt htC)
    have hnhC2 := hB2C_cont.preimage_mem_nhdsWithin (isOpen_Ioo.mem_nhds ⟨hφT_lo, hφT_hi⟩)
    obtain ⟨δC, hδCpos, hδC⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hnhC1 hnhC2)
    have hex_t : ∃ t ∈ Icc c1 c2, t ≠ tC ∧ |t - tC| < min δ1 δC := by
      rcases lt_or_eq_of_le hc1_le with hlt | heq
      · refine ⟨tC - min ((tC - c1) / 2) (min δ1 δC / 2), ?_, ?_, ?_⟩
        · have hm1 : min ((tC - c1) / 2) (min δ1 δC / 2) ≤ (tC - c1) / 2 := min_le_left _ _
          have hmpos : 0 < min ((tC - c1) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          exact ⟨by linarith, by linarith⟩
        · have hmpos : 0 < min ((tC - c1) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          linarith
        · have hm2 : min ((tC - c1) / 2) (min δ1 δC / 2) ≤ min δ1 δC / 2 := min_le_right _ _
          have hmpos : 0 < min ((tC - c1) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          rw [abs_lt]; constructor <;> linarith
      · have hlt : tC < c2 := by linarith
        refine ⟨tC + min ((c2 - tC) / 2) (min δ1 δC / 2), ?_, ?_, ?_⟩
        · have hm1 : min ((c2 - tC) / 2) (min δ1 δC / 2) ≤ (c2 - tC) / 2 := min_le_left _ _
          have hmpos : 0 < min ((c2 - tC) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          exact ⟨by linarith, by linarith⟩
        · have hmpos : 0 < min ((c2 - tC) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          linarith
        · have hm2 : min ((c2 - tC) / 2) (min δ1 δC / 2) ≤ min δ1 δC / 2 := min_le_right _ _
          have hmpos : 0 < min ((c2 - tC) / 2) (min δ1 δC / 2) := lt_min (by linarith) (by have := lt_min hδ1pos hδCpos; linarith)
          rw [abs_lt]; constructor <;> linarith
    obtain ⟨t, htI, htne, htdist⟩ := hex_t
    have ht_ballC : t ∈ Metric.ball tC δC := by
      rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le htdist (min_le_right _ _)
    have ht_prop := hδC ⟨ht_ballC, hsub_C htI⟩
    have ht_in_B1f : C.toFun (t, 0) ∈ B1f.e.source := ht_prop.1
    have ht_in_B2 : C.toFun (t, 0) ∈ B2.e.source := (by rw [hB2f_src] at hB1f_2; exact (hB1f_2 ht_in_B1f).1)
    have ht_u2_Ioo : (B2.e (C.toFun (t, 0))).1 0 ∈ Ioo (φT (tT - δ2')) (φT (tT + δ2')) := ht_prop.2
    obtain ⟨s, hsI, hsEq⟩ := intermediate_value_Icc (by linarith : tT - δ2' ≤ tT + δ2') hφT_cont (Ioo_subset_Icc_self ht_u2_Ioo)
    have hrs : r (T.toFun (s, g 0)) (C.toFun (t, 0)) :=
      B2.hplaque _ (hI2'_in_B2 s hsI) _ ht_in_B2 hsEq
    have hs_eq_η : s = η t := by
      have hr1 : r (T.toFun (s, 0)) (T.toFun (η t, 0)) :=
        Setoid.trans (Setoid.trans ((T.hleaf s (hI2'_sub hsI).1 0 _).mpr ⟨g 0, rfl⟩) hrs) (hη_prop t htI).2
      obtain ⟨θ', hθ'⟩ := (T.hleaf s (hI2'_sub hsI).1 0 _).mp hr1
      exact (Prod.mk.inj (T.hinj ⟨(hI2'_sub hsI).1, trivial⟩ ⟨Ioo_subset_Icc_self (hη_prop t htI).1, trivial⟩ hθ')).1
    subst hs_eq_η
    have ht_in_δ1 : t ∈ Icc C.a C.b ∩ Ioo (tC - δ1) (tC + δ1) :=
      ⟨hsub_C htI, abs_lt.mp (lt_of_lt_of_le htdist (min_le_left _ _)) |> fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have htC_in_δ1 : tC ∈ Icc C.a C.b ∩ Ioo (tC - δ1) (tC + δ1) := ⟨htC, ⟨by linarith, by linarith⟩⟩
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hB1_lt : (B1.e (C.toFun (t, 0))).1 0 < (B1.e x).1 0 := hδ1_mono ht_in_δ1 htC_in_δ1 hlt
      have hB2f_lt := transMap_fst_strictMono_of_pos hA_sub hA_cov hLeaf B1 B2f B1f hB1f_1 hB1f_2 heq1f hsymm1f hxB1f hdu_f_pos ht_in_B1f hxB1f hB1_lt
      rw [hB2f_u _ (by rw [← hB2f_src]; exact hB1f_2 ht_in_B1f), hB2f_u _ hxB2p] at hB2f_lt
      have hη_lt : η t < tT := hη_tC ▸ hη_mono htI ⟨hc1_le, hc2_ge⟩ hlt
      have hφ_lt : φT (η t) < φT tT := hφT_mono hsI ⟨by linarith, by linarith⟩ hη_lt
      have hφ_tT : φT tT = (B2.e x).1 0 := by dsimp [φT]; rw [hx_eq]
      linarith
    · have hB1_lt : (B1.e x).1 0 < (B1.e (C.toFun (t, 0))).1 0 := hδ1_mono htC_in_δ1 ht_in_δ1 hgt
      have hB2f_lt := transMap_fst_strictMono_of_pos hA_sub hA_cov hLeaf B1 B2f B1f hB1f_1 hB1f_2 heq1f hsymm1f hxB1f hdu_f_pos hxB1f ht_in_B1f hB1_lt
      rw [hB2f_u _ hxB2p, hB2f_u _ (by rw [← hB2f_src]; exact hB1f_2 ht_in_B1f)] at hB2f_lt
      have hη_gt : tT < η t := hη_tC ▸ hη_mono ⟨hc1_le, hc2_ge⟩ htI hgt
      have hφ_gt : φT tT < φT (η t) := hφT_mono ⟨by linarith, by linarith⟩ hsI hη_gt
      have hφ_tT : φT tT = (B2.e x).1 0 := by dsimp [φT]; rw [hx_eq]
      linarith
  -- Now 0 < ∂_u T_0 at x → lift g locally to a strictly increasing ℓ near 0, then apply oriPres_of_local_strictMono!
  obtain ⟨B1', hxB1', hB1'_2, hB1'_1, heq1', hsymm1'⟩ := B1.exists_shrink_subset hxB1 B2.e.open_source hxB2
  have hT_v_mono := (strictMono_transMap_on_shrink hA_sub hA_cov hLeaf B1 B2 B1' hB1'_1 hB1'_2 heq1' hsymm1' hxB1' hdu_pos).1
    ((B1.e x).1 0) (B1.e x).2 (by have h := B1'.e.map_source hxB1'; rw [B1'.htarget, heq1'] at h; exact h.1)
  -- Continuous & StrictMonoOn fiber maps f1 (from C near u1_0) and f2 (from T near u2_0) in B2's v-coordinate!
  have hCθ_cont : Continuous (fun s : ℝ => C.toFun (tC, (s : S1))) :=
    C.hcont.comp_continuous (continuous_const.prodMk continuous_quot_mk) (fun _ => ⟨htC, trivial⟩)
  have hTθ_cont : Continuous (fun r : ℝ => T.toFun (tT, (r : S1))) :=
    T.hcont.comp_continuous (continuous_const.prodMk continuous_quot_mk) (fun _ => ⟨Ioo_subset_Icc_self htT, trivial⟩)
  have hnh_s1 := hCθ_cont.continuousAt.preimage_mem_nhds (B1'.e.open_source.mem_nhds (by
    change C.toFun (tC, (u1_0 : S1)) ∈ B1'.e.source; rw [hu1_0]; exact hxB1'))
  obtain ⟨ε1a, hε1apos, hε1a⟩ := Metric.mem_nhds_iff.mp hnh_s1
  have hnh_s2 := hTθ_cont.continuousAt.preimage_mem_nhds (B2.e.open_source.mem_nhds (by
    change T.toFun (tT, (u2_0 : S1)) ∈ B2.e.source; rw [hu2_0, hx_eq]; exact hxB2))
  obtain ⟨ε2a, hε2apos, hε2a⟩ := Metric.mem_nhds_iff.mp hnh_s2
  let ε1' := min ε1 ε1a
  let ε2' := min ε2 ε2a / 2
  have hε1'pos : 0 < ε1' := lt_min hε1pos hε1apos
  have hε2'pos : 0 < ε2' := by dsimp [ε2']; have := lt_min hε2pos hε2apos; linarith
  let f1 (s : ℝ) : ℝ := (B2.e (C.toFun (tC, (s : S1)))).1 1
  let f2 (r : ℝ) : ℝ := (B2.e (T.toFun (tT, (r : S1)))).1 1
  have hf1_in_B1' : ∀ s ∈ Ioo (u1_0 - ε1') (u1_0 + ε1'), C.toFun (tC, (s : S1)) ∈ B1'.e.source := fun s hs =>
    hε1a (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : ε1' ≤ ε1a := min_le_right _ _; constructor <;> linarith [hs.1, hs.2])
  have hf2_in_B2 : ∀ r ∈ Icc (u2_0 - ε2') (u2_0 + ε2'), T.toFun (tT, (r : S1)) ∈ B2.e.source := fun r hr =>
    hε2a (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : ε2' ≤ ε2a / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num); constructor <;> linarith [hr.1, hr.2])
  have hf1_cont : ContinuousOn f1 (Ioo (u1_0 - ε1') (u1_0 + ε1')) :=
    (continuous_H2_coord 1).comp_continuousOn (B2.e.continuousOn.comp hCθ_cont.continuousOn fun s hs => hB1'_2 (hf1_in_B1' s hs))
  have hf2_cont : ContinuousOn f2 (Icc (u2_0 - ε2') (u2_0 + ε2')) :=
    (continuous_H2_coord 1).comp_continuousOn (B2.e.continuousOn.comp hTθ_cont.continuousOn hf2_in_B2)
  have hf2_mono : StrictMonoOn f2 (Icc (u2_0 - ε2') (u2_0 + ε2')) := by
    intro r1 hr1 r2 hr2 h12
    dsimp only [f2]; rw [heq2, heq2]
    have hε2'le : ε2' < ε2 := lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (half_lt_self hε2pos)
    exact hε2_mono ⟨by linarith [hr1.1], by linarith [hr1.2]⟩ ⟨by linarith [hr2.1], by linarith [hr2.2]⟩ h12
  -- Show f1 is StrictMonoOn on Ioo (u1_0 - ε1') (u1_0 + ε1')!
  -- Wait: on Ioo (u1_0 - ε1') (u1_0 + ε1'), C.toFun (tC, (s : S1)) is on Leaf x in B1',
  -- so its first coordinate in B1 is constant = (B1.e x).1 0 (by shrinking B1' to single-plaque? Even simpler:
  -- on the connected interval, u ↦ (B1.e (C.toFun (tC, (s : S1)))).1 0 is continuous into discrete_leaf_uCoords!).
  obtain ⟨B1s, hxB1s, hB1s_sub, heq1s, _, hsing1s⟩ := exists_single_plaque_FBox hLeaf B1' hxB1'
  have hnh_s1s := hCθ_cont.continuousAt.preimage_mem_nhds (B1s.e.open_source.mem_nhds (by
    change C.toFun (tC, (u1_0 : S1)) ∈ B1s.e.source; rw [hu1_0]; exact hxB1s))
  obtain ⟨ε1b, hε1bpos, hε1b⟩ := Metric.mem_nhds_iff.mp hnh_s1s
  let ε1s := min ε1' ε1b
  have hε1spos : 0 < ε1s := lt_min hε1'pos hε1bpos
  have hf1_mono : StrictMonoOn f1 (Ioo (u1_0 - ε1s) (u1_0 + ε1s)) := by
    intro s1 hs1 s2 hs2 h12
    have h1s : C.toFun (tC, (s1 : S1)) ∈ B1s.e.source :=
      hε1b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : ε1s ≤ ε1b := min_le_right _ _; constructor <;> linarith [hs1.1, hs1.2])
    have h2s : C.toFun (tC, (s2 : S1)) ∈ B1s.e.source :=
      hε1b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : ε1s ≤ ε1b := min_le_right _ _; constructor <;> linarith [hs2.1, hs2.2])
    have hu1_eq : (B1.e (C.toFun (tC, (s1 : S1)))).1 0 = (B1.e x).1 0 := by
      have hr : r x (C.toFun (tC, (s1 : S1))) := (C.hleaf tC htC 0 _).mpr ⟨(s1 : S1), rfl⟩
      have := (hsing1s _ h1s).mp hr; rwa [heq1s, heq1', heq1s, heq1'] at this
    have hu2_eq : (B1.e (C.toFun (tC, (s2 : S1)))).1 0 = (B1.e x).1 0 := by
      have hr : r x (C.toFun (tC, (s2 : S1))) := (C.hleaf tC htC 0 _).mpr ⟨(s2 : S1), rfl⟩
      have := (hsing1s _ h2s).mp hr; rwa [heq1s, heq1', heq1s, heq1'] at this
    have hε1s_le : ε1s ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
    have hv12 : (B1.e (C.toFun (tC, (s1 : S1)))).1 1 < (B1.e (C.toFun (tC, (s2 : S1)))).1 1 :=
      hε1_mono ⟨by linarith [hs1.1], by linarith [hs1.2]⟩ ⟨by linarith [hs2.1], by linarith [hs2.2]⟩ h12
    have h1t := B1'.e.map_source (hB1s_sub h1s); rw [B1'.htarget, heq1'] at h1t
    have h2t := B1'.e.map_source (hB1s_sub h2s); rw [B1'.htarget, heq1'] at h2t
    have hTlt := hT_v_mono h1t.2 h2t.2 hv12
    have hsym1 : (𝓡∂ 2).symm (mkE2 ((B1.e x).1 0) ((B1.e (C.toFun (tC, (s1 : S1)))).1 1)) = B1.e (C.toFun (tC, (s1 : S1))) := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (B1.e x).2, hu1_eq]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply]
    have hsym2 : (𝓡∂ 2).symm (mkE2 ((B1.e x).1 0) ((B1.e (C.toFun (tC, (s2 : S1)))).1 1)) = B1.e (C.toFun (tC, (s2 : S1))) := by
      ext i; fin_cases i
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (B1.e x).2, hu2_eq]
      · simp [modelWithCornersEuclideanHalfSpace_symm_apply]
    change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 ((B1.e x).1 0) ((B1.e (C.toFun (tC, (s1 : S1)))).1 1))))).1 1 <
      (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 ((B1.e x).1 0) ((B1.e (C.toFun (tC, (s2 : S1)))).1 1))))).1 1 at hTlt
    rwa [hsym1, hsym2, B1.e.left_inv (hB1'_1 (hB1s_sub h1s)), B1.e.left_inv (hB1'_1 (hB1s_sub h2s))] at hTlt
  -- Invert f2 on Icc (u2_0 - ε2') (u2_0 + ε2') and define local lift ℓ on Ioo (u1_0 - ε'') (u1_0 + ε'')!
  let I2 := Icc (u2_0 - ε2') (u2_0 + ε2')
  let J2 := Icc (f2 (u2_0 - ε2')) (f2 (u2_0 + ε2'))
  have hf2_maps : ∀ r ∈ I2, f2 r ∈ J2 := fun r hr =>
    ⟨by rcases eq_or_lt_of_le hr.1 with rfl | h; exact le_rfl; exact (hf2_mono (left_mem_Icc.mpr (by linarith)) hr h).le,
      by rcases eq_or_lt_of_le hr.2 with rfl | h; exact le_rfl; exact (hf2_mono hr (right_mem_Icc.mpr (by linarith)) h).le⟩
  let f2Sub : I2 → J2 := fun r => ⟨f2 r.1, hf2_maps r.1 r.2⟩
  have hf2Sub_bij : Function.Bijective f2Sub := by
    refine ⟨fun r1 r2 hEq => Subtype.ext (hf2_mono.injOn r1.2 r2.2 (congrArg Subtype.val hEq)), ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by linarith : u2_0 - ε2' ≤ u2_0 + ε2') hf2_cont hv
    exact ⟨⟨r, hr⟩, Subtype.ext hfr⟩
  let e2 : I2 ≃ₜ J2 := (Continuous.subtype_mk (hf2_cont.comp_continuous continuous_subtype_val fun r => r.2) _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f2Sub hf2Sub_bij)
  have hf1_at_u1 : f1 u1_0 = f2 u2_0 := by dsimp [f1, f2]; rw [hu1_0, hu2_0, hx_eq]
  have hf1_in_J2oo : f1 u1_0 ∈ Ioo (f2 (u2_0 - ε2')) (f2 (u2_0 + ε2')) := by
    rw [hf1_at_u1]
    exact ⟨hf2_mono (left_mem_Icc.mpr (by linarith)) ⟨by linarith, by linarith⟩ (by linarith),
      hf2_mono ⟨by linarith, by linarith⟩ (right_mem_Icc.mpr (by linarith)) (by linarith)⟩
  have hnh_f1 := (hf1_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds hf1_in_J2oo)
  obtain ⟨ε1c, hε1cpos, hε1c⟩ := Metric.mem_nhds_iff.mp hnh_f1
  let ε'' := min ε1s ε1c
  have hε''pos : 0 < ε'' := lt_min hε1spos hε1cpos
  let ℓ : ℝ → ℝ := fun s => if h : f1 s ∈ J2 then (e2.symm ⟨f1 s, h⟩).1 else u2_0
  have hℓ_in_J2 : ∀ s ∈ Ioo (u1_0 - ε'') (u1_0 + ε''), f1 s ∈ J2 := fun s hs =>
    Ioo_subset_Icc_self (hε1c (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : ε'' ≤ ε1c := min_le_right _ _; constructor <;> linarith [hs.1, hs.2]))
  have hℓ_f2 : ∀ s ∈ Ioo (u1_0 - ε'') (u1_0 + ε''), ℓ s ∈ I2 ∧ f2 (ℓ s) = f1 s := fun s hs => by
    have hJ := hℓ_in_J2 s hs
    dsimp only [ℓ]; rw [dif_pos hJ]
    exact ⟨(e2.symm ⟨f1 s, hJ⟩).2, congrArg Subtype.val (e2.apply_symm_apply ⟨f1 s, hJ⟩)⟩
  have hℓ_cont : ContinuousOn ℓ (Ioo (u1_0 - ε'') (u1_0 + ε'')) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let mJ : Ioo (u1_0 - ε'') (u1_0 + ε'') → J2 := fun s => ⟨f1 s.1, hℓ_in_J2 s.1 s.2⟩
    have hmJ_cont : Continuous mJ :=
      Continuous.subtype_mk ((hf1_cont.mono fun s hs => by
        have : ε'' ≤ ε1' := (min_le_left _ _).trans (min_le_left _ _)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp_continuous continuous_subtype_val fun s => s.2) _
    have hcomp : (Ioo (u1_0 - ε'') (u1_0 + ε'')).domRestrict ℓ = fun s => (e2.symm (mJ s)).1 := by
      ext s; dsimp only [Set.domRestrict, ℓ, mJ]; rw [dif_pos]
    rw [hcomp]
    exact continuous_subtype_val.comp (e2.symm.continuous.comp hmJ_cont)
  have hℓ_mono : StrictMonoOn ℓ (Ioo (u1_0 - ε'') (u1_0 + ε'')) := by
    intro s1 hs1 s2 hs2 h12
    have hε''le : ε'' ≤ ε1s := min_le_left _ _
    have hf1_lt : f1 s1 < f1 s2 :=
      hf1_mono ⟨by linarith [hs1.1], by linarith [hs1.2]⟩ ⟨by linarith [hs2.1], by linarith [hs2.2]⟩ h12
    rw [← (hℓ_f2 s1 hs1).2, ← (hℓ_f2 s2 hs2).2] at hf1_lt
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hf1_lt; exact lt_irrefl _ hf1_lt
    · exact lt_asymm hf1_lt (hf2_mono (hℓ_f2 s2 hs2).1 (hℓ_f2 s1 hs1).1 hgt)
  have hℓ_coe : ∀ s ∈ Ioo (u1_0 - ε'') (u1_0 + ε''), (ℓ s : S1) = g (s : S1) := by
    intro s hs
    have hε''le : ε'' ≤ ε1' := (min_le_left _ _).trans (min_le_left _ _)
    have hCs_B2 : C.toFun (tC, (s : S1)) ∈ B2.e.source :=
      hB1'_2 (hf1_in_B1' s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hTs_B2 : T.toFun (tT, (ℓ s : S1)) ∈ B2.e.source := hf2_in_B2 (ℓ s) (hℓ_f2 s hs).1
    have huC : (B2.e (C.toFun (tC, (s : S1)))).1 0 = (B2.e x).1 0 :=
      (hsing2 _ hCs_B2).mp ((C.hleaf tC htC 0 _).mpr ⟨(s : S1), rfl⟩)
    have huT : (B2.e (T.toFun (tT, (ℓ s : S1)))).1 0 = (B2.e x).1 0 :=
      (hsing2 _ hTs_B2).mp (Setoid.trans hrel ((T.hleaf tT (Ioo_subset_Icc_self htT) 0 _).mpr ⟨(ℓ s : S1), rfl⟩))
    have hB2_eq : B2.e (T.toFun (tT, (ℓ s : S1))) = B2.e (C.toFun (tC, (s : S1))) := by
      ext i; fin_cases i
      · exact huT.trans huC.symm
      · exact (hℓ_f2 s hs).2
    have hM_eq : T.toFun (tT, (ℓ s : S1)) = C.toFun (tC, (s : S1)) := B2.e.injOn hTs_B2 hCs_B2 hB2_eq
    rw [← hg (s : S1)] at hM_eq
    exact (Prod.mk.inj (T.hinj ⟨Ioo_subset_Icc_self htT, trivial⟩ ⟨Ioo_subset_Icc_self htT, trivial⟩ hM_eq)).2
  exact oriPres_of_local_strictMono g (by linarith : u1_0 - ε'' < u1_0 + ε'') ℓ hℓ_cont hℓ_mono hℓ_coe

/-- Restrict an `OrientedCyl` to a subinterval `[a', b'] ⊆ [C.a, C.b]`. -/
noncomputable def OrientedCyl.restrict {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (C : OrientedCyl A r) {a' b' : ℝ} (hab' : a' < b') (ha : C.a ≤ a') (hb : b' ≤ C.b)
    (hlb : Bool) (hrb : Bool)
    (hlb_iff : hlb = true ↔ C.leftBdy = true ∧ a' = C.a)
    (hrb_iff : hrb = true ↔ C.rightBdy = true ∧ b' = C.b) : OrientedCyl A r where
  a := a'
  b := b'
  hab := hab'
  leftBdy := hlb
  rightBdy := hrb
  toFun := C.toFun
  hcont := C.hcont.mono (prod_mono (Icc_subset_Icc ha hb) Subset.rfl)
  hinj := C.hinj.mono (prod_mono (Icc_subset_Icc ha hb) Subset.rfl)
  hleaf := fun t ht θ y => C.hleaf t (Icc_subset_Icc ha hb ht) θ y
  hopen_int := by
    have hdiff : C.toFun '' (Ioo a' b' ×ˢ univ) =
        (C.toFun '' (Ioo C.a C.b ×ˢ univ)) \
          (C.toFun '' ((Icc C.a a' ∪ Icc b' C.b) ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        refine ⟨⟨(t, θ), ⟨⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩, trivial⟩, rfl⟩, ?_⟩
        rintro ⟨⟨t', θ'⟩, ⟨ht', _⟩, hEq⟩
        have ht_eq : t' = t := (Prod.mk.inj (C.hinj ⟨by rcases ht' with h | h <;> exact ⟨by linarith [h.1, ha, hab'], by linarith [h.2, hb, hab']⟩, trivial⟩
          ⟨Icc_subset_Icc ha hb (Ioo_subset_Icc_self ht), trivial⟩ hEq)).1
        subst ht_eq; rcases ht' with h | h <;> linarith [h.1, h.2, ht.1, ht.2]
      · rintro ⟨⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩, hnot⟩
        refine ⟨(t, θ), ⟨⟨?_, ?_⟩, trivial⟩, rfl⟩
        · by_contra hle; push Not at hle
          exact hnot ⟨(t, θ), ⟨Or.inl ⟨ht.1.le, hle⟩, trivial⟩, rfl⟩
        · by_contra hge; push Not at hge
          exact hnot ⟨(t, θ), ⟨Or.inr ⟨hge, ht.2.le⟩, trivial⟩, rfl⟩
    rw [hdiff]
    have hcomp : IsCompact (C.toFun '' ((Icc C.a a' ∪ Icc b' C.b) ×ˢ univ)) :=
      ((isCompact_Icc.union isCompact_Icc).prod isCompact_univ).image_of_continuousOn
        (C.hcont.mono (prod_mono (union_subset (Icc_subset_Icc_right (hab'.le.trans hb)) (Icc_subset_Icc_left (ha.trans hab'.le))) Subset.rfl))
    exact C.hopen_int.sdiff hcomp.isClosed
  hopen_left := fun h => by
    obtain ⟨hClb, rfl⟩ := hlb_iff.mp h
    have hdiff : C.toFun '' (Ico C.a b' ×ˢ univ) =
        (C.toFun '' (Ico C.a C.b ×ˢ univ)) \ (C.toFun '' (Icc b' C.b ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        refine ⟨⟨(t, θ), ⟨⟨ht.1, lt_of_lt_of_le ht.2 hb⟩, trivial⟩, rfl⟩, ?_⟩
        rintro ⟨⟨t', θ'⟩, ⟨ht', _⟩, hEq⟩
        have ht_eq : t' = t := (Prod.mk.inj (C.hinj ⟨⟨ha.trans (hab'.le.trans ht'.1), ht'.2⟩, trivial⟩
          ⟨⟨ht.1, ht.2.le.trans hb⟩, trivial⟩ hEq)).1
        linarith [ht.2, ht'.1]
      · rintro ⟨⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩, hnot⟩
        refine ⟨(t, θ), ⟨⟨ht.1, ?_⟩, trivial⟩, rfl⟩
        by_contra hge; push Not at hge
        exact hnot ⟨(t, θ), ⟨⟨hge, ht.2.le⟩, trivial⟩, rfl⟩
    rw [hdiff]
    have hcomp : IsCompact (C.toFun '' (Icc b' C.b ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (C.hcont.mono (prod_mono (Icc_subset_Icc_left (ha.trans hab'.le)) Subset.rfl))
    exact (C.hopen_left hClb).sdiff hcomp.isClosed
  hopen_right := fun h => by
    obtain ⟨hCrb, rfl⟩ := hrb_iff.mp h
    have hdiff : C.toFun '' (Ioc a' C.b ×ˢ univ) =
        (C.toFun '' (Ioc C.a C.b ×ˢ univ)) \ (C.toFun '' (Icc C.a a' ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        refine ⟨⟨(t, θ), ⟨⟨lt_of_le_of_lt ha ht.1, ht.2⟩, trivial⟩, rfl⟩, ?_⟩
        rintro ⟨⟨t', θ'⟩, ⟨ht', _⟩, hEq⟩
        have ht_eq : t' = t := (Prod.mk.inj (C.hinj ⟨⟨ht'.1, ht'.2.trans (hab'.le.trans hb)⟩, trivial⟩
          ⟨⟨ha.trans ht.1.le, ht.2⟩, trivial⟩ hEq)).1
        linarith [ht.1, ht'.2]
      · rintro ⟨⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩, hnot⟩
        refine ⟨(t, θ), ⟨⟨?_, ht.2⟩, trivial⟩, rfl⟩
        by_contra hle; push Not at hle
        exact hnot ⟨(t, θ), ⟨⟨ht.1.le, hle⟩, trivial⟩, rfl⟩
    rw [hdiff]
    have hcomp : IsCompact (C.toFun '' (Icc C.a a' ×ˢ univ)) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (C.hcont.mono (prod_mono (Icc_subset_Icc_right (hab'.le.trans hb)) Subset.rfl))
    exact (C.hopen_right hCrb).sdiff hcomp.isClosed
  hbdy_iff := fun t ht θ => by
    rw [C.hbdy_iff t (Icc_subset_Icc ha hb ht) θ, hlb_iff, hrb_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨⟨h1, le_antisymm (h2 ▸ ht.1) ha⟩, h2.trans (le_antisymm (h2 ▸ ht.1) ha).symm⟩
      · right; exact ⟨⟨h1, le_antisymm hb (h2 ▸ ht.2)⟩, h2.trans (le_antisymm hb (h2 ▸ ht.2)).symm⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · left; exact ⟨h1, h3.trans h2⟩
      · right; exact ⟨h1, h3.trans h2⟩
  hpos := fun t ht hnb θ => by
    obtain ⟨B, hxB, ⟨δ, hδpos, hδ_in, hδ_mono⟩, hfib⟩ := C.hpos t (Icc_subset_Icc ha hb ht) hnb θ
    refine ⟨B, hxB, ⟨δ, hδpos, fun t' ht' => hδ_in t' ⟨Icc_subset_Icc ha hb ht'.1, ht'.2⟩,
      hδ_mono.mono (inter_subset_inter_left _ (Icc_subset_Icc ha hb))⟩, hfib⟩

-- Glue an `OrientedCyl` `T` onto the right end `C.b` of `C` up to `rEnd ∈ Ioc tT T.b`,
-- assuming `T` agrees with `C`'s transverse orientation at `C.b` and `T(Ioc tT rEnd × S1)` is
-- disjoint from `C(Icc C.a C.b × S1)`.
set_option maxHeartbeats 600000 in
lemma OrientedCyl.glueRight {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (C T : OrientedCyl A r) (hCrb : C.rightBdy = false)
    {tT rEnd : ℝ} (htT : tT ∈ Ioo T.a T.b) (hrEnd : rEnd ∈ Ioc tT T.b)
    (hrel : r (C.toFun (C.b, 0)) (T.toFun (tT, 0)))
    (hdir : ∃ δ > 0, ∀ t ∈ Icc C.a C.b, C.b - δ < t → t < C.b →
      ∃ s ∈ Ioo T.a tT, r (C.toFun (t, 0)) (T.toFun (s, 0)))
    (hdisj : ∀ s ∈ Ioc tT rEnd, ∀ t ∈ Icc C.a C.b, ¬ r (T.toFun (s, 0)) (C.toFun (t, 0))) :
    ∃ C' : OrientedCyl A r,
      C'.a = C.a ∧ C'.b = C.b + (rEnd - tT) ∧ C'.leftBdy = C.leftBdy ∧
      (C'.rightBdy = true ↔ T.rightBdy = true ∧ rEnd = T.b) ∧
      (∀ t ∈ Icc C.a C.b, ∀ θ : S1, C'.toFun (t, θ) = C.toFun (t, θ)) ∧
      (∀ s ∈ Icc tT rEnd, ∀ θ : S1, ∃ θ' : S1, C'.toFun (C.b + (s - tT), θ) = T.toFun (s, θ')) ∧
      C'.toFun '' (Icc C'.a C'.b ×ˢ univ) =
        (C.toFun '' (Icc C.a C.b ×ˢ univ)) ∪ (T.toFun '' (Icc tT rEnd ×ˢ univ)) := by
  classical
  have hnb_b : ¬ IsBdyPt A r (C.toFun (C.b, 0)) := by
    rw [C.hbdy_iff C.b (right_mem_Icc.mpr C.hab.le) 0]
    simp [hCrb, ne_of_gt C.hab]
  obtain ⟨c1, c2, η, g, hc12, htC_in, hsub_C, hc1_lt, _, hη_c, hη_tC, hη_prop, hg, hη_ma, hη_ori⟩ :=
    cyl_overlap_ori hA_sub hA_cov hA_pos hFol hLeaf C T (right_mem_Icc.mpr C.hab.le) hnb_b htT hrel
  have hη_mono : StrictMonoOn η (Icc c1 c2) := by
    rcases hη_ma with hm | ha
    · exact hm
    · exfalso
      obtain ⟨δd, hδdpos, hδd⟩ := hdir
      have hc1b : c1 < C.b := hc1_lt C.hab
      let t1 := max ((c1 + C.b) / 2) (C.b - δd / 2)
      have ht1_lt : t1 < C.b := max_lt (by linarith) (by linarith)
      have ht1_in : t1 ∈ Icc c1 c2 := ⟨le_trans (by linarith) (le_max_left _ _), ht1_lt.le.trans htC_in.2⟩
      obtain ⟨s, hs, hrs⟩ := hδd t1 (hsub_C ht1_in) (lt_of_lt_of_le (by linarith) (le_max_right _ _)) ht1_lt
      have hs_eq : s = η t1 := by
        have hr1 : r (T.toFun (s, 0)) (T.toFun (η t1, 0)) := Setoid.trans (Setoid.symm hrs) (hη_prop t1 ht1_in).2
        obtain ⟨θ', hθ'⟩ := (T.hleaf s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans htT.2⟩) 0 _).mp hr1
        exact (Prod.mk.inj (T.hinj ⟨Ioo_subset_Icc_self ⟨hs.1, hs.2.trans htT.2⟩, trivial⟩
          ⟨Ioo_subset_Icc_self (hη_prop t1 ht1_in).1, trivial⟩ hθ')).1
      have hgt : tT < η t1 := hη_tC ▸ ha ht1_in htC_in ht1_lt
      linarith [hs.2]
  have hg_ori : IsOriPres g := hη_ori hη_mono
  let T' : OrientedCyl A r := T.compOriPres g hg_ori
  have hT'a : T'.a = T.a := rfl
  have hT'b : T'.b = T.b := rfl
  have hT'_match : ∀ θ : S1, T'.toFun (tT, θ) = C.toFun (C.b, θ) := hg
  let b' := C.b + (rEnd - tT)
  have hbb' : C.b < b' := by dsimp [b']; linarith [hrEnd.1]
  let F : ℝ × S1 → M := fun p => if p.1 ≤ C.b then C.toFun p else T'.toFun (tT + (p.1 - C.b), p.2)
  have hF_left : ∀ t ≤ C.b, ∀ θ : S1, F (t, θ) = C.toFun (t, θ) := fun t ht θ => by
    dsimp only [F]; rw [if_pos ht]
  have hF_right : ∀ t ∈ Icc C.b b', ∀ θ : S1, F (t, θ) = T'.toFun (tT + (t - C.b), θ) := fun t ht θ => by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hF_left C.b le_rfl θ]; simp [hT'_match]
    · dsimp only [F]; rw [if_neg (not_le.mpr hgt)]
  have hF_cont : ContinuousOn F (Icc C.a b' ×ˢ univ) := by
    have hunion : Icc C.a b' ×ˢ (univ : Set S1) = (Icc C.a C.b ×ˢ univ) ∪ (Icc C.b b' ×ˢ univ) := by
      ext ⟨t, θ⟩; simp only [mem_prod, mem_Icc, mem_union, mem_univ, and_true]
      constructor
      · intro h; rcases le_total t C.b with h1 | h2
        · left; exact ⟨h.1, h1⟩
        · right; exact ⟨h2, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans hbb'.le⟩
        · exact ⟨C.hab.le.trans h.1, h.2⟩
    rw [hunion]
    have hc1 : ContinuousOn F (Icc C.a C.b ×ˢ univ) := C.hcont.congr fun p hp => hF_left p.1 hp.1.2 p.2
    have hc2 : ContinuousOn F (Icc C.b b' ×ˢ univ) :=
      (T'.hcont.comp ((continuous_const.add (continuous_fst.sub continuous_const)).prodMk continuous_snd).continuousOn
        (fun p hp => by
          refine ⟨?_, trivial⟩
          change tT + (p.1 - C.b) ∈ Icc T'.a T'.b
          rw [hT'a, hT'b]; dsimp [b'] at hp
          exact ⟨by linarith [htT.1, hp.1.1], by linarith [hrEnd.2, hp.1.2]⟩)).congr
        fun p hp => hF_right p.1 hp.1 p.2
    exact hc1.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  have hF_inj : InjOn F (Icc C.a b' ×ˢ univ) := by
    rintro ⟨t1, θ1⟩ ⟨ht1, _⟩ ⟨t2, θ2⟩ ⟨ht2, _⟩ hEq
    rcases le_total t1 C.b with h1 | h1 <;> rcases le_total t2 C.b with h2 | h2
    · rw [hF_left t1 h1, hF_left t2 h2] at hEq
      exact C.hinj ⟨⟨ht1.1, h1⟩, trivial⟩ ⟨⟨ht2.1, h2⟩, trivial⟩ hEq
    · rcases eq_or_lt_of_le h2 with rfl | h2gt
      · rw [hF_left t1 h1, hF_left C.b le_rfl] at hEq
        exact C.hinj ⟨⟨ht1.1, h1⟩, trivial⟩ ⟨right_mem_Icc.mpr C.hab.le, trivial⟩ hEq
      · exfalso
        rw [hF_left t1 h1, hF_right t2 ⟨h2, ht2.2⟩] at hEq
        have hs_mem : tT + (t2 - C.b) ∈ Ioc tT rEnd := ⟨by linarith, by dsimp [b'] at ht2; linarith [ht2.2]⟩
        have hr1 : r (T.toFun (tT + (t2 - C.b), 0)) (C.toFun (t1, 0)) := by
          have h1' : r (T.toFun (tT + (t2 - C.b), 0)) (T'.toFun (tT + (t2 - C.b), θ2)) :=
            (T.hleaf _ ⟨htT.1.le.trans hs_mem.1.le, hs_mem.2.trans hrEnd.2⟩ 0 _).mpr ⟨g θ2, rfl⟩
          have h2' : r (C.toFun (t1, θ1)) (C.toFun (t1, 0)) := (C.hleaf t1 ⟨ht1.1, h1⟩ θ1 _).mpr ⟨0, rfl⟩
          exact Setoid.trans h1' (hEq ▸ h2')
        exact hdisj _ hs_mem t1 ⟨ht1.1, h1⟩ hr1
    · rcases eq_or_lt_of_le h1 with rfl | h1gt
      · rw [hF_left C.b le_rfl, hF_left t2 h2] at hEq
        exact C.hinj ⟨right_mem_Icc.mpr C.hab.le, trivial⟩ ⟨⟨ht2.1, h2⟩, trivial⟩ hEq
      · exfalso
        rw [hF_right t1 ⟨h1, ht1.2⟩, hF_left t2 h2] at hEq
        have hs_mem : tT + (t1 - C.b) ∈ Ioc tT rEnd := ⟨by linarith, by dsimp [b'] at ht1; linarith [ht1.2]⟩
        have hr1 : r (T.toFun (tT + (t1 - C.b), 0)) (C.toFun (t2, 0)) := by
          have h1' : r (T.toFun (tT + (t1 - C.b), 0)) (T'.toFun (tT + (t1 - C.b), θ1)) :=
            (T.hleaf _ ⟨htT.1.le.trans hs_mem.1.le, hs_mem.2.trans hrEnd.2⟩ 0 _).mpr ⟨g θ1, rfl⟩
          have h2' : r (C.toFun (t2, θ2)) (C.toFun (t2, 0)) := (C.hleaf t2 ⟨ht2.1, h2⟩ θ2 _).mpr ⟨0, rfl⟩
          exact Setoid.trans h1' (hEq ▸ h2')
        exact hdisj _ hs_mem t2 ⟨ht2.1, h2⟩ hr1
    · rw [hF_right t1 ⟨h1, ht1.2⟩, hF_right t2 ⟨h2, ht2.2⟩] at hEq
      have hp := T'.hinj
        ⟨by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht1; linarith [hrEnd.2, ht1.2]⟩, trivial⟩
        ⟨by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht2; linarith [hrEnd.2, ht2.2]⟩, trivial⟩ hEq
      exact Prod.ext (by linarith [(Prod.mk.inj hp).1]) (Prod.mk.inj hp).2
  have hF_leaf : ∀ t ∈ Icc C.a b', ∀ θ : S1, ∀ y : M, r (F (t, θ)) y ↔ ∃ θ' : S1, F (t, θ') = y := by
    intro t ht θ y
    rcases le_total t C.b with hle | hge
    · simp only [hF_left t hle]; exact C.hleaf t ⟨ht.1, hle⟩ θ y
    · simp only [hF_right t ⟨hge, ht.2⟩]
      exact T'.hleaf (tT + (t - C.b)) (by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht; linarith [hrEnd.2, ht.2]⟩) θ y
  -- Openness of F '' (Ioo C.a b' ×ˢ univ)!
  have hF_open_int : IsOpen (F '' (Ioo C.a b' ×ˢ univ)) := by
    -- Pick a tiny open slice of T' around tT that sits inside F '' (Ioo C.a b' ×ˢ univ)!
    have hc1b : c1 < C.b := hc1_lt C.hab
    have hη_c1_lt : η c1 < tT := hη_tC ▸ hη_mono (left_mem_Icc.mpr hc12.le) htC_in hc1b
    let sLo := (η c1 + tT) / 2
    let sHi := (tT + rEnd) / 2
    have hTs_open : IsOpen (T'.toFun '' (Ioo sLo sHi ×ˢ univ)) := by
      let hTsub := T'.restrict (a' := sLo) (b' := sHi) (by dsimp [sLo, sHi]; linarith [hrEnd.1])
        (by rw [hT'a]; dsimp [sLo]; linarith [(hη_prop c1 (left_mem_Icc.mpr hc12.le)).1.1, htT.1])
        (by rw [hT'b]; dsimp [sHi]; linarith [hrEnd.2, htT.2]) false false
        (by simp; intro _ h; rw [hT'a] at h; dsimp [sLo] at h; linarith [(hη_prop c1 (left_mem_Icc.mpr hc12.le)).1.1, htT.1])
        (by simp; intro _ h; rw [hT'b] at h; dsimp [sHi] at h; linarith [hrEnd.1, hrEnd.2])
      exact hTsub.hopen_int
    have hTs_sub : T'.toFun '' (Ioo sLo sHi ×ˢ univ) ⊆ F '' (Ioo C.a b' ×ˢ univ) := by
      rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
      rcases lt_or_ge s tT with hlt | hge
      · have hs_in : s ∈ Icc (η c1) (η C.b) := ⟨by dsimp [sLo] at hs; linarith [hs.1], hη_tC.symm ▸ hlt.le⟩
        obtain ⟨t, htI, hηt⟩ := intermediate_value_Icc hc1b.le (hη_c.mono (Icc_subset_Icc_right htC_in.2)) hs_in
        have ht_oo : t ∈ Ioo C.a C.b := by
          refine ⟨lt_of_le_of_lt (hsub_C (left_mem_Icc.mpr hc12.le)).1 (lt_of_le_of_ne htI.1 ?_),
            lt_of_le_of_ne htI.2 ?_⟩
          · intro h; rw [← h] at hηt; dsimp [sLo] at hs; linarith [hs.1]
          · intro h; rw [h, hη_tC] at hηt; linarith
        have hr_ts : r (C.toFun (t, 0)) (T'.toFun (s, θ)) :=
          Setoid.trans (hη_prop t ⟨htI.1, htI.2.trans htC_in.2⟩).2
            (by rw [hηt]; exact (T.hleaf s ⟨by dsimp [sLo] at hs; linarith [(hη_prop c1 (left_mem_Icc.mpr hc12.le)).1.1, htT.1, hs.1],
              hlt.le.trans htT.2.le⟩ 0 _).mpr ⟨g θ, rfl⟩)
        obtain ⟨θ', hθ'⟩ := (C.hleaf t (Ioo_subset_Icc_self ht_oo) 0 _).mp hr_ts
        exact ⟨(t, θ'), ⟨⟨ht_oo.1, ht_oo.2.trans hbb'⟩, trivial⟩, (hF_left t ht_oo.2.le θ').trans hθ'⟩
      · refine ⟨(C.b + (s - tT), θ), ⟨⟨by linarith [C.hab], by dsimp [b', sHi] at hs ⊢; linarith [hs.2, hrEnd.1]⟩, trivial⟩, ?_⟩
        rw [hF_right (C.b + (s - tT)) ⟨by linarith, by dsimp [b', sHi] at hs ⊢; linarith [hs.2, hrEnd.1]⟩]
        simp
    have hleft_sub : C.toFun '' (Ioo C.a C.b ×ˢ univ) ⊆ F '' (Ioo C.a b' ×ˢ univ) := by
      rintro _ ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨(t, θ), ⟨⟨ht.1, ht.2.trans hbb'⟩, trivial⟩, hF_left t ht.2.le θ⟩
    have hright_open : IsOpen (T'.toFun '' (Ioo tT rEnd ×ˢ univ)) := by
      let hTr := T'.restrict (a' := tT) (b' := rEnd) hrEnd.1 (by rw [hT'a]; exact htT.1.le)
        (by rw [hT'b]; exact hrEnd.2) false (T'.rightBdy && decide (rEnd = T.b))
        (by simp; intro _ h; rw [hT'a] at h; linarith [htT.1])
        (by simp [T', hT'b])
      exact hTr.hopen_int
    have hright_sub : T'.toFun '' (Ioo tT rEnd ×ˢ univ) ⊆ F '' (Ioo C.a b' ×ˢ univ) := by
      rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
      refine ⟨(C.b + (s - tT), θ), ⟨⟨by linarith [C.hab, hs.1], by dsimp [b']; linarith [hs.2]⟩, trivial⟩, ?_⟩
      rw [hF_right (C.b + (s - tT)) ⟨by linarith [hs.1], by dsimp [b']; linarith [hs.2]⟩]
      simp
    have hunion_eq : F '' (Ioo C.a b' ×ˢ univ) =
        (C.toFun '' (Ioo C.a C.b ×ˢ univ)) ∪ (T'.toFun '' (Ioo sLo sHi ×ˢ univ)) ∪
          (T'.toFun '' (Ioo tT rEnd ×ˢ univ)) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        rcases lt_trichotomy t C.b with hlt | rfl | hgt
        · left; left; exact ⟨(t, θ), ⟨⟨ht.1, hlt⟩, trivial⟩, (hF_left t hlt.le θ).symm⟩
        · left; right
          refine ⟨(tT, θ), ⟨⟨by dsimp [sLo]; linarith, by dsimp [sHi]; linarith [hrEnd.1]⟩, trivial⟩, ?_⟩
          rw [hF_left C.b le_rfl θ]; exact hT'_match θ
        · right
          refine ⟨(tT + (t - C.b), θ), ⟨⟨by linarith, by dsimp [b'] at ht; linarith [ht.2]⟩, trivial⟩, ?_⟩
          exact (hF_right t ⟨hgt.le, ht.2.le⟩ θ).symm
      · exact union_subset (union_subset hleft_sub hTs_sub) hright_sub
    rw [hunion_eq]
    exact (C.hopen_int.union hTs_open).union hright_open
  have hF_open_left : C.leftBdy = true → IsOpen (F '' (Ico C.a b' ×ˢ univ)) := by
    intro hlb
    have heq : F '' (Ico C.a b' ×ˢ univ) = (C.toFun '' (Ico C.a C.b ×ˢ univ)) ∪ (F '' (Ioo C.a b' ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · left; exact ⟨(C.a, θ), ⟨left_mem_Ico.mpr C.hab, trivial⟩, (hF_left C.a C.hab.le θ).symm⟩
        · right; exact ⟨(t, θ), ⟨⟨hgt, ht.2⟩, trivial⟩, rfl⟩
      · rintro (⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩ | hy)
        · exact ⟨(t, θ), ⟨⟨ht.1, ht.2.trans hbb'⟩, trivial⟩, hF_left t ht.2.le θ⟩
        · exact image_mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl) hy
    rw [heq]; exact (C.hopen_left hlb).union hF_open_int
  let rb' : Bool := T.rightBdy && decide (rEnd = T.b)
  have hrb'_iff : rb' = true ↔ T.rightBdy = true ∧ rEnd = T.b := by
    simp [rb']
  have hF_open_right : rb' = true → IsOpen (F '' (Ioc C.a b' ×ˢ univ)) := by
    intro hrb
    obtain ⟨hTrb, hrEq⟩ := hrb'_iff.mp hrb
    have hTr_open : IsOpen (T'.toFun '' (Ioc tT rEnd ×ˢ univ)) := by
      let hTr := T'.restrict (a' := tT) (b' := rEnd) hrEnd.1 (by rw [hT'a]; exact htT.1.le)
        (by rw [hT'b]; exact hrEnd.2) false true
        (by simp; intro _ h; rw [hT'a] at h; linarith [htT.1])
        (by simp [T', OrientedCyl.compOriPres, hTrb, hrEq])
      exact hTr.hopen_right rfl
    have heq : F '' (Ioc C.a b' ×ˢ univ) = (F '' (Ioo C.a b' ×ˢ univ)) ∪ (T'.toFun '' (Ioc tT rEnd ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · left; exact ⟨(t, θ), ⟨⟨ht.1, hlt⟩, trivial⟩, rfl⟩
        · right
          refine ⟨(rEnd, θ), ⟨right_mem_Ioc.mpr hrEnd.1, trivial⟩, ?_⟩
          rw [hF_right b' ⟨hbb'.le, le_rfl⟩]; dsimp [b']; simp
      · rintro (hy | ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩)
        · exact image_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) hy
        · refine ⟨(C.b + (s - tT), θ), ⟨⟨by linarith [C.hab, hs.1], by dsimp [b']; linarith [hs.2]⟩, trivial⟩, ?_⟩
          rw [hF_right (C.b + (s - tT)) ⟨by linarith [hs.1], by dsimp [b']; linarith [hs.2]⟩]; simp
    rw [heq]; exact hF_open_int.union hTr_open
  have hF_bdy_iff : ∀ t ∈ Icc C.a b', ∀ θ : S1, IsBdyPt A r (F (t, θ)) ↔
      (C.leftBdy = true ∧ t = C.a) ∨ (rb' = true ∧ t = b') := by
    intro t ht θ
    rcases le_total t C.b with hle | hge
    · rw [hF_left t hle, C.hbdy_iff t ⟨ht.1, hle⟩ θ, hCrb]
      simp only [Bool.false_eq_true, false_and, or_false]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨_, hEq⟩)
        · exact h
        · linarith
    · rw [hF_right t ⟨hge, ht.2⟩, T'.hbdy_iff (tT + (t - C.b))
        (by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht; linarith [hrEnd.2, ht.2]⟩) θ]
      change (T.leftBdy = true ∧ tT + (t - C.b) = T.a) ∨ (T.rightBdy = true ∧ tT + (t - C.b) = T.b) ↔ _
      rw [hrb'_iff]
      constructor
      · rintro (⟨_, h1⟩ | ⟨h1, h2⟩)
        · exfalso; linarith [htT.1]
        · right; refine ⟨⟨h1, ?_⟩, ?_⟩
          · dsimp [b'] at ht; linarith [hrEnd.2, ht.2]
          · dsimp [b'] at ht ⊢; linarith [hrEnd.2, ht.2]
      · rintro (⟨_, h1⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exfalso; linarith [C.hab]
        · right; exact ⟨h1, by dsimp [b'] at h3; linarith⟩
  -- Positive orientation hpos on Icc C.a b'!
  have hF_pos : ∀ t ∈ Icc C.a b', ¬ IsBdyPt A r (F (t, 0)) → ∀ θ : S1,
      ∃ B : FBox A r, F (t, θ) ∈ B.e.source ∧
        (∃ δ > 0, (∀ t' ∈ Icc C.a b' ∩ Ioo (t - δ) (t + δ), F (t', θ) ∈ B.e.source) ∧
          StrictMonoOn (fun t' => (B.e (F (t', θ))).1 0) (Icc C.a b' ∩ Ioo (t - δ) (t + δ))) ∧
        (∃ (u0 : ℝ) (ε : ℝ), 0 < ε ∧ (u0 : S1) = θ ∧
          (∀ s ∈ Ioo (u0 - ε) (u0 + ε), F (t, (s : S1)) ∈ B.e.source) ∧
          StrictMonoOn (fun s : ℝ => (B.e (F (t, (s : S1)))).1 1) (Ioo (u0 - ε) (u0 + ε))) := by
    intro t ht hnb θ
    rcases lt_trichotomy t C.b with hlt | rfl | hgt
    · -- t < C.b: use C.hpos with δ' = min δ (C.b - t)!
      rw [hF_left t hlt.le 0] at hnb
      obtain ⟨B, hxB, ⟨δ, hδpos, hδ_in, hδ_mono⟩, ⟨u0, ε, hεpos, hu0, hε_in, hε_mono⟩⟩ :=
        C.hpos t ⟨ht.1, hlt.le⟩ hnb θ
      let δ' := min δ (C.b - t)
      have hδ'pos : 0 < δ' := lt_min hδpos (sub_pos.mpr hlt)
      have hsub_t : ∀ t' ∈ Icc C.a b' ∩ Ioo (t - δ') (t + δ'), t' ∈ Icc C.a C.b ∩ Ioo (t - δ) (t + δ) := by
        intro t' ht'
        have h1 : δ' ≤ δ := min_le_left _ _
        have h2 : δ' ≤ C.b - t := min_le_right _ _
        exact ⟨⟨ht'.1.1, by linarith [ht'.2.2]⟩, ⟨by linarith [ht'.2.1], by linarith [ht'.2.2]⟩⟩
      refine ⟨B, by rw [hF_left t hlt.le]; exact hxB,
        ⟨δ', hδ'pos, fun t' ht' => by rw [hF_left t' (hsub_t t' ht').1.2]; exact hδ_in t' (hsub_t t' ht'),
          fun t1 ht1 t2 ht2 h12 => by
            dsimp only; rw [hF_left t1 (hsub_t t1 ht1).1.2, hF_left t2 (hsub_t t2 ht2).1.2]
            exact hδ_mono (hsub_t t1 ht1) (hsub_t t2 ht2) h12⟩,
        u0, ε, hεpos, hu0, fun s hs => by rw [hF_left t hlt.le]; exact hε_in s hs,
        fun s1 hs1 s2 hs2 h12 => by
          dsimp only; rw [hF_left t hlt.le, hF_left t hlt.le]; exact hε_mono hs1 hs2 h12⟩
    · -- t = C.b: use B2 from T'.hpos tT _ _ θ, with left side transported via transMap_fst_strictMono_of_pos!
      rw [hF_left C.b le_rfl 0] at hnb
      obtain ⟨B1, hxB1, ⟨δ1, hδ1pos, hδ1_in, hδ1_mono⟩, ⟨u1_0, ε1, hε1pos, hu1_0, hε1_in, hε1_mono⟩⟩ :=
        C.hpos C.b (right_mem_Icc.mpr C.hab.le) hnb θ
      have hnbT : ¬ IsBdyPt A r (T'.toFun (tT, 0)) := by rw [hT'_match 0]; exact hnb
      obtain ⟨B2, hxB2, ⟨δ2, hδ2pos, hδ2_in, hδ2_mono⟩, ⟨u2_0, ε2, hε2pos, hu2_0, hε2_in, hε2_mono⟩⟩ :=
        T'.hpos tT (Ioo_subset_Icc_self htT) hnbT θ
      let xθ := C.toFun (C.b, θ)
      have hxθ_eq : T'.toFun (tT, θ) = xθ := hT'_match θ
      rw [hxθ_eq] at hxB2
      -- Show 0 < (transDeriv B1.e B2.e xθ (mkE2 1 0)) 0 from matching fiber orientation at xθ!
      obtain ⟨B1', hxB1', hB1'_2, hB1'_1, heq1', hsymm1'⟩ := B1.exists_shrink_subset hxB1 B2.e.open_source hxB2
      obtain ⟨B1s, hxB1s, hB1s_sub, heq1s, _, hsing1s⟩ := exists_single_plaque_FBox hLeaf B1' hxB1'
      have hdv_pos : 0 < (transDeriv B1.e B2.e xθ (mkE2 0 1)) 1 := by
        have hmul := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 hxB1 hxB2
        by_contra hle; push Not at hle
        have hdv_neg : (transDeriv B1.e B2.e xθ (mkE2 0 1)) 1 < 0 :=
          lt_of_le_of_ne hle (fun h0 => by rw [h0, mul_zero] at hmul; exact lt_irrefl 0 hmul)
        -- Shift u2_0 to u1_0 (same mod 1)!
        have hshift : ∃ m : ℤ, u2_0 = u1_0 + (m : ℝ) := by
          have : (u2_0 : S1) = (u1_0 : S1) := hu2_0.trans hu1_0.symm
          rw [addCircle_coe_eq_iff] at this; obtain ⟨m, hm⟩ := this; exact ⟨m, by linarith⟩
        obtain ⟨m, hm⟩ := hshift
        have hCθ_c : Continuous (fun s : ℝ => C.toFun (C.b, (s : S1))) :=
          C.hcont.comp_continuous (continuous_const.prodMk continuous_quot_mk) (fun _ => ⟨right_mem_Icc.mpr C.hab.le, trivial⟩)
        have hnh1 := hCθ_c.continuousAt.preimage_mem_nhds (B1s.e.open_source.mem_nhds (by
          change C.toFun (C.b, (u1_0 : S1)) ∈ B1s.e.source; rw [hu1_0]; exact hxB1s))
        obtain ⟨εa, hεapos, hεa⟩ := Metric.mem_nhds_iff.mp hnh1
        let εs := min (min ε1 ε2) εa
        have hεspos : 0 < εs := lt_min (lt_min hε1pos hε2pos) hεapos
        -- Along s ∈ Ioo (u1_0 - εs) (u1_0 + εs), v1(s) = (B1.e (C(C.b, s))).1 1 is StrictlyMono,
        -- AND v2(s) = (B2.e (C(C.b, s))).1 1 = (B2.e (T'(tT, s + m))).1 1 is StrictlyMono!
        let v1 (s : ℝ) : ℝ := (B1.e (C.toFun (C.b, (s : S1)))).1 1
        have hv1_in : ∀ s ∈ Ioo (u1_0 - εs) (u1_0 + εs), C.toFun (C.b, (s : S1)) ∈ B1s.e.source := fun s hs =>
          hεa (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : εs ≤ εa := min_le_right _ _; constructor <;> linarith [hs.1, hs.2])
        have hv1_cont : ContinuousOn v1 (Ioo (u1_0 - εs) (u1_0 + εs)) :=
          (continuous_H2_coord 1).comp_continuousOn (B1.e.continuousOn.comp hCθ_c.continuousOn fun s hs => hB1'_1 (hB1s_sub (hv1_in s hs)))
        have hv1_mono : StrictMonoOn v1 (Ioo (u1_0 - εs) (u1_0 + εs)) := by
          have : εs ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
          exact hε1_mono.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        let vLo := v1 (u1_0 - εs / 2)
        let vHi := v1 (u1_0 + εs / 2)
        have hv_mid : v1 u1_0 ∈ Ioo vLo vHi :=
          ⟨hv1_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith),
            hv1_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)⟩
        have hv_eq_x : v1 u1_0 = (B1.e xθ).1 1 := by dsimp [v1]; rw [hu1_0]
        have hτ_mono : StrictMonoOn (fun v => (transMap B1.e B2.e (mkE2 ((B1.e xθ).1 0) v)) 1) (Ioo vLo vHi) := by
          intro w1 hw1 w2 hw2 hw12
          have hsub : Icc (u1_0 - εs / 2) (u1_0 + εs / 2) ⊆ Ioo (u1_0 - εs) (u1_0 + εs) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
          obtain ⟨s1, hs1, hvs1⟩ := intermediate_value_Icc (by linarith : u1_0 - εs / 2 ≤ u1_0 + εs / 2) (hv1_cont.mono hsub) (Ioo_subset_Icc_self hw1)
          obtain ⟨s2, hs2, hvs2⟩ := intermediate_value_Icc (by linarith : u1_0 - εs / 2 ≤ u1_0 + εs / 2) (hv1_cont.mono hsub) (Ioo_subset_Icc_self hw2)
          have hs12 : s1 < s2 := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · linarith
            · exact lt_asymm hw12 (hvs1 ▸ hvs2 ▸ hv1_mono (hsub hs2) (hsub hs1) hgt)
          have hu1_eq : (B1.e (C.toFun (C.b, (s1 : S1)))).1 0 = (B1.e xθ).1 0 := by
            have := (hsing1s _ (hv1_in s1 (hsub hs1))).mp ((C.hleaf C.b (right_mem_Icc.mpr C.hab.le) θ _).mpr ⟨(s1 : S1), rfl⟩)
            rwa [heq1s, heq1', heq1s, heq1'] at this
          have hu2_eq : (B1.e (C.toFun (C.b, (s2 : S1)))).1 0 = (B1.e xθ).1 0 := by
            have := (hsing1s _ (hv1_in s2 (hsub hs2))).mp ((C.hleaf C.b (right_mem_Icc.mpr C.hab.le) θ _).mpr ⟨(s2 : S1), rfl⟩)
            rwa [heq1s, heq1', heq1s, heq1'] at this
          have hsym1 : (𝓡∂ 2).symm (mkE2 ((B1.e xθ).1 0) w1) = B1.e (C.toFun (C.b, (s1 : S1))) := by
            ext i; fin_cases i
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (B1.e xθ).2, hu1_eq]
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, ← hvs1, v1]
          have hsym2 : (𝓡∂ 2).symm (mkE2 ((B1.e xθ).1 0) w2) = B1.e (C.toFun (C.b, (s2 : S1))) := by
            ext i; fin_cases i
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left (B1.e xθ).2, hu2_eq]
            · simp [modelWithCornersEuclideanHalfSpace_symm_apply, ← hvs2, v1]
          change (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 ((B1.e xθ).1 0) w1)))).1 1 <
            (B2.e (B1.e.symm ((𝓡∂ 2).symm (mkE2 ((B1.e xθ).1 0) w2)))).1 1
          rw [hsym1, hsym2, B1.e.left_inv (hB1'_1 (hB1s_sub (hv1_in s1 (hsub hs1)))),
            B1.e.left_inv (hB1'_1 (hB1s_sub (hv1_in s2 (hsub hs2))))]
          have h1m : ((s1 + (m : ℝ) : ℝ) : S1) = (s1 : S1) := by rw [addCircle_coe_eq_iff]; exact ⟨m, by ring⟩
          have h2m : ((s2 + (m : ℝ) : ℝ) : S1) = (s2 : S1) := by rw [addCircle_coe_eq_iff]; exact ⟨m, by ring⟩
          rw [← hT'_match (s1 : S1), ← hT'_match (s2 : S1), ← h1m, ← h2m]
          have hεs_le2 : εs ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
          exact hε2_mono ⟨by linarith [hs1.1, hm], by linarith [hs1.2, hm]⟩
            ⟨by linarith [hs2.1, hm], by linarith [hs2.2, hm]⟩ (by linarith)
        exact not_strictMonoOn_of_hasDerivAt_neg (hv_eq_x ▸ hv_mid) (hasDerivAt_transMap_snd B1 B2 hxB1 hxB2) hdv_neg hτ_mono
      have hdu_pos : 0 < (transDeriv B1.e B2.e xθ (mkE2 1 0)) 0 := by
        have hmul := transDeriv_diag_mul_pos hA_sub hA_cov hLeaf B1 B2 hxB1 hxB2
        nlinarith
      -- Shrink δ_L so C.toFun (t', θ) stays in B1'.e.source for t' ∈ (C.b - δ_L, C.b]!
      have hCθ_t : ContinuousOn (fun t' => C.toFun (t', θ)) (Icc C.a C.b) :=
        C.hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t' ht' => ⟨ht', trivial⟩)
      have hnhL := (hCθ_t.continuousWithinAt (right_mem_Icc.mpr C.hab.le)).preimage_mem_nhdsWithin (B1'.e.open_source.mem_nhds hxB1')
      obtain ⟨δL, hδLpos, hδL⟩ := Metric.mem_nhdsWithin_iff.mp hnhL
      let δ' := min (min δ1 δL) (min δ2 (b' - C.b))
      have hδ'pos : 0 < δ' := lt_min (lt_min hδ1pos hδLpos) (lt_min hδ2pos (sub_pos.mpr hbb'))
      have hleft_in : ∀ t' ∈ Icc C.a C.b ∩ Ioo (C.b - δ') (C.b + δ'), C.toFun (t', θ) ∈ B1'.e.source := fun t' ht' => by
        have : δ' ≤ δL := (min_le_left _ _).trans (min_le_right _ _)
        exact hδL ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht'.2.1, ht'.2.2], ht'.1⟩
      have hright_in : ∀ t' ∈ Icc C.b b' ∩ Ioo (C.b - δ') (C.b + δ'),
          tT + (t' - C.b) ∈ Icc T'.a T'.b ∩ Ioo (tT - δ2) (tT + δ2) := fun t' ht' => by
        have : δ' ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [hT'a, hT'b]
        exact ⟨⟨by linarith [htT.1, ht'.1.1], by dsimp [b'] at ht'; linarith [hrEnd.2, ht'.1.2]⟩,
          ⟨by linarith [ht'.2.1], by linarith [ht'.2.2]⟩⟩
      refine ⟨B2, by rw [hF_left C.b le_rfl]; exact hxB2, ⟨δ', hδ'pos, fun t' ht' => ?_, fun t1 ht1 t2 ht2 h12 => ?_⟩,
        u2_0, ε2, hε2pos, hu2_0, fun s hs => by rw [hF_left C.b le_rfl, ← hT'_match]; exact hε2_in s hs,
        fun s1 hs1 s2 hs2 h12 => by
          dsimp only; rw [hF_left C.b le_rfl, hF_left C.b le_rfl, ← hT'_match, ← hT'_match]
          exact hε2_mono hs1 hs2 h12⟩
      · rcases le_total t' C.b with hle | hge
        · rw [hF_left t' hle]; exact hB1'_2 (hleft_in t' ⟨⟨ht'.1.1, hle⟩, ht'.2⟩)
        · rw [hF_right t' ⟨hge, ht'.1.2⟩]; exact hδ2_in _ (hright_in t' ⟨⟨hge, ht'.1.2⟩, ht'.2⟩)
      · have hL_lt : ∀ s1 ∈ Icc C.a C.b ∩ Ioo (C.b - δ') (C.b + δ'),
            ∀ s2 ∈ Icc C.a C.b ∩ Ioo (C.b - δ') (C.b + δ'), s1 < s2 →
            (B2.e (F (s1, θ))).1 0 < (B2.e (F (s2, θ))).1 0 := by
          intro s1 hs1 s2 hs2 hs12
          rw [hF_left s1 hs1.1.2, hF_left s2 hs2.1.2]
          have hδ'1 : δ' ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
          have hB1_lt := hδ1_mono ⟨hs1.1, ⟨by linarith [hs1.2.1], by linarith [hs1.2.2]⟩⟩
            ⟨hs2.1, ⟨by linarith [hs2.2.1], by linarith [hs2.2.2]⟩⟩ hs12
          exact transMap_fst_strictMono_of_pos hA_sub hA_cov hLeaf B1 B2 B1' hB1'_1 hB1'_2 heq1' hsymm1'
            hxB1' hdu_pos (hleft_in s1 hs1) (hleft_in s2 hs2) hB1_lt
        have hR_lt : ∀ s1 ∈ Icc C.b b' ∩ Ioo (C.b - δ') (C.b + δ'),
            ∀ s2 ∈ Icc C.b b' ∩ Ioo (C.b - δ') (C.b + δ'), s1 < s2 →
            (B2.e (F (s1, θ))).1 0 < (B2.e (F (s2, θ))).1 0 := by
          intro s1 hs1 s2 hs2 hs12
          rw [hF_right s1 hs1.1, hF_right s2 hs2.1]
          exact hδ2_mono (hright_in s1 hs1) (hright_in s2 hs2) (by linarith)
        dsimp only
        rcases le_total t2 C.b with h2le | h2ge
        · exact hL_lt t1 ⟨⟨ht1.1.1, h12.le.trans h2le⟩, ht1.2⟩ t2 ⟨⟨ht2.1.1, h2le⟩, ht2.2⟩ h12
        · rcases le_total C.b t1 with h1ge | h1le
          · exact hR_lt t1 ⟨⟨h1ge, ht1.1.2⟩, ht1.2⟩ t2 ⟨⟨h1ge.trans h12.le, ht2.1.2⟩, ht2.2⟩ h12
          · rcases eq_or_lt_of_le h1le with rfl | h1lt
            · exact hR_lt C.b ⟨⟨le_rfl, hbb'.le⟩, ⟨by linarith, by linarith⟩⟩ t2 ⟨⟨h2ge, ht2.1.2⟩, ht2.2⟩ h12
            · rcases eq_or_lt_of_le h2ge with rfl | h2gt
              · exact hL_lt t1 ⟨⟨ht1.1.1, h1lt.le⟩, ht1.2⟩ C.b ⟨right_mem_Icc.mpr C.hab.le, ⟨by linarith, by linarith⟩⟩ h1lt
              · exact lt_trans
                  (hL_lt t1 ⟨⟨ht1.1.1, h1lt.le⟩, ht1.2⟩ C.b ⟨right_mem_Icc.mpr C.hab.le, ⟨by linarith, by linarith⟩⟩ h1lt)
                  (hR_lt C.b ⟨⟨le_rfl, hbb'.le⟩, ⟨by linarith, by linarith⟩⟩ t2 ⟨⟨h2gt.le, ht2.1.2⟩, ht2.2⟩ h2gt)
    · -- t > C.b: use T'.hpos with δ' = min δ (t - C.b)!
      rw [hF_right t ⟨hgt.le, ht.2⟩ 0] at hnb
      have hs_in : tT + (t - C.b) ∈ Icc T'.a T'.b := by
        rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht; linarith [hrEnd.2, ht.2]⟩
      obtain ⟨B, hxB, ⟨δ, hδpos, hδ_in, hδ_mono⟩, ⟨u0, ε, hεpos, hu0, hε_in, hε_mono⟩⟩ :=
        T'.hpos (tT + (t - C.b)) hs_in hnb θ
      let δ' := min δ (t - C.b)
      have hδ'pos : 0 < δ' := lt_min hδpos (sub_pos.mpr hgt)
      have hsub_t : ∀ t' ∈ Icc C.a b' ∩ Ioo (t - δ') (t + δ'),
          t' ∈ Icc C.b b' ∧ tT + (t' - C.b) ∈ Icc T'.a T'.b ∩ Ioo (tT + (t - C.b) - δ) (tT + (t - C.b) + δ) := by
        intro t' ht'
        have h1 : δ' ≤ δ := min_le_left _ _
        have h2 : δ' ≤ t - C.b := min_le_right _ _
        rw [hT'a, hT'b]
        exact ⟨⟨by linarith [ht'.2.1], ht'.1.2⟩,
          ⟨⟨by linarith [htT.1, ht'.2.1], by dsimp [b'] at ht'; linarith [hrEnd.2, ht'.1.2]⟩,
            ⟨by linarith [ht'.2.1], by linarith [ht'.2.2]⟩⟩⟩
      refine ⟨B, by rw [hF_right t ⟨hgt.le, ht.2⟩]; exact hxB,
        ⟨δ', hδ'pos, fun t' ht' => by rw [hF_right t' (hsub_t t' ht').1]; exact hδ_in _ (hsub_t t' ht').2,
          fun t1 ht1 t2 ht2 h12 => by
            dsimp only; rw [hF_right t1 (hsub_t t1 ht1).1, hF_right t2 (hsub_t t2 ht2).1]
            exact hδ_mono (hsub_t t1 ht1).2 (hsub_t t2 ht2).2 (by linarith)⟩,
        u0, ε, hεpos, hu0, fun s hs => by rw [hF_right t ⟨hgt.le, ht.2⟩]; exact hε_in s hs,
        fun s1 hs1 s2 hs2 h12 => by
          dsimp only; rw [hF_right t ⟨hgt.le, ht.2⟩, hF_right t ⟨hgt.le, ht.2⟩]; exact hε_mono hs1 hs2 h12⟩
  let C' : OrientedCyl A r :=
    ⟨C.a, b', C.hab.trans hbb', C.leftBdy, rb', F, hF_cont, hF_inj, hF_leaf,
      hF_open_int, hF_open_left, hF_open_right, hF_bdy_iff, hF_pos⟩
  refine ⟨C', rfl, rfl, rfl, hrb'_iff, fun t ht θ => hF_left t ht.2 θ, fun s hs θ => ?_, ?_⟩
  · refine ⟨g θ, ?_⟩
    change F (C.b + (s - tT), θ) = T.toFun (s, g θ)
    rw [hF_right (C.b + (s - tT)) ⟨by linarith [hs.1], by dsimp [b']; linarith [hs.2]⟩]
    simp [T', OrientedCyl.compOriPres]
  · ext y; constructor
    · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      rcases le_total t C.b with hle | hge
      · left; exact ⟨(t, θ), ⟨⟨ht.1, hle⟩, trivial⟩, (hF_left t hle θ).symm⟩
      · right; exact ⟨(tT + (t - C.b), g θ), ⟨⟨by linarith, by dsimp [b'] at ht; linarith [ht.2]⟩, trivial⟩,
          (hF_right t ⟨hge, ht.2⟩ θ).symm⟩
    · rintro (⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩ | ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩)
      · exact ⟨(t, θ), ⟨⟨ht.1, ht.2.trans hbb'.le⟩, trivial⟩, hF_left t ht.2 θ⟩
      · refine ⟨(C.b + (s - tT), g.symm θ), ⟨⟨by linarith [C.hab, hs.1], by dsimp [b']; linarith [hs.2]⟩, trivial⟩, ?_⟩
        change F (C.b + (s - tT), g.symm θ) = T.toFun (s, θ)
        rw [hF_right (C.b + (s - tT)) ⟨by linarith [hs.1], by dsimp [b']; linarith [hs.2]⟩]
        simp [T', OrientedCyl.compOriPres]

/-! ### Section 5: Finishing the cylinder or torus, and finite induction -/

/-- If a cylinder `C` has boundary leaves at BOTH ends, it covers all of connected `M`
and yields `M ≃ₜ [0, 1] × Circle` preserving leaves. -/
lemma finish_cylinder {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (C : OrientedCyl A r) (hlb : C.leftBdy = true) (hrb : C.rightBdy = true) :
    ∃ ψ : M ≃ₜ (Icc (0 : ℝ) 1 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1 := by
  let S : Set M := C.toFun '' (Icc C.a C.b ×ˢ univ)
  have hS_open : IsOpen S := by
    have hunion : S = (C.toFun '' (Ico C.a C.b ×ˢ univ)) ∪ (C.toFun '' (Ioc C.a C.b ×ˢ univ)) := by
      ext y; constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · left; exact ⟨(t, θ), ⟨⟨ht.1, hlt⟩, trivial⟩, rfl⟩
        · right; exact ⟨(C.b, θ), ⟨right_mem_Ioc.mpr C.hab, trivial⟩, rfl⟩
      · rintro (hy | hy)
        · exact image_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl) hy
        · exact image_mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl) hy
    rw [hunion]; exact (C.hopen_left hlb).union (C.hopen_right hrb)
  have hS_closed : IsClosed S :=
    ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn C.hcont).isClosed
  have hS_ne : S.Nonempty := ⟨C.toFun (C.a, 0), ⟨(C.a, 0), ⟨left_mem_Icc.mpr C.hab.le, trivial⟩, rfl⟩⟩
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  let f : (Icc C.a C.b × S1) → M := fun p => C.toFun (p.1.1, p.2)
  have hf_cont : Continuous f :=
    C.hcont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, trivial⟩)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p1 p2 hEq => ?_, fun y => ?_⟩
    · have hp := C.hinj ⟨p1.1.2, trivial⟩ ⟨p2.1.2, trivial⟩ hEq
      exact Prod.ext (Subtype.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
    · have hy : y ∈ S := by rw [hS_univ]; trivial
      rcases hy with ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨(⟨t, ht⟩, θ), rfl⟩
  let e1 : (Icc C.a C.b × S1) ≃ₜ M := hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  -- Rescale Icc C.a C.b ≃ₜ Icc 0 1:
  have hlen : 0 < C.b - C.a := sub_pos.mpr C.hab
  let eI : Icc C.a C.b ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun t => ⟨(t.1 - C.a) / (C.b - C.a),
        ⟨div_nonneg (sub_nonneg.mpr t.2.1) hlen.le, (div_le_one hlen).mpr (by linarith [t.2.2])⟩⟩
      invFun := fun s => ⟨C.a + s.1 * (C.b - C.a),
        ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩⟩
      left_inv := fun t => Subtype.ext (by field_simp [hlen.ne']; ring)
      right_inv := fun s => Subtype.ext (by field_simp [hlen.ne']; ring)
      continuous_toFun := Continuous.subtype_mk
        (((continuous_subtype_val.sub continuous_const).div_const (C.b - C.a))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _ }
  let ψ : M ≃ₜ (Icc (0 : ℝ) 1 × Circle) := e1.symm.trans (eI.prodCongr S1_homeo_Circle)
  refine ⟨ψ, fun x y => ?_⟩
  obtain ⟨⟨t1, θ1⟩, rfl⟩ := e1.surjective x
  obtain ⟨⟨t2, θ2⟩, rfl⟩ := e1.surjective y
  have hψ1 : (ψ (e1 (t1, θ1))).1 = eI t1 := by simp [ψ]
  have hψ2 : (ψ (e1 (t2, θ2))).1 = eI t2 := by simp [ψ]
  rw [hψ1, hψ2, eI.injective.eq_iff]
  change r (C.toFun (t1.1, θ1)) (C.toFun (t2.1, θ2)) ↔ t1 = t2
  rw [C.hleaf t1.1 t1.2 θ1]
  constructor
  · rintro ⟨θ', hθ'⟩
    exact Subtype.ext (Prod.mk.inj (C.hinj ⟨t1.2, trivial⟩ ⟨t2.2, trivial⟩ hθ')).1
  · rintro rfl; exact ⟨θ2, rfl⟩

-- If an interior cylinder `C` is closed onto its left end `C.a` by a tube `T` along `(tT, sStar)`,
-- orientation compatibility gives `IsOriPres g_loop`, and isotopy to `id` yields `M ≃ₜ Circle × Circle`.
set_option maxHeartbeats 800000 in
lemma finish_torus {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle))
    (C T : OrientedCyl A r) (hClb : C.leftBdy = false) (hCrb : C.rightBdy = false)
    {tT sStar : ℝ} (htT : tT ∈ Ioo T.a T.b) (hsStar : sStar ∈ Ioo tT T.b)
    (hrel_b : r (C.toFun (C.b, 0)) (T.toFun (tT, 0)))
    (hdir_b : ∃ δ > 0, ∀ t ∈ Icc C.a C.b, C.b - δ < t → t < C.b →
      ∃ s ∈ Ioo T.a tT, r (C.toFun (t, 0)) (T.toFun (s, 0)))
    (hdisj_oo : ∀ s ∈ Ioo tT sStar, ∀ t ∈ Icc C.a C.b, ¬ r (T.toFun (s, 0)) (C.toFun (t, 0)))
    (hrel_a : r (C.toFun (C.a, 0)) (T.toFun (sStar, 0))) :
    ∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1 := by
  classical
  have hnb_b : ¬ IsBdyPt A r (C.toFun (C.b, 0)) := by
    rw [C.hbdy_iff C.b (right_mem_Icc.mpr C.hab.le) 0]; simp [hClb, hCrb]
  have hnb_a : ¬ IsBdyPt A r (C.toFun (C.a, 0)) := by
    rw [C.hbdy_iff C.a (left_mem_Icc.mpr C.hab.le) 0]; simp [hClb, hCrb]
  -- 1. Align T at C.b via cyl_overlap_ori!
  obtain ⟨c1b, c2b, ηb, gb, hc12b, htCb_in, hsub_Cb, hc1b_lt, _, hηb_c, hηb_tC, hηb_prop, hgb, hηb_ma, hηb_ori⟩ :=
    cyl_overlap_ori hA_sub hA_cov hA_pos hFol hLeaf C T (right_mem_Icc.mpr C.hab.le) hnb_b htT hrel_b
  have hηb_mono : StrictMonoOn ηb (Icc c1b c2b) := by
    rcases hηb_ma with hm | ha
    · exact hm
    · exfalso
      obtain ⟨δd, hδdpos, hδd⟩ := hdir_b
      have hc1b_lt' : c1b < C.b := hc1b_lt C.hab
      let t1 := max ((c1b + C.b) / 2) (C.b - δd / 2)
      have ht1_lt : t1 < C.b := max_lt (by linarith) (by linarith)
      have ht1_in : t1 ∈ Icc c1b c2b := ⟨le_trans (by linarith) (le_max_left _ _), ht1_lt.le.trans htCb_in.2⟩
      obtain ⟨s, hs, hrs⟩ := hδd t1 (hsub_Cb ht1_in) (lt_of_lt_of_le (by linarith) (le_max_right _ _)) ht1_lt
      have hs_eq : s = ηb t1 := by
        have hr1 : r (T.toFun (s, 0)) (T.toFun (ηb t1, 0)) := Setoid.trans (Setoid.symm hrs) (hηb_prop t1 ht1_in).2
        obtain ⟨θ', hθ'⟩ := (T.hleaf s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans htT.2⟩) 0 _).mp hr1
        exact (Prod.mk.inj (T.hinj ⟨Ioo_subset_Icc_self ⟨hs.1, hs.2.trans htT.2⟩, trivial⟩
          ⟨Ioo_subset_Icc_self (hηb_prop t1 ht1_in).1, trivial⟩ hθ')).1
      have hgt : tT < ηb t1 := hηb_tC ▸ ha ht1_in htCb_in ht1_lt
      linarith [hs.2]
  have hgb_ori : IsOriPres gb := hηb_ori hηb_mono
  let T' : OrientedCyl A r := T.compOriPres gb hgb_ori
  have hT'a : T'.a = T.a := rfl
  have hT'b : T'.b = T.b := rfl
  have hT'_match_b : ∀ θ : S1, T'.toFun (tT, θ) = C.toFun (C.b, θ) := hgb
  -- 2. Check orientation of loop closing at (C.a, sStar) via cyl_overlap_ori!
  have hsStar_T' : sStar ∈ Ioo T'.a T'.b := by rw [hT'a, hT'b]; exact ⟨htT.1.trans hsStar.1, hsStar.2⟩
  have hrel_a' : r (C.toFun (C.a, 0)) (T'.toFun (sStar, 0)) :=
    Setoid.trans hrel_a ((T.hleaf sStar (Ioo_subset_Icc_self ⟨htT.1.trans hsStar.1, hsStar.2⟩) 0 _).mpr ⟨gb 0, rfl⟩)
  obtain ⟨c1a, c2a, ηa, ga, hc12a, htCa_in, hsub_Ca, _, hc2a_gt, hηa_c, hηa_tC, hηa_prop, hga, hηa_ma, hηa_ori⟩ :=
    cyl_overlap_ori hA_sub hA_cov hA_pos hFol hLeaf C T' (left_mem_Icc.mpr C.hab.le) hnb_a hsStar_T' hrel_a'
  have hηa_mono : StrictMonoOn ηa (Icc c1a c2a) := by
    rcases hηa_ma with hm | ha
    · exact hm
    · exfalso
      have hc2a_gt' : C.a < c2a := hc2a_gt C.hab
      have hnh := (hηa_c.continuousWithinAt htCa_in).preimage_mem_nhdsWithin
        (isOpen_Ioi.mem_nhds (by rw [hηa_tC]; exact hsStar.1 : tT < ηa C.a))
      obtain ⟨δa, hδapos, hδa⟩ := Metric.mem_nhdsWithin_iff.mp hnh
      let t1 := min ((C.a + c2a) / 2) (C.a + δa / 2)
      have ht1_gt : C.a < t1 := lt_min (by linarith) (by linarith)
      have ht1_in : t1 ∈ Icc c1a c2a := ⟨htCa_in.1.trans ht1_gt.le, (min_le_left _ _).trans (by linarith)⟩
      have hηt1_gt : tT < ηa t1 := hδa ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : t1 ≤ C.a + δa / 2 := min_le_right _ _
        constructor <;> linarith, ht1_in⟩
      have hηt1_lt : ηa t1 < sStar := hηa_tC ▸ ha htCa_in ht1_in ht1_gt
      have hr1 : r (T.toFun (ηa t1, 0)) (C.toFun (t1, 0)) := by
        have h1 := (hηa_prop t1 ht1_in).2
        have h2 : r (T.toFun (ηa t1, 0)) (T'.toFun (ηa t1, 0)) :=
          (T.hleaf (ηa t1) (Ioo_subset_Icc_self (by rw [← hT'a, ← hT'b]; exact (hηa_prop t1 ht1_in).1)) 0 _).mpr ⟨gb 0, rfl⟩
        exact Setoid.trans h2 (Setoid.symm h1)
      exact hdisj_oo (ηa t1) ⟨hηt1_gt, hηt1_lt⟩ t1 (hsub_Ca ht1_in) hr1
  have hga_ori : IsOriPres ga := hηa_ori hηa_mono
  -- 3. Build closed-up map Ψ0 : [C.a, b'] × S1 → M with Ψ0 (b', θ) = Ψ0 (C.a, ga.symm θ)!
  let b' := C.b + (sStar - tT)
  have hbb' : C.b < b' := by dsimp [b']; linarith [hsStar.1]
  have hab' : C.a < b' := C.hab.trans hbb'
  let Ψ0 : ℝ × S1 → M := fun p => if p.1 ≤ C.b then C.toFun p else T'.toFun (tT + (p.1 - C.b), p.2)
  have hΨ0_left : ∀ t ≤ C.b, ∀ θ : S1, Ψ0 (t, θ) = C.toFun (t, θ) := fun t ht θ => by dsimp [Ψ0]; rw [if_pos ht]
  have hΨ0_right : ∀ t ∈ Icc C.b b', ∀ θ : S1, Ψ0 (t, θ) = T'.toFun (tT + (t - C.b), θ) := fun t ht θ => by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hΨ0_left C.b le_rfl θ]; simp [hT'_match_b]
    · dsimp [Ψ0]; rw [if_neg (not_le.mpr hgt)]
  have hΨ0_cont : ContinuousOn Ψ0 (Icc C.a b' ×ˢ univ) := by
    have hunion : Icc C.a b' ×ˢ (univ : Set S1) = (Icc C.a C.b ×ˢ univ) ∪ (Icc C.b b' ×ˢ univ) := by
      ext ⟨t, θ⟩; simp only [mem_prod, mem_Icc, mem_union, mem_univ, and_true]
      constructor
      · intro h; rcases le_total t C.b with h1 | h2
        · left; exact ⟨h.1, h1⟩
        · right; exact ⟨h2, h.2⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.trans hbb'.le⟩
        · exact ⟨C.hab.le.trans h.1, h.2⟩
    rw [hunion]
    have hc1 : ContinuousOn Ψ0 (Icc C.a C.b ×ˢ univ) := C.hcont.congr fun p hp => hΨ0_left p.1 hp.1.2 p.2
    have hc2 : ContinuousOn Ψ0 (Icc C.b b' ×ˢ univ) :=
      (T'.hcont.comp ((continuous_const.add (continuous_fst.sub continuous_const)).prodMk continuous_snd).continuousOn
        (fun p hp => by
          refine ⟨?_, trivial⟩; change tT + (p.1 - C.b) ∈ Icc T'.a T'.b
          rw [hT'a, hT'b]; dsimp [b'] at hp
          exact ⟨by linarith [htT.1, hp.1.1], by linarith [hsStar.2, hp.1.2]⟩)).congr
        fun p hp => hΨ0_right p.1 hp.1 p.2
    exact hc1.union_of_isClosed hc2 (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  have hΨ0_inj : InjOn Ψ0 (Ico C.a b' ×ˢ univ) := by
    rintro ⟨t1, θ1⟩ ⟨ht1, _⟩ ⟨t2, θ2⟩ ⟨ht2, _⟩ hEq
    rcases le_total t1 C.b with h1 | h1 <;> rcases le_total t2 C.b with h2 | h2
    · rw [hΨ0_left t1 h1, hΨ0_left t2 h2] at hEq
      exact C.hinj ⟨⟨ht1.1, h1⟩, trivial⟩ ⟨⟨ht2.1, h2⟩, trivial⟩ hEq
    · rcases eq_or_lt_of_le h2 with rfl | h2gt
      · rw [hΨ0_left t1 h1, hΨ0_left C.b le_rfl] at hEq
        exact C.hinj ⟨⟨ht1.1, h1⟩, trivial⟩ ⟨right_mem_Icc.mpr C.hab.le, trivial⟩ hEq
      · exfalso
        rw [hΨ0_left t1 h1, hΨ0_right t2 ⟨h2, ht2.2.le⟩] at hEq
        have hs_mem : tT + (t2 - C.b) ∈ Ioo tT sStar := ⟨by linarith, by dsimp [b'] at ht2; linarith [ht2.2]⟩
        have hr1 : r (T.toFun (tT + (t2 - C.b), 0)) (C.toFun (t1, 0)) := by
          have h1' := (T.hleaf _ ⟨htT.1.le.trans hs_mem.1.le, hs_mem.2.le.trans hsStar.2.le⟩ 0 _).mpr ⟨gb θ2, rfl⟩
          have h2' := (C.hleaf t1 ⟨ht1.1, h1⟩ θ1 _).mpr ⟨0, rfl⟩
          exact Setoid.trans h1' (hEq ▸ h2')
        exact hdisj_oo _ hs_mem t1 ⟨ht1.1, h1⟩ hr1
    · rcases eq_or_lt_of_le h1 with rfl | h1gt
      · rw [hΨ0_left C.b le_rfl, hΨ0_left t2 h2] at hEq
        exact C.hinj ⟨right_mem_Icc.mpr C.hab.le, trivial⟩ ⟨⟨ht2.1, h2⟩, trivial⟩ hEq
      · exfalso
        rw [hΨ0_right t1 ⟨h1, ht1.2.le⟩, hΨ0_left t2 h2] at hEq
        have hs_mem : tT + (t1 - C.b) ∈ Ioo tT sStar := ⟨by linarith, by dsimp [b'] at ht1; linarith [ht1.2]⟩
        have hr1 : r (T.toFun (tT + (t1 - C.b), 0)) (C.toFun (t2, 0)) := by
          have h1' := (T.hleaf _ ⟨htT.1.le.trans hs_mem.1.le, hs_mem.2.le.trans hsStar.2.le⟩ 0 _).mpr ⟨gb θ1, rfl⟩
          have h2' := (C.hleaf t2 ⟨ht2.1, h2⟩ θ2 _).mpr ⟨0, rfl⟩
          exact Setoid.trans h1' (hEq ▸ h2')
        exact hdisj_oo _ hs_mem t2 ⟨ht2.1, h2⟩ hr1
    · rw [hΨ0_right t1 ⟨h1, ht1.2.le⟩, hΨ0_right t2 ⟨h2, ht2.2.le⟩] at hEq
      have hp := T'.hinj
        ⟨by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht1; linarith [hsStar.2, ht1.2]⟩, trivial⟩
        ⟨by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht2; linarith [hsStar.2, ht2.2]⟩, trivial⟩ hEq
      exact Prod.ext (by linarith [(Prod.mk.inj hp).1]) (Prod.mk.inj hp).2
  have hΨ0_bdy : ∀ θ : S1, Ψ0 (b', ga θ) = Ψ0 (C.a, θ) := fun θ => by
    rw [hΨ0_right b' ⟨hbb'.le, le_rfl⟩, hΨ0_left C.a C.hab.le]
    have : tT + (b' - C.b) = sStar := by dsimp [b']; ring
    rw [this]; exact hga θ
  have hΨ0_leaf : ∀ t ∈ Ico C.a b', ∀ θ : S1, ∀ y : M, r (Ψ0 (t, θ)) y ↔ ∃ θ' : S1, Ψ0 (t, θ') = y := by
    intro t ht θ y
    rcases le_total t C.b with hle | hge
    · simp only [hΨ0_left t hle]; exact C.hleaf t ⟨ht.1, hle⟩ θ y
    · simp only [hΨ0_right t ⟨hge, ht.2.le⟩]
      exact T'.hleaf (tT + (t - C.b)) (by rw [hT'a, hT'b]; exact ⟨by linarith [htT.1], by dsimp [b'] at ht; linarith [hsStar.2, ht.2]⟩) θ y
  -- 4. Prove Ψ0 '' (Icc C.a b' ×ˢ univ) = univ (clopen in connected M)!
  have hΨ0_surj : Ψ0 '' (Icc C.a b' ×ˢ univ) = univ := by
    let S : Set M := Ψ0 '' (Icc C.a b' ×ˢ univ)
    have hS_closed : IsClosed S :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hΨ0_cont).isClosed
    have hS_ne : S.Nonempty := ⟨Ψ0 (C.a, 0), ⟨(C.a, 0), ⟨left_mem_Icc.mpr hab'.le, trivial⟩, rfl⟩⟩
    -- Openness: cover S by 4 open subsets of S!
    have hc1b_lt' : c1b < C.b := hc1b_lt C.hab
    have hηb_lt : ηb c1b < tT := hηb_tC ▸ hηb_mono (left_mem_Icc.mpr hc12b.le) htCb_in hc1b_lt'
    let sLob := (ηb c1b + tT) / 2
    let sHib := (tT + sStar) / 2
    have hOb_open : IsOpen (T'.toFun '' (Ioo sLob sHib ×ˢ univ)) := by
      let hTsub := T'.restrict (a' := sLob) (b' := sHib) (by dsimp [sLob, sHib]; linarith [hsStar.1])
        (by rw [hT'a]; dsimp [sLob]; linarith [(hηb_prop c1b (left_mem_Icc.mpr hc12b.le)).1.1, htT.1])
        (by rw [hT'b]; dsimp [sHib]; linarith [hsStar.2]) false false
        (by simp; intro _ h; rw [hT'a] at h; dsimp [sLob] at h; linarith [(hηb_prop c1b (left_mem_Icc.mpr hc12b.le)).1.1, htT.1])
        (by simp; intro _ h; rw [hT'b] at h; dsimp [sHib] at h; linarith [hsStar.1, hsStar.2])
      exact hTsub.hopen_int
    have hOb_sub : T'.toFun '' (Ioo sLob sHib ×ˢ univ) ⊆ S := by
      rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
      rcases lt_or_ge s tT with hlt | hge
      · have hs_in : s ∈ Icc (ηb c1b) (ηb C.b) := ⟨by dsimp [sLob] at hs; linarith [hs.1], hηb_tC.symm ▸ hlt.le⟩
        obtain ⟨t, htI, hηt⟩ := intermediate_value_Icc hc1b_lt'.le (hηb_c.mono (Icc_subset_Icc_right htCb_in.2)) hs_in
        have hr_ts : r (C.toFun (t, 0)) (T'.toFun (s, θ)) :=
          Setoid.trans (hηb_prop t ⟨htI.1, htI.2.trans htCb_in.2⟩).2
            (by rw [hηt]; exact (T.hleaf s ⟨by dsimp [sLob] at hs; linarith [(hηb_prop c1b (left_mem_Icc.mpr hc12b.le)).1.1, htT.1, hs.1],
              hlt.le.trans htT.2.le⟩ 0 _).mpr ⟨gb θ, rfl⟩)
        obtain ⟨θ', hθ'⟩ := (C.hleaf t (hsub_Cb ⟨htI.1, htI.2.trans htCb_in.2⟩) 0 _).mp hr_ts
        exact ⟨(t, θ'), ⟨⟨(hsub_Cb ⟨htI.1, htI.2.trans htCb_in.2⟩).1, htI.2.trans hbb'.le⟩, trivial⟩, (hΨ0_left t htI.2 θ').trans hθ'⟩
      · refine ⟨(C.b + (s - tT), θ), ⟨⟨by linarith [C.hab], by dsimp [b', sHib] at hs ⊢; linarith [hs.2, hsStar.1]⟩, trivial⟩, ?_⟩
        rw [hΨ0_right (C.b + (s - tT)) ⟨by linarith, by dsimp [b', sHib] at hs ⊢; linarith [hs.2, hsStar.1]⟩]; simp
    have hc2a_gt' : C.a < c2a := hc2a_gt C.hab
    have hηa_gt : sStar < ηa c2a := hηa_tC ▸ hηa_mono htCa_in (right_mem_Icc.mpr hc12a.le) hc2a_gt'
    let sLoa := (tT + sStar) / 2
    let sHia := (sStar + ηa c2a) / 2
    have hOa_open : IsOpen (T'.toFun '' (Ioo sLoa sHia ×ˢ univ)) := by
      let hTsub := T'.restrict (a' := sLoa) (b' := sHia) (by dsimp [sLoa, sHia]; linarith [hsStar.1])
        (by rw [hT'a]; dsimp [sLoa]; linarith [htT.1, hsStar.1])
        (by rw [hT'b]; dsimp [sHia]; have := (hηa_prop c2a (right_mem_Icc.mpr hc12a.le)).1.2; rw [hT'b] at this; linarith [hsStar.2]) false false
        (by simp; intro _ h; rw [hT'a] at h; dsimp [sLoa] at h; linarith [htT.1, hsStar.1])
        (by simp; intro _ h; rw [hT'b] at h; dsimp [sHia] at h; have := (hηa_prop c2a (right_mem_Icc.mpr hc12a.le)).1.2; rw [hT'b] at this; linarith)
      exact hTsub.hopen_int
    have hOa_sub : T'.toFun '' (Ioo sLoa sHia ×ˢ univ) ⊆ S := by
      rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
      rcases le_or_gt s sStar with hle | hgt
      · refine ⟨(C.b + (s - tT), θ), ⟨⟨by dsimp [sLoa] at hs; linarith [C.hab, hs.1, hsStar.1], by dsimp [b']; linarith⟩, trivial⟩, ?_⟩
        rw [hΨ0_right (C.b + (s - tT)) ⟨by dsimp [sLoa] at hs; linarith [hs.1, hsStar.1], by dsimp [b']; linarith⟩]; simp
      · have hs_in : s ∈ Icc (ηa C.a) (ηa c2a) := ⟨hηa_tC.symm ▸ hgt.le, by dsimp [sHia] at hs; linarith [hs.2]⟩
        obtain ⟨t, htI, hηt⟩ := intermediate_value_Icc hc2a_gt'.le (hηa_c.mono (Icc_subset_Icc_left htCa_in.1)) hs_in
        have hr_ts : r (C.toFun (t, 0)) (T'.toFun (s, θ)) :=
          Setoid.trans (hηa_prop t ⟨htCa_in.1.trans htI.1, htI.2⟩).2
            (by rw [hηt]; exact (T'.hleaf s (by rw [hT'a, hT'b]; exact ⟨by dsimp [sLoa] at hs; linarith [htT.1, hs.1, hsStar.1],
              by dsimp [sHia] at hs; have := (hηa_prop c2a (right_mem_Icc.mpr hc12a.le)).1.2; rw [hT'b] at this; linarith [hs.2]⟩) 0 _).mpr ⟨θ, rfl⟩)
        obtain ⟨θ', hθ'⟩ := (C.hleaf t (hsub_Ca ⟨htCa_in.1.trans htI.1, htI.2⟩) 0 _).mp hr_ts
        exact ⟨(t, θ'), ⟨⟨htI.1, (hsub_Ca ⟨htCa_in.1.trans htI.1, htI.2⟩).2.trans hbb'.le⟩, trivial⟩,
          (hΨ0_left t (hsub_Ca ⟨htCa_in.1.trans htI.1, htI.2⟩).2 θ').trans hθ'⟩
    have hOmid_open : IsOpen (T'.toFun '' (Ioo tT sStar ×ˢ univ)) := by
      let hTr := T'.restrict (a' := tT) (b' := sStar) hsStar.1 (by rw [hT'a]; exact htT.1.le)
        (by rw [hT'b]; exact hsStar.2.le) false false
        (by simp; intro _ h; rw [hT'a] at h; linarith [htT.1])
        (by simp; intro _ h; rw [hT'b] at h; linarith [hsStar.2])
      exact hTr.hopen_int
    have hOmid_sub : T'.toFun '' (Ioo tT sStar ×ˢ univ) ⊆ S := by
      rintro _ ⟨⟨s, θ⟩, ⟨hs, _⟩, rfl⟩
      refine ⟨(C.b + (s - tT), θ), ⟨⟨by linarith [C.hab, hs.1], by dsimp [b']; linarith [hs.2]⟩, trivial⟩, ?_⟩
      rw [hΨ0_right (C.b + (s - tT)) ⟨by linarith [hs.1], by dsimp [b']; linarith [hs.2]⟩]; simp
    have hOC_sub : C.toFun '' (Ioo C.a C.b ×ˢ univ) ⊆ S := by
      rintro _ ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨(t, θ), ⟨⟨ht.1.le, ht.2.le.trans hbb'.le⟩, trivial⟩, hΨ0_left t ht.2.le θ⟩
    have hS_eq : S = (C.toFun '' (Ioo C.a C.b ×ˢ univ)) ∪ (T'.toFun '' (Ioo sLob sHib ×ˢ univ)) ∪
        (T'.toFun '' (Ioo tT sStar ×ˢ univ)) ∪ (T'.toFun '' (Ioo sLoa sHia ×ˢ univ)) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hgt_a
        · right
          refine ⟨(sStar, ga θ), ⟨⟨by dsimp [sLoa]; linarith [hsStar.1], by dsimp [sHia]; linarith⟩, trivial⟩, ?_⟩
          rw [hΨ0_left C.a C.hab.le]; exact hga θ
        · rcases lt_trichotomy t C.b with hlt_b | rfl | hgt_b
          · left; left; left; exact ⟨(t, θ), ⟨⟨hgt_a, hlt_b⟩, trivial⟩, (hΨ0_left t hlt_b.le θ).symm⟩
          · left; left; right
            refine ⟨(tT, θ), ⟨⟨by dsimp [sLob]; linarith, by dsimp [sHib]; linarith [hsStar.1]⟩, trivial⟩, ?_⟩
            rw [hΨ0_left C.b le_rfl]; exact hT'_match_b θ
          · rcases lt_or_eq_of_le ht.2 with hlt_b' | rfl
            · left; right
              refine ⟨(tT + (t - C.b), θ), ⟨⟨by linarith, by dsimp [b'] at hlt_b'; linarith⟩, trivial⟩, ?_⟩
              exact (hΨ0_right t ⟨hgt_b.le, hlt_b'.le⟩ θ).symm
            · right
              refine ⟨(sStar, θ), ⟨⟨by dsimp [sLoa]; linarith [hsStar.1], by dsimp [sHia]; linarith⟩, trivial⟩, ?_⟩
              rw [hΨ0_right b' ⟨hbb'.le, le_rfl⟩]; dsimp [b']; simp
      · exact union_subset (union_subset (union_subset hOC_sub hOb_sub) hOmid_sub) hOa_sub
    have hS_open : IsOpen S := by
      rw [hS_eq]; exact ((C.hopen_int.union hOb_open).union hOmid_open).union hOa_open
    exact IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  -- 5. Untwist ga via isotopy_of_oriPres and descend to S1 × S1 ≃ₜ M!
  obtain ⟨H, hH_fst, hH0, hH1⟩ := isotopy_of_oriPres hga_ori
  let H_s (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (θ : S1) : S1 := (H (⟨s, hs⟩, θ)).2
  have hH_bij : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1), Function.Bijective (H_s s hs) := by
    intro s hs
    refine ⟨fun θ1 θ2 hEq => ?_, fun θ0 => ?_⟩
    · have h1 : H (⟨s, hs⟩, θ1) = H (⟨s, hs⟩, θ2) :=
        Prod.ext ((hH_fst (⟨s, hs⟩, θ1)).trans (hH_fst (⟨s, hs⟩, θ2)).symm) hEq
      exact (Prod.mk.inj (H.injective h1)).2
    · obtain ⟨⟨s', θ⟩, hEq⟩ := H.surjective (⟨s, hs⟩, θ0)
      have hs' : s' = ⟨s, hs⟩ := (hH_fst (s', θ)).symm.trans (congrArg Prod.fst hEq)
      subst hs'
      exact ⟨θ, congrArg Prod.snd hEq⟩
  let Φ_raw : ℝ × S1 → M := fun p =>
    if h : p.1 ∈ Icc (0 : ℝ) 1 then Ψ0 (C.a + p.1 * (b' - C.a), H_s p.1 h p.2) else Ψ0 (C.a, p.2)
  have hΦ_raw_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (θ : S1),
      Φ_raw (s, θ) = Ψ0 (C.a + s * (b' - C.a), H_s s hs θ) := fun s hs θ => by
    dsimp [Φ_raw]; rw [dif_pos hs]
  have hΦ_raw_cont : ContinuousOn Φ_raw (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let eDom : ↑(Icc (0 : ℝ) 1 ×ˢ (univ : Set S1)) → (Icc (0 : ℝ) 1 × S1) :=
      fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
    have heDom_cont : Continuous eDom :=
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk (continuous_snd.comp continuous_subtype_val)
    have hcomp : (Icc (0 : ℝ) 1 ×ˢ (univ : Set S1)).domRestrict Φ_raw =
        fun p => Ψ0 (C.a + (eDom p).1.1 * (b' - C.a), (H (eDom p)).2) := by
      ext p; exact hΦ_raw_eq p.1.1 p.2.1 p.1.2
    rw [hcomp]
    exact hΨ0_cont.comp_continuous
      ((continuous_const.add ((continuous_subtype_val.comp (continuous_fst.comp heDom_cont)).mul continuous_const)).prodMk
        (continuous_snd.comp (H.continuous.comp heDom_cont)))
      (fun p => ⟨⟨by nlinarith [p.2.1.1], by nlinarith [p.2.1.2]⟩, trivial⟩)
  have hΦ_raw_per : ∀ θ : S1, Φ_raw (1, θ) = Φ_raw (0, θ) := fun θ => by
    rw [hΦ_raw_eq 1 (right_mem_Icc.mpr zero_le_one), hΦ_raw_eq 0 (left_mem_Icc.mpr zero_le_one)]
    have h1_eq : H_s 1 (right_mem_Icc.mpr zero_le_one) θ = ga θ := hH1 θ
    have h0_eq : H_s 0 (left_mem_Icc.mpr zero_le_one) θ = θ := hH0 θ
    rw [one_mul, add_sub_cancel, zero_mul, add_zero, h1_eq, h0_eq]
    exact hΨ0_bdy θ
  let Φ : S1 × S1 → M := fun p =>
    Quotient.liftOn' p.1 (fun s : ℝ => Φ_raw (s - Int.floor s, p.2)) (fun s1 s2 hrel => by
      have hS1 : (s1 : S1) = (s2 : S1) := Quotient.sound' hrel
      rw [addCircle_coe_eq_iff] at hS1
      rcases hS1 with ⟨m, hm⟩
      have h1 : s1 = s2 + (m : ℝ) := by linarith
      have hfr : s1 - (Int.floor s1 : ℝ) = s2 - (Int.floor s2 : ℝ) := by
        rw [h1, Int.floor_add_intCast]; push_cast; ring
      rw [hfr])
  have hΦ_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : S1, Φ ((s : S1), θ) = Φ_raw (s, θ) := by
    intro s hs θ
    change Φ_raw (s - (Int.floor s : ℝ), θ) = Φ_raw (s, θ)
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp only [Int.floor_one, Int.cast_one, sub_self]; exact (hΦ_raw_per θ).symm
    · have hfl : Int.floor s = 0 := Int.floor_eq_zero_iff.mpr ⟨hs.1, hlt⟩
      simp [hfl]
  have hΦ_cont : Continuous Φ := by
    let q : (Icc (0 : ℝ) 1 × S1) → (S1 × S1) := fun p => ((p.1.1 : S1), p.2)
    have hq_cont : Continuous q := (continuous_quot_mk.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    have hq_surj : Function.Surjective q := by
      rintro ⟨u, θ⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
      have hfr : s - (Int.floor s : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le s), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)).le⟩
      refine ⟨(⟨s - Int.floor s, hfr⟩, θ), Prod.ext ?_ rfl⟩
      rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor s, ?_⟩
      change (s - (Int.floor s : ℝ)) - s = ((-Int.floor s : ℤ) : ℝ)
      rw [Int.cast_neg]; ring
    have hq_quot : Topology.IsQuotientMap q := hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
    refine hq_quot.continuous_iff.mpr ?_
    have hcomp : Φ ∘ q = fun p : Icc (0 : ℝ) 1 × S1 => Φ_raw (p.1.1, p.2) := by
      ext p; exact hΦ_eq p.1.1 p.1.2 p.2
    rw [hcomp]
    exact hΦ_raw_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, trivial⟩)
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u1, θ1⟩ ⟨u2, θ2⟩ hEq
      obtain ⟨s1_r, rfl⟩ := QuotientAddGroup.mk_surjective u1
      obtain ⟨s2_r, rfl⟩ := QuotientAddGroup.mk_surjective u2
      let s1 := s1_r - (Int.floor s1_r : ℝ)
      let s2 := s2_r - (Int.floor s2_r : ℝ)
      have hs1 : s1 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s1_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s1_r)⟩
      have hs2 : s2 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s2_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s2_r)⟩
      have hs1_S1 : (s1 : S1) = (s1_r : S1) := by
        rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor s1_r, ?_⟩
        change (s1_r - (Int.floor s1_r : ℝ)) - s1_r = ((-Int.floor s1_r : ℤ) : ℝ); rw [Int.cast_neg]; ring
      have hs2_S1 : (s2 : S1) = (s2_r : S1) := by
        rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor s2_r, ?_⟩
        change (s2_r - (Int.floor s2_r : ℝ)) - s2_r = ((-Int.floor s2_r : ℤ) : ℝ); rw [Int.cast_neg]; ring
      rw [← hs1_S1, ← hs2_S1] at hEq ⊢
      rw [hΦ_eq s1 (Ico_subset_Icc_self hs1), hΦ_eq s2 (Ico_subset_Icc_self hs2),
        hΦ_raw_eq s1 (Ico_subset_Icc_self hs1), hΦ_raw_eq s2 (Ico_subset_Icc_self hs2)] at hEq
      have ht1 : C.a + s1 * (b' - C.a) ∈ Ico C.a b' := ⟨by nlinarith [hs1.1], by nlinarith [hs1.2]⟩
      have ht2 : C.a + s2 * (b' - C.a) ∈ Ico C.a b' := ⟨by nlinarith [hs2.1], by nlinarith [hs2.2]⟩
      have hp := hΨ0_inj ⟨ht1, trivial⟩ ⟨ht2, trivial⟩ hEq
      have hs_eq : s1 = s2 := by
        have h1 : C.a + s1 * (b' - C.a) = C.a + s2 * (b' - C.a) := (Prod.mk.inj hp).1
        have hlen : 0 < b' - C.a := sub_pos.mpr hab'
        nlinarith
      have hθ_eq : θ1 = θ2 := by
        have hsub : (⟨s1, Ico_subset_Icc_self hs1⟩ : Icc (0 : ℝ) 1) = ⟨s2, Ico_subset_Icc_self hs2⟩ := Subtype.ext hs_eq
        have h2 : H_s s2 (Ico_subset_Icc_self hs2) θ1 = H_s s2 (Ico_subset_Icc_self hs2) θ2 := by
          have h2' := (Prod.mk.inj hp).2
          dsimp [H_s] at h2' ⊢
          rwa [hsub] at h2'
        exact (hH_bij s2 (Ico_subset_Icc_self hs2)).1 h2
      rw [hs_eq, hθ_eq]
    · intro y
      have hy : y ∈ Ψ0 '' (Icc C.a b' ×ˢ univ) := by rw [hΨ0_surj]; trivial
      rcases hy with ⟨⟨t, θ0⟩, ⟨ht, _⟩, rfl⟩
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · let s := (t - C.a) / (b' - C.a)
        have hlen : 0 < b' - C.a := sub_pos.mpr hab'
        have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hlen.le, (div_le_one hlen).mpr (by linarith)⟩
        obtain ⟨θ, hθ⟩ := (hH_bij s hs).2 θ0
        refine ⟨((s : S1), θ), ?_⟩
        rw [hΦ_eq s hs, hΦ_raw_eq s hs, hθ]; congr 1; ext
        · dsimp [s]; field_simp [hlen.ne']; ring
        · rfl
      · obtain ⟨θ, hθ⟩ := (hH_bij 0 (left_mem_Icc.mpr zero_le_one)).2 (ga.symm θ0)
        refine ⟨((0 : ℝ), θ), ?_⟩
        rw [hΦ_eq 0 (left_mem_Icc.mpr zero_le_one), hΦ_raw_eq 0 (left_mem_Icc.mpr zero_le_one)]
        rw [zero_mul, add_zero, hθ, ← hΨ0_bdy (ga.symm θ0), ga.apply_symm_apply]
  let eΦ : (S1 × S1) ≃ₜ M := hΦ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦ_bij)
  let ψ : M ≃ₜ (Circle × Circle) := eΦ.symm.trans (S1_homeo_Circle.prodCongr S1_homeo_Circle)
  refine ⟨ψ, fun x y => ?_⟩
  obtain ⟨⟨u1, θ1⟩, rfl⟩ := eΦ.surjective x
  obtain ⟨⟨u2, θ2⟩, rfl⟩ := eΦ.surjective y
  have hψ1 : (ψ (eΦ (u1, θ1))).1 = S1_homeo_Circle u1 := by simp [ψ]
  have hψ2 : (ψ (eΦ (u2, θ2))).1 = S1_homeo_Circle u2 := by simp [ψ]
  rw [hψ1, hψ2, S1_homeo_Circle.injective.eq_iff]
  obtain ⟨s1_r, rfl⟩ := QuotientAddGroup.mk_surjective u1
  obtain ⟨s2_r, rfl⟩ := QuotientAddGroup.mk_surjective u2
  let s1 := s1_r - (Int.floor s1_r : ℝ)
  let s2 := s2_r - (Int.floor s2_r : ℝ)
  have hs1 : s1 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s1_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s1_r)⟩
  have hs2 : s2 ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le s2_r), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s2_r)⟩
  have hs1_S1 : (s1 : S1) = (s1_r : S1) := by
    rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor s1_r, ?_⟩
    change (s1_r - (Int.floor s1_r : ℝ)) - s1_r = ((-Int.floor s1_r : ℤ) : ℝ); rw [Int.cast_neg]; ring
  have hs2_S1 : (s2 : S1) = (s2_r : S1) := by
    rw [addCircle_coe_eq_iff]; refine ⟨-Int.floor s2_r, ?_⟩
    change (s2_r - (Int.floor s2_r : ℝ)) - s2_r = ((-Int.floor s2_r : ℤ) : ℝ); rw [Int.cast_neg]; ring
  rw [← hs1_S1, ← hs2_S1]
  change r (Φ ((s1 : S1), θ1)) (Φ ((s2 : S1), θ2)) ↔ (s1 : S1) = (s2 : S1)
  rw [hΦ_eq s1 (Ico_subset_Icc_self hs1), hΦ_eq s2 (Ico_subset_Icc_self hs2),
    hΦ_raw_eq s1 (Ico_subset_Icc_self hs1), hΦ_raw_eq s2 (Ico_subset_Icc_self hs2)]
  have ht1 : C.a + s1 * (b' - C.a) ∈ Ico C.a b' := ⟨by nlinarith [hs1.1], by nlinarith [hs1.2]⟩
  have ht2 : C.a + s2 * (b' - C.a) ∈ Ico C.a b' := ⟨by nlinarith [hs2.1], by nlinarith [hs2.2]⟩
  rw [hΨ0_leaf _ ht1]
  constructor
  · rintro ⟨θ', hθ'⟩
    have hp := hΨ0_inj ⟨ht1, trivial⟩ ⟨ht2, trivial⟩ hθ'
    have h1 : C.a + s1 * (b' - C.a) = C.a + s2 * (b' - C.a) := (Prod.mk.inj hp).1
    have hlen : 0 < b' - C.a := sub_pos.mpr hab'
    have : s1 = s2 := by nlinarith
    rw [this]
  · intro hS1
    rw [addCircle_coe_eq_iff] at hS1
    rcases hS1 with ⟨m, hm⟩
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |s1 - s2| < 1 := abs_lt.mpr ⟨by linarith [hs1.1, hs2.2], by linarith [hs1.2, hs2.1]⟩
      rw [hm] at h2; linarith
    subst hm0; simp only [Int.cast_zero] at hm
    have hs_eq : s1 = s2 := by linarith
    exact ⟨H_s s2 (Ico_subset_Icc_self hs2) θ2, by rw [hs_eq]⟩

-- Main classification theorem via finite tube cover and strong induction on uncovered core endpoints.
set_option maxHeartbeats 800000 in
lemma main_dichotomy {A : Set (OpenPartialHomeomorph M H2)} {r : Setoid M}
    (hA_sub : A ⊆ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (hA_cov : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA_pos : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      0 < LinearMap.det (transDeriv e e' x : E2 →ₗ[ℝ] E2))
    (hFol : IsFoliation M r)
    (hLeaf : ∀ x : M, Nonempty ({y : M | r x y} ≃ₜ Circle)) :
    (∃ ψ : M ≃ₜ (Icc (0 : ℝ) 1 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨
    (∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) := by
  classical
  -- 1. Build a local OrientedCyl and open core U x around every x : M!
  have htube (x : M) := exists_orientedCyl_at hA_sub hA_cov hA_pos hFol hLeaf x
  let Tx (x : M) : OrientedCyl A r := Classical.choose (htube x)
  let tx (x : M) : ℝ := Classical.choose (Classical.choose_spec (htube x))
  have hTx_spec (x : M) := Classical.choose_spec (Classical.choose_spec (htube x))
  let rLo (x : M) : ℝ := if IsBdyPt A r x then (Tx x).a else ((Tx x).a + tx x) / 2
  let rHi (x : M) : ℝ := (tx x + (Tx x).b) / 2
  have hr_order (x : M) : (Tx x).a ≤ rLo x ∧ rLo x ≤ tx x ∧ tx x < rHi x ∧ rHi x < (Tx x).b ∧
      (IsBdyPt A r x → rLo x = (Tx x).a ∧ tx x = (Tx x).a) ∧
      (¬ IsBdyPt A r x → (Tx x).a < rLo x ∧ rLo x < tx x) := by
    by_cases hb : IsBdyPt A r x
    · have hteq : tx x = (Tx x).a := ((hTx_spec x).2.2.2.1 hb).2
      have hrLo : rLo x = (Tx x).a := by simp only [rLo, if_pos hb]
      have hrHi : rHi x = ((Tx x).a + (Tx x).b) / 2 := by simp only [rHi, hteq]
      refine ⟨by rw [hrLo], by rw [hrLo, hteq], by rw [hteq, hrHi]; linarith [(Tx x).hab],
        by rw [hrHi]; linarith [(Tx x).hab], fun _ => ⟨hrLo, hteq⟩, fun h => absurd hb h⟩
    · have htoo : tx x ∈ Ioo (Tx x).a (Tx x).b := ((hTx_spec x).2.2.2.2 hb).2
      simp only [rLo, rHi, if_neg hb]
      exact ⟨by linarith [htoo.1], by linarith [htoo.1], by linarith [htoo.2], by linarith [htoo.2],
        fun h => absurd h hb, fun _ => ⟨by linarith [htoo.1], by linarith [htoo.1]⟩⟩
  let Ux (x : M) : Set M :=
    if IsBdyPt A r x then (Tx x).toFun '' (Ico (rLo x) (rHi x) ×ˢ univ)
    else (Tx x).toFun '' (Ioo (rLo x) (rHi x) ×ˢ univ)
  have hUx_open (x : M) : IsOpen (Ux x) := by
    have ho := hr_order x
    have hrb_f : (Tx x).rightBdy = false := (hTx_spec x).2.2.1
    let Tsub := (Tx x).restrict (a' := rLo x) (b' := rHi x) (lt_of_le_of_lt ho.2.1 ho.2.2.1)
      ho.1 ho.2.2.2.1.le (decide (IsBdyPt A r x)) false
      (by
        by_cases hb : IsBdyPt A r x
        · have hlb_t : (Tx x).leftBdy = true := ((hTx_spec x).2.2.2.1 hb).1
          simp [hb, hlb_t, (ho.2.2.2.2.1 hb).1]
        · have hlb_f : (Tx x).leftBdy = false := ((hTx_spec x).2.2.2.2 hb).1
          simp [hb, hlb_f])
      (by simp [hrb_f])
    by_cases hb : IsBdyPt A r x
    · simp only [Ux, if_pos hb]; exact Tsub.hopen_left (by change decide (IsBdyPt A r x) = true; simp [hb])
    · simp only [Ux, if_neg hb]; exact Tsub.hopen_int
  have hUx_mem (x : M) : x ∈ Ux x := by
    obtain ⟨θ, hθ⟩ := ((Tx x).hleaf (tx x) (hTx_spec x).1 0 x).mp (Setoid.symm (hTx_spec x).2.1)
    have ho := hr_order x
    by_cases hb : IsBdyPt A r x
    · simp only [Ux, if_pos hb]
      exact ⟨(tx x, θ), ⟨⟨ho.2.1, ho.2.2.1⟩, trivial⟩, hθ⟩
    · simp only [Ux, if_neg hb]
      exact ⟨(tx x, θ), ⟨⟨(ho.2.2.2.2.2 hb).2, ho.2.2.1⟩, trivial⟩, hθ⟩
  -- 2. Finite subcover F : Finset M and finite endpoint set E = F ×ˢ {false, true}!
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open (fun x _ => mem_iUnion.mpr ⟨x, hUx_mem x⟩)
  let E : Finset (M × Bool) := F ×ˢ ({false, true} : Finset Bool)
  let ep (p : M × Bool) : M := if p.2 then (Tx p.1).toFun (rLo p.1, 0) else (Tx p.1).toFun (rHi p.1, 0)
  -- 3. Strong induction on number of uncovered core endpoints!
  have hind : ∀ n : ℕ, ∀ C : OrientedCyl A r,
      (C.leftBdy = false → ∀ z : M, ¬ IsBdyPt A r z) →
      (E.filter (fun p => ep p ∉ C.toFun '' (Icc C.a C.b ×ˢ univ))).card ≤ n →
      (∃ ψ : M ≃ₜ (Icc (0 : ℝ) 1 × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) ∨
      (∃ ψ : M ≃ₜ (Circle × Circle), ∀ x y : M, r x y ↔ (ψ x).1 = (ψ y).1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C hno_bdy hcard
      by_cases hCrb : C.rightBdy = true
      · -- Right end is a boundary leaf → left end must ALSO be a boundary leaf!
        have hClb : C.leftBdy = true := by
          by_contra hne
          have hfalse : C.leftBdy = false := Bool.eq_false_iff.mpr hne
          have hb : IsBdyPt A r (C.toFun (C.b, 0)) := (C.hbdy_iff C.b (right_mem_Icc.mpr C.hab.le) 0).mpr (Or.inr ⟨hCrb, rfl⟩)
          exact hno_bdy hfalse (C.toFun (C.b, 0)) hb
        exact Or.inl (finish_cylinder C hClb hCrb)
      · have hCrb_f : C.rightBdy = false := Bool.eq_false_iff.mpr hCrb
        have hnb_b : ¬ IsBdyPt A r (C.toFun (C.b, 0)) := by
          rw [C.hbdy_iff C.b (right_mem_Icc.mpr C.hab.le) 0]; simp [hCrb_f, ne_of_gt C.hab]
        -- Find a covering tube Tx x (x ∈ F) whose core Ux x contains C.toFun (C.b, 0)!
        obtain ⟨x, hxF, hxU⟩ := mem_iUnion₂.mp (hFcov (mem_univ (C.toFun (C.b, 0))))
        have htb_ex : ∃ t_b ∈ Ioo (rLo x) (rHi x), r (C.toFun (C.b, 0)) ((Tx x).toFun (t_b, 0)) := by
          have ho := hr_order x
          by_cases hbx : IsBdyPt A r x
          · simp only [Ux, if_pos hbx] at hxU
            rcases hxU with ⟨⟨s, θ⟩, ⟨hs, _⟩, hsEq⟩
            have hs_gt : rLo x < s := lt_of_le_of_ne hs.1 (fun h => by
              have hsb : IsBdyPt A r ((Tx x).toFun (s, θ)) :=
                ((Tx x).hbdy_iff s ⟨ho.1.trans hs.1, hs.2.le.trans ho.2.2.2.1.le⟩ θ).mpr
                  (Or.inl ⟨((hTx_spec x).2.2.2.1 hbx).1, h.symm.trans (ho.2.2.2.2.1 hbx).1⟩)
              rw [hsEq] at hsb; exact hnb_b hsb)
            exact ⟨s, ⟨hs_gt, hs.2⟩, by rw [← hsEq]; exact ((Tx x).hleaf s ⟨ho.1.trans hs.1, hs.2.le.trans ho.2.2.2.1.le⟩ θ _).mpr ⟨0, rfl⟩⟩
          · simp only [Ux, if_neg hbx] at hxU
            rcases hxU with ⟨⟨s, θ⟩, ⟨hs, _⟩, hsEq⟩
            exact ⟨s, hs, by rw [← hsEq]; exact ((Tx x).hleaf s ⟨ho.1.trans hs.1.le, hs.2.le.trans ho.2.2.2.1.le⟩ θ _).mpr ⟨0, rfl⟩⟩
        obtain ⟨t_b, htb_oo, hrel_b⟩ := htb_ex
        have ho := hr_order x
        have htb_Tx : t_b ∈ Ioo (Tx x).a (Tx x).b := ⟨lt_of_le_of_lt ho.1 htb_oo.1, lt_trans htb_oo.2 ho.2.2.2.1⟩
        -- Orient Tx x to match C's transverse direction at C.b!
        obtain ⟨c1, c2, η, _, hc12, htC_in, hsub_C, hc1_lt, _, _, hη_tC, hη_prop, _, hη_ma, _⟩ :=
          cyl_overlap_ori hA_sub hA_cov hA_pos hFol hLeaf C (Tx x) (right_mem_Icc.mpr C.hab.le) hnb_b htb_Tx hrel_b
        have horient_ex : ∃ (T' : OrientedCyl A r) (t_b' rEnd' : ℝ) (pEnd : M × Bool),
            pEnd ∈ E ∧ t_b' ∈ Ioo T'.a T'.b ∧ rEnd' ∈ Ioc t_b' T'.b ∧
            r (C.toFun (C.b, 0)) (T'.toFun (t_b', 0)) ∧
            r (T'.toFun (rEnd', 0)) (ep pEnd) ∧
            (∃ δ > 0, ∀ t ∈ Icc C.a C.b, C.b - δ < t → t < C.b →
              ∃ s ∈ Ioo T'.a t_b', r (C.toFun (t, 0)) (T'.toFun (s, 0))) ∧
            (C.leftBdy = false → rEnd' < T'.b) := by
          rcases hη_ma with hm | ha
          · refine ⟨Tx x, t_b, rHi x, (x, false), Finset.mem_product.mpr ⟨hxF, by simp⟩,
              htb_Tx, ⟨htb_oo.2, ho.2.2.2.1.le⟩, hrel_b, Setoid.refl _, ?_, fun _ => ho.2.2.2.1⟩
            refine ⟨C.b - c1, sub_pos.mpr (hc1_lt C.hab), fun t ht hgt hlt => ?_⟩
            have ht_in : t ∈ Icc c1 c2 := ⟨by linarith, hlt.le.trans htC_in.2⟩
            exact ⟨η t, ⟨(hη_prop t ht_in).1.1, hη_tC ▸ hm ht_in htC_in hlt⟩, (hη_prop t ht_in).2⟩
          · let Tf := (Tx x).flip hA_sub hA_cov hA_pos hFol hLeaf
            refine ⟨Tf, -t_b, -rLo x, (x, true), Finset.mem_product.mpr ⟨hxF, by simp⟩,
              ⟨by change -(Tx x).b < -t_b; linarith [htb_Tx.2], by change -t_b < -(Tx x).a; linarith [htb_Tx.1]⟩,
              ⟨by linarith [htb_oo.1], by change -rLo x ≤ -(Tx x).a; linarith [ho.1]⟩,
              by simpa [Tf, OrientedCyl.flip] using hrel_b,
              by change r ((Tx x).toFun (-(-rLo x), -0)) ((Tx x).toFun (rLo x, 0)); simp,
              ?_, fun hClb_f => ?_⟩
            · refine ⟨C.b - c1, sub_pos.mpr (hc1_lt C.hab), fun t ht hgt hlt => ?_⟩
              have ht_in : t ∈ Icc c1 c2 := ⟨by linarith, hlt.le.trans htC_in.2⟩
              have hη_gt : t_b < η t := hη_tC ▸ ha ht_in htC_in hlt
              exact ⟨-η t, ⟨by change -(Tx x).b < -η t; linarith [(hη_prop t ht_in).1.2], by linarith⟩,
                by simpa [Tf, OrientedCyl.flip] using (hη_prop t ht_in).2⟩
            · have hnbx : ¬ IsBdyPt A r x := hno_bdy hClb_f x
              change -rLo x < -(Tx x).a; linarith [(ho.2.2.2.2.2 hnbx).1]
        obtain ⟨T', t_b', rEnd', pEnd, hpEnd_E, htb'_T', hrEnd'_I, hrel_b', hep_rel, hdir_b', hrEnd_lt⟩ := horient_ex
        -- Check whether T'(Ioc t_b' rEnd' × S1) hits C(Icc C.a C.b × S1)!
        let S_hit : Set ℝ := {s ∈ Ioc t_b' rEnd' | ∃ t ∈ Icc C.a C.b, r (T'.toFun (s, 0)) (C.toFun (t, 0))}
        by_cases hhit : S_hit.Nonempty
        · -- Subcase A: hits C! Must hit C.a with C.leftBdy = false → finish_torus!
          let sStar := sInf S_hit
          have hbdd : BddBelow S_hit := ⟨t_b', fun s hs => hs.1.1.le⟩
          have hsStar_le : sStar ≤ rEnd' := by
            obtain ⟨s0, hs0⟩ := hhit; exact (csInf_le hbdd hs0).trans hs0.1.2
          have hsStar_ge : t_b' ≤ sStar := le_csInf hhit fun s hs => hs.1.1.le
          -- Show sStar ∈ S_hit and t_b' < sStar via compactness of C(Icc C.a C.b × S1)!
          have hC_closed : IsClosed (C.toFun '' (Icc C.a C.b ×ˢ univ)) :=
            ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn C.hcont).isClosed
          have hsStar_in_C : T'.toFun (sStar, 0) ∈ C.toFun '' (Icc C.a C.b ×ˢ univ) := by
            have hT0_cont : ContinuousOn (fun s => T'.toFun (s, 0)) (Icc t_b' rEnd') :=
              T'.hcont.comp (continuous_id.prodMk continuous_const).continuousOn
                (fun s hs => ⟨⟨htb'_T'.1.le.trans hs.1, hs.2.trans hrEnd'_I.2⟩, trivial⟩)
            have hmem_cl : sStar ∈ closure S_hit := csInf_mem_closure hhit hbdd
            have hsub_hit : S_hit ⊆ (fun s => T'.toFun (s, 0)) ⁻¹' (C.toFun '' (Icc C.a C.b ×ˢ (univ : Set S1))) := by
              rintro s ⟨hsI, t, ht, hr⟩
              obtain ⟨θ', hθ'⟩ := (C.hleaf t ht 0 _).mp (Setoid.symm hr)
              change T'.toFun (s, 0) ∈ C.toFun '' (Icc C.a C.b ×ˢ univ)
              exact ⟨(t, θ'), ⟨ht, trivial⟩, hθ'⟩
            have hpre_closed : IsClosed ((Icc t_b' rEnd') ∩ ((fun s => T'.toFun (s, 0)) ⁻¹' (C.toFun '' (Icc C.a C.b ×ˢ univ)))) :=
              hT0_cont.preimage_isClosed_of_isClosed isClosed_Icc hC_closed
            have hsub2 : S_hit ⊆ (Icc t_b' rEnd') ∩ ((fun s => T'.toFun (s, 0)) ⁻¹' (C.toFun '' (Icc C.a C.b ×ˢ univ))) :=
              fun s hs => ⟨⟨hs.1.1.le, hs.1.2⟩, hsub_hit hs⟩
            have hmem := hpre_closed.closure_subset (closure_mono hsub2 hmem_cl)
            exact hmem.2
          -- Prove t_b' < sStar (cannot accumulate at t_b' from the right because C approaches from the left)!
          have hsStar_gt : t_b' < sStar := by
            by_contra hle; push Not at hle
            have hs_eq : sStar = t_b' := le_antisymm hle hsStar_ge
            -- Pick sequence s_n ∈ S_hit converging to t_b', with C.toFun (t_n, θ_n) = T'.toFun (s_n, 0)!
            have hseq_ex : ∀ m : ℕ, ∃ s ∈ S_hit, s < t_b' + 1 / ((m : ℝ) + 1) := by
              intro m
              have hlt : sInf S_hit < t_b' + 1 / ((m : ℝ) + 1) := by rw [← hs_eq]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
              exact exists_lt_of_csInf_lt hhit hlt
            let sn (m : ℕ) : ℝ := Classical.choose (hseq_ex m)
            have hsn_in (m : ℕ) : sn m ∈ S_hit := (Classical.choose_spec (hseq_ex m)).1
            have hsn_lt (m : ℕ) : sn m < t_b' + 1 / ((m : ℝ) + 1) := (Classical.choose_spec (hseq_ex m)).2
            have hsn_tend : Tendsto sn atTop (𝓝 t_b') := by
              have hdiv : Tendsto (fun m : ℕ => t_b' + 1 / ((m : ℝ) + 1)) atTop (𝓝 (t_b' + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
              rw [add_zero] at hdiv
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
                (fun m => (hsn_in m).1.1.le) (fun m => (hsn_lt m).le)
            have htn_ex (m : ℕ) : ∃ p ∈ Icc C.a C.b ×ˢ (univ : Set S1), C.toFun p = T'.toFun (sn m, 0) := by
              obtain ⟨t, ht, hr⟩ := (hsn_in m).2
              obtain ⟨θ, hθ⟩ := (C.hleaf t ht 0 _).mp (Setoid.symm hr)
              exact ⟨(t, θ), ⟨ht, trivial⟩, hθ⟩
            let pn (m : ℕ) : ℝ × S1 := Classical.choose (htn_ex m)
            have hpn_in (m : ℕ) := (Classical.choose_spec (htn_ex m)).1
            have hpn_eq (m : ℕ) := (Classical.choose_spec (htn_ex m)).2
            obtain ⟨p0, hp0_in, φm, hφm_mono, hφm_tend⟩ :=
              (isCompact_Icc.prod isCompact_univ).tendsto_subseq hpn_in
            have hC_tend : Tendsto (fun m => C.toFun (pn (φm m))) atTop (𝓝 (C.toFun p0)) :=
              (C.hcont.continuousWithinAt hp0_in).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφm_tend
                  (Filter.Eventually.of_forall fun m => hpn_in (φm m)))
            have hT_tend : Tendsto (fun m => T'.toFun (sn (φm m), 0)) atTop (𝓝 (T'.toFun (t_b', 0))) :=
              (T'.hcont.continuousWithinAt ⟨Ioo_subset_Icc_self htb'_T', trivial⟩).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  ((hsn_tend.comp hφm_mono.tendsto_atTop).prodMk_nhds tendsto_const_nhds)
                  (Filter.Eventually.of_forall fun m => ⟨⟨htb'_T'.1.le.trans (hsn_in (φm m)).1.1.le,
                    (hsn_in (φm m)).1.2.trans hrEnd'_I.2⟩, trivial⟩))
            have hlim_eq : C.toFun p0 = T'.toFun (t_b', 0) :=
              tendsto_nhds_unique hC_tend (hT_tend.congr fun m => (hpn_eq (φm m)).symm)
            have hp0_b : p0.1 = C.b := by
              have hr1 : r (C.toFun (p0.1, 0)) (C.toFun (C.b, 0)) := by
                have h1 := (C.hleaf p0.1 hp0_in.1 0 _).mpr ⟨p0.2, rfl⟩
                exact Setoid.trans h1 (hlim_eq.symm ▸ Setoid.symm hrel_b')
              obtain ⟨θ', hθ'⟩ := (C.hleaf p0.1 hp0_in.1 0 _).mp hr1
              have hp0_mem : (p0.1, θ') ∈ Icc C.a C.b ×ˢ (univ : Set S1) := ⟨hp0_in.1, trivial⟩
              exact (Prod.mk.inj (C.hinj hp0_mem ⟨right_mem_Icc.mpr C.hab.le, trivial⟩ hθ')).1
            obtain ⟨δd, hδdpos, hδd⟩ := hdir_b'
            have hev_close : ∀ᶠ m in atTop, C.b - δd < (pn (φm m)).1 := by
              have hgt_p0 : C.b - δd < p0.1 := by rw [hp0_b]; linarith [hδdpos]
              exact (continuous_fst.continuousAt.tendsto.comp hφm_tend) (isOpen_Ioi.mem_nhds hgt_p0)
            obtain ⟨m, hm⟩ := hev_close.exists
            have ht_ne_b : (pn (φm m)).1 ≠ C.b := by
              intro hEq
              have hr1 : r (T'.toFun (sn (φm m), 0)) (T'.toFun (t_b', 0)) := by
                have h1 : r (C.toFun (pn (φm m))) (C.toFun (C.b, 0)) := by
                  rw [← hEq]; exact (C.hleaf _ (hpn_in (φm m)).1 _ _).mpr ⟨0, rfl⟩
                exact Setoid.trans (hpn_eq (φm m) ▸ h1) hrel_b'
              obtain ⟨θ', hθ'⟩ := (T'.hleaf (sn (φm m)) ⟨htb'_T'.1.le.trans (hsn_in (φm m)).1.1.le, (hsn_in (φm m)).1.2.trans hrEnd'_I.2⟩ 0 _).mp hr1
              have heqs := (Prod.mk.inj (T'.hinj ⟨⟨htb'_T'.1.le.trans (hsn_in (φm m)).1.1.le, (hsn_in (φm m)).1.2.trans hrEnd'_I.2⟩, trivial⟩
                ⟨Ioo_subset_Icc_self htb'_T', trivial⟩ hθ')).1
              exact ne_of_gt (hsn_in (φm m)).1.1 heqs
            have ht_lt_b : (pn (φm m)).1 < C.b := lt_of_le_of_ne (hpn_in (φm m)).1.2 ht_ne_b
            obtain ⟨s', hs', hrs'⟩ := hδd (pn (φm m)).1 (hpn_in (φm m)).1 hm ht_lt_b
            have hr_same : r (T'.toFun (s', 0)) (T'.toFun (sn (φm m), 0)) := by
              have h1 : r (C.toFun ((pn (φm m)).1, 0)) (T'.toFun (sn (φm m), 0)) := by
                rw [← hpn_eq (φm m)]; exact (C.hleaf _ (hpn_in (φm m)).1 0 _).mpr ⟨(pn (φm m)).2, rfl⟩
              exact Setoid.trans (Setoid.symm hrs') h1
            obtain ⟨θ', hθ'⟩ := (T'.hleaf s' ⟨hs'.1.le, hs'.2.le.trans htb'_T'.2.le⟩ 0 _).mp hr_same
            have heqs : s' = sn (φm m) := (Prod.mk.inj (T'.hinj ⟨⟨hs'.1.le, hs'.2.le.trans htb'_T'.2.le⟩, trivial⟩
              ⟨⟨htb'_T'.1.le.trans (hsn_in (φm m)).1.1.le, (hsn_in (φm m)).1.2.trans hrEnd'_I.2⟩, trivial⟩ hθ')).1
            have hsn_gt : t_b' < sn (φm m) := (hsn_in (φm m)).1.1
            linarith [hs'.2, hsn_gt]
          -- Extract tStar ∈ Icc C.a C.b with C.toFun (tStar, θStar) = T'.toFun (sStar, 0), show tStar = C.a and C.leftBdy = false!
          rcases hsStar_in_C with ⟨⟨tStar, θStar⟩, ⟨htStar, _⟩, htStar_eq⟩
          have hdisj_oo : ∀ s ∈ Ioo t_b' sStar, ∀ t ∈ Icc C.a C.b, ¬ r (T'.toFun (s, 0)) (C.toFun (t, 0)) := by
            intro s hs t ht hr
            have hs_hit : s ∈ S_hit := ⟨⟨hs.1, hs.2.le.trans hsStar_le⟩, t, ht, hr⟩
            exact absurd (csInf_le hbdd hs_hit) (not_le.mpr hs.2)
          have hnot_open_C : ∀ U : Set M, IsOpen U → U ⊆ C.toFun '' (Icc C.a C.b ×ˢ univ) → T'.toFun (sStar, 0) ∉ U := by
            intro U hU_open hU_sub hmemU
            have hT0_c : ContinuousOn (fun s => T'.toFun (s, 0)) (Icc t_b' sStar) :=
              T'.hcont.comp (continuous_id.prodMk continuous_const).continuousOn
                (fun s hs => ⟨⟨htb'_T'.1.le.trans hs.1, (hs.2.trans hsStar_le).trans hrEnd'_I.2⟩, trivial⟩)
            have hnh := (hT0_c.continuousWithinAt (right_mem_Icc.mpr hsStar_gt.le)).preimage_mem_nhdsWithin (hU_open.mem_nhds hmemU)
            obtain ⟨δu, hδupos, hδu⟩ := Metric.mem_nhdsWithin_iff.mp hnh
            let s1 := max ((t_b' + sStar) / 2) (sStar - δu / 2)
            have hs1_oo : s1 ∈ Ioo t_b' sStar := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
            have hs1_inU : T'.toFun (s1, 0) ∈ U := hδu ⟨by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have : sStar - δu / 2 ≤ s1 := le_max_right _ _
              constructor <;> linarith [hs1_oo.2], Ioo_subset_Icc_self hs1_oo⟩
            rcases hU_sub hs1_inU with ⟨⟨t1, θ1⟩, ⟨ht1, _⟩, ht1_eq⟩
            exact hdisj_oo s1 hs1_oo t1 ht1 (by rw [← ht1_eq]; exact (C.hleaf t1 ht1 θ1 _).mpr ⟨0, rfl⟩)
          have htStar_ne_b : tStar ≠ C.b := by
            intro hEq; subst hEq
            have hr1 : r (T'.toFun (sStar, 0)) (T'.toFun (t_b', 0)) := by
              rw [← htStar_eq]
              exact Setoid.trans ((C.hleaf C.b htStar θStar _).mpr ⟨0, rfl⟩) hrel_b'
            obtain ⟨θ', hθ'⟩ := (T'.hleaf sStar ⟨htb'_T'.1.le.trans hsStar_gt.le, hsStar_le.trans hrEnd'_I.2⟩ 0 _).mp hr1
            have heqs := (Prod.mk.inj (T'.hinj ⟨⟨htb'_T'.1.le.trans hsStar_gt.le, hsStar_le.trans hrEnd'_I.2⟩, trivial⟩
              ⟨Ioo_subset_Icc_self htb'_T', trivial⟩ hθ')).1
            exact ne_of_gt hsStar_gt heqs
          have htStar_eq_a : tStar = C.a := by
            by_contra hne
            have htoo : tStar ∈ Ioo C.a C.b := ⟨lt_of_le_of_ne htStar.1 (Ne.symm hne), lt_of_le_of_ne htStar.2 htStar_ne_b⟩
            exact hnot_open_C (C.toFun '' (Ioo C.a C.b ×ˢ univ)) C.hopen_int
              (image_mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
              ⟨(tStar, θStar), ⟨htoo, trivial⟩, htStar_eq⟩
          subst htStar_eq_a
          have hClb_f : C.leftBdy = false := by
            by_contra hne
            have hClb_t : C.leftBdy = true := Bool.eq_true_of_not_eq_false hne
            exact hnot_open_C (C.toFun '' (Ico C.a C.b ×ˢ univ)) (C.hopen_left hClb_t)
              (image_mono (prod_mono Ico_subset_Icc_self Subset.rfl))
              ⟨(C.a, θStar), ⟨left_mem_Ico.mpr C.hab, trivial⟩, htStar_eq⟩
          have hsStar_lt_b : sStar < T'.b := lt_of_le_of_lt hsStar_le (hrEnd_lt hClb_f)
          have hrel_a : r (C.toFun (C.a, 0)) (T'.toFun (sStar, 0)) := by
            rw [← htStar_eq]; exact (C.hleaf C.a htStar 0 _).mpr ⟨θStar, rfl⟩
          exact Or.inr (finish_torus hA_sub hA_cov hA_pos hFol hLeaf C T' hClb_f hCrb_f
            htb'_T' ⟨hsStar_gt, hsStar_lt_b⟩ hrel_b' hdir_b' hdisj_oo hrel_a)
        · -- Subcase B: S_hit = ∅ → glueRight up to rEnd', strictly decreasing uncovered endpoint count!
          have hdisj : ∀ s ∈ Ioc t_b' rEnd', ∀ t ∈ Icc C.a C.b, ¬ r (T'.toFun (s, 0)) (C.toFun (t, 0)) :=
            fun s hs t ht hr => hhit ⟨s, hs, t, ht, hr⟩
          obtain ⟨C', hC'a, hC'b, hC'lb, _, _, _, hC'img⟩ :=
            C.glueRight hA_sub hA_cov hA_pos hFol hLeaf T' hCrb_f htb'_T' hrEnd'_I hrel_b' hdir_b' hdisj
          have hsub_img : C.toFun '' (Icc C.a C.b ×ˢ univ) ⊆ C'.toFun '' (Icc C'.a C'.b ×ˢ univ) := by
            rw [hC'img]; exact subset_union_left
          have hep_not_C : ep pEnd ∉ C.toFun '' (Icc C.a C.b ×ˢ univ) := by
            rintro ⟨⟨t, θ⟩, ⟨ht, _⟩, htEq⟩
            have hr : r (T'.toFun (rEnd', 0)) (C.toFun (t, 0)) :=
              Setoid.trans hep_rel (htEq ▸ (C.hleaf t ht θ _).mpr ⟨0, rfl⟩)
            exact hdisj rEnd' (right_mem_Ioc.mpr hrEnd'_I.1) t ht hr
          have hep_in_C' : ep pEnd ∈ C'.toFun '' (Icc C'.a C'.b ×ˢ univ) := by
            rw [hC'img]; right
            obtain ⟨θ', hθ'⟩ := (T'.hleaf rEnd' ⟨htb'_T'.1.le.trans hrEnd'_I.1.le, hrEnd'_I.2⟩ 0 _).mp hep_rel
            exact ⟨(rEnd', θ'), ⟨right_mem_Icc.mpr hrEnd'_I.1.le, trivial⟩, hθ'⟩
          have hssub : E.filter (fun p => ep p ∉ C'.toFun '' (Icc C'.a C'.b ×ˢ univ)) ⊂
              E.filter (fun p => ep p ∉ C.toFun '' (Icc C.a C.b ×ˢ univ)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun p hp => by rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, fun hpC => hp.2 (hsub_img hpC)⟩, fun hEq => ?_⟩
            have hmem : pEnd ∈ E.filter (fun p => ep p ∉ C.toFun '' (Icc C.a C.b ×ˢ univ)) :=
              Finset.mem_filter.mpr ⟨hpEnd_E, hep_not_C⟩
            rw [← hEq, Finset.mem_filter] at hmem
            exact hmem.2 hep_in_C'
          have hcard_lt : (E.filter (fun p => ep p ∉ C'.toFun '' (Icc C'.a C'.b ×ˢ univ))).card < n :=
            lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
          exact ih _ hcard_lt C' (fun h => hno_bdy (hC'lb ▸ h)) le_rfl
  -- 4. Pick starting cylinder C0 and invoke hind!
  by_cases hbdy : ∃ x : M, IsBdyPt A r x
  · obtain ⟨x0, hx0⟩ := hbdy
    have hClb : (Tx x0).leftBdy = true := ((hTx_spec x0).2.2.2.1 hx0).1
    exact hind E.card (Tx x0) (fun h => absurd h (by rw [hClb]; decide)) (Finset.card_filter_le _ _)
  · push Not at hbdy
    obtain ⟨x0⟩ := (inferInstance : ConnectedSpace M).toNonempty
    exact hind E.card (Tx x0) (fun _ => hbdy) (Finset.card_filter_le _ _)

end ManifoldFoliation

end OMA.P_mo_155201

/-! ### Section 6: Final theorem matching `OMA.S_mo_155201.main` -/

theorem OMA.solution : type_of% @OMA.S_mo_155201.main := by
  intro M _ _ _ _ _ _ hOri r hFol hLeaf
  obtain ⟨A, hA_sub, hA_cov, hA_pos⟩ := hOri
  exact OMA.P_mo_155201.main_dichotomy hA_sub hA_cov hA_pos hFol hLeaf

