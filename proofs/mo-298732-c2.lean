import OMAStatements.S_mo_298732_c2
import Mathlib

namespace P1_mo_298732

open OMA.S_mo_298732_c2 Set

theorem comb {x y r : ℝ} (hr : (x < r ∧ r < y) ∨ (y < r ∧ r < x)) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ r = lam * x + (1 - lam) * y := by
  have hne : x - y ≠ 0 := by rcases hr with h | h <;> intro h' <;> linarith [h.1, h.2]
  refine ⟨(r - y) / (x - y), ?_, ?_, ?_⟩
  · rcases hr with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  · rcases hr with h | h
    · rw [div_lt_one_of_neg (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  · field_simp
    ring

theorem FA {f : ℝ → ℝ} (hf : InF f) {x y r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : f x = f y) (hr : (x < r ∧ r < y) ∨ (y < r ∧ r < x)) : f r = f x := by
  obtain ⟨lam, h0, h1, rfl⟩ := comb hr
  exact hf.2.1 x hx y hy hxy lam h0 h1

theorem FB {f : ℝ → ℝ} (hf : InF f) {x y r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : f y < f x) (hr : (x < r ∧ r < y) ∨ (y < r ∧ r < x)) : f r < f x := by
  obtain ⟨lam, h0, h1, rfl⟩ := comb hr
  exact hf.2.2.1 x hx y hy hxy lam h0 h1

/-- Pointwise argmax criterion for the increasing shape. -/
theorem shape_pt {f : ℝ → ℝ} {c : ℝ} (hconst : ∀ t ∈ Icc (0 : ℝ) c, f t = f c)
    (hmono : StrictMonoOn f (Icc c 1)) {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : x = a ∨ x = b) : (∀ y ∈ Icc a b, f y ≤ f x) ↔ (b ≤ c ∨ x = b) := by
  -- monotonicity on [0,1]
  have hle : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → f y ≤ f z := by
    intro y z hy hyz hz
    rcases le_or_gt y c with h | h
    · rw [hconst y ⟨hy, h⟩]
      rcases le_or_gt z c with h' | h'
      · rw [hconst z ⟨by linarith, h'⟩]
      · exact (hmono ⟨le_refl c, by linarith⟩ ⟨h'.le, hz⟩ h').le
    · exact hmono.monotoneOn ⟨h.le, by linarith⟩ ⟨by linarith, hz⟩ hyz
  have hlt : ∀ y z, 0 ≤ y → y < z → z ≤ 1 → c < z → f y < f z := by
    intro y z hy hyz hz hcz
    rcases le_or_gt y c with h | h
    · rw [hconst y ⟨hy, h⟩]
      exact hmono ⟨le_refl c, by linarith⟩ ⟨hcz.le, hz⟩ hcz
    · exact hmono ⟨h.le, by linarith⟩ ⟨by linarith, hz⟩ hyz
  constructor
  · intro hmax
    by_contra hcon
    push Not at hcon
    obtain ⟨hcb, hxb⟩ := hcon
    have hxa : x = a := hx.resolve_right hxb
    have hab' : a < b := lt_of_le_of_ne hab (fun h => hxb (hxa.trans h))
    have h1 := hmax b ⟨hab, le_refl b⟩
    rw [hxa] at h1
    linarith [hlt a b ha hab' hb hcb]
  · rintro (h | h) y hy
    · have hxc : x ≤ c := by rcases hx with rfl | rfl <;> linarith
      have hx0 : 0 ≤ x := by rcases hx with rfl | rfl <;> linarith
      rw [hconst y ⟨by linarith [hy.1], by linarith [hy.2]⟩, hconst x ⟨hx0, hxc⟩]
    · rw [h]; exact hle y b (by linarith [hy.1]) hy.2 hb

/-- Pointwise argmax criterion for the decreasing shape. -/
theorem shape_pt' {f : ℝ → ℝ} {d : ℝ} (hconst : ∀ t ∈ Icc d (1 : ℝ), f t = f d)
    (hanti : StrictAntiOn f (Icc 0 d)) {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : x = a ∨ x = b) : (∀ y ∈ Icc a b, f y ≤ f x) ↔ (d ≤ a ∨ x = a) := by
  have hle : ∀ y z, 0 ≤ y → y ≤ z → z ≤ 1 → f z ≤ f y := by
    intro y z hy hyz hz
    rcases le_or_gt d z with h | h
    · rw [hconst z ⟨h, hz⟩]
      rcases le_or_gt d y with h' | h'
      · rw [hconst y ⟨h', by linarith⟩]
      · exact (hanti ⟨hy, h'.le⟩ ⟨by linarith, le_refl d⟩ h').le
    · exact hanti.antitoneOn ⟨hy, by linarith⟩ ⟨by linarith, h.le⟩ hyz
  have hlt : ∀ y z, 0 ≤ y → y < z → z ≤ 1 → y < d → f z < f y := by
    intro y z hy hyz hz hyd
    rcases le_or_gt d z with h | h
    · rw [hconst z ⟨h, hz⟩]
      exact hanti ⟨hy, hyd.le⟩ ⟨by linarith, le_refl d⟩ hyd
    · exact hanti ⟨hy, by linarith⟩ ⟨by linarith, h.le⟩ hyz
  constructor
  · intro hmax
    by_contra hcon
    push Not at hcon
    obtain ⟨had, hxa⟩ := hcon
    have hxb : x = b := hx.resolve_left hxa
    have hab' : a < b := lt_of_le_of_ne hab (fun h => hxa (hxb.trans h.symm))
    have h1 := hmax a ⟨le_refl a, hab⟩
    rw [hxb] at h1
    linarith [hlt a b ha hab' hb had]
  · rintro (h | h) y hy
    · have hxd : d ≤ x := by rcases hx with rfl | rfl <;> linarith
      have hx1 : x ≤ 1 := by rcases hx with rfl | rfl <;> linarith
      rw [hconst y ⟨by linarith [hy.1], by linarith [hy.2]⟩, hconst x ⟨hxd, hx1⟩]
    · rw [h]; exact hle a y ha hy.1 (by linarith [hy.2])

theorem shape_count {f : ℝ → ℝ} {c : ℝ} (hconst : ∀ t ∈ Icc (0 : ℝ) c, f t = f c)
    (hmono : StrictMonoOn f (Icc c 1)) (S : Finset (ℝ × ℝ × ℝ)) (hS : Valid S) :
    count f S = (S.filter fun s => s.2.2 ≤ c ∨ s.1 = s.2.2).card := by
  classical
  unfold count
  congr 1
  apply Finset.filter_congr
  intro s hs
  obtain ⟨h1, h2, h3, h4⟩ := hS s hs
  exact shape_pt hconst hmono h1 h2 h3 h4

theorem shape_count' {f : ℝ → ℝ} {d : ℝ} (hconst : ∀ t ∈ Icc d (1 : ℝ), f t = f d)
    (hanti : StrictAntiOn f (Icc 0 d)) (S : Finset (ℝ × ℝ × ℝ)) (hS : Valid S) :
    count f S = (S.filter fun s => d ≤ s.2.1 ∨ s.1 = s.2.1).card := by
  classical
  unfold count
  congr 1
  apply Finset.filter_congr
  intro s hs
  obtain ⟨h1, h2, h3, h4⟩ := hS s hs
  exact shape_pt' hconst hanti h1 h2 h3 h4

theorem forward (f : ℝ → ℝ) (hf : InF f) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ((∀ S, Valid S → count f S = (S.filter fun s => s.2.2 ≤ c ∨ s.1 = s.2.2).card) ∨
       (∀ S, Valid S → count f S = (S.filter fun s => 1 - c ≤ s.2.1 ∨ s.1 = s.2.1).card)) := by
  have hc : Continuous f := hf.1
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  set m := f t0 with hm
  have hmin' : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ f t := fun t ht => hmin ht
  -- one endpoint is a minimum point
  have hend : f 0 = m ∨ f 1 = m := by
    by_contra hne
    push Not at hne
    have hm0 : m < f 0 := lt_of_le_of_ne (hmin' 0 h0I) (Ne.symm hne.1)
    have hm1 : m < f 1 := lt_of_le_of_ne (hmin' 1 h1I) (Ne.symm hne.2)
    have ht00 : 0 < t0 := lt_of_le_of_ne ht0.1 (fun h => by have := congrArg f h; linarith)
    have ht01 : t0 < 1 := lt_of_le_of_ne ht0.2 (fun h => by have := congrArg f h; linarith)
    rcases le_total (f 1) (f 0) with h | h
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht0.1 hc.continuousOn ⟨hm1.le, h⟩
      have hst : s < t0 := lt_of_le_of_ne hs.2 (fun h' => by have := congrArg f h'; linarith)
      have := FA hf ⟨hs.1, by linarith⟩ h1I hfs (Or.inl ⟨hst, ht01⟩)
      linarith
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc ht0.2 hc.continuousOn ⟨hm0.le, h⟩
      have hst : t0 < s := lt_of_le_of_ne hs.1 (fun h' => by have := congrArg f h'; linarith)
      have := FA hf h0I ⟨by linarith, hs.2⟩ hfs.symm (Or.inl ⟨ht00, hst⟩)
      linarith
  -- not both
  have hnot : ¬ (f 0 = m ∧ f 1 = m) := by
    rintro ⟨h0, h1⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf.2.2.2
    have hall : ∀ t ∈ Icc (0 : ℝ) 1, f t = m := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, h0]
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', h1]
      rw [FA hf h0I h1I (h0.trans h1.symm) (Or.inl ⟨h, h'⟩), h0]
    exact hxy ((hall x hx).trans (hall y hy).symm)
  set L : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ f t = m} with hL
  have hLc : IsClosed L := isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hLb : BddAbove L := ⟨1, fun t ht => ht.1.2⟩
  have hLb' : BddBelow L := ⟨0, fun t ht => ht.1.1⟩
  rcases hend with h0 | h1
  · have h1 : f 1 ≠ m := fun h1 => hnot ⟨h0, h1⟩
    have hne : L.Nonempty := ⟨0, h0I, h0⟩
    set c := sSup L
    have hcL : c ∈ L := hLc.csSup_mem hne hLb
    have hc0 : 0 ≤ c := le_csSup hLb ⟨h0I, h0⟩
    have hc1 : c < 1 := lt_of_le_of_ne hcL.1.2 (fun h => h1 (h ▸ hcL.2))
    have hconst : ∀ t ∈ Icc (0 : ℝ) c, f t = f c := by
      intro t ht
      rw [hcL.2]
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, h0]
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', hcL.2]
      rw [FA hf h0I hcL.1 (h0.trans hcL.2.symm) (Or.inl ⟨h, h'⟩), h0]
    have hgt : ∀ t ∈ Icc (0 : ℝ) 1, c < t → m < f t := by
      intro t ht hct
      refine lt_of_le_of_ne (hmin' t ht) (fun h => ?_)
      have := le_csSup hLb ⟨ht, h.symm⟩
      linarith
    have hinj : InjOn f (Icc c 1) := by
      intro x hx y hy hxy
      by_contra hne'
      have key : ∀ u v, u ∈ Icc c 1 → v ∈ Icc c 1 → u < v → f u = f v → False := by
        intro u v hu hv huv hfuv
        rcases eq_or_lt_of_le hu.1 with h | h
        · have := hgt v ⟨by linarith, hv.2⟩ (by linarith)
          rw [← hfuv, ← h, hcL.2] at this
          exact lt_irrefl _ this
        · have hv' := hgt v ⟨by linarith, hv.2⟩ (by linarith)
          rw [← hcL.2] at hv'
          have := FB hf ⟨by linarith, hv.2⟩ hcL.1 hv' (Or.inr ⟨h, huv⟩)
          rw [hfuv] at this
          exact lt_irrefl _ this
      rcases lt_or_gt_of_ne hne' with h | h
      · exact key x y hx hy h hxy
      · exact key y x hy hx h hxy.symm
    have hmono : StrictMonoOn f (Icc c 1) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc hc1.le (by rw [hcL.2]; exact hmin' 1 h1I)
        hc.continuousOn hinj
    exact ⟨c, hc0, hc1, Or.inl fun S hS => shape_count hconst hmono S hS⟩
  · have h0 : f 0 ≠ m := fun h0 => hnot ⟨h0, h1⟩
    have hne : L.Nonempty := ⟨1, h1I, h1⟩
    set d := sInf L
    have hdL : d ∈ L := hLc.csInf_mem hne hLb'
    have hd1 : d ≤ 1 := csInf_le hLb' ⟨h1I, h1⟩
    have hd0 : 0 < d := lt_of_le_of_ne hdL.1.1 (fun h => h0 (h ▸ hdL.2))
    have hconst : ∀ t ∈ Icc d (1 : ℝ), f t = f d := by
      intro t ht
      rw [hdL.2]
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, h1]
      rcases eq_or_lt_of_le ht.1 with h' | h'
      · rw [← h', hdL.2]
      rw [FA hf h1I hdL.1 (h1.trans hdL.2.symm) (Or.inr ⟨h', h⟩), h1]
    have hgt : ∀ t ∈ Icc (0 : ℝ) 1, t < d → m < f t := by
      intro t ht hct
      refine lt_of_le_of_ne (hmin' t ht) (fun h => ?_)
      have := csInf_le hLb' ⟨ht, h.symm⟩
      linarith
    have hinj : InjOn f (Icc 0 d) := by
      intro x hx y hy hxy
      by_contra hne'
      have key : ∀ u v, u ∈ Icc 0 d → v ∈ Icc 0 d → u < v → f u = f v → False := by
        intro u v hu hv huv hfuv
        rcases eq_or_lt_of_le hv.2 with h | h
        · have := hgt u ⟨hu.1, by linarith⟩ (by linarith)
          rw [hfuv, h, hdL.2] at this
          exact lt_irrefl _ this
        · have hu' := hgt u ⟨hu.1, by linarith⟩ (by linarith)
          rw [← hdL.2] at hu'
          have := FB hf ⟨hu.1, by linarith⟩ hdL.1 hu' (Or.inl ⟨huv, h⟩)
          rw [← hfuv] at this
          exact lt_irrefl _ this
      rcases lt_or_gt_of_ne hne' with h | h
      · exact key x y hx hy h hxy
      · exact key y x hy hx h hxy.symm
    have hanti : StrictAntiOn f (Icc 0 d) :=
      ContinuousOn.strictAntiOn_of_injOn_Icc hd0.le (by rw [hdL.2]; exact hmin' 0 h0I)
        hc.continuousOn hinj
    refine ⟨1 - d, by linarith, by linarith, Or.inr fun S hS => ?_⟩
    rw [sub_sub_cancel]
    exact shape_count' hconst hanti S hS

theorem inF_up (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) : InF (fun t => max t c) := by
  refine ⟨continuous_id.max continuous_const, ?_, ?_, ⟨1, ⟨zero_le_one, le_refl 1⟩, 0,
    ⟨le_refl 0, zero_le_one⟩, ?_⟩⟩
  · intro x hx y hy hxy lam h0 h1
    simp only at hxy ⊢
    rcases le_total x c with hxc | hxc <;> rcases le_total y c with hyc | hyc
    · rw [max_eq_right hxc, max_eq_right (by nlinarith)]
    · rw [max_eq_right hxc, max_eq_left hyc] at hxy
      rw [max_eq_right hxc]
      have : y = c := hxy.symm
      subst this
      rw [max_eq_right (by nlinarith)]
    · rw [max_eq_left hxc, max_eq_right hyc] at hxy
      have : x = c := hxy
      subst this
      rw [max_eq_right (by nlinarith), max_eq_right (le_refl _)]
    · rw [max_eq_left hxc, max_eq_left hyc] at hxy
      subst hxy
      have : lam * x + (1 - lam) * x = x := by ring
      rw [this]
  · intro x hx y hy hxy lam h0 h1
    simp only at hxy ⊢
    have hcx : c < x := by
      by_contra h; push Not at h
      rw [max_eq_right h] at hxy
      exact absurd hxy (not_lt.mpr (le_max_right y c))
    rw [max_eq_left hcx.le] at hxy ⊢
    have hyx : y < x := lt_of_le_of_lt (le_max_left y c) hxy
    apply max_lt _ hcx
    nlinarith
  · simp only
    rw [max_eq_left hc1.le, max_eq_right hc0]
    exact hc1.ne'

theorem inF_down (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) : InF (fun t => max (1 - t) c) := by
  have hup := inF_up c hc0 hc1
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcomb : ∀ lam x y : ℝ, 1 - (lam * x + (1 - lam) * y) = lam * (1 - x) + (1 - lam) * (1 - y) := by
    intros; ring
  refine ⟨(continuous_const.sub continuous_id).max continuous_const, ?_, ?_, ?_⟩
  · intro x hx y hy hxy lam h0 h1
    simp only at hxy ⊢
    rw [hcomb]
    exact hup.2.1 (1 - x) (hI x hx) (1 - y) (hI y hy) hxy lam h0 h1
  · intro x hx y hy hxy lam h0 h1
    simp only at hxy ⊢
    rw [hcomb]
    exact hup.2.2.1 (1 - x) (hI x hx) (1 - y) (hI y hy) hxy lam h0 h1
  · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, 1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
    simp only [sub_zero, sub_self]
    rw [max_eq_left hc1.le, max_eq_right hc0]
    exact hc1.ne'

end P1_mo_298732

open P1_mo_298732 Set in
theorem OMA.solution : type_of% @OMA.S_mo_298732_c2.main := by
  refine ⟨forward, ?_, ?_⟩
  · intro c hc0 hc1
    refine ⟨fun t => max t c, inF_up c hc0 hc1, fun S hS => shape_count ?_ ?_ S hS⟩
    · intro t ht
      show max t c = max c c
      rw [max_eq_right ht.2, max_eq_right (le_refl c)]
    · intro x hx y hy hxy
      show max x c < max y c
      rw [max_eq_left hx.1, max_eq_left hy.1]
      exact hxy
  · intro c hc0 hc1
    refine ⟨fun t => max (1 - t) c, inF_down c hc0 hc1, fun S hS => shape_count' ?_ ?_ S hS⟩
    · intro t ht
      show max (1 - t) c = max (1 - (1 - c)) c
      rw [max_eq_right (show 1 - t ≤ c by linarith [ht.1]), max_eq_right (show 1 - (1 - c) ≤ c by linarith)]
    · intro x hx y hy hxy
      show max (1 - y) c < max (1 - x) c
      rw [max_eq_left (show c ≤ 1 - x by linarith [hx.2]), max_eq_left (show c ≤ 1 - y by linarith [hy.2])]
      linarith
