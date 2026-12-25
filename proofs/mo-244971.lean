import OMAStatements.S_mo_244971
import Mathlib

namespace OMA_H_S
open OMA.S_mo_244971 Set Filter Topology

lemma mU {s t : Set ℝ} (hs : IsMeagre s) (ht : IsMeagre t) : IsMeagre (s ∪ t) := by
  unfold IsMeagre at *
  rw [compl_union]
  exact inter_mem hs ht

lemma mC {s : Set ℝ} (hs : s.Countable) : IsMeagre s :=
  residual_of_dense_Gδ hs.isGδ_compl (hs.dense_compl ℝ)

lemma nm {s : Set ℝ} (h : IsOpen s) (hne : s.Nonempty) : ¬ IsMeagre s := by
  intro hm
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual hm).inter_open_nonempty s h hne
  exact hx' hx

lemma homeoCat (h : ℝ ≃ₜ ℝ) : IsCat h.toEquiv := by
  refine ⟨h.continuous.measurable, h.symm.continuous.measurable, fun A => ?_⟩
  have key : ∀ (k : ℝ ≃ₜ ℝ) (B : Set ℝ), IsMeagre B → IsMeagre (k '' B) := by
    intro k B hB
    rw [k.image_eq_preimage_symm]
    exact hB.preimage_of_isOpenMap k.symm.continuous k.symm.isOpenMap
  constructor
  · intro hA
    have := key h.symm _ hA
    change IsMeagre (h.symm '' (h '' A)) at this
    simpa [image_image] using this
  · exact key h A

def G : Subgroup (Equiv.Perm ℝ) where
  carrier := {g | IsCat g}
  one_mem' := homeoCat (Homeomorph.refl ℝ)
  mul_mem' := by
    intro a b ha hb
    refine ⟨ha.1.comp hb.1, hb.2.1.comp ha.2.1, fun A => ?_⟩
    rw [Equiv.Perm.coe_mul, image_comp, ha.2.2, hb.2.2]
  inv_mem' := by
    intro a ha
    refine ⟨ha.2.1, ha.1, fun A => ?_⟩
    have := ha.2.2 (a.symm '' A)
    rw [a.image_symm_image] at this
    exact this.symm

lemma swapCat (a b : ℝ) : IsCat (Equiv.swap a b) := by
  have m : Measurable (Equiv.swap a b) := by
    have : (Equiv.swap a b : ℝ → ℝ) = fun x => if x = a then b else if x = b then a else x := by
      funext x
      rw [Equiv.swap_apply_def]
    rw [this]
    exact Measurable.ite (measurableSet_singleton a) measurable_const
      (Measurable.ite (measurableSet_singleton b) measurable_const measurable_id)
  have key : ∀ B : Set ℝ, IsMeagre B → IsMeagre (Equiv.swap a b '' B) := by
    intro B hB
    refine (mU hB (mC ((countable_singleton b).insert a))).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs
    · right; simp
    · right; simp
    · left; exact hx
  refine ⟨m, by rwa [Equiv.symm_swap], fun A => ⟨fun h => ?_, key A⟩⟩
  have := key _ h
  rwa [image_image, show (fun x => Equiv.swap a b (Equiv.swap a b x)) = id by
    funext x; simp, image_id] at this

lemma part1 (C : Subgroup (Equiv.Perm ℝ)) (hc : (C : Set (Equiv.Perm ℝ)).Countable)
    (hn : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) : C = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro c hcC
  by_contra h1
  obtain ⟨x0, hx0⟩ : ∃ x, c x ≠ x := by
    by_contra h
    push Not at h
    exact h1 (Equiv.ext h)
  have : ({x0}ᶜ : Set ℝ).Countable := by
    have hsub : ({x0}ᶜ : Set ℝ) ⊆ insert (c x0) ((fun d : Equiv.Perm ℝ => d x0) '' C) := by
      intro y hy
      by_cases hyc : y = c x0
      · left; exact hyc
      right
      refine ⟨_, hn _ (swapCat (c x0) y) c hcC, ?_⟩
      have e : Equiv.swap (c x0) y x0 = x0 :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hx0) (fun h => hy h.symm)
      simp [Equiv.Perm.mul_apply, Equiv.swap_inv, e]
    exact ((hc.image _).insert _).mono hsub
  have huniv : (univ : Set ℝ).Countable := by
    rw [← union_compl_self {x0}]
    exact (countable_singleton _).union this
  exact Cardinal.not_countable_real huniv

def st (p q t x : ℝ) : ℝ := x + (t - 1) * (max (x - q) 0 + min (x - p) 0)

lemma st_inv {p q t : ℝ} (h : p < q) (ht : 0 < t) (x : ℝ) : st p q t⁻¹ (st p q t x) = x := by
  unfold st
  rcases le_or_gt x p with h1 | h1
  · rw [max_eq_right (by linarith : x - q ≤ 0), min_eq_left (by linarith : x - p ≤ 0)]
    have e : x + (t - 1) * (0 + (x - p)) = p + t * (x - p) := by ring
    have : t * (x - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)
    rw [e, max_eq_right (by linarith), min_eq_left (by linarith)]
    field_simp
    ring
  rcases le_or_gt x q with h2 | h2
  · have a : max (x - q) 0 = 0 := max_eq_right (by linarith)
    have b : min (x - p) 0 = 0 := min_eq_right (by linarith)
    simp [a, b]
  · rw [max_eq_left (by linarith : 0 ≤ x - q), min_eq_right (by linarith : 0 ≤ x - p)]
    have e : x + (t - 1) * (x - q + 0) = q + t * (x - q) := by ring
    have : 0 < t * (x - q) := mul_pos ht (by linarith)
    rw [e, max_eq_left (by linarith), min_eq_right (by linarith)]
    field_simp
    ring

noncomputable def sh {p q t : ℝ} (h : p < q) (ht : 0 < t) : ℝ ≃ₜ ℝ where
  toFun := st p q t
  invFun := st p q t⁻¹
  left_inv := st_inv h ht
  right_inv x := by
    have := st_inv h (inv_pos.2 ht) x
    rwa [inv_inv] at this
  continuous_toFun := by unfold st; fun_prop
  continuous_invFun := by unfold st; fun_prop

lemma part2 (C : Subgroup (Equiv.Perm ℝ)) (hCG : C ≤ G)
    (hQ : ∃ Q : Set (Equiv.Perm ℝ), Q.Countable ∧ ∀ c ∈ C, ∃ q ∈ Q, Gen fun x => c x = q x)
    (hn : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C) : ∀ c ∈ C, Gen fun x => c x = x := by
  intro c hc
  obtain ⟨Q, hQc, hQ⟩ := hQ
  by_contra hne
  have : ∃ p q : ℚ, (p:ℝ) < q ∧
      ¬ IsMeagre {x : ℝ | x ∈ Ioo (p:ℝ) q ∧ c x ∉ Ioo (p:ℝ) q} := by
    by_contra h
    push Not at h
    apply hne
    have : IsMeagre (⋃ i : {i : ℚ × ℚ // (i.1:ℝ) < i.2},
        {x : ℝ | x ∈ Ioo (i.1.1:ℝ) i.1.2 ∧ c x ∉ Ioo (i.1.1:ℝ) i.1.2}) :=
      isMeagre_iUnion fun i => h _ _ i.2
    refine this.mono ?_
    intro x (hx : c x ≠ x)
    have hd : 0 < |c x - x| := abs_pos.2 (sub_ne_zero.2 hx)
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - |c x - x| / 2 < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + |c x - x| / 2 by linarith)
    refine mem_iUnion.2 ⟨⟨(p, q), hp2.trans hq1⟩, ⟨hp2, hq1⟩, fun hcx => ?_⟩
    obtain ⟨u, v⟩ := hcx
    dsimp only at u v
    have : |c x - x| < |c x - x| := abs_lt.2 ⟨by linarith, by linarith⟩
    exact lt_irrefl _ this
  obtain ⟨p, q, hpq, hB⟩ := this
  have hg : ∀ t : Ioi (0:ℝ), ∃ r ∈ Q, Gen fun x =>
      ((sh hpq t.2).toEquiv * c * (sh hpq t.2).toEquiv⁻¹) x = r x :=
    fun t => hQ _ (hn _ (homeoCat _) c hc)
  choose r hrQ hr using hg
  have : ¬ Function.Injective (fun t => (⟨r t, hrQ t⟩ : Q)) := by
    intro hi
    have : Countable Q := hQc.to_subtype
    have : Countable (Ioi (0:ℝ)) := hi.countable
    have : Countable ℝ := Function.Injective.countable
      (f := fun x => (⟨Real.exp x, Real.exp_pos x⟩ : Ioi (0:ℝ)))
      (fun a b h => Real.exp_injective (congrArg Subtype.val h))
    exact not_countable (α := ℝ) this
  obtain ⟨s, t, hst, hne'⟩ := Function.not_injective_iff.1 this
  have hrst : r s = r t := congrArg Subtype.val hst
  apply hB
  refine (mU (mU (hr s) (hr t)) (mC ((countable_singleton (c.symm q)).insert (c.symm p)))).mono ?_
  intro x ⟨hx1, hx2⟩
  by_contra hcon
  simp only [mem_union, not_or, mem_setOf_eq, not_not, mem_insert_iff, mem_singleton_iff] at hcon
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
  have fix : ∀ u : Ioi (0:ℝ), (sh hpq u.2).toEquiv.symm x = x := by
    intro u
    rw [Equiv.symm_apply_eq]
    change x = st p q u x
    unfold st
    rw [max_eq_right (by linarith [hx1.2]), min_eq_right (by linarith [hx1.1])]
    ring
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, fix] at h1 h2
  rw [hrst, ← h2] at h1
  change st p q s (c x) = st p q t (c x) at h1
  unfold st at h1
  have hs : (s:ℝ) - t ≠ 0 := sub_ne_zero.2 (fun h => hne' (Subtype.ext h))
  have h5 : ((s:ℝ) - t) * (max (c x - q) 0 + min (c x - p) 0) = 0 := by linear_combination h1
  have h6 := (mul_eq_zero.1 h5).resolve_left hs
  have np : c x ≠ p := fun h => h3 (by rw [← h]; simp)
  have nq : c x ≠ q := fun h => h4 (by rw [← h]; simp)
  rcases lt_or_gt_of_ne np with k | k
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)] at h6
    exact np (by linarith)
  rcases lt_or_gt_of_ne nq with l | l
  · exact hx2 ⟨k, l⟩
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)] at h6
    exact nq (by linarith)

lemma part3 (ι : Type) [Countable ι] (P : ι → Set ℝ) (hP : ∀ i, BaireMeasurableSet (P i))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : Gen fun x => ∃ i, x ∈ P i)
    (hperm : ∀ g ∈ G, ∀ i, ∃ j, Gen fun x => x ∈ g '' P i ↔ x ∈ P j) :
    ∃ i, (Gen fun x => x ∈ P i) ∧ ∀ g ∈ G, Gen fun x => x ∈ g '' P i ↔ x ∈ P i := by
  have loc : ∀ i, ¬ IsMeagre (P i) → ∃ a b : ℝ, a < b ∧ IsMeagre (Ioo a b \ P i) := by
    intro i hi
    obtain ⟨u, hu, he⟩ := (hP i).residualEq_isOpen
    have h1 : IsMeagre (u \ P i) := by
      refine mem_of_superset he fun x hx => ?_
      have hx : (x ∈ P i) = (x ∈ u) := hx
      intro h
      exact h.2 (hx ▸ h.1)
    have h2 : IsMeagre (P i \ u) := by
      refine mem_of_superset he fun x hx => ?_
      have hx : (x ∈ P i) = (x ∈ u) := hx
      intro h
      exact h.2 (hx ▸ h.1)
    rcases u.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, sdiff_empty] at h2
      exact absurd h2 hi
    obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hu.mem_nhds hx)
    exact ⟨a, b, hab.1.trans hab.2, h1.mono (sdiff_subset_sdiff_left hs)⟩
  have big : ∀ i j (W : Set ℝ), IsOpen W → W.Nonempty → IsMeagre (W \ P i) →
      IsMeagre (W \ P j) → i = j := by
    intro i j W hW hne h1 h2
    by_contra h
    apply nm hW hne
    refine (mU h1 h2).mono fun x hx => ?_
    by_cases hi : x ∈ P i
    · exact Or.inr ⟨hx, fun hj => (hd i j h).le_bot ⟨hi, hj⟩⟩
    · exact Or.inl ⟨hx, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsMeagre (P i) := by
    by_contra h
    push Not at h
    apply nm isOpen_univ univ_nonempty
    refine (mU (isMeagre_iUnion h) hcov).mono fun x _ => ?_
    by_cases hx : ∃ i, x ∈ P i
    · exact Or.inl (mem_iUnion.2 hx)
    · exact Or.inr hx
  have com : Gen fun x => x ∈ P i := by
    by_contra hc
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ ¬ IsMeagre (P j) := by
      by_contra h
      push Not at h
      apply hc
      have : IsMeagre (⋃ j : {j // j ≠ i}, P j) := isMeagre_iUnion fun j => h j j.2
      refine (mU this hcov).mono fun x (hx : x ∉ P i) => ?_
      by_cases hx' : ∃ k, x ∈ P k
      · obtain ⟨k, hk⟩ := hx'
        exact Or.inl (mem_iUnion.2 ⟨⟨k, fun h => hx (h ▸ hk)⟩, hk⟩)
      · exact Or.inr hx'
    obtain ⟨a, b, hab, hI⟩ := loc i hi
    obtain ⟨c, d, hcd, hJ⟩ := loc j hj
    let T : ℝ → ℝ ≃ₜ ℝ := fun t => Homeomorph.addRight t
    have pre : ∀ (t : ℝ) (B : Set ℝ), IsMeagre B → IsMeagre ((fun x => x - t) ⁻¹' B) := by
      intro t B hB
      exact hB.preimage_of_isOpenMap (by fun_prop) (Homeomorph.subRight t).isOpenMap
    have img : ∀ (t x : ℝ), x ∈ (T t).toEquiv '' P i ↔ x - t ∈ P i := by
      intro t x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y + t - t ∈ P i
        rwa [add_sub_cancel_right]
      · intro h
        exact ⟨x - t, h, sub_add_cancel x t⟩
    have small : ∀ t : ℝ, |t| < b - a → IsMeagre {x | ¬ (x - t ∈ P i ↔ x ∈ P i)} := by
      intro t ht
      obtain ⟨k, hk⟩ := hperm _ (homeoCat (T t)) i
      have hk' : IsMeagre {x | ¬ (x - t ∈ P i ↔ x ∈ P k)} := by
        refine hk.mono fun x hx => ?_
        simp only [mem_setOf_eq, img] at hx ⊢
        exact hx
      have : k = i := by
        rw [abs_lt] at ht
        refine big k i (Ioo a b ∩ Ioo (a + t) (b + t)) (isOpen_Ioo.inter isOpen_Ioo) ?_ ?_
          (hI.mono (sdiff_subset_sdiff_left inter_subset_left))
        · rw [Ioo_inter_Ioo]
          apply nonempty_Ioo.2
          exact max_lt (lt_min hab (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
        · refine (mU (pre t _ hI) hk').mono fun x hx => ?_
          obtain ⟨⟨_, h2⟩, h3⟩ := hx
          by_cases h : x - t ∈ P i
          · exact Or.inr (fun e => h3 (e.1 h))
          · exact Or.inl ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h⟩
      rw [this] at hk'
      exact hk'
    have iter : ∀ t : ℝ, |t| < b - a → ∀ n : ℕ,
        IsMeagre {x | ¬ (x - n * t ∈ P i ↔ x ∈ P i)} := by
      intro t ht n
      induction n with
      | zero => exact mC (countable_empty.mono fun x hx => (hx (by simp)).elim)
      | succ n ih =>
        refine (mU (pre t _ ih) (small t ht)).mono fun x hx => ?_
        by_cases h : x - t ∈ P i ↔ x ∈ P i
        · left
          intro h'
          apply hx
          have e : x - ((n+1 : ℕ):ℝ) * t = x - t - n * t := by push_cast; ring
          rw [e]
          exact h'.trans h
        · exact Or.inr h
    set e := (a + b) / 2 with he
    set z := (c + d) / 2 with hz
    obtain ⟨n, hn⟩ := exists_nat_gt (|z - e| / (b - a))
    have hba : 0 < b - a := by linarith
    have hn0 : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hba.le) hn
    have ht : |(z - e) / n| < b - a := by
      rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hba] at hn
      linarith
    have hfar := iter _ ht n
    rw [mul_div_cancel₀ _ hn0.ne'] at hfar
    apply hji
    refine big j i (Ioo c d ∩ Ioo (a + (z - e)) (b + (z - e))) (isOpen_Ioo.inter isOpen_Ioo)
      ⟨z, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      (hJ.mono (sdiff_subset_sdiff_left inter_subset_left)) ?_
    refine (mU (pre (z - e) _ hI) hfar).mono fun x hx => ?_
    obtain ⟨⟨_, h2⟩, h3⟩ := hx
    by_cases h : x - (z - e) ∈ P i
    · exact Or.inr (fun q => h3 (q.1 h))
    · exact Or.inl ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, h⟩
  refine ⟨i, com, fun g hg => ?_⟩
  obtain ⟨k, hk⟩ := hperm g hg i
  have hg' : IsCat g := hg
  have h1 : IsMeagre (g '' (P i)ᶜ) := (hg'.2.2 _).2 com
  rw [image_compl_eq g.bijective] at h1
  have : k = i := by
    refine big k i univ isOpen_univ univ_nonempty ?_ (com.mono fun x hx => hx.2)
    refine (mU h1 hk).mono fun x hx => ?_
    by_cases h : x ∈ g '' P i
    · exact Or.inr (fun q => hx.2 (q.1 h))
    · exact Or.inl h
  rwa [this] at hk

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_244971.main := by
  open OMA.S_mo_244971 OMA_H_S in
  refine ⟨OMA_H_S.G, fun g => Iff.rfl, fun C _ hc hn => part1 C hc hn, ?_, ?_,
    fun ι _ P h1 h2 h3 h4 => part3 ι P h1 h2 h3 h4⟩
  · intro C U hC hU hc hcomm hfac
    have hbot : C = ⊥ := by
      refine part1 C hc fun g hg c hcC => ?_
      obtain ⟨c', hc', u, hu, rfl⟩ := hfac g hg
      have e : u * c * u⁻¹ = c := by rw [← hcomm c hcC u hu, mul_inv_cancel_right]
      have : c' * u * c * (c' * u)⁻¹ = c' * (u * c * u⁻¹) * c'⁻¹ := by group
      rw [this, e]
      exact C.mul_mem (C.mul_mem hc' hcC) (C.inv_mem hc')
    refine ⟨hbot, le_antisymm hU fun g hg => ?_⟩
    obtain ⟨c, hcC, u, hu, rfl⟩ := hfac g hg
    rw [hbot, Subgroup.mem_bot] at hcC
    rwa [hcC, one_mul]
  · intro C hC hQ hn
    have h := part2 C hC hQ hn
    refine ⟨h, fun U hU hfac g hg => ?_⟩
    obtain ⟨c, hc, u, hu, he⟩ := hfac g hg
    refine ⟨u, hu, ?_⟩
    have hu' : IsCat u := hU hu
    have h1 : IsMeagre (u.symm '' {y | ¬ c y = y}) := by
      apply (hu'.2.2 _).1
      rw [u.image_symm_image]
      exact h c hc
    refine (mU he h1).mono fun x hx => ?_
    by_cases hgx : g x = c (u x)
    · right
      exact ⟨u x, fun hh => hx (hgx.trans hh), u.symm_apply_apply x⟩
    · exact Or.inl hgx
