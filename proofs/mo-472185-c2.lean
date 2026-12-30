import OMAStatements.S_mo_472185_c2

-- Credit: @pankajarm
-- Nandakumar R, MathOverflow 472185, asked for the connected three-dimensional
-- dissection. Noam D. Elkies, answer 370565 to MO 370302, gave the planar example.
-- Wolfgang's comment 1241189 proposed a prism. The earlier statement is by
-- @journeyseeker29-dotcom in PRs 131022 and 147225, 2026-11-30.
-- The pyramid, quarter turn and obstruction to a convex cut are due to
-- @Toolbloxindex, PR 190075, 2026-12-04. The connectedness omission was reported
-- by @CydeWeys in issue 235446, 2026-12-09. The central prism with two rotated
-- layers is due to @Cameron-Lyons, comment 7824733432, 2026-12-17. The omission
-- was also confirmed by @eltociear on 2026-12-25. The construction is theirs.
-- Here we prove the obstruction by testing midpoints and a farthest base point,
-- and prove interior connectedness by joining the twelve cells across seams.
-- Only this Lean proof is claimed.

namespace OMA.S_mo_472185_c2

open Set
noncomputable section

def coord (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

def X : Space →L[ℝ] ℝ := coord 0
def Y : Space →L[ℝ] ℝ := coord 1
def Z : Space →L[ℝ] ℝ := coord 2

def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

@[simp] lemma point_x (x y z : ℝ) : X (point x y z) = x := rfl
@[simp] lemma point_y (x y z : ℝ) : Y (point x y z) = y := rfl
@[simp] lemma point_z (x y z : ℝ) : Z (point x y z) = z := rfl

lemma xyz {p q : Space} (a : X p = X q) (b : Y p = Y q) (c : Z p = Z q) : p = q := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

def row : Fin 6 → Space →L[ℝ] ℝ :=
  ![Z, -10 • X - 2 • Z, 10 • X - 2 • Z, -10 • Y - 2 • Z,
    30 • Y - 10 • X - 5 • Z, 30 • X + 10 • Y - 5 • Z]

def bound : Fin 6 → ℝ := ![10,0,0,0,0,0]

def P : Set Space := {p | ∀ i, row i p ≤ bound i}

lemma inP (p : Space) : p ∈ P ↔ Z p ≤ 10 ∧ -10 * X p ≤ 2 * Z p ∧
    10 * X p ≤ 2 * Z p ∧ -10 * Y p ≤ 2 * Z p ∧
    30 * Y p - 10 * X p ≤ 5 * Z p ∧ 30 * X p + 10 * Y p ≤ 5 * Z p := by
  simp [P, row, bound, Fin.forall_fin_succ]

lemma zeroP : (0 : Space) ∈ P := by simp [P, row, bound, Fin.forall_fin_succ]

lemma limits {p : Space} (h : p ∈ P) :
    0 ≤ Z p ∧ Z p ≤ 10 ∧ |X p| ≤ 2 ∧ |Y p| ≤ 2 := by
  obtain ⟨a,b,c,d,e,_⟩ := (inP p).mp h
  refine ⟨by linarith, a, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma height_pos {p : Space} (h : p ∈ P) (hn : p ≠ 0) : 0 < Z p := by
  obtain ⟨a,b,c,d,e,_⟩ := (inP p).mp h
  by_contra! hz
  exact hn (xyz (by rw [map_zero]; linarith) (by rw [map_zero]; linarith)
    (by rw [map_zero]; linarith))

lemma active_bound {p : Space} (hp : p ∈ P) (hn : p ≠ 0) :
    (Finset.univ.filter fun i => row i p = bound i).card ≤ 3 := by
  let S := Finset.univ.filter fun i : Fin 5 => row i.succ p = bound i.succ
  have hS : S.card ≤ 2 := by
    by_contra! h
    have hz := height_pos hp hn
    obtain ⟨a,b,c,d,e,f⟩ := (inP p).mp hp
    have x0 : 0 ∈ S → -10 * X p = 2 * Z p := by simp [S, row, bound, sub_eq_zero]
    have x1 : 1 ∈ S → 10 * X p = 2 * Z p := by simp [S, row, bound, sub_eq_zero]
    have x2 : 2 ∈ S → -10 * Y p = 2 * Z p := by simp [S, row, bound, sub_eq_zero]
    have x3 : 3 ∈ S → 30 * Y p - 10 * X p = 5 * Z p := by simp [S, row, bound, sub_eq_zero]
    have x4 : 4 ∈ S → 30 * X p + 10 * Y p = 5 * Z p := by simp [S, row, bound, sub_eq_zero]
    have h02 : 0 ∉ S ∨ 1 ∉ S := by
      by_contra! hh
      linarith [x0 hh.1, x1 hh.2]
    have h04 : 0 ∉ S ∨ 4 ∉ S := by
      by_contra! hh
      linarith [x0 hh.1, x4 hh.2]
    have h13 : 1 ∉ S ∨ 3 ∉ S := by
      by_contra! hh
      linarith [x1 hh.1, x3 hh.2]
    have h23 : 2 ∉ S ∨ 3 ∉ S := by
      by_contra! hh
      linarith [x2 hh.1, x3 hh.2]
    have h24 : 2 ∉ S ∨ 4 ∉ S := by
      by_contra! hh
      linarith [x2 hh.1, x4 hh.2]
    have hsmall : ∀ (T : Finset (Fin 5)), (0 ∉ T ∨ 1 ∉ T) → (0 ∉ T ∨ 4 ∉ T) →
        (1 ∉ T ∨ 3 ∉ T) → (2 ∉ T ∨ 3 ∉ T) → (2 ∉ T ∨ 4 ∉ T) → T.card ≤ 2 := by
      decide
    exact (not_le_of_gt h) (hsmall S h02 h04 h13 h23 h24)
  calc
    _ ≤ (insert 0 (S.image Fin.succ)).card := by
      apply Finset.card_le_card
      intro i hi
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · intro hi
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hS))

def half (f : Space →L[ℝ] ℝ) (c : ℝ) : Set Space := P ∩ {p | f p ≤ c}

lemma strict_mem {ι : Type} [Finite ι] (l : ι → Space →L[ℝ] ℝ) (b : ι → ℝ)
    {p : Space} (h : ∀ i, l i p < b i) : p ∈ interior {q | ∀ i, l i q ≤ b i} := by
  apply mem_interior_iff_mem_nhds.mpr
  exact (Filter.eventually_all.mpr fun i => (l i).continuous.continuousAt.eventually_lt
    continuousAt_const (h i)).mono fun _ hq i => (hq i).le

lemma strict_half {f : Space →L[ℝ] ℝ} {c : ℝ} {p : Space}
    (h : ∀ i, row i p < bound i) (hf : f p < c) : p ∈ interior (half f c) := by
  rw [half, interior_inter]
  exact ⟨strict_mem row bound h, mem_interior_iff_mem_nhds.mpr
    ((f.continuous.continuousAt.eventually_lt continuousAt_const hf).mono fun _ hq => hq.le)⟩

def side (i : Fin 5) : Space :=
  ![point (-2) (-1/2) 10, point 2 (-3/2) 10, point 0 (-2) 10,
    point (-1/2) (3/2) 10, point (3/2) (1/2) 10] i

lemma side_zero (i : Fin 5) : row i.succ (side i) = 0 := by
  fin_cases i <;> norm_num [row, side, Fin.succ]

lemma side_other (i : Fin 5) (j : Fin 6) (h : j ≠ i.succ) :
    row j (side i) < bound j ∨ j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.succ] at h <;> norm_num [row,side,bound]

lemma side_scale (i : Fin 5) (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    a • side i ∈ P ∧ ∀ j, j ≠ i.succ → row j (a • side i) < bound j := by
  have h (j : Fin 6) (hj : j ≠ i.succ) : row j (a • side i) < bound j := by
    rw [map_smul, smul_eq_mul]
    rcases side_other i j hj with hh | rfl
    · have hj' : bound j = 0 := by
        by_contra hh'
        have h0 : j = 0 := by fin_cases j <;> norm_num [bound] at hh' <;> rfl
        subst j
        exfalso
        fin_cases i <;> norm_num [bound,side,row] at hh
      rw [hj'] at hh ⊢
      exact mul_neg_of_pos_of_neg ha hh
    · have hz : row 0 (side i) = 10 := by fin_cases i <;> rfl
      rw [hz]
      change a * 10 < 10
      linarith
  refine ⟨fun j => ?_, h⟩
  by_cases hj : j = i.succ
  · rw [hj,map_smul,side_zero,smul_zero]
    exact le_of_eq (by fin_cases i <;> rfl)
  · exact (h j hj).le

lemma strictly_below {l : Space →L[ℝ] ℝ} {b : ℝ} {p v : Space}
    (h : ∀ᶠ x in nhds p, l x ≤ b) (hv : 0 < l v) : l p < b := by
  have ht : ContinuousAt (fun a : ℝ => p + a • v) 0 := by fun_prop
  have h' : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), l (p + a • v) ≤ b :=
    (ht.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using h)
  obtain ⟨a,ha,ha'⟩ := (h'.and self_mem_nhdsWithin).exists
  rw [map_add,map_smul,smul_eq_mul] at ha
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ha' hv)) ha

lemma side_boundary {f : Space →L[ℝ] ℝ} {c a : ℝ} (i : Fin 5) :
    a • side i ∉ interior (half f c) := by
  intro h
  have h' : ∀ᶠ x in nhds (a • side i), row i.succ x ≤ bound i.succ :=
    Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp h : ∀ᶠ x in nhds (a • side i), x ∈ half f c)
      fun x hx => hx.1 _
  have hv : 0 < row i.succ (-point 0 0 1) := by fin_cases i <;> norm_num [row, Fin.succ]
  have hlt := strictly_below h' hv
  rw [map_smul,side_zero,smul_zero] at hlt
  fin_cases i <;> norm_num [bound, Fin.succ] at hlt

lemma small_sides {f : Space →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i, f (a • side i) < c := by
  have h : ∀ᶠ a : ℝ in nhds 0, ∀ i, f (a • side i) < c := by
    refine Filter.eventually_all.mpr fun i => ?_
    have ht : ContinuousAt (fun a : ℝ => f (a • side i)) 0 := by fun_prop
    exact ht.eventually_lt continuousAt_const (by simpa using hc)
  have h' : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), a < 1 ∧ ∀ i, f (a • side i) < c :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and h |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨a,ha'',ha,ha'⟩

lemma midpoint_half {f : Space →L[ℝ] ℝ} {c : ℝ} {p q : Space}
    (hp : p ∈ half f c) (hq : q ∈ half f c)
    (hs : ∀ i, row i p < bound i ∨ row i q < bound i)
    (hf : f p < c ∨ f q < c) : midpoint ℝ p q ∈ interior (half f c) := by
  apply strict_half
  · intro i
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    rcases hs i with h | h
    · linarith [hq.1 i]
    · linarith [hp.1 i]
  · rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    rcases hf with h | h
    · linarith [show f q ≤ c from hq.2]
    · linarith [show f p ≤ c from hp.2]

lemma apex_match {f : Space →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c) (e : Space ≃ᵢ Space)
    (he : e '' half f c = half (-f) (-c)) : False := by
  obtain ⟨a,ha,ha',hf⟩ := small_sides (f := f) hc
  have hzero : (0 : Space) ∈ half f c := ⟨zeroP, by simpa using hc.le⟩
  have hmap {p : Space} (hp : p ∈ half f c) : e p ∈ half (-f) (-c) := he ▸ ⟨p,hp,rfl⟩
  have h0 := hmap hzero
  have hn : e 0 ≠ 0 := by
    intro h
    have hh : (-f) (e 0) ≤ -c := h0.2
    rw [h,map_zero] at hh
    linarith
  have hi (i : Fin 5) : a • side i ∈ half f c := ⟨(side_scale i a ha ha').1,(hf i).le⟩
  have hm (i j : Fin 5) (h : i ≠ j) :
      midpoint ℝ (e (a • side i)) (e (a • side j)) ∈ interior (half (-f) (-c)) := by
    rw [← e.map_midpoint, ← he, ← show e '' interior (half f c) = interior (e '' half f c) from e.toHomeomorph.image_interior _]
    refine ⟨_, midpoint_half (hi i) (hi j) ?_ (.inl (hf i)), rfl⟩
    intro k
    by_cases hk : k = i.succ
    · exact .inr ((side_scale j a ha ha').2 k (by rw [hk]; simpa using h))
    exact .inl ((side_scale i a ha ha').2 k hk)
  have hboundary (i : Fin 5) :
      midpoint ℝ (e 0) (e (a • side i)) ∉ interior (half (-f) (-c)) := by
    rw [← e.map_midpoint, ← he, ← show e '' interior (half f c) = interior (e '' half f c) from e.toHomeomorph.image_interior _]
    rintro ⟨p,hp,heq⟩
    have hp' := e.injective heq
    rw [hp', midpoint_eq_smul_add, zero_add, smul_smul] at hp
    exact side_boundary i hp
  let L : Option (Fin 6) → Space →L[ℝ] ℝ := fun i => i.elim (-f) row
  let b : Option (Fin 6) → ℝ := fun i => i.elim (-c) bound
  have hs {p : Space} (hp : p ∈ half (-f) (-c)) (k : Option (Fin 6)) :
      L k p ≤ b k := by
    cases k with
    | none => exact hp.2
    | some j => exact hp.1 j
  have hlt {p : Space} (hp : p ∈ interior (half (-f) (-c))) (k : Option (Fin 6)) :
      L k p < b k := by
    have hpn : ∀ᶠ x in nhds p, L k x ≤ b k :=
      Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hp : ∀ᶠ x in nhds p, x ∈ half (-f) (-c)) fun x hx => hs hx k
    cases k with
    | none => exact strictly_below hpn (v := -(e 0)) (by change 0 < (-f) (-(e 0)); rw [map_neg]; have h : (-f) (e 0) ≤ -c := h0.2; linarith)
    | some j =>
      by_cases h : j = 0
      · subst j
        exact strictly_below hpn (v := point 0 0 1) (by norm_num [L,row])
      · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
        exact strictly_below hpn (v := -point 0 0 1) (by fin_cases i <;> norm_num [L,row,Fin.succ])
  have hx (i : Fin 5) : ∃ k, L k (e 0) = b k ∧ L k (e (a • side i)) = b k := by
    by_contra! h
    apply hboundary i
    apply midpoint_half h0 (hmap (hi i))
    · intro k
      rcases lt_or_eq_of_le (hs h0 (some k)) with hk|hk
      · exact .inl hk
      · exact .inr (lt_of_le_of_ne (hs (hmap (hi i)) (some k)) (h _ hk))
    · rcases lt_or_eq_of_le (hs h0 none) with hk|hk
      · exact .inl hk
      · exact .inr (lt_of_le_of_ne (hs (hmap (hi i)) none) (h _ hk))
  choose k hk using hx
  have hki : Function.Injective k := by
    intro i j hij
    by_contra hn'
    have hh := hlt (hm i j hn') (k i)
    have hji := (hk j).2
    rw [← hij] at hji
    rw [midpoint_eq_smul_add,map_smul,map_add,smul_eq_mul, invOf_eq_inv,(hk i).2,hji] at hh
    linarith
  let S := Finset.univ.filter fun j => row j (e 0) = bound j
  have hsub : Finset.univ.image k ⊆ insert none (S.image some) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have h := (hk i).1
    cases hki' : k i with
    | none => simp
    | some j =>
      rw [hki'] at h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hki, Finset.card_univ, Fintype.card_fin] at hcard
  have hbound : S.card ≤ 3 := active_bound h0.1 hn
  exact (by omega : ¬ 5 ≤ 4) (hcard.trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans hbound))))


lemma dist_sq (p q : Space) :
    dist p q ^ 2 = (X p - X q)^2 + (Y p - Y q)^2 + (Z p - Z q)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

lemma boundedP : Bornology.IsBounded P := by
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨11, fun p hp => ?_⟩
  obtain ⟨hz,hz',hx,hy⟩ := limits hp
  apply Metric.mem_closedBall.mpr
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 11)).mp
  rw [dist_sq, map_zero, map_zero, map_zero]
  nlinarith [sq_le_sq.mpr (show |X p| ≤ |(2:ℝ)| by simpa using hx),
    sq_le_sq.mpr (show |Y p| ≤ |(2:ℝ)| by simpa using hy)]

lemma closed_poly {ι : Type} (l : ι → Space →L[ℝ] ℝ) (b : ι → ℝ) :
    IsClosed {p | ∀ i, l i p ≤ b i} := by
  rw [show {p | ∀ i, l i p ≤ b i} = ⋂ i, {p | l i p ≤ b i} by ext; simp]
  exact isClosed_iInter fun i => isClosed_le (l i).continuous continuous_const

lemma closedP : IsClosed P := closed_poly row bound

lemma compact_half (f : Space →L[ℝ] ℝ) (c : ℝ) : IsCompact (half f c) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨closedP.inter (isClosed_le f.continuous continuous_const),
    boundedP.subset inter_subset_left⟩

lemma scale_half {f : Space →L[ℝ] ℝ} {p : Space} (hp : p ∈ half f 0)
    {t : ℝ} (ht : 0 ≤ t) (hz : t * Z p ≤ 10) : t • p ∈ half f 0 := by
  obtain ⟨a,b,c,d,e,g⟩ := (inP p).mp hp.1
  refine ⟨(inP _).mpr ?_, ?_⟩
  · simp only [map_smul,smul_eq_mul]
    exact ⟨hz, by linarith [mul_le_mul_of_nonneg_left b ht],
      by linarith [mul_le_mul_of_nonneg_left c ht],
      by linarith [mul_le_mul_of_nonneg_left d ht],
      by linarith [mul_le_mul_of_nonneg_left e ht],
      by linarith [mul_le_mul_of_nonneg_left g ht]⟩
  · change f (t • p) ≤ 0
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht hp.2

lemma base_image {f : Space →L[ℝ] ℝ} (e : Space ≃ᵢ Space)
    (he : e '' half f 0 = half (-f) 0) (hn : e 0 ≠ 0) : Z (e 0) = 10 := by
  have h0 : e 0 ∈ half (-f) 0 := he ▸ ⟨0,⟨zeroP,by simp⟩,rfl⟩
  have hz := height_pos h0.1 hn
  have hle := (limits h0.1).2.1
  by_contra hne
  let t := min (10 / Z (e 0)) 2
  have ht : 1 < t := lt_min ((lt_div_iff₀ hz).mpr (by linarith [lt_of_le_of_ne hle hne])) (by norm_num)
  have htz : t * Z (e 0) ≤ 10 := (le_div_iff₀ hz).mp (min_le_left _ _)
  have he' : e.symm '' half (-f) 0 = half f 0 := by
    rw [← he, ← image_comp, e.symm_comp_self, image_id]
  have hx : e.symm (t • e 0) ∈ half f 0 := he' ▸ ⟨_,scale_half h0 (by linarith) htz,rfl⟩
  have hy : e.symm ((2-t) • e 0) ∈ half f 0 := by
    have ht' : t ≤ 2 := min_le_right _ _
    exact he' ▸ ⟨_,scale_half h0 (by linarith) (by nlinarith),rfl⟩
  have hm : midpoint ℝ (t • e 0) ((2-t) • e 0) = e 0 := by
    rw [midpoint_eq_smul_add, ← add_smul, smul_smul, invOf_eq_inv]
    norm_num
  have hmid := e.symm.map_midpoint (t • e 0) ((2-t) • e 0)
  rw [hm, e.symm_apply_apply, midpoint_eq_smul_add] at hmid
  have hx' := (limits hx.1).1
  have hy' := (limits hy.1).1
  have hz' := congrArg Z hmid
  rw [map_zero,map_smul,map_add,smul_eq_mul,invOf_eq_inv] at hz'
  have hx0 : Z (e.symm (t • e 0)) = 0 := by linarith
  have hxzero : e.symm (t • e 0) = 0 := by
    by_contra h
    exact (height_pos hx.1 h).ne' hx0
  have hh := e.symm.injective (hxzero.trans (e.symm_apply_apply 0).symm)
  have hh' := congrArg Z hh
  rw [map_smul,smul_eq_mul] at hh'
  nlinarith

lemma room {S : Set Space} {p : Space} (hp : p ∈ interior S) (q : Space) :
    ∃ t : ℝ, 0 < t ∧ p + t • q ∈ S := by
  have h : ContinuousAt (fun t : ℝ => p + t • q) 0 := by fun_prop
  have hS : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), p + t • q ∈ S :=
    (h.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨t,ht,ht'⟩ := (hS.and self_mem_nhdsWithin).exists
  exact ⟨t,ht',ht⟩

lemma lift_point {f : Space →L[ℝ] ℝ} {p : Space} (hp : p ∈ half f 0) (hn : p ≠ 0) :
    ∃ q ∈ half f 0, Z q = 10 ∧ q = (10 / Z p) • p := by
  have hz := height_pos hp.1 hn
  have ht := div_mul_cancel₀ (10:ℝ) hz.ne'
  exact ⟨_,scale_half hp (by positivity) ht.le,by rw [map_smul, smul_eq_mul, ht],rfl⟩

lemma flat_dist {p q : Space} (hp : p ∈ P) (hq : q ∈ P) (hz : Z p = Z q) :
    dist p q < 10 := by
  obtain ⟨_,_,hx,hy⟩ := limits hp
  obtain ⟨_,_,hx',hy'⟩ := limits hq
  apply (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 10)).mp
  rw [dist_sq,hz]
  have h1 : |X p - X q| ≤ 4 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx, abs_le.mp hx'])
  have h2 : |Y p - Y q| ≤ 4 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hy, abs_le.mp hy'])
  nlinarith [sq_le_sq.mpr (show |X p - X q| ≤ |(4:ℝ)| by simpa using h1),
    sq_le_sq.mpr (show |Y p - Y q| ≤ |(4:ℝ)| by simpa using h2)]

lemma zero_fixed {f : Space →L[ℝ] ℝ} (e : Space ≃ᵢ Space)
    (he : e '' half f 0 = half (-f) 0) (ha : (interior (half f 0)).Nonempty) :
    e 0 = 0 := by
  by_contra hn
  have he' : e.symm '' half (-f) 0 = half f 0 := by
    rw [← he, ← image_comp, e.symm_comp_self, image_id]
  have hpn : e.symm 0 ≠ 0 := fun h => hn ((congrArg e h.symm).trans (e.apply_symm_apply 0))
  have hp : e.symm 0 ∈ half f 0 := he' ▸ ⟨0,⟨zeroP,by simp⟩,rfl⟩
  have hpz : Z (e.symm 0) = 10 :=
    base_image (f := -f) e.symm (by simpa using he') hpn
  let B := half f 0 ∩ {p | Z p = 10}
  have hcomp : IsCompact B := (compact_half f 0).inter_right
    (isClosed_eq Z.continuous continuous_const)
  obtain ⟨p,hpB,hmax⟩ := hcomp.exists_isMaxOn ⟨_,hp,hpz⟩ (f := fun q => dist q (e.symm 0)) (by fun_prop)
  have hne : p ≠ e.symm 0 := by
    intro hh
    have hline (q : Space) (hq : q ∈ half f 0) : q = (Z q / 10) • e.symm 0 := by
      by_cases h : q = 0
      · simp [h]
      obtain ⟨r,hr,hz,hr'⟩ := lift_point hq h
      have hdist : dist r (e.symm 0) ≤ 0 := by simpa [hh] using hmax (show r ∈ B from ⟨hr,hz⟩)
      have hr0 := dist_le_zero.mp hdist
      rw [← hr0,hr',smul_smul,div_mul_div_comm,mul_comm (Z q),div_self]
      · simp
      · exact mul_ne_zero (by norm_num) (height_pos hq.1 h).ne'
    obtain ⟨q,hq⟩ := ha
    obtain ⟨t,ht,ht'⟩ := room hq (point 1 0 0)
    have hl := hline _ ht'
    rw [map_add, map_smul, point_z, smul_zero, add_zero, ← hline q (interior_subset hq)] at hl
    have h1 := congrArg X hl
    rw [map_add,map_smul,point_x,smul_eq_mul] at h1
    linarith
  have hq : e p ∈ half (-f) 0 := he ▸ ⟨p,hpB.1,rfl⟩
  have hqn : e p ≠ 0 := fun h => hne (by rw [← h, e.symm_apply_apply])
  have hsmall := flat_dist hpB.1.1 hp.1 (hpB.2.trans hpz.symm)
  have hqz : Z (e p) < 10 := by
    have hh : dist (e p) 0 < 10 := by rw [← e.apply_symm_apply 0,e.dist_eq]; exact hsmall
    have hs := (sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 10)).mpr hh
    rw [dist_sq,map_zero,map_zero,map_zero] at hs
    nlinarith [sq_nonneg (X (e p)),sq_nonneg (Y (e p))]
  obtain ⟨r,hr,hz,hr'⟩ := lift_point hq hqn
  have hrA : e.symm r ∈ half f 0 := he' ▸ ⟨r,hr,rfl⟩
  have hrbase : Z (e.symm r) = 10 := by
    let L := e.symm.toRealLinearIsometryEquiv
    have hlin' : L (e p) = p - e.symm 0 := by simp [L]
    have hs : e.symm r - e.symm 0 = (10 / Z (e p)) • (p - e.symm 0) := by
      change L r = _
      rw [hr', map_smul, hlin']
    have hh := congrArg Z hs
    rw [map_sub, map_smul, map_sub, hpz, hpB.2, sub_self, smul_zero] at hh
    linarith
  have hmore : dist (e.symm r) (e.symm 0) ≤ dist p (e.symm 0) :=
    hmax (show e.symm r ∈ B from ⟨hrA,hrbase⟩)
  have hqpos := height_pos hq.1 hqn
  rw [e.symm.dist_eq, ← e.dist_eq p (e.symm 0), e.apply_symm_apply, hr',
    dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 10 / Z (e p))] at hmore
  have hh : 1 < 10 / Z (e p) := (lt_div_iff₀ (height_pos hq.1 hqn)).mpr (by simpa using hqz)
  exact (not_le_of_gt (lt_mul_of_one_lt_left (norm_pos_iff.mpr hqn) hh)) hmore

lemma height_le {f : Space →L[ℝ] ℝ} (e : Space ≃ᵢ Space) (hz : e 0 = 0)
    (he : e '' half f 0 = half (-f) 0) {p : Space} (hp : p ∈ half f 0) :
    Z (e p) ≤ Z p := by
  by_cases h : p = 0
  · simp [h,hz]
  obtain ⟨q,hq,_,rfl⟩ := lift_point hp h
  have hq' : e ((10 / Z p) • p) ∈ half (-f) 0 := he ▸ ⟨_,hq,rfl⟩
  have hqz := (limits hq'.1).2.1
  let L := e.toRealLinearIsometryEquivOfMapZero hz
  change Z (L ((10 / Z p) • p)) ≤ 10 at hqz
  rw [map_smul,map_smul,smul_eq_mul,div_mul_eq_mul_div] at hqz
  have hle := (div_le_iff₀ (height_pos hp.1 h)).mp hqz
  change 10 * Z (e p) ≤ _ at hle
  linarith

lemma preserves_z {f : Space →L[ℝ] ℝ} (e : Space ≃ᵢ Space) (hz : e 0 = 0)
    (he : e '' half f 0 = half (-f) 0) (ha : (interior (half f 0)).Nonempty) :
    ∀ p, Z (e p) = Z p := by
  have he' : e.symm '' half (-f) 0 = half f 0 := by
    rw [← he, ← image_comp, e.symm_comp_self, image_id]
  have h (q : Space) (hq : q ∈ half f 0) : Z (e q) = Z q := by
    apply le_antisymm (height_le e hz he hq)
    have hq' : e q ∈ half (-f) 0 := he ▸ ⟨q,hq,rfl⟩
    simpa using height_le (f := -f) e.symm ((congrArg e.symm hz.symm).trans (e.symm_apply_apply 0)) (by simpa using he') hq'
  intro p
  obtain ⟨q,hq⟩ := ha
  obtain ⟨t,ht,hqt⟩ := room hq p
  have heq := h _ hqt
  let L := e.toRealLinearIsometryEquivOfMapZero hz
  change Z (L (q + t • p)) = _ at heq
  rw [map_add,map_smul,map_add,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at heq
  change Z (e q) + t * Z (e p) = _ at heq
  rw [h _ (interior_subset hq)] at heq
  exact mul_left_cancel₀ ht.ne' (add_left_cancel heq)

def leftRay := point (-2) (-2) 0
def rightRay := point 2 (-2) 0
def top := point 0 0 10

lemma decompose (p : Space) :
    p = (-(X p + Y p)/4) • leftRay + ((X p - Y p)/4) • rightRay + (Z p / 10) • top := by
  apply xyz <;> simp [leftRay,rightRay,top] <;> ring

lemma contact {p : Space} (hp : p ∈ P) (hz : Z p = 10)
    (h : dist p 0 ^ 2 = 108) : p = leftRay + top ∨ p = rightRay + top := by
  obtain ⟨_,_,hx,hy⟩ := limits hp
  obtain ⟨_,_,_,_,ha,hb⟩ := (inP p).mp hp
  rw [dist_sq,map_zero,map_zero,map_zero,hz] at h
  have hx2 : (X p)^2 ≤ 4 := by nlinarith [sq_le_sq.mpr (show |X p| ≤ |(2:ℝ)| by simpa using hx)]
  have hy2 : (Y p)^2 ≤ 4 := by nlinarith [sq_le_sq.mpr (show |Y p| ≤ |(2:ℝ)| by simpa using hy)]
  have hx' : (X p - 2)*(X p + 2) = 0 := by nlinarith
  have hy' : (Y p - 2)*(Y p + 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hx' with h1|h1 <;> rcases mul_eq_zero.mp hy' with h2|h2
  · exfalso; linarith
  · exact .inr (xyz (by simp [rightRay,top]; linarith)
      (by simp [rightRay,top]; linarith) (by simp [rightRay,top,hz]))
  · exfalso; linarith
  · exact .inl (xyz (by simp [leftRay,top]; linarith)
      (by simp [leftRay,top]; linarith) (by simp [leftRay,top,hz]))

lemma axis_fixed (e : Space ≃ᵢ Space) (hz : e 0 = 0)
    (hZ : ∀ p, Z (e p) = Z p) : e top = top := by
  have h := congrArg (fun d : ℝ => d^2) (e.dist_eq top 0)
  rw [hz, dist_sq,dist_sq,hZ] at h
  simp [top] at h
  exact xyz (by simp [top]; nlinarith [sq_nonneg (Y (e (point 0 0 10)))])
    (by simp [top]; nlinarith [sq_nonneg (X (e (point 0 0 10)))]) (hZ _)

lemma image_pair (L : Space ≃ₗᵢ[ℝ] Space) (hZ : ∀ p, Z (L p) = Z p)
    (h : L leftRay = leftRay ∨ L leftRay = rightRay) :
    (L leftRay = leftRay ∧ (L rightRay = rightRay ∨ L rightRay = -rightRay)) ∨
    (L leftRay = rightRay ∧ (L rightRay = leftRay ∨ L rightRay = -leftRay)) := by
  have h1 := congrArg (fun d : ℝ => d^2) (L.isometry.dist_eq rightRay 0)
  have h2 := congrArg (fun d : ℝ => d^2) (L.isometry.dist_eq rightRay leftRay)
  rw [map_zero,dist_sq,dist_sq,hZ] at h1
  rw [dist_sq,dist_sq,hZ,hZ] at h2
  simp only [map_zero,sub_zero,sub_self,show Z rightRay = 0 from rfl, show X rightRay = 2 from rfl, show Y rightRay = -2 from rfl] at h1
  rcases h with h|h
  · rw [h] at h2
    simp only [show X rightRay = 2 from rfl, show Y rightRay = -2 from rfl, show X leftRay = -2 from rfl, show Y leftRay = -2 from rfl, sub_self] at h2
    have hy : Y (L rightRay) = -X (L rightRay) := by linarith
    have hx : (X (L rightRay)-2)*(X (L rightRay)+2) = 0 := by
      rw [hy] at h1
      nlinarith
    refine .inl ⟨h,?_⟩
    rcases mul_eq_zero.mp hx with hx|hx
    · exact .inl (xyz (by change X (L rightRay) = 2; linarith) (by change Y (L rightRay) = -2; linarith) (hZ _))
    · exact .inr (xyz (by rw [map_neg]; change X (L rightRay) = -2; linarith) (by rw [map_neg]; change Y (L rightRay) = -(-2); linarith)
        (by rw [hZ,map_neg]; simp [rightRay]))
  · rw [h] at h2
    simp only [show X rightRay = 2 from rfl, show Y rightRay = -2 from rfl, show X leftRay = -2 from rfl, show Y leftRay = -2 from rfl, sub_self] at h2
    have hy : Y (L rightRay) = X (L rightRay) := by linarith
    have hx : (X (L rightRay)-2)*(X (L rightRay)+2) = 0 := by
      rw [hy] at h1
      nlinarith
    refine .inr ⟨h,?_⟩
    rcases mul_eq_zero.mp hx with hx|hx
    · exact .inr (xyz (by simp [leftRay]; linarith) (by simp [leftRay]; linarith)
        (by rw [hZ,map_neg]; simp [leftRay,rightRay]))
    · exact .inl (xyz (by simp [leftRay]; linarith) (by simp [leftRay]; linarith)
        (by rw [hZ]; simp [rightRay,leftRay]))

lemma zero_left {f : Space →L[ℝ] ℝ} (hf : f ≠ 0) (hsmall : f (leftRay + top) ≤ 0) (e : Space ≃ᵢ Space)
    (he : e '' half f 0 = half (-f) 0) (ha : (interior (half f 0)).Nonempty) : False := by
  have hz := zero_fixed e he ha
  have hZ := preserves_z e hz he ha
  let L := e.toRealLinearIsometryEquivOfMapZero hz
  have htop : L top = top := axis_fixed e hz hZ
  have ht : top ∈ P := by norm_num [inP,top]
  have hmap {p : Space} (hp : p ∈ P) (h : f p ≤ 0) : L p ∈ P ∧ 0 ≤ f (L p) := by
    have hh : e p ∈ half (-f) 0 := he ▸ ⟨p,⟨hp,h⟩,rfl⟩
    exact ⟨hh.1, by change 0 ≤ f (e p); simpa using hh.2⟩
  have htop0 : f top = 0 := by
    rcases le_total (f top) 0 with h|h
    · exact le_antisymm h (by simpa [htop] using (hmap ht h).2)
    · have hh : top ∈ half (-f) 0 := ⟨ht,by simpa using h⟩
      obtain ⟨p,hp,hp'⟩ := (show top ∈ e '' half f 0 from he.symm ▸ hh)
      have hp'' : p = top := e.injective (hp'.trans htop.symm)
      exact le_antisymm (hp'' ▸ (show f p ≤ 0 from hp.2)) h
  have haxis : point 0 0 5 ∈ interior P := by
    exact strict_mem row bound (by intro i; fin_cases i <;> norm_num [row,bound])
  have hmid : point 0 0 5 = (1/2:ℝ) • top := by
    apply xyz <;> norm_num [top]
  have flip (p : Space) (hp : f p ≤ 0) : 0 ≤ f (L p) := by
    obtain ⟨t,ht',hpt⟩ := room haxis p
    rw [hmid] at hpt
    have h : f ((1/2:ℝ) • top + t • p) ≤ 0 := by
      rw [map_add,map_smul,map_smul,htop0,smul_zero,zero_add,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht'.le hp
    have hh := (hmap hpt h).2
    rw [map_add,map_smul,map_smul,htop,map_add,map_smul,map_smul,htop0,smul_zero,zero_add,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh ht'
  have hcontact (p : Space) (hp : L p ∈ P) (hpz : Z p = 10)
      (hd : dist p 0 ^ 2 = 108) : L p = leftRay + top ∨ L p = rightRay + top := by
    apply contact hp ((hZ p).trans hpz)
    rw [← map_zero L, L.isometry.dist_eq, hd]
  have hleft : leftRay + top ∈ P := by norm_num [inP,leftRay,top]
  have hright : rightRay + top ∈ P := by norm_num [inP,rightRay,top]
  have hld : dist (leftRay + top) 0 ^ 2 = 108 := by rw [dist_sq]; norm_num [leftRay,top]
  have hrd : dist (rightRay + top) 0 ^ 2 = 108 := by rw [dist_sq]; norm_num [rightRay,top]
  have hfirst : L leftRay = leftRay ∨ L leftRay = rightRay := by
    rcases hcontact _ (hmap hleft hsmall).1 (by simp [leftRay,top]) hld with h | h
    · rw [map_add,htop] at h
      exact .inl (add_right_cancel h)
    · rw [map_add,htop] at h
      exact .inr (add_right_cancel h)
  have hrev (h1 : L (L leftRay) = leftRay) (h2 : L (L rightRay) = rightRay) (p : Space) :
      L (L p) = p := by
    conv_lhs => rw [decompose p]
    simp only [map_add,map_smul,h1,h2,htop]
    exact (decompose p).symm
  have hinv : ∀ p, L (L p) = p := by
    rcases image_pair L hZ hfirst with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩
    · exact hrev (by rw [h1,h1]) (by rw [h2,h2])
    · exact hrev (by rw [h1,h1]) (by rw [h2,map_neg,h2,neg_neg])
    · exact hrev (by rw [h1,h2]) (by rw [h2,h1])
    · have hh (p : Space) : f (L (L p)) = -f p := by
        have h3 : L (L leftRay) = -leftRay := by rw [h1,h2]
        have h4 : L (L rightRay) = -rightRay := by rw [h2,map_neg,h1]
        rw [decompose p]
        simp only [map_add,map_smul,h3,h4,htop,map_neg,htop0,smul_zero,add_zero]
        simp only [smul_eq_mul]
        ring
      exfalso
      obtain ⟨p,hp⟩ := DFunLike.ne_iff.mp hf
      simp only [zero_apply] at hp
      have impossible (q : Space) (hq : f q < 0) : False := by
        have h := flip (-L q) (by rw [map_neg]; exact neg_nonpos.mpr (flip q hq.le))
        rw [map_neg,map_neg,hh,neg_neg] at h
        linarith
      rcases lt_or_gt_of_ne hp with h|h
      · exact impossible p h
      · exact impossible (-p) (by rw [map_neg]; linarith)
  have hwhole (p : Space) (hp : p ∈ P) : L p ∈ P := by
    rcases le_total (f p) 0 with h|h
    · exact (hmap hp h).1
    · have hh : p ∈ half (-f) 0 := ⟨hp,by simpa using h⟩
      obtain ⟨q,hq,hq'⟩ := (show p ∈ e '' half f 0 from he.symm ▸ hh)
      rw [← hq']
      change L (L q) ∈ P
      rw [hinv]
      exact hq.1
  have hothers : L rightRay = leftRay ∨ L rightRay = rightRay := by
    rcases hcontact _ (hwhole _ hright) (by simp [rightRay,top]) hrd with h | h
    · rw [map_add,htop] at h
      exact .inl (add_right_cancel h)
    · rw [map_add,htop] at h
      exact .inr (add_right_cancel h)
  have hne : leftRay ≠ rightRay := by intro h; have hh := congrArg X h; norm_num [leftRay,rightRay] at hh
  rcases hfirst with h|h
  · have h2 := hothers.resolve_left (fun h' => hne (L.injective (h.trans h'.symm)))
    have hid (p : Space) : L p = p := by
      conv_lhs => rw [decompose p]
      simp only [map_add,map_smul,h,h2,htop]
      exact (decompose p).symm
    obtain ⟨p,hp⟩ := DFunLike.ne_iff.mp hf
    simp only [zero_apply] at hp
    have hi (q : Space) (hq : f q < 0) : False := by
      have hh := flip q hq.le
      rw [hid] at hh
      linarith
    rcases lt_or_gt_of_ne hp with h'|h'
    · exact hi p h'
    · exact hi (-p) (by rw [map_neg]; linarith)
  · have h2 := hothers.resolve_right (fun h' => hne (L.injective (h.trans h'.symm)))
    have hbad := hwhole (point 1 2 10) (by norm_num [inP])
    have hmir : L (point 1 2 10) = point (-1) 2 10 := by
      rw [decompose (point 1 2 10)]
      simp only [map_add,map_smul,h,h2,htop]
      apply xyz <;> norm_num [leftRay,rightRay,top]
    rw [hmir] at hbad
    norm_num [inP] at hbad

lemma zero_impossible {f : Space →L[ℝ] ℝ} (hf : f ≠ 0) (e : Space ≃ᵢ Space)
    (he : e '' half f 0 = half (-f) 0) (ha : (interior (half f 0)).Nonempty) : False := by
  rcases le_total (f (leftRay + top)) 0 with h|h
  · exact zero_left hf h e he ha
  have he' : e.symm '' half (-f) 0 = half f 0 := by
    rw [← he, ← image_comp, e.symm_comp_self, image_id]
  have hb : (interior (half (-f) 0)).Nonempty := by
    rw [← he, ← show e '' interior (half f 0) = interior (e '' half f 0) from e.toHomeomorph.image_interior _]
    exact ha.image _
  exact zero_left (f := -f) (neg_ne_zero.mpr hf) (by rw [ContinuousLinearMap.neg_apply]; exact neg_nonpos.mpr h) e.symm (by simpa using he') hb


lemma convex_poly {ι : Type} (l : ι → Space →L[ℝ] ℝ) (b : ι → ℝ) :
    Convex ℝ {p | ∀ i, l i p ≤ b i} := by
  intro p hp q hq a d ha hd hs i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ a * b i + d * b i := add_le_add (mul_le_mul_of_nonneg_left (hp i) ha)
      (mul_le_mul_of_nonneg_left (hq i) hd)
    _ = b i := by rw [← add_mul, hs, one_mul]

lemma convexP : Convex ℝ P := convex_poly row bound

lemma closure_half {A B : Set Space} (hc : Convex ℝ A) (ha : (interior A).Nonempty)
    (hu : P = A ∪ B) {f : Space →L[ℝ] ℝ} {c : ℝ}
    (hA : ∀ p ∈ interior A, f p < c) (hB : ∀ p ∈ interior B, c < f p)
    (hb : Convex ℝ B) (hb' : (interior B).Nonempty) : closure A = half f c := by
  have hcl : closure A ⊆ half f c := by
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior ha]
    exact closure_minimal (fun p hp => ⟨hu.symm ▸ Or.inl (interior_subset hp), (hA p hp).le⟩)
      (closedP.inter (isClosed_le f.continuous continuous_const))
  have hcl' : closure B ⊆ {p | c ≤ f p} := by
    rw [← hb.closure_interior_eq_closure_of_nonempty_interior hb']
    exact closure_minimal (fun p hp => (hB p hp).le) (isClosed_le continuous_const f.continuous)
  apply Subset.antisymm hcl
  intro p hp
  obtain ⟨q,hq⟩ := ha
  have hqP : q ∈ P := hu.symm ▸ Or.inl (interior_subset hq)
  have hs : openSegment ℝ p q ⊆ A := by
    rintro x ⟨a,b,ha',hb'',hab,rfl⟩
    have hx : a • p + b • q ∈ P := convexP hp.1 hqP ha'.le hb''.le hab
    rw [hu] at hx
    refine hx.resolve_right fun h => ?_
    have hh : c ≤ f (a • p + b • q) := hcl' (subset_closure h)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
    have hp' : f p ≤ c := hp.2
    nlinarith [mul_le_mul_of_nonneg_left hp' ha'.le, mul_lt_mul_of_pos_left (hA _ hq) hb'',
      show (a+b)*c = c by rw [hab,one_mul]]
  apply closure_mono hs
  rw [closure_openSegment]
  exact left_mem_segment ℝ p q

lemma no_convex : ¬ ∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧
    (interior A).Nonempty ∧ (interior B).Nonempty ∧ Cut P A B := by
  rintro ⟨A,B,hA,hB,ha,hb,hu,hd,e,he⟩
  obtain ⟨f,c,h1,h2⟩ := geometric_hahn_banach_open_open hA.interior isOpen_interior
    hB.interior isOpen_interior hd
  have hf : f ≠ 0 := by
    rintro rfl
    obtain ⟨a,ha'⟩ := ha
    obtain ⟨b,hb'⟩ := hb
    have hx := h1 a ha'
    have hy := h2 b hb'
    simp at hx hy
    linarith
  have hleft := closure_half hA ha hu h1 h2 hB hb
  have hright : closure B = half (-f) (-c) := closure_half hB hb (hu.trans (union_comm _ _))
    (fun p hp => by simpa using h2 p hp) (fun p hp => by simpa using h1 p hp) hA ha
  have hmap : e '' half f c = half (-f) (-c) := by
    rw [← hleft, ← hright]
    exact (e.toHomeomorph.image_closure A).trans (congrArg closure he)
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact apex_match hc e hmap
  · subst c
    exact zero_impossible hf e (by simpa using hmap) (ha.mono (interior_mono (hleft ▸ subset_closure)))
  · have hmap' : e.symm '' half (-f) (-c) = half f c := by
      rw [← hmap, ← image_comp,e.symm_comp_self,image_id]
    exact apex_match (f := -f) (neg_pos.mpr hc) e.symm (by simpa using hmap')


def U : Space →L[ℝ] ℝ := 2 • X - Y
def V : Space →L[ℝ] ℝ := X + 2 • Y

def sign (s : Bool) : ℝ := if s then 1 else -1
def u (s : Bool) := sign s • U
def v (s : Bool) := sign s • V

def low (i : Fin 6) : ℝ := ![0,6,6,8,6,7] i
def high (i : Fin 6) : ℝ := ![6,8,8,10,7,8] i

def plane (l : Space →L[ℝ] ℝ) (b : ℝ) : Set Space := {p | l p ≤ b}

def band (i : Fin 6) : Set Space := plane (-Z) (-low i) ∩ plane Z (high i)

def core : Set Space := plane U 1 ∩ plane (-U) 1 ∩ plane V 1 ∩ plane (-V) 1

def quad (l m : Space →L[ℝ] ℝ) : Set Space := plane (-l) 0 ∩ plane (-m) 0

def zone (s : Bool) (i : Fin 6) : Set Space :=
  ![quad (u s) (v s),
    quad (u s) (v s) ∩ plane (-u s) (-1),
    quad (u s) (v s) ∩ plane (-v s) (-1),
    quad (u s) (v s),
    core ∩ quad (u s + 2 • v s) (v s - 2 • u s),
    core ∩ quad (-u s + 2 • v s) (-(2 • u s) - v s)] i

def cell (s : Bool) (i : Fin 6) : Set Space := P ∩ band i ∩ zone s i
def A : Set Space := ⋃ q : Bool × Fin 6, cell q.1 q.2

lemma memA (p : Space) : p ∈ A ↔ ∃ s i, p ∈ cell s i := by
  simp [A, Prod.exists]

lemma cell_sub (s : Bool) (i : Fin 6) : cell s i ⊆ A :=
  fun p hp => (memA p).mpr ⟨s,i,hp⟩

def Region (S : Set Space) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (l : ι → Space →L[ℝ] ℝ) (b : ι → ℝ),
    S = {p | ∀ i, l i p ≤ b i}

lemma Region.inter {S T : Set Space} (hs : Region S) (ht : Region T) : Region (S ∩ T) := by
  obtain ⟨ι,hι,l,b,rfl⟩ := hs
  obtain ⟨κ,hκ,m,d,rfl⟩ := ht
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim l m, Sum.elim b d, by ext; simp⟩

lemma plane_region (l : Space →L[ℝ] ℝ) (b : ℝ) : Region (plane l b) :=
  ⟨Unit, inferInstance, fun _ => l, fun _ => b, by ext; simp [plane]⟩

lemma cell_region (s : Bool) (i : Fin 6) : Region (cell s i) := by
  have hp : Region P := ⟨Fin 6,inferInstance,row,bound,rfl⟩
  apply (hp.inter ((plane_region (-Z) (-low i)).inter (plane_region Z (high i)))).inter
  fin_cases i <;> simp [zone,quad,core] <;> repeat' first | apply Region.inter | apply plane_region

lemma cell_convex (s : Bool) (i : Fin 6) : Convex ℝ (cell s i) := by
  obtain ⟨ι,hι,l,b,h⟩ := cell_region s i
  rw [h]
  exact convex_poly l b

lemma band_mem (i : Fin 6) (p : Space) : p ∈ band i ↔ low i ≤ Z p ∧ Z p ≤ high i := by
  simp [band,plane]

lemma inner_plane {l : Space →L[ℝ] ℝ} {b : ℝ} {p : Space} (h : l p < b) :
    p ∈ interior (plane l b) :=
  mem_interior_iff_mem_nhds.mpr ((l.continuous.continuousAt.eventually_lt continuousAt_const h).mono
    fun _ hx => hx.le)

lemma inner_band {i : Fin 6} {p : Space} (h1 : low i < Z p) (h2 : Z p < high i) :
    p ∈ interior (band i) := by
  rw [band,interior_inter]
  exact ⟨inner_plane (by simpa using h1),inner_plane h2⟩

def site (s : Bool) (a b z : ℝ) := point ((2*sign s*a + sign s*b)/5)
  ((2*sign s*b - sign s*a)/5) z

lemma innerP {p : Space} (h : Z p < 10) (a : -10*X p < 2*Z p) (b : 10*X p < 2*Z p)
    (c : -10*Y p < 2*Z p) (d : 30*Y p - 10*X p < 5*Z p)
    (e : 30*X p + 10*Y p < 5*Z p) : p ∈ interior P := by
  apply strict_mem row bound
  intro i
  fin_cases i <;> simp [row,bound] <;> linarith

lemma inner_zone (s : Bool) (i : Fin 6) (p : Space)
    (h : ![0 < u s p ∧ 0 < v s p,
      0 < u s p ∧ 0 < v s p ∧ 1 < u s p,
      0 < u s p ∧ 0 < v s p ∧ 1 < v s p,
      0 < u s p ∧ 0 < v s p,
      |U p| < 1 ∧ |V p| < 1 ∧ 0 < u s p + 2*v s p ∧ 0 < v s p - 2*u s p,
      |U p| < 1 ∧ |V p| < 1 ∧ 0 < -u s p + 2*v s p ∧ 0 < -2*u s p - v s p] i) :
    p ∈ interior (zone s i) := by
  fin_cases i <;> simp [zone,quad,core,interior_inter,abs_lt] at h ⊢ <;>
    repeat' apply And.intro
  all_goals apply inner_plane
  all_goals (try simp) <;> linarith

def sample (s : Bool) (i : Fin 6) : Space :=
  ![site s (1/2) (1/2) 4,site s (5/4) (5/4) 7,site s (5/4) (5/4) 7,
    site s (1/2) (1/2) 9,site s (1/4) (3/4) (13/2),site s (-3/4) (-1/4) (15/2)] i

lemma cell_sample (s : Bool) (i : Fin 6) : sample s i ∈ interior (cell s i) := by
  rw [cell,interior_inter,interior_inter]
  refine ⟨⟨innerP ?_ ?_ ?_ ?_ ?_ ?_,inner_band ?_ ?_⟩,inner_zone s i _ ?_⟩
  all_goals cases s <;> fin_cases i <;> norm_num [low,high,sample,site,sign,u,v,U,V]

lemma cell_poly (s : Bool) (i : Fin 6) : Polytope (cell s i) :=
  ⟨boundedP.subset fun _ h => h.1.1, ⟨_,cell_sample s i⟩, cell_region s i⟩

lemma seam {s t : Bool} {i j : Fin 6} {p : Space}
    (hp : p ∈ interior P) (hi : p ∈ interior (zone s i)) (hj : p ∈ interior (zone t j))
    (hl : low i < Z p) (hu : Z p < high j) (h : low j ≤ high i) :
    p ∈ interior A := by
  have hh : ∀ᶠ q in nhds p, q ∈ P ∧ q ∈ zone s i ∧ q ∈ zone t j ∧
      low i < Z q ∧ Z q < high j :=
    (show ∀ᶠ q in nhds p, q ∈ P from mem_interior_iff_mem_nhds.mp hp).and
      ((show ∀ᶠ q in nhds p, q ∈ zone s i from mem_interior_iff_mem_nhds.mp hi).and
      ((show ∀ᶠ q in nhds p, q ∈ zone t j from mem_interior_iff_mem_nhds.mp hj).and
      ((continuousAt_const.eventually_lt Z.continuous.continuousAt hl).and
      (Z.continuous.continuousAt.eventually_lt continuousAt_const hu))))
  apply mem_interior_iff_mem_nhds.mpr
  apply hh.mono
  rintro q ⟨hP,hs,ht,h1,h2⟩
  rcases le_total (Z q) (high i) with h3|h3
  · exact cell_sub s i ⟨⟨hP,(band_mem _ _).mpr ⟨h1.le,h3⟩⟩,hs⟩
  · exact cell_sub t j ⟨⟨hP,(band_mem _ _).mpr ⟨h.trans h3,h2.le⟩⟩,ht⟩

def edge (s : Bool) (i : Fin 6) (t : Bool) (j : Fin 6) : Prop :=
  (s = t ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
    (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 5))) ∨
    (t = !s ∧ i = 5 ∧ j = 3)

lemma fifth_tail {α : Type} (x : α) (xs : Fin 5 → α) :
    Matrix.vecCons x xs (5 : Fin 6) = xs 4 := rfl

lemma bridge (s t : Bool) (i j : Fin 6) (h : edge s i t j) :
    (cell s i ∩ interior A ∩ cell t j).Nonempty := by
  have join (p : Space)
      (hp : p ∈ interior P) (hi : p ∈ interior (zone s i)) (hj : p ∈ interior (zone t j))
      (hl : low i < Z p) (hu : Z p < high j) (h1 : Z p ≤ high i) (h2 : low j ≤ Z p) :
      (cell s i ∩ interior A ∩ cell t j).Nonempty :=
    ⟨p,⟨⟨⟨interior_subset hp, (band_mem _ _).mpr ⟨hl.le,h1⟩⟩,interior_subset hi⟩,
      seam hp hi hj hl hu (h2.trans h1)⟩,
      ⟨⟨interior_subset hp, (band_mem _ _).mpr ⟨h2,hu.le⟩⟩,interior_subset hj⟩⟩
  rcases h with ⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ | ⟨rfl,rfl,rfl⟩
  · apply join (site s (5/4) (5/4) 6) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]
  · apply join (site s (5/4) (5/4) 7) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]
  · apply join (site s (5/4) (5/4) 8) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]
  · apply join (site s (1/4) (3/4) 6) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]
  · apply join (site s (-1/2) (1/2) 7) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]
  · apply join (site s (-3/4) (-1/4) 8) <;> first | apply innerP | apply inner_zone | skip
    all_goals cases s <;> norm_num [site,sign,low,high,u,v,U,V,Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, fifth_tail]

def part (q : Bool × Fin 6) := cell q.1 q.2 ∩ interior A
def pathRel (q r : Bool × Fin 6) := (part q ∩ part r).Nonempty

lemma step_edge {s t : Bool} {i j : Fin 6} (h : edge s i t j) :
    pathRel (s,i) (t,j) := by
  obtain ⟨p,⟨hp,ha⟩,hp'⟩ := bridge s t i j h
  exact ⟨p,⟨hp,ha⟩,hp',ha⟩

lemma paths (q r : Bool × Fin 6) : Relation.ReflTransGen pathRel q r := by
  let R := Relation.ReflTransGen pathRel
  have rev (p q : Bool × Fin 6) (h : R p q) : R q p := by
    induction h with
    | refl => exact .refl
    | tail h h' ih =>
      obtain ⟨x,hx,hx'⟩ := h'
      exact .head ⟨x,hx',hx⟩ ih
  have paths0 (s : Bool) (i : Fin 6) : R (s,0) (s,i) := by
    have h1 : R (s,0) (s,1) := .single (step_edge (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩))
    have h4 : R (s,0) (s,4) := .single (step_edge (.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩))
    fin_cases i
    · exact .refl
    · exact h1
    · exact h1.tail (step_edge (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))
    · exact h1.tail (step_edge (.inl ⟨rfl,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩))
    · exact h4
    · exact h4.tail (step_edge (.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩))
  have both (s t : Bool) : R (s,0) (t,0) := by
    by_cases h : s = t
    · subst t; exact .refl
    have h' : t = !s := by cases s <;> cases t <;> simp_all
    exact ((paths0 s 5).tail (step_edge (.inr ⟨h',rfl,rfl⟩))).trans (rev _ _ (paths0 t 3))
  exact (rev _ _ (paths0 q.1 q.2)).trans ((both _ _).trans (paths0 r.1 r.2))

lemma connected_A : IsConnected (interior A) := by
  have hc (q : Bool × Fin 6) : IsConnected (part q) := by
    have h := cell_convex q.1 q.2
    have hn : (interior (cell q.1 q.2)).Nonempty := ⟨_,cell_sample q.1 q.2⟩
    apply (h.interior.isConnected hn).subset_closure
    · exact fun p hp => ⟨interior_subset hp,interior_mono (cell_sub _ _) hp⟩
    · rw [h.closure_interior_eq_closure_of_nonempty_interior hn]
      exact fun p hp => subset_closure hp.1
  have hu : (⋃ q, part q) = interior A := by
    ext p
    simp only [mem_iUnion,part,mem_inter_iff]
    exact ⟨fun ⟨q,_,hp⟩ => hp, fun hp => by
      obtain ⟨s,i,h⟩ := (memA p).mp (interior_subset hp)
      exact ⟨(s,i),h,hp⟩⟩
  rw [← hu]
  exact IsConnected.iUnion_of_reflTransGen hc paths


def turn : Space ≃ᵢ Space where
  toEquiv := {
    toFun := fun p => point (-Y p) (X p) (Z p)
    invFun := fun p => point (Y p) (-X p) (Z p)
    left_inv := fun _ => xyz rfl (by simp) rfl
    right_inv := fun _ => xyz (by simp) rfl rfl }
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq,dist_sq]
    change (-Y p - -Y q)^2 + (X p-X q)^2 + (Z p-Z q)^2 = _
    ring

lemma turned (p : Space) : U (turn p) = -V p ∧ V (turn p) = U p ∧ Z (turn p) = Z p := by
  change U (point (-Y p) (X p) (Z p)) = -V p ∧ V (point (-Y p) (X p) (Z p)) = U p ∧ Z p = Z p
  simp [U,V]
  constructor <;> ring

lemma unturned (p : Space) : U (turn.symm p) = V p ∧ V (turn.symm p) = -U p ∧ Z (turn.symm p) = Z p := by
  obtain ⟨h,k,j⟩ := turned (turn.symm p)
  rw [turn.apply_symm_apply] at h k j
  exact ⟨k.symm,by linarith,j.symm⟩

lemma inPuv (p : Space) : p ∈ P ↔ Z p ≤ 10 ∧ -Z p ≤ 2 * U p + V p ∧
    2 * U p + V p ≤ Z p ∧ U p - 2 * V p ≤ Z p ∧
    2 * (V p - U p) ≤ Z p ∧ 2 * (U p + V p) ≤ Z p := by
  rw [inP]
  simp only [U,V,add_apply,sub_apply,smul_apply,two_smul]
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> exact ⟨a,by linarith,by linarith,by linarith,
    by linarith,by linarith⟩

def same (a b : ℝ) : Prop := (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
def outer (a b z : ℝ) : Prop := z ≤ 6 ∨ 8 ≤ z ∨ 1 ≤ |a| ∨ 1 ≤ |b|
def mid (a b : ℝ) : Prop := |a| ≤ 1 ∧ |b| ≤ 1

def paint (a b z : ℝ) : Prop :=
  (outer a b z ∧ same a b) ∨
    (mid a b ∧ ((6 ≤ z ∧ z ≤ 7 ∧ same (a+2*b) (b-2*a)) ∨
      (7 ≤ z ∧ z ≤ 8 ∧ same (-a+2*b) (-2*a-b))))

set_option maxHeartbeats 800000 in
lemma paintA (p : Space) : p ∈ A ↔ p ∈ P ∧ paint (U p) (V p) (Z p) := by
  rw [memA]
  have hz : p ∈ P → 0 ≤ Z p ∧ Z p ≤ 10 := fun hp => ⟨(limits hp).1,(limits hp).2.1⟩
  have hs : ∀ z : ℝ, 1 ≤ |z| ↔ 1 ≤ z ∨ z ≤ -1 := by
    intro z
    rcases le_total z 0 with h|h
    · rw [abs_of_nonpos h]; constructor <;> intro h1 <;> grind
    · rw [abs_of_nonneg h]; constructor <;> intro h1 <;> grind
  constructor
  · rintro ⟨s,i,h⟩
    have hp := h.1.1
    refine ⟨hp,?_⟩
    have hb := (band_mem _ _).mp h.1.2
    have hq := h.2
    cases s <;> fin_cases i <;> norm_num [low,high,zone,quad,core,plane,sign,u,v] at hb hq <;>
      simp only [paint,outer,same,mid,abs_le,hs]
    · exact .inl ⟨.inl hb.2,.inr hq⟩
    · exact .inl ⟨.inr (.inr (.inl (.inr hq.2))),.inr hq.1⟩
    · exact .inl ⟨.inr (.inr (.inr (.inr hq.2))),.inr hq.1⟩
    · exact .inl ⟨.inr (.inl hb.1),.inr hq⟩
    · obtain ⟨⟨⟨⟨hu,hu'⟩,hv⟩,hv'⟩,g⟩ := hq
      exact .inr ⟨⟨⟨by linarith,hu⟩,⟨by linarith,hv⟩⟩,.inl ⟨hb.1,hb.2,.inr
        ⟨by linarith [g.1],by linarith [g.2]⟩⟩⟩
    · obtain ⟨⟨⟨⟨hu,hu'⟩,hv⟩,hv'⟩,g⟩ := hq
      exact .inr ⟨⟨⟨by linarith,hu⟩,⟨by linarith,hv⟩⟩,.inr ⟨hb.1,hb.2,.inr
        ⟨by linarith [g.1],by linarith [g.2]⟩⟩⟩
    · exact .inl ⟨.inl hb.2,.inl hq⟩
    · exact .inl ⟨.inr (.inr (.inl (.inl hq.2))),.inl hq.1⟩
    · exact .inl ⟨.inr (.inr (.inr (.inl hq.2))),.inl hq.1⟩
    · exact .inl ⟨.inr (.inl hb.1),.inl hq⟩
    · obtain ⟨⟨⟨⟨hu,hu'⟩,hv⟩,hv'⟩,g⟩ := hq
      exact .inr ⟨⟨⟨by linarith,hu⟩,⟨by linarith,hv⟩⟩,.inl ⟨hb.1,hb.2,.inl
        ⟨by linarith [g.1],by linarith [g.2]⟩⟩⟩
    · obtain ⟨⟨⟨⟨hu,hu'⟩,hv⟩,hv'⟩,g⟩ := hq
      exact .inr ⟨⟨⟨by linarith,hu⟩,⟨by linarith,hv⟩⟩,.inr ⟨hb.1,hb.2,.inl
        ⟨by linarith [g.1],by linarith [g.2]⟩⟩⟩
  · rintro ⟨hp,h⟩
    obtain ⟨hz1,hz2⟩ := hz hp
    simp only [paint,outer,same,mid,abs_le,hs] at h
    clear hs hz
    have choose_cell (s : Bool) (i : Fin 6) (hb : low i ≤ Z p ∧ Z p ≤ high i)
        (hq : p ∈ zone s i) : ∃ s i, p ∈ cell s i :=
      ⟨s,i,⟨hp,(band_mem _ _).mpr hb⟩,hq⟩
    rcases h with ⟨h,hs'⟩ | ⟨h,h'⟩
    · rcases hs' with ha|ha
      · by_cases hh : Z p ≤ 6
        · exact choose_cell true 0 ⟨hz1,hh⟩ (by simpa [zone,quad,plane,sign,u,v] using ha)
        have hz : 6 < Z p := lt_of_not_ge hh
        by_cases ht : 8 ≤ Z p
        · exact choose_cell true 3 ⟨ht,hz2⟩ (by simpa [zone,quad,plane,sign,u,v] using ha)
        by_cases h1 : 1 ≤ U p
        · exact choose_cell true 1 ⟨hz.le,(lt_of_not_ge ht).le⟩ (by simp [zone,quad,plane,sign,u,v]; exact ⟨ha,h1⟩)
        exact choose_cell true 2 ⟨hz.le,(lt_of_not_ge ht).le⟩ (by
          simp [zone,quad,plane,sign,u,v]
          refine ⟨ha,?_⟩
          rcases h with h|h|(h|h)|h|h <;> linarith [ha.1,ha.2])
      · by_cases hh : Z p ≤ 6
        · exact choose_cell false 0 ⟨hz1,hh⟩ (by simpa [zone,quad,plane,sign,u,v] using ha)
        have hz : 6 < Z p := lt_of_not_ge hh
        by_cases ht : 8 ≤ Z p
        · exact choose_cell false 3 ⟨ht,hz2⟩ (by simpa [zone,quad,plane,sign,u,v] using ha)
        by_cases h1 : U p ≤ -1
        · exact choose_cell false 1 ⟨hz.le,(lt_of_not_ge ht).le⟩ (by simp [zone,quad,plane,sign,u,v]; exact ⟨ha,h1⟩)
        exact choose_cell false 2 ⟨hz.le,(lt_of_not_ge ht).le⟩ (by
          simp [zone,quad,plane,sign,u,v]
          refine ⟨ha,?_⟩
          rcases h with h|h|(h|h)|h|h <;> linarith [ha.1,ha.2])
    · rcases h' with ⟨a,b,g|g⟩|⟨a,b,g|g⟩
      · exact choose_cell true 4 ⟨a,b⟩ (by
          simp [zone,quad,core,plane,sign,u,v]
          exact ⟨⟨⟨⟨h.1.2,by linarith [h.1.1]⟩,h.2.2⟩,by linarith [h.2.1]⟩,
            by linarith [g.1],by linarith [g.2]⟩)
      · exact choose_cell false 4 ⟨a,b⟩ (by
          simp [zone,quad,core,plane,sign,u,v]
          exact ⟨⟨⟨⟨h.1.2,by linarith [h.1.1]⟩,h.2.2⟩,by linarith [h.2.1]⟩,
            by linarith [g.1],by linarith [g.2]⟩)
      · exact choose_cell true 5 ⟨a,b⟩ (by
          simp [zone,quad,core,plane,sign,u,v]
          exact ⟨⟨⟨⟨h.1.2,by linarith [h.1.1]⟩,h.2.2⟩,by linarith [h.2.1]⟩,
            by linarith [g.1],by linarith [g.2]⟩)
      · exact choose_cell false 5 ⟨a,b⟩ (by
          simp [zone,quad,core,plane,sign,u,v]
          exact ⟨⟨⟨⟨h.1.2,by linarith [h.1.1]⟩,h.2.2⟩,by linarith [h.2.1]⟩,
            by linarith [g.1],by linarith [g.2]⟩)

lemma quadrant (a b : ℝ) : same a b ∨ same b (-a) := by
  unfold same
  rcases le_total a 0 with h|h <;> rcases le_total b 0 with h'|h' <;> simp <;> grind

lemma nonoverlap {a b : ℝ} (h : same a b) (h' : same b (-a)) : a = 0 ∨ b = 0 := by
  unfold same at h h'
  rcases h with h|h <;> rcases h' with h'|h' <;> grind

lemma paint_cover (a b z : ℝ) : paint a b z ∨ paint b (-a) z := by
  by_cases h : outer a b z
  · have h' : outer b (-a) z := by unfold outer at *; rw [abs_neg]; tauto
    exact (quadrant a b).imp (fun x => .inl ⟨h,x⟩) (fun x => .inl ⟨h',x⟩)
  unfold outer at h
  push Not at h
  have h1 : mid a b := ⟨h.2.2.1.le,h.2.2.2.le⟩
  have h2 : mid b (-a) := ⟨h.2.2.2.le,by simpa using h.2.2.1.le⟩
  by_cases hz : z ≤ 7
  · rcases quadrant (a+2*b) (b-2*a) with k|k
    · exact .inl (.inr ⟨h1,.inl ⟨h.1.le,hz,k⟩⟩)
    · exact .inr (.inr ⟨h2,.inl ⟨h.1.le,hz,by
        convert k using 1 <;> ring⟩⟩)
  · rcases quadrant (-a+2*b) (-2*a-b) with k|k
    · exact .inl (.inr ⟨h1,.inr ⟨(lt_of_not_ge hz).le,h.2.1.le,k⟩⟩)
    · exact .inr (.inr ⟨h2,.inr ⟨(lt_of_not_ge hz).le,h.2.1.le,by
        convert k using 1 <;> ring⟩⟩)

lemma inside_core {p : Space} (h : mid (U p) (V p)) (h1 : 6 ≤ Z p) (h2 : Z p ≤ 8) :
    p ∈ P := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,d⟩ := abs_le.mp hb
  exact (inPuv _).mpr ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma turn_in {p : Space} (hp : p ∈ P) (h : paint (U p) (V p) (Z p)) : turn p ∈ P := by
  obtain ⟨hu,hv,hz⟩ := turned p
  rcases h with ⟨_,h⟩|⟨⟨h1,h2⟩,h⟩
  · have hn := (limits hp).1
    obtain ⟨a,b,c,d,e,f⟩ := (inPuv _).mp hp
    rw [inPuv,hu,hv,hz]
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      exact ⟨a,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · apply inside_core
    · rw [hu,hv]; exact ⟨by simpa using h2,h1⟩
    · rw [hz]; rcases h with h|h <;> linarith [h.1]
    · rw [hz]; rcases h with h|h <;> linarith [h.2.1]

lemma unturn_in {p : Space} (hp : p ∈ P) (h : paint (V p) (-U p) (Z p)) :
    turn.symm p ∈ P := by
  obtain ⟨hu,hv,hz⟩ := unturned p
  rcases h with ⟨_,h⟩|⟨⟨h1,h2⟩,h⟩
  · have hn := (limits hp).1
    obtain ⟨a,b,c,d,e,f⟩ := (inPuv _).mp hp
    rw [inPuv,hu,hv,hz]
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      exact ⟨a,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · apply inside_core
    · rw [hu,hv]; exact ⟨h1,h2⟩
    · rw [hz]; rcases h with h|h <;> linarith [h.1]
    · rw [hz]; rcases h with h|h <;> linarith [h.2.1]

lemma covers : P = A ∪ turn '' A := by
  apply Subset.antisymm
  · intro p hp
    rcases paint_cover (U p) (V p) (Z p) with h|h
    · exact .inl ((paintA _).mpr ⟨hp,h⟩)
    · refine .inr ⟨turn.symm p,(paintA _).mpr ⟨unturn_in hp h,?_⟩,turn.apply_symm_apply p⟩
      obtain ⟨hu,hv,hz⟩ := unturned p
      rw [hu,hv,hz]
      exact h
  · rintro p (h|⟨q,h,rfl⟩)
    · exact ((paintA _).mp h).1
    · exact turn_in ((paintA _).mp h).1 ((paintA _).mp h).2

def line : Fin 10 → Space →L[ℝ] ℝ := ![U,V,U+2 • V,V-2 • U,-U+2 • V,-(2 • U)-V,U,V,U,V]
def offset : Fin 10 → ℝ := ![0,0,0,0,0,0,1,1,-1,-1]
def level : Fin 6 → ℝ := ![6,7,8,0,0,0]

lemma avoid {l : Space →L[ℝ] ℝ} {b : ℝ} {v : Space} (hv : 0 < l v) :
    IsOpen {x | l x ≠ b} ∧ Dense {x | l x ≠ b} := by
  have hc : IsClosed {x | l x = b} := isClosed_eq l.continuous continuous_const
  have hn : interior {x | l x = b} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he : ∀ᶠ q in nhds x, l q = b := mem_interior_iff_mem_nhds.mp hx
    exact (strictly_below (he.mono fun _ h => h.le) hv).ne he.self_of_nhds
  exact isClosed_isNowhereDense_iff_compl.mp ⟨hc,hc.isNowhereDense_iff.mpr hn⟩

lemma disjoint_pieces : Disjoint (interior A) (interior (turn '' A)) := by
  rw [disjoint_left]
  intro p hp hq
  let l : Fin 10 ⊕ Fin 6 → Space →L[ℝ] ℝ := Sum.elim line (fun _ => Z)
  let b : Fin 10 ⊕ Fin 6 → ℝ := Sum.elim offset level
  have h (i : Fin 10 ⊕ Fin 6) : IsOpen {x | l i x ≠ b i} ∧ Dense {x | l i x ≠ b i} := by
    rcases i with i|i
    · fin_cases i <;> first | (apply avoid (v := point 1 1 0); norm_num [l,line,U,V]; done) | (apply avoid (v := point (-1) (-1) 0); norm_num [l,line,U,V])
    · exact avoid (v := point 0 0 1) (by norm_num [l])
  have hd := dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)
  obtain ⟨q,hg,ha,hb⟩ := hd.inter_nhds_nonempty
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hp) (mem_interior_iff_mem_nhds.mp hq))
  have hl (i : Fin 10) : line i q ≠ offset i := mem_iInter.mp hg (.inl i)
  have hz (i : Fin 6) : Z q ≠ level i := mem_iInter.mp hg (.inr i)
  have h1 := ((paintA q).mp ha).2
  obtain ⟨t,ht,rfl'⟩ := hb
  have h2 := ((paintA t).mp ht).2
  have ht' : t = turn.symm q := by rw [← rfl',turn.symm_apply_apply]
  rw [ht'] at h2
  obtain ⟨hu,hv,hw⟩ := unturned q
  rw [hu,hv,hw] at h2
  have h3 : |U q| ≠ 1 := by
    intro h
    rcases le_total (U q) 0 with h0|h0
    · rw [abs_of_nonpos h0] at h
      exact hl 8 (by change U q = -1; linarith)
    · rw [abs_of_nonneg h0] at h
      exact hl 6 h
  have h4 : |V q| ≠ 1 := by
    intro h
    rcases le_total (V q) 0 with h0|h0
    · rw [abs_of_nonpos h0] at h
      exact hl 9 (by change V q = -1; linarith)
    · rw [abs_of_nonneg h0] at h
      exact hl 7 h
  have h6 : Z q ≠ 6 := hz 0
  have h7 : Z q ≠ 7 := hz 1
  have h8 : Z q ≠ 8 := hz 2
  have clash (h : outer (U q) (V q) (Z q)) (h' : mid (U q) (V q))
      (a : 6 ≤ Z q) (b : Z q ≤ 8) : False := by
    unfold outer at h
    rcases h with h|h|h|h
    · exact h6 (le_antisymm h a)
    · exact h8 (le_antisymm b h)
    · exact h3 (le_antisymm h'.1 h)
    · exact h4 (le_antisymm h'.2 h)
  have houter : outer (V q) (-U q) (Z q) → outer (U q) (V q) (Z q) := by
    unfold outer
    rw [abs_neg]
    tauto
  have hmid : mid (V q) (-U q) → mid (U q) (V q) := by unfold mid; rw [abs_neg]; tauto
  rcases h1 with ⟨ho,h⟩|⟨hm,h⟩ <;> rcases h2 with ⟨ho',h'⟩|⟨hm',h'⟩
  · exact (nonoverlap h h').elim (hl 0) (hl 1)
  · rcases h' with ⟨a,b,_⟩|⟨a,b,_⟩ <;> exact clash ho (hmid hm') (by linarith) (by linarith)
  · rcases h with ⟨a,b,_⟩|⟨a,b,_⟩ <;> exact clash (houter ho') hm (by linarith) (by linarith)
  · rcases h with ⟨a,b,g⟩|⟨a,b,g⟩ <;> rcases h' with ⟨c,d,g'⟩|⟨c,d,g'⟩
    · have h' : same (V q - 2 * U q) (-(U q + 2 * V q)) := by
        convert g' using 1 <;> ring
      exact (nonoverlap g h').elim (by simpa [line,offset,Matrix.cons_val_two] using hl 2)
        (by simpa [line,offset,Matrix.cons_val_three] using hl 3)
    · exact h7 (le_antisymm b c)
    · exact h7 (le_antisymm d a)
    · have h' : same (-2 * U q - V q) (-(-U q + 2 * V q)) := by
        convert g' using 1 <;> ring
      exact (nonoverlap g h').elim (by simpa [line,offset,Matrix.cons_val_four] using hl 4)
        (by have hh := hl 5; change (-(2 • U) - V) q ≠ 0 at hh; simpa [neg_mul] using hh)


lemma solid_turn (S : Set Space) (hs : Solid S) : Solid (turn '' S) := by
  obtain ⟨ι,hι,C,hC,rfl⟩ := hs
  refine ⟨ι,hι,fun i => turn '' C i,fun i => ?_,image_iUnion⟩
  obtain ⟨hb,hi,κ,hκ,l,b,h⟩ := hC i
  have ht : turn '' interior (C i) = interior (turn '' C i) := turn.toHomeomorph.image_interior _
  let L := turn.symm.toRealLinearIsometryEquivOfMapZero (turn.injective ((turn.apply_symm_apply 0).trans (by apply xyz <;> simp [turn])))
  refine ⟨turn.isometry.lipschitz.isBounded_image hb, ht ▸ hi.image _,κ,hκ,fun j => (l j).comp L.toLinearIsometry.toContinuousLinearMap,b,?_⟩
  dsimp only
  rw [h]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    intro j
    change l j (turn.symm (turn q)) ≤ b j
    rw [turn.symm_apply_apply]
    exact hq j
  · intro hp
    exact ⟨turn.symm p,hp,turn.apply_symm_apply p⟩

lemma connected_whole : IsConnected A := by
  apply connected_A.subset_closure interior_subset
  intro p hp
  obtain ⟨s,i,hi⟩ := (memA p).mp hp
  have h := (cell_convex s i).closure_interior_eq_closure_of_nonempty_interior ⟨_,cell_sample s i⟩
  exact closure_mono (interior_mono (cell_sub s i)) (h.symm ▸ subset_closure hi)

lemma example_exists : ∃ P : Set Space, Polytope P ∧
    (∃ A B : Set Space, Solid A ∧ Solid B ∧ IsConnected A ∧ IsConnected B ∧
      IsConnected (interior A) ∧ IsConnected (interior B) ∧
      ¬ Convex ℝ A ∧ ¬ Convex ℝ B ∧ Cut P A B) ∧
    ¬ ∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧
      (interior A).Nonempty ∧ (interior B).Nonempty ∧ Cut P A B := by
  have hp : Polytope P := ⟨boundedP,⟨_,innerP (p := point 0 0 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    Fin 6,inferInstance,row,bound,rfl⟩
  have hA : Solid A := ⟨Bool × Fin 6,inferInstance,fun q => cell q.1 q.2,
    fun q => cell_poly q.1 q.2,rfl⟩
  have hb : IsConnected (interior (turn '' A)) :=
    (show turn '' interior A = interior (turn '' A) from turn.toHomeomorph.image_interior _) ▸
      connected_A.image _ turn.continuous.continuousOn
  have hcut : Cut P A (turn '' A) := ⟨covers,disjoint_pieces,turn,rfl⟩
  have hnc : ¬ Convex ℝ A := by
    intro h
    have h' : Convex ℝ (turn '' A) := by
      let L := turn.toRealLinearIsometryEquivOfMapZero (by apply xyz <;> simp [turn])
      exact h.linear_image L.toLinearEquiv.toLinearMap
    exact no_convex ⟨A,_,h,h',connected_A.nonempty,hb.nonempty,hcut⟩
  have hnc' : ¬ Convex ℝ (turn '' A) := by
    intro h
    have h' : Convex ℝ (turn.symm '' (turn '' A)) := by
      let L := turn.symm.toRealLinearIsometryEquivOfMapZero (turn.injective ((turn.apply_symm_apply 0).trans (by apply xyz <;> simp [turn])))
      exact h.linear_image L.toLinearEquiv.toLinearMap
    rw [← image_comp,turn.symm_comp_self,image_id] at h'
    exact hnc h'
  exact ⟨P,hp,⟨A,_,hA,solid_turn A hA,connected_whole,
    connected_whole.image _ turn.continuous.continuousOn,connected_A,hb,hnc,hnc',hcut⟩, no_convex⟩

end
end OMA.S_mo_472185_c2

theorem OMA.solution : type_of% @OMA.S_mo_472185_c2.main := by
  exact OMA.S_mo_472185_c2.example_exists
