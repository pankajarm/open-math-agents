import OMAStatements.S_mo_226133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226133.main := by
  intro X _ f hf hle hlt hV
  classical
  obtain ⟨V, hVo, hAV, K, hKc, hK0, hK1, hKA⟩ := hV
  have hfc : Continuous f := hf.continuous
  have hX : CompactSpace X := by
    constructor
    have h := hf.isCompact_preimage (isCompact_closedBall (0:ℂ) 1)
    have : f ⁻¹' Metric.closedBall 0 1 = Set.univ := by
      ext x; simpa using hle x
    rwa [this] at h
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ x, ‖f x‖ ≤ ε → x ∈ V := by
    have hc : IsClosed (f '' Vᶜ) := hf.isClosedMap _ hVo.isClosed_compl
    have h0 : (0:ℂ) ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x, hx, h⟩
      exact hx (hAV h)
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hc.isOpen_compl 0 h0
    refine ⟨r/2, by linarith, fun x hx => ?_⟩
    by_contra h
    refine hb (?_ : f x ∈ Metric.ball (0:ℂ) r) ⟨x, h, rfl⟩
    rw [mem_ball_zero_iff]; linarith
  let A : Set ℂ := {z | ε ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hAc : IsCompact A := by
    have : A = Metric.closedBall (0:ℂ) 1 ∩ {z | ε ≤ ‖z‖} := by
      ext z; simp [A, and_comm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hU : ∀ z : A, ∃ U : Set ℂ, IsOpen U ∧ (z:ℂ) ∈ U ∧
      ∃ (F : Type) (_ : TopologicalSpace F)
        (e : {x : X // f x ∈ U} ≃ₜ {z : ℂ // z ∈ U ∧ ‖z‖ ≤ 1} × F),
        ∀ x, ((e x).1 : ℂ) = f x := by
    intro z
    refine hlt z z.2.2 ?_
    intro h
    have := z.2.1
    rw [h, norm_zero] at this
    linarith
  choose U hUo hUz F tF e he using hU
  obtain ⟨d, hd, hL⟩ := lebesgue_number_lemma_of_metric hAc hUo
    (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hUz _⟩)
  obtain ⟨δ, hδ, hδd, hδε⟩ : ∃ δ > 0, 2 * δ ≤ d ∧ δ ≤ ε / 2 :=
    ⟨min (d/2) (ε/2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (d/2) (ε/2)], min_le_right _ _⟩
  obtain ⟨Z, hZA, hZf, hZc⟩ := finite_cover_balls_of_compact hAc (show 0 < δ/4 by linarith)
  let l := hZf.toFinset.toList
  obtain ⟨η, hη, hη1, hηl, hηε⟩ : ∃ η > 0, η ≤ 1 ∧ (l.length : ℝ) * η ≤ 1/2 ∧ η * δ < ε/2 := by
    have hn : (0:ℝ) ≤ l.length := Nat.cast_nonneg _
    refine ⟨min (1 / (2 * (l.length + 1))) (min 1 (ε / (4 * δ))), ?_, ?_, ?_, ?_⟩
    · refine lt_min (by positivity) (lt_min one_pos (by positivity))
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) hδ.le) ?_
      have : ε / (4 * δ) * δ = ε/4 := by field_simp
      rw [this]; linarith
  let P : C(unitInterval × X, X) → Prop := fun h =>
    (∀ x, h (0, x) = x) ∧ (∀ t x, f x = 0 → h (t, x) = x) ∧ (∀ t x, ‖f (h (t, x))‖ ≤ ‖f x‖)
  have move : ∀ c ∈ A, ∃ h : C(unitInterval × X, X), P h ∧
      (∀ t x, dist (f (h (t,x))) (f x) ≤ η * δ) ∧
      (∀ x, dist (f x) c ≤ 3 * δ / 4 → ‖f (h (1,x))‖ ≤ ‖f x‖ - η * δ / 4) := by
    intro c hc
    obtain ⟨i, hi⟩ := hL c hc
    let φ : ℂ → ℝ := fun w => max 0 (δ - dist w c)
    let s : unitInterval → ℂ → ℝ := fun t w => 1 - (t:ℝ) * η * φ w / max ‖w‖ (ε/2)
    have hm : ∀ w : ℂ, 0 < max ‖w‖ (ε/2) := fun w => lt_max_of_lt_right (by linarith)
    have φ0 : ∀ w, 0 ≤ φ w := fun w => le_max_left _ _
    have φδ : ∀ w, φ w ≤ δ := fun w => max_le hδ.le (by linarith [dist_nonneg (x := w) (y := c)])
    have hbig : ∀ w, φ w ≠ 0 → dist w c < δ ∧ ε/2 ≤ ‖w‖ := by
      intro w hw
      have h1 : dist w c < δ := by
        by_contra h
        exact hw (max_eq_left (by linarith [not_lt.1 h]))
      refine ⟨h1, ?_⟩
      have h2 := norm_le_norm_add_norm_sub' c w
      rw [← dist_eq_norm, dist_comm] at h2
      linarith [hc.1]
    have key : ∀ t w, 0 ≤ s t w ∧ s t w ≤ 1 ∧ (1 - s t w) * ‖w‖ = (t:ℝ) * η * φ w := by
      intro t w
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hq : (t:ℝ) * η * φ w ≤ η * δ := by
        have : (t:ℝ) * η ≤ η := by nlinarith
        exact mul_le_mul this (φδ w) (φ0 w) hη.le
      have hq0 : 0 ≤ (t:ℝ) * η * φ w := mul_nonneg (mul_nonneg ht0 hη.le) (φ0 w)
      refine ⟨?_, ?_, ?_⟩
      · have : (t:ℝ) * η * φ w / max ‖w‖ (ε/2) ≤ 1 := by
          rw [div_le_one (hm w)]
          linarith [le_max_right ‖w‖ (ε/2)]
        simp only [s]; linarith
      · have := div_nonneg hq0 (hm w).le
        simp only [s]; linarith
      · by_cases h : φ w = 0
        · simp [s, h]
        · have := (hbig w h).2
          have hw : ‖w‖ ≠ 0 := by intro h'; linarith
          simp only [s, max_eq_left this]
          field_simp
          ring
    have nrm : ∀ t w, ‖(s t w : ℂ) * w‖ = ‖w‖ - (t:ℝ) * η * φ w := by
      intro t w
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (key t w).1]
      linear_combination -(key t w).2.2
    have dst : ∀ t w, dist ((s t w : ℂ) * w) w ≤ (t:ℝ) * η * φ w := by
      intro t w
      have : (s t w : ℂ) * w - w = -(((1 - s t w : ℝ) : ℂ) * w) := by push_cast; ring
      rw [dist_eq_norm, this, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(key t w).2.1]), (key t w).2.2]
    have dst' : ∀ t w, dist ((s t w : ℂ) * w) w ≤ η * δ := by
      intro t w
      refine (dst t w).trans ?_
      have : (t:ℝ) * η ≤ η := by nlinarith [t.2.1, t.2.2]
      exact mul_le_mul this (φδ w) (φ0 w) hη.le
    have mem : ∀ t w, w ∈ U i → ‖w‖ ≤ 1 → (s t w : ℂ) * w ∈ U i ∧ ‖(s t w : ℂ) * w‖ ≤ 1 := by
      intro t w hw hw1
      constructor
      · by_cases h : φ w = 0
        · have : s t w = 1 := by simp [s, h]
          simpa [this] using hw
        · apply hi
          rw [Metric.mem_ball]
          have h1 := dist_triangle ((s t w : ℂ) * w) w c
          have h2 := dst' t w
          have h3 : η * δ ≤ δ := by nlinarith
          linarith [(hbig w h).1]
      · rw [nrm]
        have : 0 ≤ (t:ℝ) * η * φ w := mul_nonneg (mul_nonneg t.2.1 hη.le) (φ0 w)
        linarith
    have scont : Continuous fun p : unitInterval × ℂ => ((s p.1 p.2 : ℝ) : ℂ) * p.2 := by
      have hφ : Continuous φ := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      have : Continuous fun p : unitInterval × ℂ => s p.1 p.2 := by
        refine continuous_const.sub (Continuous.div ?_ ?_ (fun p => (hm p.2).ne'))
        · exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hφ.comp continuous_snd)
        · exact continuous_snd.norm.max continuous_const
      exact (Complex.continuous_ofReal.comp this).mul continuous_snd
    let new : unitInterval × {x : X // f x ∈ U i} → X := fun p =>
      ((e i).symm (⟨(s p.1 (f p.2.1) : ℂ) * f p.2.1, mem _ _ p.2.2 (hle _)⟩, ((e i) p.2).2)).1
    let M : unitInterval × X → X := fun p =>
      if h : f p.2 ∈ U i then new (p.1, ⟨p.2, h⟩) else p.2
    have fM : ∀ t x, f (M (t,x)) = (s t (f x) : ℂ) * f x := by
      intro t x
      by_cases h : f x ∈ U i
      · simp only [M, dif_pos h, new]
        rw [← he i, Homeomorph.apply_symm_apply]
      · have : φ (f x) = 0 := by
          by_contra h'
          apply h
          apply hi
          rw [Metric.mem_ball]
          linarith [(hbig _ h').1]
        simp [M, dif_neg h, s, this]
    have Mid : ∀ t x, s t (f x) = 1 → M (t,x) = x := by
      intro t x hs
      by_cases h : f x ∈ U i
      · simp only [M, dif_pos h, new]
        have : (e i).symm (⟨(s t (f x) : ℂ) * f x, mem _ _ h (hle _)⟩, ((e i) ⟨x, h⟩).2)
            = ⟨x, h⟩ := by
          rw [Homeomorph.symm_apply_eq]
          refine Prod.ext (Subtype.ext ?_) rfl
          rw [he i]; simp [hs]
        rw [this]
      · simp [M, dif_neg h]
    have Mc : Continuous M := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : f p.2 ∈ U i
      · have ho : IsOpen {p : unitInterval × X | f p.2 ∈ U i} :=
          (hUo i).preimage (hfc.comp continuous_snd)
        refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hp)
        rw [continuousOn_iff_continuous_restrict]
        let g : {p : unitInterval × X | f p.2 ∈ U i} → unitInterval × {x : X // f x ∈ U i} :=
          fun q => (q.1.1, ⟨q.1.2, q.2⟩)
        have hg : Continuous g :=
          (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        have hnew : Continuous new := by
          refine continuous_subtype_val.comp ((e i).symm.continuous.comp ?_)
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
          · exact scont.comp (continuous_fst.prodMk (hfc.comp (continuous_subtype_val.comp continuous_snd)))
          · exact continuous_snd.comp ((e i).continuous.comp continuous_snd)
        refine (hnew.comp hg).congr (fun q => ?_)
        have hq : f q.1.2 ∈ U i := q.2
        simp only [Set.restrict_apply, M, dif_pos hq, Function.comp, g]
      · have ho : IsOpen {p : unitInterval × X | δ < dist (f p.2) c} :=
          isOpen_lt continuous_const ((hfc.comp continuous_snd).dist continuous_const)
        have hp' : δ < dist (f p.2) c := by
          by_contra h
          apply hp
          apply hi
          rw [Metric.mem_ball]
          linarith [not_lt.1 h]
        refine (continuous_snd.continuousAt).congr ?_
        filter_upwards [ho.mem_nhds hp'] with q hq
        have : φ (f q.2) = 0 := max_eq_left (by
          have : δ < dist (f q.2) c := hq
          linarith)
        exact (Mid q.1 q.2 (by simp [s, this])).symm
    refine ⟨⟨M, Mc⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x
      exact Mid 0 x (by simp [s])
    · intro t x hx
      refine Mid t x ?_
      have : φ (f x) = 0 := by
        by_contra h
        have := (hbig _ h).2
        rw [hx, norm_zero] at this
        linarith
      simp [s, this]
    · intro t x
      change ‖f (M (t,x))‖ ≤ ‖f x‖
      rw [fM, nrm]
      have : 0 ≤ (t:ℝ) * η * φ (f x) := mul_nonneg (mul_nonneg t.2.1 hη.le) (φ0 _)
      linarith
    · intro t x
      change dist (f (M (t,x))) (f x) ≤ η * δ
      rw [fM]; exact dst' _ _
    · intro x hx
      change ‖f (M (1,x))‖ ≤ ‖f x‖ - η * δ / 4
      rw [fM, nrm]
      have h1 : δ/4 ≤ φ (f x) := le_max_of_le_right (by linarith)
      have := mul_le_mul_of_nonneg_left h1 hη.le
      simp only [Set.Icc.coe_one, one_mul]
      linarith
  let comp : C(unitInterval × X, X) → C(unitInterval × X, X) → C(unitInterval × X, X) :=
    fun a b => b.comp (ContinuousMap.fst.prodMk a)
  have compv : ∀ a b p, comp a b p = b (p.1, a p) := fun a b p => rfl
  have Pcomp : ∀ a b, P a → P b → P (comp a b) := by
    intro a b ha hb
    refine ⟨fun x => ?_, fun t x hx => ?_, fun t x => ?_⟩
    · rw [compv, ha.1, hb.1]
    · rw [compv, ha.2.1 t x hx, hb.2.1 t x hx]
    · rw [compv]; exact (hb.2.2 _ _).trans (ha.2.2 _ _)
  let I0 : C(unitInterval × X, X) := ContinuousMap.snd
  have PI : P I0 := ⟨fun x => rfl, fun t x _ => rfl, fun t x => le_rfl⟩
  have lst : ∀ m : List ℂ, (∀ c ∈ m, c ∈ A) → ∃ h, P h ∧
      (∀ t x, dist (f (h (t,x))) (f x) ≤ m.length * (η * δ)) ∧
      (∀ x, ∀ c ∈ m, dist (f x) c ≤ δ / 4 → (m.length : ℝ) * η ≤ 1/2 →
        ‖f (h (1,x))‖ ≤ ‖f x‖ - η * δ / 4) := by
    intro m
    induction m using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨I0, PI, fun t x => by simp [I0], fun x c hc => by simp at hc⟩
    | append_singleton m a ih =>
      intro hm
      obtain ⟨h, Ph, hd1, hd2⟩ := ih (fun c hc => hm c (by simp [hc]))
      obtain ⟨g, Pg, gd1, gd2⟩ := move a (hm a (by simp))
      refine ⟨comp h g, Pcomp _ _ Ph Pg, ?_, ?_⟩
      · intro t x
        rw [compv]
        have h1 := dist_triangle (f (g (t, h (t,x)))) (f (h (t,x))) (f x)
        have h2 := gd1 t (h (t,x))
        have h3 := hd1 t x
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        linarith
      · intro x c hc hxc hlen
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hlen
        have hlen' : (m.length : ℝ) * η ≤ 1/2 := by nlinarith
        rw [compv]
        rcases List.mem_append.1 hc with hc | hc
        · exact (Pg.2.2 _ _).trans (hd2 x c hc hxc hlen')
        · have hca : c = a := by simpa using hc
          subst hca
          have h1 : dist (f (h (1,x))) c ≤ 3 * δ / 4 := by
            have h1 := dist_triangle (f (h (1,x))) (f x) c
            have h2 := hd1 1 x
            have h3 : (m.length : ℝ) * (η * δ) ≤ δ/2 := by
              have := mul_le_mul_of_nonneg_right hlen' hδ.le
              linarith
            linarith
          exact (gd2 _ h1).trans (by linarith [Ph.2.2 1 x])
  obtain ⟨R, PR, _, hR⟩ := lst l (fun c hc => hZA (by simpa [l] using hc))
  have Rdec : ∀ x, ε ≤ ‖f x‖ → ‖f (R (1,x))‖ ≤ ‖f x‖ - η * δ / 4 := by
    intro x hx
    have : f x ∈ A := ⟨hx, hle x⟩
    obtain ⟨c, hcZ, hcx⟩ := Set.mem_iUnion₂.1 (hZc this)
    exact hR x c (by simpa [l] using hcZ) (Metric.mem_ball.1 hcx).le hηl
  have it : ∀ n : ℕ, ∃ h, P h ∧ ∀ x, ‖f (h (1,x))‖ ≤ ε ∨ ‖f (h (1,x))‖ ≤ 1 - n * (η * δ / 4) := by
    intro n
    induction n with
    | zero => exact ⟨I0, PI, fun x => Or.inr (by simpa [I0] using hle x)⟩
    | succ n ih =>
      obtain ⟨h, Ph, hh⟩ := ih
      refine ⟨comp h R, Pcomp _ _ Ph PR, fun x => ?_⟩
      rw [compv]
      rcases hh x with h1 | h1
      · exact Or.inl ((PR.2.2 _ _).trans h1)
      · by_cases h2 : ε ≤ ‖f (h (1,x))‖
        · right
          have := Rdec _ h2
          push_cast
          linarith
        · exact Or.inl ((PR.2.2 _ _).trans (le_of_not_ge h2))
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (η * δ / 4))
  have hpos : 0 < η * δ / 4 := by positivity
  rw [div_lt_iff₀ hpos] at hn
  obtain ⟨H, PH, hH⟩ := it n
  have HV : ∀ x, H (1,x) ∈ V := by
    intro x
    apply hεV
    rcases hH x with h | h
    · exact h
    · linarith [norm_nonneg (f (H (1,x)))]
  have c1 : Continuous fun x => H (1,x) := H.continuous.comp (continuous_const.prodMk continuous_id)
  have KH : Continuous fun p : unitInterval × X => K (p.1, H (1, p.2)) :=
    hKc.comp_continuous (continuous_fst.prodMk (c1.comp continuous_snd))
      (fun p => ⟨Set.mem_univ _, HV _⟩)
  let r : C(X, X) := ⟨fun x => K (1, H (1,x)), KH.comp (continuous_const.prodMk continuous_id)⟩
  let h1 : C(X, X) := ⟨fun x => H (1,x), c1⟩
  let F1 : ContinuousMap.HomotopyRel (ContinuousMap.id X) h1 (f ⁻¹' {0}) :=
    { toContinuousMap := H
      map_zero_left := PH.1
      map_one_left := fun x => rfl
      prop' := fun t x hx => PH.2.1 t x hx }
  let F2 : ContinuousMap.HomotopyRel h1 r (f ⁻¹' {0}) :=
    { toContinuousMap := ⟨fun p => K (p.1, H (1, p.2)), KH⟩
      map_zero_left := fun x => hK0 _ (HV x)
      map_one_left := fun x => rfl
      prop' := fun t x hx => by
        change K (t, H (1,x)) = H (1,x)
        rw [PH.2.1 1 x hx]
        exact hKA t x hx }
  exact ⟨r, fun x => hK1 _ (HV x), ⟨F1.trans F2⟩⟩
