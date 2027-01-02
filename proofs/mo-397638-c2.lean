import OMAStatements.S_mo_397638_c2
open OMA.S_mo_397638_c2 NormedSpace Topology Topology.Homotopy

private noncomputable def floorCoord (x : E) := min 0 (min (x 0) (min (x 1) (x 2)))

private lemma below (x : E) (i : Fin 3) : floorCoord x ≤ x i := by
  have h := min_le_right (0 : ℝ) (min (x 0) (min (x 1) (x 2)))
  fin_cases i
  · exact h.trans (min_le_left _ _)
  · exact h.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact h.trans ((min_le_right _ _).trans (min_le_right _ _))

private lemma upper (x : E) : floorCoord x ≤ 0 := min_le_left _ _

private noncomputable def clip (x : E) : E := fun i => max 0 (x i + floorCoord x)

private lemma contClip : Continuous clip := by
  unfold clip floorCoord
  fun_prop

private lemma clip_id {x : E} (h : ∀ i, 0 ≤ x i) : clip x = x := by
  have h0 : floorCoord x = 0 :=
    min_eq_left (le_min (h 0) (le_min (h 1) (h 2)))
  funext i
  exact (congrArg (max (0 : ℝ)) (show x i + floorCoord x = x i by rw [h0,add_zero])).trans
    (max_eq_right (h i))

private lemma clip_flip {x : E} (h : ∀ i, 0 ≤ x i) : clip (-x) = 0 := by
  funext i
  exact max_eq_left (add_nonpos (neg_nonpos.mpr (h i)) (upper _))

private lemma branch (x : E) (h : floorCoord x ≤ floorCoord (-x)) : clip x = 0 := by
  funext i
  have k : floorCoord x ≤ -(x i) := h.trans (below (-x) i)
  exact max_eq_left (by linarith)

private lemma clip_ne {x : E} (h : x ≠ 1) : clip x ≠ 1 := by
  intro e
  have nonneg (i : Fin 3) : 0 ≤ x i := by
    have p : max 0 (x i + floorCoord x) = (1 : ℝ) := congrFun e i
    by_contra! neg
    rw [max_eq_left (add_nonpos neg.le (upper x))] at p
    exact zero_ne_one p
  exact h ((clip_id nonneg).symm.trans e)

private noncomputable def shell (x : E) := (1 : E) + NormedSpace.normalize (clip x - 1)
private noncomputable def retract (x : E) := shell x - shell (-x)

private lemma shell_zero (x : E) (h : clip x = 0) : shell x = 0 := by
  have hn : ‖(0 : E) - 1‖ = 1 := by simp
  rw [shell,h,normalize_eq_self_of_norm_eq_one hn,zero_sub,add_neg_cancel]

private lemma shell_image {x : E} (h : x ≠ 1) : ‖shell x - 1‖ = 1 := by
  rw [shell,add_sub_cancel_left]
  exact norm_normalize (sub_ne_zero.mpr (clip_ne h))

private lemma nonneg_side {x : E} (h : ‖x - 1‖ = 1) (i : Fin 3) : 0 ≤ x i := by
  have hi : ‖x i - 1‖ ≤ (1 : ℝ) := (pi_norm_le_iff_of_nonneg zero_le_one).mp h.le i
  rw [Real.norm_eq_abs] at hi
  linarith [(abs_le.mp hi).1]

private lemma side_mem {x : E} (h : ‖x - 1‖ = 1) : x ≠ 1 ∧ -x ≠ 1 := by
  constructor
  · rintro rfl
    simp at h
  · intro e
    have k : -(x 0) = 1 := congrFun e 0
    linarith [nonneg_side h 0]

private lemma both_ne {x : E} (h : x ∈ U) : x ≠ 1 ∧ -x ≠ 1 := by
  exact ⟨fun e => h (Or.inl e),fun e => h (Or.inr (neg_eq_iff_eq_neg.mp e))⟩

private lemma contained : W ⊆ U := by
  intro x hx
  have p : x ≠ 1 ∧ -x ≠ 1 := by
    rcases hx with e|e
    · exact side_mem e
    · simpa only [neg_neg] using (side_mem e).symm
  rintro (h|h)
  · exact p.1 h
  · exact p.2 (neg_eq_iff_eq_neg.mpr h)

private lemma retract_mem (x : E) (hx : x ∈ U) : retract x ∈ W := by
  rcases le_total (floorCoord x) (floorCoord (-x)) with h|h
  · right
    rw [retract,shell_zero x (branch x h),zero_sub,neg_neg]
    exact shell_image (both_ne hx).2
  · left
    have k : clip (-x) = 0 := branch (-x) (by rwa [neg_neg])
    rw [retract,shell_zero _ k,sub_zero]
    exact shell_image (both_ne hx).1

private lemma retract_side (x : E) (h : ‖x - 1‖ = 1) : retract x = x := by
  rw [retract,shell_zero _ (clip_flip (nonneg_side h)),sub_zero,shell,clip_id (nonneg_side h),
    normalize_eq_self_of_norm_eq_one h,add_sub_cancel]

private lemma fixed (x : E) (h : x ∈ W) : retract x = x := by
  rcases h with a|a
  · exact retract_side x a
  have p := retract_side (-x) a
  rw [retract,neg_neg] at p
  simpa only [retract,neg_sub,neg_neg] using congrArg Neg.neg p

private lemma contShell {X : Type} [TopologicalSpace X] (f : X → E) (hf : Continuous f)
    (hne : ∀ x, f x ≠ 1) : Continuous fun x => shell (f x) := by
  have h := (contClip.comp hf).sub (continuous_const (y := (1:E)))
  exact continuous_const.add ((h.norm.inv₀ (fun x =>
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (clip_ne (hne x))))).smul h)

private noncomputable def incl : C(W,U) := ⟨fun x => ⟨x.val,contained x.property⟩,
  continuous_subtype_val.subtype_mk _⟩

private noncomputable def back : C(U,W) := ⟨fun x => ⟨retract x.val,retract_mem _ x.property⟩,
  ((contShell (fun x : U => x.val) continuous_subtype_val (fun x => (both_ne x.property).1)).sub
    (contShell (fun x : U => -x.val) continuous_subtype_val.neg
      (fun x => (both_ne x.property).2))).subtype_mk _⟩

private lemma split : Function.LeftInverse back incl := fun x => Subtype.ext (fixed _ x.property)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

private noncomputable def post (n : ℕ) (f : C(X,Y)) (h : f x = y) (p : Ω^ (Fin (n+2)) X x) :
    Ω^ (Fin (n+2)) Y y :=
  ⟨f.comp p.val,fun t ht => (congrArg f (p.property t ht)).trans h⟩

private noncomputable def push (n : ℕ) (f : C(X,Y)) (h : f x = y) :
    HomotopyGroup.Pi (n+2) X x → HomotopyGroup.Pi (n+2) Y y :=
  Quotient.map (post n f h) (fun _ _ hp =>
    ContinuousMap.HomotopicRel.comp_continuousMap hp f)

private lemma preserves (n : ℕ) (f : C(X,Y)) (h : f x = y)
    (a b : HomotopyGroup.Pi (n+2) X x) : push n f h (a*b) = push n f h a * push n f h b := by
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  have tr : post n f h (GenLoop.transAt 0 q p) =
      GenLoop.transAt 0 (post n f h q) (post n f h p) := by
    apply GenLoop.ext
    intro t
    change f (GenLoop.transAt 0 q p t) = _
    simp only [GenLoop.transAt,GenLoop.coe_copy]
    split <;> rfl
  exact (congrArg (push n f h) (HomotopyGroup.mul_spec (i := 0) (p := p) (q := q))).trans
    ((congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin (n+2)) y)) tr).trans
      (HomotopyGroup.mul_spec (i := 0) (p := post n f h p) (q := post n f h q)).symm)

private noncomputable def backMap (n : ℕ) : Higher u n →+ Higher w n :=
  MonoidHom.toAdditive (MonoidHom.mk' (push n back (show back u = w from split w))
    (preserves n back _))

private lemma back_surj (n : ℕ) : Function.Surjective (backMap n) := by
  let h : back u = w := split w
  have sur (z : HomotopyGroup.Pi (n+2) W w) :
      push n back h (push n incl (show incl w = u from rfl) z) = z := by
    refine Quotient.inductionOn z ?_
    intro p
    exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin (n+2)) w))
      (show post n back h (post n incl (show incl w = u from rfl) p) = p from
        GenLoop.ext _ _ fun t => split (p t))
  intro z
  exact ⟨Additive.ofMul (push n incl (show incl w = u from rfl) z.toMul),
    congrArg Additive.ofMul (sur z.toMul)⟩

private lemma detected_of_one {n : ℕ} (g : Higher x n) (φ : Higher x n →+ ℤ)
    (h : φ g = 1) : Detected x n := by
  refine ⟨g,φ,h,?_⟩
  intro ho
  obtain ⟨k,hk,hzero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ho
  have e := congrArg φ hzero
  rw [map_nsmul,h,map_zero,nsmul_eq_mul,mul_one] at e
  exact (Nat.cast_ne_zero.mpr hk.ne') e

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private noncomputable def A : Mat := Matrix.single 0 0 1
private noncomputable def B : Mat := Matrix.single 0 1 1

private noncomputable def testWord : FreeAlgebra ℤ Bool →ₐ[ℤ] Mat :=
  FreeAlgebra.lift ℤ (fun b => if b then B else A)

private lemma testFalse : testWord (FreeAlgebra.ι ℤ false) = A := by
  rw [testWord,FreeAlgebra.lift_ι_apply]
  rfl

private lemma testTrue : testWord (FreeAlgebra.ι ℤ true) = B := by
  rw [testWord,FreeAlgebra.lift_ι_apply]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_397638_c2.main := by
  have fin : ({1,-1} : Set E).Finite := (Set.finite_singleton _).insert _
  have path : IsPathConnected U := fin.countable.isPathConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp [E]))
  have wpath : IsPathConnected W := by
    let pathU : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp path
    have same : Set.range (fun z : U => (back z).val) = W := by
      ext x
      exact ⟨by rintro ⟨z,rfl⟩; exact (back z).property,fun hx =>
        ⟨incl ⟨x,hx⟩,congrArg Subtype.val (split ⟨x,hx⟩)⟩⟩
    rw [← same]
    exact isPathConnected_range back.continuous.subtype_val
  refine ⟨wpath,fin.isClosed.isOpen_compl,path,⟨incl,back,rfl,split⟩,?_⟩
  intro H a b bracket ha hb law
  have ab : A * B = B := by
    unfold A B
    rw [Matrix.single_mul_single_same,one_mul]
  have ba : B * A = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have word (n : ℕ) : ∃ z, testWord (H n z) = B := by
    induction n with
    | zero => exact ⟨b,by rw [hb,testTrue]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨bracket n z,?_⟩
      rw [law,ha,map_sub,map_mul,map_mul,map_mul,testFalse,hz,ab,ba,mul_zero,sub_zero]
  have both (n : ℕ) : Detected w n ∧ Detected u n := by
    obtain ⟨z,hz⟩ := word n
    let φ : Higher w n →+ ℤ := (Matrix.entryAddMonoidHom ℤ (0 : Fin 2) (1 : Fin 2)).comp
      (testWord.toLinearMap.toAddMonoidHom.comp (H n))
    have he : φ z = 1 := by
      change testWord (H n z) 0 1 = 1
      rw [hz,B,Matrix.single_apply_same]
    obtain ⟨v,hv⟩ := back_surj n z
    exact ⟨detected_of_one z φ he,detected_of_one v (φ.comp (backMap n)) (by
      rw [AddMonoidHom.comp_apply,hv,he])⟩
  refine ⟨both,fun c => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max (c*2) (c*3))
  obtain ⟨h,k⟩ := max_lt_iff.mp hn
  exact ⟨n,by linarith,by linarith,both n⟩
