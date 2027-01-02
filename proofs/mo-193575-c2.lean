import OMAStatements.S_mo_193575_c2

open scoped unitInterval ContinuousMap
namespace OMA.S_mo_193575_c2
noncomputable section

private theorem atZero : clip 0 = 0 :=
  Set.projIcc_of_mem _ (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

private theorem atOne : clip 1 = 1 :=
  Set.projIcc_of_mem _ (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

private def low (x : Cyl) : Sphere :=
  pt (clip (3 * x.1.val)) (x.2.1 + x.2.2) (- (3 • x.2.2))
private def middle (x : Cyl) : Sphere :=
  pt (clip (2 - 3 * x.1.val)) (x.2.1 + x.2.2) (4 • x.2.2)
private def high (x : Cyl) : Sphere :=
  pt (clip (3 * x.1.val - 2)) (2 • x.2.1) (4 • x.2.2)

private def folded (x : Cyl) : Sphere :=
  if x.1.val ≤ 1/3 then low x
  else if x.1.val ≤ 2/3 then middle x else high x

private theorem continuousPt {r : Cyl → I} {u v : Cyl → T}
    (hr : Continuous r) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => pt (r x) (u x) (v x) :=
  continuous_quot_mk.comp (hr.prodMk (hu.prodMk hv))

private theorem foldedCont : Continuous folded := by
  have hr : Continuous (fun x : Cyl => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun x : Cyl => x.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun x : Cyl => x.2.2) := continuous_snd.comp continuous_snd
  have hc : Continuous clip := continuous_projIcc
  have h3 := continuous_const.mul (f := fun _ : Cyl => (3 : ℝ)) hr
  have hl : Continuous low :=
    continuousPt (hc.comp h3) (hu.add hv) (hv.const_smul (3 : ℕ)).neg
  have hm : Continuous middle :=
    continuousPt (hc.comp (continuous_const.sub h3)) (hu.add hv) (hv.const_smul (4 : ℕ))
  have hh : Continuous high :=
    continuousPt (hc.comp (h3.sub continuous_const)) (hu.const_smul (2 : ℕ))
      (hv.const_smul (4 : ℕ))
  have hmh : Continuous (fun x : Cyl => if x.1.val ≤ 2/3 then middle x else high x) := by
    refine continuous_if_le hr continuous_const hm.continuousOn hh.continuousOn ?_
    intro x hx
    change x.1.val = 2/3 at hx
    unfold middle high
    rw [show 2 - 3 * x.1.val = 0 by linarith, show 3 * x.1.val - 2 = 0 by linarith, atZero]
    exact Quot.sound (Seam.zero _ _ _)
  unfold folded
  refine continuous_if_le hr continuous_const hl.continuousOn hmh.continuousOn ?_
  intro x hx
  change x.1.val = 1/3 at hx
  rw [if_pos (show x.1.val ≤ 2/3 by linarith)]
  unfold low middle
  rw [show 2 - 3 * x.1.val = 1 by linarith, show 3 * x.1.val = 1 by linarith, atOne]
  exact Quot.sound (Seam.one _ _ _)

private theorem foldedSeam (x y : Cyl) (h : Seam x y) : folded x = folded y := by
  cases h with
  | zero u w v =>
    simp only [folded, show (0:I).val = 0 from rfl, if_pos (show (0:ℝ) ≤ 1/3 by norm_num),
      low, mul_zero, atZero]
    exact Quot.sound (Seam.zero _ _ _)
  | one u v w =>
    simp only [folded, show (1:I).val = 1 from rfl, if_neg (show ¬ (1:ℝ) ≤ 1/3 by norm_num),
      if_neg (show ¬ (1:ℝ) ≤ 2/3 by norm_num), high, mul_one,
      show (3:ℝ)-2 = 1 by norm_num, atOne]
    exact Quot.sound (Seam.one _ _ _)

private def F : C(Sphere,Sphere) :=
  ⟨Quot.lift folded foldedSeam, continuous_quot_lift _ foldedCont⟩

private theorem Fpt (r : I) (u v : T) : F (pt r u v) = folded (r,u,v) := rfl

private theorem deckPt (q : ℕ) (r : I) (u v : T) :
    deck q (pt r u v) = pt r (u+step) (v+q • step) := rfl

private theorem seventh : (7:ℕ) • step = 0 := by
  unfold step
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num

private theorem equivariant (z : Sphere) : F (deck 1 z) = deck 2 (deck 2 (F z)) := by
  induction z using Quot.ind with
  | mk x =>
    rcases x with ⟨r,u,v⟩
    change F (deck 1 (pt r u v)) = deck 2 (deck 2 (F (pt r u v)))
    rw [deckPt, Fpt, Fpt]
    simp only [folded, one_smul]
    split
    · unfold low
      rw [deckPt, deckPt]
      congr 1
      · simp only [add_assoc]; ac_rfl
      · calc
          _ = -(3 • v) + 2 • step + 2 • step - 7 • step := by simp only [smul_add, two_smul]; abel
          _ = _ := by rw [seventh, sub_zero]
    · split
      · unfold middle
        rw [deckPt, deckPt]
        congr 1 <;> simp only [smul_add, add_assoc] <;> abel
      · unfold high
        rw [deckPt, deckPt]
        congr 1 <;> simp only [smul_add, add_assoc] <;> abel

private theorem projectDeck (q : ℕ) (z : Sphere) :
    project q z = project q (deck q z) := Quot.sound rfl

private theorem descend (x y : Sphere) (h : deck 1 x = y) :
    project 2 (F x) = project 2 (F y) := by
  subst y
  rw [equivariant]
  exact (projectDeck 2 _).trans (projectDeck 2 _)

private def f : C(Lens 1,Lens 2) :=
  ⟨Quot.lift (fun x => project 2 (F x)) descend,
    continuous_quot_lift _ (continuous_quot_mk.comp F.continuous)⟩

private theorem lifting : lifts f F := ⟨equivariant, fun _ => rfl⟩

private def canon : Sphere → Cyl :=
  Quot.lift (fun x : Cyl => (x.1, if x.1 = 0 then (0:T) else x.2.1,
    if x.1 = 1 then (0:T) else x.2.2)) (by
      intro a b h
      cases h <;> simp)

private theorem interior {r s : I} {u v w x : T} (hs : s ≠ 0) (ht : s ≠ 1) :
    pt r u v = pt s w x ↔ r = s ∧ u = w ∧ v = x := by
  refine ⟨fun e => ?_, ?_⟩
  · have eq := congrArg canon e
    have er : r = s := congrArg Prod.fst eq
    subst r
    change (s, if s = 0 then (0:T) else u, if s = 1 then (0:T) else v) =
      (s, if s = 0 then (0:T) else w, if s = 1 then (0:T) else x) at eq
    simpa only [if_neg hs, if_neg ht, Prod.mk.injEq, true_and] using eq
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private def root (n : ℕ) (j : Fin n) : T := j.val • ((1 / n : ℝ) : T)
private theorem rootInj (n : ℕ) (hn : 0 < n) : Function.Injective (root n) := by
  intro i j e
  apply Fin.ext
  have ho := AddCircle.addOrderOf_period_div (p := (1:ℝ)) hn
  exact nsmul_injOn_Iio_addOrderOf (x := ((1 / n : ℝ) : T))
    (by rw [Set.mem_Iio, ho]; exact i.isLt)
    (by rw [Set.mem_Iio, ho]; exact j.isLt) e

private theorem roots (n : ℕ) (hn : 0 < n) (v : T) :
    n • v = 0 ↔ ∃ j : Fin n, root n j = v := by
  rw [AddCircle.nsmul_eq_zero_iff hn]
  simp only [AddCircle.natCast_div_mul_eq_nsmul]
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨⟨m,hm⟩,h⟩
  · rintro ⟨j,h⟩
    exact ⟨j.val,j.isLt,h⟩

private def first : I := ⟨1/6, by constructor <;> norm_num⟩
private def third : I := ⟨5/6, by constructor <;> norm_num⟩

private def leftPts (i : Fin 3) := pt first (-root 3 i) (root 3 i)
private def centerPts (i : Fin 4) := pt mid (-root 4 i) (root 4 i)
private def rightPts (i : Fin 2 × Fin 4) := pt third (root 2 i.1) (root 4 i.2)
private def negPts := Sum.elim leftPts centerPts

private theorem fstIn : first ≠ 0 ∧ first ≠ 1 := by
  constructor <;> intro e <;> have h := congrArg Subtype.val e
  · change (1:ℝ)/6 = 0 at h
    norm_num at h
  · change (1:ℝ)/6 = 1 at h
    norm_num at h

private theorem midIn : mid ≠ 0 ∧ mid ≠ 1 := by
  constructor <;> intro e <;> have h := congrArg Subtype.val e
  · change (1:ℝ)/2 = 0 at h
    norm_num at h
  · change (1:ℝ)/2 = 1 at h
    norm_num at h

private theorem thirdIn : third ≠ 0 ∧ third ≠ 1 := by
  constructor <;> intro e <;> have h := congrArg Subtype.val e
  · change (5:ℝ)/6 = 0 at h
    norm_num at h
  · change (5:ℝ)/6 = 1 at h
    norm_num at h

private theorem distinct : Function.Injective (Sum.elim negPts rightPts) := by
  refine Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_) ?_ ?_
  · intro i j h
    exact rootInj 3 (by decide) ((interior fstIn.1 fstIn.2).mp h).2.2
  · intro i j h
    exact rootInj 4 (by decide) ((interior midIn.1 midIn.2).mp h).2.2
  · intro i j h
    have e := congrArg Subtype.val ((interior midIn.1 midIn.2).mp h).1
    change (1:ℝ) / 6 = 1 / 2 at e
    norm_num at e
  · intro i j h
    have e := ((interior thirdIn.1 thirdIn.2).mp h).2
    exact Prod.ext (rootInj 2 (by decide) e.1) (rootInj 4 (by decide) e.2)
  · intro i j
    cases i with
    | inl i =>
      intro h
      have e := congrArg Subtype.val ((interior thirdIn.1 thirdIn.2).mp h).1
      change (1:ℝ) / 6 = 5 / 6 at e
      norm_num at e
    | inr i =>
      intro h
      have e := congrArg Subtype.val ((interior thirdIn.1 thirdIn.2).mp h).1
      change (1:ℝ) / 2 = 5 / 6 at e
      norm_num at e

private theorem target {r : ℝ} {u v : T} (hr : r ∈ Set.Icc 0 1) :
    pt (clip r) u v = pt mid 0 0 ↔ r = 1/2 ∧ u = 0 ∧ v = 0 := by
  rw [interior midIn.1 midIn.2]
  unfold clip
  rw [Set.projIcc_of_mem _ hr, ← Subtype.val_inj]
  rfl

private theorem allSheets (z : Sphere) (hz : F z = pt mid 0 0) :
    (∃ i, negPts i = z) ∨ (∃ i, rightPts i = z) := by
  induction z using Quot.ind with
  | mk x =>
    rcases x with ⟨r,u,v⟩
    change F (pt r u v) = _ at hz
    change (∃ i, negPts i = pt r u v) ∨ (∃ i, rightPts i = pt r u v)
    rw [Fpt] at hz
    simp only [folded] at hz
    have hr := r.property.1
    have hs := r.property.2
    split at hz
    · unfold low at hz
      have h := target (r := 3 * r.val) (by constructor <;> linarith) |>.mp hz
      have er : r = first := Subtype.ext (show r.val = 1/6 by linarith [h.1])
      have eu : u = -v := eq_neg_of_add_eq_zero_left h.2.1
      obtain ⟨i,e⟩ := (roots 3 (by decide) v).mp (neg_eq_zero.mp h.2.2)
      exact Or.inl ⟨.inl i, by subst r; subst u; rw [← e]; rfl⟩
    · split at hz
      · unfold middle at hz
        have h := target (r := 2 - 3 * r.val) (by constructor <;> linarith) |>.mp hz
        have er : r = mid := Subtype.ext (show r.val = 1/2 by linarith [h.1])
        have eu : u = -v := eq_neg_of_add_eq_zero_left h.2.1
        obtain ⟨i,e⟩ := (roots 4 (by decide) v).mp h.2.2
        exact Or.inl ⟨.inr i, by subst r; subst u; rw [← e]; rfl⟩
      · unfold high at hz
        have h := target (r := 3 * r.val - 2) (by constructor <;> linarith) |>.mp hz
        have er : r = third := Subtype.ext (show r.val = 5/6 by linarith [h.1])
        obtain ⟨i,e⟩ := (roots 2 (by decide) u).mp h.2.1
        obtain ⟨j,e'⟩ := (roots 4 (by decide) v).mp h.2.2
        exact Or.inr ⟨(i,j), by rw [← e, ← e', er]; rfl⟩

private theorem inFiber (z : Sphere) :
    F z = pt mid 0 0 ↔ (∃ i, negPts i = z) ∨ (∃ i, rightPts i = z) := by
  refine ⟨allSheets z, ?_⟩
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · cases i with
    | inl i =>
      change F (pt first (-root 3 i) (root 3 i)) = _
      rw [Fpt]
      simp only [folded, show first.val = 1/6 from rfl, if_pos (show (1:ℝ)/6 ≤ 1/3 by norm_num), low]
      apply (target (by constructor <;> norm_num)).mpr
      exact ⟨by norm_num, neg_add_cancel _, neg_eq_zero.mpr ((roots 3 (by decide) _).mpr ⟨i,rfl⟩)⟩
    | inr i =>
      change F (pt mid (-root 4 i) (root 4 i)) = _
      rw [Fpt]
      simp only [folded, show mid.val = 1/2 from rfl,
        if_neg (show ¬ (1:ℝ)/2 ≤ 1/3 by norm_num), if_pos (show (1:ℝ)/2 ≤ 2/3 by norm_num), middle]
      apply (target (by constructor <;> norm_num)).mpr
      exact ⟨by norm_num, neg_add_cancel _, (roots 4 (by decide) _).mpr ⟨i,rfl⟩⟩
  · unfold rightPts
    rw [Fpt]
    simp only [folded, show third.val = 5/6 from rfl, if_neg (show ¬ (5:ℝ)/6 ≤ 1/3 by norm_num),
      if_neg (show ¬ (5:ℝ)/6 ≤ 2/3 by norm_num), high]
    apply (target (by constructor <;> norm_num)).mpr
    exact ⟨by norm_num, (roots 2 (by decide) _).mpr ⟨j.1,rfl⟩, (roots 4 (by decide) _).mpr ⟨j.2,rfl⟩⟩

private theorem negative (i : Fin 3 ⊕ Fin 4) : sheet F (negPts i) (-1) := by
  cases i with
  | inl i =>
    refine ⟨first,-root 3 i,root 3 i,0,1/3,3,0,1,1,-3,rfl,
      by norm_num, by norm_num [first], by norm_num [first], by norm_num,
      by norm_num [first], by norm_num, ?_⟩
    intro r u v _ h
    rw [Fpt]
    simp only [folded, if_pos h.le, low, add_zero, one_smul, neg_smul]
    rfl
  | inr i =>
    refine ⟨mid,-root 4 i,root 4 i,1/3,2/3,-3,2,1,1,4,rfl,
      by norm_num, by norm_num [mid], by norm_num [mid], by norm_num,
      by norm_num [mid], by norm_num, ?_⟩
    intro r u v h g
    rw [Fpt]
    simp only [folded, if_neg (not_le.mpr h), if_pos g.le, middle, one_smul,
      show -3 * r.val + 2 = 2 - 3 * r.val by linarith]
    rfl

private theorem positive (i : Fin 2 × Fin 4) : sheet F (rightPts i) 1 := by
  refine ⟨third,root 2 i.1,root 4 i.2,2/3,1,3,-2,2,0,4,rfl,
    by norm_num, by norm_num [third], by norm_num [third], by norm_num,
    by norm_num [third], by norm_num, ?_⟩
  intro r u v h _
  rw [Fpt]
  simp only [folded, if_neg (show ¬ r.val ≤ 1/3 by linarith), if_neg (not_le.mpr h), high,
    zero_smul, add_zero, sub_eq_add_neg]
  rfl

private theorem counted : countOne F (Fin 3 ⊕ Fin 4) (Fin 2 × Fin 4) :=
  ⟨by simp [Fintype.card_prod],negPts,rightPts,distinct,inFiber,negative,positive⟩

private theorem obstruction : ¬ matching := by
  have bound : ∀ b i : Fin 7,
      -1 ≤ coeff (b+5) i - coeff (b+4) i - coeff (b+1) i + coeff b i ∧
      coeff (b+5) i - coeff (b+4) i - coeff (b+1) i + coeff b i ≤ 1 := by decide
  have endpoints : ∀ a : Fin 7, a ≠ 0 →
      coeff (a+a) 0 - 2 * coeff a 0 + coeff 0 0 = 1 ∧
      coeff (a+a) a - 2 * coeff a a + coeff 0 a = -2 := by decide
  rintro ⟨a,b,s,k,ha,hs,h⟩
  have e := (endpoints a ha).1.symm.trans (h 0)
  have d := (endpoints a ha).2.symm.trans (h a)
  rcases hs with rfl|rfl <;> linarith [(bound b 0).1, (bound b 0).2, (bound b a).1, (bound b a).2]

end
end OMA.S_mo_193575_c2

open OMA.S_mo_193575_c2

theorem OMA.solution : type_of% @OMA.S_mo_193575_c2.main := by
  refine ⟨⟨f,F,lifting,counted⟩,obstruction,?_⟩
  intro topology torsion
  obtain ⟨e,_⟩ := topology f F _ _ lifting counted
  exact ⟨e,fun h _ => obstruction (torsion h)⟩
