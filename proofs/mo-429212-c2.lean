import OMAStatements.S_mo_429212_c2
namespace Transport
open unitInterval Metric Set OMA.S_mo_429212_c2
noncomputable section
variable {B F : Type} [MetricSpace B] [NormedAddCommGroup F]

lemma potential (g : C(B,F)) : Functorial (potentialLift g) := by
  have f (p : C(I,B)) (z : F) (t : I) :
      potentialLift g (p,z) t = (p t,z + (g (p t) - g (p 0))) := rfl
  refine ⟨fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro p z
    simp [f]
  · intro p z t
    simp [f]
  · intro p z u _ t
    simp only [f,ContinuousMap.comp_apply]
    apply Prod.ext
    · rfl
    · dsimp
      abel
  · intro x y w p q z
    simp only [f]
    change ((p.trans q) 1,z+(g ((p.trans q) 1) - g ((p.trans q) 0))) =
      (q 1,z+(g (p 1)-g (p 0))+(g (q 1)-g (q 0)))
    rw [Path.target,Path.source,Path.target,Path.source,Path.target,Path.source]
    congr 1
    abel

def shift (L : Lift B F) (p : C(I,B)) (t : I) : F := (L (p,0) t).2
def cost (L : Lift B F) {x y : B} (p : Path x y) := shift L p.toContinuousMap 1

variable {L : Lift B F}

lemma along (h : Functorial L) {x y z : B} (p : Path x y) (q : Path y z) :
    cost L (p.trans q) = cost L p + cost L q := by
  unfold cost shift
  rw [h.glue, h.equiv q.toContinuousMap]

lemma constant (h : Functorial L) (x : B) :
    shift L (ContinuousMap.const I x) 1 = 0 := by
  have hu := h.restart (ContinuousMap.const I x) 0 (ContinuousMap.const I 0)
    monotone_const 1
  simp only [ContinuousMap.const_apply,h.start] at hu
  exact (congrArg Prod.snd hu).trans (h.start _ _)

variable [NormedSpace ℝ F]

lemma vanish (h : Functorial L) (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
      ∀ y : B, ∀ p : Path y y, range p ⊆ U → cost L p = 0 := by
  have cont : Continuous (fun p : C(I,B) => shift L p 1) := by
    unfold shift
    fun_prop
  obtain ⟨r,hr,hr'⟩ := Metric.continuous_iff.mp cont (ContinuousMap.const I x)
    1 zero_lt_one
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
  intro y p hp
  have bound (q : Path y y) (hq : range q ⊆ ball x r) : ‖cost L q‖ < 1 := by
    have hd := hr' q.toContinuousMap ((ContinuousMap.dist_lt_iff hr).mpr
      (fun t => hq ⟨t,rfl⟩))
    rw [constant h,dist_zero_right] at hd
    exact hd
  have reps (n : ℕ) : ∃ q : Path y y, range q ⊆ ball x r ∧
      cost L q = n • cost L p := by
    induction n with
    | zero =>
      refine ⟨Path.refl y,?_,?_⟩
      · rintro _ ⟨t,rfl⟩
        exact hp p.source_mem_range
      · rw [zero_smul]
        exact constant h y
    | succ n ih =>
      obtain ⟨q,hq,e⟩ := ih
      refine ⟨q.trans p,?_,?_⟩
      · rw [Path.trans_range]
        exact union_subset hq hp
      · rw [along h,e,add_smul,one_smul]
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  obtain ⟨n,hn⟩ := exists_nat_gt (1/‖cost L p‖)
  obtain ⟨q,hq,e⟩ := reps n
  have b := bound q hq
  rw [e,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n)] at b
  exact (not_lt.mpr ((div_lt_iff₀ pos).mp hn).le) b

def clip (a b : I) : C(I,I) := ⟨fun t => max a (min t b),by fun_prop⟩

lemma clip₀ (a b : I) : clip a b 0 = a := by
  exact max_eq_left ((min_le_left _ _).trans (show (0:I) ≤ a from bot_le))

lemma clip₁ {a b : I} (h : a ≤ b) : clip a b 1 = b := by
  change max a (min (1:I) b) = b
  rw [min_eq_right (show b ≤ (1:I) from le_top),max_eq_right h]

def edge (p : C(I,B)) {a b : I} (h : a ≤ b) : Path (p a) (p b) :=
  ⟨p.comp (clip a b),congrArg p (clip₀ _ _),congrArg p (clip₁ h)⟩

lemma edge_range (p : C(I,B)) {a b : I} (h : a ≤ b) {U : Set B}
    (hp : ∀ t ∈ Icc a b, p t ∈ U) : range (edge p h) ⊆ U := by
  rintro _ ⟨t,rfl⟩
  exact hp (clip a b t) ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩

omit [NormedSpace ℝ F] in
lemma edge_cost (h : Functorial L) (p : C(I,B)) {a b : I} (hab : a ≤ b) :
    cost L (edge p hab) = shift L p b - shift L p a := by
  have mono : Monotone (clip a b) := monotone_const.max (monotone_id.min monotone_const)
  have e := congrArg Prod.snd (h.restart p 0 _ mono 1)
  change (L (p.comp (clip a b), (L (p,0) (clip a b 0)).2) 1).2 =
      (L (p,0) (clip a b 1)).2 at e
  rw [clip₀,clip₁ hab,h.equiv (p.comp (clip a b))] at e
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)

omit [NormedSpace ℝ F] in
lemma rectangles (A D : ℕ → ℕ → F)
    (h : ∀ i j, (A (i+1) j - A i j) + (D (i+1) (j+1) - D (i+1) j) =
      (D i (j+1) - D i j) + (A (i+1) (j+1) - A i (j+1))) (n : ℕ) :
    (A n 0 - A 0 0) + (D n n - D n 0) =
    (D 0 n - D 0 0) + (A n n - A 0 n) := by
  let W := fun i j => A i j - D i j
  have step (i j : ℕ) : W (i+1) j - W i j = W (i+1) 0 - W i 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      calc
        _ = (W (i+1) j - W i j) +
          (((D i (j+1) - D i j) + (A (i+1) (j+1) - A i (j+1))) -
            ((A (i+1) j - A i j) + (D (i+1) (j+1) - D (i+1) j))) := by
              unfold W
              abel
        _ = _ := by rw [h,sub_self,add_zero]
  have line (i : ℕ) : W i n - W 0 n = W i 0 - W 0 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← sub_add_sub_cancel _ (W i n) (W 0 n),
        ← sub_add_sub_cancel (W (i+1) 0) (W i 0) (W 0 0),step,ih]
  calc
    _ = (D 0 n - D 0 0) + (A n n - A 0 n) + ((W n 0 - W 0 0) - (W n n - W 0 n)) := by
      unfold W
      abel
    _ = _ := by rw [line,sub_self,add_zero]

abbrev row (H : C(I × I,B)) (j : I) : C(I,B) := ⟨fun i => H (i,j), by fun_prop⟩
abbrev col (H : C(I × I,B)) (i : I) : C(I,B) := ⟨fun j => H (i,j), by fun_prop⟩

lemma boundary (h : Functorial L) (H : C(I × I,B)) :
    shift L (row H 0) 1 + shift L (col H 1) 1 =
    shift L (col H 0) 1 + shift L (row H 1) 1 := by
  choose U op mem van using vanish h
  have cover : univ ⊆ ⋃ x : B, H ⁻¹' U x := fun z _ => mem_iUnion.mpr ⟨H z,mem _⟩
  obtain ⟨t,t₀,mo,⟨n,hn⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (fun x => (op x).preimage H.continuous) cover
  let A := fun i j => shift L (row H (t j)) (t i)
  let D := fun i j => shift L (col H (t i)) (t j)
  have rect (i j : ℕ) : (A (i+1) j - A i j) + (D (i+1) (j+1) - D (i+1) j) =
      (D i (j+1) - D i j) + (A (i+1) (j+1) - A i (j+1)) := by
    obtain ⟨x,hx⟩ := small i j
    have hi := mo (Nat.le_succ i)
    have hj := mo (Nat.le_succ j)
    let p := edge (row H (t j)) hi
    let q := edge (col H (t (i+1))) hj
    let r := edge (col H (t i)) hj
    let s := edge (row H (t (j+1))) hi
    have hp : range p ⊆ U x := edge_range _ hi
      (fun u hu => @hx (u,t j) ⟨hu,le_rfl,hj⟩)
    have hq : range q ⊆ U x := edge_range _ hj
      (fun u hu => @hx (t (i+1),u) ⟨⟨hi,le_rfl⟩,hu⟩)
    have hr : range r ⊆ U x := edge_range _ hj
      (fun u hu => @hx (t i,u) ⟨⟨le_rfl,hi⟩,hu⟩)
    have hs : range s ⊆ U x := edge_range _ hi
      (fun u hu => @hx (u,t (j+1)) ⟨hu,hj,le_rfl⟩)
    have hpq : range (p.trans q) ⊆ U x := by erw [Path.trans_range]; exact union_subset hp hq
    have hrs : range (r.trans s) ⊆ U x := by erw [Path.trans_range]; exact union_subset hr hs
    let back := (p.trans q).symm
    have hb : range back ⊆ U x := by unfold back; erw [Path.symm_range]; exact hpq
    have e₁ := van x _ ((p.trans q).trans back) (by erw [Path.trans_range]; exact union_subset hpq hb)
    have e₂ := van x _ ((r.trans s).trans back) (by erw [Path.trans_range]; exact union_subset hrs hb)
    erw [along h] at e₁ e₂
    have e := add_right_cancel (e₁.trans e₂.symm)
    erw [along h,along h] at e
    unfold p q r s at e
    erw [edge_cost h,edge_cost h,edge_cost h,edge_cost h] at e
    exact e
  have e := rectangles A D rect n
  unfold A D at e
  simp only [t₀,hn n le_rfl,shift,h.start,sub_zero] at e
  exact e

lemma classify (b : B) (H : C(B,C(I,B))) (h₀ : ∀ x, H x 0 = b) (h₁ : ∀ x, H x 1 = x)
    (h : Functorial L) : ∃! g : C(B,F), g b = 0 ∧ L = potentialLift g := by
  let g : C(B,F) := ⟨fun x => shift L (H x) 1 - shift L (H b) 1, by unfold shift; fun_prop⟩
  have endval (p : C(I,B)) : shift L p 1 = g (p 1) - g (p 0) := by
    let K : C(I × I,B) := ⟨fun z => H (p z.1) z.2, by fun_prop⟩
    have bot : row K 0 = ContinuousMap.const I b := ContinuousMap.ext (fun t => h₀ (p t))
    have top : row K 1 = p := ContinuousMap.ext (fun t => h₁ (p t))
    have e := boundary h K
    rw [bot,top,constant h,zero_add] at e
    change shift L (H (p 1)) 1 = shift L (H (p 0)) 1 + shift L p 1 at e
    change shift L p 1 =
      (shift L (H (p 1)) 1 - shift L (H b) 1) - (shift L (H (p 0)) 1 - shift L (H b) 1)
    rw [e]
    abel
  refine ⟨g,⟨sub_self _,?_⟩,?_⟩
  · apply ContinuousMap.ext
    rintro ⟨p,z⟩
    apply ContinuousMap.ext
    intro t
    have ht : (0 : I) ≤ t := bot_le
    have d := edge_cost h p ht
    rw [show shift L p 0 = 0 from h.start p 0, sub_zero] at d
    have e := endval (edge p ht).toContinuousMap
    change cost L (edge p ht) = g ((edge p ht) 1) - g ((edge p ht) 0) at e
    rw [d,Path.target,Path.source] at e
    apply Prod.ext
    · exact h.project p z t
    · exact (h.equiv p z t).trans (congrArg (z + ·) e)
  · rintro f ⟨z,eq⟩
    apply ContinuousMap.ext
    intro x
    change f x = shift L (H x) 1 - shift L (H b) 1
    rw [eq]
    change f x = (0 + (f (H x 1) - f (H x 0))) - (0 + (f (H b 1) - f (H b 0)))
    simp [h₀,h₁,z]

end
end Transport

open OMA.S_mo_429212_c2 Transport
theorem OMA.solution : type_of% @OMA.S_mo_429212_c2.main := by
  intro X V _ _ _ b H h₀ h₁
  refine ⟨potential,fun L => ⟨classify b H h₀ h₁,?_⟩⟩
  rintro ⟨g,⟨_,rfl⟩,_⟩
  exact potential g
