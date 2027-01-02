import OMAStatements.S_opg_dings_tau_r_vs_tau_conjecture_c2
open OMA.S_opg_dings_tau_r_vs_tau_conjecture_c2 Finset
variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {r s S : ℤ} {w : V → ℤ}

private lemma pos (hr : 2 ≤ r) (hc : critical E r s S)
    (hw : cover E r w) (ht : (∑ x, w x) < r*s) (v : V) : 0 < w v := by
  by_contra hv
  have hv' : w v = 0 := by have := hw.1 v; omega
  have contract : cover (minor E ∅ {v}) r w := by
    refine ⟨hw.1,?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hu := hw.2 f (mem_filter.mp hf).1
    have eq : (∑ x ∈ f \ {v}, w x) = ∑ x ∈ f, w x := by
      apply sum_subset sdiff_subset
      intro x hx h
      have : x = v := by
        by_contra hne
        exact h (mem_sdiff.mpr ⟨hx,by simpa⟩)
      exact this ▸ hv'
    exact eq.symm ▸ hu
  obtain ⟨B,_,hb,le⟩ := hc.2.2.2.2.2.2 ∅ {v} (by simp) (by simp) w contract
  have hB : hits E B := by
    intro e he
    obtain ⟨x,hx,hxB⟩ := hb (e \ {v}) (mem_image.mpr
      ⟨e,mem_filter.mpr ⟨he,by simp⟩,rfl⟩)
    exact ⟨x,(mem_sdiff.mp hx).1,hxB⟩
  exact ht.not_ge ((mul_le_mul_of_nonneg_left (hc.2.2.1 B hB) (by omega)).trans le)

private lemma deleteBound (hc : critical E r s S) (hw : cover E r w)
    (ht : (∑ x, w x) = S) {D : Finset V} (hne : D.Nonempty) :
    ∃ B, hits E B ∧ D ⊆ B ∧ r*((B.card:ℤ) - D.card) ≤ S - ∑ x ∈ D, w x := by
  let z : V → ℤ := fun x => if x ∈ D then 0 else w x
  have hz : cover (minor E D ∅) r z := by
    refine ⟨fun x => by unfold z; split; omega; exact hw.1 x,?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    rw [sdiff_empty]
    refine (hw.2 f (mem_filter.mp hf).1).trans_eq (sum_congr rfl ?_)
    exact fun x hx => (if_neg (disjoint_left.mp (mem_filter.mp hf).2 hx)).symm
  have hcost : (∑ x, z x) = S - ∑ x ∈ D, w x := by
    rw [eq_sub_iff_add_eq, ← ht]
    have eq : (∑ x ∈ univ \ D, w x) = ∑ x, z x := by
      calc
        _ = ∑ x ∈ univ \ D, z x := sum_congr rfl fun x hx =>
          (if_neg (mem_sdiff.mp hx).2).symm
        _ = _ := by
          apply sum_subset (subset_univ _)
          intro x hx h
          have hD : x ∈ D := by
            by_contra hh
            exact h (mem_sdiff.mpr ⟨hx,hh⟩)
          exact if_pos hD
    rw [← eq, sum_sdiff (subset_univ D)]
  obtain ⟨B,hdisj,hb,le⟩ := hc.2.2.2.2.2.2 D ∅ (by simp) (by simpa) z hz
  rw [hcost] at le
  rw [union_empty] at hdisj
  refine ⟨B ∪ D,?_,subset_union_right,?_⟩
  · intro e he
    by_cases hd : Disjoint e D
    · obtain ⟨x,hx,hxB⟩ := hb (e \ ∅)
        (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hd⟩,rfl⟩)
      exact ⟨x,(mem_sdiff.mp hx).1,mem_union_left _ hxB⟩
    obtain ⟨x,hx,hxD⟩ := not_disjoint_iff.mp hd
    exact ⟨x,hx,mem_union_right _ hxD⟩
  rw [card_union_of_disjoint hdisj,Nat.cast_add,add_sub_cancel_right]
  exact le

private lemma upper (hr : 2 ≤ r) (hc : critical E r s S)
    (hw : cover E r w) (ht : (∑ x, w x) = S) (x : V) : w x ≤ r - (r*s-S) := by
  obtain ⟨B,hB,_,hle⟩ := deleteBound hc hw ht (singleton_nonempty x)
  simp only [card_singleton,Nat.cast_one,sum_singleton] at hle
  have a := mul_le_mul_of_nonneg_left (hc.2.2.1 B hB) (by omega : 0 ≤ r)
  linarith

private lemma extendSet (hr : 2 ≤ r) (hc : critical E r s S)
    (hw : cover E r w) (ht : (∑ x, w x) = S) (D : Finset V) (hn : D.Nonempty)
    (hd : r*((D.card:ℤ)-1) - (r*s - S) < ∑ x ∈ D, w x) :
    ∃ B, hits E B ∧ (B.card:ℤ) = s ∧ D ⊆ B := by
  obtain ⟨B,hB,hsub,hle⟩ := deleteBound hc hw ht hn
  refine ⟨B,hB,?_,hsub⟩
  have h := hc.2.2.1 B hB
  by_contra hne
  have a := mul_le_mul_of_nonneg_left (by omega : s+1 ≤ (B.card:ℤ)) (by omega : 0 ≤ r)
  linarith

private def en (w : V → ℤ) : ℤ := ∑ x, (w x)^2

private lemma extremal (hr : 2 ≤ r) (hc : critical E r s S) :
    ∃ w, cover E r w ∧ (∑ x, w x) = S ∧ ∀ z, cover E r z → (∑ x, z x) = S → en z ≤ en w := by
  classical
  let M : ℤ := ∑ _x : V, r^2
  have bd (z) (hz : cover E r z) (hs : (∑ x, z x) = S) : 0 ≤ M - en z := by
    apply sub_nonneg.mpr
    refine sum_le_sum fun x _ => ?_
    have a := upper hr hc hz hs x
    have b := hc.2.2.2.2.2.1
    have c := hz.1 x
    have d : z x ≤ r := by omega
    nlinarith
  let P (n : ℕ) := ∃ w, cover E r w ∧ (∑ x, w x) = S ∧ (M-en w).toNat = n
  have ex : ∃ n, P n := by
    obtain ⟨w,h,t⟩ := hc.2.2.2.1
    exact ⟨_,w,h,t,rfl⟩
  obtain ⟨w,h,t,he⟩ := Nat.find_spec ex
  refine ⟨w,h,t,?_⟩
  intro z hz hs
  have := Nat.find_min' ex (m:=(M-en z).toNat) ⟨z,hz,hs,rfl⟩
  have := bd z hz hs
  omega

private lemma detect (hc : critical E r s S) (_hw : cover E r w)
    (ht : (∑ x, w x) = S) (he : ∀ z, cover E r z → (∑ x, z x) = S → en z ≤ en w)
    (d : V → ℤ) (hb : ∀ x, |d x| ≤ w x) (hn : ∃ x, d x ≠ 0) :
    ∃ e ∈ E, (∑ x ∈ e, w x) - r < |∑ x ∈ e, d x| := by
  by_contra! bad
  have plus : cover E r (fun x => w x + d x) := by
    refine ⟨fun x => by dsimp only; have := abs_le.mp (hb x); omega,?_⟩
    intro e he
    rw [sum_add_distrib]
    have := abs_le.mp (bad e he)
    omega
  have minus : cover E r (fun x => w x - d x) := by
    refine ⟨fun x => by dsimp only; have := abs_le.mp (hb x); omega,?_⟩
    intro e he
    rw [sum_sub_distrib]
    have := abs_le.mp (bad e he)
    omega
  have p := hc.2.2.2.2.1 _ plus
  have m := hc.2.2.2.2.1 _ minus
  rw [sum_add_distrib] at p
  rw [sum_sub_distrib] at m
  have l := he _ plus (by rw [sum_add_distrib]; omega)
  have k := he _ minus (by rw [sum_sub_distrib]; omega)
  have e : en (fun x => w x + d x) + en (fun x => w x - d x) =
      2*en w + 2*en d := by
    unfold en
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  obtain ⟨v,hv⟩ := hn
  have hv' : 0 < en d :=
    (sq_pos_of_ne_zero hv).trans_le (single_le_sum (f:=fun x => (d x)^2)
      (fun _ _ => sq_nonneg _) (mem_univ v))
  omega

private def unitWt (a x : V) : ℤ := if x = a then 1 else 0

omit [Fintype V] in
private lemma unitSum (e : Finset V) (a : V) :
    (∑ i ∈ e, unitWt a i) = if a ∈ e then 1 else 0 :=
  sum_ite_eq' _ _ (fun _ => (1:ℤ))

private lemma tightRows (hr : 2 ≤ r) (hc : critical E r s S) (hw : cover E r w)
    (ht : (∑ x, w x) = S) (he : ∀ z, cover E r z → (∑ x, z x) = S → en z ≤ en w) :
    (∀ x, ∃ e ∈ E, x ∈ e ∧ (∑ i ∈ e, w i) = r) ∧
    (∀ x y, x ≠ y → ∃ e ∈ E, (∑ i ∈ e, w i) = r ∧ (x ∈ e ↔ y ∉ e)) := by
  have hp := pos hr hc hw (ht.trans_lt hc.2.2.2.2.2.1)
  constructor
  · intro x
    have h : ∀ i, |unitWt x i| ≤ w i := by
      intro i
      have := hp i
      unfold unitWt
      split <;> simp <;> omega
    obtain ⟨e,he,hu⟩ := detect hc hw ht he _ h ⟨x,by simp [unitWt]⟩
    have := hw.2 e he
    rw [unitSum] at hu
    refine ⟨e,he,?_⟩
    by_cases hx : x ∈ e
    · simp [hx] at hu
      exact ⟨hx,by omega⟩
    simp [hx] at hu
    omega
  intro x y hx
  have h : ∀ i, |unitWt x i - unitWt y i| ≤ w i := by
    intro i
    have := hp i
    unfold unitWt
    split_ifs <;> simp <;> omega
  obtain ⟨e,he,hu⟩ := detect hc hw ht he (fun i => unitWt x i - unitWt y i) h
    ⟨x,by simp [unitWt,hx]⟩
  have := hw.2 e he
  rw [sum_sub_distrib,unitSum,unitSum] at hu
  refine ⟨e,he,?_⟩
  by_cases h1 : x ∈ e <;> by_cases h2 : y ∈ e <;>
    simp [h1,h2] at hu ⊢ <;> omega

private lemma ordered (hr : 2 ≤ r) (hc : critical E r s S)
    (high : ∀ e ∈ E, r ≤ (e.card:ℤ)) (small : (Fintype.card V:ℤ) < r*s)
    (x y : V) (hne : x ≠ y) :
    ∃ e ∈ E, (e.card:ℤ) = r ∧ x ∈ e ∧ y ∉ e := by
  let z := fun i => 1 - unitWt x i + unitWt y i
  have formula (e : Finset V) :
      (∑ i ∈ e, z i) = (e.card:ℤ) - (if x ∈ e then 1 else 0) +
        (if y ∈ e then 1 else 0) := by
    unfold z
    rw [sum_add_distrib,sum_sub_distrib,unitSum,unitSum]
    simp
  have hz : (∑ i, z i) < r*s := by simpa [formula] using small
  by_contra! bad
  have hz' : cover E r z := by
    refine ⟨?_,?_⟩
    · intro i
      unfold z unitWt
      split_ifs <;> omega
    intro e he
    rw [formula]
    have := high e he
    by_cases hx : x ∈ e
    · by_cases hy : y ∈ e
      · rw [if_pos hx,if_pos hy]
        omega
      have neq : (e.card:ℤ) ≠ r := fun h => hy (bad e he h hx)
      rw [if_pos hx,if_neg hy]
      omega
    rw [if_neg hx]
    split <;> omega
  have := pos hr hc hz' hz x
  simp [z,unitWt,hne] at this

theorem OMA.solution : type_of% @OMA.S_opg_dings_tau_r_vs_tau_conjecture_c2.main := by
  intro V _ _ E r s S hr hc
  obtain ⟨w,hw,ht,he⟩ := extremal hr hc
  have gap := hc.2.2.2.2.2.1
  have tight := tightRows hr hc hw ht he
  refine ⟨fun _ => pos hr hc,fun _ hz hs =>
    ⟨upper hr hc hz hs,extendSet hr hc hz hs⟩,?_,⟨w,hw,ht,detect hc hw ht he,tight⟩,?_⟩
  · intro x
    obtain ⟨B,hB,heq,hD⟩ := extendSet hr hc hw ht {x} (singleton_nonempty x) (by
      have := hw.1 x
      simp only [card_singleton,Nat.cast_one,sum_singleton,sub_self,mul_zero]
      omega)
    exact ⟨B,hB,heq,hD (mem_singleton_self _)⟩
  intro high
  have ones : cover E r (fun _ => 1) :=
    ⟨fun _ => zero_le_one,fun e he => by simpa using high e he⟩
  have card : S = (Fintype.card V:ℤ) := by
    apply le_antisymm
    · simpa using hc.2.2.2.2.1 _ ones
    have hle : (∑ _x : V, (1:ℤ)) ≤ ∑ x, w x :=
      sum_le_sum fun x _ => by have := pos hr hc hw (ht.trans_lt gap) x; omega
    simpa [ht] using hle
  have unique (z) (hz : cover E r z) (hs : (∑ x, z x) = S) (x : V) : z x = 1 := by
    have hh := pos hr hc hz (hs.trans_lt gap)
    by_contra h
    have a : (∑ _x : V, (1:ℤ)) < ∑ x, z x :=
      sum_lt_sum (fun i _ => by have := hh i; omega)
        ⟨x,mem_univ _,by have := hh x; omega⟩
    simp [hs,card] at a
  refine ⟨card,card.symm.trans_lt gap,unique,?_,ordered hr hc high (card.symm.trans_lt gap)⟩
  have ex : Nonempty V := by
    by_contra h
    have hv : ∀ i : V, False := fun x => h ⟨x⟩
    obtain ⟨B,_,hb⟩ := hc.2.1
    have z : B = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ => hv x
    rw [z,card_empty,Nat.cast_zero] at hb
    rw [← hb,mul_zero,card] at gap
    exact (Nat.cast_nonneg _).not_gt gap
  obtain ⟨x⟩ := ex
  obtain ⟨e,he,_,hu⟩ := tight.1 x
  exact ⟨e,he,by simpa [unique w hw ht] using hu⟩
