import OMAStatements.S_opg_vertex_cover_integrality_gap_c2

namespace OMA.S_opg_vertex_cover_integrality_gap_c2
open Finset
variable {C X : Type} [DecidableEq C] [DecidableEq X]
  {E : C → Fin 3 ↪ X} {b : C → Bit} {D k : ℕ}


private theorem twice : ∀ x : Bit, x + x = 0 := by decide
private theorem binary : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
private theorem bitDiff : ∀ x y : Bit, x ≠ y → ∀ z, z ≠ y → z = x := by decide
private theorem bitEq : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide

private def cost (E : C → Fin 3 ↪ X) (b : C → Bit) (T : Finset C) (α : X → Bit) : Bit :=
  ∑ c ∈ T, (parity E α c + b c)

omit [DecidableEq C] [DecidableEq X] in
private theorem costAdd (E : C → Fin 3 ↪ X) (b : C → Bit)
    (T : Finset C) (α β : X → Bit) :
    cost E b T (fun x => α x + β x) = cost E b T α + cost E 0 T β := by
  unfold cost parity
  simp only [sum_add_distrib, Pi.zero_apply, add_zero]
  abel

omit [DecidableEq C] [DecidableEq X] in
private theorem costThree (E : C → Fin 3 ↪ X) (b : C → Bit)
    (T : Finset C) (α β γ : X → Bit) :
    cost E b T (fun x => α x + β x + γ x) =
      cost E b T α + cost E b T β + cost E b T γ := by
  unfold cost parity
  simp only [sum_add_distrib]
  generalize (∑ x ∈ T, b x) = t
  have : ∀ a b c t : Bit, a+b+c+t = a+t+(b+t)+(c+t) := by decide
  exact this _ _ _ _

omit [DecidableEq X] in
private theorem costDiff (E : C → Fin 3 ↪ X) (b : C → Bit)
    (T U : Finset C) (α : X → Bit) :
    cost E b ((T ∪ U) \ (T ∩ U)) α = cost E b T α + cost E b U α := by
  let f := fun c => parity E α c + b c
  have h : T ∩ U ⊆ T ∪ U := (inter_subset_left).trans subset_union_left
  have h1 := sum_sdiff (f := f) h
  have h2 := sum_union_inter (s₁ := T) (s₂ := U) (f := f)
  change (∑ c ∈ (T ∪ U) \ (T ∩ U), f c) = (∑ c ∈ T, f c) + ∑ c ∈ U, f c
  rw [← h2, ← h1, add_assoc, twice, add_zero]

private def agree (S : Finset X) (α β : X → Bit) : Prop :=
  ∀ x ∈ S, α x = β x

private def good (E : C → Fin 3 ↪ X) (b : C → Bit)
    (w : ℕ) (S : Finset X) (α : X → Bit) : Prop :=
  ∀ T : Finset C, T.card ≤ w → ∃ β, agree S α β ∧ cost E b T β = 0

omit [DecidableEq C] in
private theorem adjust (he : expands E D k) (b : C → Bit)
    (T : Finset C) (S : Finset X) (α : X → Bit)
    (ht : T.card ≤ 2 * (D*(3*k+3))) (hs : D*S.card < T.card) :
    ∃ β, agree S α β ∧ cost E b T β = 0 := by
  obtain ⟨c,hc,i,hi,hu⟩ := he T S ht hs
  let u : X → Bit := fun x => if x = E c i then 1 else 0
  have h : cost E 0 T u = 1 := by
    unfold cost
    rw [sum_eq_single_of_mem c hc]
    · simp only [Pi.zero_apply, add_zero, parity, u, EmbeddingLike.apply_eq_iff_eq]
      simp
    · intro d hd hne
      have hz (j : Fin 3) : E d j ≠ E c i := fun e => hne (hu d hd j e)
      simp [parity, u, hz]
  rcases binary (cost E b T α) with z|o
  · exact ⟨α,fun _ _ => rfl,z⟩
  · refine ⟨fun x => α x + u x,?_,?_⟩
    · intro x hx
      have hn : x ≠ E c i := fun e => hi (e ▸ hx)
      simp [u,hn]
    · rw [costAdd, h, o, twice]

omit [DecidableEq C] in
private theorem initial (he : expands E D k) (b : C → Bit) :
    good E b (D*(3*k+3)) ∅ 0 := by
  intro T ht
  by_cases h : T = ∅
  · exact ⟨0,fun _ _ => rfl,by simp [cost,h]⟩
  · exact adjust he b T _ _ (by omega) (by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr h))

omit [DecidableEq C] in
private theorem badCoordinate {w : ℕ} {S : Finset X} {α : X → Bit}
    (hg : good E b w S α) (x : X) (hx : x ∉ S) (v : Bit)
    (hbad : ¬ good E b w (insert x S) (Function.update α x v)) :
    ∃ T : Finset C, T.card ≤ w ∧ ∀ γ, agree S α γ →
      cost E b T γ = if γ x = v then 1 else 0 := by
  unfold good at hbad
  push Not at hbad
  obtain ⟨T,ht,hw⟩ := hbad
  have onVal (γ : X → Bit) (hγ : agree S α γ) (hv : γ x = v) : cost E b T γ = 1 := by
    refine (binary _).resolve_left (hw γ ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · simpa using hv.symm
    rw [Function.update_of_ne (show y ≠ x by rintro rfl; contradiction)]
    exact hγ y h
  obtain ⟨β,hβ,z⟩ := hg T ht
  have hb : β x ≠ v := by
    intro e
    have : (0:Bit) = 1 := z.symm.trans (onVal _ hβ e)
    exact zero_ne_one this
  refine ⟨T,ht,fun γ hγ => ?_⟩
  split
  · exact onVal γ hγ ‹_›
  · rename_i hv
    have h := bitDiff _ _ hb _ hv
    let δ := Function.update α x v
    have hd : agree S α δ := by
      intro y hy
      exact (Function.update_of_ne (show y ≠ x by rintro rfl; contradiction) v α).symm
    have hd' : δ x = v := Function.update_self _ _ _
    have ha : agree S α (fun y => γ y + β y + δ y) := by
      intro y hy
      dsimp only
      rw [← hγ y hy, ← hβ y hy, ← hd y hy, twice, zero_add]
    have eq := onVal _ ha (by rw [h,twice,zero_add,hd'])
    rw [costThree,z,onVal δ hd hd',add_zero] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)

private theorem grow {S : Finset X} {α : X → Bit}
    (he : expands E D k) (hg : good E b (D*(3*k+3)) S α)
    (hs : S.card ≤ 3*k+3) (x : X) :
    ∃ β, agree S α β ∧ good E b (D*(3*k+3)) (insert x S) β := by
  by_cases hx : x ∈ S
  · exact ⟨α,fun _ _ => rfl,by simpa [insert_eq_of_mem hx] using hg⟩
  by_contra! h
  have hn (v : Bit) : ¬ good E b (D*(3*k+3)) (insert x S) (Function.update α x v) := by
    apply h
    intro y hy
    exact (Function.update_of_ne (show y ≠ x by rintro rfl; contradiction) v α).symm
  obtain ⟨T,ht,h0⟩ := badCoordinate hg x hx 0 (hn 0)
  obtain ⟨U,hu,h1⟩ := badCoordinate hg x hx 1 (hn 1)
  let R := (T ∪ U) \ (T ∩ U)
  have hr : R.card ≤ 2 * (D*(3*k+3)) := by
    have hl : R.card ≤ (T ∪ U).card := card_le_card sdiff_subset
    have hl' := card_union_le T U
    omega
  have goodR : ∃ γ, agree S α γ ∧ cost E b R γ = 0 := by
    rcases lt_or_ge (D*S.card) R.card with h'|h'
    · exact adjust he b R S α hr h'
    · exact hg R (h'.trans (Nat.mul_le_mul_left D hs))
  obtain ⟨γ,ha,hw⟩ := goodR
  unfold R at hw
  rw [costDiff,h0 _ ha,h1 _ ha] at hw
  rcases binary (γ x) with h'|h' <;> simp [h'] at hw

private def vars (E : C → Fin 3 ↪ X) (c : C) : Finset X := univ.image (E c)

omit [DecidableEq C] in
private theorem varsCard (E : C → Fin 3 ↪ X) (c : C) : (vars E c).card = 3 := by
  rw [vars, card_image_of_injective _ (E c).injective, card_univ, Fintype.card_fin]

omit [DecidableEq C] in
private theorem located (E : C → Fin 3 ↪ X) (c : C) (i : Fin 3) :
    E c i ∈ vars E c := mem_image.mpr ⟨i, mem_univ _, rfl⟩

private theorem growMany {S : Finset X} {α : X → Bit}
    (he : expands E D k) (hg : good E b (D*(3*k+3)) S α)
    (R : Finset X) (hsize : S.card + R.card ≤ 3*k+3) :
    ∃ β, agree S α β ∧ good E b (D*(3*k+3)) (S ∪ R) β := by
  induction R using Finset.induction_on with
  | empty => exact ⟨α,fun _ _ => rfl,by simpa using hg⟩
  | @insert x R hx ih =>
    rw [card_insert_of_notMem hx] at hsize
    obtain ⟨β,hβ,gβ⟩ := ih (by omega)
    obtain ⟨γ,hγ,gγ⟩ := grow he gβ ((card_union_le _ _).trans (by omega)) x
    exact ⟨γ, fun y hy => (hβ y hy).trans (hγ y (mem_union_left _ hy)), by
      simpa [union_insert] using gγ⟩

omit [DecidableEq C] in
private theorem correct {S : Finset X} {α : X → Bit} {w : ℕ}
    (hg : good E b w S α) (hw : 0 < w) (c : C) (hc : vars E c ⊆ S) :
    parity E α c = b c := by
  obtain ⟨β,hβ,z⟩ := hg {c} (by rw [card_singleton]; omega)
  rw [cost, sum_singleton, bitEq] at z
  exact (sum_congr rfl fun i _ => hβ _ (hc (located _ _ i))).trans z

private def shift (E : C → Fin 3 ↪ X) (a : C → X → Bit) (v : V C) : V C :=
  (v.1, v.2.1 + a v.1 (E v.1 0), v.2.2 + a v.1 (E v.1 1))

omit [DecidableEq C] [DecidableEq X] in
private theorem twiceShift (E : C → Fin 3 ↪ X) (a : C → X → Bit) (v : V C) :
    shift E a (shift E a v) = v := by
  simp [shift,add_assoc,twice]

private def translate (E : C → Fin 3 ↪ X) (a : C → X → Bit) : V C ≃ V C :=
  ⟨shift E a, shift E a, twiceShift E a, twiceShift E a⟩

omit [DecidableEq C] [DecidableEq X] in
private theorem moved {α : X → Bit} (v : V C) (hv : parity E α v.1 = b v.1)
    (i : Fin 3) :
    label 0 (shift E (fun _ => α) v) i = label b v i + α (E v.1 i) := by
  fin_cases i
  · rfl
  · rfl
  · change (0:Bit) + (v.2.1 + α (E v.1 0)) + (v.2.2 + α (E v.1 1)) =
      b v.1 + v.2.1 + v.2.2 + α (E v.1 2)
    rw [← hv, parity, Fin.sum_univ_three]
    have h : ∀ x y a b c : Bit,
        0+(x+a)+(y+b) = a+b+c+x+y+c := by decide
    exact h _ _ _ _ _

omit [DecidableEq C] [DecidableEq X] in
private theorem adjacency {α : X → Bit} (x z : V C)
    (hx : parity E α x.1 = b x.1) (hz : parity E α z.1 = b z.1) :
    (graph E b).Adj x z ↔
      (graph E 0).Adj (shift E (fun _ => α) x) (shift E (fun _ => α) z) := by
  have h (i j : Fin 3) (e : E x.1 i = E z.1 j) :
      label b x i ≠ label b z j ↔
        label 0 (shift E (fun _ => α) x) i ≠ label 0 (shift E (fun _ => α) z) j := by
    rw [moved x hx, moved z hz, e]
    exact not_congr (add_left_inj _).symm
  constructor
  · rintro ⟨i,j,e,hij⟩
    exact ⟨i,j,e,(h _ _ e).mp hij⟩
  · rintro ⟨i,j,e,hij⟩
    exact ⟨i,j,e,(h _ _ e).mpr hij⟩

private def occupied (E : C → Fin 3 ↪ X) : Option (V C × V C) → Finset X
  | none => ∅
  | some (x,_) => vars E x.1

private def feet (E : C → Fin 3 ↪ X) (p : Board (V C) k) :=
  univ.biUnion fun i => occupied E (p i)

omit [DecidableEq C] in
private theorem boundFeet (E : C → Fin 3 ↪ X) (p : Board (V C) k) :
    (feet E p).card ≤ 3*k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i : Fin k, 3 := by
      apply sum_le_sum
      intro i _
      cases p i <;> simp [occupied,varsCard]
    _ = 3*k := by simp [Nat.mul_comm]

omit [DecidableEq C] in
private theorem tracked {p : Board (V C) k} {i x y}
    (E : C → Fin 3 ↪ X) (h : p i = some (x,y)) :
    vars E x.1 ⊆ feet E p := by
  intro v hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [h,occupied] using hv⟩

private def winning (E : C → Fin 3 ↪ X) (b : C → Bit) (D : ℕ) (p : Board (V C) k) :=
  ∃ α, good E b (D*(3*k+3)) (feet E p) α ∧
    ∀ i x y, p i = some (x,y) → y = shift E (fun _ => α) x

omit [DecidableEq C] [DecidableEq X] in
private theorem preserved {S T : Finset X} {w : ℕ} {α : X → Bit}
    (h : good E b w T α) (hs : S ⊆ T) : good E b w S α := by
  intro R hr
  obtain ⟨β,ha,hb⟩ := h R hr
  exact ⟨β,fun x hx => ha x (hs hx),hb⟩

private theorem strategy (he : expands E D k) (hd : 0 < D) (b : C → Bit) :
    game (graph E b) (graph E 0) k := by
  refine ⟨{p | winning E b D p}, ?_, ?_, ?_⟩
  · refine ⟨0,?_,?_⟩
    · apply preserved (initial he b)
      intro x hx
      simp [feet,occupied] at hx
    · simp
  · rintro p ⟨α,hg,hw⟩ i j x y z w hi hj
    rw [hw _ _ _ hi,hw _ _ _ hj]
    have h : 0 < D*(3*k+3) := Nat.mul_pos hd (by omega)
    exact ⟨(translate E (fun _ => α)).injective.eq_iff.symm,
      adjacency x z (correct hg h _ (tracked E hi)) (correct hg h _ (tracked E hj))⟩
  · rintro p ⟨α,hg,hw⟩ i
    have growRow (c : C) := growMany he hg (vars E c)
      (by rw [varsCard]; exact Nat.add_le_add_right (boundFeet E p) 3)
    choose a ha ga using growRow
    refine ⟨translate E a,fun x => ?_⟩
    let q := Function.update p i (some (x, translate E a x))
    change winning E b D q
    refine ⟨a x.1,preserved (ga x.1) ?_,?_⟩
    · intro v hv
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
      by_cases e : j = i
      · exact mem_union_right _ (by simpa [q,e,occupied] using hv)
      · apply mem_union_left
        exact mem_biUnion.mpr ⟨j,hj,by simpa [q,e] using hv⟩
    · intro j z w hj
      by_cases e : j = i
      · simp only [q,e,Function.update_self, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl,rfl⟩ := hj
        rfl
      · rw [show q j = p j from Function.update_of_ne e _ _] at hj
        have same (l : Fin 3) := ha x.1 _ (tracked E hj (located E z.1 l))
        rw [hw j z w hj]
        simp only [shift,same]

omit [DecidableEq C] [DecidableEq X] in
private theorem vertexCount [Fintype C] : Fintype.card (V C) = 4*Fintype.card C := by
  simp [V, Bit, Fintype.card_prod, ZMod.card, Nat.mul_comm]

private def pick (E : C → Fin 3 ↪ X) (α : X → Bit) (c : C) : V C :=
  (c,α (E c 0), α (E c 1))

omit [DecidableEq C] [DecidableEq X] in
private theorem pickLabel {α : X → Bit} {c : C} (h : parity E α c = b c) (i : Fin 3) :
    label b (pick E α c) i = α (E c i) := by
  fin_cases i
  · rfl
  · rfl
  · change b c + α (E c 0) + α (E c 1) = α (E c 2)
    rw [← h,parity,Fin.sum_univ_three]
    exact (show ∀ x y z : Bit, x+y+z+x+y = z by decide) _ _ _

omit [DecidableEq X] in
private theorem upper [Fintype C] (E : C → Fin 3 ↪ X) (b : C → Bit) (α : X → Bit) :
    ∃ S, covers (graph E b) S ∧ S.card = 4*Fintype.card C - (satisfied E b α).card := by
  refine ⟨((satisfied E b α).image (pick E α))ᶜ,?_,?_⟩
  · intro x y h
    by_contra! hn
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (notMem_compl.mp hn.1)
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (notMem_compl.mp hn.2)
    obtain ⟨i,j,e,ne⟩ := h
    exact ne ((pickLabel (mem_filter.mp hc).2 i).trans
      ((congrArg α e).trans (pickLabel (mem_filter.mp hd).2 j).symm))
  · rw [card_compl, vertexCount, card_image_of_injective]
    exact fun i j e => congrArg Prod.fst e

omit [DecidableEq X] in
private theorem lower [Fintype C] {S : Finset (V C)} (h : covers (graph E b) S) :
    ∃ α, 4*Fintype.card C - (satisfied E b α).card ≤ S.card := by
  classical
  let α := fun x : X =>
    if ∃ y ∈ Sᶜ, ∃ i, E y.1 i = x ∧ label b y i = 1 then (1:Bit) else 0
  have known (v : V C) (hv : v ∈ Sᶜ) (i : Fin 3) : α (E v.1 i) = label b v i := by
    unfold α
    split
    · rename_i e
      obtain ⟨w,hw,j,hj,hl⟩ := e
      by_contra hn
      have edge : (graph E b).Adj w v := ⟨j,i,hj,by rw [hl]; exact hn⟩
      exact (h w v edge).elim (mem_compl.mp hw) (mem_compl.mp hv)
    · rename_i e
      exact ((binary _).resolve_right (fun h' => e ⟨v,hv,i,rfl,h'⟩)).symm
  have sat : Set.MapsTo Prod.fst (↑(Sᶜ) : Set (V C)) (↑(satisfied E b α) : Set C) := by
    intro v hv
    change v ∈ Sᶜ at hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [parity,Fin.sum_univ_three,known v hv,known v hv,known v hv]
    change v.2.1 + v.2.2 + (b v.1 + v.2.1 + v.2.2) = b v.1
    exact (show ∀ x y z : Bit, x+y+(z+x+y) = z by decide) _ _ _
  have eq (v : V C) (hv : v ∈ Sᶜ) : v = pick E α v.1 :=
    Prod.ext rfl (Prod.ext (known v hv 0).symm (known v hv 1).symm)
  have hc : (Sᶜ).card ≤ (satisfied E b α).card := by
    apply card_le_card_of_injOn Prod.fst sat
    intro v hv w hw e
    exact (eq v hv).trans ((congrArg (pick E α) e).trans (eq w hw).symm)
  rw [card_compl,vertexCount] at hc
  exact ⟨α,by omega⟩

omit [DecidableEq X] in
private theorem optimal [Fintype C] {α : X → Bit}
    (hα : ∀ β, (satisfied E b β).card ≤ (satisfied E b α).card) :
    minimum (graph E b) (4*Fintype.card C - (satisfied E b α).card) := by
  refine ⟨upper E b α,fun S hs => ?_⟩
  obtain ⟨β,h⟩ := lower hs
  exact (Nat.sub_le_sub_left (hα β) _).trans h

omit [DecidableEq X] in
private theorem homogeneous [Fintype C] (E : C → Fin 3 ↪ X) :
    minimum (graph E 0) (3 * Fintype.card C) := by
  have a : (satisfied E 0 0).card = Fintype.card C := by
    simp [satisfied,parity]
  have h := optimal (E := E) (b := 0) (α := 0) (fun β => by rw [a]; exact card_le_univ _)
  rwa [a,show 4*Fintype.card C - Fintype.card C = 3*Fintype.card C by omega] at h

private theorem ratio (m M a q : ℕ) (h : 2*q*M ≤ (q+a)*m) :
    (7*q-a)*(3*m) ≤ 6*q*(4*m-M) := by
  rw [Nat.sub_mul,Nat.mul_sub, Nat.sub_le_iff_le_add]
  have h1 : 7*q*(3*m) + 6*q*M ≤ 6*q*(4*m) + a*(3*m) := by linarith
  have h2 : 6*q*(4*m) ≤ 6*q*(4*m) - 6*q*M + 6*q*M := by omega
  omega


/- A finite weighted first moment selects the inhomogeneous right side. -/
private def weight [Fintype C] (u v : ℕ) (E : C → Fin 3 ↪ X)
    (b : C → Bit) (α : X → Bit) : ℕ :=
  ∏ c, if parity E α c = b c then u else v

omit [DecidableEq C] [DecidableEq X] in
private theorem weightFormula [Fintype C] (u v : ℕ) (E : C → Fin 3 ↪ X)
    (b : C → Bit) (α : X → Bit) :
    weight u v E b α =
      u^(satisfied E b α).card * v^(Fintype.card C - (satisfied E b α).card) := by
  have hc := card_filter_add_card_filter_not (s := univ) (fun c => parity E α c = b c)
  rw [card_univ] at hc
  unfold weight satisfied
  rw [prod_ite (fun _ => u) (fun _ => v),prod_const,prod_const]
  congr 2
  omega

omit [DecidableEq X] in
private theorem weightSum [Fintype C] (u v : ℕ) (E : C → Fin 3 ↪ X) (α : X → Bit) :
    (∑ b, weight u v E b α) = (u+v)^(Fintype.card C) := by
  have bit (x : Bit) : (∑ y : Bit, if x = y then u else v) = u+v := by
    rw [show (univ : Finset Bit) = {0,1} by decide, sum_insert (by simp), sum_singleton]
    rcases binary x with h|h <;> simp [h, Nat.add_comm]
  unfold weight
  rw [← Fintype.prod_sum (fun c (y : Bit) => if parity E α c = y then u else v)]
  simp_rw [bit, prod_const, card_univ]

private theorem increasing {u v t j m : ℕ} (hl : v ≤ u) (ht : t ≤ j) (hj : j ≤ m) :
    u^t * v^(m-t) ≤ u^j * v^(m-j) := by
  calc
    _ = u^t * (v^(j-t) * v^(m-j)) := by rw [← pow_add, show (j-t)+(m-j) = m-t by omega]
    _ ≤ u^t * (u^(j-t) * v^(m-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]

private theorem selectSide [Fintype C] [Fintype X] (E : C → Fin 3 ↪ X)
    (u v t : ℕ) (hl : v ≤ u)
    (h : 2^Fintype.card X * (u+v)^Fintype.card C <
      2^Fintype.card C * (u^t * v^(Fintype.card C - t))) :
    ∃ b, ∀ α, (satisfied E b α).card < t := by
  by_contra! hn
  have hbound (b : C → Bit) :
      u^t * v^(Fintype.card C - t) ≤ ∑ α, weight u v E b α := by
    obtain ⟨α,hα⟩ := hn b
    apply le_trans _ (single_le_sum (f := weight u v E b) (fun _ _ => Nat.zero_le _) (mem_univ α))
    rw [weightFormula]
    exact increasing hl hα (card_le_univ _)
  have z := sum_le_sum (s := univ) (fun b _ => hbound b)
  rw [sum_comm] at z
  simp only [weightSum, sum_const, card_univ, Fintype.card_fun, Bit, ZMod.card,
    smul_eq_mul] at z
  exact h.not_ge z

private theorem under (a b n : ℕ) (he : a = b + 1) :
    a^n * a ≤ b^n * a + n * a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have hb := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (show b ≤ a by omega) n)
    rw [pow_succ,pow_succ]
    have e : b^n*a*a = b^n*b*a + b^n*a := by
      nth_rw 1 [show b^n*a = b^n*b+b^n by rw [he, Nat.mul_add, mul_one]]
      ring
    nlinarith only [h,hb,e]

private theorem over (a n : ℕ) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have h' := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ a) n)
    rw [pow_succ,pow_succ]
    nlinarith only [h,h']

private theorem boost (L B F : ℕ) (hl : 0 < L) (h : (L+1)*F < L*B) :
    2 * F^L < B^L := by
  have e : 2 * L^L ≤ (L+1)^L := by
    apply (Nat.mul_le_mul_left_iff (show 0 < L from hl)).mp
    convert over L L using 1
    ring
  have p := Nat.pow_lt_pow_left h hl.ne'
  rw [mul_pow, mul_pow] at p
  apply Nat.lt_of_mul_lt_mul_right (a := L^L)
  calc
    _ = 2 * L^L * F^L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ e
    _ < L^L * B^L := p
    _ = _ := by ring

private theorem block (r : ℕ) :
    2 * ((2*(r+1))^2)^((r+1)*(4*(r+1))) <
      ((2*r+3)^((r+1)+1) * (2*r+1)^r)^(4*(r+1)) := by
  let q := r+1
  let U := 2*r+3
  let V := 2*r+1
  let A := (2*q)^2
  let L := 4*q
  let B := U^(q+1)*V^r
  have eq : A = U*V+1 := by unfold A U V q; ring
  have eqB : B*V = U*(U*V)^q := by
    unfold B
    rw [pow_succ U q, mul_pow]
    unfold q
    rw [pow_succ V r]
    ring
  have hA : 0 < A := by unfold A q; positivity
  have hL : 0 < L := by unfold L q; positivity
  have margin : (L+1)*V*A + L*U*q < L*U*A := by
    have h : 0 < 16*(r+1)^3 := by positivity
    unfold L A U V q
    nlinarith only [h]
  have hm := Nat.mul_lt_mul_of_pos_right margin (Nat.pow_pos (n := q) hA)
  have h := Nat.mul_le_mul_left (L*U) (under A (U*V) q eq)
  have ratio : (L+1)*A^q < L*B := by
    apply Nat.lt_of_mul_lt_mul_right (a := V*A)
    rw [show L*B*(V*A) = L*(B*V)*A by ring,eqB]
    nlinarith only [hm,h]
  rw [pow_mul ((2*(r+1))^2) (r+1)]
  exact boost L B _ hL ratio

private theorem density (r n m : ℕ) (hn : 0 < n) (hm : m = 8*(r+1)^2*n) :
    let t := (r+2)*(4*(r+1))*n
    2^n * ((2*r+3)+(2*r+1))^m <
      2^m * ((2*r+3)^t * (2*r+1)^(m-t)) := by
  intro t
  let q := r+1
  let L := 4*q
  have ht : t + r*L*n = m := by unfold t L q; rw [hm]; ring
  have hb := Nat.pow_lt_pow_left (block r) hn.ne'
  have he : m = 2*(q*L)*n := by rw [hm]; unfold L q; ring
  rw [show m-t = r*L*n by omega, show t = (q+1)*L*n by rfl,
    show (2*r+3)+(2*r+1)=2*(2*q) by unfold q; ring, mul_pow]
  rw [show 2^n*(2^m*(2*q)^m) = 2^m*(2^n*(2*q)^m) by ring]
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 2^m)).mpr
  rw [he, pow_mul _ _ n, pow_mul _ _ n, pow_mul _ _ n]
  rw [pow_mul (2*q) 2, pow_mul (2*r+3) (q+1), pow_mul (2*r+1) r,
    ← mul_pow, ← mul_pow, ← mul_pow]
  simpa only [pow_one] using hb

section Extra
variable {Y : Type}

private def pad (G : SimpleGraph Y) (t : ℕ) : SimpleGraph (Y ⊕ Fin t) where
  Adj x y := match x,y with
    | .inl a, .inl b => G.Adj a b
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h; exact SimpleGraph.Adj.symm h; all_goals exact False.elim h⟩
  loopless := ⟨by rintro (x|x) h; exact G.loopless.irrefl x h; exact h⟩

private theorem padMin {G : SimpleGraph Y} {m : ℕ} (t : ℕ) (h : minimum G m) :
    minimum (pad G t) m := by
  obtain ⟨⟨S,hs,he⟩,hl⟩ := h
  refine ⟨⟨S.disjSum ∅,?_,by simp [he]⟩,?_⟩
  · rintro (x|x) (y|y) hxy
    · simpa using hs x y hxy
    all_goals exact False.elim hxy
  · intro T hT
    apply le_trans _ card_toLeft_le
    apply hl
    intro x y hxy
    simpa only [mem_toLeft] using hT (.inl x) (.inl y) hxy

private def maps {t : ℕ} (q : Board Y k) (p : Board (Y ⊕ Fin t) k) : Prop :=
  ∀ i x y, p i = some (x,y) →
    match x,y with
    | .inl a,.inl b => q i = some (a,b)
    | .inr a,.inr b => a = b
    | _,_ => False

private theorem padGame {G H : SimpleGraph Y} (t : ℕ) (v : Y) (h : game G H k) :
    game (pad G t) (pad H t) k := by
  obtain ⟨W,h0,iso,extend⟩ := h
  refine ⟨{p | ∃ q ∈ W, maps q p},⟨_,h0,by simp [maps]⟩,?_,?_⟩
  · rintro p ⟨q,hq,h⟩ i j x y z w hx hz
    have hi := h i x y hx
    have hj := h j z w hz
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp only [pad, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, iff_self, and_true
        ] at hi hj ⊢ <;> try contradiction
    · exact iso q hq _ _ _ _ _ _ hi hj
    · rw [hi,hj]
  · rintro p ⟨q,hq,h⟩ i
    obtain ⟨f,hf⟩ := extend q hq i
    refine ⟨f.sumCongr (Equiv.refl _),fun x => ?_⟩
    let a := Sum.elim id (fun _ => v) x
    refine ⟨_,hf a,?_⟩
    intro j z w he
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      cases x <;> simp [a]
    · rw [Function.update_of_ne hj] at he
      have ha := h j z w he
      cases z <;> cases w <;> simp only [Function.update_of_ne hj] at * <;> exact ha

end Extra

private theorem finiteResult : finiteBound := by
  classical
  intro C X _ _ _ E b D k hd he
  have h : (univ : Finset (X → Bit)).Nonempty := ⟨0,mem_univ _⟩
  obtain ⟨α,_,hα⟩ := exists_max_image _ (fun α => (satisfied E b α).card) h
  have hm (β : X → Bit) := hα β (mem_univ _)
  have hs := card_le_univ (satisfied E b α)
  have hp : 0 < Fintype.card C := Fintype.card_pos
  exact ⟨vertexCount,strategy he hd b,_,⟨α,rfl⟩,hm,optimal hm,homogeneous E,
    by omega, by omega,ratio _ _⟩

private theorem instanceGap (r n k D : ℕ) (hn : 0 < n) (hd : 0 < D)
    (E : Fin (8*(r+1)^2*n) → Fin 3 ↪ Fin n) (he : expands E D k) :
    ∃ (G H : SimpleGraph (V (Fin (8*(r+1)^2*n)))) (g h : ℕ),
      game G H k ∧ minimum G g ∧ minimum H h ∧ 0 < h ∧ h ≤ g ∧
      (7*(r+1)-1)*h ≤ 6*(r+1)*g := by
  let m := 8*(r+1)^2*n
  have hm : 0 < m := by unfold m; positivity
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let t := (r+2)*(4*(r+1))*n
  obtain ⟨b,hb⟩ := selectSide E (2*r+3) (2*r+1) t (by omega)
    (by rw [Fintype.card_fin,Fintype.card_fin]; exact density r n m hn rfl)
  obtain ⟨_,hg,M,⟨α,ha⟩,_,hp,hz,hpos,hle,hr⟩ := finiteResult (Fin m) (Fin n) E b D k hd he
  have hlt : M < t := ha ▸ hb α
  have hs : 2*(r+1)*M ≤ (r+1+1)*Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    calc
      _ ≤ 2*(r+1)*t := Nat.mul_le_mul_left _ hlt.le
      _ = _ := by unfold t m; ring
  exact ⟨_,_,_,_,hg,hp,hz,hpos,hle,hr 1 (r+1) hs⟩

private theorem asymptotic (q : ℕ) (hq : 0 < q) (expansion : family q) : gap q := by
  obtain ⟨D,L,N,hd,hl,expander⟩ := expansion
  cases q with
  | zero => contradiction
  | succ r =>
    let R := 32*(r+1)^2
    have hp : 0 < R := by unfold R; positivity
    refine ⟨R*L,(N+1)*R,Nat.mul_pos hp hl,?_⟩
    intro size hs
    let n := size / R
    let m := 8*(r+1)^2*n
    have hn : N+1 ≤ n := (Nat.le_div_iff_mul_le hp).mpr hs
    have hmp : 0 < m := by
      have hh : 0 < n := by omega
      unfold m
      positivity
    obtain ⟨E,he⟩ := expander n (by omega)
    obtain ⟨G,H,g,h,hg,hG,hH,hpos,hle,hr⟩ := instanceGap r n (n/L) D (by omega) hd E he
    let t := size % R
    refine ⟨?_,pad G t,pad H t,g,h,?_,padMin _ hG,padMin _ hH,hpos,hle,hr⟩
    · change Fintype.card (V (Fin m) ⊕ Fin t) = size
      rw [Fintype.card_sum,vertexCount,Fintype.card_fin,Fintype.card_fin,add_comm]
      rw [show 4*m = R*(size/R) by unfold m n R; ring]
      exact Nat.mod_add_div size R
    · rw [← Nat.div_div_eq_div_mul]
      exact padGame t (⟨0,hmp⟩,0,0) hg

end OMA.S_opg_vertex_cover_integrality_gap_c2

open OMA.S_opg_vertex_cover_integrality_gap_c2

theorem OMA.solution : type_of% @OMA.S_opg_vertex_cover_integrality_gap_c2.main := by
  exact ⟨finiteResult,asymptotic⟩
