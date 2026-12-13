import OMAStatements.S_mo_359947
import Mathlib.Topology.Order
import Mathlib.Tactic

namespace OMA.S_mo_359947

lemma w6_open_false {U : Set Prop} (hU : IsOpen U) (hF : False ∈ U) : U = Set.univ := by
  have : U ∈ nhds False := hU.mem_nhds hF
  rw [nhds_false] at this
  exact Filter.mem_top.mp this

lemma w6_prop_cases (p : Prop) : p = True ∨ p = False := by
  by_cases hp : p
  · exact Or.inl (eq_true hp)
  · exact Or.inr (eq_false hp)

lemma w6_sheaf (F : AbPresheaf Prop) (h0 : ∀ U : Set Prop, U = ∅ → ∀ s t : F.sect U, s = t) :
    IsSheaf F := by
  have rid : ∀ (W : Set Prop) (h : W ⊆ W) (s : F.sect W), F.res h s = s :=
    fun W _ s => F.res_id W s
  intro U hU ι V hV hcov
  by_cases hUe : U = ∅
  · refine ⟨fun s t _ => h0 U hUe s t, fun s _ => ⟨0, fun i => h0 (V i) ?_ _ _⟩⟩
    have hsub : V i ⊆ U := hcov ▸ Set.subset_iUnion V i
    rw [hUe] at hsub
    exact Set.subset_empty_iff.mp hsub
  · obtain ⟨i0, hi0⟩ : ∃ i0, V i0 = U := by
      have hT : True ∈ U := by
        obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hUe
        rcases w6_prop_cases p with rfl | rfl
        · exact hp
        · rw [w6_open_false hU hp]; trivial
      by_cases hFU : False ∈ U
      · have hFV : False ∈ ⋃ i, V i := hcov ▸ hFU
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hFV
        exact ⟨j, by rw [w6_open_false (hV j) hj, w6_open_false hU hFU]⟩
      · have hTV : True ∈ ⋃ i, V i := hcov ▸ hT
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hTV
        refine ⟨j, Set.Subset.antisymm (hcov ▸ Set.subset_iUnion V j) ?_⟩
        intro p hp
        rcases w6_prop_cases p with rfl | rfl
        · exact hj
        · exact absurd hp hFU
    subst hi0
    constructor
    · intro s t hst
      have := hst i0
      rwa [rid, rid] at this
    · intro s hs
      refine ⟨s i0, fun i => ?_⟩
      have hsub : V i ⊆ V i0 := hcov ▸ Set.subset_iUnion V i
      have k : V i ⊆ V i ∩ V i0 := fun x hx => ⟨hx, hsub hx⟩
      have := congrArg (F.res k) (hs i i0)
      rw [F.res_comp, F.res_comp, rid] at this
      exact this.symm

def w6LC (U : Set Prop) : AddSubgroup (U → ℤ) where
  carrier := {f | ∀ x : U, ∃ O : Set Prop, IsOpen O ∧ x.1 ∈ O ∧ ∀ y : U, y.1 ∈ O → f y = f x}
  add_mem' := by
    intro f g hf hg x
    obtain ⟨O1, hO1, hx1, h1⟩ := hf x
    obtain ⟨O2, hO2, hx2, h2⟩ := hg x
    exact ⟨O1 ∩ O2, hO1.inter hO2, ⟨hx1, hx2⟩, fun y hy => by simp [h1 y hy.1, h2 y hy.2]⟩
  zero_mem' := fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩
  neg_mem' := by
    intro f hf x
    obtain ⟨O, hO, hx, h⟩ := hf x
    exact ⟨O, hO, hx, fun y hy => by simp [h y hy]⟩

def w6GS (U : Set Prop) : AddSubgroup (U → ℤ) where
  carrier := {f | f ∈ w6LC U ∧ ∀ x : U, x.1 = False → f x = 0}
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    exact ⟨(w6LC U).add_mem hf hg, fun x hx => by simp [hf0 x hx, hg0 x hx]⟩
  zero_mem' := ⟨(w6LC U).zero_mem, fun _ _ => rfl⟩
  neg_mem' := by
    rintro f ⟨hf, hf0⟩
    exact ⟨(w6LC U).neg_mem hf, fun x hx => by simp [hf0 x hx]⟩

lemma w6LC_res {U V : Set Prop} (h : V ⊆ U) (f : U → ℤ) (hf : f ∈ w6LC U) :
    (fun y : V => f ⟨y.1, h y.2⟩) ∈ w6LC V := by
  intro x
  obtain ⟨O, hO, hx, hO'⟩ := hf ⟨x.1, h x.2⟩
  exact ⟨O, hO, hx, fun y hy => hO' ⟨y.1, h y.2⟩ hy⟩

lemma w6GS_res {U V : Set Prop} (h : V ⊆ U) (f : U → ℤ) (hf : f ∈ w6GS U) :
    (fun y : V => f ⟨y.1, h y.2⟩) ∈ w6GS V :=
  ⟨w6LC_res h f hf.1, fun x hx => hf.2 ⟨x.1, h x.2⟩ hx⟩

def w6resLC {U V : Set Prop} (h : V ⊆ U) : w6LC U →+ w6LC V where
  toFun f := ⟨fun y => f.1 ⟨y.1, h y.2⟩, w6LC_res h f.1 f.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def w6resG {U V : Set Prop} (h : V ⊆ U) : w6GS U →+ w6GS V where
  toFun f := ⟨fun y => f.1 ⟨y.1, h y.2⟩, w6GS_res h f.1 f.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def w6F : AbPresheaf Prop where
  sect U := w6LC U
  instAddCommGroup _ := inferInstance
  res h := w6resLC h
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

def w6G : AbPresheaf Prop where
  sect U := w6GS U
  instAddCommGroup _ := inferInstance
  res h := w6resG h
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

def w6emb (U : Set Prop) : w6GS U →+ w6LC U where
  toFun f := ⟨f.1, f.2.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma w6_subsheaf : IsSubsheaf w6G w6F := by
  refine ⟨w6_sheaf w6G ?_, w6_sheaf w6F ?_, w6emb, ?_, ?_⟩
  · intro U hU s t
    subst hU
    apply Subtype.ext
    funext x
    exact ((Set.mem_empty_iff_false _).mp x.2).elim
  · intro U hU s t
    subst hU
    apply Subtype.ext
    funext x
    exact ((Set.mem_empty_iff_false _).mp x.2).elim
  · intro U _ f g hfg
    have h1 := congrArg Subtype.val hfg
    exact Subtype.ext h1
  · intro U V h s
    rfl

lemma w6_F_lc : IsLocallyConstant w6F := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, ℤ, inferInstance,
    fun V _ _ => ⟨fun f => ⟨f.1, f.2⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro U V hUW hU hV hVU s y
  rfl

lemma w6_G_not_lc : ¬ IsLocallyConstant w6G := by
  intro hG
  obtain ⟨W, hW, hFW, A, inst, e, _⟩ := hG False
  have hWu : W = Set.univ := w6_open_false hW hFW
  subst hWu
  have hzero : ∀ s : w6G.sect Set.univ, s = 0 := by
    intro s
    obtain ⟨hlc, hv⟩ := s.2
    obtain ⟨O, hO, hFO, hconst⟩ := hlc ⟨False, trivial⟩
    have hOu := w6_open_false hO hFO
    apply Subtype.ext
    funext y
    have := hconst y (by rw [hOu]; trivial)
    rw [this, hv ⟨False, trivial⟩ rfl]
    rfl
  let e1 := e Set.univ (le_refl _) isOpen_univ
  have hA : ∀ a b : A, a = b := by
    intro a b
    let ca : LocConst Prop A Set.univ :=
      ⟨fun _ => a, fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
    let cb : LocConst Prop A Set.univ :=
      ⟨fun _ => b, fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩⟩
    have h1 : e1.symm ca = e1.symm cb := (hzero _).trans (hzero _).symm
    have h2 : ca = cb := e1.symm.injective h1
    exact congrArg (fun f : LocConst Prop A Set.univ => f.1 ⟨True, trivial⟩) h2
  let e2 := e {True} (Set.subset_univ _) isOpen_singleton_true
  let g1 : w6G.sect {True} :=
    ⟨fun _ => 1, ⟨fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩, fun x hx => by
      have h1 : x.1 = True := x.2
      rw [h1] at hx
      exact (cast hx trivial).elim⟩⟩
  have h3 : e2 0 = e2 g1 := Subtype.ext (funext fun _ => hA _ _)
  have h4 := congrArg (fun g : w6G.sect {True} => g.1 ⟨True, rfl⟩) (e2.injective h3)
  have h5 : (0:ℤ) = 1 := h4
  exact absurd h5 (by norm_num)

end OMA.S_mo_359947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359947.main) := by
  intro h
  exact OMA.S_mo_359947.w6_G_not_lc
    (h Prop OMA.S_mo_359947.w6G OMA.S_mo_359947.w6F OMA.S_mo_359947.w6_subsheaf
      OMA.S_mo_359947.w6_F_lc)
