import OMAStatements.S_mo_439938
import Mathlib

namespace OMA_H_O
open OMA.S_mo_439938 Function CategoryTheory

variable {W : Set ZFSet.{0}}

def ex (i : ℕ) (φ : Fm) : Fm := .neg (.all i (.neg φ))
def or' (φ ψ : Fm) : Fm := .neg (.and (.neg φ) (.neg ψ))

lemma sat_ex (i φ e) : Sat W (ex i φ) e ↔ ∃ x ∈ W, Sat W φ (update e i x) := by
  simp [ex, Sat]
lemma sat_or (φ ψ e) : Sat W (or' φ ψ) e ↔ Sat W φ e ∨ Sat W ψ e := by
  simp only [or', Sat]; tauto
lemma sat_and (φ ψ e) : Sat W (.and φ ψ) e ↔ Sat W φ e ∧ Sat W ψ e := Iff.rfl

def up (u a b : ℕ) : Fm :=
  .all 20 (or' (.and (.mem 20 u) (or' (.eq 20 a) (.eq 20 b)))
    (.and (.neg (.mem 20 u)) (.neg (or' (.eq 20 a) (.eq 20 b)))))

lemma upd {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ W) {x} (hx : x ∈ W) (i) : ∀ n, update e i x n ∈ W := by
  intro n
  rw [update_apply]
  split_ifs
  · exact hx
  · exact he n

lemma sat_up (hW : InnerModel W) (e) (he : ∀ n, e n ∈ W) (u a b : ℕ) (hu : u < 20) (ha : a < 20 ∨ 20 < a) (hb : b < 20 ∨ 20 < b) (hu' : True) :
    Sat W (up u a b) e ↔ e u = {e a, e b} := by
  have h1 : u ≠ 20 := by omega
  have h2 : a ≠ 20 := by omega
  have h3 : b ≠ 20 := by omega
  simp only [up, Sat, sat_or, update_self, update_of_ne h1, update_of_ne h2, update_of_ne h3]
  constructor
  · intro h
    ext t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht
      have := h t (hW.trans _ (he u) _ ht)
      tauto
    · intro ht
      have htW : t ∈ W := by rcases ht with rfl | rfl <;> exact he _
      have := h t htW
      tauto
  · intro h t _
    rw [h, ZFSet.mem_pair]
    tauto

lemma sat_up' (hW : InnerModel W) (e) (he : ∀ n, e n ∈ W) (u a b : ℕ) (hu : u ≠ 20) (ha : a ≠ 20) (hb : b ≠ 20) :
    Sat W (up u a b) e ↔ e u = {e a, e b} := by
  simp only [up, Sat, sat_or, update_self, update_of_ne hu, update_of_ne ha, update_of_ne hb]
  constructor
  · intro h
    ext t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht
      have := h t (hW.trans _ (he u) _ ht)
      tauto
    · intro ht
      have htW : t ∈ W := by rcases ht with rfl | rfl <;> exact he _
      have := h t htW
      tauto
  · intro h t _
    rw [h, ZFSet.mem_pair]
    tauto

lemma up_mem (hW : InnerModel W) {a b} (ha : a ∈ W) (hb : b ∈ W) : ({a, b} : ZFSet.{0}) ∈ W := by
  obtain ⟨z, hz, h⟩ := hW.cover {a, b} (by
    intro y hy
    rw [ZFSet.mem_pair] at hy
    rcases hy with rfl | rfl <;> assumption)
  obtain ⟨c, hc, h2⟩ := hW.sep (or' (.eq 0 1) (.eq 0 2)) (fun n => if n = 1 then a else b)
    (by intro n; split_ifs <;> assumption) z hz
  have : c = {a, b} := by
    ext t
    rw [h2, sat_or]
    simp only [Sat, update_apply, ZFSet.mem_pair]
    norm_num
    intro ht
    exact h (ZFSet.mem_pair.2 ht)
  exact this ▸ hc

lemma pair_eq (a b : ZFSet.{0}) : ZFSet.pair a b = {{a, a}, {a, b}} := by
  have : ({a, a} : ZFSet.{0}) = {a} := by ext t; simp
  rw [this]; rfl

lemma pair_mem (hW : InnerModel W) {a b} (ha : a ∈ W) (hb : b ∈ W) : ZFSet.pair a b ∈ W := by
  rw [pair_eq]
  exact up_mem hW (up_mem hW ha ha) (up_mem hW ha hb)

def isP (p a b : ℕ) : Fm := ex 21 (ex 22 (.and (up 21 a a) (.and (up 22 a b) (up p 21 22))))

lemma sat_isP (hW : InnerModel W) (e) (he : ∀ n, e n ∈ W) (p a b : ℕ) (hp : p < 20) (ha : a < 20) (hb : b < 20) :
    Sat W (isP p a b) e ↔ e p = ZFSet.pair (e a) (e b) := by
  have key : ∀ u ∈ W, ∀ v ∈ W, Sat W (.and (up 21 a a) (.and (up 22 a b) (up p 21 22))) (update (update e 21 u) 22 v)
      ↔ u = {e a, e a} ∧ v = {e a, e b} ∧ e p = {u, v} := by
    intro u hu v hv
    have H := upd (upd he hu 21) hv 22
    rw [sat_and, sat_and, sat_up' hW _ H _ _ _ (by omega) (by omega) (by omega),
      sat_up' hW _ H _ _ _ (by omega) (by omega) (by omega),
      sat_up' hW _ H _ _ _ (by omega) (by omega) (by omega)]
    have a1 : a ≠ 21 := by omega
    have a2 : a ≠ 22 := by omega
    have b1 : b ≠ 21 := by omega
    have b2 : b ≠ 22 := by omega
    have p1 : p ≠ 21 := by omega
    have p2 : p ≠ 22 := by omega
    simp [update_apply, a1, a2, b1, b2, p1, p2]
  rw [pair_eq, isP, sat_ex]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [sat_ex] at h
    obtain ⟨v, hv, h⟩ := h
    obtain ⟨rfl, rfl, h⟩ := (key u hu v hv).1 h
    exact h
  · intro h
    refine ⟨_, up_mem hW (he a) (he a), ?_⟩
    rw [sat_ex]
    exact ⟨_, up_mem hW (he a) (he b), (key _ (up_mem hW (he a) (he a)) _ (up_mem hW (he a) (he b))).2 ⟨rfl, rfl, h⟩⟩

def rel (a b F : ℕ) : Fm := ex 19 (.and (isP 19 a b) (.mem 19 F))

lemma sat_rel (hW : InnerModel W) (e) (he : ∀ n, e n ∈ W) (a b F : ℕ) (ha : a < 19) (hb : b < 19) (hF : F < 19) :
    Sat W (rel a b F) e ↔ ZFSet.pair (e a) (e b) ∈ e F := by
  have a1 : a ≠ 19 := by omega
  have b1 : b ≠ 19 := by omega
  have f1 : F ≠ 19 := by omega
  rw [rel, sat_ex]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [sat_and, sat_isP hW _ (upd he hx 19) _ _ _ (by omega) (by omega) (by omega)] at h
    simp only [Sat, update_self, update_of_ne a1, update_of_ne b1, update_of_ne f1] at h
    exact h.1 ▸ h.2
  · intro h
    refine ⟨_, pair_mem hW (he a) (he b), ?_⟩
    rw [sat_and, sat_isP hW _ (upd he (pair_mem hW (he a) (he b)) 19) _ _ _ (by omega) (by omega) (by omega)]
    simp only [Sat, update_self, update_of_ne a1, update_of_ne b1, update_of_ne f1]
    exact ⟨trivial, h⟩

lemma mem_gr {x y : ZFSet.{0}} (f : {a // a ∈ x} → {b // b ∈ y}) (a : {a // a ∈ x}) (b : ZFSet.{0}) :
    ZFSet.pair a.1 b ∈ graphSet f ↔ (f a).1 = b := by
  unfold graphSet
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hc
    rw [← Subtype.ext h1]; exact h2
  · rintro rfl
    exact ⟨a, rfl⟩

def env (p q r x y : ZFSet.{0}) : ℕ → ZFSet.{0} := fun n =>
  if n = 3 then p else if n = 4 then q else if n = 5 then r else if n = 7 then x else y

lemma gr_mem (hW : InnerModel W) {x y p q r : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W)
    (f : {a // a ∈ x} → {b // b ∈ y}) (φ : Fm)
    (h : ∀ z ∈ W, ∀ (a : {a // a ∈ x}) (b : {b // b ∈ y}),
      Sat W φ (update (update (update (env p q r x y) 0 z) 1 a.1) 2 b.1) ↔ f a = b) : graphSet f ∈ W := by
  have he : ∀ n, env p q r x y n ∈ W := by
    intro n; unfold env; split_ifs <;> assumption
  have hg : ∀ t, t ∈ graphSet f ↔ ∃ a, ZFSet.pair a.1 (f a).1 = t := by
    intro t; unfold graphSet; rw [ZFSet.mem_range]
  obtain ⟨z, hz, hc⟩ := hW.cover (graphSet f) (by
    intro t ht
    obtain ⟨a, rfl⟩ := (hg t).1 ht
    exact pair_mem hW (hW.trans _ hx _ a.2) (hW.trans _ hy _ (f a).2))
  obtain ⟨c, hcW, h2⟩ := hW.sep (ex 1 (ex 2 (.and (.mem 1 7) (.and (.mem 2 8) (.and (isP 0 1 2) φ))))) _ he z hz
  have : c = graphSet f := by
    ext t
    rw [h2, hg]
    constructor
    · rintro ⟨ht, h3⟩
      have htW := hW.trans _ hz _ ht
      rw [sat_ex] at h3
      obtain ⟨a, ha, h3⟩ := h3
      rw [sat_ex] at h3
      obtain ⟨b, hb, h3⟩ := h3
      rw [sat_and, sat_and, sat_and, sat_isP hW _ (upd (upd (upd he htW 0) ha 1) hb 2) _ _ _ (by omega) (by omega) (by omega)] at h3
      obtain ⟨h4, h5, h6, h7⟩ := h3
      have h4' : a ∈ x := by simpa [Sat, update_apply, env] using h4
      have h5' : b ∈ y := by simpa [Sat, update_apply, env] using h5
      have h6' : t = ZFSet.pair a b := by simpa [update_apply] using h6
      have := (h t htW ⟨a, h4'⟩ ⟨b, h5'⟩).1 h7
      exact ⟨⟨a, h4'⟩, by rw [this, h6']⟩
    · rintro ⟨a, rfl⟩
      have ha := hW.trans _ hx _ a.2
      have hb := hW.trans _ hy _ (f a).2
      have ht := pair_mem hW ha hb
      refine ⟨hc ((hg _).2 ⟨a, rfl⟩), ?_⟩
      rw [sat_ex]
      refine ⟨a.1, ha, ?_⟩
      rw [sat_ex]
      refine ⟨(f a).1, hb, ?_⟩
      rw [sat_and, sat_and, sat_and, sat_isP hW _ (upd (upd (upd he ht 0) ha 1) hb 2) _ _ _ (by omega) (by omega) (by omega)]
      refine ⟨?_, ?_, ?_, (h _ ht a (f a)).2 rfl⟩
      · simpa [Sat, update_apply, env] using a.2
      · simpa [Sat, update_apply, env] using (f a).2
      · simp [update_apply]
  exact this ▸ hcW

/-- graph from two relations: f a = b iff exists c with R, S. -/
lemma gr_two (hW : InnerModel W) {x y p q : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (hp : p ∈ W) (hq : q ∈ W)
    (f : {a // a ∈ x} → {b // b ∈ y}) (i j k l : ℕ) (hi : i = 1 ∨ i = 2 ∨ i = 6) (hj : j = 1 ∨ j = 2 ∨ j = 6)
    (hk : k = 1 ∨ k = 2 ∨ k = 6) (hl : l = 1 ∨ l = 2 ∨ l = 6)
    (h : ∀ (a : {a // a ∈ x}) (b : {b // b ∈ y}), (∃ c ∈ W,
      ZFSet.pair (if i = 1 then a.1 else if i = 2 then b.1 else c) (if j = 1 then a.1 else if j = 2 then b.1 else c) ∈ p ∧
      ZFSet.pair (if k = 1 then a.1 else if k = 2 then b.1 else c) (if l = 1 then a.1 else if l = 2 then b.1 else c) ∈ q)
      ↔ f a = b) : graphSet f ∈ W := by
  refine gr_mem hW hx hy hp hq hq f (ex 6 (.and (rel i j 3) (rel k l 4))) ?_
  intro z hz a b
  have he : ∀ n, env p q q x y n ∈ W := by
    intro n; unfold env; split_ifs <;> assumption
  rw [← h, sat_ex]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have H := upd (upd (upd (upd he hz 0) (hW.trans _ hx _ a.2) 1) (hW.trans _ hy _ b.2) 2) hc 6
  rw [sat_and, sat_rel hW _ H _ _ _ (by omega) (by omega) (by omega), sat_rel hW _ H _ _ _ (by omega) (by omega) (by omega)]
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl <;> simp [update_apply, env]

lemma cat (hW : InnerModel W) : CatModel W := by
  refine { hW with id_mem := ?_, comp_mem := ?_ }
  · intro x hx
    refine gr_mem hW hx hx hx hx hx id (.eq 1 2) ?_
    intro z _ a b
    refine Iff.trans ?_ Subtype.ext_iff.symm
    simp [Sat, update_apply]
  · intro x hx y hy z hz f g hf hg
    refine gr_two hW hx hz hf hg _ 1 6 6 2 (by simp) (by simp) (by simp) (by simp) ?_
    intro a b
    norm_num
    constructor
    · rintro ⟨c, _, h1, h2⟩
      have h3 := (mem_gr f a c).1 h1
      subst h3
      exact Subtype.ext ((mem_gr g (f a) _).1 h2)
    · rintro rfl
      exact ⟨(f a).1, hW.trans _ hy _ (f a).2, (mem_gr f a _).2 rfl, (mem_gr g (f a) _).2 rfl⟩

lemma const_mem (hW : InnerModel W) {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (c : {b // b ∈ y}) :
    graphSet (fun _ : {a // a ∈ x} => c) ∈ W := by
  have hc := hW.trans _ hy _ c.2
  refine gr_mem hW hx hy hc hc hc _ (.eq 3 2) ?_
  intro z _ a b
  refine Iff.trans ?_ Subtype.ext_iff.symm
  simp [Sat, update_apply, env]

open Classical in
lemma mod_mem (hW : InnerModel W) {x : ZFSet.{0}} (hx : x ∈ W) (u c : {b // b ∈ x}) :
    graphSet (fun a : {a // a ∈ x} => if a = u then c else a) ∈ W := by
  have hc := hW.trans _ hx _ c.2
  have hu := hW.trans _ hx _ u.2
  refine gr_mem hW hx hx hu hc hc _ (or' (.and (.eq 1 3) (.eq 4 2)) (.and (.neg (.eq 1 3)) (.eq 1 2))) ?_
  intro z _ a b
  rw [sat_or]
  by_cases h : a = u
  · subst h; refine Iff.trans ?_ Subtype.ext_iff.symm; simp [Sat, update_apply, env]
  · have h' : a.1 ≠ u.1 := fun h2 => h (Subtype.ext h2)
    refine Iff.trans ?_ Subtype.ext_iff.symm
    simp [Sat, update_apply, env, h', h]

lemma full_sub (M : {W : Set ZFSet.{0} // CatModel W}) (H : (incl M).Full) :
    ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := by
  classical
  intro x hx y hy
  have hW := M.2.toInnerModel
  by_cases hne : ∃ c, c ∈ y
  · obtain ⟨c, hc⟩ := hne
    let X : SetsOf M := ⟨x, hx⟩
    let f : {a // a ∈ x} → {a // a ∈ x} := fun a => if a.1 ∈ y then a else ⟨c, hy hc⟩
    obtain ⟨g, hg⟩ := H.map_surjective (X := X) (Y := X) f
    have hf : graphSet f ∈ M.1 := by rw [← hg]; exact g.2
    obtain ⟨b, hb, h⟩ := hW.sep (rel 0 0 1) (fun _ => graphSet f) (fun _ => hf) x hx
    have : b = y := by
      ext t
      rw [h]
      constructor
      · rintro ⟨ht, h1⟩
        rw [sat_rel hW _ (upd (fun _ => hf) (hW.trans _ hx _ ht) 0) _ _ _ (by omega) (by omega) (by omega)] at h1
        simp only [update_self, update_of_ne (one_ne_zero)] at h1
        have h2 := (mem_gr f ⟨t, ht⟩ t).1 h1
        by_contra h3
        simp only [f, if_neg h3] at h2
        exact h3 (h2 ▸ hc)
      · intro ht
        refine ⟨hy ht, ?_⟩
        rw [sat_rel hW _ (upd (fun _ => hf) (hW.trans _ hx _ (hy ht)) 0) _ _ _ (by omega) (by omega) (by omega)]
        simp only [update_self, update_of_ne (one_ne_zero)]
        exact (mem_gr f ⟨t, hy ht⟩ t).2 (by simp [f, ht])
    exact this ▸ hb
  · obtain ⟨b, hb, h⟩ := hW.sep (.neg (.eq 0 0)) (fun _ => x) (fun _ => hx) x hx
    have : b = y := by
      ext t
      rw [h]
      simp only [Sat, not_true_eq_false, and_false, false_iff]
      exact fun ht => hne ⟨t, ht⟩
    exact this ▸ hb

lemma left_full (M : {W : Set ZFSet.{0} // CatModel W}) (H : (incl M).IsLeftAdjoint) : (incl M).Full := by
  obtain ⟨R, ⟨adj⟩⟩ := H
  have hW := M.2.toInnerModel
  refine ⟨fun {X Y} f => ?_⟩
  let Z := R.obj ((incl M).obj Y)
  let ε : {a // a ∈ Z.carrier} → {a // a ∈ Y.carrier} := adj.counit.app ((incl M).obj Y)
  let η : Y ⟶ Z := adj.unit.app Y
  have h1 : ∀ b, ε (η.1 b) = b := fun b => congrFun (adj.left_triangle_components Y) b
  have h2 : ∀ u v, ε u = ε v → u = v := by
    intro u v huv
    let g1 : Z ⟶ Z := ⟨fun _ => u, const_mem hW Z.mem Z.mem u⟩
    let g2 : Z ⟶ Z := ⟨fun _ => v, const_mem hW Z.mem Z.mem v⟩
    have : g1 = g2 := by
      apply (adj.homEquiv _ _).symm.injective
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
      funext a
      exact huv
    exact congrFun (congrArg Subtype.val this) u
  let F : X ⟶ Z := adj.homEquiv _ _ f
  have h3 : ∀ a, ε (F.1 a) = f a := by
    intro a
    have := (adj.homEquiv _ _).symm_apply_apply f
    rw [Adjunction.homEquiv_counit] at this
    exact congrFun this a
  refine ⟨⟨f, ?_⟩, rfl⟩
  refine gr_two hW X.mem Y.mem F.2 η.2 _ 1 6 2 6 (by simp) (by simp) (by simp) (by simp) ?_
  intro a b
  norm_num
  constructor
  · rintro ⟨c, _, h4, h5⟩
    have h6 := (mem_gr F.1 a c).1 h4
    have h7 := (mem_gr η.1 b c).1 h5
    have h8 : F.1 a = η.1 b := Subtype.ext (h6.trans h7.symm)
    rw [← h3, h8, h1]
  · intro h
    have h8 : F.1 a = η.1 b := h2 _ _ (by rw [h3, h1]; exact h)
    exact ⟨(F.1 a).1, hW.trans _ Z.mem _ (F.1 a).2, (mem_gr F.1 a _).2 rfl, (mem_gr η.1 b _).2 (by rw [h8])⟩

lemma right_full (M : {W : Set ZFSet.{0} // CatModel W}) (H : (incl M).IsRightAdjoint) : (incl M).Full := by
  classical
  obtain ⟨L, ⟨adj⟩⟩ := H
  have hW := M.2.toInnerModel
  refine ⟨fun {X Y} f => ?_⟩
  let Z := L.obj ((incl M).obj X)
  let η : {a // a ∈ X.carrier} → {a // a ∈ Z.carrier} := adj.unit.app ((incl M).obj X)
  let ε : Z ⟶ X := adj.counit.app X
  have h1 : ∀ b, ε.1 (η b) = b := fun b => congrFun (adj.right_triangle_components X) b
  have h2 : ∀ u, η (ε.1 u) = u := by
    intro u
    by_contra hu
    let g1 : Z ⟶ Z := 𝟙 Z
    let g2 : Z ⟶ Z := ⟨_, mod_mem hW Z.mem u (η (ε.1 u))⟩
    have : g1 = g2 := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      funext a
      change η a = if η a = u then η (ε.1 u) else η a
      split_ifs with h
      · subst h; exact (congrArg η (h1 a)).symm
      · rfl
    have h3 := congrFun (congrArg Subtype.val this) u
    change u = if u = u then η (ε.1 u) else u at h3
    rw [if_pos rfl] at h3
    exact hu h3.symm
  let F : Z ⟶ Y := (adj.homEquiv _ _).symm f
  have h3 : ∀ a, F.1 (η a) = f a := by
    intro a
    have := (adj.homEquiv _ _).apply_symm_apply f
    rw [Adjunction.homEquiv_unit] at this
    exact congrFun this a
  refine ⟨⟨f, ?_⟩, rfl⟩
  refine gr_two hW X.mem Y.mem ε.2 F.2 _ 6 1 6 2 (by simp) (by simp) (by simp) (by simp) ?_
  intro a b
  norm_num
  constructor
  · rintro ⟨c, _, h4, h5⟩
    have hc : c ∈ Z.carrier := by
      unfold graphSet at h4
      rw [ZFSet.mem_range] at h4
      obtain ⟨d, hd⟩ := h4
      rw [← (ZFSet.pair_injective hd).1]
      exact d.2
    have h6 := (mem_gr ε.1 ⟨c, hc⟩ a.1).1 h4
    have h7 := (mem_gr F.1 ⟨c, hc⟩ b.1).1 h5
    rw [← h3, ← Subtype.ext h6, h2]
    exact Subtype.ext h7
  · intro h
    exact ⟨(η a).1, hW.trans _ Z.mem _ (η a).2, (mem_gr ε.1 (η a) _).2 (by rw [h1]),
      (mem_gr F.1 (η a) _).2 (by rw [h3]; exact congrArg Subtype.val h)⟩

lemma sub_univ (M : {W : Set ZFSet.{0} // CatModel W}) (H : ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1) : M.1 = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨z, hz, h⟩ := M.2.cover x ih
    exact H z hz x h

lemma faith (M : {W : Set ZFSet.{0} // CatModel W}) : (incl M).Faithful :=
  ⟨fun {_ _} _ _ h => Subtype.ext h⟩

lemma univ_full (M : {W : Set ZFSet.{0} // CatModel W}) (H : M.1 = Set.univ) : (incl M).Full :=
  ⟨fun {_ _} f => ⟨⟨f, by rw [H]; trivial⟩, rfl⟩⟩

lemma univ_eqv (M : {W : Set ZFSet.{0} // CatModel W}) (H : M.1 = Set.univ) : (incl M).IsEquivalence := by
  haveI := faith M
  haveI := univ_full M H
  haveI : (incl M).EssSurj := ⟨fun Y => ⟨⟨Y.carrier, by rw [H]; trivial⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}

lemma tf (M : {W : Set ZFSet.{0} // CatModel W}) : [(incl M).Full, (incl M).IsLeftAdjoint, (incl M).IsRightAdjoint,
      ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1, M.1 = Set.univ].TFAE := by
  tfae_have 1 → 4 := full_sub M
  tfae_have 2 → 1 := left_full M
  tfae_have 3 → 1 := right_full M
  tfae_have 4 → 5 := sub_univ M
  tfae_have 5 → 1 := univ_full M
  tfae_have 5 → 2 := fun h => by haveI := univ_eqv M h; infer_instance
  tfae_have 5 → 3 := fun h => by haveI := univ_eqv M h; infer_instance
  tfae_finish

lemma absol (hW : InnerModel W) : ∀ φ, Bounded φ → ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ W) → (Sat W φ e ↔ Sat Set.univ φ e) := by
  intro φ
  induction φ with
  | mem i j => intros; rfl
  | eq i j => intros; rfl
  | neg φ ih => intro h e he; exact not_congr (ih h e he)
  | and φ ψ ih1 ih2 => intro h e he; exact and_congr (ih1 h.1 e he) (ih2 h.2 e he)
  | all i φ ih => intro h; exact h.elim
  | ball i j φ ih =>
    intro h e he
    constructor
    · intro H x _ hx
      have hxW := hW.trans _ (he j) _ hx
      exact (ih h _ (upd he hxW i)).1 (H x hxW hx)
    · intro H x hxW hx
      exact (ih h _ (upd he hxW i)).2 (H x trivial hx)

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_439938.main := by
  refine ⟨fun W h => cat h, fun M => ⟨faith M, tf M, ?_, absol M.2.toInnerModel⟩⟩
  rintro ⟨x, y, f, hf, hn⟩
  have h5 : M.1 ≠ Set.univ := by
    intro H
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    obtain ⟨b, hb⟩ := hn ⟨g, by rw [H]; trivial⟩
    exact hb (hg b)
  refine ⟨h5, fun h => h5 (((tf M).out 0 4).1 h), fun h => h5 (((tf M).out 1 4).1 h),
    fun h => h5 (((tf M).out 2 4).1 h), ?_⟩
  by_contra hc
  push_neg at hc
  exact h5 (((tf M).out 3 4).1 hc)
