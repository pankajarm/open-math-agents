import OMAStatements.S_mo_357250_c2
import Mathlib

/-!
Thomas, Hari Menon and Dhar use the irreducible string of the trimer
model. Max Alekseyev's answer 357262 describes the slide of three zeros.
Here we keep the cut in the original lattice, prove confluence with that
cut, then realize all the changes of cut by slides.
-/

namespace OMA.P_mo_357250_c2

open OMA.S_mo_357250_c2 Relation

variable {n : ℕ}

theorem turn_refl (x : Frame n) : Turn x x :=
  ⟨0, 0, by simp, by simp⟩

theorem turn_trans {x y z : Frame n} (h : Turn x y) (g : Turn y z) : Turn x z := by
  obtain ⟨k, q, hk, hw⟩ := h
  obtain ⟨l, r, hl, hv⟩ := g
  refine ⟨k+l, q+r, ?_, ?_⟩
  · rw [hl, hk, Nat.cast_add]
    ring
  · rw [hv, hw, List.rotate_rotate]

theorem turn_symm [NeZero n] {x y : Frame n} (h : Turn x y) : Turn y x := by
  obtain ⟨k, q, hk, hw⟩ := h
  let m := max 1 x.2.length
  let t := m * (n * (k+1))
  have ht : k ≤ t := by
    have hm : 1 ≤ m := le_max_left _ _
    have hn : 1 ≤ n := NeZero.pos n
    exact (Nat.le_succ k).trans ((Nat.le_mul_of_pos_left _ hn).trans
      (Nat.le_mul_of_pos_left _ hm))
  refine ⟨t-k, -q, ?_, ?_⟩
  · rw [hk, Nat.cast_sub ht]
    have hz : (t : ZMod n) = 0 := by simp [t]
    rw [hz]
    ring
  · rw [hw, List.rotate_rotate, Nat.add_sub_of_le ht]
    cases h : x.2 with
    | nil => simp
    | cons a l =>
      have he : t = (a :: l).length * (n * (k+1)) := by
        simp [t, m, h]
      rw [he, List.rotate_length_mul]

theorem cut_of_turn {x y z : Frame n} (h : Turn x y) (g : Cut y z) : Cut x z := by
  obtain ⟨c, hc⟩ := g
  exact ⟨c, turn_trans h hc⟩

theorem cut_length {x y : Frame n} (h : Cut x y) : x.2.length = y.2.length + 3 := by
  obtain ⟨c, k, q, _, hw⟩ := h
  simpa using (congrArg List.length hw).symm

def Fits (x : Frame n) : Prop := ∃ m : ℕ, x.2.length + 3*m = n

theorem cut_fits {x y : Frame n} (hx : Fits x) (h : Cut x y) : Fits y := by
  obtain ⟨m, hm⟩ := hx
  exact ⟨m+1, by have := cut_length h; omega⟩

theorem short_turn {x y : Frame n} (hx : Fits x) (hp : 0 < x.2.length) (h : Turn x y) :
    ∃ (k : ℕ) (q : ZMod n), k < x.2.length ∧ y.1 = x.1 + k + 3*q ∧ y.2 = x.2.rotate k := by
  obtain ⟨k, q, hi, hw⟩ := h
  obtain ⟨m, hm⟩ := hx
  have hl : (x.2.length : ZMod n) = -3 * (m : ZMod n) := by
    have he := congrArg (fun a : ℕ => (a : ZMod n)) hm
    push_cast at he
    rw [ZMod.natCast_self] at he
    linear_combination he
  refine ⟨k % x.2.length, q - (m : ZMod n) * (k / x.2.length : ℕ), Nat.mod_lt _ hp, ?_, ?_⟩
  · have he := congrArg (fun a : ℕ => (a : ZMod n)) (Nat.mod_add_div k x.2.length)
    push_cast at he
    rw [hl] at he
    rw [hi]
    linear_combination -he
  · rw [hw, List.rotate_mod]

theorem back_offset (l : List Bool) (k : ℕ) (hk : k ≤ l.length) :
    (l.rotate k).rotate (l.length-k) = l := by
  rw [List.rotate_rotate, Nat.add_sub_of_le hk, List.rotate_length]

def Meet (x y : Frame n) : Prop :=
  ∃ a b, (a = x ∨ Cut x a) ∧ (b = y ∨ Cut y b) ∧ Turn a b

theorem meet_symm [NeZero n] {x y : Frame n} (h : Meet x y) : Meet y x := by
  obtain ⟨a,b,ha,hb,ht⟩ := h
  exact ⟨b,a,hb,ha,turn_symm ht⟩

theorem meet_turn {x y : Frame n} (h : Turn x y) : Meet x y :=
  ⟨x,y,Or.inl rfl,Or.inl rfl,h⟩

theorem overlap {i j : ZMod n} {a b : Bool} {u v : List Bool} {k : ℕ} {q : ZMod n}
    (hk : k < 3) (hj : j = i + k + 3*q)
    (he : b :: b :: b :: v = (a :: a :: a :: u).rotate k) :
    Meet (i,u) (j,v) := by
  apply meet_turn
  refine ⟨k,q,hj,?_⟩
  interval_cases k
  · simp only [List.rotate_zero, List.cons.injEq] at he
    obtain ⟨_,_,_,hv⟩ := he
    simpa using hv
  · simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl,_,h⟩ := he
    cases u with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
  · simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl,h⟩ := he
    cases u with
    | nil => simpa using h
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      cases xs with
      | nil => simpa using h
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp

theorem disjoint {i j : ZMod n} {a b : Bool} {u v : List Bool} {k : ℕ} {q : ZMod n}
    (hk : 3 ≤ k) (hu : k ≤ u.length) (hj : j = i + k + 3*q)
    (he : b :: b :: b :: v = (a :: a :: a :: u).rotate k) :
    Meet (i,u) (j,v) := by
  let x := u.take (k-3)
  let y := u.drop (k-3)
  have hx : x.length = k-3 := by simp [x, Nat.min_eq_left (by omega : k-3 ≤ u.length)]
  have hy : 3 ≤ y.length := by simp [y]; omega
  have hxy : x ++ y = u := List.take_append_drop _ _
  have hrot : (a :: a :: a :: u).rotate k = y ++ a :: a :: a :: x := by
    rw [← hxy, ← List.cons_append, ← List.cons_append, ← List.cons_append]
    exact (congrArg (fun t => ((a :: a :: a :: x) ++ y).rotate t)
      (by simp [hx]; omega : k = (a :: a :: a :: x).length)).trans
      (List.rotate_append_length_eq _ _)
  rw [hrot] at he
  have hy' := congrArg (List.take 3) he
  rw [List.take_append_of_le_length hy] at hy'
  let z := y.drop 3
  have hz : y = b :: b :: b :: z := by
    rw [← List.take_append_drop 3 y, ← hy']
    rfl
  rw [hz] at he hxy
  simp only [List.cons_append, List.cons.injEq] at he
  obtain ⟨_,_,_,hv⟩ := he
  refine ⟨(i + x.length, z ++ x), (j + z.length, x ++ z), Or.inr ?_, Or.inr ?_, ?_⟩
  · refine ⟨b,x.length,0,by simp,?_⟩
    rw [← hxy, List.rotate_append_length_eq]
    rfl
  · refine ⟨a,z.length,0,by simp,?_⟩
    rw [hv, List.rotate_append_length_eq]
    rfl
  · refine ⟨z.length,q+1,?_,List.rotate_append_length_eq _ _ |>.symm⟩
    simp only [hj, hx, Nat.cast_sub hk]
    ring

theorem local_meet [NeZero n] {x y z : Frame n} (hx : Fits x) (h : Cut x y) (g : Cut x z) :
    Meet y z := by
  obtain ⟨i,u⟩ := y
  obtain ⟨j,v⟩ := z
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  have hf : Fits ((i, a :: a :: a :: u) : Frame n) := by
    obtain ⟨m,hm⟩ := hx
    obtain ⟨k,q,_,hw⟩ := ha
    exact ⟨m, by rw [hw, List.length_rotate]; exact hm⟩
  obtain ⟨k,q,hk,hj,he⟩ := short_turn hf (by simp) (turn_trans (turn_symm ha) hb)
  simp only [List.length_cons] at hk
  by_cases hs : k < 3
  · exact overlap hs hj he
  by_cases hu : k ≤ u.length
  · exact disjoint (by omega) hu hj he
  apply meet_symm
  let t := (a :: a :: a :: u).length
  have hkt : k ≤ t := by simp [t]; omega
  have ht : (t : ZMod n) = -3 * (Classical.choose hf : ℕ) := by
    have hh := Classical.choose_spec hf
    have ee := congrArg (fun m : ℕ => (m : ZMod n)) hh
    push_cast at ee
    rw [ZMod.natCast_self] at ee
    change (t : ZMod n) + 3 * (Classical.choose hf : ℕ) = 0 at ee
    linear_combination ee
  apply overlap (a := b) (b := a) (k := t-k) (q := ((Classical.choose hf : ℕ) : ZMod n) - q)
  · simp [t]; omega
  · change j = i + k + 3*q at hj
    rw [hj, Nat.cast_sub hkt, ht]
    ring
  · change b :: b :: b :: v = (a :: a :: a :: u).rotate k at he
    rw [he, back_offset _ _ hkt]

theorem core_nonempty (x : Frame n) : (core x).Nonempty := by
  induction h : x.2.length using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hf : Finished x
    · exact ⟨x,x,.refl,hf,turn_refl x⟩
    unfold Finished at hf
    push Not at hf
    obtain ⟨y,hy⟩ := hf
    obtain ⟨z,t,hpath,ht,hs⟩ := ih y.2.length (by have := cut_length hy; omega) y rfl
    exact ⟨z,t,hpath.head hy,ht,hs⟩

theorem core_turn [NeZero n] {x y : Frame n} (h : Turn x y) : core x = core y := by
  have incl : ∀ {a b : Frame n}, Turn a b → core a ⊆ core b := by
    intro a b hab z hz
    obtain ⟨t,hpath,ht,hz⟩ := hz
    rcases hpath.cases_head with rfl | ⟨s,hs,hrest⟩
    · have hf : Finished b := fun u hu => ht u (cut_of_turn hab hu)
      exact ⟨b,.refl,hf,turn_trans (turn_symm hab) hz⟩
    · exact ⟨t,hrest.head (cut_of_turn (turn_symm hab) hs),ht,hz⟩
  exact Set.Subset.antisymm (incl h) (incl (turn_symm h))

theorem core_cut [NeZero n] {x y : Frame n} (hx : Fits x) (h : Cut x y) :
    core x = core y := by
  induction m : x.2.length using Nat.strong_induction_on generalizing x y with
  | h l ih =>
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨t,hpath,ht,hz⟩ := hz
      rcases hpath.cases_head with rfl | ⟨u,hu,hrest⟩
      · exact (ht y h).elim
      have hy : y.2.length < l := by have := cut_length h; omega
      have hl : u.2.length < l := by have := cut_length hu; omega
      obtain ⟨a,b,ha,hb,hturn⟩ := local_meet hx hu h
      have ea : core u = core a := by
        rcases ha with rfl | ha
        · rfl
        · exact ih _ hl (cut_fits hx hu) ha rfl
      have eb : core y = core b := by
        rcases hb with rfl | hb
        · rfl
        · exact ih _ hy (cut_fits hx h) hb rfl
      rw [eb, ← core_turn hturn, ← ea]
      exact ⟨t,hrest,ht,hz⟩
    · rintro z ⟨t,hpath,ht,hz⟩
      exact ⟨t,hpath.head h,ht,hz⟩

theorem flip_key [NeZero n] {a b : List Bool} (ha : a.length = n) (hb : b.length = n)
    (h : Flip a b) : key n a = key n b := by
  obtain ⟨k,c,w,ha',hb'⟩ := h
  have ca : Cut ((0,a) : Frame n) (k,w) := ⟨c,k,0,by simp,ha'.symm⟩
  have cb : Cut ((0,b) : Frame n) (k,w) := ⟨!c,k,0,by simp,hb'.symm⟩
  have fa : Fits ((0,a) : Frame n) := ⟨0, by simp [ha]⟩
  have fb : Fits ((0,b) : Frame n) := ⟨0, by simp [hb]⟩
  unfold key
  rw [if_neg (fun hf => hf _ ca), if_neg (fun hf => hf _ cb), core_cut fa ca, core_cut fb cb]

theorem flip_length {a b : List Bool} (h : Flip a b) : b.length = a.length := by
  obtain ⟨k,c,w,ha,hb⟩ := h
  have ea := congrArg List.length ha
  have eb := congrArg List.length hb
  simp only [List.length_rotate,List.length_cons] at ea eb
  omega

theorem flip_symm {a b : List Bool} (h : Flip a b) : Flip b a := by
  obtain ⟨k,c,w,ha,hb⟩ := h
  exact ⟨k,!c,w,hb,by simpa using ha⟩

theorem reachable_symm {a b : List Bool} (h : ReflTransGen Flip a b) :
    ReflTransGen Flip b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (flip_symm h)

section
variable [NeZero n]

def paint (i : ZMod n) (w : List Bool) : List Bool := w.rotate (n - i.val)

theorem read_paint (i : ZMod n) {w : List Bool} (hw : w.length = n) :
    (paint i w).rotate i.val = w := by
  rw [paint, List.rotate_rotate, Nat.sub_add_cancel i.val_le, ← hw, List.rotate_length]

theorem paint_turn (i : ZMod n) (k : ℕ) {w : List Bool} (hw : w.length = n) :
    paint (i + (k : ZMod n)) (w.rotate k) = paint i w := by
  apply List.rotate_injective (i + (k : ZMod n)).val
  change (paint (i + (k : ZMod n)) (w.rotate k)).rotate (i + (k : ZMod n)).val =
    (paint i w).rotate (i + (k : ZMod n)).val
  rw [read_paint _ (by simpa using hw)]
  have hi : (i + (k : ZMod n)).val = (i.val + k) % n := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have hlen : (paint i w).length = n := by simp [paint, hw]
  have hmod : (i.val + k) % (paint i w).length = (i.val + k) % n := by rw [hlen]
  rw [hi, ← hmod, List.rotate_mod, ← List.rotate_rotate, read_paint i hw]

theorem flip_block (i : ZMod n) (p w : List Bool) (c : Bool)
    (hw : (p ++ c :: c :: c :: w).length = n) :
    Flip (paint i (p ++ c :: c :: c :: w)) (paint i (p ++ (!c) :: (!c) :: (!c) :: w)) := by
  refine ⟨i.val + p.length,c,w ++ p,?_,?_⟩
  · rw [← List.rotate_rotate, read_paint i hw, List.rotate_append_length_eq]
    rfl
  · rw [← List.rotate_rotate, read_paint i (by simpa using hw), List.rotate_append_length_eq]
    rfl

theorem slide_one (i : ZMod n) (p w : List Bool) (b : Bool)
    (hw : (p ++ false :: false :: false :: b :: w).length = n) :
    ReflTransGen Flip (paint i (p ++ false :: false :: false :: b :: w))
      (paint i (p ++ b :: false :: false :: false :: w)) := by
  cases b
  · exact .refl
  · have h : Flip (paint i (p ++ false :: false :: false :: true :: w))
        (paint i (p ++ true :: true :: true :: true :: w)) :=
      flip_block i p (true :: w) false hw
    have g : Flip (paint i (p ++ true :: true :: true :: true :: w))
        (paint i (p ++ true :: false :: false :: false :: w)) := by
      simpa using
        flip_block i (p ++ [true]) w true (by simpa using hw)
    exact (ReflTransGen.single h).tail g

def zeros (m : ℕ) := List.replicate (3*m) false

theorem zeros_succ (m : ℕ) : zeros (m+1) = false :: false :: false :: zeros m := by
  unfold zeros
  rw [show 3*(m+1) = 3*m+3 by omega]
  rfl

theorem slide_many (i : ZMod n) (m : ℕ) (b : Bool) (w : List Bool)
    (hw : (zeros m ++ b :: w).length = n) :
    ReflTransGen Flip (paint i (zeros m ++ b :: w)) (paint i (b :: (zeros m ++ w))) := by
  induction m generalizing w with
  | zero => exact .refl
  | succ m ih =>
    have h := ih (false :: false :: false :: w) (by simp [zeros] at hw ⊢; omega)
    have g := slide_one i (zeros m) w b (by simp [zeros] at hw ⊢; omega)
    have e : zeros (m+1) = zeros m ++ [false,false,false] := by
      unfold zeros
      rw [show 3*(m+1) = 3*m+3 by omega, List.replicate_add]
      rfl
    rw [e]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact g.trans h

theorem slide (i : ZMod n) (m : ℕ) (w : List Bool) (k : ℕ) (hw : w.length + 3*m = n) :
    ReflTransGen Flip (paint i (zeros m ++ w)) (paint (i+(k : ZMod n)) (zeros m ++ w.rotate k)) := by
  induction k generalizing i w with
  | zero => simp; exact .refl
  | succ k ih =>
    cases w with
    | nil =>
      have hz : 3*m = n := by simpa using hw
      simp [paint,zeros,hz]
      exact .refl
    | cons b v =>
      have h := slide_many i m b v (by simp [zeros]; simp at hw; omega)
      have g := ih (i+1) (v ++ [b]) (by simp at hw ⊢; omega)
      have he : paint (i+1) (zeros m ++ (v ++ [b])) = paint i (b :: (zeros m ++ v)) := by
        simpa using paint_turn i 1 (w := b :: (zeros m ++ v)) (by simp [zeros]; simp at hw; omega)
      rw [he] at g
      rw [List.rotate_cons_succ, Nat.cast_succ, ← add_assoc, add_right_comm i (k : ZMod n) 1]
      exact h.trans g

theorem shift_back (i : ZMod n) (m : ℕ) (w : List Bool) (hw : w.length + 3*(m+1) = n) :
    ReflTransGen Flip (paint i (zeros (m+1) ++ w)) (paint (i-3) (zeros (m+1) ++ w)) := by
  let v := zeros m ++ w
  have hv : v.length + 3 = n := by simp [v,zeros]; omega
  have h := slide i 1 v v.length (by omega)
  rw [List.rotate_length] at h
  have e : (v.length : ZMod n) = -3 := by
    have ee := congrArg (fun a : ℕ => (a : ZMod n)) hv
    push_cast at ee
    rw [ZMod.natCast_self] at ee
    linear_combination ee
  rw [e, ← sub_eq_add_neg] at h
  rw [zeros_succ]
  exact h

theorem shift (i q : ZMod n) (m : ℕ) (w : List Bool) (hw : w.length + 3*(m+1) = n) :
    ReflTransGen Flip (paint i (zeros (m+1) ++ w)) (paint (i+3*q) (zeros (m+1) ++ w)) := by
  have h : ∀ k : ℕ, ReflTransGen Flip (paint i (zeros (m+1) ++ w))
      (paint (i-3*(k : ZMod n)) (zeros (m+1) ++ w)) := by
    intro k
    induction k with
    | zero => simp; exact .refl
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← sub_sub]
      exact ih.trans (shift_back _ m w hw)
  have g := h (-q).val
  rw [ZMod.natCast_zmod_val, mul_neg, sub_neg_eq_add] at g
  exact g

def expand (x : Frame n) : List Bool :=
  paint x.1 (List.replicate (n - x.2.length) false ++ x.2)

omit [NeZero n] in
theorem expand_eq (x : Frame n) {m : ℕ} (h : x.2.length + 3*m = n) :
    expand x = paint x.1 (zeros m ++ x.2) := by
  rw [expand, zeros, show n - x.2.length = 3*m by omega]

omit [NeZero n] in
theorem expand_full {x : Frame n} (hx : x.2.length = n) :
    expand x = paint x.1 x.2 := by simp [expand,hx]

theorem expand_turn {x y : Frame n} (hx : Fits x) (hl : x.2.length < n) (h : Turn x y) :
    ReflTransGen Flip (expand x) (expand y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨k,q,hi,hw⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    have hy : y.2.length + 3*(m+1) = n := by rw [hw,List.length_rotate]; exact hm
    rw [expand_eq x hm, expand_eq y hy, hi, hw]
    exact (slide x.1 (m+1) x.2 k hm).trans
      (shift _ q m (x.2.rotate k) (by rw [List.length_rotate]; exact hm))

theorem erase_block (i : ZMod n) (m : ℕ) (c : Bool) (w : List Bool)
    (hw : w.length + 3*(m+1) = n) :
    ReflTransGen Flip (paint i (zeros m ++ c :: c :: c :: w)) (paint i (zeros (m+1) ++ w)) := by
  have e : zeros (m+1) = zeros m ++ [false,false,false] := by
    unfold zeros
    rw [show 3*(m+1) = 3*m+3 by omega, List.replicate_add]
    rfl
  rw [e, List.append_assoc]
  cases c
  · exact .refl
  · exact ReflTransGen.single (flip_block i (zeros m) w true (by simp [zeros]; omega))

theorem expand_cut {x y : Frame n} (hx : Fits x) (h : Cut x y) :
    ReflTransGen Flip (expand x) (expand y) := by
  have hl := cut_length h
  obtain ⟨m,hm⟩ := hx
  obtain ⟨c,k,q,hi,hw⟩ := h
  change y.1 = x.1 + k + 3*q at hi
  change c :: c :: c :: y.2 = x.2.rotate k at hw
  have hy : y.2.length + 3*(m+1) = n := by omega
  rw [expand_eq x hm, expand_eq y hy, hi]
  have e := erase_block (x.1+(k : ZMod n)) m c y.2 hy
  have g := shift (x.1+(k : ZMod n)) q m y.2 hy
  rw [hw] at e
  cases m with
  | zero =>
    have hf : x.2.length = n := by omega
    have p := paint_turn x.1 k hf
    simp only [zeros, mul_zero, List.replicate_zero, List.nil_append] at e ⊢
    rw [p] at e
    exact e.trans g
  | succ m => exact (slide _ _ _ k hm).trans (e.trans g)

theorem expand_path {x y : Frame n} (hx : Fits x) (h : ReflTransGen Cut x y) :
    ReflTransGen Flip (expand x) (expand y) ∧ Fits y ∧ y.2.length ≤ x.2.length := by
  induction h with
  | refl => exact ⟨.refl,hx,le_rfl⟩
  | tail _ h ih =>
    have hl := cut_length h
    obtain ⟨hp,hf,hb⟩ := ih
    exact ⟨hp.trans (expand_cut hf h),cut_fits hf h,by omega⟩

theorem expand_core {x z : Frame n} (hx : Fits x) (hf : ¬ Finished x) (hz : z ∈ core x) :
    ReflTransGen Flip (expand x) (expand z) := by
  obtain ⟨y,hpath,hy,ht⟩ := hz
  obtain ⟨hp,fit,hl⟩ := expand_path hx hpath
  have hsmall : y.2.length < n := by
    rcases hpath.cases_head with rfl | ⟨w,hw,hr⟩
    · exact (hf hy).elim
    · have he := cut_length hw
      obtain ⟨_,_,hle⟩ := expand_path (cut_fits hx hw) hr
      obtain ⟨m,hm⟩ := hx
      omega
  exact hp.trans (expand_turn fit hsmall ht)

theorem full_core {w : List Bool} (hw : w.length = n)
    (hf : ¬ Finished ((0,w) : Frame n)) {z : Frame n} (hz : z ∈ core (0,w)) :
    ReflTransGen Flip w (expand z) := by
  have hx : Fits ((0,w) : Frame n) := ⟨0,by simp [hw]⟩
  have h := expand_core hx hf hz
  rw [expand_full (x := (0,w)) hw] at h
  simpa [paint, ← hw] using h

end

end OMA.P_mo_357250_c2

open OMA.S_mo_357250_c2 OMA.P_mo_357250_c2 Relation

theorem OMA.solution : type_of% @OMA.S_mo_357250_c2.main := by
  intro n hn a b ha hb
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    clear hb
    induction h with
    | refl => rfl
    | tail hp h ih =>
      have hl : ∀ {w : List Bool}, ReflTransGen Flip a w → w.length = n := by
        intro w hw
        induction hw with
        | refl => exact ha
        | tail _ h' ih' => exact (flip_length h').trans ih'
      exact ih.trans (flip_key (hl hp) ((flip_length h).trans (hl hp)) h)
  · intro h
    unfold key at h
    split at h <;> split at h
    · cases h
      exact .refl
    · cases h
    · cases h
    · rename_i hfa hfb
      have he := Sum.inr.inj h
      obtain ⟨z,hz⟩ := core_nonempty ((0,a) : Frame n)
      exact (full_core ha hfa hz).trans (reachable_symm (full_core hb hfb (he ▸ hz)))
