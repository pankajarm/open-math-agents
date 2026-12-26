import OMAStatements.S_mo_353571
import Mathlib

namespace OMA_H_S
open OMA.S_mo_353571

def M (n i j k : ℕ) : Grid n := fun a b =>
  ((min a.val (min b.val (k + (a.val - i) + (b.val - j))) : ℕ) : ℤ)

def flipG {n : ℕ} (m : Grid n) : Grid n := fun a b => (a.val : ℤ) - m a b.rev

def pf (i j k p : ℕ) : ℕ :=
  if p < k then p else if p < i then p - k + j else if p < i + j - k then p - i + k else p

lemma permM (n i j k : ℕ) (hi : i ≤ n) (hj : j ≤ n) (h1 : k ≤ i) (h2 : k ≤ j) (h3 : i + j ≤ n + k) :
    ∃ π : Equiv.Perm (Fin n), ∀ p q, mixed (M n i j k) p q = if π p = q then 1 else 0 := by
  have hb : ∀ p : Fin n, pf i j k p.val < n := by
    intro p; have := p.isLt; unfold pf; split_ifs <;> omega
  let f : Fin n → Fin n := fun p => ⟨pf i j k p.val, hb p⟩
  have finj : Function.Injective f := by
    intro p p' hp
    have h : pf i j k p.val = pf i j k p'.val := congrArg Fin.val hp
    apply Fin.ext
    unfold pf at h
    split_ifs at h <;> omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), fun p q => ?_⟩
  have e : (Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj) p = q) ↔ pf i j k p.val = q.val := by
    rw [Equiv.ofBijective_apply, Fin.ext_iff]
  simp only [e]
  have d : ∀ t : Fin (n+1), M n i j k p.succ t = M n i j k p.castSucc t + (if pf i j k p.val < t.val then 1 else 0) := by
    intro t
    have := p.isLt
    have := t.isLt
    have key : min (p.val+1) (min t.val (k + (p.val+1 - i) + (t.val - j))) =
        min p.val (min t.val (k + (p.val - i) + (t.val - j))) + (if pf i j k p.val < t.val then 1 else 0) := by
      unfold pf
      by_cases c1 : p.val < k
      · rw [if_pos c1]; split_ifs <;> omega
      · rw [if_neg c1]
        by_cases c2 : p.val < i
        · rw [if_pos c2]; split_ifs <;> omega
        · rw [if_neg c2]
          by_cases c3 : p.val < i + j - k
          · rw [if_pos c3]; split_ifs <;> omega
          · rw [if_neg c3]; split_ifs <;> omega
    simp only [M, Fin.val_succ, Fin.val_castSucc]
    rw [key]; push_cast; rfl
  unfold mixed
  rw [d q.succ, d q.castSucc]
  simp only [Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> omega

lemma rankM (n i j k : ℕ) (hi : i ≤ n) (hj : j ≤ n) (h1 : k ≤ i) (h2 : k ≤ j) (h3 : i + j ≤ n + k) :
    Rank (M n i j k) := by
  constructor
  · intro a
    have := a.isLt
    simp only [M, Fin.val_zero, Fin.val_last]
    omega
  · intro a b c
    simp only [M]
    omega

lemma rankF {n : ℕ} (m : Grid n) (hm : Rank m) : Rank (flipG m) := by
  obtain ⟨h0, h1⟩ := hm
  constructor
  · intro a
    have := a.isLt
    have z : (0 : Fin (n+1)).rev = Fin.last n := Fin.rev_zero n
    have l : (Fin.last n).rev = 0 := Fin.rev_last n
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [flipG, z]; have := (h0 a).2.2.1; omega
    · simp only [flipG]; have := (h0 a.rev).2.1; simp [this]
    · simp only [flipG, l]; have := (h0 a).1; omega
    · simp only [flipG, Fin.val_last]; have := (h0 a.rev).2.2.2; rw [this, Fin.val_rev]; omega
  · intro a b c
    constructor
    · have := (h1 c b.rev a).1
      simp only [flipG]; omega
    · have := (h1 a c.rev b.rev).2
      have := b.isLt
      have := c.isLt
      simp only [flipG, Fin.val_rev] at *
      omega

lemma permF {n : ℕ} (m : Grid n) (hm : Rank m) (π : Equiv.Perm (Fin n))
    (h : ∀ p q, mixed m p q = if π p = q then 1 else 0) : PermCorner (flipG m) := by
  refine ⟨rankF m hm, π.trans Fin.revPerm, fun p q => ?_⟩
  have e : mixed (flipG m) p q = mixed m p q.rev := by
    unfold mixed flipG
    simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.val_succ, Fin.val_castSucc]
    push_cast; ring
  rw [e, h]
  congr 1
  simp only [Equiv.trans_apply, Fin.revPerm_apply, eq_iff_iff]
  constructor
  · intro h; rw [h, Fin.rev_rev]
  · intro h; rw [← h, Fin.rev_rev]

lemma dense {n : ℕ} (r : Grid n) (hr : Rank r) (i j : Fin (n+1)) :
    (∃ u, PermCorner u ∧ u ≤ r ∧ u i j = r i j) ∧
    (∃ v, PermCorner v ∧ r ≤ v ∧ v i j = r i j) := by
  obtain ⟨h0, h1⟩ := hr
  have hi := i.isLt
  have hj := j.isLt
  have low : ∀ a b : Fin (n+1), 0 ≤ r a b ∧ r a b ≤ a.val ∧ r a b ≤ b.val ∧ (a.val:ℤ) + b.val - n ≤ r a b := by
    intro a b
    have := a.isLt
    have := b.isLt
    have x1 := (h1 0 b a).1
    have x2 := (h1 a b 0).2
    have x3 := (h1 a b 0).1
    have x4 := (h1 a (Fin.last n) b).2
    rw [(h0 b).2.1] at x1
    rw [(h0 a).1] at x2
    rw [(h0 b).2.1] at x3
    rw [(h0 a).2.2.1] at x4
    simp only [Fin.val_zero, Fin.val_last] at x1 x2 x3 x4
    omega
  have lip : ∀ a b c d : Fin (n+1), r a b ≤ r c d + max 0 ((a.val:ℤ) - c.val) + max 0 ((b.val:ℤ) - d.val) := by
    intro a b c d
    have x1 := (h1 a b c).1
    have x2 := (h1 c b d).2
    omega
  have L := low i j
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r i j = k := ⟨(r i j).toNat, by omega⟩
  constructor
  · have c1 : i.val ≤ n := by omega
    have c2 : n - j.val ≤ n := by omega
    have c3 : i.val - k ≤ i.val := by omega
    have c4 : i.val - k ≤ n - j.val := by omega
    have c5 : i.val + (n - j.val) ≤ n + (i.val - k) := by omega
    obtain ⟨π, hπ⟩ := permM n i.val (n - j.val) (i.val - k) c1 c2 c3 c4 c5
    refine ⟨flipG (M n i.val (n - j.val) (i.val - k)), permF _ (rankM _ _ _ _ c1 c2 c3 c4 c5) π hπ, ?_, ?_⟩
    · intro a b
      have := a.isLt
      have := b.isLt
      have y1 := low a b
      have y2 := lip i j a b
      simp only [flipG, M, Fin.val_rev]
      omega
    · simp only [flipG, M, Fin.val_rev]
      omega
  · have c1 : i.val ≤ n := by omega
    have c2 : j.val ≤ n := by omega
    have c3 : k ≤ i.val := by omega
    have c4 : k ≤ j.val := by omega
    have c5 : i.val + j.val ≤ n + k := by omega
    obtain ⟨π, hπ⟩ := permM n i.val j.val k c1 c2 c3 c4 c5
    refine ⟨M n i.val j.val k, ⟨rankM _ _ _ _ c1 c2 c3 c4 c5, π, hπ⟩, ?_, ?_⟩
    · intro a b
      have y1 := low a b
      have y2 := lip a b i j
      simp only [M]
      omega
    · simp only [M]
      omega

set_option maxHeartbeats 4000000 in
lemma cell {L : Type} [Field L] (q x y : L) (u v w z u' v' w' z' : ℤ)
    (h1 : v = u ∨ v = u + 1) (h2 : w = u ∨ w = u + 1) (h3 : z = v ∨ z = v + 1) (h4 : z = w ∨ z = w + 1)
    (k1 : v' = u' ∨ v' = u' + 1) (k2 : w' = u' ∨ w' = u' + 1) (k3 : z' = v' ∨ z' = v' + 1) (k4 : z' = w' ∨ z' = w' + 1)
    [Decidable (opposite u u' z z')] [Decidable (opposite v v' w w')] :
    entry q x y (min u u') (min v v') (min w w') (min z z') * entry q x y (max u u') (max v v') (max w w') (max z z')
      * (if opposite u u' z z' then (a q x y)^2 else if opposite v v' w w' then (b q x y)^2 else 1)
    = entry q x y u v w z * entry q x y u' v' w' z'
      * (if opposite u u' z z' then (c q x y)^2 else if opposite v v' w w' then (c q x y)^2 else 1) := by
  have key : (u + 2 ≤ u') ∨ (u' + 2 ≤ u) ∨ u' = u - 1 ∨ u' = u ∨ u' = u + 1 := by omega
  rcases key with h | h | h
  · have m1 : u ≤ u' := by omega
    have m2 : v ≤ v' := by omega
    have m3 : w ≤ w' := by omega
    have m4 : z ≤ z' := by omega
    have n1 : ¬ opposite u u' z z' := by unfold opposite; omega
    have n2 : ¬ opposite v v' w w' := by unfold opposite; omega
    simp only [min_eq_left m1, min_eq_left m2, min_eq_left m3, min_eq_left m4, max_eq_right m1, max_eq_right m2, max_eq_right m3, max_eq_right m4, if_neg n1, if_neg n2]
  · have m1 : u' ≤ u := by omega
    have m2 : v' ≤ v := by omega
    have m3 : w' ≤ w := by omega
    have m4 : z' ≤ z := by omega
    have n1 : ¬ opposite u u' z z' := by unfold opposite; omega
    have n2 : ¬ opposite v v' w w' := by unfold opposite; omega
    simp only [min_eq_right m1, min_eq_right m2, min_eq_right m3, min_eq_right m4, max_eq_left m1, max_eq_left m2, max_eq_left m3, max_eq_left m4, if_neg n1, if_neg n2]
    ring
  · obtain ⟨d, hd, hu⟩ : ∃ d : ℤ, (d = -1 ∨ d = 0 ∨ d = 1) ∧ u' = u + d := ⟨u' - u, by omega, by omega⟩
    obtain ⟨α, hα, rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1) ∧ v = u + t := ⟨v - u, by omega, by omega⟩
    obtain ⟨β, hβ, rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1) ∧ w = u + t := ⟨w - u, by omega, by omega⟩
    obtain ⟨γ, hγ, rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1 ∨ t = 2) ∧ z = u + t := ⟨z - u, by omega, by omega⟩
    obtain ⟨α', hα', rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1) ∧ v' = u + d + t := ⟨v' - u', by omega, by omega⟩
    obtain ⟨β', hβ', rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1) ∧ w' = u + d + t := ⟨w' - u', by omega, by omega⟩
    obtain ⟨γ', hγ', rfl⟩ : ∃ t : ℤ, (t = 0 ∨ t = 1 ∨ t = 2) ∧ z' = u + d + t := ⟨z' - u', by omega, by omega⟩
    subst hu
    have s : ∀ e f g h : ℤ, entry q x y (u+e) (u+f) (u+g) (u+h) = entry q x y e f g h := by
      intro e f g h; simp only [entry, add_sub_add_left_eq_sub]
    have s0 : ∀ f g h : ℤ, entry q x y u (u+f) (u+g) (u+h) = entry q x y 0 f g h := by
      intro f g h; have := s 0 f g h; rwa [add_zero] at this
    have o : ∀ e f g h : ℤ, opposite (u+e) (u+f) (u+g) (u+h) ↔ opposite e f g h := by
      intro e f g h; unfold opposite; omega
    have o0 : ∀ f g h : ℤ, opposite u (u+f) (u+g) (u+h) ↔ opposite 0 f g h := by
      intro f g h; unfold opposite; omega
    have mn : ∀ f : ℤ, min u (u+f) = u + min 0 f := by intro f; omega
    have mx : ∀ f : ℤ, max u (u+f) = u + max 0 f := by intro f; omega
    simp only [add_assoc, min_add_add_left, max_add_add_left, mn, mx, s, s0, o, o0]
    have g1 : γ = α ∨ γ = α + 1 := by omega
    have g2 : γ = β ∨ γ = β + 1 := by omega
    have g3 : γ' = α' ∨ γ' = α' + 1 := by omega
    have g4 : γ' = β' ∨ γ' = β' + 1 := by omega
    clear h1 h2 h3 h4 k1 k2 k3 k4 s s0 o o0 mn mx
    rcases hd with rfl | rfl | rfl <;> rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
      rcases hγ with rfl | rfl | rfl <;> (try omega) <;>
      rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl <;>
      rcases hγ' with rfl | rfl | rfl <;> (try omega) <;>
      simp [entry, R, opposite, lt_add_iff_pos_right, lt_add_iff_pos_left, add_lt_iff_neg_left, add_lt_iff_neg_right] <;> ring_nf <;> simp [lt_add_iff_pos_right, lt_add_iff_pos_left, add_lt_iff_neg_left, add_lt_iff_neg_right] <;> ring

lemma steps {n : ℕ} (r : Grid n) (hr : Rank r) (p : Pos n) :
    let u := r p.1.castSucc p.2.castSucc
    let v := r p.1.castSucc p.2.succ
    let w := r p.1.succ p.2.castSucc
    let z := r p.1.succ p.2.succ
    (v = u ∨ v = u + 1) ∧ (w = u ∨ w = u + 1) ∧ (z = v ∨ z = v + 1) ∧ (z = w ∨ z = w + 1) := by
  obtain ⟨h0, h1⟩ := hr
  have mono : ∀ (i : Fin n) (b : Fin (n+1)), r i.castSucc b ≤ r i.succ b ∧ r i.succ b ≤ r i.castSucc b + 1 := by
    intro i b
    have x := (h1 i.castSucc b i.succ).1
    have y := (h1 i.succ b i.castSucc).1
    simp only [Fin.val_succ, Fin.val_castSucc] at x y
    omega
  have mono2 : ∀ (i : Fin (n+1)) (b : Fin n), r i b.castSucc ≤ r i b.succ ∧ r i b.succ ≤ r i b.castSucc + 1 := by
    intro i b
    have x := (h1 i b.castSucc b.succ).2
    have y := (h1 i b.succ b.castSucc).2
    simp only [Fin.val_succ, Fin.val_castSucc] at x y
    omega
  intro u v w z
  have a1 := mono2 p.1.castSucc p.2
  have a2 := mono p.1 p.2.castSucc
  have a3 := mono p.1 p.2.succ
  have a4 := mono2 p.1.succ p.2
  simp only [u, v, w, z]
  omega

lemma part3 (L : Type) [Field L] (q : L) (n : ℕ) (x y : Fin n → L) (r s : Grid n)
    (hr : Rank r) (hs : Rank s) :
      let W := wt q x y
      let atCell := fun (f : L → L → L → L) (p : Pos n) => f q (x p.1) (y p.2)
      W (r ⊓ s) * W (r ⊔ s) * factors r s (atCell a) (atCell b) =
        W r * W s * factors r s (atCell c) (atCell c) := by
  intro W atCell
  simp only [W, wt, factors, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := steps r hr p
  obtain ⟨k1, k2, k3, k4⟩ := steps s hs p
  classical
  exact cell q (x p.1) (y p.2) _ _ _ _ _ _ _ _ h1 h2 h3 h4 k1 k2 k3 k4

def mk (a b c d : ℤ) : Grid 3 := fun i j =>
  ![![0,0,0,0], ![0,a,b,1], ![0,c,d,2], ![0,1,2,3]] i j

lemma rk (a b c d : ℤ) (h : (a,b,c,d) = (0,1,1,2) ∨ (a,b,c,d) = (1,1,1,1) ∨ (a,b,c,d) = (0,1,0,1) ∨ (a,b,c,d) = (0,0,1,1)) :
    PermCorner (mk a b c d) := by
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨by unfold Rank mk; decide, Equiv.swap 0 1, by unfold mixed mk; decide⟩
  · refine ⟨by unfold Rank mk; decide, Equiv.swap 1 2, by unfold mixed mk; decide⟩
  · refine ⟨by unfold Rank mk; decide, (Equiv.swap 0 1).trans (Equiv.swap 0 2) , ?_⟩
    unfold mixed mk; decide
  · refine ⟨by unfold Rank mk; decide, (Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_⟩
    unfold mixed mk; decide

lemma between (r s : Grid 3) (hr : PermCorner r) (hs : PermCorner s) (h1 : ¬ r ≤ s) (h2 : ¬ s ≤ r)
    (h : ∀ t : Grid 3, Rank t → r ⊓ s ≤ t → t ≤ r ⊔ s → t = r ⊓ s ∨ t = r ∨ t = s ∨ t = r ⊔ s) :
    Diamond r s := ⟨hr, hs, h1, h2, h⟩

lemma ext3 (t t' : Grid 3) (ht : Rank t) (ht' : Rank t') (h11 : t 1 1 = t' 1 1) (h12 : t 1 2 = t' 1 2)
    (h21 : t 2 1 = t' 2 1) (h22 : t 2 2 = t' 2 2) : t = t' := by
  funext i j
  have A := ht.1
  have B := ht'.1
  have e3 : (3 : Fin 4) = Fin.last 3 := rfl
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | assumption
    | (rw [(A _).1, (B _).1])
    | (rw [(A _).2.1, (B _).2.1])
    | (rw [e3, (A _).2.2.1, (B _).2.2.1])
    | (rw [e3, (A _).2.2.2, (B _).2.2.2])

end OMA_H_S

set_option maxHeartbeats 2000000 in
open OMA.S_mo_353571 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_353571.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r hr
    refine ⟨fun s hs => ?_, fun i j => dense r hr i j⟩
    constructor
    · refine ⟨fun i => ?_, fun i j k => ?_⟩
      · have x := hr.1 i
        have y := hs.1 i
        simp only [Pi.inf_apply]
        omega
      · have x := hr.2 i j k
        have y := hs.2 i j k
        simp only [Pi.inf_apply]
        omega
    · refine ⟨fun i => ?_, fun i j k => ?_⟩
      · have x := hr.1 i
        have y := hs.1 i
        simp only [Pi.sup_apply]
        omega
      · have x := hr.2 i j k
        have y := hs.2 i j k
        simp only [Pi.sup_apply]
        omega
  · intro L _ q x y s
    refine ⟨?_, ?_, ?_⟩ <;> cases s <;> ext ⟨i1, i2⟩ ⟨j1, j2⟩ <;>
      cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, R, e, h, a, b, c, Matrix.one_apply] <;> ring
  · intro L _ q n x y r s hr hs
    exact part3 L q n x y r s hr hs
  · have P1 := rk 0 1 1 2 (by simp)
    have P2 := rk 1 1 1 1 (by simp)
    have P3 := rk 0 1 0 1 (by simp)
    have P4 := rk 0 0 1 1 (by simp)
    have i1 : mk 0 1 1 2 ⊓ mk 1 1 1 1 = mk 0 1 1 1 := by
      funext i j; simp only [Pi.inf_apply]; revert i j; unfold mk; decide
    have s1 : mk 0 1 1 2 ⊔ mk 1 1 1 1 = mk 1 1 1 2 := by
      funext i j; simp only [Pi.sup_apply]; revert i j; unfold mk; decide
    have i2 : mk 0 1 0 1 ⊓ mk 0 0 1 1 = mk 0 0 0 1 := by
      funext i j; simp only [Pi.inf_apply]; revert i j; unfold mk; decide
    have s2 : mk 0 1 0 1 ⊔ mk 0 0 1 1 = mk 0 1 1 1 := by
      funext i j; simp only [Pi.sup_apply]; revert i j; unfold mk; decide
    have D : ∀ (r s : Grid 3), PermCorner r → PermCorner s → ¬ r 1 1 ≤ s 1 1 ∨ ¬ r 1 2 ≤ s 1 2 ∨ ¬ r 2 1 ≤ s 2 1 ∨ ¬ r 2 2 ≤ s 2 2 →
        ¬ s 1 1 ≤ r 1 1 ∨ ¬ s 1 2 ≤ r 1 2 ∨ ¬ s 2 1 ≤ r 2 1 ∨ ¬ s 2 2 ≤ r 2 2 →
        (∀ t : Grid 3, Rank t → r ⊓ s ≤ t → t ≤ r ⊔ s → t = r ⊓ s ∨ t = r ∨ t = s ∨ t = r ⊔ s) → Diamond r s := by
      intro r s hr hs n1 n2 h
      refine ⟨hr, hs, fun le => ?_, fun le => ?_, h⟩
      · rcases n1 with n | n | n | n <;> exact n (le _ _)
      · rcases n2 with n | n | n | n <;> exact n (le _ _)
    have RI : ∀ (r s : Grid 3), Rank r → Rank s → Rank (r ⊓ s) ∧ Rank (r ⊔ s) := by
      intro r s hr hs
      constructor
      · refine ⟨fun i => ?_, fun i j k => ?_⟩
        · have x := hr.1 i
          have y := hs.1 i
          simp only [Pi.inf_apply]
          omega
        · have x := hr.2 i j k
          have y := hs.2 i j k
          simp only [Pi.inf_apply]
          omega
      · refine ⟨fun i => ?_, fun i j k => ?_⟩
        · have x := hr.1 i
          have y := hs.1 i
          simp only [Pi.sup_apply]
          omega
        · have x := hr.2 i j k
          have y := hs.2 i j k
          simp only [Pi.sup_apply]
          omega
    refine ⟨mk 0 1 1 2, mk 1 1 1 1, mk 0 1 0 1, mk 0 0 1 1, D _ _ P1 P2 ?_ ?_ ?_, D _ _ P3 P4 ?_ ?_ ?_, by rw [i1, s2], ?_⟩
    · unfold mk; decide
    · unfold mk; decide
    · intro t ht lo hi
      have RR := RI _ _ P1.1 P2.1
      simp only [i1, s1] at lo hi RR ⊢
      have l1 : 0 ≤ t 1 1 := lo 1 1
      have l2 : 1 ≤ t 1 2 := lo 1 2
      have l3 : 1 ≤ t 2 1 := lo 2 1
      have l4 : 1 ≤ t 2 2 := lo 2 2
      have g1 : t 1 1 ≤ 1 := hi 1 1
      have g2 : t 1 2 ≤ 1 := hi 1 2
      have g3 : t 2 1 ≤ 1 := hi 2 1
      have g4 : t 2 2 ≤ 2 := hi 2 2
      have c1 : t 1 1 = 0 ∨ t 1 1 = 1 := by omega
      have c4 : t 2 2 = 1 ∨ t 2 2 = 2 := by omega
      have e2 : t 1 2 = 1 := by omega
      have e3 : t 2 1 = 1 := by omega
      rcases c1 with c1 | c1 <;> rcases c4 with c4 | c4
      · exact Or.inl (ext3 _ _ ht RR.1 c1 e2 e3 c4)
      · exact Or.inr (Or.inl (ext3 _ _ ht P1.1 c1 e2 e3 c4))
      · exact Or.inr (Or.inr (Or.inl (ext3 _ _ ht P2.1 c1 e2 e3 c4)))
      · exact Or.inr (Or.inr (Or.inr (ext3 _ _ ht RR.2 c1 e2 e3 c4)))
    · unfold mk; decide
    · unfold mk; decide
    · intro t ht lo hi
      have RR := RI _ _ P3.1 P4.1
      simp only [i2, s2] at lo hi RR ⊢
      have l1 : 0 ≤ t 1 1 := lo 1 1
      have l2 : 0 ≤ t 1 2 := lo 1 2
      have l3 : 0 ≤ t 2 1 := lo 2 1
      have l4 : 1 ≤ t 2 2 := lo 2 2
      have g1 : t 1 1 ≤ 0 := hi 1 1
      have g2 : t 1 2 ≤ 1 := hi 1 2
      have g3 : t 2 1 ≤ 1 := hi 2 1
      have g4 : t 2 2 ≤ 1 := hi 2 2
      have c2 : t 1 2 = 0 ∨ t 1 2 = 1 := by omega
      have c3 : t 2 1 = 0 ∨ t 2 1 = 1 := by omega
      have e1 : t 1 1 = 0 := by omega
      have e4 : t 2 2 = 1 := by omega
      rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
      · exact Or.inl (ext3 _ _ ht RR.1 e1 c2 c3 e4)
      · exact Or.inr (Or.inr (Or.inl (ext3 _ _ ht P4.1 e1 c2 c3 e4)))
      · exact Or.inr (Or.inl (ext3 _ _ ht P3.1 e1 c2 c3 e4))
      · exact Or.inr (Or.inr (Or.inr (ext3 _ _ ht RR.2 e1 c2 c3 e4)))
    · intro L _ q x y hne A B
      have ha : a q x y ≠ 0 := fun h => hne (by rw [h]; ring)
      have hb : b q x y ≠ 0 := fun h => hne (by rw [h]; ring)
      have hc : c q x y ≠ 0 := fun h => hne (by rw [h]; ring)
      have hq : q ≠ 0 := fun h => hb (by simp [OMA.S_mo_353571.b, h])
      have hA : A = (a q x y / c q x y)^2 := by
        simp only [A, ratio, i1, s1]
        simp [wt, Fintype.prod_prod_type, Fin.prod_univ_three, mk, entry, R]
        field_simp
      have hB : B = (b q x y / c q x y)^2 := by
        simp only [B, ratio, i2, s2]
        simp [wt, Fintype.prod_prod_type, Fin.prod_univ_three, mk, entry, R]
        field_simp
      refine ⟨hA, hB, ?_⟩
      have key : (a q x y)^2 + (b q x y)^2 - (c q x y)^2 = (q + q⁻¹) * (a q x y * b q x y) := by
        simp only [OMA.S_mo_353571.a, OMA.S_mo_353571.b, OMA.S_mo_353571.c]
        field_simp
        ring
      have e1 : A + B - 1 = (q + q⁻¹) * (a q x y * b q x y) / (c q x y)^2 := by
        rw [hA, hB, ← key]; field_simp
      rw [e1, hA, hB]
      generalize q + q⁻¹ = t
      field_simp
