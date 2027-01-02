import OMAStatements.S_oeis_a363609_c2
import Mathlib

-- Problem: A363609 (c2 edition): the minimum visible pip sum over polycubes of real dice.
-- Conjunct (i) and its proof are reused from @rleshner's merged proof of oeis-a363609 (PR #41769),
-- copied unchanged apart from the namespace of the statement, with the final theorem turned into
-- `A363609c2Proof.parent_main`.
-- Conjunct (ii): every rotation of a die shows at least `localCost` pips on the exposed faces and
-- some rotation shows exactly that, so the minimum over die orientations equals `score`.

-- Credit: @rleshner

/- The finite Loomis–Whitney inequality follows by slicing on the first coordinate
   and applying Cauchy–Schwarz to the slice sizes. -/

namespace DiceProjection
open OMA.S_oeis_a363609_c2
open Finset

private theorem fibers {A B : Type*} [DecidableEq B] (T : Finset A) (V : Finset B) (p : A → B)
    (h : ∀ v ∈ T, p v ∈ V) : ∑ x ∈ V, (T.filter (fun v => p v = x)).card = T.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem h]

theorem lw (S : Finset Cell) : S.card^2 ≤
    (S.image (fun v => (v.1,v.2.1))).card * (S.image (fun v => (v.1,v.2.2))).card *
    (S.image (fun v => v.2)).card := by
  classical
  let X := S.image Prod.fst
  let A := S.image (fun v => (v.1,v.2.1))
  let B := S.image (fun v => (v.1,v.2.2))
  let C := S.image (fun v => v.2)
  let T (x : ℤ) := S.filter (fun v => v.1 = x)
  let U (x : ℤ) := A.filter (fun v => v.1 = x)
  let V (x : ℤ) := B.filter (fun v => v.1 = x)
  have per (x : ℤ) : (T x).card ^ 2 ≤ (U x).card * ((V x).card*C.card) := by
    have hc : (T x).card ≤ C.card := by
      apply Finset.card_le_card_of_injOn (fun v : Cell => v.2)
      · intro v hv; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).1
      · intro v hv w hw e
        exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) e
    have huv : (T x).card ≤ (U x).card * (V x).card := by
      rw [← Finset.card_product]
      apply Finset.card_le_card_of_injOn (fun v : Cell => ((v.1,v.2.1),(v.1,v.2.2)))
      · intro v hv
        obtain ⟨hS,hx⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS,hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hS,hx⟩⟩
      · intro v hv w hw e
        exact Prod.ext (congrArg (fun q => q.1.1) e)
          (Prod.ext (congrArg (fun q => q.1.2) e) (congrArg (fun q => q.2.2) e))
    simpa [pow_two,mul_assoc] using Nat.mul_le_mul huv hc
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X
    (r := fun x => (T x).card) (f := fun x => (U x).card) (g := fun x => (V x).card*C.card)
    (by intros; positivity) (by intros; positivity) (fun x _ => per x)
  have hs : ∑ x ∈ X, (T x).card = S.card := fibers _ _ _ (fun v hv => Finset.mem_image_of_mem _ hv)
  have hu : ∑ x ∈ X, (U x).card = A.card := fibers _ _ _ (by
    intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_image_of_mem _ hw)
  have hv : ∑ x ∈ X, (V x).card = B.card := fibers _ _ _ (by
    intro v hv; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv; exact Finset.mem_image_of_mem _ hw)
  rw [hs,hu,← Finset.sum_mul,hv,← mul_assoc] at h
  exact h

theorem box (S : Finset Cell) : S.card ≤ (S.image (fun v => v.1)).card *
    (S.image (fun v => v.2.1)).card * (S.image (fun v => v.2.2)).card := by
  rw [mul_assoc,← Finset.card_product,← Finset.card_product]
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hv,Finset.mem_image_of_mem _ hv⟩⟩

theorem geom (a b c k : ℕ) (h : k^3 ≤ a*b*c) : 3*k ≤ a+b+c := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  calc
    (3*k)^3 = 27*k^3 := by ring
    _ ≤ 27*(a*b*c) := by omega
    _ ≤ (a+b+c)^3 := by
      zify
      nlinarith [mul_nonneg (show 0 ≤ (a:ℤ) by positivity) (sq_nonneg ((b:ℤ)-c)),
        mul_nonneg (show 0 ≤ (b:ℤ) by positivity) (sq_nonneg ((a:ℤ)-c)),
        mul_nonneg (show 0 ≤ (c:ℤ) by positivity) (sq_nonneg ((a:ℤ)-b)),
        mul_nonneg (show 0 ≤ (a:ℤ)+b+c by positivity)
          (add_nonneg (add_nonneg (sq_nonneg ((a:ℤ)-b)) (sq_nonneg ((a:ℤ)-c))) (sq_nonneg ((b:ℤ)-c)))]

end DiceProjection

/- Maximizing a signed linear height in each fiber gives exposed faces
   at the ends of coordinate lines and exposed corners in coordinate planes. -/

namespace DiceLower
open OMA.S_oeis_a363609_c2

private theorem extremal {A : Type*} [DecidableEq A] (S : Finset Cell)
    (pr : Cell → A) (h : Cell → ℤ) (d e : Cell)
    (pd : ∀ u, pr (u+d) = pr u) (pe : ∀ u, pr (u+e) = pr u)
    (hd : ∀ u, h u < h (u+d)) (he : ∀ u, h u < h (u+e)) :
    (S.image pr).card ≤ ∑ u ∈ S, bare S u d * bare S u e := by
  classical
  let F := S.filter fun u => u+d ∉ S ∧ u+e ∉ S
  have sub : S.image pr ⊆ F.image pr := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    let T := S.filter fun w => pr w = pr v
    have ht : T.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
    obtain ⟨w,hw,maxw⟩ := T.exists_max_image h ht
    obtain ⟨ws,wv⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨ws,?_,?_⟩,wv⟩
    · intro hws
      exact (hd w).not_ge (maxw _ (Finset.mem_filter.mpr ⟨hws,(pd w).trans wv⟩))
    · intro hws
      exact (he w).not_ge (maxw _ (Finset.mem_filter.mpr ⟨hws,(pe w).trans wv⟩))
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [show F = S.filter (fun u => u+d ∉ S ∧ u+e ∉ S) from rfl, Finset.card_filter] at hcard
  refine hcard.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
  by_cases hd' : u+d ∈ S <;> by_cases he' : u+e ∈ S <;> simp [bare,hd',he']

private theorem bare_square (S : Finset Cell) (u d : Cell) :
    bare S u d * bare S u d = bare S u d := by
  unfold bare
  split <;> decide

private def xv (v : Cell) := v.1
private def yv (v : Cell) := v.2.1
private def zv (v : Cell) := v.2.2
private def xy (v : Cell) := (v.1,v.2.1)
private def xz (v : Cell) := (v.1,v.2.2)
private def yz (v : Cell) := v.2

private def face (S : Finset Cell) (d : Cell) := ∑ v ∈ S, bare S v d
private def corner (S : Finset Cell) (d e : Cell) := ∑ v ∈ S, bare S v d * bare S v e

private theorem faceExt {A : Type*} [DecidableEq A] (S : Finset Cell) (pr : Cell → A)
    (h : Cell → ℤ) (d : Cell) (pd : ∀ u, pr (u+d) = pr u) (hd : ∀ u, h u < h (u+d)) :
    (S.image pr).card ≤ face S d := by
  simpa [face,bare_square] using extremal S pr h d d pd pd hd hd

private theorem local_lower (a b c : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) :
    a + b + c + a*b + a*c + b*c ≤ localCost a b c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem geometric (S : Finset Cell) :
    2*((S.image xy).card + (S.image xz).card + (S.image yz).card) +
    4*((S.image xv).card + (S.image yv).card + (S.image zv).card) ≤ score S := by
  -- Each signed axis (or pair) gives a height increasing in the selected directions.
  have fx (a : ℤ) (ha : a*a=1) : (S.image yz).card ≤ face S (dx a) := by
    apply faceExt S yz (fun p => a * xv p) (dx a) <;> rintro ⟨x,y,z⟩ <;> simp [yz, xv, dx]
    linarith
  have fy (a : ℤ) (ha : a*a=1) : (S.image xz).card ≤ face S (dy a) := by
    apply faceExt S xz (fun p => a * yv p) (dy a) <;> rintro ⟨x,y,z⟩ <;> simp [xz, yv, dy]
    linarith
  have fz (a : ℤ) (ha : a*a=1) : (S.image xy).card ≤ face S (dz a) := by
    apply faceExt S xy (fun p => a * zv p) (dz a) <;> rintro ⟨x,y,z⟩ <;> simp [xy, zv, dz]
    linarith
  have cxy (a b : ℤ) (ha : a*a=1) (hb : b*b=1) :
      (S.image zv).card ≤ corner S (dx a) (dy b) := by
    apply extremal S zv (fun p => a * xv p + b * yv p) (dx a) (dy b) <;>
      rintro ⟨x,y,z⟩ <;> simp [zv, xv, yv, dx, dy] <;> linarith
  have cxz (a b : ℤ) (ha : a*a=1) (hb : b*b=1) :
      (S.image yv).card ≤ corner S (dx a) (dz b) := by
    apply extremal S yv (fun p => a * xv p + b * zv p) (dx a) (dz b) <;>
      rintro ⟨x,y,z⟩ <;> simp [yv, xv, zv, dx, dz] <;> linarith
  have cyz (a b : ℤ) (ha : a*a=1) (hb : b*b=1) :
      (S.image xv).card ≤ corner S (dy a) (dz b) := by
    apply extremal S xv (fun p => a * yv p + b * zv p) (dy a) (dz b) <;>
      rintro ⟨x,y,z⟩ <;> simp [xv, yv, zv, dy, dz] <;> linarith
  have total :
      face S (dx 1) + face S (dx (-1)) + face S (dy 1) + face S (dy (-1)) + face S (dz 1) + face S (dz (-1)) +
      corner S (dx 1) (dy 1) +
      corner S (dx 1) (dy (-1)) +
      corner S (dx (-1)) (dy 1) +
      corner S (dx (-1)) (dy (-1)) +
      corner S (dx 1) (dz 1) +
      corner S (dx 1) (dz (-1)) +
      corner S (dx (-1)) (dz 1) +
      corner S (dx (-1)) (dz (-1)) +
      corner S (dy 1) (dz 1) +
      corner S (dy 1) (dz (-1)) +
      corner S (dy (-1)) (dz 1) +
      corner S (dy (-1)) (dz (-1)) ≤ score S := by
    unfold face corner score
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have bound (d : ℤ → Cell) : bare S v (d 1) + bare S v (d (-1)) ≤ 2 := by
      unfold bare; split <;> split <;> decide
    have h := local_lower _ _ _ (bound dx) (bound dy) (bound dz)
    refine le_trans ?_ h
    exact le_of_eq (by ring)
  linarith only [total,
    fx 1 rfl, fx (-1) rfl, fy 1 rfl, fy (-1) rfl,
    fz 1 rfl, fz (-1) rfl, cxy 1 1 rfl rfl, cxy 1 (-1) rfl rfl,
    cxy (-1) 1 rfl rfl, cxy (-1) (-1) rfl rfl, cxz 1 1 rfl rfl, cxz 1 (-1) rfl rfl,
    cxz (-1) 1 rfl rfl, cxz (-1) (-1) rfl rfl, cyz 1 1 rfl rfl, cyz 1 (-1) rfl rfl,
    cyz (-1) 1 rfl rfl, cyz (-1) (-1) rfl rfl]

end DiceLower

/- On the cube each axis exposes at most one face per die. The six sheets
   of faces and the twelve edges then account for the exact pip sum. -/

namespace DiceCube
open OMA.S_oeis_a363609_c2
open Finset

private noncomputable def side (k : ℕ) : Finset ℤ := Ico 0 k
private noncomputable def cube (k : ℕ) := side k ×ˢ (side k ×ˢ side k)
private def endpt (k : ℕ) (v : ℤ) : ℕ := (if v = 0 then 1 else 0) + (if v+1 = (k:ℤ) then 1 else 0)

private theorem card_side (k : ℕ) : (side k).card = k := by simp [side]
private theorem card_cube (k : ℕ) : (cube k).card = k^3 := by simp [cube,card_side]; ring

private theorem endpt_le (k : ℕ) (hk : 1 < k) (i : ℤ) : endpt k i ≤ 1 := by
  unfold endpt
  split <;> split <;> omega

private theorem endpt_sum (k : ℕ) (hk : 1 < k) : ∑ i ∈ side k, endpt k i = 2 := by
  have h0 : (0:ℤ) ∈ side k := by simp [side]; omega
  have hlast : (k:ℤ)-1 ∈ side k := by simp [side]; omega
  simp_rw [endpt, show ∀ i : ℤ, i+1 = (k:ℤ) ↔ i = k-1 by omega]
  simp [sum_add_distrib,h0,hlast]

private theorem cost_short (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    localCost a b c = a+b+c+a*b+a*c+b*c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem mask_cost (k : ℕ) (hk : 1 < k) (x y z : ℤ)
    (hx : x ∈ side k) (hy : y ∈ side k) (hz : z ∈ side k) :
    localCost (bare (cube k) (x,y,z) (dx 1) + bare (cube k) (x,y,z) (dx (-1)))
      (bare (cube k) (x,y,z) (dy 1) + bare (cube k) (x,y,z) (dy (-1)))
      (bare (cube k) (x,y,z) (dz 1) + bare (cube k) (x,y,z) (dz (-1))) =
    endpt k x + endpt k y + endpt k z + endpt k x*endpt k y +
      endpt k x*endpt k z + endpt k y*endpt k z := by
  have masks (i : ℤ) (hi : i ∈ side k) :
      (if i+1 ∈ side k then 0 else 1) + (if i+(-1) ∈ side k then 0 else 1) = endpt k i := by
    simp only [side, mem_Ico] at hi ⊢
    unfold endpt
    split <;> split <;> split <;> split <;> omega
  simpa [bare,cube,dx,dy,dz,hx,hy,hz,masks x hx,masks y hy,masks z hz] using
    (show localCost (endpt k x) (endpt k y) (endpt k z) = _ from
      cost_short _ _ _ (endpt_le k hk x) (endpt_le k hk y) (endpt_le k hk z))

theorem score_cube (k : ℕ) (hk : 1 < k) : score (cube k) = 6*(k+2)*k := by
  unfold score
  trans ∑ x ∈ side k, ∑ y ∈ side k, ∑ z ∈ side k,
    (endpt k x + endpt k y + endpt k z + endpt k x*endpt k y +
      endpt k x*endpt k z + endpt k y*endpt k z)
  · simp only [cube,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    exact mask_cost k hk x y z hx hy hz
  · simp [sum_add_distrib,← mul_sum,← sum_mul, endpt_sum k hk,card_side]
    ring

private def step (S : Finset Cell) (a b : Cell) := a ∈ S ∧ b ∈ S ∧ axisNeighbor a b

private theorem step_symm {S : Finset Cell} {a b : Cell} (h : step S a b) : step S b a := by
  obtain ⟨ha,hb,i,hi,hn⟩ := h
  refine ⟨hb,ha,-i,by omega,?_⟩
  obtain rfl | rfl | rfl := hn
  · exact Or.inl (by rcases a with ⟨x,y,z⟩; simp [dx])
  · exact Or.inr (Or.inl (by rcases a with ⟨x,y,z⟩; simp [dy]))
  · exact Or.inr (Or.inr (by rcases a with ⟨x,y,z⟩; simp [dz]))

private theorem reversePath {S : Finset Cell} {a b : Cell}
    (h : Relation.ReflTransGen (step S) a b) : Relation.ReflTransGen (step S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (step_symm h)

private theorem walk {S : Finset Cell} (f : ℕ → Cell) (m : ℕ)
    (h : ∀ j < m, step S (f j) (f (j+1))) : Relation.ReflTransGen (step S) (f 0) (f m) := by
  induction m with
  | zero => exact .refl
  | succ m ih => exact (ih (fun j hj => h j (by omega))).tail (h m (by omega))

private theorem from_zero (k : ℕ) (hk : 1 < k) (v : Cell) (hv : v ∈ cube k) :
    Relation.ReflTransGen (step (cube k)) (0,0,0) v := by
  rcases v with ⟨x,y,z⟩
  simp [cube,side] at hv
  lift x to ℕ using (by omega)
  lift y to ℕ using (by omega)
  lift z to ℕ using (by omega)
  have hx := walk (S:=cube k) (fun j : ℕ => ((j:ℤ),0,0)) x (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inl ?_⟩ <;> simp [cube,side,dx] <;> omega)
  have hy := walk (S:=cube k) (fun j : ℕ => ((x:ℤ),(j:ℤ),0)) y (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inr (Or.inl ?_)⟩ <;> simp [cube,side,dy] <;> omega)
  have hz := walk (S:=cube k) (fun j : ℕ => ((x:ℤ),(y:ℤ),(j:ℤ))) z (by
    intro j hj
    refine ⟨?_,?_,1,Or.inl rfl,Or.inr (Or.inr ?_)⟩ <;> simp [cube,side,dz] <;> omega)
  exact (hx.trans hy).trans hz

theorem attain (k : ℕ) (hk : 1 < k) :
    ∃ S : Finset Cell, S.card = k^3 ∧ connected S ∧ score S = 6*(k+2)*k := by
  refine ⟨cube k,card_cube k,?_,score_cube k hk⟩
  intro a ha b hb
  exact (reversePath (from_zero k hk a ha)).trans (from_zero k hk b hb)

end DiceCube

open OMA.S_oeis_a363609_c2 in
theorem A363609c2Proof.parent_main : ∀ k : ℕ, 1 < k →
    IsLeast {s : ℕ | ∃ S : Finset Cell, S.card = k^3 ∧ connected S ∧ score S = s}
      (6*(k+2)*k) := by
  intro k hk
  refine ⟨DiceCube.attain k hk,?_⟩
  rintro _ ⟨S,hs,_,rfl⟩
  have h₁ := DiceProjection.box S
  have h₂ := DiceProjection.lw S
  rw [hs] at h₁ h₂
  have hc : (k^2)^3 = (k^3)^2 := by ring
  rw [← hc] at h₂
  have f := DiceProjection.geom _ _ _ _ h₂
  have e := DiceProjection.geom _ _ _ _ h₁
  have lower := DiceLower.geometric S
  change 2*((S.image (fun v => (v.1,v.2.1))).card + (S.image (fun v => (v.1,v.2.2))).card +
    (S.image (fun v => v.2)).card) + 4*((S.image (fun v => v.1)).card +
    (S.image (fun v => v.2.1)).card + (S.image (fun v => v.2.2)).card) ≤ _ at lower
  change 6*(k+2)*k ≤ OMA.S_oeis_a363609_c2.score S
  nlinarith

namespace A363609c2Proof

open OMA.S_oeis_a363609_c2 Matrix

/-- The six signed unit vectors: `0, 1, 2` are `+e_i`, `3, 4, 5` are `-e_(i-3)`. -/
def uv (u : Fin 6) : Fin 3 → ℤ :=
  fun i => if u.val = i.val then 1 else if u.val = i.val + 3 then -1 else 0

def pipU (u : Fin 6) : ℕ := if u.val < 3 then u.val + 1 else 9 - u.val
def negU (u : Fin 6) : Fin 6 := ⟨(u.val + 3) % 6, Nat.mod_lt _ (by norm_num)⟩
def axU (u : Fin 6) : ℕ := u.val % 3

theorem pip_uv (u : Fin 6) : pip (uv u) = pipU u := by
  fin_cases u <;> decide

theorem neg_uv (u : Fin 6) : -(uv u) = uv (negU u) := by
  fin_cases u <;> decide

theorem unit_row (x y z : ℤ) (h : x * x + y * y + z * z = 1) :
    ∃ u : Fin 6, ![x, y, z] = uv u := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg y, mul_self_nonneg z]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg z]
  have hz : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg y, mul_self_nonneg x]
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy; obtain ⟨hz1, hz2⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z <;> simp at h
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

def dotU (u v : Fin 6) : ℤ := uv u 0 * uv v 0 + uv u 1 * uv v 1 + uv u 2 * uv v 2

theorem dot_ax : ∀ u v : Fin 6, dotU u v = 0 → axU u ≠ axU v := by decide

def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- Pips shown by a die whose world `+e_j` face is the die face `u_j`, with exposure flags. -/
def costU (u0 u1 u2 : Fin 6) (p0 m0 p1 m1 p2 m2 : Bool) : ℕ :=
  (if p0 then pipU u0 else 0) + (if m0 then pipU (negU u0) else 0) +
  (if p1 then pipU u1 else 0) + (if m1 then pipU (negU u1) else 0) +
  (if p2 then pipU u2 else 0) + (if m2 then pipU (negU u2) else 0)

theorem lower : ∀ u0 u1 u2 : Fin 6, axU u0 ≠ axU u1 → axU u0 ≠ axU u2 → axU u1 ≠ axU u2 →
    ∀ p0 m0 p1 m1 p2 m2 : Bool,
    localCost (b2n p0 + b2n m0) (b2n p1 + b2n m1) (b2n p2 + b2n m2) ≤
      costU u0 u1 u2 p0 m0 p1 m1 p2 m2 := by
  decide

def det3 (u0 u1 u2 : Fin 6) : ℤ :=
  uv u0 0 * uv u1 1 * uv u2 2 - uv u0 0 * uv u1 2 * uv u2 1 - uv u0 1 * uv u1 0 * uv u2 2 +
    uv u0 1 * uv u1 2 * uv u2 0 + uv u0 2 * uv u1 0 * uv u2 1 - uv u0 2 * uv u1 1 * uv u2 0

def good (u0 u1 u2 : Fin 6) : Bool :=
  dotU u0 u0 = 1 && dotU u1 u1 = 1 && dotU u2 u2 = 1 && dotU u0 u1 = 0 && dotU u0 u2 = 0 &&
    dotU u1 u2 = 0 && det3 u0 u1 u2 = 1

theorem upper : ∀ p0 m0 p1 m1 p2 m2 : Bool, ∃ u0 u1 u2 : Fin 6, good u0 u1 u2 = true ∧
    costU u0 u1 u2 p0 m0 p1 m1 p2 m2 =
      localCost (b2n p0 + b2n m0) (b2n p1 + b2n m1) (b2n p2 + b2n m2) := by
  decide

/-- The matrix with rows `uv u0, uv u1, uv u2`. -/
def mk (u0 u1 u2 : Fin 6) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![uv u0, uv u1, uv u2]

theorem mk_rot (u0 u1 u2 : Fin 6) (h : good u0 u1 u2 = true) : IsRotation (mk u0 u1 u2) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h00, h11⟩, h22⟩, h01⟩, h02⟩, h12⟩, hd⟩ := h
  have h10 : dotU u1 u0 = 0 := by rw [← h01]; unfold dotU; ring
  have h20 : dotU u2 u0 = 0 := by rw [← h02]; unfold dotU; ring
  have h21 : dotU u2 u1 = 0 := by rw [← h12]; unfold dotU; ring
  have hMM : mk u0 u1 u2 * (mk u0 u1 u2)ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, mk] <;>
      simp only [dotU] at h00 h11 h22 h01 h02 h12 h10 h20 h21 <;> linarith
  refine ⟨mul_eq_one_comm.mp hMM, ?_⟩
  rw [Matrix.det_fin_three]
  simpa [mk, det3] using hd

theorem rows (M : Matrix (Fin 3) (Fin 3) ℤ) (h : IsRotation M) :
    ∃ u0 u1 u2 : Fin 6, (fun i => M 0 i) = uv u0 ∧ (fun i => M 1 i) = uv u1 ∧
      (fun i => M 2 i) = uv u2 ∧ axU u0 ≠ axU u1 ∧ axU u0 ≠ axU u2 ∧ axU u1 ≠ axU u2 := by
  have h2 : M * Mᵀ = 1 := mul_eq_one_comm.mp h.1
  have e : ∀ i j, M i 0 * M j 0 + M i 1 * M j 1 + M i 2 * M j 2 = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
    intro i j
    rw [← h2]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have row : ∀ i, ∃ u : Fin 6, (fun j => M i j) = uv u := by
    intro i
    obtain ⟨u, hu⟩ := unit_row (M i 0) (M i 1) (M i 2) (by simpa using e i i)
    refine ⟨u, ?_⟩
    funext j
    fin_cases j
    · exact congrFun hu 0
    · exact congrFun hu 1
    · exact congrFun hu 2
  obtain ⟨u0, hu0⟩ := row 0
  obtain ⟨u1, hu1⟩ := row 1
  obtain ⟨u2, hu2⟩ := row 2
  have dot : ∀ i i' : Fin 3, ∀ v v' : Fin 6, (fun j => M i j) = uv v → (fun j => M i' j) = uv v' →
      i ≠ i' → axU v ≠ axU v' := by
    intro i i' v v' hv hv' hii
    apply dot_ax
    have := e i i'
    rw [Matrix.one_apply_ne hii] at this
    unfold dotU
    rw [← congrFun hv 0, ← congrFun hv 1, ← congrFun hv 2, ← congrFun hv' 0, ← congrFun hv' 1,
      ← congrFun hv' 2]
    exact this
  exact ⟨u0, u1, u2, hu0, hu1, hu2, dot 0 1 _ _ hu0 hu1 (by decide),
    dot 0 2 _ _ hu0 hu2 (by decide), dot 1 2 _ _ hu1 hu2 (by decide)⟩

theorem sum_dirs (f : Cell → ℕ) :
    ∑ d ∈ dirs, f d = f (dx 1) + f (dx (-1)) + f (dy 1) + f (dy (-1)) + f (dz 1) + f (dz (-1)) := by
  simp [dirs, dx, dy, dz, Finset.sum_insert]
  ring

theorem mv (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Mᵀ *ᵥ dirVec (dx 1) = (fun i => M 0 i) ∧ Mᵀ *ᵥ dirVec (dx (-1)) = -(fun i => M 0 i) ∧
    Mᵀ *ᵥ dirVec (dy 1) = (fun i => M 1 i) ∧ Mᵀ *ᵥ dirVec (dy (-1)) = -(fun i => M 1 i) ∧
    Mᵀ *ᵥ dirVec (dz 1) = (fun i => M 2 i) ∧ Mᵀ *ᵥ dirVec (dz (-1)) = -(fun i => M 2 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dirVec, dx, dy, dz]

/-- The exposure flag of the face of `u` in direction `d`. -/
def fl (S : Finset Cell) (u d : Cell) : Bool := decide (u + d ∉ S)

theorem bare_fl (S : Finset Cell) (u d : Cell) : bare S u d = b2n (fl S u d) := by
  unfold bare b2n fl; by_cases h : u + d ∈ S <;> simp [h]

theorem term (S : Finset Cell) (u d : Cell) (v : Fin 6) :
    (if u + d ∈ S then 0 else pip (uv v)) = if fl S u d then pipU v else 0 := by
  unfold fl; by_cases h : u + d ∈ S <;> simp [h, pip_uv]

theorem local_eq (S : Finset Cell) (u : Cell) (M : Matrix (Fin 3) (Fin 3) ℤ) (u0 u1 u2 : Fin 6)
    (h0 : (fun i => M 0 i) = uv u0) (h1 : (fun i => M 1 i) = uv u1)
    (h2 : (fun i => M 2 i) = uv u2) :
    (∑ d ∈ dirs, if u + d ∈ S then 0 else pip (Mᵀ *ᵥ dirVec d)) =
      costU u0 u1 u2 (fl S u (dx 1)) (fl S u (dx (-1))) (fl S u (dy 1)) (fl S u (dy (-1)))
        (fl S u (dz 1)) (fl S u (dz (-1))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := mv M
  rw [sum_dirs]
  simp only [e1, e2, e3, e4, e5, e6, h0, h1, h2, neg_uv, term, costU]

theorem local_cost_fl (S : Finset Cell) (u : Cell) :
    localCost (bare S u (dx 1) + bare S u (dx (-1))) (bare S u (dy 1) + bare S u (dy (-1)))
        (bare S u (dz 1) + bare S u (dz (-1))) =
      localCost (b2n (fl S u (dx 1)) + b2n (fl S u (dx (-1))))
        (b2n (fl S u (dy 1)) + b2n (fl S u (dy (-1))))
        (b2n (fl S u (dz 1)) + b2n (fl S u (dz (-1)))) := by
  simp only [bare_fl]

theorem die_lower (S : Finset Cell) (u : Cell) (M : Matrix (Fin 3) (Fin 3) ℤ) (hM : IsRotation M) :
    localCost (bare S u (dx 1) + bare S u (dx (-1))) (bare S u (dy 1) + bare S u (dy (-1)))
        (bare S u (dz 1) + bare S u (dz (-1))) ≤
      ∑ d ∈ dirs, if u + d ∈ S then 0 else pip (Mᵀ *ᵥ dirVec d) := by
  obtain ⟨u0, u1, u2, h0, h1, h2, a01, a02, a12⟩ := rows M hM
  rw [local_eq S u M u0 u1 u2 h0 h1 h2, local_cost_fl]
  exact lower u0 u1 u2 a01 a02 a12 _ _ _ _ _ _

theorem die_exact (S : Finset Cell) (u : Cell) : ∃ M : Matrix (Fin 3) (Fin 3) ℤ, IsRotation M ∧
    (∑ d ∈ dirs, if u + d ∈ S then 0 else pip (Mᵀ *ᵥ dirVec d)) =
    localCost (bare S u (dx 1) + bare S u (dx (-1))) (bare S u (dy 1) + bare S u (dy (-1)))
        (bare S u (dz 1) + bare S u (dz (-1))) := by
  obtain ⟨u0, u1, u2, hg, hc⟩ := upper (fl S u (dx 1)) (fl S u (dx (-1))) (fl S u (dy 1))
    (fl S u (dy (-1))) (fl S u (dz 1)) (fl S u (dz (-1)))
  refine ⟨mk u0 u1 u2, mk_rot u0 u1 u2 hg, ?_⟩
  rw [local_eq S u (mk u0 u1 u2) u0 u1 u2 rfl rfl rfl, local_cost_fl, hc]

theorem score_le (S : Finset Cell) (R : Cell → Matrix (Fin 3) (Fin 3) ℤ)
    (hR : ∀ u ∈ S, IsRotation (R u)) : score S ≤ visiblePips S R :=
  Finset.sum_le_sum fun u hu => die_lower S u (R u) (hR u hu)

theorem score_attained (S : Finset Cell) : ∃ R : Cell → Matrix (Fin 3) (Fin 3) ℤ,
    (∀ u ∈ S, IsRotation (R u)) ∧ visiblePips S R = score S := by
  choose R hR hE using die_exact S
  exact ⟨R, fun u _ => hR u, Finset.sum_congr rfl fun u _ => hE u⟩

theorem real_main : ∀ k : ℕ, 1 < k →
    IsLeast {s : ℕ | ∃ S : Finset Cell, S.card = k^3 ∧ connected S ∧
        ∃ R : Cell → Matrix (Fin 3) (Fin 3) ℤ, (∀ u ∈ S, IsRotation (R u)) ∧
          visiblePips S R = s}
      (6*(k+2)*k) := by
  intro k hk
  obtain ⟨⟨S, hS, hc, hs⟩, hlow⟩ := parent_main k hk
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hE⟩ := score_attained S
    exact ⟨S, hS, hc, R, hR, hE.trans hs⟩
  · rintro _ ⟨S, hS, hc, R, hR, rfl⟩
    exact (hlow ⟨S, hS, hc, rfl⟩).trans (score_le S R hR)

end A363609c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363609_c2.main :=
  ⟨A363609c2Proof.parent_main, A363609c2Proof.real_main⟩
