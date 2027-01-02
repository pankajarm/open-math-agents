import OMAStatements.S_mo_90440_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_90440_c2
namespace RoundGeometry
noncomputable section
variable {n : ℕ}
lemma symm (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma linear (a b : ℝ) (x y z : Vec n) :
    dot (fun i => a*x i + b*y i) z = a*dot x z + b*dot y z := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma rf (x b y : Vec n) : dot (reflect b x) y = 2*dot x b*dot b y - dot x y := by
  simp only [dot, reflect, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma iso {b : Vec n} (hb : dot b b = 1) (x y : Vec n) :
    dot (reflect b x) (reflect b y) = dot x y := by
  rw [rf,symm b (reflect b y),rf,hb,symm x (reflect b y),rf,symm b x,symm y x]
  ring

lemma twice {b : Vec n} (hb : dot b b = 1) (a : Vec n) :
    reflect b (reflect b a) = a := by
  funext i
  change 2 * dot (reflect b a) b * b i - reflect b a i = _
  rw [rf,hb]
  unfold reflect
  ring

lemma center {b a c : Vec n} (ha : dot a a = 1) (hb : dot b b = 1) (hc : dot c c = 1)
    {r : ℝ} (hr : 0 < r) (h : ∀ i, a i + c i = r * b i) : c = reflect b a := by
  have eq : c = fun i => r * b i + (-1) * a i := by
    funext i
    linarith [h i]
  have hb' : dot c b = r - dot a b := by rw [eq,linear,hb];ring
  have ha' : dot c a = r * dot a b - 1 := by rw [eq,linear,ha,symm b a];ring
  have lin := linear r (-1) b a c
  rw [←eq,hc,symm b c,hb',symm a c,ha'] at lin
  have e : r = 2 * dot a b := by
    apply mul_left_cancel₀ hr.ne'
    nlinarith
  rw [eq,e]
  funext i
  simp [reflect, sub_eq_add_neg]

lemma rays {b v : Vec n} (hb : dot b b = 1) (hv : dot v v = 1)
    (hp : dot v b = 0) (s t : ℝ) :
    dot (ray b v s) (ray b v t) = Real.cos (s-t) := by
  unfold ray
  rw [linear, symm b, symm v, linear, linear, hb, hv, hp, symm b v, hp, Real.cos_sub]
  ring

lemma opposite {b v : Vec n} (hb : dot b b = 1) (hp : dot v b = 0) (t : ℝ) :
    reflect b (ray b v (-t)) = ray b v t := by
  funext i
  unfold reflect ray
  rw [linear,hb,hp,Real.cos_neg,Real.sin_neg]
  ring


lemma invert {b a : Vec n} (hb : dot b b = 1) (ha : dot a a = 1)
    (t : ℝ) (ht : Real.cos t = dot a b) (hs : Real.sin t ≠ 0) :
    dot (direction b a t) b = 0 ∧ dot (direction b a t) (direction b a t) = 1 ∧
    ray b (direction b a t) (-t) = a := by
  let v := direction b a t
  have hv : dot v b = 0 := by
    unfold v direction
    rw [linear,hb,←ht]
    field_simp
    ring
  refine ⟨hv,?_,?_⟩
  · have h : dot v a = -Real.sin t := by
      unfold v direction
      rw [linear,ha,symm b a,←ht]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq t]
    change dot (fun i => (Real.cos t / Real.sin t) * b i + (-1 / Real.sin t) * a i) v = 1
    rw [linear,symm b v,symm a v,h,hv]
    field_simp
    ring
  · funext i
    simp only [ray,direction,Real.cos_neg,Real.sin_neg]
    field_simp
    ring
variable {p : ℝ}
lemma pointSq (p x : ℝ) : signed (p/2) x * signed (p/2) x = magnitude p x := by
  have h : magnitude (p/2) x * magnitude (p/2) x = magnitude p x := by
    by_cases hx : x = 0
    · simp [magnitude, hx]
    · simp only [magnitude, if_neg hx, ←Real.exp_add]
      congr 1
      ring
  unfold signed
  split
  · rw [neg_mul_neg,h]
  · exact h

lemma compose (u v : ℝ) (huv : u * v = 1) (x : ℝ) : signed v (signed u x) = x := by
  by_cases hx : x = 0
  · simp [hx,signed,magnitude]
  let y := Real.exp (Real.log |x| * u)
  have hy : 0 < y := Real.exp_pos _
  have he : Real.exp (Real.log y * v) = |x| := by
    rw [show y = Real.exp (Real.log |x| * u) from rfl,Real.log_exp,mul_assoc,huv,
      mul_one,Real.exp_log (abs_pos.mpr hx)]
  have h : magnitude u x = y := if_neg hx
  unfold signed
  rw [h]
  by_cases hlt : x < 0
  · rw [if_pos hlt, if_pos (neg_lt_zero.mpr hy), magnitude, if_neg (neg_ne_zero.mpr hy.ne'),
        abs_neg,abs_of_pos hy,he,abs_of_neg hlt,neg_neg]
  · rw [if_neg hlt, if_neg (not_lt.mpr hy.le),magnitude,if_neg hy.ne',abs_of_pos hy,
        he,abs_of_nonneg (le_of_not_gt hlt)]

lemma toRound (hp : 1 ≤ p) (x : Vec n) : mazur p (back p x) = x := by
  funext i
  have hp0 : p ≠ 0 := by linarith
  exact compose _ _ (by field_simp : 2/p * (p/2) = 1) _

lemma toP (hp : 1 ≤ p) (x : Vec n) : back p (mazur p x) = x := by
  funext i
  have hp0 : p ≠ 0 := by linarith
  exact compose _ _ (by field_simp : p/2 * (2/p) = 1) _

lemma unit (p : ℝ) (x : Vec n) : sphere p x ↔ dot (mazur p x) (mazur p x) = 1 := by
  simp only [sphere,dot,mazur,pointSq]

lemma imageArc (hp : 1 ≤ p) {b v : Vec n}
    (hb : dot (mazur p b) (mazur p b) = 1) (hv : dot v (mazur p b) = 0)
    (t : ℝ) : advance p b (arc p b v (-t)) = arc p b v t := by
  unfold arc advance
  rw [toRound hp,opposite hb hv]

end
end RoundGeometry

open RoundGeometry

theorem OMA.solution : type_of% @OMA.S_mo_90440_c2.main := by
  intro p hp n
  refine ⟨fun x => ⟨toP hp x,toRound hp x,unit p x⟩,?_⟩
  intro b hb
  have bb := (unit p _).mp hb
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold advance
    rw [toRound hp,toRound hp,iso bb]
  · intro v hv hvb
    refine ⟨?_,?_,?_,imageArc hp bb hvb⟩
    · have h : ray (mazur p b) v 0 = mazur p b := by funext i; simp [ray]
      rw [arc,h,toP hp]
    · intro s
      rw [unit,arc,toRound hp,rays bb hv hvb,sub_self,Real.cos_zero]
    · intro s t
      unfold arc
      rw [toRound hp,toRound hp,rays bb hv hvb]
  · intro a ha
    have aa := (unit p _).mp ha
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [unit,advance,toRound hp,iso bb,aa]
    · unfold advance
      rw [toRound hp,twice bb,toP hp]
    · intro h z hz
      constructor
      · intro eq
        refine ⟨2 * dot (mazur p a) (mazur p b),by linarith,?_⟩
        intro i
        rw [eq,advance,toRound hp,reflect]
        ring
      · rintro ⟨r,hr,he⟩
        have eq := center aa bb ((unit _ _).mp hz) hr he
        rw [advance,←eq,toP hp]
    · intro r _ hr hr' t
      exact ⟨Real.arccos_pos.mpr hr', Real.arccos_lt_pi.mpr hr, Real.cos_arccos hr.le hr'.le,
        (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hr') (Real.arccos_lt_pi.mpr hr)).ne'⟩
    · intro t ht hs v
      obtain ⟨hv,hvv,h⟩ := invert bb aa t ht hs
      have hx : arc p b v (-t) = a := by
        unfold arc v
        rw [h,toP hp]
      exact ⟨hvv,hv,hx,(imageArc hp bb hv t).symm.trans (congrArg (advance p b) hx)⟩
