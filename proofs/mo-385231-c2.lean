import OMAStatements.S_mo_385231_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_385231_c2

private lemma lip {p : ℝ → ℝ} (hp : Poly p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      |p x| ≤ M ∧ |p y - p x| ≤ M * (y-x) := by
  induction hp with
  | const a =>
    refine ⟨|a|,abs_nonneg _, fun x y hx hy _ => ⟨le_rfl, ?_⟩⟩
    rw [sub_self,abs_zero]
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hy)
  | @add p q _ _ ih ig =>
    obtain ⟨A,hA,h⟩ := ih
    obtain ⟨B,hB,g⟩ := ig
    refine ⟨A+B,add_nonneg hA hB, fun x y hx hy hz => ?_⟩
    obtain ⟨hp,hp'⟩ := h x y hx hy hz
    obtain ⟨hq,hq'⟩ := g x y hx hy hz
    refine ⟨(abs_add_le _ _).trans (add_le_add hp hq), ?_⟩
    rw [show p y+q y-(p x+q x) = (p y-p x)+(q y-q x) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp' hq')
  | @scale c p _ ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨|c| *A,mul_nonneg (abs_nonneg _) hA, fun x y hx hy hz => ?_⟩
    obtain ⟨hp,hp'⟩ := h x y hx hy hz
    rw [abs_mul,← mul_sub,abs_mul,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hp (abs_nonneg _),
      mul_le_mul_of_nonneg_left hp' (abs_nonneg _)⟩
  | @mulX p _ ih =>
    obtain ⟨A,hA,h⟩ := ih
    refine ⟨A+A,add_nonneg hA hA, fun x y hx hy hz => ?_⟩
    obtain ⟨hp,hp'⟩ := h x y hx hy hz
    constructor
    · rw [abs_mul,abs_of_nonneg hx]
      nlinarith
    rw [show y*p y-x*p x = y*(p y-p x)+(y-x)*p x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hx.trans hy),abs_of_nonneg (sub_nonneg.mpr hy)]
    nlinarith [abs_nonneg (p y-p x)]

private lemma order {l r : ℝ} {L} (h : DisjointFamily l r L) : l ≤ r := by
  induction h with
  | nil e => exact e
  | cons a b _ ih => exact a.trans (b.trans ih)

private lemma sumBound {f p V : ℝ → ℝ} {M : ℝ}
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |(p y - f y) - (p x - f x)| ≤ V y - V x)
    (g : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      |p x| ≤ M ∧ |p y - p x| ≤ M * (y-x)) {l r : ℝ} {L}
    (d : DisjointFamily l r L) (hl : 0 ≤ l) (hr : r ≤ 1) :
    variation f L ≤ V r - V l + M * variation id L := by
  induction d with
  | @nil l r hle =>
    simp only [variation]
    linarith [(abs_nonneg _).trans (h _ _ hl hle hr)]
  | @cons l a b r L ha hb hd ih =>
    have br := order hd
    have h0 := hl.trans ha
    have hv := h _ _ h0 hb (br.trans hr)
    have hm := (abs_nonneg _).trans (h _ _ hl ha (hb.trans (br.trans hr)))
    have hp := (g _ _ h0 hb (br.trans hr)).2
    have hk : |f b - f a| ≤ |p b - p a| + |(p b-f b)-(p a-f a)| := by
      rw [show f b-f a = (p b-p a)-((p b-f b)-(p a-f a)) by ring]
      exact abs_sub _ _
    simp only [variation,id_eq,abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [ih (h0.trans hb) hr]

private lemma ac {f : ℝ → ℝ} (h : GraphClosure f) : IsAC f := by
  intro ε he
  obtain ⟨p,V,hp,_,hv,g⟩ := h (ε/2) (by linarith)
  obtain ⟨M,hm,k⟩ := lip hp
  have hu : 0 < M+1 := by linarith
  refine ⟨(ε/2)/(M+1),div_pos (by linarith) hu, fun L d hd => ?_⟩
  have hv0 : 0 ≤ variation id L := by
    clear hd d
    induction L with
    | nil => exact le_rfl
    | cons a l ih => exact add_nonneg (abs_nonneg _) ih
  linarith [sumBound g k d le_rfl le_rfl, (lt_div_iff₀ hu).mp hd]

private noncomputable def walk : ℕ → ℝ → ℝ → ℝ
  | 0, y, _ => |y|
  | n+1, y, x => (1-x)*walk n y x + x*walk n (y+1) x

private lemma polyWalk (n : ℕ) (y : ℝ) : Poly (walk n y) := by
  induction n generalizing y with
  | zero => exact Poly.const _
  | succ n ih =>
    have e : walk (n+1) y =
        fun x => (walk n y x + (-1)*(x*walk n y x)) + x*walk n (y+1) x := by
      funext x
      rw [walk]
      ring
    rw [e]
    exact Poly.add (Poly.add (ih _) (Poly.scale _ (Poly.mulX (ih _)))) (Poly.mulX (ih _))

private lemma ends (n : ℕ) (y : ℝ) : walk n y 0 = |y| ∧ walk n y 1 = |y+n| := by
  induction n generalizing y with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk, zero_mul, sub_self, zero_add, sub_zero, one_mul,
      add_zero, Nat.cast_add, Nat.cast_one, (ih y).1, (ih (y+1)).2]
    simp [show y+1+(n:ℝ) = y+(n+1:ℝ) by ring]

private lemma moments (n : ℕ) (y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    walk n y x ^ 2 ≤ (y+n*x)^2 + n := by
  induction n generalizing y with
  | zero => simp [walk,sq_abs]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left (ih y) (sub_nonneg.mpr hx')
    have h2 := mul_le_mul_of_nonneg_left (ih (y+1)) hx
    have h3 := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx'))
      (sq_nonneg (walk n y x - walk n (y+1) x))
    rw [walk,Nat.cast_succ]
    linarith [sq_nonneg (x-1)]

private lemma avg {a b x M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(1-x)*a+x*b| ≤ M := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr hx')]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left hb hx]

private lemma stepBound (n : ℕ) (y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |walk n (y+1) x - walk n y x| ≤ 1 := by
  induction n generalizing y with
  | zero =>
    rw [walk, walk]
    exact (abs_abs_sub_abs_le _ _).trans (by simp)
  | succ n ih =>
    rw [walk,walk]
    convert avg (ih y) (ih (y+1)) hx hx' using 2
    ring

private lemma walkLip (n : ℕ) (z x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ 1) :
    |walk n z y - walk n z x| ≤ n*(y-x) := by
  induction n generalizing z with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,walk,Nat.cast_succ]
    have e :
        (1-y)*walk n z y + y*walk n (z+1) y - ((1-x)*walk n z x + x*walk n (z+1) x) =
        ((1-y)*(walk n z y - walk n z x) + y*(walk n (z+1) y - walk n (z+1) x))
          + (y-x)*(walk n (z+1) x - walk n z x) := by ring
    rw [e]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith [avg (ih z) (ih (z+1)) (hx.trans hy) hz,
      mul_le_mul_of_nonneg_left (stepBound n z x hx (hy.trans hz)) (sub_nonneg.mpr hy)]

private lemma approximateCorner (a ε : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 < ε) :
    ∃ p : ℝ → ℝ, Poly p ∧ p 0 = a ∧ p 1 = 1-a ∧ p a ≤ ε ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → |p y - p x| ≤ y-x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε^2)
  have hs : 0 < ε^2 := pow_pos he _
  have hn' : 0 < (n:ℝ) := (div_pos one_pos hs).trans hn
  let z := -(n:ℝ)*a
  refine ⟨fun x => (n:ℝ)⁻¹ * walk n z x, Poly.scale _ (polyWalk n z), ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [(ends n z).1]
    dsimp [z]
    rw [abs_mul,abs_neg,abs_of_pos hn',abs_of_nonneg ha,← mul_assoc,inv_mul_cancel₀ hn'.ne',one_mul]
  · dsimp only
    rw [(ends n z).2,show z+n = n*(1-a) by dsimp [z];ring]
    rw [abs_mul,abs_of_pos hn',abs_of_nonneg (sub_nonneg.mpr ha'),← mul_assoc,
      inv_mul_cancel₀ hn'.ne',one_mul]
  · rw [inv_mul_le_iff₀ hn']
    have e := moments n z a ha ha'
    rw [show z+n*a = 0 by dsimp [z]; ring] at e
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ hs).mp hn) hn'
    nlinarith [mul_pos hn' he]
  · intro x y hx hy hz
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hn'),inv_mul_le_iff₀ hn']
    exact walkLip n z x y hx hy hz

private lemma corner (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    GraphClosure (fun x => |x-a|) := by
  intro ε he
  obtain ⟨p,hp,h0,h1,hpa,h⟩ := approximateCorner a (ε/2) ha ha' (by linarith)
  let d := fun x => p x - |x-a|
  have d0 : d 0 = 0 := by simp [d,h0,abs_of_nonneg ha]
  have d1 : d 1 = 0 := by simp [d,h1,abs_of_nonneg (sub_nonneg.mpr ha')]
  have da : d a ≤ ε/2 := by simpa [d] using hpa
  have up (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ a) : d x ≤ d y := by
    dsimp [d]
    rw [abs_of_nonpos (sub_nonpos.mpr (hy.trans hz)),abs_of_nonpos (sub_nonpos.mpr hz)]
    linarith [(abs_le.mp (h _ _ hx hy (hz.trans ha'))).1]
  have down (x y : ℝ) (hx : a ≤ x) (hy : x ≤ y) (hz : y ≤ 1) : d y ≤ d x := by
    dsimp [d]
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.trans hy)),abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [(abs_le.mp (h _ _ (ha.trans hx) hy hz)).2]
  let V := fun x => if x ≤ a then d x else 2*d a - d x
  refine ⟨p,V,hp,?_,?_,?_⟩
  · intro x hx
    change |d x| ≤ ε
    rcases le_total x a with e|e
    · rw [abs_of_nonneg (d0 ▸ up 0 x le_rfl hx.1 e)]
      linarith [up x a hx.1 e le_rfl]
    · rw [abs_of_nonneg (d1 ▸ down x 1 e hx.2 le_rfl)]
      linarith [down a x le_rfl e hx.2]
  · simp only [V,if_pos ha,d0,d1]
    split <;> linarith
  · intro x y hx hy hz
    change |d y - d x| ≤ V y - V x
    dsimp [V]
    by_cases e : y ≤ a
    · rw [if_pos e,if_pos (hy.trans e),abs_of_nonneg (sub_nonneg.mpr (up x y hx hy e))]
    rw [if_neg e]
    by_cases k : x ≤ a
    · rw [if_pos k,abs_le]
      constructor <;> linarith [up x a hx k le_rfl,down a y le_rfl (le_of_not_ge e) hz]
    rw [if_neg k,abs_of_nonpos (sub_nonpos.mpr (down x y (le_of_not_ge k) hy hz))]
    linarith

private lemma combine {f g : ℝ → ℝ} (h : GraphClosure f) (k : GraphClosure g)
    (c : ℝ) : GraphClosure (fun x => f x + c * g x) := by
  intro ε he
  have h0 := abs_nonneg c
  have h1 : 0 < 1+|c| := by linarith
  let δ := ε/(1+|c|)
  have hp : 0 < δ := div_pos he h1
  have ht : δ + |c| * δ = ε := by
    rw [show δ + |c| * δ = δ*(1+|c|) by ring]
    exact div_mul_cancel₀ _ h1.ne'
  obtain ⟨p,V,hp1,hp2,hp3,hp4⟩ := h δ hp
  obtain ⟨q,W,hq1,hq2,hq3,hq4⟩ := k δ hp
  refine ⟨fun x => p x+c*q x,fun x => V x+|c| * W x,
    Poly.add hp1 (Poly.scale _ hq1), ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [show p x+c*q x-(f x+c*g x) = p x-f x+c*(q x-g x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (hp2 x hx) (mul_le_mul_of_nonneg_left (hq2 x hx) h0)).trans_eq ht
  · dsimp only
    linarith [mul_le_mul_of_nonneg_left hq3 h0]
  · intro x y hx hy hz
    dsimp only
    rw [show p y+c*q y-(f y+c*g y)-(p x+c*q x-(f x+c*g x)) =
      (p y-f y-(p x-f x))+c*(q y-g y-(q x-g x)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [hp4 x y hx hy hz,mul_le_mul_of_nonneg_left (hq4 x y hx hy hz) h0]

theorem OMA.solution : type_of% @OMA.S_mo_385231_c2.main := by
  refine ⟨fun _ => ac, ?_⟩
  intro f hf
  induction hf with
  | affine a b =>
    intro ε he
    have hp : Poly (fun x => a+b*x) := by
      simpa only [mul_one] using
        Poly.add (Poly.const a) (Poly.scale b (Poly.mulX (Poly.const 1)))
    refine ⟨_, fun _ => 0, hp, ?_, ?_, ?_⟩
    all_goals simp [he.le]
  | knot a b h h' _ ih =>
    exact combine ih (corner a h h') b
