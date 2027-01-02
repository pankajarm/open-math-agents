import OMAStatements.S_arxiv_2104_09401_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_2104_09401_c2 Finset

private theorem box (x : Bridge) (m : ℕ) (l r u v : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (r-l)*(v-u)*(x.g (min l u)*(1-x.g (max r v))) ≤ block x m l r u v ∧
    0 ≤ block x m l r u v := by
  have point (a b : ℝ) (hab : a ≤ b) (i : ℕ) (hi : i ∈ range (m+1)) :
      a ≤ mid a b m i ∧ mid a b m i ≤ b := by
    have h : (i:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hp : (0:ℝ) < m+1 := by positivity
    unfold mid
    constructor
    · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hab)
        (by positivity)) hp.le)
    · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hab)
  have bound (a : ℝ) (f : ℕ → ℝ) (hf : ∀ i ∈ range (m+1), a ≤ f i) : a ≤ avg m f := by
    rw [avg, le_div_iff₀ (by positivity),mul_comm]
    have h := sum_le_sum hf
    rwa [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  have h₁ : 0 ≤ min l u := le_min hl hu
  have h₂ : max r v ≤ 1 := max_le hr hv
  have h₃ : min l u ≤ max r v := (min_le_left _ _).trans (hlr.trans (le_max_left _ _))
  have hmin := x.mono.monotoneOn (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    ⟨h₁,h₃.trans h₂⟩ h₁
  have hmax := x.mono.monotoneOn (show max r v ∈ Set.Icc (0:ℝ) 1 from ⟨h₁.trans h₃,h₂⟩)
    ⟨zero_le_one,le_rfl⟩ h₂
  rw [x.zero] at hmin
  rw [x.one] at hmax
  have hprod := mul_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr huv)
  suffices z : (r-l)*(v-u)*(x.g (min l u)*(1-x.g (max r v))) ≤ block x m l r u v from
    ⟨z,(mul_nonneg hprod (mul_nonneg hmin (sub_nonneg.mpr hmax))).trans z⟩
  unfold block
  apply mul_le_mul_of_nonneg_left _ hprod
  apply bound
  intro i hi
  apply bound
  intro j hj
  obtain ⟨a,b⟩ := point l r hlr i hi
  obtain ⟨c,d⟩ := point u v huv j hj
  have h₄ := min_le_min a c
  have h₅ := max_le_max b d
  have h₆ : min (mid l r m i) (mid u v m j) ≤ max (mid l r m i) (mid u v m j) := min_le_max
  have hs := x.mono.monotoneOn ⟨h₁,h₃.trans h₂⟩
    ⟨h₁.trans h₄,h₆.trans (h₅.trans h₂)⟩ h₄
  have ht := x.mono.monotoneOn ⟨(h₁.trans h₄).trans h₆,h₅.trans h₂⟩
    ⟨h₁.trans h₃,h₂⟩ h₅
  exact mul_le_mul hs (sub_le_sub_left ht 1) (sub_nonneg.mpr hmax) (hmin.trans hs)

private theorem omitted (x : Bridge) (m : ℕ) :
    trim x m + (x.a/2)^2 * (x.g (x.a/2)*(1-x.g x.a)) ≤ full x m := by
  have a := x.ha
  have b := x.hab
  have c := x.hb
  have row (l r : ℝ) (h : 0 ≤ l) (e : l ≤ r) (f : r ≤ 1) :
      0 ≤ strip x m l r ∧ block x m l r (x.a/2) x.a ≤ strip x m l r ∧
      block x m l r x.a x.b ≤ strip x m l r := by
    have z := box x m l r 0 (x.a/2) h e f le_rfl (by linarith) (by linarith)
    have p := box x m l r (x.a/2) x.a h e f (by linarith) (by linarith) (by linarith)
    have q := box x m l r x.a x.b h e f a.le b.le c.le
    have y := box x m l r x.b 1 h e f (by linarith) c.le le_rfl
    unfold strip
    exact ⟨by linarith [z.2,p.2,q.2,y.2], by linarith [z.2,q.2,y.2], by linarith [z.2,p.2,y.2]⟩
  have z := (row 0 (x.a/2) le_rfl (by linarith) (by linarith)).1
  have p := (row (x.a/2) x.a (by linarith) (by linarith) (by linarith)).2.1
  have q := (row x.a x.b a.le b.le c.le).2.2
  have y := (row x.b 1 (by linarith) c.le le_rfl).1
  have h := (box x m (x.a/2) x.a (x.a/2) x.a (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)).1
  rw [min_self,max_self,show x.a-x.a/2 = x.a/2 by ring] at h
  unfold full trim
  rw [sq]
  linarith only [h,z,p,q,y]

private theorem gap (x : Bridge) (p t : ℝ) (a : limit (trim x) p) (b : limit (full x) t) :
    p + (x.a/2)^2 * (x.g (x.a/2)*(1-x.g x.a)) ≤ t ∧ p < t := by
  let D := (x.a/2)^2 * (x.g (x.a/2)*(1-x.g x.a))
  have h : p + D ≤ t := by
    by_contra! hc
    have he : 0 < (p+D-t)/3 := by linarith
    obtain ⟨N,hN⟩ := a _ he
    obtain ⟨M,hM⟩ := b _ he
    have u := (abs_lt.mp (hN (N+M) (by omega))).1
    have v := (abs_lt.mp (hM (N+M) (by omega))).2
    have w : trim x (N+M) + D ≤ full x (N+M) := omitted x _
    linarith
  refine ⟨h, ?_⟩
  have u := x.ha
  have v := x.hab.trans x.hb
  have s := x.mono (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    ⟨by linarith,by linarith⟩ (show 0 < x.a/2 by linarith)
  have z := x.mono (show x.a ∈ Set.Icc 0 1 from ⟨u.le,v.le⟩) ⟨zero_le_one,le_rfl⟩ v
  rw [x.zero] at s
  rw [x.one] at z
  have hd : 0 < D := by
    unfold D
    have := sub_pos.mpr z
    positivity
  exact (lt_add_of_pos_right p hd).trans_le h
private theorem better {Φ φ : ℝ → ℝ} (h : law Φ φ) {q : ℝ} (hq : 0 < q)
    (s t : ℝ) (hs : 0 < s) (ht : s < t) : power Φ q s < power Φ q t := by
  have inc (a b c d : ℝ) (ha : 0 ≤ a) (hb : a < b) (hc : b ≤ c)
      (hd : c < d) (he : d-c = b-a) : Φ d-Φ c < Φ b-Φ a := by
    obtain ⟨u,hu,hv,e⟩ := h.2.2 _ _ hb
    obtain ⟨v,hv',_,f⟩ := h.2.2 _ _ hd
    rw [e,f,he]
    exact mul_lt_mul_of_pos_left (h.2.1 _ _ (ha.trans hu.le) (hv.trans_le hc |>.trans hv'))
      (sub_pos.mpr hb)
  have low (a b : ℝ) (ha : 0 < a) (hb : a < b) (hc : b ≤ q) :
      power Φ q a < power Φ q b := by
    have z := inc (q-b) (q-a) (a+q) (b+q) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)
    unfold power
    rw [show a-q = -(q-a) by ring,show b-q = -(q-b) by ring,h.1,h.1]
    linarith
  have high (a b : ℝ) (ha : q ≤ a) (hb : a < b) :
      power Φ q a < power Φ q b := by
    unfold power
    by_cases h' : a+q ≤ b-q
    · have z := inc (a-q) (a+q) (b-q) (b+q) (by linarith) (by linarith)
        h' (by linarith) (by ring)
      linarith
    · have z := inc (a-q) (b-q) (a+q) (b+q) (by linarith) (by linarith)
        (by linarith) (by linarith) (by ring)
      linarith
  rcases le_or_gt t q with hq'|hq'
  · exact low _ _ hs ht hq'
  rcases le_or_gt q s with hq''|hq''
  · exact high _ _ hq'' ht
  exact (low s q hs hq'' le_rfl).trans (high q t le_rfl hq')
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401_c2.main := by
  refine ⟨gap, ?_⟩
  intro J _ _ x w p t h σ τ hs ht he hf
  have hz : σ^2 < τ^2 := by
    rw [he,hf]
    exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
      mul_lt_mul_of_pos_left (gap _ _ _ (h i).2.1 (h i).2.2).2 (h i).1)
  have hy : σ < τ := by nlinarith
  refine ⟨hy, fun Φ φ hl q d hq hd => ?_⟩
  exact better hl hq _ _ (div_pos hd ht) (div_lt_div_of_pos_left hd hs hy)
