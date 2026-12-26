import OMAStatements.S_mo_190940
import Mathlib

namespace OMA_H_S
open OMA.S_mo_190940 Set Filter Metric
open scoped Topology

lemma schur (u v : ℂ) : (‖u‖ < 1 ∧ ‖v‖ < 1) ↔ (Complex.normSq (u*v) < 1 ∧
    Complex.normSq ((u+v) - (starRingEnd ℂ) (u+v) * (u*v)) < (1 - Complex.normSq (u*v))^2) := by
  have key : (1 - Complex.normSq (u*v))^2 - Complex.normSq ((u+v) - (starRingEnd ℂ) (u+v) * (u*v))
      = (1 - Complex.normSq u) * (1 - Complex.normSq v) * Complex.normSq (1 - u * (starRingEnd ℂ) v) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h1 : ∀ w : ℂ, ‖w‖ < 1 ↔ Complex.normSq w < 1 := by
    intro w
    rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg w)]
  rw [h1, h1]
  have hu := Complex.normSq_nonneg u
  have hv := Complex.normSq_nonneg v
  constructor
  · rintro ⟨a, b⟩
    have huv : Complex.normSq (u*v) < 1 := by
      rw [map_mul]; nlinarith
    refine ⟨huv, ?_⟩
    have : 0 < Complex.normSq (1 - u * (starRingEnd ℂ) v) := by
      rw [Complex.normSq_pos, sub_ne_zero]
      intro h
      have := congrArg Complex.normSq h
      rw [map_mul, Complex.normSq_conj, map_one] at this
      rw [map_mul] at huv
      linarith
    have := mul_pos (mul_pos (sub_pos.2 a) (sub_pos.2 b)) this
    linarith
  · rintro ⟨a, b⟩
    have h : 0 < (1 - Complex.normSq u) * (1 - Complex.normSq v) := by
      refine pos_of_mul_pos_left (b := Complex.normSq (1 - u * (starRingEnd ℂ) v)) ?_ (Complex.normSq_nonneg _)
      linarith
    rw [map_mul] at a
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨by linarith, by linarith⟩
    · nlinarith

lemma part2 (a s u v : ℂ) (ha : s^2 = a) (h1 : (1+s)*(u+v)=1) (h2 : (1+s)*(u*v)=s) :
    (‖u‖ < 1 ∧ ‖v‖ < 1) ↔ 0 < s.re ∧ 0 < a.re+s.re := by
  have hs : (1+s) ≠ 0 := by
    intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  have hs' : (1 + (starRingEnd ℂ) s) ≠ 0 := by
    intro h; apply hs
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hS : u+v = 1/(1+s) := by rw [eq_div_iff hs, mul_comm]; exact h1
  have hP : u*v = s/(1+s) := by rw [eq_div_iff hs, mul_comm]; exact h2
  have hD : 0 < Complex.normSq (1+s) := Complex.normSq_pos.2 hs
  have e : (u+v) - (starRingEnd ℂ) (u+v) * (u*v)
      = (1 + (starRingEnd ℂ) s - s) / (Complex.normSq (1+s) : ℂ) := by
    rw [hS, hP, Complex.normSq_eq_conj_mul_self]
    simp only [map_div₀, map_add, map_one]
    field_simp
  rw [schur, e, hP, map_div₀, map_div₀, Complex.normSq_ofReal]
  have ar : a.re = s.re^2 - s.im^2 := by
    rw [← ha, sq, Complex.mul_re]; ring
  have n1 : Complex.normSq (1+s) = (1+s.re)^2 + s.im^2 := by
    simp [Complex.normSq_apply]; ring
  have n2 : Complex.normSq s = s.re^2 + s.im^2 := by
    simp [Complex.normSq_apply]; ring
  have n3 : Complex.normSq (1 + (starRingEnd ℂ) s - s) = 1 + 4 * s.im^2 := by
    simp [Complex.normSq_apply]; ring
  rw [n3, ar, div_lt_one hD]
  have e2 : (1 - Complex.normSq s / Complex.normSq (1+s))^2 = (1+2*s.re)^2 / (Complex.normSq (1+s))^2 := by
    rw [one_sub_div hD.ne', div_pow]
    congr 2
    rw [n1, n2]; ring
  rw [e2, ← sq, div_lt_div_iff_of_pos_right (by positivity), n1, n2]
  constructor
  · rintro ⟨p, q⟩
    have hx : 0 < 1 + 2*s.re := by nlinarith
    have : 0 < s.re := by
      by_contra h
      push Not at h
      nlinarith [sq_nonneg s.im]
    exact ⟨this, by nlinarith⟩
  · rintro ⟨p, q⟩
    exact ⟨by nlinarith, by nlinarith⟩

lemma part3 (a s : ℂ) (ha : s^2 = a) :
    (0 < a.re + |s.re| ↔ 0 < a.re ∨ 4*a.re^3*(a.re-1) < a.im^2) := by
  have ar : a.re = s.re^2 - s.im^2 := by
    rw [← ha, sq, Complex.mul_re]; ring
  have ai : a.im = 2 * s.re * s.im := by
    rw [← ha, sq, Complex.mul_im]; ring
  rcases lt_or_ge 0 a.re with h | h
  · exact ⟨fun _ => Or.inl h, fun _ => by positivity⟩
  have hy : s.im^2 = s.re^2 - a.re := by linarith
  have key : a.im^2 - 4*a.re^3*(a.re-1) = 4 * ((s.re^2 - a.re^2) * (s.re^2 + a.re^2 - a.re)) := by
    rw [ai, mul_pow, hy]; ring
  have k2 : 0 < a.re + |s.re| ↔ a.re^2 < s.re^2 := by
    rw [sq_lt_sq, abs_of_nonpos h]
    constructor <;> intro <;> linarith
  rw [k2]
  constructor
  · intro h1
    right
    have : 0 < s.re^2 + a.re^2 - a.re := by nlinarith [sq_nonneg a.re]
    nlinarith [mul_pos (sub_pos.2 h1) this]
  · rintro (h1 | h1)
    · linarith
    by_contra h2
    push Not at h2
    have : 0 ≤ s.re^2 + a.re^2 - a.re := by nlinarith [sq_nonneg a.re, sq_nonneg s.re]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) this]

lemma clear_succ (a : ℂ) (p : ℕ) (x : State) :
    clear a (p+1) x ↔ clear a p x ∧ 1 + ((F a)^[p] x).2 ≠ 0 := by
  unfold clear
  exact Nat.forall_lt_succ_right

lemma clear_add (a : ℂ) (m p : ℕ) (x : State) (h : clear a m x) (h' : clear a p ((F a)^[m] x)) :
    clear a (m+p) x := by
  intro j hj
  rcases lt_or_ge j m with c | c
  · exact h j c
  · have := h' (j-m) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel c] at this

lemma diff (a : ℂ) (x y : State) : ∀ p, clear a p x → clear a p y →
    linearPart a x y (x-y) p = (F a)^[p] x - (F a)^[p] y := by
  intro p
  induction p with
  | zero => intros; rfl
  | succ p ih =>
    intro hx hy
    rw [clear_succ] at hx hy
    simp only [linearPart]
    rw [ih hx.1 hy.1, Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize (F a)^[p] x = X at hx ⊢
    generalize (F a)^[p] y = Y at hy ⊢
    have h1 := hx.2
    have h2 := hy.2
    refine Prod.ext ?_ rfl
    simp only [step, F, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring

lemma smul_lin (a : ℂ) (x y v : State) (t : ℂ) : ∀ p,
    linearPart a x y (t • v) p = t • linearPart a x y v p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [linearPart, ih]
    refine Prod.ext ?_ rfl
    simp only [step, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

lemma contr (a : ℂ) (p : ℕ) (x y : State) (hx : clear a p x) (hy : clear a p y)
    (h : shrinks a p x y) : dist ((F a)^[p] x) ((F a)^[p] y) ≤ dist x y / 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← diff a x y p hx hy]
  rcases eq_or_ne (x-y) 0 with h0 | h0
  · rw [h0]
    have := smul_lin a x y 0 0 p
    simp only [zero_smul] at this
    rw [this]; simp
  have hn : 0 < ‖x-y‖ := norm_pos_iff.2 h0
  have := h (((‖x-y‖ : ℂ))⁻¹ • (x-y)) (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hn.ne'])
  rw [smul_lin, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_eq_div,
    div_lt_iff₀ hn] at this
  linarith

lemma contF (p : ℕ) (a : ℂ) (x : State) (h : clear a p x) :
    ContinuousAt (fun z : ℂ × State => (F z.1)^[p] z.2) (a, x) := by
  induction p with
  | zero => exact continuousAt_snd
  | succ p ih =>
    rw [clear_succ] at h
    have i := ih h.1
    simp only [Function.iterate_succ_apply']
    unfold F at i h ⊢
    refine ContinuousAt.prodMk ?_ i.fst
    exact (continuousAt_fst.add i.fst).div (continuousAt_const.add i.snd) h.2

lemma evclear (p : ℕ) (a : ℂ) (x : State) (h : clear a p x) :
    ∀ᶠ z : ℂ × State in 𝓝 (a, x), clear z.1 p z.2 := by
  induction p with
  | zero => exact Eventually.of_forall fun z j hj => absurd hj (Nat.not_lt_zero _)
  | succ p ih =>
    rw [clear_succ] at h
    have c : ContinuousAt (fun z : ℂ × State => 1 + ((F z.1)^[p] z.2).2) (a, x) :=
      continuousAt_const.add (contF p a x h.1).snd
    filter_upwards [ih h.1, c.eventually_ne h.2] with z h1 h2
    exact (clear_succ _ _ _).2 ⟨h1, h2⟩

abbrev Q := ℂ × State × State × State

lemma contL (p : ℕ) (a : ℂ) (x y v : State) (hx : clear a p x) (hy : clear a p y) :
    ContinuousAt (fun z : Q => linearPart z.1 z.2.1 z.2.2.1 z.2.2.2 p) (a, x, y, v) := by
  induction p with
  | zero => exact continuousAt_snd.snd.snd
  | succ p ih =>
    rw [clear_succ] at hx hy
    have i := ih hx.1 hy.1
    have cx : ContinuousAt (fun z : Q => (F z.1)^[p] z.2.1) (a, x, y, v) :=
      ContinuousAt.comp (x := ((a, x, y, v) : Q)) (f := fun z : Q => (z.1, z.2.1))
        (contF p a x hx.1) (by fun_prop)
    have cy : ContinuousAt (fun z : Q => (F z.1)^[p] z.2.2.1) (a, x, y, v) :=
      ContinuousAt.comp (x := ((a, x, y, v) : Q)) (f := fun z : Q => (z.1, z.2.2.1))
        (contF p a y hy.1) (by fun_prop)
    simp only [linearPart, step, F]
    unfold F at cx cy i hx hy
    refine ContinuousAt.prodMk ?_ i.fst
    refine (i.fst.sub (ContinuousAt.mul ?_ i.snd)).div (continuousAt_const.add cx.snd) hx.2
    exact (continuousAt_fst.add cy.fst).div (continuousAt_const.add cy.snd) hy.2

lemma evshr (p : ℕ) (a : ℂ) (x y : State) (hx : clear a p x) (hy : clear a p y)
    (h : shrinks a p x y) :
    ∀ᶠ z : ℂ × State × State in 𝓝 (a, x, y), shrinks z.1 p z.2.1 z.2.2 := by
  refine (isCompact_closedBall (0:State) 1).eventually_forall_of_forall_eventually
    (x₀ := (a, x, y)) (P := fun z v => ‖linearPart z.1 z.2.1 z.2.2 v p‖ < 1/2) (fun v hv => ?_)
  have c : ContinuousAt (fun w : (ℂ × State × State) × State =>
      ‖linearPart w.1.1 w.1.2.1 w.1.2.2 w.2 p‖) ((a, x, y), v) :=
    (ContinuousAt.comp (x := (((a, x, y), v) : (ℂ × State × State) × State))
      (f := fun w => ((w.1.1, w.1.2.1, w.1.2.2, w.2) : Q))
      (contL p a x y v hx hy) (by fun_prop)).norm
  exact c.eventually_lt_const (h v hv)

lemma opentrap (n p : ℕ) (c : State) (r : ℝ) : IsOpen {a | trap a n p c r} := by
  rw [isOpen_iff_eventually]
  rintro a ⟨hr, hn, hd, hc, hcl, hs⟩
  have mk : Continuous (fun b : ℂ => (b, mark b)) := by unfold mark; fun_prop
  have e1 : ∀ᶠ b in 𝓝 a, clear b n (mark b) := mk.continuousAt.eventually (evclear n a _ hn)
  have e2 : ∀ᶠ b in 𝓝 a, dist ((F b)^[n] (mark b)) c < r := by
    have : ContinuousAt (fun b => (F b)^[n] (mark b)) a :=
      ContinuousAt.comp (x := a) (f := fun b => (b, mark b)) (contF n a _ hn) mk.continuousAt
    exact (this.dist continuousAt_const).eventually_lt_const hd
  have e3 : ∀ᶠ b in 𝓝 a, dist ((F b)^[p] c) c < r/4 := by
    have : ContinuousAt (fun b => (F b)^[p] c) a :=
      ContinuousAt.comp (x := a) (f := fun b => (b, c))
        (contF p a c (hcl c (mem_closedBall_self hr.le))) (by fun_prop)
    exact (this.dist continuousAt_const).eventually_lt_const hc
  have e4 : ∀ᶠ b in 𝓝 a, ∀ x ∈ closedBall c r, clear b p x := by
    refine (isCompact_closedBall c r).eventually_forall_of_forall_eventually (fun x hx => ?_)
    exact evclear p a x (hcl x hx)
  have e5 : ∀ᶠ b in 𝓝 a, ∀ w ∈ closedBall c r ×ˢ closedBall c r, shrinks b p w.1 w.2 := by
    refine ((isCompact_closedBall c r).prod (isCompact_closedBall c r)).eventually_forall_of_forall_eventually
      (fun w hw => ?_)
    exact evshr p a w.1 w.2 (hcl _ hw.1) (hcl _ hw.2) (hs _ hw.1 _ hw.2)
  filter_upwards [e1, e2, e3, e4, e5] with b h1 h2 h3 h4 h5
  exact ⟨hr, h1, h2, h3, h4, fun x hx y hy => h5 (x, y) ⟨hx, hy⟩⟩

lemma openpaint (N : ℕ) : IsOpen (paint N) := by
  have : paint N = ⋃ n, ⋃ (_ : n ≤ N), ⋃ p, ⋃ (_ : p ≤ N), ⋃ (_ : 0 < p), ⋃ c, ⋃ r,
      {a | trap a n p c r} := by
    ext a
    simp only [paint, mem_setOf_eq, mem_iUnion, exists_prop]
  rw [this]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_iUnion fun p => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun c => isOpen_iUnion fun r => opentrap n p c r

lemma mono : Monotone paint := by
  rintro M N h a ⟨n, hn, p, hp, hp0, c, r, t⟩
  exact ⟨n, hn.trans h, p, hp.trans h, hp0, c, r, t⟩

lemma sub1 (N : ℕ) : paint N ⊆ captured := by
  rintro a ⟨n, -, p, -, hp0, c, r, hr, hn, hd, hc, hcl, hs⟩
  let G := (F a)^[p]
  let z : ℕ → State := fun i => G^[i] ((F a)^[n] (mark a))
  have zs : ∀ i, z (i+1) = G (z i) := fun i => Function.iterate_succ_apply' G i _
  have con : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (G x) (G y) ≤ dist x y / 2 :=
    fun x hx y hy => contr a p x y (hcl x hx) (hcl y hy) (hs x hx y hy)
  have cc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have inv : ∀ x ∈ closedBall c r, G x ∈ closedBall c r := by
    intro x hx
    have h1 := con x hx c cc
    have h2 := dist_triangle (G x) (G c) c
    have h3 : dist x c ≤ r := hx
    have h4 : dist (G c) c < r/4 := hc
    rw [mem_closedBall]; linarith
  have zm : ∀ i, z i ∈ closedBall c r := by
    intro i
    induction i with
    | zero => exact le_of_lt hd
    | succ i ih => rw [zs]; exact inv _ ih
  have dz : ∀ i, dist (z i) (z (i+1)) ≤ dist (z 0) (z 1) * (1/2)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := con _ (zm i) _ (zm (i+1))
      rw [← zs, ← zs] at this
      rw [pow_succ]; linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (dist (z 0) (z 1)) (by norm_num) dz)
  have lm : l ∈ closedBall c r := isClosed_closedBall.mem_of_tendsto hl (Eventually.of_forall zm)
  have fx : G l = l := by
    have h1 : Tendsto (fun i => G (z i)) atTop (𝓝 (G l)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h0 := (tendsto_iff_dist_tendsto_zero.1 hl).div_const 2
      rw [zero_div] at h0
      exact squeeze_zero (fun _ => dist_nonneg) (fun i => con _ (zm i) _ lm) h0
    have h2 : Tendsto (fun i => G (z i)) atTop (𝓝 l) := by
      simp only [← zs]
      exact hl.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  exact ⟨n, p, hp0, hn, l, hcl l lm, fx, hs l lm l lm, fun i => hcl _ (zm i), hl⟩

lemma sub2 (a : ℂ) (h : a ∈ captured) : ∃ N, a ∈ paint N := by
  obtain ⟨n, p, hp0, hn, c, hc, fx, hs, hcl, ht⟩ := h
  have e1 : ∀ᶠ x in 𝓝 c, clear a p x :=
    (Continuous.prodMk_right a).continuousAt.eventually (evclear p a c hc)
  have e2 : ∀ᶠ w : State × State in 𝓝 (c, c), shrinks a p w.1 w.2 :=
    (Continuous.prodMk_right a).continuousAt.eventually (evshr p a c c hc hc hs)
  obtain ⟨r1, hr1, b1⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨r2, hr2, b2⟩ := Metric.eventually_nhds_iff.1 e2
  obtain ⟨r, hr, l1, l2⟩ : ∃ r : ℝ, 0 < r ∧ r < r1 ∧ r < r2 := by
    refine ⟨min r1 r2 / 2, by have := lt_min hr1 hr2; linarith, ?_, ?_⟩
    · have := min_le_left r1 r2; linarith
    · have := min_le_right r1 r2; linarith
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.1 ht) r hr).exists
  have it : ∀ j, (F a)^[n + j*p] (mark a) = ((F a)^[p])^[j] ((F a)^[n] (mark a)) := by
    intro j
    rw [add_comm, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
  have cl : ∀ j, clear a (n + j*p) (mark a) := by
    intro j
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      rw [Nat.succ_mul, ← add_assoc]
      exact clear_add a _ _ _ ih (by rw [it]; exact hcl j)
  refine ⟨max (n + i*p) p, n + i*p, le_max_left _ _, p, le_max_right _ _, hp0, c, r, hr, cl i,
    by rw [it]; exact hi, by rw [fx, dist_self]; positivity,
    fun x hx => b1 (lt_of_le_of_lt (mem_closedBall.1 hx) l1), fun x hx y hy => ?_⟩
  have : dist (x, y) (c, c) < r2 := by
    rw [Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (mem_closedBall.1 hx) (mem_closedBall.1 hy)) l2
  exact b2 this

lemma un : (⋃ N, paint N) = captured :=
  Subset.antisymm (iUnion_subset sub1) (fun a h => mem_iUnion.2 (sub2 a h))

lemma ev (x : ℂ) (r : ℝ) : ∀ᶠ N in atTop, mixed (paint N) x r ↔ mixed captured x r := by
  have out : ∀ N z, z ∉ captured → z ∉ paint N := fun N z h h' => h (sub1 N h')
  by_cases h1 : ∃ z ∈ closedBall x r, z ∈ captured
  swap
  · refine Eventually.of_forall fun N => ⟨?_, fun h => absurd h.1 h1⟩
    rintro ⟨⟨z, hz, h⟩, -⟩
    exact absurd ⟨z, hz, sub1 N h⟩ h1
  by_cases h2 : ∃ z ∈ closedBall x r, z ∉ captured
  · obtain ⟨z, hz, h⟩ := h1
    obtain ⟨w, hw, h'⟩ := h2
    obtain ⟨N0, hN⟩ := sub2 z h
    filter_upwards [eventually_ge_atTop N0] with N hN0
    exact ⟨fun _ => ⟨⟨z, hz, h⟩, w, hw, h'⟩,
      fun _ => ⟨⟨z, hz, mono hN0 hN⟩, w, hw, out N w h'⟩⟩
  · have cov : closedBall x r ⊆ ⋃ N, paint N := by
      rw [un]
      intro z hz
      by_contra h
      exact h2 ⟨z, hz, h⟩
    obtain ⟨N0, hN⟩ := (isCompact_closedBall x r).elim_directed_cover paint openpaint cov
      mono.directed_le
    filter_upwards [eventually_ge_atTop N0] with N hN0
    refine ⟨?_, fun h => absurd h.2 h2⟩
    rintro ⟨-, w, hw, h⟩
    exact absurd (mono hN0 (hN hw)) h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_190940.main := by
  open OMA_H_S OMA.S_mo_190940 Set Metric Filter in
  refine ⟨fun a => by simp [F, mark], part2, part3, mono, openpaint, un, fun x r hr => ⟨ev x r, ?_⟩⟩
  have op : IsOpen captured := by
    rw [← un]; exact isOpen_iUnion openpaint
  constructor
  · rintro ⟨z, hz, hf⟩
    rw [mem_ball] at hz
    obtain ⟨s, h1, h2⟩ := exists_between hz
    have s0 : 0 < s := lt_of_le_of_lt dist_nonneg h1
    rw [op.frontier_eq] at hf
    obtain ⟨w, hw, hwc⟩ := mem_closure_iff.1 hf.1 (ball x s) isOpen_ball (mem_ball.2 h1)
    have m : mixed captured x s :=
      ⟨⟨w, ball_subset_closedBall hw, hwc⟩, z, mem_closedBall.2 h1.le, hf.2⟩
    refine ⟨s, s0, h2, ?_⟩
    filter_upwards [ev x s] with N hN
    exact hN.2 m
  · rintro ⟨s, s0, h2, h⟩
    obtain ⟨N, hN, hm⟩ := (h.and (ev x s)).exists
    obtain ⟨⟨z, hz, zc⟩, w, hw, wc⟩ := hm.1 hN
    by_contra hne
    have sub : closedBall x s ⊆ captured ∪ (closure captured)ᶜ := by
      intro q hq
      by_cases hq' : q ∈ captured
      · exact Or.inl hq'
      refine Or.inr fun hc => hne ⟨q, closedBall_subset_ball h2 hq, ?_⟩
      rw [op.frontier_eq]; exact ⟨hc, hq'⟩
    have := (convex_closedBall x s).isPreconnected.subset_left_of_subset_union op
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) sub ⟨z, hz, zc⟩
    exact wc (this hw)
