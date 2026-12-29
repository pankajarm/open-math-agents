import OMAStatements.S_mo_310754_c2

/-
The geometric tail on hitting 2 comes from Postavaru's question and
is explicit in jswiergo's comment on #196404. The energy and the
ratio estimate below are my argument for the general case.

Write D(t) = X(t+1)^2 - a X(t)^2. The recurrence multiplies D by
((2-X(t+1))/X(t+1))^2. After proving eventual trapping in (0,2)
we establish positive lower bounds for X, 2-X and D on a tail.
The storage function then decreases strictly except at (1,1).
A subsequential limit of consecutive triples gives an equality case,
and local stability turns the resulting close pair into convergence.

For r,x,y consecutive terms, t=r/x and u=2-x, y^2 is the convex
combination of x^2+(1-t^2)u^2 and u^2 with weights a and 1-a.
The wall is convex as a function of the square. Its symmetric
quartic correction leaves wall(x)-wall(u) unchanged and makes the
slope as a function of the square regular at zero. The adj term
cancels the first derivative in t at 1. The supporting line estimate
reduces the change in storage to a times changeAt x t.
-/

namespace OMA.P_mo_310754_c2

open Filter Topology

structure Orbit (a : ℝ) (X : ℕ → ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  start : X 0 = 0
  first : 0 < X 1
  step : ∀ t, X (t + 2) = Real.sqrt (a * X (t + 1) ^ 2 +
      (X (t + 1) ^ 2 - a * X t ^ 2) * (2 - X (t + 1)) ^ 2 / X (t + 1) ^ 2)

def D (a : ℝ) (X : ℕ → ℝ) (t : ℕ) := X (t+1)^2 - a * X t ^ 2

variable {a : ℝ} {X : ℕ → ℝ}

theorem initial (h : Orbit a X) : 0 < D a X 0 := by
  simp [D, h.start, sq_pos_of_pos h.first]

theorem update (h : Orbit a X) (t : ℕ) (hd : 0 ≤ D a X t) :
    D a X (t+1) = D a X t * (2-X (t+1))^2 / X (t+1)^2 := by
  have ha := h.pos
  have he : 0 ≤ a * X (t+1)^2 + D a X t * (2-X (t+1))^2 / X (t+1)^2 := by
    positivity
  unfold D at he ⊢
  rw [h.step t, Real.sq_sqrt he, add_sub_cancel_left]

theorem nonneg (h : Orbit a X) (t : ℕ) : 0 ≤ D a X t := by
  induction t with
  | zero => exact (initial h).le
  | succ t ih =>
    rw [update h t ih]
    positivity

theorem positive (h : Orbit a X) (t : ℕ) : 0 < X (t+1) := by
  induction t with
  | zero => exact h.first
  | succ t ih =>
    rw [h.step t, Real.sqrt_pos]
    have hd := nonneg h t
    have ha := h.pos
    change 0 < a * X (t+1)^2 + D a X t * (2-X (t+1))^2 / X (t+1)^2
    positivity

theorem strict (h : Orbit a X) (hn : ∀ k, X k ≠ 2) (t : ℕ) : 0 < D a X t := by
  induction t with
  | zero => exact initial h
  | succ t ih =>
    have hx := positive h t
    have he := sub_ne_zero.mpr (hn (t+1)).symm
    rw [update h t ih.le]
    exact div_pos (mul_pos ih (sq_pos_of_ne_zero he)) (sq_pos_of_pos hx)

theorem delta (h : Orbit a X) (t : ℕ) :
    X (t+2)^2 - X (t+1)^2 =
    a * (X (t+1)^2 - X t^2) + 4 * D a X t * (1-X (t+1)) / X (t+1)^2 := by
  have hd := update h t (nonneg h t)
  have hx := positive h t
  unfold D at hd ⊢
  rw [eq_add_of_sub_eq hd]
  field_simp
  ring

theorem stay (h : Orbit a X) (t : ℕ) (hu : X (t+1) ≤ 2) : X (t+2) < 2 := by
  have hx := positive h t
  have ha := h.pos
  have hd : D a X t ≤ X (t+1)^2 := by
    unfold D
    exact sub_le_self _ (by positivity)
  have he := update h t (nonneg h t)
  have hb : D a X (t+1) ≤ (2-X (t+1))^2 := by
    rw [he, div_le_iff₀ (sq_pos_of_pos hx), mul_comm ((2-X (t+1))^2)]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  unfold D at hb
  have hl := mul_lt_mul_of_pos_right h.lt (sq_pos_of_pos hx)
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hu)]

theorem hit (h : Orbit a X) (k : ℕ) (hk : X k = 2) : Tendsto X atTop (nhds 0) := by
  cases k with
  | zero => rw [h.start] at hk; norm_num at hk
  | succ k =>
    have hd : ∀ j, D a X (k+1+j) = 0 := by
      intro j
      induction j with
      | zero => rw [Nat.add_zero, update h k (nonneg h k), hk]; norm_num
      | succ j ih => rw [← Nat.add_assoc, update h _ (nonneg h _), ih]; simp
    have hx : ∀ j, X (k+1+j) = 2 * (Real.sqrt a)^j := by
      intro j
      induction j with
      | zero => simp [hk]
      | succ j ih =>
        have he := hd j
        have hp := positive h (k+1+j)
        change X (k+1+j+1) ^ 2 - a * X (k+1+j)^2 = 0 at he
        have hu : X (k+1+j+1) = Real.sqrt a * X (k+1+j) := by
          apply (sq_eq_sq₀ hp.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [ih]; positivity))).mp
          rw [mul_pow, Real.sq_sqrt h.pos.le]
          exact sub_eq_zero.mp he
        rw [← Nat.add_assoc, hu, ih, pow_succ]
        ring
    rw [← tendsto_add_atTop_iff_nat (k+1)]
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg a)
      (by rw [Real.sqrt_lt' one_pos]; simpa using h.lt)).const_mul 2
    rw [mul_zero] at hh
    exact hh.congr (fun j => by rw [add_comm j, hx])

theorem limit_value (h : Orbit a X) {l : ℝ} (hl : 0 < l) (ht : Tendsto X atTop (nhds l)) :
    l = 1 := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr ht
  have h2 := (tendsto_add_atTop_iff_nat 2).mpr ht
  have hh := ((tendsto_const_nhds (x := a)).mul (h1.pow 2)).add
    ((((h1.pow 2).sub ((tendsto_const_nhds (x := a)).mul (ht.pow 2))).mul
      (((tendsto_const_nhds (x := (2:ℝ))).sub h1).pow 2)).div (h1.pow 2)
        (pow_ne_zero _ hl.ne'))
  have e : l^2 = a*l^2 + (l^2-a*l^2)*(2-l)^2 / l^2 := by
    apply tendsto_nhds_unique (h2.pow 2)
    apply hh.congr
    intro t
    have he := update h t (nonneg h t)
    unfold D at he
    exact ((eq_add_of_sub_eq he).trans (add_comm _ _)).symm
  have ha := h.lt
  field_simp at e
  have he : (1-a)*(l-1) = 0 := by linear_combination e / 4
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (sub_pos.mpr ha).ne')

theorem rise (h : Orbit a X) (t : ℕ) (hs : X (t+1) ≤ 1) (hd : X t ≤ X (t+1)) :
    X (t+1) ≤ X (t+2) := by
  have ha := h.pos
  have hx := positive h t
  have hy := positive h (t+1)
  have hh := nonneg h t
  have he : 0 ≤ X (t+1)^2 - X t^2 := by
    have hx0 : 0 ≤ X t := by
      cases t with
      | zero => simp [h.start]
      | succ t => exact (positive h t).le
    exact sub_nonneg.mpr (pow_le_pow_left₀ hx0 hd _)
  have hg := delta h t
  have hq : 0 ≤ 4 * D a X t * (1-X (t+1)) / X (t+1)^2 :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs)) (sq_nonneg _)
  nlinarith [mul_nonneg ha.le he]

theorem fall (h : Orbit a X) (t : ℕ) (hs : 1 ≤ X (t+1)) (hd : X (t+1) ≤ X t) :
    X (t+2) ≤ X (t+1) := by
  have ha := h.pos
  have hx := positive h t
  have hy := positive h (t+1)
  have hh := nonneg h t
  have he : X (t+1)^2 - X t^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hx.le hd _)
  have hg := delta h t
  have hq : 4 * D a X t * (1-X (t+1)) / X (t+1)^2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr hs)) (sq_nonneg _)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le he]

theorem below_D (h : Orbit a X) (t : ℕ) (hs : X (t+1) ≤ 1) :
    D a X t ≤ D a X (t+1) := by
  rw [update h t (nonneg h t), le_div_iff₀ (sq_pos_of_pos (positive h t))]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (nonneg h t)

theorem above_D (h : Orbit a X) (t : ℕ) (hs : 1 ≤ X (t+1)) :
    D a X (t+1) ≤ D a X t := by
  rw [update h t (nonneg h t), div_le_iff₀ (sq_pos_of_pos (positive h t))]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (nonneg h t)

theorem lower_tail (h : Orbit a X) (hn : ∀ k, X k ≠ 2) (N : ℕ)
    (hs : ∀ t ≥ N, X (t+1) ≤ 1) : ∃ c : ℝ, 0 < c ∧ ∀ t ≥ N, c ≤ X (t+1) := by
  refine ⟨Real.sqrt (D a X N), Real.sqrt_pos.mpr (strict h hn N), ?_⟩
  intro t ht
  have hd : D a X N ≤ D a X t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (below_D h t (hs t ht))
  have ha := h.pos
  rw [Real.sqrt_le_iff]
  exact ⟨(positive h t).le, hd.trans (sub_le_self _ (by positivity))⟩

theorem upper_tail (h : Orbit a X) (N : ℕ) (hs : ∀ t ≥ N, 1 ≤ X (t+1)) :
    ∃ c : ℝ, ∀ t ≥ N, X (t+1) ≤ c := by
  let B := X (N+1)^2 + D a X N / (1-a)
  have hp := sub_pos.mpr h.lt
  have h0 := nonneg h N
  have h1 : X (N+1)^2 ≤ B := le_add_of_nonneg_right (div_nonneg h0 hp.le)
  have h2 : D a X N ≤ (1-a)*B := by
    have hh : D a X N / (1-a) ≤ B := le_add_of_nonneg_left (sq_nonneg _)
    rw [div_le_iff₀ hp, mul_comm] at hh
    exact hh
  refine ⟨Real.sqrt B, ?_⟩
  intro t ht
  have hb : X (t+1)^2 ≤ B ∧ D a X t ≤ D a X N := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨h1,le_rfl⟩
    | succ t ht ih =>
      have hd := (above_D h t (hs t ht)).trans ih.2
      refine ⟨?_,hd⟩
      unfold D at hd h2
      linarith [mul_le_mul_of_nonneg_left ih.1 h.pos.le]
  exact (Real.le_sqrt (positive h t).le ((sq_nonneg _).trans hb.1)).mpr hb.1

theorem tail_limit (X : ℕ → ℝ) (N : ℕ) (c C : ℝ) (hc : 0 < c)
    (hb : ∀ t ≥ N, c ≤ X t ∧ X t ≤ C)
    (hm : (∀ t ≥ N, X t ≤ X (t+1)) ∨ (∀ t ≥ N, X (t+1) ≤ X t)) :
    ∃ l, 0 < l ∧ Tendsto X atTop (nhds l) := by
  let f := fun t => X (t+N)
  have hh : ∀ t, c ≤ f t ∧ f t ≤ C := fun t => hb _ (by omega)
  have ht : ∃ l, Tendsto f atTop (nhds l) := by
    rcases hm with h | h
    · have hf : Monotone f := monotone_nat_of_le_succ (fun t => by
        simpa [f, Nat.add_right_comm t 1 N] using h (t+N) (by omega))
      exact ⟨_,tendsto_atTop_ciSup hf ⟨C,Set.forall_mem_range.mpr (fun t => (hh t).2)⟩⟩
    · have hf : Antitone f := antitone_nat_of_succ_le (fun t => by
        simpa [f, Nat.add_right_comm t 1 N] using h (t+N) (by omega))
      exact ⟨_,tendsto_atTop_ciInf hf ⟨c,Set.forall_mem_range.mpr (fun t => (hh t).1)⟩⟩
  obtain ⟨l,hl⟩ := ht
  exact ⟨l,hc.trans_le (ge_of_tendsto' hl (fun t => (hh t).1)),
    (tendsto_add_atTop_iff_nat N).mp hl⟩

theorem one_side (h : Orbit a X) (hn : ∀ k, X k ≠ 2) (N : ℕ)
    (hs : (∀ t ≥ N, X (t+1) ≤ 1) ∨ (∀ t ≥ N, 1 ≤ X (t+1))) :
    Tendsto X atTop (nhds 1) := by
  suffices ∃ l, 0 < l ∧ Tendsto X atTop (nhds l) by
    obtain ⟨l,hl,ht⟩ := this
    rw [limit_value h hl ht] at ht
    exact ht
  rcases hs with hs | hs
  · obtain ⟨c,hc,hb⟩ := lower_tail h hn N hs
    by_cases he : ∃ t ≥ N, X t ≤ X (t+1)
    · obtain ⟨t,ht,hx⟩ := he
      apply tail_limit X (t+1) c 1 hc
      · rintro (_|j) hj
        · omega
        · exact ⟨hb j (by omega),hs j (by omega)⟩
      · left
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact rise h t (hs t ht) hx
        | succ j hj ih => exact rise h j (hs j (by omega)) ih
    · apply tail_limit X (N+1) c 1 hc
      · rintro (_|j) hj
        · omega
        · exact ⟨hb j (by omega),hs j (by omega)⟩
      · right
        exact fun t ht => le_of_not_ge (fun e => he ⟨t,by omega,e⟩)
  · obtain ⟨C,hb⟩ := upper_tail h N hs
    by_cases he : ∃ t ≥ N, X (t+1) ≤ X t
    · obtain ⟨t,ht,hx⟩ := he
      apply tail_limit X (t+1) 1 C zero_lt_one
      · rintro (_|j) hj
        · omega
        · exact ⟨hs j (by omega),hb j (by omega)⟩
      · right
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact fall h t (hs t ht) hx
        | succ j hj ih => exact fall h j (hs j (by omega)) ih
    · apply tail_limit X (N+1) 1 C zero_lt_one
      · rintro (_|j) hj
        · omega
        · exact ⟨hs j (by omega),hb j (by omega)⟩
      · left
        exact fun t ht => le_of_not_ge (fun e => he ⟨t,by omega,e⟩)

theorem trapped (h : Orbit a X) (hn : ∀ k, X k ≠ 2) :
    ∃ N, ∀ t ≥ N, 0 < X (t+1) ∧ X (t+1) < 2 := by
  by_cases e : ∃ t, X (t+1) < 2
  · obtain ⟨N,hN⟩ := e
    refine ⟨N,fun t ht => ⟨positive h t,?_⟩⟩
    induction t, ht using Nat.le_induction with
    | base => exact hN
    | succ t ht ih => exact stay h t ih.le
  · have hs : ∀ t ≥ 0, 1 ≤ X (t+1) := fun t _ =>
      one_le_two.trans (le_of_not_gt (fun hx => e ⟨t,hx⟩))
    have ht := one_side h hn 0 (Or.inr hs)
    obtain ⟨t,hx⟩ := ((tendsto_add_atTop_iff_nat 1).mpr ht).eventually (gt_mem_nhds one_lt_two) |>.exists
    exact (e ⟨t,hx⟩).elim

noncomputable def height (a x : ℝ) : ℕ := ⌈(2*x^2)/(1-a)⌉₊

noncomputable def level (a x : ℝ) : ℕ := height a 2 - height a x

theorem room (h : Orbit a X) (t : ℕ) (hu : X (t+1) ≤ 2) :
    (X (t+1) ≤ 1 → X (t+1) / 2 ≤ 2 - X (t+2)) ∧ (1-a) * X (t+1)^2 ≤ 4 * (2-X (t+2)) := by
  have hx := positive h t
  have hy := positive h (t+1)
  have ha := h.pos
  have hd : D a X t ≤ X (t+1)^2 := by unfold D; exact sub_le_self _ (by positivity)
  have he := update h t (nonneg h t)
  have hb : D a X (t+1) ≤ (2-X (t+1))^2 := by
    rw [he, div_le_iff₀ (sq_pos_of_pos hx), mul_comm ((2-X (t+1))^2)]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  unfold D at hb
  have hl := mul_lt_mul_of_pos_right h.lt (sq_pos_of_pos hx)
  change 0 < X (t+2) at hy
  change X (t+2)^2 - a * X (t+1)^2 ≤ (2-X (t+1))^2 at hb
  constructor
  · intro hs
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hs),sq_nonneg (X (t+2)-2)]
  · nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hu),sq_nonneg (X (t+2)-2)]

theorem height_down (h : Orbit a X) (t : ℕ) (hs : 1 ≤ X (t+1))
    (hd : D a X t < (1-a)/2) : height a (X (t+1)) + 1 ≤ height a (X t) := by
  have hb := sub_pos.mpr h.lt
  have ha := h.pos
  have he : X (t+1)^2 + (1-a)/2 ≤ X t^2 := by
    unfold D at hd
    have hl : 1 ≤ X t^2 := by
      by_contra! he
      nlinarith [mul_lt_mul_of_pos_left he ha]
    nlinarith [mul_le_mul_of_nonneg_left hl hb.le]
  unfold height
  have h0 : 0 ≤ 2*X (t+1)^2 / (1-a) := by positivity
  rw [← Nat.ceil_add_one h0]
  apply Nat.ceil_mono
  rw [div_add_one hb.ne', div_le_div_iff_of_pos_right hb]
  linarith

theorem level_step (h : Orbit a X) (t : ℕ) (ht : 0 ≤ X t) (hu : X t ≤ 2)
    (hs : 1 ≤ X (t+1)) (hd : D a X t < (1-a)/2) :
    level a (X t) + 1 ≤ level a (X (t+1)) := by
  have hb := sub_pos.mpr h.lt
  have he := height_down h t hs hd
  have hh : height a (X t) ≤ height a 2 := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) (by norm_num)) hb.le
  unfold level
  omega

theorem seed_step (h : Orbit a X) (t : ℕ) (ht : 0 < t) (hu : X t ≤ 2)
    (hv : X (t+1) ≤ 2) (m : ℝ) (hm : 0 < m) (hm1 : m ≤ (1-a)/2) (hmx : m ≤ X t)
    (hd : (1-a)/32 * m^2 * (((1-a)/8)^2) ^ (level a (X t)) ≤ D a X t) :
    (1-a)/32 * m^2 * (((1-a)/8)^2) ^ (level a (X (t+1))) ≤ D a X (t+1) := by
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  have hx := positive h t
  have hxt := hm.trans_le hmx
  have hp : ((1-a)/8)^2 ≤ 1 := by nlinarith
  have hbase : (1-a)/32 * m^2 * (((1-a)/8)^2) ^ (level a (X (t+1))) ≤
      (1-a)/32 * m^2 := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (a := ((1-a)/8)^2) (sq_nonneg _) hp)
  have hr : (X t ≤ 1 → X t / 2 ≤ 2 - X (t+1)) ∧ (1-a) * X t^2 ≤ 4 * (2-X (t+1)) := by
    cases t with
    | zero => omega
    | succ t => exact room h t hu
  by_cases hs : X (t+1) ≤ 1
  · by_cases hd' : X t ≤ X (t+1)
    · have he : (1-a)*m^2 ≤ D a X t := by
        unfold D
        nlinarith [pow_le_pow_left₀ hm.le hmx 2, pow_le_pow_left₀ hxt.le hd' 2,
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmx 2) hb.le]
      exact hbase.trans ((by linarith [mul_pos hb (sq_pos_of_pos hm)] :
        (1-a)/32 * m^2 ≤ D a X t).trans (below_D h t hs))
    · have hlev : level a (X t) ≤ level a (X (t+1)) := by
        have he : height a (X (t+1)) ≤ height a (X t) := by
          apply Nat.ceil_mono
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (le_of_not_ge hd') 2)
              (by norm_num)) hb.le
        unfold level
        omega
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sq_nonneg _) hp hlev) (by positivity)).trans
          (hd.trans (below_D h t hs))
  have hs' : 1 ≤ X (t+1) := le_of_not_ge hs
  rw [update h t (nonneg h t), le_div_iff₀ (sq_pos_of_pos hx)]
  by_cases hw : (1-a)/2 ≤ D a X t
  · have he : (m/2)^2 ≤ (2-X (t+1))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      by_cases hl : X t ≤ 1
      · linarith [hr.1 hl]
      · nlinarith [hr.2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one (le_of_not_ge hl) 2) hb.le]
    calc
      _ ≤ ((1-a)/32 * m^2) * 2^2 := mul_le_mul hbase
        (pow_le_pow_left₀ hx.le hv _) (sq_nonneg _) (by positivity)
      _ = (1-a)/2 * (m/2)^2 := by ring
      _ ≤ _ := mul_le_mul hw he (sq_nonneg _) (nonneg h t)
  · have hlev := level_step h t hxt.le hu hs' (lt_of_not_ge hw)
    have hprev : 1 ≤ X t := by
      unfold D at hw
      by_contra! he
      nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hxt.le (by decide : 2 ≠ 0)) ha]
    have hg : (1-a)/4 ≤ 2-X (t+1) := by
      nlinarith [hr.2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hprev 2) hb.le]
    have hh : ((1-a)/8)^2 * X (t+1)^2 ≤ (2-X (t+1))^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    calc
      _ ≤ (1-a)/32 * m^2 * (((1-a)/8)^2) ^ (level a (X t)+1) * X (t+1)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (sq_nonneg _) hp hlev) (by positivity)) (sq_nonneg _)
      _ = (1-a)/32 * m^2 * (((1-a)/8)^2) ^ (level a (X t)) *
          (((1-a)/8)^2 * X (t+1)^2) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hd hh (by positivity) (nonneg h t)

theorem past_sq (h : Orbit a X) (t k : ℕ) : a^k * X t^2 ≤ X (t+k)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih h.pos.le).trans (sub_nonneg.mp (nonneg h _))

theorem boost (h : Orbit a X) (t : ℕ) (hs : X (t+1)^2 ≤ 1/4) :
    9 * D a X t ≤ D a X (t+1) := by
  have hx := positive h t
  have hl : X (t+1) ≤ 1/2 := by nlinarith
  rw [update h t (nonneg h t), le_div_iff₀ (sq_pos_of_pos hx),mul_comm 9 (D a X t),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (nonneg h t)

theorem growth (h : Orbit a X) (t k : ℕ) (hs : X (t+k+1)^2 ≤ a^k / 4) :
    9^k * D a X t ≤ D a X (t+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : X (t+k+1)^2 ≤ a^k / 4 := by
      have hp := nonneg h (t+k+1)
      unfold D at hp
      apply le_of_mul_le_mul_left _ h.pos
      rw [← mul_div_assoc, ← pow_succ']
      rw [← Nat.add_assoc] at hs
      linarith
    have hp : a^k ≤ 1 := pow_le_one₀ h.pos.le h.lt.le
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih he) (by norm_num)).trans
      (boost h _ (by linarith))

theorem persist (h : Orbit a X) (hn : ∀ k, X k ≠ 2) :
    ∃ m : ℝ, 0 < m ∧ ∃ N, ∀ t ≥ N, m ≤ X t := by
  obtain ⟨N,hN⟩ := trapped h hn
  let b := 1-a
  let r := (b/8)^2
  let c := b/32 * r^(height a 2)
  have hb : 0 < b := sub_pos.mpr h.lt
  have ha := h.pos
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r b; nlinarith
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ) < 9)
  have hk' : 1 ≤ 9^k*c := (div_lt_iff₀ hc).mp hk |>.le
  let M := N+1
  have hM : 0 < X M := positive h N
  have hd := strict h hn M
  let m := min (b/2) (min (Real.sqrt (D a X M))
    (min (Real.sqrt (a^k / 4)) (Real.sqrt (a^k * X M^2))))
  have hm : 0 < m := by unfold m; positivity
  have hm1 : m ≤ b/2 := min_le_left _ _
  have hm2 : m^2 ≤ D a X M := (Real.le_sqrt hm.le hd.le).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : m^2 ≤ a^k / 4 := (Real.le_sqrt hm.le (by positivity)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hm4 : m^2 ≤ a^k * X M^2 := (Real.le_sqrt hm.le (by positivity)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbound : ∀ t ≥ M, X t ≤ 2 := by
    rintro (_|t) ht
    · omega
    · exact (hN t (by omega)).2.le
  have hseed : ∀ t ≥ M, (∀ j, M ≤ j → j < t → m ≤ X j) →
      c*m^2 ≤ D a X t := by
    intro t ht hh
    have hl : b/32 * m^2 * r^(level a (X t)) ≤ D a X t := by
      induction t, ht using Nat.le_induction with
      | base =>
        have hb1 : b/32 ≤ 1 := by unfold b; linarith
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)).trans
          ((mul_le_of_le_one_left (sq_nonneg _) hb1).trans hm2)
      | succ t ht ih =>
        exact seed_step h t (by omega) (hbound t ht) (hbound _ (by omega))
          m hm hm1 (hh t ht (by omega)) (ih (fun j hj hj' => hh j hj (by omega)))
    unfold c
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr1 (Nat.sub_le _ _)) (by positivity)).trans hl
  refine ⟨m,hm,M,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hx : 0 < X t := by
      cases t with
      | zero => omega
      | succ t => exact positive h t
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide : 2 ≠ 0) hx.le
    by_cases hsmall : t ≤ M+k
    · have he := past_sq h M (t-M)
      rw [Nat.add_sub_of_le ht] at he
      exact hm4.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le h.lt.le
        (by omega : t-M ≤ k)) (sq_nonneg _)).trans he)
    · by_contra! hbad
      let j := t-k-1
      have hj : M ≤ j := by unfold j; omega
      have he : j+k+1 = t := by unfold j; omega
      have hg := growth h j k (by rw [he]; exact hbad.le.trans hm3)
      have hf := hseed j hj (fun u hu hu' => ih u (by omega) hu)
      have hu : D a X (j+k) ≤ X t^2 := by
        unfold D
        rw [he]
        exact sub_le_self _ (by positivity)
      apply hbad.not_ge
      calc
        _ ≤ 9^k*c*m^2 := le_mul_of_one_le_left (sq_nonneg _) hk'
        _ ≤ 9^k * D a X j := by rw [mul_assoc]; gcongr
        _ ≤ _ := hg.trans hu

def energy (a u v : ℝ) :=
  (1+a)*u^2 - 2*a*(3*a-1)*u*v + (a^2*(1+a) + 4*a*(1-a)^2)*v^2

def rate (a : ℝ) := a*(1-a)^2

theorem rate_pos (h : Orbit a X) : 0 < rate a := by
  exact mul_pos h.pos (sq_pos_of_pos (sub_pos.mpr h.lt))

theorem rate_le (h : Orbit a X) : rate a ≤ 1 := by
  unfold rate
  have ha := h.pos
  have hb := h.lt
  nlinarith [mul_le_mul_of_nonneg_left (show (1-a)^2 ≤ 1 by nlinarith) ha.le]

theorem energy_pos (h : Orbit a X) (u v : ℝ) : 0 ≤ energy a u v := by
  have ha := h.pos
  have hb := sub_pos.mpr h.lt
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+a by positivity)
  calc
    0 ≤ ((1+a)*u - a*(3*a-1)*v)^2 + 4*a*(1-a)*(1+a^2)*v^2 := by positivity
    _ = (1+a) * energy a u v := by unfold energy; ring

theorem energy_diff (a u v e : ℝ) :
    energy a ((3*a-1)*u-a*v+e*u) u - energy a u v =
      -4*rate a*(u^2+v^2) +
      (1+a)*e^2*u^2 + 2*(3*a-1)*e*u^2 - 2*a*(1+a)*e*u*v := by
  unfold energy rate
  ring

theorem energy_lower (h : Orbit a X) (u v : ℝ) :
    4*rate a*(u^2+v^2) ≤ energy a u v := by
  have he := energy_diff a u v 0
  have hp := energy_pos h ((3*a-1)*u-a*v) u
  simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  linarith

theorem energy_upper (h : Orbit a X) (u v : ℝ) :
    energy a u v ≤ 12*(u^2+v^2) := by
  have ha := h.pos
  have hb := h.lt
  have hc : |3*a-1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hr := rate_le h
  unfold rate at hr
  have he : a^2*(1+a) ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) (sq_nonneg a)]
  have hx : -2*a*(3*a-1)*u*v ≤ 2*(u^2+v^2) := by
    calc
      _ ≤ |-2*a*(3*a-1)*u*v| := le_abs_self _
      _ = 2*a* |3*a-1| * (|u| * |v|) := by
        rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos (by norm_num : (0:ℝ)<2)]
        ring
      _ ≤ 2*1*2*(|u| * |v|) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]
  unfold energy
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg v),
    mul_le_mul_of_nonneg_right hr (sq_nonneg v),
    mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) (sq_nonneg u)]

theorem energy_drop (h : Orbit a X) (u v e : ℝ) (he : |e| ≤ rate a / 4) :
    energy a ((3*a-1)*u-a*v+e*u) u ≤ (1-rate a/6) * energy a u v := by
  have ha := h.pos
  have hb := h.lt
  have hr := rate_pos h
  have hr1 := rate_le h
  have hc : |3*a-1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have h1 : (1+a)*e^2 ≤ rate a/2 := by
    have he1 : |e| ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (show 1+a ≤ 2 by linarith) (sq_nonneg e),
      mul_le_mul_of_nonneg_right he1 (abs_nonneg e),sq_abs e]
  have h2 : 2*(3*a-1)*e ≤ rate a := by
    calc
      _ ≤ |2*(3*a-1)*e| := le_abs_self _
      _ = 2* |3*a-1| * |e| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*2*(rate a/4) := by gcongr
      _ = _ := by ring
  have h3 : -2*a*(1+a)*e*u*v ≤ rate a/2 * (u^2+v^2) := by
    calc
      _ ≤ |-2*a*(1+a)*e*u*v| := le_abs_self _
      _ = 2*a*(1+a)* |e| * (|u| * |v|) := by
        rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos ha,
          abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (show 0 < 1+a by positivity)]
        ring
      _ ≤ 2*1*2*(rate a/4)*(|u| * |v|) := by gcongr; linarith
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left (show 2* |u| * |v| ≤ u^2+v^2 by
          nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v]) hr.le]
  have hd := energy_diff a u v e
  have hf := mul_le_mul_of_nonneg_left (energy_upper h u v) hr.le
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg u),mul_nonneg hr.le (sq_nonneg v)]

def err (X : ℕ → ℝ) (t : ℕ) := X t ^ 2 - 1

noncomputable def coeff (a : ℝ) (X : ℕ → ℝ) (t : ℕ) :=
  2*(1-a) - 4 * D a X t / (X (t+1)^2 * (X (t+1)+1))

theorem err_eq (h : Orbit a X) (t : ℕ) :
    err X (t+2) = (3*a-1)*err X (t+1) - a*err X t + coeff a X t * err X (t+1) := by
  have he := delta h t
  have hx := positive h t
  unfold err coeff
  rw [show X (t+1)^2 - 1 = (X (t+1)-1)*(X (t+1)+1) by ring]
  field_simp
  field_simp at he
  linear_combination he

theorem coeff_bound (h : Orbit a X) (t : ℕ) (hu : |err X (t+1)| ≤ rate a / 100)
    (hv : |err X t| ≤ rate a / 100) : |coeff a X t| ≤ rate a / 4 := by
  have hx := positive h t
  have hr := rate_pos h
  have hr1 := rate_le h
  have ha := h.pos
  have hb := h.lt
  let s := X (t+1)
  let b := 1-a
  let d := rate a / 100
  have hd : 0 < d := by unfold d; positivity
  have hu' : |s^2-1| ≤ d := hu
  have hv' : |X t^2-1| ≤ d := hv
  have hs : 0 < s := hx
  have hs1 : |s-1| ≤ d := by
    rw [abs_le] at hu' ⊢
    constructor <;> nlinarith [mul_nonneg hs.le hd.le]
  have hs2 : s^2 * (s+1) ≥ 1 := by
    have h1 : 1/2 ≤ s := by have := (abs_le.mp hs1).1; unfold d at *; linarith
    have h2 : 3/4 ≤ s^2 := by have := (abs_le.mp hu').1; unfold d at *; linarith
    nlinarith [mul_le_mul h2 (show 3/2 ≤ s+1 by linarith) (by norm_num)
      (sq_nonneg s)]
  have hs3 : s+1 ≤ 3 := by have := (abs_le.mp hs1).2; unfold d at *; linarith
  have hb1 : |b| ≤ 1 := by unfold b; rw [abs_le]; constructor <;> linarith
  have hd1 : |D a X t - b| ≤ 2*d := by
    rw [show D a X t - b = (s^2-1) - a*(X t^2-1) by unfold D s b; ring]
    calc
      _ ≤ |s^2-1| + |a*(X t^2-1)| := abs_sub _ _
      _ ≤ d + 1*d := by rw [abs_mul,abs_of_pos ha]; gcongr
      _ = _ := by ring
  have he : |s^2*(s+1)-2| ≤ 4*d := by
    rw [show s^2*(s+1)-2 = (s^2-1)*(s+1)+(s-1) by ring]
    calc
      _ ≤ |(s^2-1)*(s+1)| + |s-1| := abs_add_le _ _
      _ ≤ d*3 + d := by rw [abs_mul,abs_of_pos (show 0 < s+1 by positivity)]; gcongr
      _ = _ := by ring
  have hf : |2*b*(s^2*(s+1)-2)-4*(D a X t-b)| ≤ 16*d := by
    calc
      _ ≤ |2*b*(s^2*(s+1)-2)| + |4*(D a X t-b)| := abs_sub _ _
      _ ≤ 2*1*(4*d)+4*(2*d) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
          abs_of_pos (by norm_num : (0:ℝ)<4)]
        gcongr
      _ = _ := by ring
  have hpos : 0 < s^2*(s+1) := by positivity
  change |2*b - 4*D a X t / (s^2*(s+1))| ≤ _
  rw [← mul_div_cancel_right₀ (2*b) hpos.ne', ← sub_div, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos]
  rw [show 2*b*(s^2*(s+1)) - 4*D a X t = 2*b*(s^2*(s+1)-2)-4*(D a X t-b) by ring]
  exact hf.trans (by unfold d; nlinarith [mul_le_mul_of_nonneg_left hs2 hr.le])

def potential (a : ℝ) (X : ℕ → ℝ) (t : ℕ) := energy a (err X (t+1)) (err X t)

theorem potential_drop (h : Orbit a X) (t : ℕ)
    (hp : potential a X t ≤ 4*rate a*(rate a/100)^2) :
    potential a X (t+1) ≤ (1-rate a/6)*potential a X t := by
  have hr := rate_pos h
  have hl := energy_lower h (err X (t+1)) (err X t)
  unfold potential at hp
  have hh : err X (t+1)^2 + err X t^2 ≤ (rate a/100)^2 :=
    le_of_mul_le_mul_left (hl.trans hp) (by positivity)
  have hu : |err X (t+1)| ≤ rate a/100 := by
    nlinarith [sq_abs (err X (t+1)),sq_nonneg (err X t)]
  have hv : |err X t| ≤ rate a/100 := by
    nlinarith [sq_abs (err X t),sq_nonneg (err X (t+1))]
  unfold potential
  rw [err_eq h t]
  exact energy_drop h _ _ _ (coeff_bound h t hu hv)

theorem captured (h : Orbit a X) (N : ℕ)
    (hp : potential a X N ≤ 4*rate a*(rate a/100)^2) : Tendsto X atTop (nhds 1) := by
  let q := 1-rate a/6
  have hr := rate_pos h
  have hr1 := rate_le h
  have hq : 0 ≤ q := by unfold q; linarith
  have hq1 : q < 1 := by unfold q; linarith
  have hstep : ∀ t : ℕ, potential a X (t+N) ≤ q^t * potential a X N ∧
      potential a X (t+N) ≤ 4*rate a*(rate a/100)^2 := by
    intro t
    induction t with
    | zero => simpa using hp
    | succ t ih =>
      rw [Nat.add_right_comm, pow_succ', mul_assoc]
      have he := potential_drop h (t+N) ih.2
      have hh := energy_pos h (err X (t+N+1)) (err X (t+N))
      exact ⟨he.trans (mul_le_mul_of_nonneg_left ih.1 hq),
        he.trans ((mul_le_of_le_one_left hh hq1.le).trans ih.2)⟩
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const
    (potential a X N)).div_const (4*rate a)
  rw [zero_mul,zero_div] at hl
  have ht : Tendsto (fun t => err X (t+N)^2) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    · exact fun _ => sq_nonneg _
    · intro t
      apply (le_div_iff₀ (by positivity : 0 < 4*rate a)).mpr
      have he := energy_lower h (err X (t+N+1)) (err X (t+N))
      have hp' := (hstep t).1
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (by positivity : 0 ≤ 4*rate a)).trans (he.trans hp')
  have ht' : Tendsto (fun t => |err X (t+N)|) atTop (nhds 0) := by
    simpa [Real.sqrt_sq_eq_abs] using ht.sqrt
  have ht'' : Tendsto (fun t => X (t+N)^2) atTop (nhds 1) := by
    have hh : Tendsto (fun t => err X (t+N)) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using ht'.neg) ht' (fun _ => neg_abs_le _) (fun _ => le_abs_self _)
    simpa [err] using hh.add_const 1
  rw [← tendsto_add_atTop_iff_nat N]
  have hh := ht''.sqrt
  rw [Real.sqrt_one] at hh
  apply hh.congr
  intro t
  have hx : 0 ≤ X (t+N) := by
    cases j : t+N with
    | zero => simp [h.start]
    | succ k => exact (positive h k).le
  exact Real.sqrt_sq hx

theorem close_pair (h : Orbit a X) (N : ℕ)
    (hu : |err X (N+1)| ≤ (rate a)^2/1000) (hv : |err X N| ≤ (rate a)^2/1000) :
    Tendsto X atTop (nhds 1) := by
  apply captured h N
  have hr := rate_pos h
  have hr1 := rate_le h
  have hu' : err X (N+1)^2 ≤ ((rate a)^2/1000)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv' : err X N^2 ≤ ((rate a)^2/1000)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
  apply (energy_upper h _ _).trans
  nlinarith [mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le 3),pow_nonneg hr.le 3]

theorem persistent_D (h : Orbit a X) (hn : ∀ k, X k ≠ 2) :
    ∃ d : ℝ, 0 < d ∧ ∃ N, ∀ t ≥ N, d ≤ D a X t := by
  obtain ⟨v,hv,M,hM⟩ := persist h hn
  obtain ⟨N,hN⟩ := trapped h hn
  let J := max M (N+1)
  have hj : ∀ t ≥ J, X t ≤ 2 := by
    rintro (_|t) ht
    · unfold J at ht; omega
    · exact (hN t (by unfold J at ht; omega)).2.le
  let m := min v (min ((1-a)/2) (Real.sqrt (D a X J)))
  have hd := strict h hn J
  have hb := sub_pos.mpr h.lt
  have hm : 0 < m := by unfold m; positivity
  have hmv : m ≤ v := min_le_left _ _
  have hm1 : m ≤ (1-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m^2 ≤ D a X J := (Real.le_sqrt hm.le hd.le).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  let r := ((1-a)/8)^2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by have := h.pos; unfold r; nlinarith
  refine ⟨(1-a)/32*m^2*r^(height a 2),by positivity,J,?_⟩
  intro t ht
  have hh : (1-a)/32*m^2*r^(level a (X t)) ≤ D a X t := by
    induction t, ht using Nat.le_induction with
    | base =>
      have hb1 : (1-a)/32 ≤ 1 := by have := h.pos; linarith
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)).trans
        ((mul_le_of_le_one_left (sq_nonneg _) hb1).trans hm2)
    | succ t ht ih =>
      exact seed_step h t (by unfold J at ht; omega) (hj t ht) (hj _ (by omega))
        m hm hm1 (hmv.trans (hM t (by unfold J at ht; omega))) ih
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 (Nat.sub_le _ _))
    (by positivity)).trans hh

theorem compact_tail (h : Orbit a X) (hn : ∀ k, X k ≠ 2) :
    ∃ d : ℝ, 0 < d ∧ ∃ N, ∀ t ≥ N, d ≤ X (t+1) ∧ X (t+1) ≤ 2-d ∧ d ≤ D a X t := by
  obtain ⟨v,hv,M,hM⟩ := persist h hn
  obtain ⟨d,hd,J,hJ⟩ := persistent_D h hn
  obtain ⟨N,hN⟩ := trapped h hn
  have hb := sub_pos.mpr h.lt
  let c := min d (min (v/2) ((1-a)/4))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,max J (max M (N+1)),?_⟩
  intro t ht
  have hl : c ≤ v/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu : c ≤ (1-a)/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by linarith [hM (t+1) (by omega)], ?_, (min_le_left _ _).trans (hJ t (by omega))⟩
  cases t with
  | zero => omega
  | succ t =>
    have hr := room h t (hN t (by omega)).2.le
    by_cases hs : X (t+1) ≤ 1
    · linarith [hr.1 hs,hM (t+1) (by omega)]
    · nlinarith [hr.2, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le_one (le_of_not_ge hs) 2) hb.le]

noncomputable def adj (r : ℝ) :=
  r^2/2 - 3*r + 2*Real.log r + (-8*Real.log r + 20*r - 9*r^2 + 7*r^3/3 - r^4/4)/12

noncomputable def wall (x : ℝ) :=
  -x^2/2 - x - 2*Real.log (2-x) + x^2*(2-x)^2/48

noncomputable def storage (a r x : ℝ) :=
  (x^2-a*r^2) - (1-a)*Real.log (x^2-a*r^2) + 8*a*(r-Real.log r) +
    (wall x+a*adj r)

noncomputable def lag (x t : ℝ) :=
  4*((x-1)*(1-t)^2+2*(1-t+Real.log t)) + adj x - adj (t*x)

noncomputable def gap (a r x y : ℝ) :=
  (1-a)*(2*Real.log (x/(2-x))-4*(x-1)) + a*lag x (r/x) + wall y - wall x

theorem storage_diff {r x y : ℝ} (hr : 0 < r) (hx : 0 < x) (hx2 : x < 2)
    (hd : 0 < x^2-a*r^2)
    (he : y^2-a*x^2 = (x^2-a*r^2)*(2-x)^2/x^2) :
    storage a x y - storage a r x = gap a r x y := by
  have h2 := sub_pos.mpr hx2
  unfold storage gap lag
  rw [div_mul_cancel₀ _ hx.ne']
  rw [he,Real.log_div (by positivity) (by positivity),Real.log_mul hd.ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_div hx.ne' h2.ne',Real.log_div hr.ne' hx.ne']
  push_cast
  field_simp
  ring

def Good (a : ℝ) : Prop :=
  ∀ r x y : ℝ, 0 < r → r < 2 → 0 < x → x < 2 → 0 < y → y < 2 →
    0 < x^2-a*r^2 → y^2-a*x^2 = (x^2-a*r^2)*(2-x)^2/x^2 →
      gap a r x y ≤ 0 ∧ (gap a r x y = 0 → r = 1 ∧ x = 1)

theorem storage_lims {r x : ℝ} {f g : ℕ → ℝ}
    (hr : Tendsto f atTop (nhds r)) (hx : Tendsto g atTop (nhds x))
    (hd : 0 < x^2-a*r^2) (hr0 : 0 < r) (hx2 : x < 2) :
    Tendsto (fun n => storage a (f n) (g n)) atTop (nhds (storage a r x)) := by
  have h1 := (hx.pow 2).sub ((hr.pow 2).const_mul a)
  have h2 := ((tendsto_const_nhds (x := (2:ℝ))).sub hx).log (sub_pos.mpr hx2).ne'
  have h3 := hr.log hr0.ne'
  have h4 := (tendsto_const_nhds (x := (2:ℝ))).sub hx
  have h5 : Tendsto (fun n => wall (g n)) atTop (nhds (wall x)) := by
    unfold wall
    exact (((((hx.pow 2).neg.div_const 2).sub hx).sub (h2.const_mul 2)).add
      (((hx.pow 2).mul (h4.pow 2)).div_const 48))
  have h6 : Tendsto (fun n => adj (f n)) atTop (nhds (adj r)) := by
    unfold adj
    exact ((((hr.pow 2).div_const 2).sub (hr.const_mul 3)).add (h3.const_mul 2)).add
      (((((h3.const_mul (-8)).add (hr.const_mul 20)).sub ((hr.pow 2).const_mul 9)).add
        (((hr.pow 3).const_mul 7).div_const 3)).sub ((hr.pow 4).div_const 4) |>.div_const 12)
  exact ((h1.sub ((h1.log hd.ne').const_mul (1-a))).add
    ((hr.sub h3).const_mul (8*a))).add (h5.add (h6.const_mul a))

theorem storage_bound {r x : ℝ} (ha : 0 < a) (hb : a < 1) (hr : 0 < r) (hr2 : r < 2)
    (hx : 0 < x) (hx2 : x < 2) (hd : 0 < x^2-a*r^2) :
    -50 ≤ storage a r x := by
  have h1 := Real.log_le_sub_one_of_pos hd
  have h2 := Real.log_le_sub_one_of_pos (sub_pos.mpr hx2)
  have h3 := Real.log_le_sub_one_of_pos hr
  have h4 : 0 ≤ x^2-a*r^2-(1-a)*Real.log (x^2-a*r^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb.le),mul_pos ha hd]
  have h5 : -8 ≤ wall x := by
    unfold wall
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (2-x))]
  have h6 : -20 ≤ 8*(r-Real.log r) + adj r := by
    unfold adj
    have h7 : r^2 ≤ 4 := by nlinarith
    have h8 : r^4 ≤ 16 := by nlinarith [mul_le_mul h7 h7 (sq_nonneg r) (by norm_num)]
    nlinarith [pow_nonneg hr.le 3]
  unfold storage
  nlinarith [mul_le_mul_of_nonneg_left h6 ha.le]

theorem global_from_gap (h : Orbit a X) (hn : ∀ k, X k ≠ 2) (hg : Good a) :
    Tendsto X atTop (nhds 1) := by
  obtain ⟨d,hd,N,hN⟩ := compact_tail h hn
  let M := N+1
  let f := fun t => storage a (X (t+M)) (X (t+M+1))
  have hb : ∀ t : ℕ, d ≤ X (t+M) ∧ X (t+M) ≤ 2-d := by
    intro t
    have hh := hN (t+N) (by omega)
    exact ⟨hh.1, hh.2.1⟩
  have hbd : ∀ t : ℕ, d ≤ D a X (t+M) := fun t => (hN _ (by unfold M; omega)).2.2
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro t
    unfold f
    rw [Nat.add_right_comm t 1 M]
    have hr := hb t
    have hx := hb (t+1)
    have hy := hb (t+2)
    rw [Nat.add_right_comm t 1 M] at hx
    rw [Nat.add_right_comm t 2 M] at hy
    have he := update h (t+M) (nonneg h _)
    unfold D at he
    have hp := hd.trans_le (hbd t)
    unfold D at hp
    apply sub_nonpos.mp
    rw [storage_diff (hd.trans_le hr.1) (hd.trans_le hx.1) (by linarith) hp he]
    exact (hg _ _ _ (hd.trans_le hr.1) (by linarith) (hd.trans_le hx.1)
      (by linarith) (hd.trans_le hy.1) (by linarith) hp he).1
  have hlow : BddBelow (Set.range f) := by
    refine ⟨-50,Set.forall_mem_range.mpr ?_⟩
    intro t
    have hr := hb t
    have hx := hb (t+1)
    rw [Nat.add_right_comm t 1 M] at hx
    exact storage_bound h.pos h.lt (hd.trans_le hr.1) (by linarith)
      (hd.trans_le hx.1) (by linarith) (hd.trans_le (hbd t))
  have hlim := tendsto_atTop_ciInf ha hlow
  let seq := fun t : ℕ => (X (t+M), X (t+M+1), X (t+M+2))
  let box := Set.Icc d (2-d)
  have hbox : ∀ t, seq t ∈ box ×ˢ box ×ˢ box := by
    intro t
    have hx := hb (t+1)
    have hy := hb (t+2)
    rw [Nat.add_right_comm t 1 M] at hx
    rw [Nat.add_right_comm t 2 M] at hy
    exact ⟨hb t,hx,hy⟩
  have hc : IsCompact (box ×ˢ box ×ˢ box) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨r,x,y⟩,⟨hr,hx,hy⟩,φ,hφ,hconv⟩ := hc.tendsto_subseq hbox
  have hR : Tendsto (fun t => X (φ t+M)) atTop (nhds r) := by simpa [seq, Function.comp_def] using hconv.fst_nhds
  have hX : Tendsto (fun t => X (φ t+M+1)) atTop (nhds x) := by simpa [seq, Function.comp_def] using hconv.snd_nhds.fst_nhds
  have hY : Tendsto (fun t => X (φ t+M+2)) atTop (nhds y) := by simpa [seq, Function.comp_def] using hconv.snd_nhds.snd_nhds
  have hp : 0 < x^2-a*r^2 := hd.trans_le (ge_of_tendsto'
    ((hX.pow 2).sub ((hR.pow 2).const_mul a)) (fun t => hbd (φ t)))
  have hp' : 0 < y^2-a*x^2 := hd.trans_le (ge_of_tendsto'
    ((hY.pow 2).sub ((hX.pow 2).const_mul a)) (fun t => by
      have ht := hbd (φ t+1)
      rw [Nat.add_right_comm (φ t) 1 M] at ht
      exact ht))
  have hr0 := hd.trans_le hr.1
  have hx0 := hd.trans_le hx.1
  have hy0 := hd.trans_le hy.1
  have hr2 : r < 2 := by linarith [hr.2]
  have hx2 : x < 2 := by linarith [hx.2]
  have hy2 : y < 2 := by linarith [hy.2]
  have he : y^2-a*x^2 = (x^2-a*r^2)*(2-x)^2/x^2 := by
    apply tendsto_nhds_unique ((hY.pow 2).sub ((hX.pow 2).const_mul a))
    have hu := (((hX.pow 2).sub ((hR.pow 2).const_mul a)).mul
      (((tendsto_const_nhds (x := (2:ℝ))).sub hX).pow 2)).div (hX.pow 2)
        (pow_ne_zero _ hx0.ne')
    exact hu.congr (fun t => (update h (φ t+M) (nonneg h _)).symm)
  have h1 := storage_lims hR hX hp hr0 hx2
  have h2 := storage_lims hX hY hp' hx0 hy2
  have e1 := tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop)
  have e2 := tendsto_nhds_unique h2 ((tendsto_add_atTop_iff_nat 1).mpr hlim |>.comp
    hφ.tendsto_atTop |>.congr (fun t => by simp [f,Nat.add_right_comm (φ t) 1 M]))
  have heq := (hg r x y hr0 hr2 hx0 hx2 hy0 hy2 hp he).2 (by
    rw [← storage_diff hr0 hx0 hx2 hp he,e1,e2,sub_self])
  obtain ⟨rfl,rfl⟩ := heq
  have hr' := (hR.pow 2).sub_const 1
  have hx' := (hX.pow 2).sub_const 1
  norm_num at hr' hx'
  have hrate := rate_pos h
  have ht := (hr'.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity : |(0:ℝ)| < (rate a)^2/1000))).and
    (hx'.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity : |(0:ℝ)| < (rate a)^2/1000)))
  obtain ⟨t,ht1,ht2⟩ := ht.exists
  exact close_pair h (φ t+M) ht2.le ht1.le

noncomputable def phi (x : ℝ) := (x-1)/(2*(2-x)) - (x-1)*(2-x)/24

theorem wall_deriv {x : ℝ} (hx : x < 2) :
    HasDerivAt wall (phi x * (2*x)) x := by
  have hu := sub_pos.mpr hx
  have h := hasDerivAt_id' x
  have h1 := (hasDerivAt_const x (2:ℝ)).sub h
  have h2 := (((h.pow 2).neg.div_const 2).sub h).sub ((h1.log hu.ne').const_mul 2)
  have h3 := h2.add (((h.pow 2).mul (h1.pow 2)).div_const 48)
  convert h3 using 1 <;> try rfl
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  unfold phi
  field_simp
  ring

theorem phi_diff {x y : ℝ} (hx : x < 2) (hy : y < 2) :
    (phi y - phi x) * (24*(2-x)*(2-y)) =
      (y-x)*((x+y)*(6+(2-x)*(2-y))-3*x*y) := by
  have hu := sub_pos.mpr hx
  have hv := sub_pos.mpr hy
  unfold phi
  field_simp
  ring

theorem phi_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y < 2) (h : x < y) : phi x < phi y := by
  have hu := sub_pos.mpr (h.trans hy)
  have hv := sub_pos.mpr hy
  have h1 : 0 < (x+y)*(6+(2-x)*(2-y))-3*x*y := by
    nlinarith [mul_nonneg hx hv.le, mul_nonneg (add_nonneg hx (hx.trans h.le)) (mul_nonneg hu.le hv.le)]
  have h2 := mul_pos (sub_pos.mpr h) h1
  rw [← phi_diff (h.trans hy) hy] at h2
  exact sub_pos.mp (pos_of_mul_pos_left h2 (by positivity))

theorem wall_support {x y : ℝ} (hx : 0 ≤ x) (hx2 : x < 2) (hy : 0 ≤ y) (hy2 : y < 2) :
    phi x * (y^2-x^2) ≤ wall y - wall x ∧
    (phi x * (y^2-x^2) = wall y - wall x → y = x) := by
  let f := fun z => wall z - phi x * z^2
  have hd : ∀ z, z < 2 → HasDerivAt f ((phi z - phi x)*(2*z)) z := by
    intro z hz
    have h := (wall_deriv hz).sub (((hasDerivAt_id' z).pow 2).const_mul (phi x))
    convert h using 1 <;> try rfl
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    ring
  have h1 : y ≠ x → f x < f y := by
    intro h
    rcases lt_or_gt_of_ne h with h|h
    · have hh : StrictAntiOn f (Set.Icc y x) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        · exact fun z hz => (hd z (hz.2.trans_lt hx2)).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hd z (hz.2.trans hx2)).deriv]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr (phi_lt (hy.trans hz.1.le) hx2 hz.2))
            (mul_pos (by norm_num) (hy.trans_lt hz.1))
      exact hh ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
    · have hh : StrictMonoOn f (Set.Icc x y) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · exact fun z hz => (hd z (hz.2.trans_lt hy2)).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          rw [(hd z (hz.2.trans hy2)).deriv]
          exact mul_pos (sub_pos.mpr (phi_lt hx (hz.2.trans hy2) hz.1))
            (mul_pos (by norm_num) (hx.trans_lt hz.1))
      exact hh ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  by_cases h : y = x
  · simp [h]
  have hh := h1 h
  unfold f at hh
  constructor
  · linarith
  · intro he
    linarith

-- Extend the wall in the squared variable by its tangent below zero.
noncomputable def curve (s : ℝ) := wall (Real.sqrt s) + phi 0 * (s-(Real.sqrt s)^2)

theorem curve_support {s t : ℝ} (hs : s < 4) (ht : t < 4) :
    phi (Real.sqrt s) * (t-s) ≤ curve t - curve s := by
  have hx := Real.sqrt_nonneg s
  have hy := Real.sqrt_nonneg t
  have hx2 : Real.sqrt s < 2 := by
    by_contra! h
    have hp := Real.sqrt_pos.mp (show 0 < Real.sqrt s by linarith)
    nlinarith [Real.sq_sqrt hp.le]
  have hy2 : Real.sqrt t < 2 := by
    by_contra! h
    have hp := Real.sqrt_pos.mp (show 0 < Real.sqrt t by linarith)
    nlinarith [Real.sq_sqrt hp.le]
  have h := (wall_support hx hx2 hy hy2).1
  unfold curve
  rcases le_total s 0 with h1|h1
  · rw [Real.sqrt_eq_zero_of_nonpos h1] at h ⊢
    linarith
  rw [Real.sq_sqrt h1] at h ⊢
  have h2 : t - (Real.sqrt t)^2 ≤ 0 := by
    rcases le_total 0 t with h'|h'
    · rw [Real.sq_sqrt h']; exact sub_nonpos.mpr le_rfl
    · nlinarith
  have h3 : phi 0 ≤ phi (Real.sqrt s) := by
    rcases hx.eq_or_lt with h'|h'
    · rw [← h']
    · exact (phi_lt le_rfl hx2 h').le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h3) h2]

theorem curve_deriv {s : ℝ} (hs : s < 4) :
    HasDerivAt curve (phi (Real.sqrt s)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Real.sqrt s < 2 := by
    by_contra! h
    have hp := Real.sqrt_pos.mp (show 0 < Real.sqrt s by linarith)
    nlinarith [Real.sq_sqrt hp.le]
  have hp : ContinuousAt (fun t => phi (Real.sqrt t)) s := by
    unfold phi
    have h2 : 2 - Real.sqrt s ≠ 0 := (sub_pos.mpr h1).ne'
    fun_prop (disch := simp [h2])
  have hlim : Tendsto (fun t => phi (Real.sqrt t)) (𝓝[≠] s) (𝓝 (phi (Real.sqrt s))) := hp.continuousWithinAt
  have hconst : Tendsto (fun _ : ℝ => phi (Real.sqrt s)) (𝓝[≠] s) (𝓝 (phi (Real.sqrt s))) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hconst.min hlim : Tendsto (fun t => min (phi (Real.sqrt s)) (phi (Real.sqrt t))) _ _)
    (by simpa using hconst.max hlim : Tendsto (fun t => max (phi (Real.sqrt s)) (phi (Real.sqrt t))) _ _)
  · filter_upwards [(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show t ≠ s from hne) with h|h
    · apply (min_le_right _ _).trans
      rw [le_div_iff_of_neg (sub_neg.mpr h)]
      linarith [curve_support ht hs]
    · exact (min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by
        linarith [curve_support hs ht]))
  · filter_upwards [(eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show t ≠ s from hne) with h|h
    · apply le_trans _ (le_max_left _ _)
      rw [div_le_iff_of_neg (sub_neg.mpr h)]
      linarith [curve_support hs ht]
    · exact ((div_le_iff₀ (sub_pos.mpr h)).mpr (by
        linarith [curve_support ht hs])).trans (le_max_right _ _)

noncomputable def B (x : ℝ) := (x-1)*(2-x)*(1-(2-x)^2/12)

theorem B_eq (x : ℝ) : B x = 2*(2-x)^2*phi x := by
  unfold B phi
  by_cases h : 2-x = 0
  · simp [h]
  field_simp
  ring

theorem adj_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt adj (-B r/r) r := by
  have h := hasDerivAt_id' r
  have h1 := h.log hr.ne'
  have h2 := (((h.pow 2).div_const 2).sub (h.const_mul 3)).add (h1.const_mul 2)
  have h3 := (((((h1.const_mul (-8)).add (h.const_mul 20)).sub ((h.pow 2).const_mul 9)).add
    (((h.pow 3).const_mul 7).div_const 3)).sub ((h.pow 4).div_const 4)).div_const 12
  convert h2.add h3 using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  unfold B
  field_simp
  ring

noncomputable def stepSquare (x t : ℝ) := x^2 + (1-t^2)*(2-x)^2

noncomputable def changeAt (x t : ℝ) := lag x t + curve (stepSquare x t) - wall x

theorem square_lt {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) : stepSquare x t < 4 := by
  unfold stepSquare
  nlinarith [mul_pos hx (sub_pos.mpr hx2), mul_nonneg (sq_nonneg t) (sq_nonneg (2-x))]

theorem change_deriv {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 0 < t) :
    HasDerivAt (changeAt x)
      ((8*(1-t)*(1+t-t*x) + B (t*x) - 2*t^2*(2-x)^2*phi (Real.sqrt (stepSquare x t)))/t) t := by
  have h := hasDerivAt_id' t
  have h1 := (hasDerivAt_const t (1:ℝ)).sub h
  have h2 := ((h1.pow 2).const_mul (x-1)).add ((h1.add (h.log ht.ne')).const_mul 2)
  have h3 := (adj_deriv (mul_pos ht hx)).comp t (h.mul_const x)
  have h4 := (hasDerivAt_const t (x^2)).add
    (((hasDerivAt_const t (1:ℝ)).sub (h.pow 2)).mul_const ((2-x)^2))
  have h5 := (curve_deriv (square_lt (t := t) hx hx2)).comp t h4
  have h6 := (((h2.const_mul 4).add_const (adj x)).sub h3).add h5
  convert h6.sub_const (wall x) using 1 <;> try rfl
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub]
  unfold stepSquare
  field_simp
  ring

theorem phi_bound {x y : ℝ} (hx : 0 ≤ x) (hy : y < 2) (h : x ≤ y) :
    (phi y - phi x) * (24*(2-x)*(2-y)) ≤ (y^2-x^2)*(6+(2-x)*(2-y)) := by
  rw [phi_diff (h.trans_lt hy) hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hx (hx.trans h))]

theorem lag_base {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 0 < t) (hr : t*x < 2) :
    0 < 1+t-t*x ∧ (2-x)^2*(1+t) < 4*(1+t-t*x) ∧
    0 < 8*(1+t-t*x) - 4/3*(1+t-t*x) + t^2*x^3*(7-(1+t)*x)/12 := by
  have h1 : 0 < 4-(1+t)*x := by linarith
  have h2 : (2-x)^2*(1+t) < 4*(1+t-t*x) := by nlinarith [mul_pos hx h1]
  have h3 : 0 < 1+t-t*x := by nlinarith [mul_nonneg (sq_nonneg (2-x)) ht.le]
  refine ⟨h3,h2,?_⟩
  nlinarith [mul_pos (mul_pos (sq_pos_of_pos ht) (pow_pos hx 3)) (show 0 < 7-(1+t)*x by linarith)]

theorem lag_rise {x t y : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 0 < t) (ht1 : t < 1)
    (hr : t*x < 2) (hy : 0 ≤ y) (hy2 : y < 2) (he : y^2 = stepSquare x t) :
    24*t^2*(2-x)^2*(phi y - phi x) < 80*(1-t)*(1+t-t*x) := by
  have hu := sub_pos.mpr hx2
  have hv := sub_pos.mpr hy2
  have hq := sub_pos.mpr ht1
  have ht2 : t^2 ≤ 1 := by nlinarith
  unfold stepSquare at he
  have hyx : x ≤ y := by nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (2-x))]
  have h1 : t^2*(2-x) ≤ 2*(2-y) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2+y by linarith)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hu.le) hv.le,mul_nonneg hx.le hu.le]
  have h2 : t^2*(2-x)*(6+(2-x)*(2-y)) ≤ 16*(2-y) := by
    have h3 : t^2*(2-x)^2 ≤ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg (2-x))]
    nlinarith [mul_le_mul_of_nonneg_right h3 hv.le]
  have h3 := mul_le_mul_of_nonneg_left (phi_bound hx.le hy2 hyx)
    (mul_nonneg (sq_nonneg t) hu.le)
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (2-x)))
  have h5 := mul_lt_mul_of_pos_left (lag_base hx hx2 ht hr).2.1 (mul_pos hq hv)
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith [mul_pos hq (mul_pos hv (lag_base hx hx2 ht hr).1), congrArg (fun z => t^2*(2-x)*z*(6+(2-x)*(2-y))) he]

-- For t > 1 use both bounds on the decrease in the square.
theorem lag_fall_poly {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 1 < t) (hr : t*x < 2)
    {s : ℝ} (hs : s ≤ x^2) (hs' : s ≤ (t^2-1)*(2-x)^2) :
    t^2*(6+(2-x)^2)*s < 80*(t-1)*(1+t-t*x) := by
  have ht0 : 0 < t := by linarith
  have hq := sub_pos.mpr ht
  have hu := sub_pos.mpr hx2
  have h := lag_base hx hx2 ht0 hr
  have h1 : 6+(2-x)^2 ≤ 10 := by nlinarith
  have h2 : 0 < 1+t-t*x := h.1
  have h3 : t^2*(6+(2-x)^2)*s ≤ 10*t^2*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ t^2*(6+(2-x)^2) by positivity),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg t) (sq_nonneg x))]
  have h4 : t^2*(6+(2-x)^2)*s ≤ t^2*(6+(2-x)^2)*((t^2-1)*(2-x)^2) :=
    mul_le_mul_of_nonneg_left hs' (by positivity)
  by_cases ht2 : t^2 ≤ 2
  · have h5 : t^2*(6+(2-x)^2) ≤ 20 := by nlinarith [mul_le_mul ht2 h1 (by positivity) (by norm_num)]
    have h6 : (t^2-1)*(2-x)^2 < 4*(t-1)*(1+t-t*x) := by
      nlinarith [mul_lt_mul_of_pos_left h.2.1 hq]
    linarith only [h4,h6,mul_le_mul_of_nonneg_right h5 (mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (sq_nonneg (2-x)))]
  by_cases ht3 : 7/4 ≤ t
  · have h5 : 10*t^2*x^2 < 40 := by nlinarith [sq_lt_sq₀ (mul_nonneg ht0.le hx.le) (by norm_num) |>.mpr hr]
    have h6 : 1+t-t*x > t-1 := by linarith
    linarith only [h3,h5,mul_lt_mul_of_pos_left h6 hq, sq_nonneg (t-7/4), ht3]
  by_cases hx1 : x ≤ 1
  · have h5 : t^2 < 6*(t-1) := by
      have he : 7/5 < t := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr (lt_of_not_ge ht3))]
    have h6 : 1 ≤ 1+t-t*x := by nlinarith
    linarith only [h3,h5,hq, mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) (sq_nonneg t),
      mul_le_mul_of_nonneg_left h6 hq.le]
  have h5 : t*(2-x) ≤ t := by nlinarith
  have h6 : t*(2-x)*(1+t) < 5 := by
    nlinarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1+t by linarith),
      mul_lt_mul_of_pos_right (lt_of_not_ge ht3) (show 0 < 1+t by linarith)]
  have h7 : t*(2-x) < 2*(1+t-t*x) := by linarith
  have h8 : t^2*(2-x)^2*(1+t) < 10*(1+t-t*x) := by
    linarith only [mul_lt_mul h6 h7.le (mul_pos ht0 hu) (by norm_num)]
  have h9 : 6+(2-x)^2 ≤ 8 := by nlinarith
  have h10 := mul_le_mul_of_nonneg_right h9 (mul_nonneg (sq_nonneg t)
    (mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (sq_nonneg (2-x))))
  linarith only [h4,h10,mul_lt_mul_of_pos_left h8 hq]

theorem lag_fall {x t y : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 1 < t)
    (hr : t*x < 2) (hy : 0 ≤ y) (hyx : y ≤ x) (he : stepSquare x t ≤ y^2) :
    24*t^2*(2-x)^2*(phi x - phi y) < 80*(t-1)*(1+t-t*x) := by
  have hu := sub_pos.mpr hx2
  have hv := sub_pos.mpr (hyx.trans_lt hx2)
  have hs : 0 ≤ x^2-y^2 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx 2)
  have h1 := phi_bound hy hx2 hyx
  have h2 : 24*(2-x)^2*(phi x - phi y) ≤ (x^2-y^2)*(6+(2-x)^2) := by
    apply le_of_mul_le_mul_right _ hv
    nlinarith [mul_le_mul_of_nonneg_right h1 hu.le,
      mul_nonneg hs (sub_nonneg.mpr hyx)]
  have h3 := lag_fall_poly hx hx2 ht hr (show x^2-y^2 ≤ x^2 by nlinarith)
    (show x^2-y^2 ≤ (t^2-1)*(2-x)^2 by unfold stepSquare at he; linarith)
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]

theorem sign_change {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 0 < t) (hr : t*x < 2) :
    (t < 1 → 0 < deriv (changeAt x) t) ∧ (1 < t → deriv (changeAt x) t < 0) := by
  rw [(change_deriv hx hx2 ht).deriv]
  let y := Real.sqrt (stepSquare x t)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have h2 : B (t*x) - t^2*B x =
      (1-t)*(-4/3*(1+t-t*x) + t^2*x^3*(7-(1+t)*x)/12) := by
    unfold B
    ring
  have h3 : 0 < t^2*x^3*(7-(1+t)*x)/12 := by
    have h4 : 0 < 7-(1+t)*x := by linarith
    positivity
  rw [B_eq x] at h2
  constructor
  · intro ht1
    have hs : 0 ≤ stepSquare x t := by
      unfold stepSquare
      nlinarith [mul_nonneg (show 0 ≤ 1-t^2 by nlinarith) (sq_nonneg (2-x))]
    have hy2 : y < 2 := by
      have h5 : y^2 = stepSquare x t := Real.sq_sqrt hs
      nlinarith [square_lt (t := t) hx hx2]
    have h4 := lag_rise hx hx2 ht ht1 hr hy hy2 (Real.sq_sqrt hs)
    apply div_pos _ ht
    change 0 < 8*(1-t)*(1+t-t*x) + B (t*x) - 2*t^2*(2-x)^2*phi y
    linarith [mul_pos (sub_pos.mpr ht1) h3]
  · intro ht1
    have hs : stepSquare x t ≤ y^2 := by
      rcases le_total 0 (stepSquare x t) with h|h
      · exact (Real.sq_sqrt h).symm.le
      · exact h.trans (sq_nonneg _)
    have hyx : y ≤ x := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hx.le, by unfold stepSquare; nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1-t^2 ≤ 0 by nlinarith) (sq_nonneg (2-x))]⟩
    have h4 := lag_fall hx hx2 ht1 hr hy hyx hs
    apply div_neg_of_neg_of_pos _ ht
    change 8*(1-t)*(1+t-t*x) + B (t*x) - 2*t^2*(2-x)^2*phi y < 0
    linarith [mul_pos (sub_pos.mpr ht1) h3]

theorem change_le {x t : ℝ} (hx : 0 < x) (hx2 : x < 2) (ht : 0 < t) (hr : t*x < 2) :
    changeAt x t ≤ 0 ∧ (changeAt x t = 0 → t = 1) := by
  have h0 : changeAt x 1 = 0 := by
    simp [changeAt, lag, stepSquare, curve, Real.sqrt_sq hx.le]
  have h1 : t ≠ 1 → changeAt x t < 0 := by
    intro h
    rcases lt_or_gt_of_ne h with h|h
    · have hm : StrictMonoOn (changeAt x) (Set.Icc t 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        · intro s hs
          exact (change_deriv hx hx2 (ht.trans_le hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact (sign_change hx hx2 (ht.trans hs.1)
            (by nlinarith [mul_lt_mul_of_pos_right hs.2 hx])).1 hs.2
      exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).trans_eq h0
    · have hm : StrictAntiOn (changeAt x) (Set.Icc 1 t) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        · intro s hs
          exact (change_deriv hx hx2 (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact (sign_change hx hx2 (zero_lt_one.trans hs.1)
            ((mul_lt_mul_of_pos_right hs.2 hx).trans hr)).2 hs.1
      exact (hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).trans_eq h0
  by_cases h : t = 1
  · simp [h,h0]
  exact ⟨(h1 h).le,fun e => False.elim ((h1 h).ne e)⟩

-- Equality forces t = 1 and equality in the strict supporting line at u.
theorem gap_good (ha : 0 < a) (hb : a < 1) : Good a := by
  intro r x y hr hr2 hx hx2 hy hy2 _hd he
  have hu := sub_pos.mpr hx2
  have hu2 : 2-x < 2 := by linarith
  have ht := div_pos hr hx
  have ht2 : r/x*x < 2 := by rw [div_mul_cancel₀ _ hx.ne']; exact hr2
  have h1 : y^2 = a*stepSquare x (r/x) + (1-a)*(2-x)^2 := by
    unfold stepSquare
    field_simp at he ⊢
    linarith
  have h2 : curve (y^2) = wall y := by simp [curve,Real.sqrt_sq hy.le]
  have h3 := curve_support (show y^2 < 4 by nlinarith) (square_lt (t := r/x) hx hx2)
  rw [Real.sqrt_sq hy.le,h2] at h3
  have h4 := wall_support hy.le hy2 hu.le hu2
  have h5 : wall (2-x) - wall x = -(2*Real.log (x/(2-x))-4*(x-1)) := by
    unfold wall
    rw [Real.log_div hx.ne' hu.ne',show 2-(2-x) = x by ring]
    ring
  have h5' := congrArg (fun z => (1-a)*z) h5
  have h6 := change_le hx hx2 ht ht2
  have h7 := mul_le_mul_of_nonneg_left h3 ha.le
  have h8 := mul_le_mul_of_nonneg_left h4.1 (sub_nonneg.mpr hb.le)
  have h9 := congrArg (fun z => phi y * z) h1
  have h10 : gap a r x y ≤ a * changeAt x (r/x) := by
    unfold gap changeAt
    linarith
  constructor
  · exact h10.trans (mul_nonpos_of_nonneg_of_nonpos ha.le h6.1)
  · intro hz
    have ht1 : r/x = 1 := h6.2 (by
      by_contra h
      linarith [mul_neg_of_pos_of_neg ha (lt_of_le_of_ne h6.1 h)])
    have e1 : y = 2-x := (h4.2 (by
      unfold gap at hz
      unfold changeAt at h6
      have h11 := mul_nonpos_of_nonneg_of_nonpos ha.le h6.1
      apply le_antisymm h4.1
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
      linarith)).symm
    rw [ht1,e1] at h1
    unfold stepSquare at h1
    have hx1 : x = 1 := by
      by_contra h
      have hp : (2-x)^2 - x^2 ≠ 0 := by intro he'; apply h; linarith
      exact mul_ne_zero ha.ne' hp (by linarith)
    exact ⟨by linarith [(div_eq_iff hx.ne').mp ht1],hx1⟩

end OMA.P_mo_310754_c2

open OMA.P_mo_310754_c2

theorem OMA.solution : type_of% @OMA.S_mo_310754_c2.main := by
  intro a X ha hb h0 h1 he
  have h : Orbit a X := ⟨ha,hb,h0,h1,he⟩
  exact ⟨fun ⟨k,hk⟩ => hit h k hk, fun hn => global_from_gap h hn (gap_good ha hb)⟩




