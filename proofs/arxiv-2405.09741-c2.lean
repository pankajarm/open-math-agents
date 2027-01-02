import OMAStatements.S_arxiv_2405_09741_c2

open OMA.S_arxiv_2405_09741_c2
open Filter Set
noncomputable section
private structure Good (L : Law) : Prop where
  const (a : ℝ) : L (fun _ => a) = a
  add (f g : ℕ → ℝ) : L (fun k => f k + g k) = L f + L g
  smul (a : ℝ) (f : ℕ → ℝ) : L (fun k => a * f k) = a * L f
  mono {f g : ℕ → ℝ} : (∀ k, f k ≤ g k) → L f ≤ L g

private def oneAt (j k : ℕ) : ℝ := if k = j then 1 else 0
private def dyad (k : ℕ) : ℝ := 2^k
private def surplus (L : Law) := max (L weight) 0

variable {L : Law}
private lemma Good.next (h : Good L) : Good (step L) := by
  constructor
  · intro a; simp [step, h.const]
  · intro f g
    unfold step
    simp_rw [h.add]
  · intro a f
    unfold step
    simp_rw [h.smul]
  · intro f g hfg
    exact h.mono fun x => h.mono fun y => hfg (x+y-1)

private lemma Good.law {I : Type} [Fintype I] {w : I → ℝ} {p : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1) (X : I → ℕ) (hp : p ∈ Icc 0 1) :
    Good (mix w X p) := by
  constructor
  · intro a
    simp only [mix, ← Finset.sum_mul, hs]
    ring
  · intro f g
    unfold mix
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  · intro a f
    unfold mix
    simp_rw [← mul_assoc, mul_comm _ a, mul_assoc]
    rw [← Finset.mul_sum]
    ring
  · intro f g hfg
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hfg _) (hw i)) hp.1)

private lemma Good.pos (h : Good L) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ L f :=
  (h.const 0).ge.trans (h.mono hf)

private lemma Good.atom (h : Good L) (j : ℕ) : 0 ≤ L (oneAt j) :=
  h.pos fun k => by unfold oneAt; split <;> norm_num

private lemma Good.scaleR (h : Good L) (a : ℝ) (f : ℕ → ℝ) :
    L (fun k => f k * a) = L f * a := by
  rw [show (fun k => f k * a) = fun k => a * f k from funext fun k => mul_comm _ _,
    h.smul, mul_comm]

private lemma Good.mass (h : Good L) (hu : L (oneAt 1) ≤ 1/2) :
    step L (oneAt 1) ≤ 1/2 := by
  have eq (x y : ℕ) : oneAt 1 (x+y-1) =
      oneAt 0 x * oneAt 2 y + oneAt 1 x * oneAt 1 y + oneAt 2 x * oneAt 0 y := by
    unfold oneAt
    split_ifs <;> first | omega | norm_num
  have bound : L (oneAt 0) + L (oneAt 1) + L (oneAt 2) ≤ 1 := by
    rw [← h.add, ← h.add, ← h.const 1]
    apply h.mono
    intro x
    unfold oneAt
    split_ifs <;> first | omega | norm_num
  have p := h.atom 1
  have p0 := h.atom 0
  have p2 := h.atom 2
  have sq := pow_le_pow_left₀ (add_nonneg p0 p2)
    (show L (oneAt 0) + L (oneAt 2) ≤ 1 - L (oneAt 1) by linarith) 2
  unfold step
  simp_rw [eq, h.add, h.smul, h.scaleR]
  nlinarith [sq_nonneg (L (oneAt 0) - L (oneAt 2)), mul_nonneg p (sub_nonneg.mpr hu)]

private lemma Good.balance (h : Good L) : step L weight = L dyad * L weight := by
  have eq (x y : ℕ) :
      weight (x+y-1) = (1/2) * (dyad x * weight y + weight x * dyad y) := by
    by_cases h0 : x + y = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h0
      norm_num [weight, dyad]
    have h1 : 1 ≤ x+y := by omega
    have hp : (2:ℝ)^(x+y-1) * 2 = 2^x * 2^y := by
      rw [← pow_succ, Nat.sub_add_cancel h1, pow_add]
    unfold weight dyad
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one, ← mul_div_cancel_right₀
      ((2:ℝ)^(x+y-1)) (show (2:ℝ) ≠ 0 by norm_num), hp]
    ring
  unfold step
  simp_rw [eq, h.smul, h.add, h.smul, h.scaleR]
  ring

private lemma Good.moment (h : Good L) (hu : L (oneAt 1) ≤ 1/2) :
    L dyad ≤ 9/5 + 3/5 * surplus L := by
  have cmp : L dyad ≤ L (fun k => 8/5 + (2/5) * oneAt 1 k + (3/5) * weight k) := by
    apply h.mono
    intro k
    rcases k with _ | _ | _ | k
    · norm_num [dyad, oneAt, weight]
    · norm_num [dyad, oneAt, weight]
    · norm_num [dyad, oneAt, weight]
    have hh : 1 ≤ 3/5 * (((↑(k+3) : ℝ)) - 1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have pp := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ 2^(k+3) by positivity)
    change dyad (k+3) ≤ 8/5 + 2/5 * oneAt 1 (k+3) + 3/5 * weight (k+3)
    rw [show oneAt 1 (k+3) = 0 from if_neg (by omega)]
    unfold dyad weight
    linarith
  rw [h.add, h.add, h.const, h.smul, h.smul] at cmp
  have hs : L weight ≤ surplus L := le_max_left _ _
  linarith

private lemma Good.small (h : Good L) (hu : L (oneAt 1) ≤ 1/2)
    (hd : surplus L ≤ 1/6) : surplus (step L) ≤ (19/10) * surplus L := by
  have hM : L dyad ≤ 19/10 := by linarith [h.moment hu]
  have hd0 : 0 ≤ surplus L := le_max_right _ _
  unfold surplus at *
  rw [h.balance]
  exact max_le (by
    exact (mul_le_mul_of_nonneg_left (le_max_left (L weight) 0)
      (h.pos (f := dyad) fun k => by unfold dyad; positivity)).trans
      (mul_le_mul_of_nonneg_right hM hd0)) (by positivity)

private lemma Good.nonneg (h : Good L) :
    ∀ n : ℕ, 0 ≤ (step^[n] L) (fun k => (k:ℝ)) / 2^n := by
  intro n
  have it : Good (step^[n] L) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next
  exact div_nonneg (it.pos fun k => Nat.cast_nonneg k) (by positivity)

private lemma Good.lower (h : Good L) : 0 ≤ energy L := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact h.nonneg n

private lemma Good.initial (h : Good L) (n : ℕ) :
    energy L ≤ (step^[n] L) (fun k => (k:ℝ)) / 2^n := by
  refine csInf_le ⟨0, ?_⟩ ⟨n,rfl⟩
  rintro _ ⟨m,rfl⟩
  exact h.nonneg m

private lemma Good.shift (h : Good L) : 2 * energy L ≤ energy (step L) := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨n,rfl⟩
  have hs := h.initial (n+1)
  rw [Function.iterate_succ_apply, pow_succ, ← div_div] at hs
  rw [mul_comm]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hs

private lemma Good.upper (h : Good L) (hu : L (oneAt 1) ≤ 1/2) :
    energy L ≤ 9/5 + 3/5 * surplus L := by
  have e := h.initial 0
  simp only [Function.iterate_zero_apply, pow_zero, div_one] at e
  refine e.trans (le_trans (h.mono (g := dyad) ?_) (h.moment hu))
  intro k
  unfold dyad
  exact_mod_cast (Nat.lt_two_pow_self (n := k)).le

private lemma Good.linearBound (h : Good L) (hu : L (oneAt 1) ≤ 1/2) :
    energy L ≤ 20 * surplus L := by
  have weak (n : ℕ) : energy L ≤ 20 * surplus L + 2 * (1/2)^n := by
    induction n generalizing L with
    | zero =>
      rw [pow_zero]
      linarith [h.upper hu, show 0 ≤ surplus L from le_max_right _ _]
    | succ n ih =>
      by_cases hd : surplus L ≤ 1/6
      · specialize ih h.next (h.mass hu)
        rw [pow_succ]
        linarith [h.shift, h.small hu hd, show 0 ≤ surplus L from le_max_right _ _]
      · linarith [h.upper hu, show 0 ≤ (1/2:ℝ)^(n+1) by positivity]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  linarith [weak n]

private lemma Good.flatten (h : Good L) (hu : L (oneAt 1) ≤ 1/2) (n : ℕ)
    (hd : surplus L * 2^n ≤ 1/6) :
    energy L ≤ 20 * (19/20)^n * surplus L := by
  induction n generalizing L with
  | zero => simpa using h.linearBound hu
  | succ n ih =>
    have hd0 : 0 ≤ surplus L := le_max_right _ _
    have s : surplus L ≤ 1/6 := by
      have ht : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left ht hd0]
    have hnext := h.small hu s
    have hd' : surplus (step L) * 2^n ≤ 1/6 := by
      rw [pow_succ] at hd
      have he : surplus (step L) ≤ 2 * surplus L := by linarith
      linarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ 2^n by positivity)]
    have st := ih h.next (h.mass hu) hd'
    rw [pow_succ]
    linarith [h.shift, mul_le_mul_of_nonneg_left hnext (show (0:ℝ) ≤ (19/20)^n by positivity)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741_c2.main := by
  intro I inst w X hw hs hx pc F
  let D := 1 + ∑ i, w i * weight (X i)
  have hu : 1 ≤ ∑ i, w i * weight (X i) := by
    refine hs.symm.le.trans (Finset.sum_le_sum fun i _ => ?_)
    have xi : (2:ℝ) ≤ X i := by exact_mod_cast hx i
    have hi : 1 ≤ weight (X i) := by
      unfold weight
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
    exact le_mul_of_one_le_right (hw i) hi
  have hD : 1 < D := by unfold D; linarith
  have hD0 : 0 < D := by linarith
  have hp : 0 < pc := one_div_pos.mpr hD0
  have hp' : pc < 1 := (div_lt_iff₀ hD0).mpr (by linarith)
  have hpc : pc * D = 1 := div_mul_cancel₀ _ hD0.ne'
  have bal (p : ℝ) : mix w X p weight = (p - pc) * D := by
    have eq : weight 0 = -1 := by norm_num [weight]
    unfold mix
    rw [eq, sub_mul p, hpc]
    unfold D
    ring
  have hu1 (p : ℝ) : mix w X p (oneAt 1) ≤ 1/2 := by
    have he (i : I) : oneAt 1 (X i) = 0 := if_neg (by have := hx i; omega)
    simp only [mix, he, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num [oneAt]
  have zero : ∀ p ∈ Icc 0 pc, F p = 0 := by
    intro p h
    have ok := Good.law hw hs X (p := p) ⟨h.1,h.2.trans hp'.le⟩
    have low : surplus (mix w X p) = 0 := by
      unfold surplus
      rw [bal, max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) hD0.le)]
    have bound := ok.linearBound (hu1 p)
    rw [low, mul_zero] at bound
    exact le_antisymm bound ok.lower
  refine ⟨hp, hp', zero, ?_⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (20*D) by positivity)
    (show (19/20:ℝ) < 1 by norm_num)
  have hn' := (lt_div_iff₀ (show 0 < 20*D by positivity)).mp hn
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min pc (min (1-pc) ((1/6)/(D * 2^n))), lt_min hp
    (lt_min (sub_pos.mpr hp') (by positivity)), ?_⟩
  intro p hd
  rw [Real.dist_eq, lt_min_iff, lt_min_iff] at hd
  have hp1 : p ∈ Icc 0 1 := by
    constructor
    · linarith [(abs_lt.mp hd.1).1]
    · linarith [(abs_lt.mp hd.2.1).2]
  have ok := Good.law hw hs X hp1
  have bound : surplus (mix w X p) ≤ |p - pc| * D := by
    unfold surplus
    rw [bal]
    exact max_le (mul_le_mul_of_nonneg_right (le_abs_self _) hD0.le) (by positivity)
  have small : surplus (mix w X p) * 2^n ≤ 1/6 := by
    apply (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 2^n)).trans
    rw [mul_assoc]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ) < D * 2^n)).mp hd.2.2).le
  have h0 := zero pc ⟨hp.le, le_rfl⟩
  change ‖F p - F pc - (p - pc) • (0 : ℝ)‖ ≤ ε * ‖p - pc‖
  rw [h0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ F p from ok.lower)]
  calc
    F p ≤ 20 * (19/20)^n * surplus (mix w X p) := ok.flatten (hu1 p) n small
    _ ≤ 20 * (19/20)^n * (|p-pc| * D) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = ((19/20)^n * (20*D)) * |p-pc| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn'.le (abs_nonneg _)

end
