import OMAStatements.S_oeis_a187767_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a187767_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a187767 on upstream main by @ivillar
(PR #53256), copied below with its namespace renamed; its theorem `solve` is the parent's `main`
and its own header comments follow unchanged. Conjunct (iii) counts the pattern classes
(`two_mul_count`, `C_odd`, `C_double`), and (ii) combines (iii) with `solve`. -/

-- Problem: A187767, the conjectured recurrence a(1) = 0, a(n) = 2^(n-1)-1 (n odd), 2^(n-1)+a(n/2) (n even).
-- Upstream: formal-conjectures statements/oeis-a187767.lean:0 (declaration OMA.S_oeis_a187767.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! `cyclicPatternCount n = P(n) - 1` with `P = zeta * (oddTerms mu * binaryWords)`. Since
`zeta = (1 - delta_2)^(-1) * oddTerms zeta` and `oddTerms zeta * oddTerms mu = 1`, one gets
`P(n) - [2 | n] P(n/2) = 2^(n-1)` for `n >= 1`, which gives all three claims.
The lemmas below up to `recurrence` are reused, with only the namespace changed, from the merged
proof `proofs/oeis-a127804.lean` on main (the definitions `oddTerms`, `binaryWords` and
`cyclicPatternCount` of the two statements are identical). -/

namespace OMA.CyclicPatterns187767c2

open OMA.S_oeis_a187767_c2
open ArithmeticFunction Finset

private abbrev Z := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

private theorem odd_apply (f : ArithmeticFunction ℤ) (n : ℕ) :
    oddTerms f n = if Odd n then f n else 0 := rfl

private theorem odd_mul (f g : ArithmeticFunction ℤ) :
    oddTerms (f * g) = oddTerms f * oddTerms g := by
  ext n
  rw [odd_apply, mul_apply, mul_apply]
  split_ifs with hn
  · apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a*b = n at h
    rw [← h, Nat.odd_mul] at hn
    simp [odd_apply,hn.1,hn.2]
  · symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hab
    have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a*b = n at h
    rw [← h, Nat.odd_mul] at hn
    by_cases ha : Odd a
    · have hb : ¬ Odd b := fun hb => hn ⟨ha,hb⟩
      simp [odd_apply,hb]
    · simp [odd_apply,ha]

private theorem odd_one : oddTerms 1 = 1 := by
  ext n
  by_cases hn : n=1 <;> simp [odd_apply,one_apply,hn]

private def delta : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 2 then 1 else 0, by simp⟩

private theorem delta_apply (f : ArithmeticFunction ℤ) (n : ℕ) :
    (delta * f) n = if 2 ∣ n then f (n/2) else 0 := by
  rw [mul_apply]
  by_cases hz : n = 0
  · simp [hz]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, sum_eq_single (2,n/2)]
    · simp [delta]
    · rintro ⟨a,b⟩ hab hne
      have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
      change a*b=n at h
      have ha : a ≠ 2 := by
        rintro rfl
        apply hne
        congr 1
        omega
      simp [delta,ha]
    · intro h
      exfalso
      apply h
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp; omega,hz⟩
  · rw [if_neg hn]
    apply sum_eq_zero
    rintro ⟨a,b⟩ hab
    have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a*b=n at h
    have ha : a ≠ 2 := by rintro rfl; exact hn ⟨b,h.symm⟩
    simp [delta,ha]

private theorem diff_apply (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (f-g) n = f n - g n := rfl

private theorem odd_zeta : (1-delta)*Z = oddTerms Z := by
  ext n
  rw [sub_mul,one_mul,diff_apply,delta_apply,odd_apply]
  by_cases hz : n=0
  · simp [hz]
  by_cases h : 2 ∣ n
  · have hn : ¬ Odd n := by rw [Nat.odd_iff]; omega
    have hhalf : n/2 ≠ 0 := by omega
    simp [h,hn,ArithmeticFunction.natCoe_apply,zeta_apply_ne hz,zeta_apply_ne hhalf]
  · have hn : Odd n := by rw [Nat.odd_iff]; omega
    simp [h,hn]

private abbrev patterns := Z * (oddTerms moebius * binaryWords)

private theorem recurrence (n : ℕ) :
    patterns n - (if 2 ∣ n then patterns (n/2) else 0) = binaryWords n := by
  have inv : oddTerms Z * oddTerms moebius = 1 := by
    rw [← odd_mul, coe_zeta_mul_moebius, odd_one]
  have h : (1-delta)*patterns = binaryWords := by
    unfold patterns
    rw [← mul_assoc, odd_zeta, ← mul_assoc, inv, one_mul]
  have eq := congrArg (fun f : ArithmeticFunction ℤ => f n) h
  simpa only [sub_mul, one_mul, diff_apply, delta_apply] using eq

theorem count_eq (n : ℕ) : cyclicPatternCount n = patterns n - 1 := by
  unfold patterns cyclicPatternCount
  rw [coe_zeta_mul_apply]

theorem solve :
    cyclicPatternCount 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → cyclicPatternCount n = 2 ^ (n - 1) - 1) ∧
    (∀ n : ℕ, 1 ≤ n → Even n → cyclicPatternCount n = 2 ^ (n - 1) + cyclicPatternCount (n / 2)) := by
  have hbw : ∀ n : ℕ, 1 ≤ n → binaryWords n = (2 : ℤ) ^ (n - 1) := by
    intro n hn
    simp [binaryWords, show n ≠ 0 by omega]
  refine ⟨?_, ?_, ?_⟩
  · have e := recurrence 1
    rw [if_neg (by norm_num), sub_zero, hbw 1 le_rfl] at e
    rw [count_eq, e]
    norm_num
  · intro n hn ho
    have e := recurrence n
    have h2 : ¬ 2 ∣ n := by
      rw [Nat.two_dvd_ne_zero]
      exact Nat.odd_iff.mp ho
    rw [if_neg h2, sub_zero, hbw n hn] at e
    rw [count_eq, e]
  · intro n hn he
    have e := recurrence n
    have h2 : 2 ∣ n := even_iff_two_dvd.mp he
    rw [if_pos h2, hbw n hn] at e
    rw [count_eq, count_eq]
    linarith
end OMA.CyclicPatterns187767c2

namespace OMA.P_oeis_a187767_c2

open OMA.S_oeis_a187767_c2 Finset
open scoped Fin.NatCast Fin.IntCast Fin.CommRing

section Fixed
variable {n : ℕ} [NeZero n]

/-- The transform of a matrix by a translation and a color exchange. -/
def tr (p : Fin n × Fin n × Bool) (M : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun j i => xor p.2.2 (M (j + p.1) (i + p.2.1))

lemma mem_equivClass (M M' : Fin n → Fin n → Bool) :
    M' ∈ equivClass M ↔ ∃ p, M' = tr p M := by
  simp only [equivClass, mem_image, mem_univ, true_and, tr]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩

lemma tr_tr (p q : Fin n × Fin n × Bool) (M : Fin n → Fin n → Bool) :
    tr p (tr q M) = tr (p.1 + q.1, p.2.1 + q.2.1, xor p.2.2 q.2.2) M := by
  funext j i
  simp only [tr, add_assoc, Bool.xor_assoc]

lemma tr_zero (M : Fin n → Fin n → Bool) : tr (0, 0, false) M = M := by
  funext j i; simp [tr]

lemma tr_inv (p : Fin n × Fin n × Bool) (M : Fin n → Fin n → Bool) :
    tr (-p.1, -p.2.1, p.2.2) (tr p M) = M := by
  rw [tr_tr]; simp [tr_zero]

lemma equivClass_eq_iff (M M' : Fin n → Fin n → Bool) :
    equivClass M = equivClass M' ↔ M' ∈ equivClass M := by
  constructor
  · intro h; rw [h, mem_equivClass]; exact ⟨(0, 0, false), (tr_zero M').symm⟩
  · intro h
    obtain ⟨p, hp⟩ := (mem_equivClass _ _).mp h
    ext N
    rw [mem_equivClass, mem_equivClass]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(q.1 + -p.1, q.2.1 + -p.2.1, xor q.2.2 p.2.2), ?_⟩
      rw [hq, hp, tr_tr]
      congr 1
      ext <;> simp
    · rintro ⟨q, hq⟩
      refine ⟨(q.1 + p.1, q.2.1 + p.2.1, xor q.2.2 p.2.2), ?_⟩
      rw [hq, hp, tr_tr]

lemma step_iter (r : Fin n → Bool) (k k' : Fin n) (h : ∀ x, r (x + k) = r (x + k')) :
    ∀ (m : ℕ) (y : Fin n), r (y + (m : Fin n) * k') = r (y + (m : Fin n) * k) := by
  intro m
  induction m with
  | zero => intro y; simp
  | succ m ih =>
    intro y
    push_cast
    have e1 : y + ((m : Fin n) + 1) * k' = (y + (m : Fin n) * k') + k' := by ring
    have e2 : y + ((m : Fin n) + 1) * k = (y + k) + (m : Fin n) * k := by ring
    rw [e1, ← h, e2, ← ih (y + k)]
    congr 1; ring

lemma pattern_mem (r r' : Fin n → Bool) (k k' : Fin n) :
    pattern r' k' ∈ equivClass (pattern r k) ↔
      ∃ t : Fin n, ∃ c : Bool, r' = (fun i => xor c (r (i + t))) ∧ ∀ x, r (x + k) = r (x + k') := by
  rw [mem_equivClass]
  constructor
  · rintro ⟨⟨a, b, c⟩, hp⟩
    have h0 : ∀ i, r' i = xor c (r (i + (b + a * k))) := by
      intro i
      have := congrFun (congrFun hp 0) i
      simp only [pattern, tr, zero_mul, add_zero, zero_add] at this
      rw [this]; congr 2; ring
    refine ⟨b + a * k, c, funext h0, ?_⟩
    intro x
    have := congrFun (congrFun hp 1) (x - (b + a * k))
    simp only [pattern, tr, one_mul] at this
    rw [h0] at this
    have e1 : x - (b + a * k) + k' + (b + a * k) = x + k' := by ring
    have e2 : x - (b + a * k) + b + (1 + a) * k = x + k := by ring
    rw [e1, e2] at this
    cases c <;> simpa using this.symm
  · rintro ⟨t, c, hr, hk⟩
    refine ⟨(0, t, c), ?_⟩
    funext j i
    simp only [pattern, tr, add_zero, hr]
    congr 1
    have := step_iter r k k' hk j.val (i + t)
    rw [Fin.cast_val_eq_self] at this
    rw [show i + j * k' + t = i + t + j * k' by ring, this]

end Fixed

end OMA.P_oeis_a187767_c2

namespace OMA.P_oeis_a187767_c2

open OMA.S_oeis_a187767_c2 Finset
open scoped Fin.NatCast Fin.IntCast Fin.CommRing

/-- Counting the image of a map by its fibers. -/
lemma card_image_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β) :
    ((s.image f).card : ℚ) = ∑ x ∈ s, 1 / ((s.filter fun y => f y = f x).card : ℚ) := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_image' (fun x => 1 / ((s.filter fun y => f y = f x).card : ℚ)) ?_
  intro c hc
  symm
  have : ∀ x ∈ s.filter (fun y => f y = f c),
      (1 / ((s.filter fun y => f y = f x).card : ℚ)) = 1 / ((s.filter fun y => f y = f c).card) := by
    intro x hx
    rw [mem_filter] at hx
    simp only [hx.2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have hpos : 0 < (s.filter fun y => f y = f c).card := card_pos.mpr ⟨c, by simp [hc]⟩
  push_cast
  field_simp

section Fixed
variable {n : ℕ} [NeZero n]

def selfc (r : Fin n → Bool) : Prop := ∃ t, ∀ i, r (i + t) = !r i

instance : DecidablePred (selfc (n := n)) := fun r => by unfold selfc; infer_instance

def RO (r : Fin n → Bool) : Finset (Fin n → Bool) := univ.image fun t => fun i => r (i + t)

def O (r : Fin n → Bool) : Finset (Fin n → Bool) :=
  univ.image fun p : Fin n × Bool => fun i => xor p.2 (r (i + p.1))

def Stab (r : Fin n → Bool) : Finset (Fin n) := univ.filter fun s => ∀ x, r (x + s) = r x

lemma card_shift (r : Fin n → Bool) (t₀ : Fin n) :
    (univ.filter fun t : Fin n => ∀ x, r (x + t) = r (x + t₀)).card = (Stab r).card := by
  refine Finset.card_nbij' (fun t => t - t₀) (fun s => s + t₀) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Stab] at ht ⊢
    intro x
    have := ht (x - t₀)
    rw [show x - t₀ + t = x + (t - t₀) by ring, show x - t₀ + t₀ = x by ring] at this
    exact this
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Stab] at hs ⊢
    intro x
    rw [show x + (s + t₀) = (x + t₀) + s by ring, hs]
  · intro t _; simp
  · intro s _; simp

lemma card_RO_mul (r : Fin n → Bool) : (RO r).card * (Stab r).card = n := by
  have h := Finset.card_eq_sum_card_image (fun t : Fin n => fun i => r (i + t)) univ
  rw [card_univ, Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  rw [← RO]
  rw [sum_congr rfl (g := fun _ => (Stab r).card), sum_const, smul_eq_mul]
  intro a ha
  obtain ⟨t₀, -, rfl⟩ := mem_image.mp ha
  rw [← card_shift r t₀]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h x => congrFun h x, fun h => funext h⟩

lemma card_O (r : Fin n → Bool) :
    (O r).card = (if selfc r then 1 else 2) * (RO r).card := by
  have hO : O r = RO r ∪ RO (fun i => !r i) := by
    ext g
    simp only [O, RO, mem_image, mem_univ, true_and, mem_union, Prod.exists]
    constructor
    · rintro ⟨t, c, rfl⟩
      cases c
      · left; exact ⟨t, by simp⟩
      · right; exact ⟨t, by simp⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨t, false, by simp⟩
      · exact ⟨t, true, by simp⟩
  have hc : (RO (fun i => !r i)).card = (RO r).card := by
    have : RO (fun i => !r i) = (RO r).image (fun g i => !g i) := by
      ext g; simp [RO, mem_image]
    rw [this, card_image_of_injective]
    intro g g' h
    funext i
    simpa using congrFun h i
  split_ifs with hs
  · obtain ⟨t₁, ht₁⟩ := hs
    have hsub : RO (fun i => !r i) ⊆ RO r := by
      intro g hg
      simp only [RO, mem_image, mem_univ, true_and] at hg ⊢
      obtain ⟨t, rfl⟩ := hg
      refine ⟨t + t₁, funext fun i => ?_⟩
      rw [← ht₁, add_assoc]
    rw [hO, union_eq_left.mpr hsub, one_mul]
  · have hd : Disjoint (RO r) (RO (fun i => !r i)) := by
      rw [disjoint_left]
      intro g hg hg'
      simp only [RO, mem_image, mem_univ, true_and] at hg hg'
      obtain ⟨t, rfl⟩ := hg
      obtain ⟨t', ht'⟩ := hg'
      apply hs
      refine ⟨t - t', fun i => ?_⟩
      have := congrFun ht' (i - t')
      rw [show i - t' + t = i + (t - t') by ring, show i - t' + t' = i by ring] at this
      rw [← this]
    rw [hO, card_union_of_disjoint hd, hc]; ring

lemma selfc_nonconst (r : Fin n → Bool) (h : selfc r) : ∃ i i', r i ≠ r i' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨0 + t, 0, by rw [ht]; simp⟩

/-- The fiber of `(r, k)`. -/
lemma fiber_eq (r : Fin n → Bool) (k : Fin n) (hr : ∃ i i', r i ≠ r i') :
    ((univ.filter fun p : (Fin n → Bool) × Fin n => ∃ i i', p.1 i ≠ p.1 i').filter
      fun y => equivClass (pattern y.1 y.2) = equivClass (pattern r k)) =
      O r ×ˢ (univ.filter fun k' => ∀ x, r (x + k) = r (x + k')) := by
  ext ⟨r', k'⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  rw [eq_comm, equivClass_eq_iff, pattern_mem]
  simp only [O, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨-, t, c, rfl, hk⟩
    exact ⟨⟨t, c, rfl⟩, hk⟩
  · rintro ⟨⟨t, c, rfl⟩, hk⟩
    refine ⟨?_, t, c, rfl, hk⟩
    obtain ⟨i, i', hii⟩ := hr
    refine ⟨i - t, i' - t, ?_⟩
    simp only [sub_add_cancel]
    cases c <;> simpa using hii

lemma card_fiber (r : Fin n → Bool) (k : Fin n) (hr : ∃ i i', r i ≠ r i') :
    (((univ.filter fun p : (Fin n → Bool) × Fin n => ∃ i i', p.1 i ≠ p.1 i').filter
      fun y => equivClass (pattern y.1 y.2) = equivClass (pattern r k)).card : ℚ) =
      (if selfc r then 1 else 2) * n := by
  rw [fiber_eq r k hr, card_product]
  have h2 : (univ.filter fun k' : Fin n => ∀ x, r (x + k) = r (x + k')).card = (Stab r).card := by
    rw [← card_shift r k]; congr 1; ext k'; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩
  rw [h2, card_O, mul_assoc, card_RO_mul]
  push_cast; split_ifs <;> simp

lemma card_nonconst : ((univ.filter fun r : Fin n → Bool => ∃ i i', r i ≠ r i').card : ℚ) =
    2 ^ n - 2 := by
  have h : (univ.filter fun r : Fin n → Bool => ∃ i i', r i ≠ r i') =
      univ \ {fun _ => true, fun _ => false} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨i, i', h⟩
      constructor
      · intro h'; rw [h'] at h; exact h rfl
      · intro h'; rw [h'] at h; exact h rfl
    · rintro ⟨h1, h2⟩
      by_contra hc
      push_neg at hc
      cases h0 : r 0
      · exact h2 (funext fun i => by rw [hc i 0, h0])
      · exact h1 (funext fun i => by rw [hc i 0, h0])
  have hne : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro h'; have := congrFun h' 0; simp at this
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_pair hne]
  have : 2 ≤ 2 ^ n := by
    have := NeZero.ne n
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  push_cast [this]
  ring

/-- The summand of the class count. -/
def gg (r : Fin n → Bool) : ℚ :=
  if ∃ i i', r i ≠ r i' then 1 / ((if selfc r then 1 else 2) * (n : ℚ)) else 0

theorem two_mul_count : (2 * patternCount n : ℚ) =
    2 ^ n - 2 + (univ.filter (selfc (n := n))).card := by
  rw [patternCount, card_image_eq_sum]
  have hf : ∀ p ∈ (univ.filter fun p : (Fin n → Bool) × Fin n => ∃ i i', p.1 i ≠ p.1 i'),
      (1 / (((univ.filter fun p : (Fin n → Bool) × Fin n => ∃ i i', p.1 i ≠ p.1 i').filter
        fun y => equivClass (pattern y.1 y.2) = equivClass (pattern p.1 p.2)).card : ℚ)) =
      1 / ((if selfc p.1 then 1 else 2) * (n : ℚ)) := by
    intro p hp
    rw [mem_filter] at hp
    rw [card_fiber p.1 p.2 hp.2]
  rw [sum_congr rfl hf]
  have key : ∀ r : Fin n → Bool, 2 * ((n : ℚ) * gg r) =
      (if ∃ i i', r i ≠ r i' then 1 else 0) + (if selfc r then 1 else 0) := by
    intro r
    unfold gg
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
    by_cases h1 : ∃ i i', r i ≠ r i'
    · by_cases h2 : selfc r
      · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]; field_simp; norm_num
      · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; field_simp; norm_num
    · have h2 : ¬ selfc r := fun h => h1 (selfc_nonconst r h)
      simp [h1, h2]
  rw [sum_filter]
  change 2 * ∑ p : (Fin n → Bool) × Fin n, gg p.1 = _
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]
  rw [sum_congr rfl (g := fun r : Fin n → Bool => (if ∃ i i', r i ≠ r i' then (1 : ℚ) else 0) +
      (if selfc r then 1 else 0)) fun r _ => key r]
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [card_nonconst]

end Fixed

end OMA.P_oeis_a187767_c2

namespace OMA.P_oeis_a187767_c2

open OMA.S_oeis_a187767_c2 Finset
open scoped Fin.NatCast Fin.IntCast Fin.CommRing

/-! The rows whose complement is a rotation. -/

lemma selfc_even {n : ℕ} [NeZero n] (r : Fin n → Bool) (h : selfc r) : Even n := by
  obtain ⟨t, ht⟩ := h
  have h1 : (univ.filter fun i : Fin n => r (i + t) = true).card =
      (univ.filter fun i : Fin n => r i = true).card := by
    refine Finset.card_nbij' (fun i => i + t) (fun i => i - t) ?_ ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i hi; simpa using hi
    · intro i _; simp
    · intro i _; simp
  have h2 : (univ.filter fun i : Fin n => r (i + t) = true) =
      (univ.filter fun i : Fin n => ¬ r i = true) := by
    ext i; simp [ht]
  have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => r i = true)
  rw [← h2, h1, card_univ, Fintype.card_fin] at h3
  exact ⟨_, h3.symm⟩

lemma iter (F : ℕ → Bool) (d : ℕ) (e : Bool) (hd : ∀ x, F (x + d) = xor e (F x)) :
    ∀ u x, F (x + d * u) = xor (e && Nat.bodd u) (F x) := by
  intro u
  induction u with
  | zero => intro x; simp
  | succ u ih =>
    intro x
    rw [show x + d * (u + 1) = (x + d * u) + d by ring, hd, ih, Nat.bodd_succ]
    cases e <;> cases Nat.bodd u <;> simp

lemma xor_eq_self {a b : Bool} (h : xor a b = b) : a = false := by
  cases a <;> cases b <;> simp_all

lemma cover (m : ℕ) [NeZero m] (r : Fin (2 * m) → Bool) (h : selfc r) :
    have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
    (∀ i, r (i + (m : Fin (2 * m))) = !r i) ∨ (∀ i, r (i + (m : Fin (2 * m))) = r i) := by
  haveI : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨t, ht⟩ := h
  let F : ℕ → Bool := fun x => r (x : Fin (2 * m))
  have hF : ∀ i : Fin (2 * m), r i = F i.val := fun i => by simp [F]
  have hper : ∀ x, F (x + 2 * m) = xor false (F x) := by
    intro x; simp only [F, Bool.false_xor]; congr 1; simp
  have hT : ∀ x, F (x + t.val) = xor true (F x) := by
    intro x
    simp only [F, Bool.true_xor]
    rw [← ht]; congr 1; simp
  have hT0 : t.val ≠ 0 := by
    intro h0; have := hT 0; rw [h0, add_zero] at this; cases F 0 <;> simp at this
  have hg : Nat.gcd t.val (2 * m) < 2 * m :=
    lt_of_le_of_lt (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hT0)) t.isLt
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_gcd hg
  set g := Nat.gcd t.val (2 * m) with hgdef
  have hG : ∀ x, F (x + g) = xor (Nat.bodd u) (F x) := by
    intro x
    have e1 : x + t.val * u = (x + g) + 2 * m * (t.val * u / (2 * m)) := by
      have := Nat.mod_add_div (t.val * u) (2 * m); rw [hu] at this; omega
    have h1 := iter F t.val true hT u x
    have h2 := iter F (2 * m) false hper (t.val * u / (2 * m)) (x + g)
    rw [e1, h2] at h1
    simpa using h1
  obtain ⟨w, hw⟩ : g ∣ 2 * m := Nat.gcd_dvd_right _ _
  obtain ⟨τ, hτ⟩ : g ∣ t.val := Nat.gcd_dvd_left _ _
  have hw1 := iter F g (Nat.bodd u) hG w 0
  rw [← hw, hper 0] at hw1
  have hw2 : (Nat.bodd u && Nat.bodd w) = false := xor_eq_self (by simpa using hw1.symm)
  have hτ1 := iter F g (Nat.bodd u) hG τ 0
  rw [← hτ, hT 0] at hτ1
  have hτ2 : (Nat.bodd u && Nat.bodd τ) = true := by
    cases h' : (Nat.bodd u && Nat.bodd τ)
    · rw [h'] at hτ1; cases F 0 <;> simp at hτ1
    · rfl
  have hu1 : Nat.bodd u = true := ((Bool.and_eq_true _ _).mp hτ2).1
  have hw3 : Nat.bodd w = false := by rw [hu1, Bool.true_and] at hw2; exact hw2
  obtain ⟨v, hv⟩ : Even w := Nat.even_iff.mpr (by rw [Nat.mod_two_of_bodd, hw3]; rfl)
  have hmv : m = g * v := by
    have h2 : 2 * m = 2 * (g * v) := by rw [hw, hv]; ring
    omega
  have hM := iter F g (Nat.bodd u) hG v
  rw [hu1, ← hmv] at hM
  cases hb : Nat.bodd v
  · right; intro i; rw [hF, hF]
    have := hM i.val; rw [hb] at this; simp only [Bool.and_false, Bool.false_xor] at this
    rw [← this]; simp only [F]; congr 1; simp
  · left; intro i; rw [hF, hF]
    have := hM i.val; rw [hb] at this; simp only [Bool.and_true, Bool.true_xor] at this
    rw [← this]; simp only [F]; congr 1; simp

end OMA.P_oeis_a187767_c2

namespace OMA.P_oeis_a187767_c2

open OMA.S_oeis_a187767_c2 Finset
open scoped Fin.NatCast Fin.IntCast Fin.CommRing

section Double
variable (m : ℕ) [NeZero m]

instance neZeroTwoMul : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩

lemma m_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)

lemma val_add_m (i : Fin (2 * m)) :
    (i + (m : Fin (2 * m))).val = if i.val < m then i.val + m else i.val - m := by
  have hm := m_pos m
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (show m < 2 * m by omega)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

def res (r : Fin (2 * m) → Bool) : Fin m → Bool := fun j => r ⟨j.val, by have := j.isLt; omega⟩

def extA (b : Fin m → Bool) : Fin (2 * m) → Bool := fun i =>
  if h : i.val < m then b ⟨i.val, h⟩ else !b ⟨i.val - m, by have := i.isLt; omega⟩

def extB (b : Fin m → Bool) : Fin (2 * m) → Bool := fun i => b ⟨i.val % m, Nat.mod_lt _ (m_pos m)⟩

def setA : Finset (Fin (2 * m) → Bool) :=
  univ.filter fun r => ∀ i, r (i + (m : Fin (2 * m))) = !r i

def setB : Finset (Fin (2 * m) → Bool) :=
  univ.filter fun r => (∀ i, r (i + (m : Fin (2 * m))) = r i) ∧ selfc r

lemma card_setA : (setA m).card = 2 ^ m := by
  have hm := m_pos m
  rw [show 2 ^ m = (univ : Finset (Fin m → Bool)).card by simp]
  refine card_nbij' (res m) (extA m) ?_ ?_ ?_ ?_
  · intro r _; simp
  · intro b _
    simp only [setA, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    intro i
    have hv := val_add_m m i
    have hi := i.isLt
    unfold extA
    by_cases h : i.val < m
    · rw [if_pos h] at hv
      rw [dif_neg (by omega), dif_pos h]
      congr 2; ext; simp only; omega
    · rw [if_neg h] at hv
      rw [dif_pos (by omega), dif_neg h, Bool.not_not]
      congr 1; ext; simp only; omega
  · intro r hr
    simp only [setA, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
    funext i
    unfold extA res
    by_cases h : i.val < m
    · rw [dif_pos h]
    · rw [dif_neg h]
      have hi := i.isLt
      have := hr ⟨i.val - m, by omega⟩
      have hv := val_add_m m ⟨i.val - m, by omega⟩
      simp only [show i.val - m < m by omega, if_true] at hv
      rw [show (⟨i.val - m, by omega⟩ : Fin (2 * m)) + (m : Fin (2 * m)) = i from
        Fin.ext (by rw [hv]; omega)] at this
      rw [this]
  · intro b _
    funext j
    simp [res, extA, j.isLt]

lemma period (r : Fin (2 * m) → Bool) (hp : ∀ i, r (i + (m : Fin (2 * m))) = r i) (i : Fin (2 * m)) :
    r i = r ⟨i.val % m, by have := Nat.mod_lt i.val (m_pos m); omega⟩ := by
  have hm := m_pos m
  have hi := i.isLt
  by_cases h : i.val < m
  · congr 1; ext; simp [Nat.mod_eq_of_lt h]
  · have hmod : i.val % m = i.val - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv := val_add_m m ⟨i.val - m, by omega⟩
    simp only [show i.val - m < m by omega, if_true] at hv
    have hi' : (⟨i.val - m, by omega⟩ : Fin (2 * m)) + (m : Fin (2 * m)) = i :=
      Fin.ext (by rw [hv]; omega)
    conv_lhs => rw [← hi']
    rw [hp]
    congr 1; ext; simp only; omega

lemma card_setB : (setB m).card = (univ.filter (selfc (n := m))).card := by
  have hm := m_pos m
  refine card_nbij' (res m) (extB m) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [setB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
    obtain ⟨hp, t, ht⟩ := hr
    refine ⟨⟨t.val % m, Nat.mod_lt _ hm⟩, fun j => ?_⟩
    unfold res
    have h1 := ht ⟨j.val, by have := j.isLt; omega⟩
    rw [← h1, period m r hp, period m r hp (_ + t)]
    congr 2
    simp only [Fin.val_add]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.mod_mod, Nat.add_mod_mod]
  · intro b hb
    simp only [setB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
    obtain ⟨s, hs⟩ := hb
    refine ⟨fun i => ?_, ⟨s.val, by have := s.isLt; omega⟩, fun i => ?_⟩
    · unfold extB
      congr 2
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl),
        Nat.mod_eq_of_lt (show m < 2 * m by omega), Nat.add_mod_right]
    · unfold extB
      have := hs ⟨i.val % m, Nat.mod_lt _ hm⟩
      rw [← this]
      congr 2
      simp only [Fin.val_add]
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.mod_add_mod]
  · intro r hr
    simp only [setB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
    funext i
    unfold extB res
    exact (period m r hr.1 i).symm
  · intro b _
    funext j
    simp [res, extB, Nat.mod_eq_of_lt j.isLt]

lemma C_double : (univ.filter (selfc (n := 2 * m))).card =
    2 ^ m + (univ.filter (selfc (n := m))).card := by
  have hm := m_pos m
  have hU : univ.filter (selfc (n := 2 * m)) = setA m ∪ setB m := by
    ext r
    simp only [setA, setB, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases cover m r h with h1 | h1
      · left; exact h1
      · right; exact ⟨h1, h⟩
    · rintro (h | h)
      · exact ⟨(m : Fin (2 * m)), h⟩
      · exact h.2
  have hD : Disjoint (setA m) (setB m) := by
    rw [disjoint_left]
    intro r ha hb
    simp only [setA, setB, mem_filter, mem_univ, true_and] at ha hb
    have := ha 0
    rw [hb.1 0] at this
    cases r 0 <;> simp at this
  rw [hU, card_union_of_disjoint hD, card_setA, card_setB]

end Double

lemma C_odd (n : ℕ) [NeZero n] (h : Odd n) : (univ.filter (selfc (n := n))).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r _ hr
  exact (Nat.not_even_iff_odd.mpr h) (selfc_even r hr)

theorem pc_odd (n : ℕ) (hn : 1 ≤ n) (h : Odd n) : (patternCount n : ℤ) = 2 ^ (n - 1) - 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have h2 := two_mul_count (n := n)
  rw [C_odd n h] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hq : (patternCount (k + 1) : ℚ) = 2 ^ k - 1 := by
    rw [pow_succ] at h2; push_cast at h2; linarith
  simp only [Nat.add_sub_cancel]
  exact_mod_cast hq

theorem pc_even (n : ℕ) (hn : 1 ≤ n) (h : Even n) :
    (patternCount n : ℤ) = 2 ^ (n - 1) + patternCount (n / 2) := by
  obtain ⟨m, rfl⟩ := h
  have hm : 1 ≤ m := by omega
  haveI : NeZero m := ⟨by omega⟩
  have e : m + m = 2 * m := by ring
  rw [e]
  have h2 := two_mul_count (n := 2 * m)
  have h3 := two_mul_count (n := m)
  rw [C_double m] at h2
  rw [show 2 * m / 2 = m by omega]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hq : (patternCount (2 * (k + 1)) : ℚ) = 2 ^ (2 * (k + 1) - 1) + patternCount (k + 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hp : (2 : ℚ) ^ (2 * (k + 1)) = 2 ^ (2 * k + 1) * 2 := by
      rw [← pow_succ]; ring_nf
    rw [hp] at h2
    push_cast at h2 h3
    linarith
  exact_mod_cast hq

theorem pc_one : patternCount 1 = 0 := by
  have := pc_odd 1 le_rfl odd_one
  simpa using this

end OMA.P_oeis_a187767_c2

namespace OMA.P_oeis_a187767_c2

open OMA.S_oeis_a187767_c2

theorem count_eq_cpc : ∀ n : ℕ, 1 ≤ n → (patternCount n : ℤ) = cyclicPatternCount n := by
  have hp := OMA.CyclicPatterns187767c2.solve
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, rfl⟩ := he
      have hm : 1 ≤ m := by omega
      rw [pc_even _ hn ⟨m, rfl⟩, hp.2.2 _ hn ⟨m, rfl⟩, show (m + m) / 2 = m by omega,
        ih m (by omega) hm]
    · rw [pc_odd n hn ho, hp.2.1 n hn ho]

end OMA.P_oeis_a187767_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a187767_c2.main :=
  ⟨OMA.CyclicPatterns187767c2.solve, OMA.P_oeis_a187767_c2.count_eq_cpc,
    OMA.P_oeis_a187767_c2.pc_one, OMA.P_oeis_a187767_c2.pc_odd, OMA.P_oeis_a187767_c2.pc_even⟩
