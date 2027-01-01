import OMAStatements.S_oeis_a255242_c2
import Mathlib

/-
Route. Each sequence is turned into an arithmetic function (value 0 at 0). The recursions become
identities in the commutative ring of arithmetic functions, such as zeta * H = 2H - 1 and
zeta * (a + id) = 2a + id; the chain count is zeta * A067824, by sorting chains by their largest
element. The eight identities are then ring consequences (linear_combination), read off at n.
-/

namespace OMA.P_oeis_a255242_c2

open OMA.S_oeis_a255242_c2 ArithmeticFunction Finset



def toAF (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, by simp⟩

theorem toAF_apply (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : toAF f n = f n := by
  simp [toAF, hn]

theorem mulapp (F G : ArithmeticFunction ℤ) (n : ℕ) :
    (F * G) n = ∑ d ∈ n.divisors, F d * G (n / d) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => F x * G y)]

theorem conv (f g : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    (toAF f * toAF g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [mulapp]
  refine sum_congr rfl fun d hd => ?_
  have h1 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have h2 : n / d ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  rw [toAF_apply f h1, toAF_apply g h2]

def Z : ArithmeticFunction ℤ := ↑(ArithmeticFunction.zeta)

theorem zconv (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : (Z * toAF f) n = ∑ d ∈ n.divisors, f d := by
  rw [Z, coe_zeta_mul_apply]
  refine sum_congr rfl fun d hd => ?_
  rw [toAF_apply f (Nat.pos_of_mem_divisors hd).ne']

theorem Z_apply {n : ℕ} (hn : n ≠ 0) : Z n = 1 := by
  simp [Z, hn]

/-- the algebra -/
theorem alg (A G u B N σ' φ' μ' Cc gg ν' S' W D : ArithmeticFunction ℤ)
    (r1 : Z * (A + N) = A + A + N) (r2 : Z * G = G + G - σ') (r3 : Z * u = u + u - 1)
    (r4 : Z * B = B + B - Z) (r5 : σ' = Z * N) (r6 : Z * φ' = N) (r7 : μ' * Z = 1)
    (r8 : Cc = Z * B) (r9 : gg = (N - φ') * μ') (r10 : ν' = 1 - μ')
    (r11 : S' = Z * (σ' - N)) (r12 : W = Z * (N * N) - N * N) (r13 : (N + N - σ') * D = 1) :
    A + A = G - N ∧ A = (σ' - N) * u ∧ A = (N - φ') * B ∧ A + A = σ' * (u - μ') ∧
    A = gg * Cc ∧ A = ν' * G ∧ A + A = (u + μ') * S' ∧ A = W * D := by
  have e1 : A = u * N - N := by linear_combination (A + N) * r3 - u * r1
  have eG : G = u * σ' := by linear_combination G * r3 - u * r2
  have eB : B = u * Z := by linear_combination B * r3 - u * r4
  have eφ : φ' = μ' * N := by linear_combination (-φ') * r7 + μ' * r6
  have eND : N * D = u := by linear_combination (N * D) * r3 + u * r13 + (u * D) * r5
  subst r8 r9 r10 r11 r12
  rw [eφ] at *
  rw [eB] at *
  rw [eG] at *
  rw [r5] at *
  rw [e1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-N) * r3
  · linear_combination (-N) * r3
  · linear_combination (-N) * r3 + (u * N) * r7
  · linear_combination (-N) * r3 + N * r7
  · linear_combination (-N) * r3 + ((μ' * Z + 1) * u * N - Z * u * N) * r7
  · linear_combination (-N) * r3 + (u * N) * r7
  · linear_combination (-N * Z - N) * r3 + (-N * Z + N) * r7
  · linear_combination (-N) * r3 - (Z - 1) * N * eND


def Q (m : ℕ) : ℕ :=
  ((m.properDivisors.powerset).filter fun t => ∀ x ∈ t, ∀ y ∈ t, x ∣ y ∨ y ∣ x).card

theorem L (U : Finset ℕ) (h0 : 0 ∉ U) (hdown : ∀ x ∈ U, ∀ y, y ∣ x → y ∈ U) :
    ((U.powerset).filter fun s => s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, x ∣ y ∨ y ∣ x).card =
      ∑ m ∈ U, Q m := by
  rw [card_eq_sum_card_fiberwise (f := fun s => s.sup id) (t := U)]
  · refine sum_congr rfl fun m hmU => ?_
    have hm0 : m ≠ 0 := fun h => h0 (h ▸ hmU)
    unfold Q
    apply card_nbij' (fun s => s.erase m) (fun t => insert m t)
    · intro s hs
      simp only [mem_coe, mem_filter, mem_powerset] at hs ⊢
      obtain ⟨⟨hsU, hne, hch⟩, hsup⟩ := hs
      obtain ⟨m', hm's, hm'eq⟩ := exists_mem_eq_sup s hne id
      have hms : m ∈ s := by rw [← hsup, hm'eq]; exact hm's
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_erase] at hx
        have hxle : x ≤ m := by rw [← hsup]; exact le_sup (f := id) hx.2
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hsU hx.2)
        rw [Nat.mem_properDivisors]
        rcases hch x hx.2 m hms with h | h
        · exact ⟨h, lt_of_le_of_ne hxle hx.1⟩
        · exact absurd (le_antisymm hxle (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h)) hx.1
      · intro x hx y hy
        exact hch x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    · intro t ht
      simp only [mem_coe, mem_filter, mem_powerset] at ht ⊢
      obtain ⟨htP, hch⟩ := ht
      have hlt : ∀ x ∈ t, x ∣ m ∧ x < m := fun x hx => Nat.mem_properDivisors.mp (htP hx)
      refine ⟨⟨?_, insert_nonempty _ _, ?_⟩, ?_⟩
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact hmU
        · exact hdown m hmU x (hlt x hx).1
      · intro x hx y hy
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact Or.inl dvd_rfl
        · exact Or.inr (hlt y hy).1
        · exact Or.inl (hlt x hx).1
        · exact hch x hx y hy
      · rw [sup_insert]
        apply sup_eq_left.mpr
        exact Finset.sup_le fun x hx => (hlt x hx).2.le
    · intro s hs
      simp only [mem_coe, mem_filter, mem_powerset] at hs
      obtain ⟨⟨hsU, hne, hch⟩, hsup⟩ := hs
      obtain ⟨m', hm's, hm'eq⟩ := exists_mem_eq_sup s hne id
      have hms : m ∈ s := by rw [← hsup, hm'eq]; exact hm's
      exact insert_erase hms
    · intro t ht
      simp only [mem_coe, mem_filter, mem_powerset] at ht
      apply erase_insert
      intro hmt
      exact lt_irrefl m (Nat.mem_properDivisors.mp (ht.1 hmt)).2
  · intro s hs
    simp only [mem_coe, mem_filter, mem_powerset] at hs
    obtain ⟨hsU, hne, _⟩ := hs
    obtain ⟨m', hm's, hm'eq⟩ := exists_mem_eq_sup s hne id
    simp only [mem_coe]
    rw [hm'eq]
    exact hsU hm's

theorem Q_rec (d : ℕ) (hd : d ≠ 0) : Q d = 1 + ∑ m ∈ d.properDivisors, Q m := by
  have hL := L d.properDivisors (by simp [Nat.mem_properDivisors, hd]) (by
    intro x hx y hy
    rw [Nat.mem_properDivisors] at hx ⊢
    have hx0 : x ≠ 0 := by rintro rfl; exact hd (Nat.eq_zero_of_zero_dvd hx.1)
    exact ⟨dvd_trans hy hx.1, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) hy) hx.2⟩)
  rw [← hL]
  unfold Q
  rw [← card_filter_add_card_filter_not (p := fun t : Finset ℕ => t.Nonempty), filter_filter,
    filter_filter, add_comm]
  congr 1
  · rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext t
    simp only [mem_filter, mem_powerset, mem_singleton, not_nonempty_iff_eq_empty]
    constructor
    · exact fun h => h.2.2
    · rintro rfl
      simp
  · congr 1
    apply filter_congr
    intro t _
    exact and_comm

theorem chains_eq (n : ℕ) (hn : n ≠ 0) : chains n = ∑ m ∈ n.divisors, Q m := by
  apply L
  · simp
  · intro x hx y hy
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨dvd_trans hy hx.1, hx.2⟩

theorem Q_eq (B : ℕ → ℤ) (hB : B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) :
    ∀ n, 1 ≤ n → (Q n : ℤ) = B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [Q_rec n (by omega)]
    push_cast
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simp [hB.1]
    · rw [hB.2 n h]
      congr 1
      refine sum_congr rfl fun d hd => ?_
      have := Nat.mem_properDivisors.mp hd
      have hd0 : 1 ≤ d := Nat.pos_of_dvd_of_pos this.1 (by omega)
      exact ih d this.2 hd0


theorem toAF_ext {f g : ℕ → ℤ} (h : ∀ n, n ≠ 0 → f n = g n) : toAF f = toAF g := by
  ext n
  by_cases hn : n = 0
  · simp [toAF, hn]
  · rw [toAF_apply f hn, toAF_apply g hn, h n hn]

theorem toAF_add (f g : ℕ → ℤ) : toAF f + toAF g = toAF (fun n => f n + g n) := by
  ext n; rw [ArithmeticFunction.add_apply]; by_cases hn : n = 0 <;> simp [toAF, hn]

theorem toAF_sub (f g : ℕ → ℤ) : toAF f - toAF g = toAF (fun n => f n - g n) := by
  ext n; rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]; by_cases hn : n = 0 <;> simp [toAF, hn, sub_eq_add_neg]

theorem splitD (f : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, f d = ∑ d ∈ m.properDivisors, f d + f m := by
  rw [← Nat.cons_self_properDivisors hm, sum_cons]; ring

theorem toAF_mul (f g : ℕ → ℤ) :
    toAF f * toAF g = toAF (fun n => ∑ d ∈ n.divisors, f d * g (n / d)) := by
  ext n
  by_cases hn : n = 0
  · simp [toAF, hn]
  · rw [conv f g hn, toAF_apply _ hn]

theorem Z_mul (f : ℕ → ℤ) : Z * toAF f = toAF (fun n => ∑ d ∈ n.divisors, f d) := by
  ext n
  by_cases hn : n = 0
  · simp [toAF, hn]
  · rw [zconv f hn, toAF_apply _ hn]

theorem Z_eq : Z = toAF (fun _ => 1) := by
  ext n; by_cases hn : n = 0 <;> simp [toAF, Z, hn]

theorem one_eq : (1 : ArithmeticFunction ℤ) = toAF (fun n => if n = 1 then 1 else 0) := by
  ext n; by_cases hn : n = 0 <;> simp [toAF, hn, ArithmeticFunction.one_apply]

theorem mu_eq : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) =
    toAF (fun n => (ArithmeticFunction.moebius n : ℤ)) := by
  ext n; by_cases hn : n = 0 <;> simp [toAF, hn]

theorem ev {f g : ℕ → ℤ} (h : toAF f = toAF g) {n : ℕ} (hn : n ≠ 0) : f n = g n := by
  have := congrArg (fun F : ArithmeticFunction ℤ => F n) h
  simpa [toAF_apply _ hn] using this

theorem solve (a g H B D : ℕ → ℤ)
    (ha : ∀ n : ℕ, 1 ≤ n → a n = ∑ d ∈ n.properDivisors, (a d + d))
    (hg : ∀ n : ℕ, 1 ≤ n →
        g n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, g d)
    (hH : H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d)
    (hB : B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d)
    (hD : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors,
        (2 * (d : ℤ) - (ArithmeticFunction.sigma 1 d : ℤ)) * D (n / d) = if n = 1 then 1 else 0)
    (n : ℕ) (hn1 : 1 ≤ n) :
        2 * a n = g n - n ∧
        a n = ∑ d ∈ n.divisors,
          ((ArithmeticFunction.sigma 1 d : ℤ) - d) * H (n / d) ∧
        a n = ∑ d ∈ n.divisors, ((d : ℤ) - (Nat.totient d : ℤ)) * B (n / d) ∧
        (a n : ℚ) = ∑ d ∈ n.divisors, (ArithmeticFunction.sigma 1 d : ℚ) *
          (((H (n / d) : ℚ) - (ArithmeticFunction.moebius (n / d) : ℚ)) / 2) ∧
        a n = ∑ d ∈ n.divisors, A062790 d * (chains (n / d) : ℤ) ∧
        a n = ∑ d ∈ n.divisors, A157658 d * g (n / d) ∧
        (a n : ℚ) = ∑ d ∈ n.divisors,
          (((H d : ℚ) + (ArithmeticFunction.moebius d : ℚ)) / 2) * (A211779 (n / d) : ℚ) ∧
        a n = ∑ d ∈ n.divisors, A245211 d * D (n / d) := by
  have hn : n ≠ 0 := by omega
  set A := toAF a
  set G := toAF g
  set u := toAF H
  set Bf := toAF B
  set N := toAF (fun n => (n : ℤ))
  set σ' := toAF (fun n => (ArithmeticFunction.sigma 1 n : ℤ))
  set φ' := toAF (fun n => (Nat.totient n : ℤ))
  set μ' := toAF (fun n => (ArithmeticFunction.moebius n : ℤ))
  set Cc := toAF (fun n => (chains n : ℤ))
  set gg := toAF A062790
  set ν' := toAF A157658
  set S' := toAF A211779
  set W := toAF A245211
  set Df := toAF D
  have r1 : Z * (A + N) = A + A + N := by
    rw [toAF_add, Z_mul, toAF_add, toAF_add]
    apply toAF_ext
    intro m hm
    rw [splitD _ hm, ← ha m (by omega)]
    ring
  have r2 : Z * G = G + G - σ' := by
    rw [Z_mul, toAF_add, toAF_sub]
    apply toAF_ext
    intro m hm
    rw [splitD _ hm, hg m (by omega)]
    ring
  have r3 : Z * u = u + u - 1 := by
    rw [Z_mul, toAF_add, one_eq, toAF_sub]
    apply toAF_ext
    intro m hm
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [hH.1]
    · rw [splitD _ hm, ← hH.2 m h, if_neg (by omega)]
      ring
  have r4 : Z * Bf = Bf + Bf - Z := by
    rw [Z_mul, toAF_add, Z_eq, toAF_sub]
    apply toAF_ext
    intro m hm
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      simp [hB.1]
    · rw [splitD _ hm, hB.2 m h]
      ring
  have r5 : σ' = Z * N := by
    rw [Z_mul]
    apply toAF_ext
    intro m hm
    rw [ArithmeticFunction.sigma_one_apply]
    push_cast
    rfl
  have r6 : Z * φ' = N := by
    rw [Z_mul]
    apply toAF_ext
    intro m hm
    exact_mod_cast Nat.sum_totient m
  have r7 : μ' * Z = 1 := by
    have hμ : μ' = (ArithmeticFunction.moebius : ArithmeticFunction ℤ) := mu_eq.symm
    rw [hμ, Z]
    exact ArithmeticFunction.moebius_mul_coe_zeta
  have r8 : Cc = Z * Bf := by
    rw [Z_mul]
    apply toAF_ext
    intro m hm
    rw [chains_eq m hm]
    push_cast
    refine sum_congr rfl fun d hd => ?_
    exact Q_eq B hB d (Nat.pos_of_mem_divisors hd)
  have r9 : gg = (N - φ') * μ' := by
    rw [toAF_sub, toAF_mul]
    apply toAF_ext
    intro m hm
    simp only [A062790]
    refine sum_congr rfl fun d hd => ?_
    ring
  have r10 : ν' = 1 - μ' := by
    rw [one_eq, toAF_sub]
    apply toAF_ext
    intro m hm
    simp only [A157658]
    split_ifs with h
    · subst h; simp
    · ring
  have r11 : S' = Z * (σ' - N) := by
    rw [toAF_sub, Z_mul]
    rfl
  have r12 : W = Z * (N * N) - N * N := by
    rw [toAF_mul, Z_mul, toAF_sub]
    apply toAF_ext
    intro m hm
    have key : ∀ e : ℕ, ∑ d ∈ e.divisors, (d : ℤ) * ((e / d : ℕ) : ℤ) = (e : ℤ) * (e.divisors.card : ℤ) := by
      intro e
      rw [show (e : ℤ) * (e.divisors.card : ℤ) = ∑ d ∈ e.divisors, (e : ℤ) by simp [mul_comm]]
      refine sum_congr rfl fun d hd => ?_
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [splitD _ hm]
    simp only [A245211, key]
    ring
  have r13 : (N + N - σ') * Df = 1 := by
    rw [toAF_add, toAF_sub, toAF_mul, one_eq]
    apply toAF_ext
    intro m hm
    rw [← hD m (by omega)]
    refine sum_congr rfl fun d hd => ?_
    ring
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    alg A G u Bf N σ' φ' μ' Cc gg ν' S' W Df r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rw [toAF_add, toAF_sub] at g1
  rw [toAF_sub, toAF_mul] at g2 g3
  rw [toAF_add, toAF_sub, toAF_mul] at g4
  rw [toAF_mul] at g5 g6 g8
  rw [toAF_add, toAF_add, toAF_mul] at g7
  have e1 := ev g1 hn
  have e2 := ev g2 hn
  have e3 := ev g3 hn
  have e4 := ev g4 hn
  have e5 := ev g5 hn
  have e6 := ev g6 hn
  have e7 := ev g7 hn
  have e8 := ev g8 hn
  try simp only at e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨by linarith, e2, e3, ?_, e5, e6, ?_, e8⟩
  · have : ((a n + a n : ℤ) : ℚ) = ((∑ d ∈ n.divisors, (ArithmeticFunction.sigma 1 d : ℤ) *
        (H (n / d) - (ArithmeticFunction.moebius (n / d) : ℤ)) : ℤ) : ℚ) := by rw [e4]
    push_cast at this
    have h2 : ∑ d ∈ n.divisors, (ArithmeticFunction.sigma 1 d : ℚ) *
        (((H (n / d) : ℚ) - (ArithmeticFunction.moebius (n / d) : ℚ)) / 2) =
        (∑ d ∈ n.divisors, (ArithmeticFunction.sigma 1 d : ℚ) *
        ((H (n / d) : ℚ) - (ArithmeticFunction.moebius (n / d) : ℚ))) / 2 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun d _ => by ring
    rw [h2, ← this]
    ring
  · have : ((a n + a n : ℤ) : ℚ) = ((∑ d ∈ n.divisors, (H d + (ArithmeticFunction.moebius d : ℤ)) *
        A211779 (n / d) : ℤ) : ℚ) := by rw [e7]
    push_cast at this
    have h2 : ∑ d ∈ n.divisors,
        (((H d : ℚ) + (ArithmeticFunction.moebius d : ℚ)) / 2) * (A211779 (n / d) : ℚ) =
        (∑ d ∈ n.divisors,
        ((H d : ℚ) + (ArithmeticFunction.moebius d : ℚ)) * (A211779 (n / d) : ℚ)) / 2 := by
      rw [Finset.sum_div]
      exact sum_congr rfl fun d _ => by ring
    rw [h2, ← this]
    ring

end OMA.P_oeis_a255242_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a255242_c2.main :=
  fun a g H B D ha hg hH hB hD n hn => OMA.P_oeis_a255242_c2.solve a g H B D ha hg hH hB hD n hn
