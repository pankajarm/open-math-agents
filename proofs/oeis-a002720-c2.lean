import OMAStatements.S_oeis_a002720_c2

/-!
Proof of OMA.S_oeis_a002720_c2.main.
Credit: @pankajarm (corrected edition oeis-a002720-c2).
The proof of Rascoe's partition-sum conjecture (`rascoe_conj`) is adapted from
`proofs/oeis-a002720.lean` on upstream main by @maaaakks (PR 24311; parent statement
PR 12987 by @maaaakks).
The proofs of the Adams-Watters / Mihailovs asymptotic formulas (`asymp_explicit` and
`asymp_bessel`) use the integral representation `I_0(2x) = (1 / pi) * integral_0^pi exp(2x cos t) dt`,
a Gaussian Laplace estimate on `[0, delta]` with exponential tail bound on `[delta, pi]`, and a
Chernoff tail bound plus logarithmic window estimate for `a(n) / (n! * I_0(2 * sqrt n)) -> exp(-1/2)`.
-/

namespace OMA.P_oeis_a002720_c2

open OMA.S_oeis_a002720_c2 Filter Topology MeasureTheory Set Finset

def S (N m p : ℕ) : ℕ := ∑ i ∈ Finset.range N, m.choose i * p.choose i * i.factorial

lemma S_comm (N m p : ℕ) : S N m p = S N p m := by
  unfold S; exact Finset.sum_congr rfl fun i _ => by ring

lemma S_stab (m p N : ℕ) : S (m + 1 + N) m p = S (m + 1) m p := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [← ih, show m + 1 + (N + 1) = (m + 1 + N) + 1 by ring]
    unfold S
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + N)]
    simp

lemma S_le (m p N : ℕ) (h : m + 1 ≤ N) : S N m p = S (m + 1) m p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact S_stab m p d

def R (m p : ℕ) : ℕ := S (m + 1) m p

lemma R_comm (m p : ℕ) : R m p = R p m := by
  unfold R
  rw [← S_le m p (m + p + 1) (by omega), ← S_le p m (m + p + 1) (by omega), S_comm]

lemma S_pascal (N m p : ℕ) :
    S (N + 1) (m + 1) (p + 1) = S (N + 1) m (p + 1) + (p + 1) * S N m p := by
  have key : ∀ i, (p + 1).choose (i + 1) * (i + 1).factorial
      = (p + 1) * (p.choose i * i.factorial) := by
    intro i
    rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq]; ring
  have term : ∀ i ∈ Finset.range N,
      (m + 1).choose (i + 1) * (p + 1).choose (i + 1) * (i + 1).factorial
        = m.choose (i + 1) * (p + 1).choose (i + 1) * (i + 1).factorial
          + (p + 1) * (m.choose i * p.choose i * i.factorial) := by
    intro i _
    rw [Nat.choose_succ_succ']
    calc (m.choose i + m.choose (i + 1)) * (p + 1).choose (i + 1) * (i + 1).factorial
        = m.choose i * ((p + 1).choose (i + 1) * (i + 1).factorial)
          + m.choose (i + 1) * (p + 1).choose (i + 1) * (i + 1).factorial := by ring
      _ = _ := by rw [key]; ring
  unfold S
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => m.choose i * (p + 1).choose i * i.factorial),
    Finset.sum_congr rfl term, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.factorial_zero]
  ring

lemma R_pascal (m p : ℕ) : R (m + 1) (p + 1) = R m (p + 1) + (p + 1) * R m p := by
  unfold R
  rw [S_pascal, S_le m (p + 1) (m + 1 + 1) (by omega)]

lemma a_eq (n : ℕ) : a n = R n n := by
  unfold a R S; exact Finset.sum_congr rfl fun i _ => by ring

def gen (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[k]]
  | n + 1 => (gen k n).flatMap fun l => l.map fun y => (l.headI + y) :: l

def Good (k : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x = k
  | x :: y :: t => y < x ∧ x - y ∈ y :: t ∧ Good k (y :: t)

lemma good_ge {k : ℕ} : ∀ {l : List ℕ}, Good k l → ∀ x ∈ l, k ≤ x
  | [], h => h.elim
  | [x], h => by simp only [Good] at h; simp [h]
  | x :: y :: t, h => by
    obtain ⟨h1, _, h3⟩ := h
    have ih := good_ge h3
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (ih y (by simp)).trans h1.le
    · exact ih z hz

lemma good_pairwise {k : ℕ} : ∀ {l : List ℕ}, Good k l → l.Pairwise (· > ·)
  | [], h => h.elim
  | [x], _ => by simp
  | x :: y :: t, h => by
    obtain ⟨h1, _, h3⟩ := h
    have ih := good_pairwise h3
    refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h1
    · exact lt_trans (List.rel_of_pairwise_cons ih hz) h1

lemma good_mem {k : ℕ} : ∀ {l : List ℕ}, Good k l → k ∈ l
  | [], h => h.elim
  | [x], h => by simp only [Good] at h; simp [h]
  | x :: y :: t, h => List.mem_cons_of_mem _ (good_mem h.2.2)

lemma good_diff {k : ℕ} : ∀ {l : List ℕ}, Good k l →
    ∀ i (h : i + 1 < l.length), l[i] - l[i + 1] ∈ l
  | [], h => h.elim
  | [x], _ => by intro i h; simp at h
  | x :: y :: t, h => by
    obtain ⟨_, h2, h3⟩ := h
    intro i hi
    cases i with
    | zero => simpa using List.mem_cons_of_mem x h2
    | succ j =>
      have := good_diff h3 j (by simp at hi ⊢; omega)
      simp only [List.getElem_cons_succ] at this ⊢
      exact List.mem_cons_of_mem _ this

lemma good_of_sorted {k : ℕ} (hk : 1 ≤ k) : ∀ (l : List ℕ), l ≠ [] → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, k ≤ x) → k ∈ l → (∀ i (h : i + 1 < l.length), l[i] - l[i + 1] ∈ l) → Good k l
  | [], h, _, _, _, _ => (h rfl).elim
  | [x], _, _, _, hkl, _ => by simp only [Good]; simpa [eq_comm] using hkl
  | x :: y :: t, _, hp, hge, hkl, hd => by
    have hxy : y ≤ x := List.rel_of_pairwise_cons hp (by simp)
    have hy : k ≤ y := hge y (by simp)
    have h0 := hd 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    have hlt : y < x := by
      by_contra hc
      have : x - y = 0 := by omega
      rw [this] at h0
      have := hge 0 h0; omega
    have htail : ∀ z ∈ y :: t, z ≤ y := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact List.rel_of_pairwise_cons (List.pairwise_cons.1 hp).2 hz
    refine ⟨hlt, ?_, good_of_sorted hk (y :: t) (by simp) (List.pairwise_cons.1 hp).2
      (fun z hz => hge z (List.mem_cons_of_mem _ hz)) ?_ ?_⟩
    · rcases List.mem_cons.1 h0 with h | h
      · omega
      · exact h
    · rcases List.mem_cons.1 hkl with h | h
      · omega
      · exact h
    · intro i hi
      have := hd (i + 1) (by simp at hi ⊢; omega)
      simp only [List.getElem_cons_succ] at this
      rcases List.mem_cons.1 this with h | h
      · have h1 := htail _ (List.getElem_mem (l := y :: t) (n := i) (by omega))
        have h2 := hge _ (List.mem_cons_of_mem x (List.getElem_mem (l := y :: t) hi))
        omega
      · exact h

lemma mem_gen {k : ℕ} (hk : 1 ≤ k) : ∀ n (l : List ℕ), l ∈ gen k n ↔ Good k l ∧ l.length = n + 1
  | 0, l => by
    rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [gen, Good]
  | n + 1, l => by
    simp only [gen, List.mem_flatMap, List.mem_map, mem_gen hk n]
    constructor
    · rintro ⟨m, ⟨hm, hlen⟩, y, hy, rfl⟩
      rcases m with _ | ⟨z, t⟩
      · exact hm.elim
      · have := good_ge hm y hy
        refine ⟨⟨by simp; omega, by simpa using hy, hm⟩, by simp at hlen ⊢; omega⟩
    · rintro ⟨hl, hlen⟩
      rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
      · exact hl.elim
      · simp at hlen
      · obtain ⟨h1, h2, h3⟩ := hl
        refine ⟨y :: t, ⟨h3, by simpa using hlen⟩, x - y, h2, ?_⟩
        simp; omega

lemma gen_nodup {k : ℕ} (hk : 1 ≤ k) : ∀ n, (gen k n).Nodup
  | 0 => by simp [gen]
  | n + 1 => by
    rw [gen, List.nodup_flatMap]
    refine ⟨fun m hm => ?_, ?_⟩
    · have hp := good_pairwise ((mem_gen hk n m).1 hm).1
      refine List.Nodup.map (fun y1 y2 h => ?_) (hp.imp fun h => by omega)
      simp only [List.cons.injEq] at h; omega
    · refine (gen_nodup hk n).imp fun {m1 m2} hne => ?_
      intro c h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨y1, _, rfl⟩ := h1
      obtain ⟨y2, _, h⟩ := h2
      simp only [List.cons.injEq] at h
      exact hne h.2.symm

lemma sort_good {k : ℕ} {l : List ℕ} (h : Good k l) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·)) (Multiset.pairwise_sort _ _)
    ((good_pairwise h).imp le_of_lt)
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

lemma sup_good {k : ℕ} {l : List ℕ} (h : Good k l) : (l : Multiset ℕ).sup = l.headI := by
  rcases l with _ | ⟨x, t⟩
  · exact h.elim
  · rw [← Multiset.cons_coe, Multiset.sup_cons, List.headI_cons]
    apply sup_eq_left.2
    apply Multiset.sup_le.2
    intro b hb
    exact (List.rel_of_pairwise_cons (good_pairwise h) (Multiset.mem_coe.1 hb)).le

lemma mem_admissible {n k : ℕ} (hk : 1 ≤ k) (p : Multiset ℕ) :
    p ∈ admissible n k ↔ ∃ l ∈ gen k n, (l : Multiset ℕ) = p := by
  constructor
  · rintro ⟨_, hcard, hkp, hge, hd⟩
    refine ⟨p.sort (· ≥ ·), (mem_gen hk n _).2 ⟨?_, ?_⟩, Multiset.sort_eq _ _⟩
    · apply good_of_sorted hk
      · intro h
        have := Multiset.length_sort (s := p) (r := (· ≥ ·))
        rw [h] at this; simp at this; omega
      · exact Multiset.pairwise_sort _ _
      · intro x hx; exact hge x ((Multiset.mem_sort _).1 hx)
      · exact (Multiset.mem_sort _).2 hkp
      · intro i h; exact (Multiset.mem_sort _).2 (hd i h)
    · rw [Multiset.length_sort, hcard]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hg, hlen⟩ := (mem_gen hk n l).1 hl
    refine ⟨fun x hx => lt_of_lt_of_le hk (good_ge hg x hx), by simpa using hlen,
      Multiset.mem_coe.2 (good_mem hg), fun x hx => good_ge hg x hx, ?_⟩
    unfold ContainsOwnFirstDifferences
    have key : ∀ L : List ℕ, L = l →
        ∀ i (h : i + 1 < L.length), L[i] - L[i + 1] ∈ (l : Multiset ℕ) := by
      rintro L rfl i h; exact Multiset.mem_coe.2 (good_diff hg i h)
    intro i h
    exact key _ (sort_good hg) i h

lemma sum_flatMap_aux {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma sum_gen_succ (k n : ℕ) (F : List ℕ → ℕ) :
    ((gen k (n + 1)).map F).sum
      = ((gen k n).map fun m => (m.map fun y => F ((m.headI + y) :: m)).sum).sum := by
  rw [gen, List.map_flatMap, sum_flatMap_aux]
  simp only [List.map_map, Function.comp_def]

lemma inner_sum (c s : ℕ) (m : List ℕ) :
    (m.map fun y => c + y + s).sum = m.length * (c + s) + m.sum := by
  induction m with
  | nil => simp
  | cons a t ih => simp [ih]; ring

lemma TW {k : ℕ} (hk : 1 ≤ k) : ∀ n, ((gen k n).map List.headI).sum = k * R n n ∧
    ((gen k n).map List.sum).sum = k * R n (n + 1)
  | 0 => by simp [gen, R, S]
  | n + 1 => by
    obtain ⟨hT, hW⟩ := TW hk n
    have h1 : ((gen k (n + 1)).map List.headI).sum
        = ((gen k n).map fun m => (n + 1) * m.headI + m.sum).sum := by
      rw [sum_gen_succ]
      congr 1
      apply List.map_congr_left
      intro m hm
      have := inner_sum m.headI 0 m
      simp only [add_zero] at this
      simp only [List.headI_cons, this, ((mem_gen hk n m).1 hm).2]
    have h2 : ((gen k (n + 1)).map List.sum).sum
        = ((gen k n).map fun m => (n + 1) * (m.headI + m.sum) + m.sum).sum := by
      rw [sum_gen_succ]
      congr 1
      apply List.map_congr_left
      intro m hm
      simp only [List.sum_cons, inner_sum, ((mem_gen hk n m).1 hm).2]
    rw [List.sum_map_add, List.sum_map_mul_left] at h1
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_add] at h2
    have r1 := R_pascal n n
    have r2 : R (n + 1) (n + 1 + 1) = R (n + 1) (n + 1) + (n + 1) * R n (n + 1) := by
      rw [R_comm (n + 1) (n + 1 + 1), R_pascal (n + 1) n, R_comm (n + 1) n]
    rw [hT, hW] at h1 h2
    rw [r2, r1]
    constructor
    · rw [h1]; ring
    · rw [h2]; ring

private theorem rascoe_conj : ∀ n k : ℕ, 1 ≤ k →
    (admissible n k).Finite ∧ ∑ᶠ p ∈ admissible n k, p.sup = a n * k := by
  intro n k hk
  have hnd : ((gen k n).map Multiset.ofList).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (gen_nodup hk n)
    rw [← sort_good ((mem_gen hk n x).1 hx).1, ← sort_good ((mem_gen hk n y).1 hy).1, hxy]
  have hset : admissible n k = ↑(((gen k n).map Multiset.ofList).toFinset) := by
    ext p
    simp [mem_admissible hk, eq_comm]
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  rw [hset, finsum_mem_coe_finset, List.sum_toFinset _ hnd, List.map_map, a_eq, mul_comm,
    ← (TW hk n).1]
  congr 1
  apply List.map_congr_left
  intro l hl
  exact sup_good ((mem_gen hk n l).1 hl).1

private lemma summable_bessel_term (x : ℝ) :
    Summable (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  have h1 : Summable (fun k : ℕ => (|x / 2| ^ k / (k.factorial : ℝ)) ^ 2) := by
    have h0 : Summable (fun k : ℕ => |x / 2| ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial |x / 2|
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (h0.mul_left (Real.exp |x / 2|))
    have hle : |x / 2| ^ k / (k.factorial : ℝ) ≤ Real.exp |x / 2| := by
      have hterm : |x / 2| ^ k / (k.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), |x / 2| ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum (f := fun j => |x / 2| ^ j / (j.factorial : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hterm.trans (Real.sum_le_exp_of_nonneg (abs_nonneg _) (k + 1))
    calc (|x / 2| ^ k / (k.factorial : ℝ)) ^ 2
        = (|x / 2| ^ k / (k.factorial : ℝ)) * (|x / 2| ^ k / (k.factorial : ℝ)) := sq _
      _ ≤ Real.exp |x / 2| * (|x / 2| ^ k / (k.factorial : ℝ)) := by gcongr
  have h2 : (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) =
      fun k : ℕ => (|x / 2| ^ k / (k.factorial : ℝ)) ^ 2 := by
    ext k
    symm
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
  rw [h2]
  exact h1

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hfn : (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) =
          fun t : ℝ => ((m : ℂ) * Complex.I) * (t : ℂ) := by ext t; ring
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        rw [hfn]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
      have h2 := (Complex.hasDerivAt_exp _).comp θ h1
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const ((m : ℂ) * Complex.I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)).intervalIntegrable
        (-Real.pi) Real.pi)]
    have heq : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (m : ℂ) * (Real.pi : ℂ) * Complex.I =
          (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq, sub_self]

private lemma integral_two_cos_pow (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (2 * Real.cos θ) ^ m =
      if Even m then (2 * Real.pi) * (m.choose (m / 2) : ℝ) else 0 := by
  have hcast : ((∫ θ in (-Real.pi)..Real.pi, (2 * Real.cos θ) ^ m : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, ((2 * Real.cos θ : ℝ) : ℂ) ^ m := by
    simpa using (intervalIntegral.integral_ofReal (f := fun θ => (2 * Real.cos θ) ^ m)).symm
  have hrew : ∀ θ : ℝ, ((2 * Real.cos θ : ℝ) : ℂ) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
        Complex.exp ((((2 * j : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    have hcos : ((2 * Real.cos θ : ℝ) : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
      push_cast
      rw [Complex.cos]
      ring
    rw [hcos, add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (j : ℂ) * ((θ : ℂ) * Complex.I) + ((m - j : ℕ) : ℂ) * -((θ : ℂ) * Complex.I) =
        (((2 * j : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by
      rw [Nat.cast_sub hjm]
      push_cast
      ring
    rw [hexp, mul_comm]
  have hint : ∫ θ in (-Real.pi)..Real.pi, ((2 * Real.cos θ : ℝ) : ℂ) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
        (if ((2 * j : ℤ) - m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
    simp_rw [hrew]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    · intro j _
      exact (by fun_prop : Continuous fun θ : ℝ => (m.choose j : ℂ) *
        Complex.exp ((((2 * j : ℤ) - m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable
        (-Real.pi) Real.pi
  have hsum : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
      (if ((2 * j : ℤ) - m : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) =
      if Even m then ((2 * Real.pi) * (m.choose (m / 2) : ℝ) : ℂ) else 0 := by
    split_ifs with hev
    · obtain ⟨k, rfl⟩ := hev
      have hmem : k ∈ Finset.range (k + k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single k]
      · have h0 : ((2 * k : ℤ) - (k + k : ℕ) : ℤ) = 0 := by omega
        rw [if_pos h0, show (k + k) / 2 = k by omega]
        push_cast; ring
      · intro j _ hjk
        have hne : ((2 * j : ℤ) - (k + k : ℕ) : ℤ) ≠ 0 := by omega
        rw [if_neg hne, mul_zero]
      · intro hk; exact (hk hmem).elim
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ((2 * j : ℤ) - (m : ℕ) : ℤ) ≠ 0 := by
        intro h
        exact hev ⟨j, by omega⟩
      rw [if_neg hne, mul_zero]
  apply Complex.ofReal_injective
  rw [hcast, hint, hsum]
  split_ifs <;> simp

private lemma hasSum_exp_real (y : ℝ) :
    HasSum (fun m : ℕ => y ^ m / (m.factorial : ℝ)) (Real.exp y) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma besselI0_eq_integral (x : ℝ) :
    besselI0 (2 * x) = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * x * Real.cos θ) := by
  have hdom : Tendsto (fun N : ℕ =>
      ∫ θ in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (2 * N), (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ))
      atTop (nhds (∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * x * Real.cos θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (2 * |x|)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N =>
        (by fun_prop : Continuous fun θ => ∑ m ∈ Finset.range (2 * N),
          (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ)).aestronglyMeasurable
    · refine Eventually.of_forall fun N => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs]
      calc |∑ m ∈ Finset.range (2 * N), (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ)|
          ≤ ∑ m ∈ Finset.range (2 * N), |(2 * x * Real.cos θ) ^ m / (m.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (2 * N), (2 * |x|) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_div, abs_pow, Nat.abs_cast]
            gcongr
            calc |2 * x * Real.cos θ| = 2 * |x| * |Real.cos θ| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ 2 * |x| * 1 := by gcongr; exact Real.abs_cos_le_one θ
              _ = 2 * |x| := mul_one _
        _ ≤ Real.exp (2 * |x|) :=
            Real.sum_le_exp_of_nonneg (by positivity) (2 * N)
    · refine Eventually.of_forall fun θ _ => ?_
      have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
        Filter.tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N) tendsto_id
      exact (hasSum_exp_real (2 * x * Real.cos θ)).tendsto_sum_nat.comp h2N
  have hpart : ∀ N : ℕ,
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (2 * N), (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ) =
      ∑ k ∈ Finset.range N, x ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
    intro N
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      have hterm : ∀ m : ℕ,
          (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ) =
          if Even m then x ^ m / (((m / 2).factorial : ℝ) ^ 2) else 0 := by
        intro m
        have h1 : (fun θ => (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ)) =
            fun θ => (x ^ m / (m.factorial : ℝ)) * (2 * Real.cos θ) ^ m := by
          ext θ; ring
        rw [h1, intervalIntegral.integral_const_mul, integral_two_cos_pow]
        split_ifs with hev
        · obtain ⟨k, rfl⟩ := hev
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hch : ((k + k).choose k : ℝ) = ((k + k).factorial : ℝ) / ((k.factorial : ℝ) ^ 2) := by
            have := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + k by omega)
            have hnat : (k + k).choose k * k.factorial ^ 2 = (k + k).factorial := by
              rw [sq, ← mul_assoc]
              simpa [Nat.add_sub_cancel] using this
            have hcast : ((k + k).choose k : ℝ) * ((k.factorial : ℝ) ^ 2) = ((k + k).factorial : ℝ) := by
              exact_mod_cast hnat
            exact eq_div_of_mul_eq (by positivity) hcast
          rw [show (k + k) / 2 = k by omega, hch]
          have hfac : ((k + k).factorial : ℝ) ≠ 0 := by positivity
          field_simp [hpi, hfac]
        · simp
      simp_rw [hterm]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ]
        have hodd : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
        have hev : Even (2 * N) := ⟨N, by ring⟩
        simp [hodd, hev]
    · intro m _
      exact (by fun_prop : Continuous fun θ => (2 * x * Real.cos θ) ^ m / (m.factorial : ℝ)).intervalIntegrable
        (-Real.pi) Real.pi
  have hlim1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, x ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
      atTop (nhds ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * x * Real.cos θ))) := by
    simp_rw [← hpart]
    exact hdom.const_mul (1 / (2 * Real.pi))
  have hlim2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, x ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
      atTop (nhds (besselI0 (2 * x))) := by
    have hsum : Summable (fun k : ℕ => x ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
      simpa using summable_bessel_term (2 * x)
    simpa [besselI0] using hsum.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim2 hlim1

/-! ### Step 2: Laplace asymptotic of `besselI0 (2 * x)` -/

private lemma besselI0_eq_integral_zero_pi (x : ℝ) :
    besselI0 (2 * x) = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * x * Real.cos θ) := by
  rw [besselI0_eq_integral]
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, Real.exp (2 * x * Real.cos θ) =
      (∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (2 * x * Real.cos θ)) +
      (∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * x * Real.cos θ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun θ => Real.exp (2 * x * Real.cos θ)).intervalIntegrable (-Real.pi) 0)
      ((by fun_prop : Continuous fun θ => Real.exp (2 * x * Real.cos θ)).intervalIntegrable 0 Real.pi)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (2 * x * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * x * Real.cos θ) := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ => Real.exp (2 * x * Real.cos θ))
    simpa [Real.cos_neg] using h1.symm
  rw [hsplit, hneg]
  ring

private lemma mul_cos_le_sin {δ u : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hu0 : 0 ≤ u) (huδ : u ≤ δ) : u * Real.cos δ ≤ Real.sin u := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos δ
  have hmono : MonotoneOn f (Set.Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (by fun_prop : Continuous f).continuousOn
      (by fun_prop : Differentiable ℝ f).differentiableOn ?_
    intro t ht
    have h1 : HasDerivAt f (Real.cos t - Real.cos δ) t := by
      have h2 : HasDerivAt (fun s : ℝ => Real.sin s - s * Real.cos δ) (Real.cos t - 1 * Real.cos δ) t :=
        (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).mul_const (Real.cos δ))
      simpa only [one_mul] using h2
    rw [h1.deriv]
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have htδ : t ≤ δ := (interior_subset ht).2
    have hcos : Real.cos δ ≤ Real.cos t :=
      Real.strictAntiOn_cos.antitoneOn ⟨ht0, htδ.trans (by linarith [Real.pi_pos])⟩
        ⟨hδ0, by linarith [Real.pi_pos]⟩ htδ
    linarith
  have hle := hmono ⟨le_rfl, hδ0⟩ ⟨hu0, huδ⟩ hu0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

private lemma one_sub_cos_bounds {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθδ : θ ≤ δ) :
    (Real.cos (δ / 2) ^ 2 / 2) * θ ^ 2 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have htrig : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  rw [htrig]
  constructor
  · have hsin := mul_cos_le_sin (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
      (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ δ / 2)
    have hcos_nonneg : 0 ≤ Real.cos (δ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hmul_nonneg : 0 ≤ (θ / 2) * Real.cos (δ / 2) := by positivity
    nlinarith
  · have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact sq_le_sq.mpr (by simpa [abs_abs] using hsin)
    linarith

private lemma integral_gaussian_Ioi_one :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) = Real.sqrt Real.pi / 2 := by
  have hfull : ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  have hint : Integrable (fun u : ℝ => Real.exp (-(u ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint
  rw [Set.compl_Iic] at hsplit
  have hsym : ∫ u in Set.Iic (0 : ℝ), Real.exp (-(u ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2)) := by
    have h1 := integral_comp_neg_Ioi (f := fun u : ℝ => Real.exp (-(u ^ 2))) (0 : ℝ)
    simp only [neg_zero, neg_sq] at h1
    exact h1.symm
  linarith

private lemma tendsto_sqrt_mul_integral_one_sub_cos :
    Tendsto (fun x : ℝ => Real.sqrt x * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)))
      atTop (nhds (Real.sqrt Real.pi / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hlim_cos : Tendsto (fun δ : ℝ => Real.sqrt Real.pi / (2 * Real.cos (δ / 2))) (nhds 0)
      (nhds (Real.sqrt Real.pi / 2)) := by
    have hc : ContinuousAt (fun δ : ℝ => Real.sqrt Real.pi / (2 * Real.cos (δ / 2))) 0 := by
      refine continuousAt_const.div ?_ (by simp)
      fun_prop
    simpa using hc.tendsto
  have hδ_ev := hlim_cos.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hδ_ev
  let δ : ℝ := min (r / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by linarith)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_pi2 : δ ≤ Real.pi / 2 := (min_le_right _ _).trans (by linarith)
  have hδ_le_pi : δ ≤ Real.pi := hδ_le_pi2.trans (by linarith)
  have hcos_pos : 0 < Real.cos (δ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_bound : Real.sqrt Real.pi / (2 * Real.cos (δ / 2)) < Real.sqrt Real.pi / 2 + ε / 2 := by
    have hball := hr_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq] at hball
    linarith [(abs_lt.mp hball).2]
  have hgauss_lim : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, Real.exp (-(u ^ 2)))
      atTop (nhds (Real.sqrt Real.pi / 2)) := by
    rw [← integral_gaussian_Ioi_one]
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (by simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn) tendsto_id
  have hlow_lim : Tendsto (fun x : ℝ => ∫ u in (0 : ℝ)..(Real.sqrt x * δ), Real.exp (-(u ^ 2)))
      atTop (nhds (Real.sqrt Real.pi / 2)) :=
    hgauss_lim.comp (Real.tendsto_sqrt_atTop.atTop_mul_const hδ_pos)
  have h1c_pos : 0 < 2 * (1 - Real.cos δ) := by
    have hlt : Real.cos δ < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
      simpa using this
    linarith
  have htail_lim : Tendsto (fun x : ℝ => Real.pi * Real.sqrt x * Real.exp (-2 * x * (1 - Real.cos δ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(2 * (1 - Real.cos δ) * x))) atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := h0.comp (tendsto_id.const_mul_atTop h1c_pos)
      have h3 := h2.const_mul (2 * (1 - Real.cos δ))⁻¹
      simp only [mul_zero] at h3
      refine h3.congr' (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, id_eq, pow_one]
      have hne : 1 - Real.cos δ ≠ 0 := by linarith
      field_simp [hne]
    refine squeeze_zero' ?_ ?_ (by simpa using h1.const_mul Real.pi)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hsq : Real.sqrt x ≤ x := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have hexp : -2 * x * (1 - Real.cos δ) = -(2 * (1 - Real.cos δ) * x) := by ring
      rw [hexp]
      have hnn : 0 ≤ Real.pi * Real.exp (-(2 * (1 - Real.cos δ) * x)) := by positivity
      nlinarith
  obtain ⟨X1, hX1⟩ := (Metric.tendsto_atTop.mp hlow_lim) ε hε
  obtain ⟨X2, hX2⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  refine ⟨max (max X1 X2) 1, fun x hx => ?_⟩
  have hx1 : X1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : X2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
  have hsplit : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) =
      (∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ))) +
      (∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun θ => Real.exp (-2 * x * (1 - Real.cos θ))).intervalIntegrable 0 δ)
      ((by fun_prop : Continuous fun θ => Real.exp (-2 * x * (1 - Real.cos θ))).intervalIntegrable δ Real.pi)).symm
  have htail_nonneg : 0 ≤ ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) :=
    intervalIntegral.integral_nonneg hδ_le_pi fun θ _ => (Real.exp_pos _).le
  have htail_upper : ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) ≤
      Real.pi * Real.exp (-2 * x * (1 - Real.cos δ)) := by
    calc ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ))
        ≤ ∫ _θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos δ)) := by
          refine intervalIntegral.integral_mono_on hδ_le_pi
            ((by fun_prop : Continuous fun θ => Real.exp (-2 * x * (1 - Real.cos θ))).intervalIntegrable δ Real.pi)
            intervalIntegrable_const fun θ hθ => ?_
          apply Real.exp_le_exp.mpr
          have hcos : Real.cos θ ≤ Real.cos δ :=
            Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_le_pi⟩ ⟨hδ_pos.le.trans hθ.1, hθ.2⟩ hθ.1
          nlinarith
      _ = (Real.pi - δ) * Real.exp (-2 * x * (1 - Real.cos δ)) := by simp
      _ ≤ Real.pi * Real.exp (-2 * x * (1 - Real.cos δ)) := by
          have : 0 ≤ Real.exp (-2 * x * (1 - Real.cos δ)) := (Real.exp_pos _).le
          nlinarith
  have hmain_lower : ∫ u in (0 : ℝ)..(Real.sqrt x * δ), Real.exp (-(u ^ 2)) ≤
      Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ)) := by
    have h1 : ∫ θ in (0 : ℝ)..δ, Real.exp (-x * θ ^ 2) ≤
        ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ)) := by
      refine intervalIntegral.integral_mono_on hδ_pos.le
        ((by fun_prop : Continuous fun θ => Real.exp (-x * θ ^ 2)).intervalIntegrable 0 δ)
        ((by fun_prop : Continuous fun θ => Real.exp (-2 * x * (1 - Real.cos θ))).intervalIntegrable 0 δ)
        fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hb := (one_sub_cos_bounds hδ_pos.le hδ_le_pi2 hθ.1 hθ.2).2
      nlinarith
    have hsub : Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-x * θ ^ 2) =
        ∫ u in (0 : ℝ)..(Real.sqrt x * δ), Real.exp (-(u ^ 2)) := by
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := δ)
        (f := fun u => Real.exp (-(u ^ 2))) hne
      simp only [mul_zero] at hcomp
      have hrew : (fun θ : ℝ => Real.exp (-((Real.sqrt x * θ) ^ 2))) =
          fun θ : ℝ => Real.exp (-x * θ ^ 2) := by
        ext θ; congr 1; rw [mul_pow, Real.sq_sqrt hx_pos.le]; ring
      rw [hrew, smul_eq_mul] at hcomp
      rw [hcomp]
      field_simp [hne]
    rw [← hsub]
    exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
  have hmain_upper : Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ)) ≤
      Real.sqrt Real.pi / (2 * Real.cos (δ / 2)) := by
    let c : ℝ := Real.cos (δ / 2)
    have h1 : ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ)) ≤
        ∫ θ in (0 : ℝ)..δ, Real.exp (-(c ^ 2 * x) * θ ^ 2) := by
      refine intervalIntegral.integral_mono_on hδ_pos.le
        ((by fun_prop : Continuous fun θ => Real.exp (-2 * x * (1 - Real.cos θ))).intervalIntegrable 0 δ)
        ((by fun_prop : Continuous fun θ => Real.exp (-(c ^ 2 * x) * θ ^ 2)).intervalIntegrable 0 δ)
        fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hb := (one_sub_cos_bounds hδ_pos.le hδ_le_pi2 hθ.1 hθ.2).1
      nlinarith
    have hsub : (c * Real.sqrt x) * ∫ θ in (0 : ℝ)..δ, Real.exp (-(c ^ 2 * x) * θ ^ 2) =
        ∫ u in (0 : ℝ)..(c * Real.sqrt x * δ), Real.exp (-(u ^ 2)) := by
      have hne : c * Real.sqrt x ≠ 0 := mul_ne_zero hcos_pos.ne' (Real.sqrt_pos.mpr hx_pos).ne'
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := δ)
        (f := fun u => Real.exp (-(u ^ 2))) hne
      simp only [mul_zero] at hcomp
      have hrew : (fun θ : ℝ => Real.exp (-((c * Real.sqrt x * θ) ^ 2))) =
          fun θ : ℝ => Real.exp (-(c ^ 2 * x) * θ ^ 2) := by
        ext θ; congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt hx_pos.le]; ring
      rw [hrew, smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hle_full : ∫ u in (0 : ℝ)..(c * Real.sqrt x * δ), Real.exp (-(u ^ 2)) ≤
        Real.sqrt Real.pi / 2 := by
      rw [← integral_gaussian_Ioi_one, intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn)
        (Eventually.of_forall fun u => (Real.exp_pos _).le)
        (Eventually.of_forall fun u hu => hu.1)
    have h2 : c * (Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ))) ≤
        Real.sqrt Real.pi / 2 := by
      calc c * (Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-2 * x * (1 - Real.cos θ)))
          ≤ c * (Real.sqrt x * ∫ θ in (0 : ℝ)..δ, Real.exp (-(c ^ 2 * x) * θ ^ 2)) := by
            gcongr
        _ = (c * Real.sqrt x) * ∫ θ in (0 : ℝ)..δ, Real.exp (-(c ^ 2 * x) * θ ^ 2) := by ring
        _ = ∫ u in (0 : ℝ)..(c * Real.sqrt x * δ), Real.exp (-(u ^ 2)) := hsub
        _ ≤ Real.sqrt Real.pi / 2 := hle_full
    rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
    linarith
  rw [Real.dist_eq, abs_lt]
  have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hX1 x hx1)
  have h2 : Real.pi * Real.sqrt x * Real.exp (-2 * x * (1 - Real.cos δ)) < ε / 2 := by
    have h := hX2 x hx2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  rw [hsplit, mul_add]
  constructor
  · have : 0 ≤ Real.sqrt x * ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) :=
      mul_nonneg (Real.sqrt_nonneg x) htail_nonneg
    linarith
  · have htu : Real.sqrt x * ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) ≤
        Real.pi * Real.sqrt x * Real.exp (-2 * x * (1 - Real.cos δ)) := by
      calc Real.sqrt x * ∫ θ in δ..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ))
          ≤ Real.sqrt x * (Real.pi * Real.exp (-2 * x * (1 - Real.cos δ))) :=
            mul_le_mul_of_nonneg_left htail_upper (Real.sqrt_nonneg x)
        _ = Real.pi * Real.sqrt x * Real.exp (-2 * x * (1 - Real.cos δ)) := by ring
    linarith

private lemma tendsto_besselI0_asymp :
    Tendsto (fun x : ℝ =>
        besselI0 (2 * x) / (Real.exp (2 * x) / (2 * Real.sqrt Real.pi * Real.sqrt x)))
      atTop (nhds 1) := by
  have h1 := tendsto_sqrt_mul_integral_one_sub_cos.const_mul (2 / Real.sqrt Real.pi)
  have htarget : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne]
  rw [htarget] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [besselI0_eq_integral_zero_pi]
  have hrew : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-2 * x * (1 - Real.cos θ)) =
      Real.exp (-2 * x) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * x * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Real.exp_add]
    congr 1; ring
  rw [hrew]
  set I := ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * x * Real.cos θ)
  have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hexp : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hspi, hsx, hpi_ne, (Real.exp_pos (2 * x)).ne']
  rw [Real.sq_sqrt Real.pi_pos.le, mul_comm]

/-! ### Step 3: Ratio `(a n / n!) / besselI0 (2 * √n) → exp (-1/2)` -/

private noncomputable def pWeight (n k : ℕ) : ℝ :=
  if k ≤ n then ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) else 0

private noncomputable def wTerm (n k : ℕ) : ℝ :=
  (n : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)

private lemma wTerm_nonneg (n k : ℕ) : 0 ≤ wTerm n k := by
  unfold wTerm; positivity

private lemma besselI0_two_sqrt (n : ℕ) :
    besselI0 (2 * Real.sqrt (n : ℝ)) = ∑' k : ℕ, wTerm n k := by
  unfold besselI0 wTerm
  congr 1
  ext k
  have h1 : (2 * Real.sqrt (n : ℝ) / 2) ^ (2 * k) = (n : ℝ) ^ k := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h1]

private lemma summable_wTerm (n : ℕ) : Summable (wTerm n) := by
  have h := summable_bessel_term (2 * Real.sqrt (n : ℝ))
  have heq : (fun k : ℕ => (2 * Real.sqrt (n : ℝ) / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) = wTerm n := by
    ext k
    unfold wTerm
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rwa [heq] at h

private lemma besselI0_two_sqrt_pos (n : ℕ) : 0 < besselI0 (2 * Real.sqrt (n : ℝ)) := by
  rw [besselI0_two_sqrt]
  have h0 : wTerm n 0 = 1 := by simp [wTerm]
  have hle : wTerm n 0 ≤ ∑' k : ℕ, wTerm n k :=
    (summable_wTerm n).le_tsum 0 (fun k _ => wTerm_nonneg n k)
  linarith

private lemma pWeight_nonneg (n k : ℕ) : 0 ≤ pWeight n k := by
  unfold pWeight
  split_ifs with hkn
  · refine Finset.prod_nonneg fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hj_lt.le.trans hkn)
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · omega
    · have : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr hjn
      linarith
  · exact le_rfl

private lemma pWeight_le_one (n k : ℕ) : pWeight n k ≤ 1 := by
  unfold pWeight
  split_ifs with hkn
  · refine Finset.prod_le_one (fun j hj => ?_) (fun j _ => ?_)
    · have hj_lt : j < k := Finset.mem_range.mp hj
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · omega
      · have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hj_lt.le.trans hkn)
        have : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr hjn
        linarith
    · have : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
      linarith
  · exact zero_le_one

private lemma a_div_factorial_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℝ) / (n.factorial : ℝ) = ∑' k : ℕ, pWeight n k * wTerm n k := by
  have htsum : ∑' k : ℕ, pWeight n k * wTerm n k =
      ∑ k ∈ Finset.range (n + 1), pWeight n k * wTerm n k := by
    refine tsum_eq_sum fun k hk => ?_
    have hgt : ¬ k ≤ n := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    simp [pWeight, hgt]
  rw [htsum]
  have hsum_choose : (a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (k.factorial : ℝ) := by
    unfold a
    rw [Nat.cast_sum, Finset.sum_div]
    rw [← Finset.sum_range_reflect (fun k => (n.choose k : ℝ) / (k.factorial : ℝ)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.choose_symm hin]
    have hfac := Nat.choose_mul_factorial_mul_factorial hin
    have hcast : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hfac
    have hne1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_div_iff hne1 hne2, ← hcast]
    ring
  rw [hsum_choose]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [pWeight, if_pos hkn, wTerm]
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
    have hnat : n.choose k * k.factorial = n.descFactorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((n.choose k * k.factorial : ℕ) : ℝ) = (n.descFactorial k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul] at hcast
    rw [hcast, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le.trans hkn
    rw [Nat.cast_sub hjn]
  have hprod : (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ))) * (n : ℝ) ^ k =
      ∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ)) := by
    have hpow : (n : ℝ) ^ k = ∏ _j ∈ Finset.range k, (n : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  calc (n.choose k : ℝ) / (k.factorial : ℝ)
      = ((n.choose k : ℝ) * (k.factorial : ℝ)) / ((k.factorial : ℝ) ^ 2) := by
          field_simp [hkf]
    _ = (∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ))) / ((k.factorial : ℝ) ^ 2) := by rw [hdesc]
    _ = ((∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ))) * (n : ℝ) ^ k) / ((k.factorial : ℝ) ^ 2) := by
          rw [hprod]
    _ = (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ))) * ((n : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)) := by
          ring

private lemma besselI0_le_exp (y : ℝ) (hy : 0 ≤ y) : besselI0 (2 * y) ≤ Real.exp (2 * y) := by
  rw [besselI0_eq_integral_zero_pi]
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * y * Real.cos θ) ≤
      ∫ _θ in (0 : ℝ)..Real.pi, Real.exp (2 * y) := by
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      ((by fun_prop : Continuous fun θ => Real.exp (2 * y * Real.cos θ)).intervalIntegrable 0 Real.pi)
      intervalIntegrable_const fun θ _ => ?_
    apply Real.exp_le_exp.mpr
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith
  have h2 : ∫ _θ in (0 : ℝ)..Real.pi, Real.exp (2 * y) = Real.pi * Real.exp (2 * y) := by simp
  rw [h2] at h1
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * y * Real.cos θ)
      ≤ (1 / Real.pi) * (Real.pi * Real.exp (2 * y)) := by gcongr
    _ = Real.exp (2 * y) := by field_simp [hpi.ne']

private lemma r_sub_r_mul_log_lt_one {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r - r * Real.log r < 1 := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr hr) (inv_ne_one.mpr hr1)
  rw [Real.log_inv] at h
  have hmul := mul_lt_mul_of_pos_left h hr
  rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at hmul
  linarith

private lemma chernoff_tail_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∑' k : ℕ, if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
        then wTerm n k else 0) ≤
      Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
      Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε))) := by
  have hsum_r : ∀ r : ℝ, 0 < r →
      (∑' k : ℕ, r ^ (2 * k) * wTerm n k) ≤ Real.exp (2 * r * Real.sqrt (n : ℝ)) := by
    intro r hr
    have heq : (fun k : ℕ => r ^ (2 * k) * wTerm n k) =
        fun k : ℕ => ((2 * (r * Real.sqrt (n : ℝ))) / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
      ext k
      unfold wTerm
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, pow_mul (Real.sqrt (n : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    rw [heq]
    simpa [besselI0, mul_assoc] using besselI0_le_exp (r * Real.sqrt (n : ℝ)) (by positivity)
  have hlow : (∑' k : ℕ, if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) then wTerm n k else 0) ≤
      Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) := by
    set r : ℝ := 1 - ε
    have hr0 : 0 < r := by linarith
    have hr1 : r ≤ 1 := by linarith
    have hr_summable : Summable (fun k : ℕ => r ^ (2 * k) * wTerm n k) := by
      have heq : (fun k : ℕ => r ^ (2 * k) * wTerm n k) =
          fun k : ℕ => ((2 * (r * Real.sqrt (n : ℝ))) / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
        ext k; unfold wTerm
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, pow_mul (Real.sqrt (n : ℝ)),
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      rw [heq]; exact summable_bessel_term _
    have hlow_sum : Summable (fun k : ℕ => if (k : ℝ) < r * Real.sqrt (n : ℝ) then wTerm n k else 0) :=
      (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
    have hpt : ∀ k : ℕ,
        (if (k : ℝ) < r * Real.sqrt (n : ℝ) then wTerm n k else 0) ≤
          Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * (r ^ (2 * k) * wTerm n k) := by
      intro k
      split_ifs with hk
      · have hpow : r ^ (2 * k) = Real.exp ((2 * (k : ℝ)) * Real.log r) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0]
          push_cast; ring
        rw [← mul_assoc, hpow, ← Real.exp_add]
        have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
        have hexp_ge : 0 ≤ -2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r := by
          have : -2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r =
              2 * ((k : ℝ) - r * Real.sqrt (n : ℝ)) * Real.log r := by ring
          rw [this]
          have h1 : (k : ℝ) - r * Real.sqrt (n : ℝ) ≤ 0 := by linarith
          nlinarith
        have hge1 : 1 ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r) :=
          Real.one_le_exp hexp_ge
        calc wTerm n k = 1 * wTerm n k := (one_mul _).symm
          _ ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r) * wTerm n k :=
              mul_le_mul_of_nonneg_right hge1 (wTerm_nonneg n k)
      · have : 0 ≤ wTerm n k := wTerm_nonneg n k
        positivity
    calc (∑' k : ℕ, if (k : ℝ) < r * Real.sqrt (n : ℝ) then wTerm n k else 0)
        ≤ ∑' k : ℕ, Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * (r ^ (2 * k) * wTerm n k) :=
          hlow_sum.tsum_le_tsum hpt (hr_summable.mul_left _)
      _ = Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * ∑' k : ℕ, r ^ (2 * k) * wTerm n k :=
          tsum_mul_left
      _ ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * Real.exp (2 * r * Real.sqrt (n : ℝ)) := by
          gcongr; exact hsum_r r hr0
      _ = Real.exp (2 * Real.sqrt (n : ℝ) * (r - r * Real.log r)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hup : (∑' k : ℕ, if (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0) ≤
      Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε))) := by
    set r : ℝ := 1 + ε
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hr_summable : Summable (fun k : ℕ => r ^ (2 * k) * wTerm n k) := by
      have heq : (fun k : ℕ => r ^ (2 * k) * wTerm n k) =
          fun k : ℕ => ((2 * (r * Real.sqrt (n : ℝ))) / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) := by
        ext k; unfold wTerm
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, pow_mul (Real.sqrt (n : ℝ)),
          Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      rw [heq]; exact summable_bessel_term _
    have hup_sum : Summable (fun k : ℕ => if r * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0) :=
      (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
    have hpt : ∀ k : ℕ,
        (if r * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0) ≤
          Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * (r ^ (2 * k) * wTerm n k) := by
      intro k
      split_ifs with hk
      · have hpow : r ^ (2 * k) = Real.exp ((2 * (k : ℝ)) * Real.log r) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0]
          push_cast; ring
        rw [← mul_assoc, hpow, ← Real.exp_add]
        have hlog_pos : 0 ≤ Real.log r := Real.log_nonneg hr1
        have hexp_ge : 0 ≤ -2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r := by
          have : -2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r =
              2 * ((k : ℝ) - r * Real.sqrt (n : ℝ)) * Real.log r := by ring
          rw [this]
          have h1 : 0 ≤ (k : ℝ) - r * Real.sqrt (n : ℝ) := by linarith
          nlinarith
        have hge1 : 1 ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r) :=
          Real.one_le_exp hexp_ge
        calc wTerm n k = 1 * wTerm n k := (one_mul _).symm
          _ ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r + 2 * (k : ℝ) * Real.log r) * wTerm n k :=
              mul_le_mul_of_nonneg_right hge1 (wTerm_nonneg n k)
      · have : 0 ≤ wTerm n k := wTerm_nonneg n k
        positivity
    calc (∑' k : ℕ, if r * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0)
        ≤ ∑' k : ℕ, Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * (r ^ (2 * k) * wTerm n k) :=
          hup_sum.tsum_le_tsum hpt (hr_summable.mul_left _)
      _ = Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * ∑' k : ℕ, r ^ (2 * k) * wTerm n k :=
          tsum_mul_left
      _ ≤ Real.exp (-2 * r * Real.sqrt (n : ℝ) * Real.log r) * Real.exp (2 * r * Real.sqrt (n : ℝ)) := by
          gcongr; exact hsum_r r hr0
      _ = Real.exp (2 * Real.sqrt (n : ℝ) * (r - r * Real.log r)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hsum_low : Summable (fun k : ℕ => if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) then wTerm n k else 0) :=
    (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
  have hsum_up : Summable (fun k : ℕ => if (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0) :=
    (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
  have hsum_or : Summable (fun k : ℕ =>
      if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
      then wTerm n k else 0) :=
    (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
  have hle_add : (∑' k : ℕ, if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
        then wTerm n k else 0) ≤
      (∑' k : ℕ, if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) then wTerm n k else 0) +
      (∑' k : ℕ, if (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ) then wTerm n k else 0) := by
    rw [← hsum_low.tsum_add hsum_up]
    refine hsum_or.tsum_le_tsum (fun k => ?_) (hsum_low.add hsum_up)
    have hw := wTerm_nonneg n k
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith
    · rcases h1 with h | h <;> contradiction
    · linarith
    · linarith
    · linarith
    · linarith
  linarith

private lemma log_one_sub_bounds {t : ℝ} (ht1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t := by
  have hpos : 0 < 1 - t := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hfrac : (1 - t)⁻¹ - 1 ≤ t + 2 * t ^ 2 := by
      have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [hpos.ne']; ring
      rw [h1, div_le_iff₀ hpos]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

private lemma pWeight_window_bounds {n k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hn : (16 : ℝ) ≤ (n : ℝ))
    (hk_lo : (1 - ε) * Real.sqrt (n : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (1 + ε) * Real.sqrt (n : ℝ)) :
    Real.exp (-(1 + ε) ^ 2 / 2 - 2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ)) ≤ pWeight n k ∧
    pWeight n k ≤ Real.exp (-(1 - ε) ^ 2 / 2 + (1 + ε) / (2 * Real.sqrt (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge4 : 4 ≤ Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hn
  have hkn_real : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have : (1 + ε) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) / 2) := by nlinarith
    rw [← mul_div_assoc, Real.mul_self_sqrt hn_pos.le] at this
    linarith
  have hkn : k ≤ n := by exact_mod_cast (by linarith : (k : ℝ) ≤ (n : ℝ))
  simp only [pWeight, if_pos hkn]
  have hpos_fac : ∀ j ∈ Finset.range k, 0 < 1 - (j : ℝ) / (n : ℝ) := by
    intro j hj
    have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
    have : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ)) :=
    Finset.prod_pos hpos_fac
  rw [← Real.exp_log hprod_pos]
  have hlog_eq : Real.log (∏ j ∈ Finset.range k, (1 - (j : ℝ) / (n : ℝ))) =
      ∑ j ∈ Finset.range k, Real.log (1 - (j : ℝ) / (n : ℝ)) :=
    Real.log_prod fun j hj => (hpos_fac j hj).ne'
  rw [hlog_eq]
  have hsum_j : ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
      simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two k
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp
    · have hcast : (2 : ℝ) * ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have h1 : ((2 * ∑ j ∈ Finset.range k, j : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hkpos] at h1
        simpa using h1
      linarith
  have hsum_j2 : ∑ j ∈ Finset.range k, ((j : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 := by
    calc ∑ j ∈ Finset.range k, (j : ℝ) ^ 2
        ≤ ∑ _j ∈ Finset.range k, (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
          nlinarith
      _ = (k : ℝ) * (k : ℝ) ^ 2 := by simp
      _ = (k : ℝ) ^ 3 := by ring
  constructor
  · apply Real.exp_le_exp.mpr
    have hlo : ∑ j ∈ Finset.range k, (-(j : ℝ) / (n : ℝ) - 2 * ((j : ℝ) / (n : ℝ)) ^ 2) ≤
        ∑ j ∈ Finset.range k, Real.log (1 - (j : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have ht1 : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
      have hb := (log_one_sub_bounds ht1).1
      rw [← neg_div] at hb
      linarith
    have hrew : ∑ j ∈ Finset.range k, (-(j : ℝ) / (n : ℝ) - 2 * ((j : ℝ) / (n : ℝ)) ^ 2) =
        -((∑ j ∈ Finset.range k, (j : ℝ)) / (n : ℝ)) -
        (2 / ((n : ℝ) ^ 2)) * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.mul_sum]
      congr 1
      · simp [neg_div, Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hrew, hsum_j] at hlo
    have hk_sq : (k : ℝ) ^ 2 ≤ (1 + ε) ^ 2 * (n : ℝ) := by
      calc (k : ℝ) ^ 2 ≤ ((1 + ε) * Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
        _ = (1 + ε) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := mul_pow _ _ _
        _ = (1 + ε) ^ 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    have hk_cube : (k : ℝ) ^ 3 ≤ (1 + ε) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      calc (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) := by ring
        _ ≤ ((1 + ε) ^ 2 * (n : ℝ)) * ((1 + ε) * Real.sqrt (n : ℝ)) := by
            gcongr
        _ = (1 + ε) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    have hterm1 : (k : ℝ) * ((k : ℝ) - 1) / 2 / (n : ℝ) ≤ (1 + ε) ^ 2 / 2 := by
      have : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
      rw [div_le_iff₀ hn_pos]
      linarith
    have hterm2 : (2 / ((n : ℝ) ^ 2)) * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2 ≤
        2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ) := by
      calc (2 / ((n : ℝ) ^ 2)) * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2
          ≤ (2 / ((n : ℝ) ^ 2)) * (k : ℝ) ^ 3 := by gcongr
        _ ≤ (2 / ((n : ℝ) ^ 2)) * ((1 + ε) ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by gcongr
        _ = 2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ) := by
            field_simp [hn_pos.ne', hsq_pos.ne']
            exact Real.sq_sqrt hn_pos.le
    linarith
  · apply Real.exp_le_exp.mpr
    have hhi : ∑ j ∈ Finset.range k, Real.log (1 - (j : ℝ) / (n : ℝ)) ≤
        ∑ j ∈ Finset.range k, (-(j : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have ht1 : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
      have hb := (log_one_sub_bounds ht1).2
      rw [← neg_div] at hb
      linarith
    have hrew : ∑ j ∈ Finset.range k, (-(j : ℝ) / (n : ℝ)) =
        -((∑ j ∈ Finset.range k, (j : ℝ)) / (n : ℝ)) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
    rw [hrew, hsum_j] at hhi
    have hk_sq : (1 - ε) ^ 2 * (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1m : 0 ≤ (1 - ε) * Real.sqrt (n : ℝ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      calc (1 - ε) ^ 2 * (n : ℝ) = (1 - ε) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt hn_pos.le]
        _ = ((1 - ε) * Real.sqrt (n : ℝ)) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ (k : ℝ) ^ 2 := by nlinarith
    have hterm : (1 - ε) ^ 2 / 2 - (1 + ε) / (2 * Real.sqrt (n : ℝ)) ≤
        (k : ℝ) * ((k : ℝ) - 1) / 2 / (n : ℝ) := by
      have hk_div : (k : ℝ) / (2 * (n : ℝ)) ≤ (1 + ε) / (2 * Real.sqrt (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith
      have h1 : (k : ℝ) * ((k : ℝ) - 1) / 2 / (n : ℝ) =
          (k : ℝ) ^ 2 / (2 * (n : ℝ)) - (k : ℝ) / (2 * (n : ℝ)) := by ring
      have h2 : (1 - ε) ^ 2 / 2 ≤ (k : ℝ) ^ 2 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    linarith

private lemma tendsto_tail_ratio_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ =>
      (Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
       Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε)))) /
      besselI0 (2 * Real.sqrt (n : ℝ))) atTop (nhds 0) := by
  have hc1 : 0 < 1 - ((1 - ε) - (1 - ε) * Real.log (1 - ε)) := by
    have := r_sub_r_mul_log_lt_one (by linarith : 0 < 1 - ε) (by linarith : 1 - ε ≠ 1)
    linarith
  have hc2 : 0 < 1 - ((1 + ε) - (1 + ε) * Real.log (1 + ε)) := by
    have := r_sub_r_mul_log_lt_one (by linarith : 0 < 1 + ε) (by linarith : 1 + ε ≠ 1)
    linarith
  let c : ℝ := min (1 - ((1 - ε) - (1 - ε) * Real.log (1 - ε)))
                   (1 - ((1 + ε) - (1 + ε) * Real.log (1 + ε)))
  have hc_pos : 0 < c := lt_min hc1 hc2
  have hbessel_lim : Tendsto (fun n : ℕ =>
      besselI0 (2 * Real.sqrt (n : ℝ)) /
        (Real.exp (2 * Real.sqrt (n : ℝ)) / (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ)))))
      atTop (nhds 1) :=
    tendsto_besselI0_asymp.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbessel_ge : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (Real.exp (2 * Real.sqrt (n : ℝ)) /
        (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ)))) ≤ besselI0 (2 * Real.sqrt (n : ℝ)) := by
    filter_upwards [hbessel_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (1 : ℕ)] with n hn h1
    have hden_pos : 0 < Real.exp (2 * Real.sqrt (n : ℝ)) /
        (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have h4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
      have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    exact (le_div_iff₀ hden_pos).mp hn.le
  have hdom : Tendsto (fun n : ℕ =>
      8 * Real.sqrt Real.pi * Real.sqrt (n : ℝ) * Real.exp (-(2 * c * Real.sqrt (n : ℝ))))
      atTop (nhds 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1 : Tendsto (fun y : ℝ => y * Real.exp (-(2 * c * y))) atTop (nhds 0) := by
      have h2 := (h0.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * c))).const_mul (2 * c)⁻¹
      simp only [mul_zero] at h2
      refine h2.congr' (Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, id_eq, pow_one]
      have hne : c ≠ 0 := hc_pos.ne'
      field_simp [hne]
    have h3 := (h1.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
      (8 * Real.sqrt Real.pi)
    simp only [mul_zero] at h3
    exact h3.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply]; ring)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards with n
    have hb := besselI0_two_sqrt_pos n
    positivity
  · filter_upwards [hbessel_ge, eventually_ge_atTop (1 : ℕ)] with n hge h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
    have h4_le : Real.sqrt (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hnum_le :
        Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
        Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε))) ≤
        2 * Real.exp (2 * Real.sqrt (n : ℝ) * (1 - c)) := by
      have ha : (1 - ε) - (1 - ε) * Real.log (1 - ε) ≤ 1 - c := by
        have : c ≤ 1 - ((1 - ε) - (1 - ε) * Real.log (1 - ε)) := min_le_left _ _
        linarith
      have hb : (1 + ε) - (1 + ε) * Real.log (1 + ε) ≤ 1 - c := by
        have : c ≤ 1 - ((1 + ε) - (1 + ε) * Real.log (1 + ε)) := min_le_right _ _
        linarith
      have he1 : Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) ≤
          Real.exp (2 * Real.sqrt (n : ℝ) * (1 - c)) := Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε))) ≤
          Real.exp (2 * Real.sqrt (n : ℝ) * (1 - c)) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hden_pos : 0 < (1 / 2 : ℝ) * (Real.exp (2 * Real.sqrt (n : ℝ)) /
        (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ)))) := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have h4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
      have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    calc (Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
          Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε)))) /
          besselI0 (2 * Real.sqrt (n : ℝ))
        ≤ (2 * Real.exp (2 * Real.sqrt (n : ℝ) * (1 - c))) /
          ((1 / 2 : ℝ) * (Real.exp (2 * Real.sqrt (n : ℝ)) /
            (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ))))) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hge
      _ = 8 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ)) *
          Real.exp (-(2 * c * Real.sqrt (n : ℝ))) := by
          have hexp_eq : Real.exp (2 * Real.sqrt (n : ℝ) * (1 - c)) / Real.exp (2 * Real.sqrt (n : ℝ)) =
              Real.exp (-(2 * c * Real.sqrt (n : ℝ))) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [← hexp_eq]
          have hne : Real.exp (2 * Real.sqrt (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hne]
          ring
      _ ≤ 8 * Real.sqrt Real.pi * Real.sqrt (n : ℝ) * Real.exp (-(2 * c * Real.sqrt (n : ℝ))) := by
          gcongr

private lemma tendsto_a_div_besselI0 :
    Tendsto (fun n : ℕ =>
      ((a n : ℝ) / (n.factorial : ℝ)) / besselI0 (2 * Real.sqrt (n : ℝ)))
      atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_hi : ContinuousAt (fun ε : ℝ => Real.exp (-(1 - ε) ^ 2 / 2)) 0 := by fun_prop
  have hcont_lo : ContinuousAt (fun ε : ℝ => Real.exp (-(1 + ε) ^ 2 / 2)) 0 := by fun_prop
  have h1_ev := hcont_hi.tendsto.eventually (gt_mem_nhds (by simp; linarith : Real.exp (-(1 - 0) ^ 2 / 2) < Real.exp (-(1 / 2 : ℝ)) + η / 4))
  have h2_ev := hcont_lo.tendsto.eventually (lt_mem_nhds (by simp; linarith : Real.exp (-(1 / 2 : ℝ)) - η / 4 < Real.exp (-(1 + 0) ^ 2 / 2)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
  let ε : ℝ := min (r / 2) (1 / 4)
  have hε0 : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
  have hε_lt_r : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hε_lt_half : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε1 : ε < 1 := hε_lt_half.trans (by norm_num)
  obtain ⟨hhi_lim, hlo_lim⟩ := hr_sub (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_lt_r)
  have hhi_tend : Tendsto (fun n : ℕ =>
      Real.exp (-(1 - ε) ^ 2 / 2 + (1 + ε) / (2 * Real.sqrt (n : ℝ))))
      atTop (nhds (Real.exp (-(1 - ε) ^ 2 / 2))) := by
    have h0 : Tendsto (fun n : ℕ => (1 + ε) / (2 * Real.sqrt (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, add_zero] using
      (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add h0)
  have hlo_tend : Tendsto (fun n : ℕ =>
      Real.exp (-(1 + ε) ^ 2 / 2 - 2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ)))
      atTop (nhds (Real.exp (-(1 + ε) ^ 2 / 2))) := by
    have h0 : Tendsto (fun n : ℕ => 2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, sub_zero] using
      (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub h0)
  have hev_hi : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(1 - ε) ^ 2 / 2 + (1 + ε) / (2 * Real.sqrt (n : ℝ))) < Real.exp (-(1 / 2 : ℝ)) + η / 2 :=
    hhi_tend.eventually (gt_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(1 / 2 : ℝ)) - η / 2 < Real.exp (-(1 + ε) ^ 2 / 2 - 2 * (1 + ε) ^ 3 / Real.sqrt (n : ℝ)) :=
    hlo_tend.eventually (lt_mem_nhds (by linarith))
  have hev_tail : ∀ᶠ n : ℕ in atTop,
      (Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
       Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε)))) /
      besselI0 (2 * Real.sqrt (n : ℝ)) < η / 2 :=
    (tendsto_tail_ratio_zero hε0 hε1).eventually (gt_mem_nhds (half_pos hη))
  have hev_all := hev_hi.and (hev_lo.and (hev_tail.and (eventually_ge_atTop (16 : ℕ))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hhi_n, hlo_n, htail_n, hn16⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hb_pos : 0 < besselI0 (2 * Real.sqrt (n : ℝ)) := besselI0_two_sqrt_pos n
  rw [Real.dist_eq]
  have hdiff : ((a n : ℝ) / (n.factorial : ℝ)) / besselI0 (2 * Real.sqrt (n : ℝ)) - Real.exp (-(1 / 2 : ℝ)) =
      (∑' k : ℕ, (pWeight n k - Real.exp (-(1 / 2 : ℝ))) * wTerm n k) / besselI0 (2 * Real.sqrt (n : ℝ)) := by
    rw [a_div_factorial_eq_tsum hn1]
    have hsum1 : Summable (fun k : ℕ => pWeight n k * wTerm n k) :=
      (summable_wTerm n).of_nonneg_of_le (fun k => mul_nonneg (pWeight_nonneg n k) (wTerm_nonneg n k))
        (fun k => by calc pWeight n k * wTerm n k ≤ 1 * wTerm n k :=
              mul_le_mul_of_nonneg_right (pWeight_le_one n k) (wTerm_nonneg n k)
            _ = wTerm n k := one_mul _)
    have hsum2 : Summable (fun k : ℕ => Real.exp (-(1 / 2 : ℝ)) * wTerm n k) :=
      (summable_wTerm n).mul_left _
    have hsub : (∑' k : ℕ, pWeight n k * wTerm n k) - Real.exp (-(1 / 2 : ℝ)) * besselI0 (2 * Real.sqrt (n : ℝ)) =
        ∑' k : ℕ, (pWeight n k - Real.exp (-(1 / 2 : ℝ))) * wTerm n k := by
      rw [besselI0_two_sqrt, ← tsum_mul_left, ← hsum1.tsum_sub hsum2]
      congr 1; ext k; ring
    rw [← hsub, sub_div, mul_div_cancel_right₀ _ hb_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hb_pos]
  have hsum_abs : Summable (fun k : ℕ => |pWeight n k - Real.exp (-(1 / 2 : ℝ))| * wTerm n k) := by
    refine (summable_wTerm n).of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (wTerm_nonneg n k))
      (fun k => ?_)
    have hle1 : |pWeight n k - Real.exp (-(1 / 2 : ℝ))| ≤ 1 := by
      have hp0 := pWeight_nonneg n k
      have hp1 := pWeight_le_one n k
      have he0 : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
      have he1 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      rw [abs_le]; constructor <;> linarith
    calc |pWeight n k - Real.exp (-(1 / 2 : ℝ))| * wTerm n k ≤ 1 * wTerm n k :=
          mul_le_mul_of_nonneg_right hle1 (wTerm_nonneg n k)
      _ = wTerm n k := one_mul _
  have habs_le : |∑' k : ℕ, (pWeight n k - Real.exp (-(1 / 2 : ℝ))) * wTerm n k| ≤
      ∑' k : ℕ, |pWeight n k - Real.exp (-(1 / 2 : ℝ))| * wTerm n k := by
    have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ => (pWeight n k - Real.exp (-(1 / 2 : ℝ))) * wTerm n k)
      (by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wTerm_nonneg n _)] using hsum_abs)
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wTerm_nonneg n _)] using h1
  have hsum_tail : Summable (fun k : ℕ =>
      if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
      then wTerm n k else 0) :=
    (summable_wTerm n).of_nonneg_of_le (fun k => by split_ifs <;> [exact wTerm_nonneg n k; exact le_rfl])
      (fun k => by split_ifs <;> [exact le_rfl; exact wTerm_nonneg n k])
  have hpt_bound : ∀ k : ℕ,
      |pWeight n k - Real.exp (-(1 / 2 : ℝ))| * wTerm n k ≤
        (η / 2) * wTerm n k +
        (if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
         then wTerm n k else 0) := by
    intro k
    by_cases hcond : (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
    · rw [if_pos hcond]
      have hle1 : |pWeight n k - Real.exp (-(1 / 2 : ℝ))| ≤ 1 := by
        have hp0 := pWeight_nonneg n k
        have hp1 := pWeight_le_one n k
        have he0 : 0 ≤ Real.exp (-(1 / 2 : ℝ)) := (Real.exp_pos _).le
        have he1 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        rw [abs_le]; constructor <;> linarith
      have hw := wTerm_nonneg n k
      nlinarith
    · rw [if_neg hcond, add_zero]
      push Not at hcond
      have ⟨hlo, hhi⟩ := pWeight_window_bounds hε0 hε_lt_half (by exact_mod_cast hn16) hcond.1 hcond.2
      have habs : |pWeight n k - Real.exp (-(1 / 2 : ℝ))| ≤ η / 2 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right habs (wTerm_nonneg n k)
  have htsum_bound : (∑' k : ℕ, |pWeight n k - Real.exp (-(1 / 2 : ℝ))| * wTerm n k) ≤
      (η / 2) * besselI0 (2 * Real.sqrt (n : ℝ)) +
      (∑' k : ℕ, if (k : ℝ) < (1 - ε) * Real.sqrt (n : ℝ) ∨ (1 + ε) * Real.sqrt (n : ℝ) < (k : ℝ)
        then wTerm n k else 0) := by
    have h1 := hsum_abs.tsum_le_tsum hpt_bound (((summable_wTerm n).mul_left (η / 2)).add hsum_tail)
    rw [((summable_wTerm n).mul_left (η / 2)).tsum_add hsum_tail, tsum_mul_left, ← besselI0_two_sqrt] at h1
    exact h1
  have hchern := chernoff_tail_bound hn1 hε0 hε1
  rw [div_lt_iff₀ hb_pos]
  have htail_mul : Real.exp (2 * Real.sqrt (n : ℝ) * ((1 - ε) - (1 - ε) * Real.log (1 - ε))) +
      Real.exp (2 * Real.sqrt (n : ℝ) * ((1 + ε) - (1 + ε) * Real.log (1 + ε))) <
      (η / 2) * besselI0 (2 * Real.sqrt (n : ℝ)) := (div_lt_iff₀ hb_pos).mp htail_n
  linarith

/-! ### Step 4: Both asymptotic conjuncts -/

theorem asymp_bessel :
    Tendsto (fun n : ℕ =>
      (a n : ℝ) /
        (Real.exp (-(1 / 2 : ℝ)) * besselI0 (2 * Real.sqrt (n : ℝ)) * (n.factorial : ℝ)))
      atTop (nhds 1) := by
  have h1 := tendsto_a_div_besselI0.div_const (Real.exp (-(1 / 2 : ℝ)))
  rw [div_self (Real.exp_pos _).ne'] at h1
  refine h1.congr' (Eventually.of_forall fun n => ?_)
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hb : besselI0 (2 * Real.sqrt (n : ℝ)) ≠ 0 := (besselI0_two_sqrt_pos n).ne'
  have he : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hfac, hb, he]

theorem asymp_explicit :
    Tendsto (fun n : ℕ =>
      ((a n : ℝ) / (n.factorial : ℝ)) /
        ((1 / 2 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) + 2 * (n : ℝ) ^ (1 / 2 : ℝ)) /
          (n : ℝ) ^ (1 / 4 : ℝ)))
      atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ =>
      besselI0 (2 * Real.sqrt (n : ℝ)) /
        (Real.exp (2 * Real.sqrt (n : ℝ)) / (2 * Real.sqrt Real.pi * Real.sqrt (Real.sqrt (n : ℝ)))))
      atTop (nhds 1) :=
    tendsto_besselI0_asymp.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := asymp_bessel.mul h1
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_eq : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hfourth_eq : (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hpi_rpow : Real.pi ^ (-(1 / 2 : ℝ)) = (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hexp_add : Real.exp (-(1 / 2 : ℝ) + 2 * Real.sqrt (n : ℝ)) =
      Real.exp (-(1 / 2 : ℝ)) * Real.exp (2 * Real.sqrt (n : ℝ)) := Real.exp_add _ _
  rw [hsqrt_eq, hfourth_eq, hpi_rpow, hexp_add]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hb : besselI0 (2 * Real.sqrt (n : ℝ)) ≠ 0 := (besselI0_two_sqrt_pos n).ne'
  have he1 : Real.exp (-(1 / 2 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : Real.exp (2 * Real.sqrt (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4 : Real.sqrt (Real.sqrt (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)).ne'
  field_simp [hfac, hb, he1, he2, hspi, h4]

end OMA.P_oeis_a002720_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a002720_c2.main :=
  ⟨OMA.P_oeis_a002720_c2.rascoe_conj,
   OMA.P_oeis_a002720_c2.asymp_explicit,
   OMA.P_oeis_a002720_c2.asymp_bessel⟩
