import OMAStatements.S_mo_484835_c2
import Mathlib

namespace W5_484835
open OMA.S_mo_484835_c2 Set

theorem trans_range {X : Type} (r : Setoid X) (rep : Quotient r → X)
    (h : ∀ q, Quotient.mk r (rep q) = q) : IsTransversal r (range rep) := by
  intro x
  refine ⟨rep (Quotient.mk r x), ⟨⟨_, rfl⟩, Quotient.exact (h _).symm⟩, ?_⟩
  rintro y ⟨⟨q, rfl⟩, hy⟩
  have : Quotient.mk r x = Quotient.mk r (rep q) := Quotient.sound hy
  rw [this, h q]

theorem part1 (X : Type) [TopologicalSpace X] [SecondCountableTopology X] (r : Setoid X)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty →
      {q : Quotient r | ∃ x ∈ U, Quotient.mk r x = q}.Infinite) : WeaklyDense r := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  have hB := TopologicalSpace.isBasis_countableBasis X
  have hne : (TopologicalSpace.countableBasis X).Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨v, hv, -⟩ := hB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨v, hv⟩
  obtain ⟨U, hU⟩ := (TopologicalSpace.countable_countableBasis X).exists_eq_range hne
  have hUb : ∀ n, U n ∈ TopologicalSpace.countableBasis X := fun n => hU ▸ mem_range_self n
  have step : ∀ (n : ℕ) (F : Finset (Quotient r)), ∃ x ∈ U n, Quotient.mk r x ∉ F := by
    intro n F
    obtain ⟨q, ⟨x, hx, rfl⟩, hq⟩ := (h (U n) (hB.isOpen (hUb n))
      (TopologicalSpace.nonempty_of_mem_countableBasis (hUb n))).exists_notMem_finset F
    exact ⟨x, hx, hq⟩
  choose g hg1 hg2 using step
  let G : ℕ → Finset (Quotient r) := fun n =>
    Nat.rec ∅ (fun n F => insert (Quotient.mk r (g n F)) F) n
  have hG : ∀ n, G (n + 1) = insert (Quotient.mk r (g n (G n))) (G n) := fun n => rfl
  let x : ℕ → X := fun n => g n (G n)
  have hmono : Monotone G := monotone_nat_of_le_succ fun n => by
    rw [hG]; exact Finset.subset_insert _ _
  have hlt : ∀ i j, i < j → Quotient.mk r (x i) ≠ Quotient.mk r (x j) := by
    intro i j hij he
    have h1 : Quotient.mk r (x i) ∈ G (i + 1) := by rw [hG]; exact Finset.mem_insert_self _ _
    have h2 := hmono (Nat.succ_le_of_lt hij) h1
    rw [he] at h2
    exact hg2 j (G j) h2
  have hinj : ∀ i j, Quotient.mk r (x i) = Quotient.mk r (x j) → i = j := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h he).elim
    · exact h
    · exact (hlt j i h he.symm).elim
  let rep : Quotient r → X := fun q =>
    if hq : ∃ n, Quotient.mk r (x n) = q then x hq.choose else q.out
  have hrep : ∀ q, Quotient.mk r (rep q) = q := by
    intro q
    by_cases hq : ∃ n, Quotient.mk r (x n) = q
    · simp only [rep, dif_pos hq]; exact hq.choose_spec
    · simp only [rep, dif_neg hq]; exact Quotient.out_eq q
  have hx : ∀ n, x n ∈ range rep := by
    intro n
    have hq : ∃ k, Quotient.mk r (x k) = Quotient.mk r (x n) := ⟨n, rfl⟩
    refine ⟨Quotient.mk r (x n), ?_⟩
    simp only [rep, dif_pos hq]
    exact congrArg x (hinj _ _ hq.choose_spec)
  refine ⟨range rep, trans_range r rep hrep, ?_⟩
  rw [hB.dense_iff]
  intro o ho _
  rw [hU] at ho
  obtain ⟨n, rfl⟩ := ho
  exact ⟨x n, hg1 n (G n), hx n⟩

theorem exists_trans {X : Type} (r : Setoid X) : ∃ T, IsTransversal r T :=
  ⟨_, trans_range r Quotient.out Quotient.out_eq⟩

theorem strong_of_infinite (X : Type) [TopologicalSpace X] (r : Setoid X)
    (hX : HasCofiniteTopology X) (h : Infinite (Quotient r)) : StronglyDense r := by
  intro T hT
  rw [dense_iff_closure_eq]
  refine ((hX _).1 isClosed_closure).resolve_right fun hfin => ?_
  have hT' : T.Finite := hfin.subset subset_closure
  have : (univ : Set (Quotient r)).Finite := by
    refine (hT'.image (Quotient.mk r)).subset fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hT x
      exact ⟨y, hy, (Quotient.sound hxy).symm⟩
  exact infinite_univ this

theorem infinite_of_weak (X : Type) [TopologicalSpace X] [Infinite X] (r : Setoid X)
    (hX : HasCofiniteTopology X) (h : WeaklyDense r) : Infinite (Quotient r) := by
  obtain ⟨T, hT, hd⟩ := h
  by_contra hcon
  rw [not_infinite_iff_finite] at hcon
  have hfin : T.Finite := by
    refine Finite.of_finite_image (f := Quotient.mk r) (toFinite _) ?_
    intro x hx y hy hxy
    exact (hT x).unique ⟨hx, r.refl x⟩ ⟨hy, Quotient.exact hxy⟩
  have h1 := ((hX T).2 (Or.inr hfin)).closure_eq
  rw [hd.closure_eq] at h1
  exact infinite_univ (h1 ▸ hfin)

theorem part2 (X : Type) [TopologicalSpace X] [Infinite X] (r : Setoid X)
    (hX : HasCofiniteTopology X) :
    (StronglyDense r ↔ Infinite (Quotient r)) ∧ (WeaklyDense r ↔ Infinite (Quotient r)) := by
  have sw : StronglyDense r → WeaklyDense r := fun h => by
    obtain ⟨T, hT⟩ := exists_trans r
    exact ⟨T, hT, h T hT⟩
  exact ⟨⟨fun h => infinite_of_weak X r hX (sw h), strong_of_infinite X r hX⟩,
    ⟨infinite_of_weak X r hX, fun h => sw (strong_of_infinite X r hX h)⟩⟩

/-- Silverman's relation on the circle -/
def circ : Setoid Circle where
  r a b := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ a ^ m = b ^ n
  iseqv :=
    { refl := fun a => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
      symm := by
        rintro a b ⟨m, n, hm, hn, h⟩
        exact ⟨n, m, hn, hm, h.symm⟩
      trans := by
        rintro a b c ⟨m, n, hm, hn, h⟩ ⟨k, l, hk, hl, h'⟩
        refine ⟨m * k, l * n, mul_ne_zero hm hk, mul_ne_zero hl hn, ?_⟩
        rw [zpow_mul, h, ← zpow_mul, mul_comm n k, zpow_mul, h', ← zpow_mul] }

theorem circ_countable (q : Quotient circ) : {t : ℝ | Quotient.mk circ (Circle.exp t) = q}.Countable := by
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨s, rfl⟩ := Circle.exp_surjective a
    refine (countable_range (fun p : ℤ × ℤ × ℤ =>
      ((p.1 : ℝ) * s + p.2.2 * (2 * Real.pi)) / p.2.1)).mono ?_
    intro t ht
    obtain ⟨n, m, hn, hm, h⟩ := Quotient.exact ht
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, Circle.exp_eq_exp] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(m, n, k), ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only
    rw [← hk, mul_div_cancel_left₀ _ hn']

theorem part3 : ∃ r : Setoid Circle, (∀ a b, r a b ↔ ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ a ^ m = b ^ n) ∧
      WeaklyDense r ∧ ¬ StronglyDense r := by
  refine ⟨circ, fun a b => Iff.rfl, part1 _ _ ?_, ?_⟩
  · intro U hU hne hfin
    have hV : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
    have hVn : (Circle.exp ⁻¹' U).Nonempty := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨s, rfl⟩ := Circle.exp_surjective a
      exact ⟨s, ha⟩
    have hc : (Circle.exp ⁻¹' U).Countable := by
      refine (hfin.countable.biUnion fun q _ => circ_countable q).mono ?_
      intro t ht
      exact mem_biUnion (⟨_, ht, rfl⟩ : _ ∈ {q | ∃ x ∈ U, Quotient.mk circ x = q}) rfl
    obtain ⟨t, h1, h2⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ hV hVn
    exact h2 h1
  · intro h
    have hrep : ∀ q : Quotient circ, ∃ b : Circle, Quotient.mk circ b = q ∧ 0 ≤ (b : ℂ).re := by
      intro q
      induction q using Quotient.inductionOn with
      | h a =>
        refine ⟨Circle.exp (Complex.arg a / 2), Quotient.sound ⟨2, 1, two_ne_zero, one_ne_zero, ?_⟩, ?_⟩
        · rw [← Circle.exp_intCast_mul, zpow_one]
          push_cast
          rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), Circle.exp_arg]
        · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
          have h1 := Complex.neg_pi_lt_arg (a : ℂ)
          have h2 := Complex.arg_le_pi (a : ℂ)
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    choose rep h1 h2 using hrep
    have hd := h _ (trans_range circ rep h1)
    have hcl : IsClosed {b : Circle | 0 ≤ (b : ℂ).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    have hsub : closure (range rep) ⊆ {b : Circle | 0 ≤ (b : ℂ).re} :=
      hcl.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact h2 q)
    rw [hd.closure_eq] at hsub
    have := hsub (mem_univ (Circle.exp Real.pi))
    rw [mem_ofPred_eq, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at this
    linarith

def evn : Setoid ℚ where
  r a b := ∃ k : ℤ, a - b = 2 * k
  iseqv :=
    { refl := fun a => ⟨0, by simp⟩
      symm := by
        rintro a b ⟨k, h⟩
        exact ⟨-k, by push_cast; linarith⟩
      trans := by
        rintro a b c ⟨k, h⟩ ⟨l, h'⟩
        exact ⟨k + l, by push_cast; linarith⟩ }

theorem part4 : ∃ r : Setoid ℚ, (∀ a b, r a b ↔ ∃ k : ℤ, a - b = 2 * k) ∧
      ∀ τ : TopologicalSpace ℚ, @HasCofiniteTopology ℚ τ → @StronglyDense ℚ τ r := by
  refine ⟨evn, fun a b => Iff.rfl, fun τ hτ => strong_of_infinite ℚ evn hτ ?_⟩
  refine Infinite.of_injective (fun n : ℕ => Quotient.mk evn (1 / ((n : ℚ) + 1))) ?_
  intro m n hmn
  obtain ⟨k, hk⟩ := Quotient.exact hmn
  have b : ∀ n : ℕ, 0 < 1 / ((n : ℚ) + 1) ∧ 1 / ((n : ℚ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)])⟩
  have h1 := b m
  have h2 := b n
  have k1 : (k : ℚ) < 1 := by linarith
  have k2 : (-1 : ℚ) < k := by linarith
  have k3 : k < 1 := by exact_mod_cast k1
  have k4 : -1 < k := by exact_mod_cast k2
  have k0 : k = 0 := by omega
  rw [k0] at hk
  have h3 : 1 / ((m : ℚ) + 1) = 1 / ((n : ℚ) + 1) := by push_cast at hk; linarith
  rw [one_div, one_div, inv_inj] at h3
  exact_mod_cast add_right_cancel h3

end W5_484835

theorem OMA.solution : type_of% @OMA.S_mo_484835_c2.main :=
  ⟨W5_484835.part1, W5_484835.part2, W5_484835.part3, W5_484835.part4⟩
