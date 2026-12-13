import OMAStatements.S_mo_312857
import Mathlib

namespace OMA.S_mo_312857

theorem w292_zero_map (k : Type*) [Field k] {n : ℕ} (I J : Interval n) : IsMap k I J 0 :=
  ⟨fun _ _ => rfl, fun s t _ => by simp⟩

theorem w292_vanish (k : Type*) [Field k] {n : ℕ} (I J : Interval n) (f : ℕ → k)
    (hf : IsMap k I J f)
    (hQ : ¬ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I)) : f = 0 := by
  obtain ⟨b, a⟩ := I
  obtain ⟨d, c⟩ := J
  have ha := a.isLt
  have hc := c.isLt
  simp only [left, right] at hQ
  funext t
  by_cases ht : ((a : ℕ) ≤ t ∧ t ≤ (b : ℕ)) ∧ ((c : ℕ) ≤ t ∧ t ≤ (d : ℕ))
  · by_cases hr : (b : ℕ) < d
    · have := hf.2 t d (by omega)
      simp only [transition] at this
      rw [if_pos (by simp only [Contains, left, right]; omega),
        if_neg (by simp only [Contains, left, right]; omega)] at this
      simpa using this
    · have := hf.2 a t (by omega)
      simp only [transition] at this
      rw [if_neg (by simp only [Contains, left, right]; omega),
        if_pos (by simp only [Contains, left, right]; omega)] at this
      simpa using this.symm
  · exact hf.1 t (by simp only [Contains, left, right]; exact ht)

theorem w292_line (k : Type*) [Field k] {n : ℕ} (I J : Interval n)
    (hQ : left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) (f : ℕ → k) :
    IsMap k I J f ↔ Line k (canonical k I J) f := by
  obtain ⟨b, a⟩ := I
  obtain ⟨d, c⟩ := J
  have ha := a.isLt
  have hc := c.isLt
  simp only [left, right] at hQ
  constructor
  · intro hf
    refine ⟨f a, funext fun t => ?_⟩
    simp only [canonical]
    split_ifs with h
    · simp only [Contains, left, right] at h
      have := hf.2 a t (by omega)
      simp only [transition] at this
      rw [if_pos (by simp only [Contains, left, right]; omega),
        if_pos (by simp only [Contains, left, right]; omega)] at this
      rw [mul_one]
      simpa using this.symm
    · rw [mul_zero]
      exact hf.1 t (by simp only [Contains, left, right]; exact h)
  · rintro ⟨x, rfl⟩
    refine ⟨fun t ht => ?_, fun s t hst => ?_⟩
    · simp only [canonical]
      rw [if_neg ht, mul_zero]
    · simp only [transition, canonical]
      split_ifs <;> simp only [Contains, left, right] at * <;> first | ring1 | (exfalso; omega)

theorem w292_can (k : Type*) [Field k] {n : ℕ} (I J : Interval n)
    (h : left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) : canonical k I J ≠ 0 := by
  obtain ⟨b, a⟩ := I
  obtain ⟨d, c⟩ := J
  have ha := a.isLt
  simp only [left, right] at h
  intro h0
  have := congrFun h0 (a : ℕ)
  simp only [canonical] at this
  rw [if_pos (by simp only [Contains, left, right]; omega)] at this
  exact one_ne_zero this

theorem w292_refl {n : ℕ} (K : Interval n) :
    left K ≤ left K ∧ left K ≤ right K ∧ right K ≤ right K := by
  obtain ⟨b, a⟩ := K
  have ha := a.isLt
  simp only [left, right]
  omega

theorem w292_char (k : Type*) [Field k] {n : ℕ} (I J : Interval n) :
    OneArrowEnd k I J ↔ ((left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) ∧
      ¬ (left I ≤ left J ∧ left J ≤ right I ∧ right I ≤ right J)) := by
  constructor
  · rintro ⟨-, -, ⟨g, hg0, hg⟩, h4⟩
    have hgm : IsMap k I J g := (hg g).2 ⟨1, by funext t; simp⟩
    refine ⟨?_, ?_⟩
    · by_contra hQ
      exact hg0 (w292_vanish k I J g hgm hQ)
    · intro hQ'
      exact w292_can k J I hQ' ((h4 _).1 ((w292_line k J I hQ' _).2 ⟨1, by funext t; simp⟩))
  · rintro ⟨hQ, hQ'⟩
    exact ⟨w292_line k I I (w292_refl I), w292_line k J J (w292_refl J),
      ⟨canonical k I J, w292_can k I J hQ, w292_line k I J hQ⟩,
      fun f => ⟨fun hf => w292_vanish k J I f hf hQ', fun h => h ▸ w292_zero_map k J I⟩⟩

theorem w292_sumI {n : ℕ} (h : ℕ → ℕ → ℕ) :
    ∑ I : Interval n, h (left I) (right I) =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range (b + 1), h a b := by
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (b + 1), h a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a => h a (b : ℕ)) _

theorem w292_cnt (s t : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ x, x ∈ s ∧ P x ↔ x ∈ t) : ∑ x ∈ s, (if P x then 1 else 0) = t.card := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [Finset.mem_filter, h]

theorem w292_inner (n a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) then 1 else 0)) + 1
      = (a + 1) * (b + 1 - a) := by
  have hE : (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c = a ∧ d = b) then 1 else 0)) = 1 := by
    have : ∀ d ∈ Finset.range n, (∑ c ∈ Finset.range (d + 1),
        (if (c = a ∧ d = b) then 1 else 0)) = if d = b then 1 else 0 := by
      intro d _
      by_cases hd : d = b
      · rw [if_pos hd, w292_cnt _ {a}]
        · simp
        · intro x; simp only [Finset.mem_range, Finset.mem_singleton]; omega
      · rw [if_neg hd, w292_cnt _ ∅]
        · simp
        · intro x; simp only [Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
    rw [Finset.sum_congr rfl this, w292_cnt _ {b}]
    · simp
    · intro x; simp only [Finset.mem_range, Finset.mem_singleton]; omega
  have hQ : (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) then 1 else 0)) = (a + 1) * (b + 1 - a) := by
    have : ∀ d ∈ Finset.range n, (∑ c ∈ Finset.range (d + 1),
        (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) then 1 else 0)) =
          (a + 1) * (if a ≤ d ∧ d ≤ b then 1 else 0) := by
      intro d _
      by_cases hd : a ≤ d ∧ d ≤ b
      · rw [if_pos hd, w292_cnt _ (Finset.range (a + 1))]
        · simp
        · intro x; simp only [Finset.mem_range]; omega
      · rw [if_neg hd, w292_cnt _ ∅]
        · simp
        · intro x; simp only [Finset.mem_range, Finset.notMem_empty, iff_false, not_and]; omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, w292_cnt _ (Finset.Icc a b)]
    · simp
    · intro x; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hsum : (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) then 1 else 0)) +
      (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c = a ∧ d = b) then 1 else 0)) = (∑ d ∈ Finset.range n, ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> omega
  linarith

theorem w292_gauss (b : ℕ) : 2 * ∑ a ∈ Finset.range (b + 1), (a + 1) = (b + 1) * (b + 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem w292_V (b : ℕ) :
    6 * ∑ a ∈ Finset.range (b + 1), (a + 1) * (b + 1 - a) = (b + 1) * (b + 2) * (b + 3) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have : ∀ a ∈ Finset.range (b + 1), (a + 1) * (b + 1 + 1 - a) =
        (a + 1) * (b + 1 - a) + (a + 1) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [show b + 1 + 1 - a = (b + 1 - a) + 1 by omega]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, show b + 1 + 1 - (b + 1) = 1 by omega]
    have hg := w292_gauss b
    nlinarith [ih, hg]

end OMA.S_mo_312857

open OMA.S_mo_312857 in
theorem OMA.solution : type_of% @OMA.S_mo_312857.main := by
  intro k _ m
  have key : ∀ p : Interval (m+1) × Interval (m+1), (p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2) ↔
      ((left p.2 ≤ left p.1 ∧ left p.1 ≤ right p.2 ∧ right p.2 ≤ right p.1) ∧
      ¬ (left p.1 ≤ left p.2 ∧ left p.2 ≤ right p.1 ∧ right p.1 ≤ right p.2)) := by
    intro p
    rw [w292_char]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      intro heq
      rw [heq] at h
      exact h.2 h.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ I : Interval (m+1), (∑ J : Interval (m+1),
      (if (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) ∧
      ¬ (left I ≤ left J ∧ left J ≤ right I ∧ right I ≤ right J) then 1 else 0)) =
      ∑ d ∈ Finset.range (m+1), ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ left I ∧ left I ≤ d ∧ d ≤ right I) ∧
        ¬ (left I ≤ c ∧ c ≤ right I ∧ right I ≤ d) then 1 else 0) :=
    fun I => w292_sumI (fun c d => if (c ≤ left I ∧ left I ≤ d ∧ d ≤ right I) ∧
        ¬ (left I ≤ c ∧ c ≤ right I ∧ right I ≤ d) then 1 else 0)
  rw [Finset.sum_congr rfl fun I _ => h1 I]
  rw [w292_sumI (fun a b => ∑ d ∈ Finset.range (m+1), ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) then 1 else 0))]
  set T : ℕ → ℕ := fun b => ∑ a ∈ Finset.range (b + 1), ∑ d ∈ Finset.range (m+1),
      ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) then 1 else 0) with hTdef
  have hT : ∀ b, b < m + 1 → 6 * T b + 6 * (b + 1) = (b + 1) * (b + 2) * (b + 3) := by
    intro b hb
    rw [← w292_V b]
    have : 6 * T b + 6 * (b + 1) = 6 * ∑ a ∈ Finset.range (b + 1), (∑ d ∈ Finset.range (m+1),
      ∑ c ∈ Finset.range (d + 1),
      (if (c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d) then 1 else 0) + 1) := by
      rw [Finset.sum_add_distrib]
      simp [hTdef]
      ring
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    exact w292_inner (m+1) a b (by omega) hb
  have hS : ∀ n, n ≤ m + 1 → 24 * (∑ b ∈ Finset.range n, T b) + 12 * (n * (n + 1)) =
      n * (n + 1) * (n + 2) * (n + 3) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h2 := ih (by omega)
      have h3 := hT n (by omega)
      rw [Finset.sum_range_succ]
      nlinarith [h2, h3]
  have := hS (m + 1) le_rfl
  nlinarith [this]
