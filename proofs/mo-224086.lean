import OMAStatements.S_mo_224086
import Mathlib

namespace OMA_H_O
open OMA.S_mo_224086 OMA.S_mo_224086.WordTest
open scoped commutatorElement

theorem var {ι : Type*} (P : Finset ι) (a : ι → ℝ) :
    ((∑ p ∈ P, a p) / (P.card : ℝ)) ^ 2 ≤ (∑ p ∈ P, a p ^ 2) / (P.card : ℝ) := by
  exact sq_sum_div_le_sum_sq_div' P a
where
  sq_sum_div_le_sum_sq_div' (P : Finset ι) (a : ι → ℝ) :
    ((∑ p ∈ P, a p) / (P.card : ℝ)) ^ 2 ≤ (∑ p ∈ P, a p ^ 2) / (P.card : ℝ) := by
    rcases P.eq_empty_or_nonempty with h | h
    · subst h; simp
    have hN : (0 : ℝ) < P.card := by exact_mod_cast h.card_pos
    rw [div_pow, div_le_div_iff₀ (by positivity) hN]
    have := sq_sum_le_card_mul_sum_sq (s := P) (f := a)
    nlinarith

theorem var2 {ι : Type*} (P : Finset ι) (a : ι → ℝ) (p0 p1 : ι) (h0 : p0 ∈ P) (h1 : p1 ∈ P)
    (c : ℝ) (hc : 1 / 2 < c) (ha0 : c ≤ a p0) (ha1 : a p1 ≤ 1 - c) :
    ((∑ p ∈ P, a p) / (P.card : ℝ)) ^ 2 ≤
      (∑ p ∈ P, a p ^ 2) / (P.card : ℝ) - (2 * c - 1) ^ 2 / (2 * P.card) := by
  classical
  have hN : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.2 ⟨p0, h0⟩
  have hne : p0 ≠ p1 := by rintro rfl; linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (∑ p ∈ P, a p) / (P.card : ℝ) := ⟨_, rfl⟩
  have hs : ∑ p ∈ P, a p = m * P.card := by rw [hm]; field_simp
  have e : ∑ p ∈ P, (a p - m) ^ 2 = ∑ p ∈ P, a p ^ 2 - P.card * m ^ 2 := by
    have : ∀ p ∈ P, (a p - m) ^ 2 = a p ^ 2 - 2 * m * a p + m ^ 2 := fun p _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, Finset.sum_const, nsmul_eq_mul]
    ring
  have l : (a p0 - m) ^ 2 + (a p1 - m) ^ 2 ≤ ∑ p ∈ P, (a p - m) ^ 2 := by
    rw [← Finset.sum_pair (f := fun p => (a p - m) ^ 2) hne]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have d : (2 * c - 1) ^ 2 ≤ (a p0 - a p1) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  have d2 : (2 * c - 1) ^ 2 / 2 ≤ ∑ p ∈ P, a p ^ 2 - P.card * m ^ 2 := by
    nlinarith [sq_nonneg (a p0 - m + (a p1 - m))]
  rw [← hm]
  have : (∑ p ∈ P, a p ^ 2) / (P.card : ℝ) - (2 * c - 1) ^ 2 / (2 * P.card) - m ^ 2
      = (∑ p ∈ P, a p ^ 2 - P.card * m ^ 2 - (2 * c - 1) ^ 2 / 2) / P.card := by
    rw [← div_div, sub_div, sub_div, mul_div_cancel_left₀ _ hN.ne']; ring
  have h3 : 0 ≤ (∑ p ∈ P, a p ^ 2 - P.card * m ^ 2 - (2 * c - 1) ^ 2 / 2) / (P.card : ℝ) :=
    div_nonneg (by linarith) hN.le
  linarith

theorem avgSum {G Q ι : Type*} [Group G] [MulAction G Q] (P : Finset ι) (hP : P.Nonempty)
    (k : ι → G) (f : Q → ℝ) (e : ℝ) (hf : HasSum f e) :
    HasSum (fun q => (∑ p ∈ P, f (k p • q)) / (P.card : ℝ)) e := by
  have hN : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  have h : HasSum (fun q => ∑ p ∈ P, f (k p • q)) (∑ _p ∈ P, e) :=
    hasSum_sum fun p _ => (MulAction.toPerm (k p)).hasSum_iff.2 hf
  have := h.div_const (P.card : ℝ)
  rwa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hN] at this

theorem walk {G Q ι : Type*} [Group G] [MulAction G Q] (P : Finset ι)
    (k : ι → G) (W : ℕ → Q → ℝ) (q0 : Q) (h0 : HasSum (W 0) 1)
    (h0' : HasSum (fun q => W 0 q ^ 2) 1) (hn : ∀ q, 0 ≤ W 0 q)
    (hW : ∀ n q, W (n + 1) q = (∑ p ∈ P, W n (k p • q)) / (P.card : ℝ))
    (p0 p1 : ι) (hp0 : p0 ∈ P) (hp1 : p1 ∈ P) (hk0 : k p0 • q0 = q0) (hk1 : k p1 • q0 ≠ q0)
    (c : ℝ) (hc : 1 / 2 < c) (h : ∀ n, c ≤ W n q0) : False := by
  classical
  have hP : P.Nonempty := ⟨p0, hp0⟩
  have hN : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have nn : ∀ n q, 0 ≤ W n q := by
    intro n
    induction n with
    | zero => exact hn
    | succ n ih =>
      intro q; rw [hW]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => ih _) hN.le
  have s1 : ∀ n, HasSum (W n) 1 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [show W (n + 1) = _ from funext (hW n)]
      exact avgSum P hP k _ _ ih
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (2 * c - 1) ^ 2 / (2 * (P.card : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    have : 0 < 2 * c - 1 := by linarith
    positivity
  have s2 : ∀ n : ℕ, ∃ e, HasSum (fun q => W n q ^ 2) e ∧ e ≤ 1 - n * δ := by
    intro n
    induction n with
    | zero => exact ⟨1, h0', by simp⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      have B := avgSum P hP k _ _ he
      have B2 := B.sub (hasSum_ite_eq q0 δ)
      have pt : ∀ q, W (n + 1) q ^ 2 ≤
          (∑ p ∈ P, W n (k p • q) ^ 2) / (P.card : ℝ) - (if q = q0 then δ else 0) := by
        intro q
        rw [hW]
        split_ifs with hq
        · subst hq
          rw [hδ]
          refine var2 P (fun p => W n (k p • q)) p0 p1 hp0 hp1 c hc ?_ ?_
          · simp only [hk0]; exact h n
          · have := sum_le_hasSum {q, k p1 • q} (fun i _ => nn n i) (s1 n)
            rw [Finset.sum_pair hk1.symm] at this
            have := h n
            linarith
        · rw [sub_zero]; exact var P (fun p => W n (k p • q))
      have S : Summable (fun q => W (n + 1) q ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) pt B2.summable
      refine ⟨_, S.hasSum, ?_⟩
      have := hasSum_le pt S.hasSum B2
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨e, he, hle⟩ := s2 n
  have : 0 ≤ e := he.nonneg fun _ => sq_nonneg _
  rw [div_lt_iff₀ hδ0] at hn
  linarith

theorem crit {G : Type} [Group G] (S : Finset G) (hS : S.Nonempty) (K : Subgroup G) :
    passes S K ↔ ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ K := by
  classical
  constructor
  · rintro ⟨c, hc, h⟩ x hx y hy
    by_contra hK
    let q0 : G ⧸ K := ((1 : G) : G ⧸ K)
    have fixq : ∀ g : G, g • q0 = q0 ↔ g ∈ K := by
      intro g
      change ((g * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) ↔ _
      rw [QuotientGroup.eq]; simp
    have w0 : ∀ q : G ⧸ K, prob S 0 {g | g • q = q0} = if q = q0 then 1 else 0 := by
      intro q; simp [prob]
    refine walk (S ×ˢ S) (fun p => ⁅p.1, p.2⁆) (fun n (q : G ⧸ K) => prob S n {g | g • q = q0}) q0
      ?_ ?_ ?_ ?_ (x, x) (x, y) (by simp [hx]) (by simp [hx, hy]) ?_ ?_ c hc ?_
    · simp only [w0]; exact hasSum_ite_eq q0 1
    · simp only [w0, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact hasSum_ite_eq q0 1
    · intro q; simp only [w0]; split_ifs <;> norm_num
    · intro n q
      simp only [prob, Set.mem_setOf_eq, mul_smul]
    · simp
    · exact fun h => hK ((fixq _).1 h)
    · intro n
      have : {g : G | g • q0 = q0} = (K : Set G) := by ext g; exact fixq g
      simp only [this]
      exact h n
  · intro h
    refine ⟨1, by norm_num, fun n => ?_⟩
    have hN : ((S ×ˢ S).card : ℝ) ≠ 0 := by
      exact_mod_cast (hS.product hS).card_pos.ne'
    have : prob S n (K : Set G) = 1 := by
      induction n with
      | zero => simp [prob, K.one_mem]
      | succ n ih =>
        rw [prob]
        have e : ∀ p ∈ S ×ˢ S, prob S n {g | g * ⁅p.1, p.2⁆ ∈ (K : Set G)} = 1 := by
          intro p hp
          rw [Finset.mem_product] at hp
          have : {g | g * ⁅p.1, p.2⁆ ∈ (K : Set G)} = (K : Set G) := by
            ext g
            exact K.mul_mem_cancel_right (h _ hp.1 _ hp.2)
          rw [this, ih]
        rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hN]
    exact this.ge

theorem stepeq {G : Type} [Group G] : step (G := G) = fun H => ⁅H, H⁆ := by
  classical
  funext H
  apply le_antisymm
  · apply sInf_le
    intro S hS hSH
    rw [crit S hS]
    exact fun x hx y hy => Subgroup.commutator_mem_commutator (hSH hx) (hSH hy)
  · apply le_sInf
    intro K hK
    rw [Subgroup.commutator_le]
    intro x hx y hy
    refine (crit {x, y} (by simp) K).1 (hK {x, y} (by simp) ?_) x (by simp) y (by simp)
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_224086.main := by
  intro G _
  refine ⟨OMA_H_O.crit, fun a => ?_, ?_⟩
  · rw [OMA_H_O.stepeq]; rfl
  · rw [OMA_H_O.stepeq]; rfl
