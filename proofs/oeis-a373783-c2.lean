import OMAStatements.S_oeis_a373783_c2
import Mathlib

namespace A373783Pf

open Finset Classical OMA.S_oeis_a373783_c2

def Gap (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, ¬ (x < z ∧ z < y)) → y = x + 3 ∨ y = x + 4

noncomputable def Pre (t k : ℕ) : Finset (Finset ℕ) :=
  (range (t + 1)).powerset.filter fun S => S.card = k + 1 ∧ t ∈ S ∧ (∃ x ∈ S, x ≤ 2) ∧ Gap S

theorem mem_Pre {t k : ℕ} {S : Finset ℕ} : S ∈ Pre t k ↔
    (∀ x ∈ S, x ≤ t) ∧ S.card = k + 1 ∧ t ∈ S ∧ (∃ x ∈ S, x ≤ 2) ∧ Gap S := by
  unfold Pre
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => Nat.lt_succ_iff.1 (mem_range.1 (h1 hx)), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => mem_range.2 (Nat.lt_succ_iff.2 (h1 x hx)), h2⟩

theorem Pre_zero (t : ℕ) : (Pre t 0).card = if t ≤ 2 then 1 else 0 := by
  split_ifs with ht
  · rw [card_eq_one]
    refine ⟨{t}, ?_⟩
    ext S
    rw [mem_Pre, mem_singleton]
    constructor
    · rintro ⟨-, hc, ht', -⟩
      obtain ⟨a, rfl⟩ := card_eq_one.1 hc
      rw [mem_singleton] at ht'
      rw [ht']
    · rintro rfl
      refine ⟨by simp, by simp, by simp, ⟨t, by simp, ht⟩, ?_⟩
      intro x hx y hy hxy
      simp only [mem_singleton] at hx hy
      omega
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨-, hc, ht', ⟨x, hx, hx2⟩, -⟩ := mem_Pre.1 hS
    obtain ⟨a, rfl⟩ := card_eq_one.1 hc
    simp only [mem_singleton] at ht' hx
    omega

/-- Removing the last occupied seat. -/
theorem erase_last {t k : ℕ} {S : Finset ℕ} (hS : S ∈ Pre t (k + 1)) :
    ∃ m, (t = m + 3 ∨ t = m + 4) ∧ S.erase t ∈ Pre m k := by
  obtain ⟨hle, hc, ht, ⟨x0, hx0, hx02⟩, hg⟩ := mem_Pre.1 hS
  have hne : (S.erase t).Nonempty := by
    rw [← card_pos, card_erase_of_mem ht]; omega
  set m := (S.erase t).max' hne with hm
  have hmS : m ∈ S.erase t := max'_mem _ _
  have hmt : m < t := by
    have := mem_erase.1 hmS
    exact lt_of_le_of_ne (hle m this.2) this.1
  have hbig : ∀ z ∈ S.erase t, z ≤ m := fun z hz => le_max' _ z hz
  have hgap : t = m + 3 ∨ t = m + 4 := by
    apply hg m (mem_erase.1 hmS).2 t ht hmt
    rintro z hz ⟨h1, h2⟩
    have := hbig z (mem_erase.2 ⟨by omega, hz⟩)
    omega
  refine ⟨m, hgap, mem_Pre.2 ⟨hbig, by rw [card_erase_of_mem ht, hc]; rfl, hmS, ?_, ?_⟩⟩
  · refine ⟨x0, mem_erase.2 ⟨?_, hx0⟩, hx02⟩
    omega
  · intro x hx y hy hxy hz
    apply hg x (mem_erase.1 hx).2 y (mem_erase.1 hy).2 hxy
    intro z hzS hzb
    have hyt := hbig y hy
    exact hz z (mem_erase.2 ⟨by omega, hzS⟩) hzb

/-- Adding a last occupied seat 3 or 4 after the last one. -/
theorem insert_last {m k d : ℕ} {S : Finset ℕ} (hS : S ∈ Pre m k) (hd : d = 3 ∨ d = 4) :
    insert (m + d) S ∈ Pre (m + d) (k + 1) := by
  obtain ⟨hle, hc, hm, ⟨x0, hx0, hx02⟩, hg⟩ := mem_Pre.1 hS
  have hnot : m + d ∉ S := fun h => by have := hle _ h; omega
  refine mem_Pre.2 ⟨?_, by rw [card_insert_of_notMem hnot, hc], mem_insert_self _ _,
    ⟨x0, mem_insert_of_mem hx0, hx02⟩, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact le_refl _
    · have := hle x hx; omega
  · intro x hx y hy hxy hz
    rcases mem_insert.1 hy with rfl | hy
    · rcases mem_insert.1 hx with rfl | hx
      · omega
      · have hxm : x = m := by
          by_contra hne
          have := hle x hx
          exact hz m (mem_insert_of_mem hm) ⟨by omega, by omega⟩
        subst hxm
        omega
    · rcases mem_insert.1 hx with rfl | hx
      · have := hle y hy; omega
      · exact hg x hx y hy hxy (fun z hzS => hz z (mem_insert_of_mem hzS))

def Fd (t d : ℕ) (S : Finset ℕ) : Prop := d ≤ t ∧ t - d ∈ S ∧ ∀ z ∈ S, z ≠ t → z ≤ t - d

theorem Fd_of_erase {t k m d : ℕ} {S : Finset ℕ} (hS : S ∈ Pre t (k + 1)) (hd : t = m + d)
    (hm : S.erase t ∈ Pre m k) : Fd t d S := by
  obtain ⟨hle, -, hmm, -⟩ := mem_Pre.1 hm
  refine ⟨by omega, ?_, ?_⟩
  · rw [show t - d = m by omega]; exact (mem_erase.1 hmm).2
  · intro z hz hzt
    have := hle z (mem_erase.2 ⟨hzt, hz⟩)
    omega

theorem card_Fd (t k d : ℕ) (hd : d = 3 ∨ d = 4) :
    ((Pre t (k + 1)).filter (Fd t d)).card = if d ≤ t then (Pre (t - d) k).card else 0 := by
  split_ifs with hdt
  · apply Finset.card_nbij' (fun S => S.erase t) (fun S => insert t S)
    · intro S hS
      rw [mem_coe, mem_filter] at hS
      obtain ⟨hS, -, hdS, hall⟩ := hS
      obtain ⟨m, -, hm⟩ := erase_last hS
      obtain ⟨hle, -, hmm, -⟩ := mem_Pre.1 hm
      have h1 : t - d ≤ m := hle _ (mem_erase.2 ⟨by omega, hdS⟩)
      have h2 : m ≤ t - d := hall m (mem_erase.1 hmm).2 (mem_erase.1 hmm).1
      rw [mem_coe, show t - d = m by omega]
      exact hm
    · intro S hS
      rw [mem_coe] at hS ⊢
      have := insert_last hS hd
      rw [show t - d + d = t by omega] at this
      rw [mem_filter]
      refine ⟨this, hdt, mem_insert_of_mem (mem_Pre.1 hS).2.2.1, ?_⟩
      intro z hz hzt
      rcases mem_insert.1 hz with rfl | hz
      · exact absurd rfl hzt
      · exact (mem_Pre.1 hS).1 z hz
    · intro S hS
      rw [mem_coe, mem_filter] at hS
      exact insert_erase (mem_Pre.1 hS.1).2.2.1
    · intro S hS
      rw [mem_coe] at hS
      apply erase_insert
      intro h
      have := (mem_Pre.1 hS).1 t h
      omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S _ h
    exact hdt h.1

theorem Pre_succ (t k : ℕ) : (Pre t (k + 1)).card =
    (if 3 ≤ t then (Pre (t - 3) k).card else 0) + (if 4 ≤ t then (Pre (t - 4) k).card else 0) := by
  rw [← card_Fd t k 3 (by norm_num), ← card_Fd t k 4 (by norm_num),
    ← card_filter_add_card_filter_not (Fd t 3)]
  congr 2
  ext S
  simp only [mem_filter]
  constructor
  · rintro ⟨hS, h3⟩
    refine ⟨hS, ?_⟩
    obtain ⟨m, hm | hm, he⟩ := erase_last hS
    · exact absurd (Fd_of_erase hS hm he) h3
    · exact Fd_of_erase hS hm he
  · rintro ⟨hS, h4⟩
    refine ⟨hS, fun h3 => ?_⟩
    have := h4.2.2 (t - 3) h3.2.1 (by have := h3.1; omega)
    have := h3.1
    have := h4.1
    omega

def H (l t k : ℕ) : ℕ := if 3 * k + l ≤ t then k.choose (t - (3 * k + l)) else 0

theorem H_zero (l t : ℕ) : H l t 0 = if t = l then 1 else 0 := by
  unfold H
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
  · omega
  · rfl

theorem H_succ (l t k : ℕ) : H l t (k + 1) =
    (if 3 ≤ t then H l (t - 3) k else 0) + (if 4 ≤ t then H l (t - 4) k else 0) := by
  unfold H
  by_cases hA : 3 * (k + 1) + l ≤ t
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hA
    rw [if_pos hA, if_pos (by omega), if_pos (by omega)]
    rcases s with _ | s
    · have : ¬ (4 ≤ 3 * (k + 1) + l + 0 ∧ 3 * k + l ≤ 3 * (k + 1) + l + 0 - 4) := by omega
      by_cases h4 : 4 ≤ 3 * (k + 1) + l + 0
      · rw [if_pos h4, if_neg (by omega),
          show 3 * (k + 1) + l + 0 - 3 - (3 * k + l) = 0 by omega,
          show 3 * (k + 1) + l + 0 - (3 * (k + 1) + l) = 0 by omega]
        simp
      · rw [if_neg h4, show 3 * (k + 1) + l + 0 - 3 - (3 * k + l) = 0 by omega,
          show 3 * (k + 1) + l + 0 - (3 * (k + 1) + l) = 0 by omega]
        simp
    · rw [if_pos (by omega), if_pos (by omega),
        show 3 * (k + 1) + l + (s + 1) - (3 * (k + 1) + l) = s + 1 by omega,
        show 3 * (k + 1) + l + (s + 1) - 3 - (3 * k + l) = s + 1 by omega,
        show 3 * (k + 1) + l + (s + 1) - 4 - (3 * k + l) = s by omega,
        Nat.choose_succ_succ']
      ring
  · rw [if_neg hA]
    have e1 : (if 3 ≤ t then (if 3 * k + l ≤ t - 3 then k.choose (t - 3 - (3 * k + l)) else 0)
        else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    have e2 : (if 4 ≤ t then (if 3 * k + l ≤ t - 4 then k.choose (t - 4 - (3 * k + l)) else 0)
        else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [e1, e2]

theorem Pre_card (k t : ℕ) : (Pre t k).card = ∑ l ∈ range 3, H l t k := by
  induction k generalizing t with
  | zero =>
    rw [Pre_zero]
    simp only [H_zero, sum_range_succ, sum_range_zero]
    split_ifs <;> omega
  | succ k ih =>
    rw [Pre_succ, ih, ih]
    simp only [H_succ, sum_add_distrib]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp

noncomputable def V (n k : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter fun S => S.card = k + 1 ∧ Valid n S

theorem V_eq (n k : ℕ) :
    V n k = ((range 3).filter fun r => r + 1 ≤ n).biUnion fun r => Pre (n - 1 - r) k := by
  ext S
  simp only [V, mem_filter, mem_powerset, mem_biUnion, mem_range]
  constructor
  · rintro ⟨-, hc, hlt, h2, ⟨x3, hx3, hx3n⟩, hg⟩
    have hne : S.Nonempty := by rw [← card_pos, hc]; omega
    have htS := S.max'_mem hne
    have hx := le_max' S x3 hx3
    have htn := hlt _ htS
    refine ⟨n - 1 - S.max' hne, ⟨by omega, by omega⟩, ?_⟩
    rw [show n - 1 - (n - 1 - S.max' hne) = S.max' hne by omega]
    exact mem_Pre.2 ⟨fun x hx => le_max' S x hx, hc, htS, h2, hg⟩
  · rintro ⟨r, ⟨hr3, hrn⟩, hS⟩
    obtain ⟨hle, hc, ht, h2, hg⟩ := mem_Pre.1 hS
    refine ⟨fun x hx => mem_range.2 (by have := hle x hx; omega), hc,
      fun x hx => by have := hle x hx; omega, h2, ⟨n - 1 - r, ht, by omega⟩, hg⟩

theorem V_card (n k : ℕ) :
    (V n k).card = ∑ r ∈ range 3, if r + 1 ≤ n then (Pre (n - 1 - r) k).card else 0 := by
  rw [V_eq, card_biUnion, sum_filter]
  intro r1 h1 r2 h2 hne
  rw [Function.onFun, disjoint_left]
  intro S hS1 hS2
  obtain ⟨hle1, -, ht1, -⟩ := mem_Pre.1 hS1
  obtain ⟨hle2, -, ht2, -⟩ := mem_Pre.1 hS2
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at h1 h2
  have := hle1 _ ht2
  have := hle2 _ ht1
  omega

theorem sumj (n c k : ℕ) :
    ∑ j ∈ range (k + 1), (if n = c + j then k.choose j else 0) =
      if c ≤ n then k.choose (n - c) else 0 := by
  split_ifs with hc
  · rw [sum_congr rfl (g := fun j => if n - c = j then k.choose j else 0)]
    · rw [sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at h; omega)]
    · intro j _
      congr 1
      apply propext
      omega
  · apply sum_eq_zero
    intro j _
    rw [if_neg (by omega)]

theorem inner_eq (n k : ℕ) :
    (∑ l : Fin 3, ∑ r : Fin 3, ∑ j ∈ range (k + 1),
      if n = 1 + 3*k + l.val + r.val + j then k.choose j else 0) = (V n k).card := by
  rw [V_card]
  simp only [Pre_card]
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ r : Fin 3, ∑ j ∈ range (k + 1),
      if n = 1 + 3*k + l + r.val + j then k.choose j else 0) 3]
  simp only [fun l => Fin.sum_univ_eq_sum_range (fun r => ∑ j ∈ range (k + 1),
      if n = 1 + 3*k + l + r + j then k.choose j else 0) 3]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  split_ifs with hr
  · apply sum_congr rfl
    intro l _
    rw [sumj n (1 + 3 * k + l + r) k]
    unfold H
    split_ifs with h1 h2 h2
    · congr 1; omega
    · omega
    · omega
    · rfl
  · apply sum_eq_zero
    intro l _
    rw [sumj n (1 + 3 * k + l + r) k, if_neg (by omega)]

theorem sub_card (n : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, x < n) :
    Fintype.card {x : Fin n // x.val ∈ S} = S.card := by
  rw [Fintype.card_subtype, ← card_map Fin.valEmbedding]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨⟨y, hS y hy⟩, hy, rfl⟩

theorem fiber_card {n k : ℕ} {S : Finset ℕ} (hS : S ∈ V n k) :
    ((univ.filter fun f : Fin (k + 1) → Fin n =>
        Function.Injective f ∧ Valid n (univ.image fun i => (f i).val)).filter
      (fun f => (univ.image fun i => (f i).val) = S)).card = (k + 1).factorial := by
  simp only [V, mem_filter, mem_powerset] at hS
  obtain ⟨-, hc, hv⟩ := hS
  have e : ((univ.filter fun f : Fin (k + 1) → Fin n =>
        Function.Injective f ∧ Valid n (univ.image fun i => (f i).val)).filter
      (fun f => (univ.image fun i => (f i).val) = S)) =
      univ.filter fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ ∀ i, (f i).val ∈ S := by
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, -⟩, he⟩
      refine ⟨hi, fun i => ?_⟩
      rw [← he]
      exact mem_image_of_mem _ (mem_univ i)
    · rintro ⟨hi, hm⟩
      have hsub : (univ.image fun i => (f i).val) ⊆ S := by
        intro y hy
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        exact hm i
      have hcard : (univ.image fun i => (f i).val).card = k + 1 := by
        rw [card_image_of_injective _ (fun i j h => hi (Fin.ext h))]
        simp
      have heq := eq_of_subset_of_card_le hsub (by rw [hc, hcard])
      exact ⟨⟨hi, heq ▸ hv⟩, heq⟩
  rw [e, ← Fintype.card_subtype]
  have eqv : {f : Fin (k + 1) → Fin n // Function.Injective f ∧ ∀ i, (f i).val ∈ S} ≃
      (Fin (k + 1) ↪ {x : Fin n // x.val ∈ S}) :=
    { toFun := fun f => ⟨fun i => ⟨f.1 i, f.2.2 i⟩, fun i j h => f.2.1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h),
        fun i => (e i).2⟩
      left_inv := fun f => rfl
      right_inv := fun e => rfl }
  rw [Fintype.card_congr eqv, Fintype.card_embedding_eq, sub_card n S hv.1, hc, Fintype.card_fin,
    Nat.descFactorial_self]

theorem labeled (n k : ℕ) :
    Set.ncard {f : Fin (k + 1) → Fin n |
      Function.Injective f ∧ Valid n (univ.image fun i => (f i).val)} =
      (k + 1).factorial * (V n k).card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (k + 1) → Fin n => univ.image fun i => (f i).val)
    (t := V n k)]
  · rw [sum_congr rfl (fun S hS => fiber_card hS), sum_const, smul_eq_mul, mul_comm]
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    obtain ⟨hi, hv⟩ := hf
    show (univ.image fun i => (f i).val) ∈ V n k
    unfold V
    rw [mem_filter, mem_powerset]
    refine ⟨fun y hy => mem_range.2 (hv.1 y hy), ?_, hv⟩
    rw [card_image_of_injective _ (fun i j h => hi (Fin.ext h))]
    simp

end A373783Pf

/-! The recurrence: the former edition's proof, by @VestigeClub, copied unchanged except for its
header comment. -/




namespace SeatingArrangements
open PowerSeries

noncomputable def factorialSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1).factorial : ℚ)

 theorem factorial_ode :
    X ^ 2 * derivative ℚ factorialSeries + (2 * X - 1) * factorialSeries + 1 = 0 := by
  rw [show (2 * X - 1) * factorialSeries = X * factorialSeries + X * factorialSeries - factorialSeries by ring]
  ext n
  rcases n with _ | n
  · norm_num [factorialSeries]
  rcases n with _ | n
  · norm_num [factorialSeries, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative]
  · simp [factorialSeries, coeff_X_pow_mul', coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ]
    ring

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries
noncomputable def S : PowerSeries ℚ := 1 + X + X^2
noncomputable def Q : PowerSeries ℚ := X^3 * (1+X)
noncomputable def G : PowerSeries ℚ := X * S^2 * factorialSeries.subst Q
noncomputable def D : PowerSeries ℚ := X^4 * (1+X)^2 * S
noncomputable def E : PowerSeries ℚ :=
  (2*Q-1)*(3+4*X)*S - X^3*(1+X)^2*(1+3*X+5*X^2)
noncomputable def H : PowerSeries ℚ := X*(3+4*X)*S^3

theorem Q_subst : HasSubst Q := HasSubst.of_constantCoeff_zero' (by simp [Q])
theorem Q_derivative : derivative ℚ Q = X^2*(3+4*X) := by
  simp [Q, Derivation.leibniz, derivative_pow]
  ring

theorem S_derivative : derivative ℚ S = 1+2*X := by
  simp [S, derivative_pow]

theorem substituted_factorial_ode :
    Q^2 * (derivative ℚ factorialSeries).subst Q +
      (2*Q-1)*factorialSeries.subst Q + 1 = 0 := by
  have h := congrArg (substAlgHom Q_subst) factorial_ode
  simpa only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero,
    substAlgHom_X, coe_substAlgHom] using h

theorem G_ode : D * derivative ℚ G + E*G + H = 0 := by
  have hS : S ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    norm_num [S] at this
  have hX : (X : PowerSeries ℚ) ≠ 0 := X_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hX) hS)
  rw [mul_zero]
  calc
    (X^3*S)*(D*derivative ℚ G+E*G+H) =
        X^4*(3+4*X)*S^4 *
          (Q^2 * (derivative ℚ factorialSeries).subst Q +
           (2*Q-1)*factorialSeries.subst Q+1) := by
      simp only [G, Derivation.leibniz, derivative_pow, derivative_X, derivative_subst Q_subst,
        S_derivative, Q_derivative]
      dsimp [D, E, H, Q, S]
      ring
    _ = 0 := by rw [substituted_factorial_ode]; ring

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

 theorem coeff_binomial (k n : ℕ) :
    coeff n ((1+X : PowerSeries ℚ)^k) = (k.choose n : ℚ) := by
  have h : (1+X : PowerSeries ℚ)^k = (((1 : Polynomial ℚ)+Polynomial.X)^k).toPowerSeries := by simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

 theorem Q_power (k : ℕ) : Q^k = X^(3*k)*(1+X)^k := by
  simp [Q, mul_pow, pow_mul]

 theorem coeff_Q_power_zero (k n : ℕ) (h : n < k) : coeff n (Q^k) = 0 := by
  rw [Q_power, coeff_X_pow_mul']
  simp [show ¬ 3*k ≤ n by omega]

 theorem coeff_subst_trunc (n m : ℕ) (hm : m ≤ n) :
    coeff m (factorialSeries.subst Q) =
      ∑ k ∈ Finset.range (n+1), ((k+1).factorial : ℚ) * coeff m (Q^k) := by
  rw [coeff_subst' Q_subst]
  simp only [factorialSeries, coeff_mk, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.mpr
  by_contra hn
  have hz := coeff_Q_power_zero k m (by omega)
  exact hk (by simp [hz])

 theorem prefactor_Q_power (k : ℕ) :
    X*S^2*Q^k = ∑ l : Fin 3, ∑ r : Fin 3,
      X^(1+3*k+l.val+r.val)*(1+X)^k := by
  rw [Q_power]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  simp only [S]
  simp only [pow_add, pow_one, pow_zero]
  ring

 theorem coeff_shift_binomial (n d k : ℕ) :
    coeff n (X^d*(1+X : PowerSeries ℚ)^k) =
      ∑ j ∈ Finset.range (k+1), if n=d+j then (k.choose j : ℚ) else 0 := by
  rw [coeff_X_pow_mul']
  split
  next h =>
    rw [coeff_binomial]
    by_cases hj : n-d < k+1
    · rw [Finset.sum_eq_single (n-d)]
      · rw [if_pos (show n=d+(n-d) by omega)]
      · intro b hb hne
        simp [show n ≠ d+b by omega]
      · intro hn
        exact False.elim (hn (Finset.mem_range.mpr hj))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj'
      simp [show n ≠ d+j by have := Finset.mem_range.mp hj'; omega]
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro j hj
    simp [show n ≠ d+j by omega]

 theorem coeff_prefactor_Q_power (n k : ℕ) :
    coeff n (X*S^2*Q^k) = ∑ l : Fin 3, ∑ r : Fin 3,
      ∑ j ∈ Finset.range (k+1), if n=1+3*k+l.val+r.val+j then (k.choose j : ℚ) else 0 := by
  rw [prefactor_Q_power]
  simp only [map_sum, coeff_shift_binomial]

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

def count (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (k+1).factorial *
    (∑ l : Fin 3, ∑ r : Fin 3, ∑ j ∈ Finset.range (k+1),
      if n=1+3*k+l.val+r.val+j then k.choose j else 0)

theorem coeff_G_trunc (n : ℕ) :
    coeff n G = ∑ k ∈ Finset.range (n+1),
      ((k+1).factorial : ℚ) * coeff n (X*S^2*Q^k) := by
  classical
  have htrunc : coeff n G = coeff n
      (X*S^2*(∑ k ∈ Finset.range (n+1), ((k+1).factorial : ℚ) • Q^k)) := by
    rw [G, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [coeff_subst_trunc n ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
  rw [htrunc, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_smul_comm, map_smul, smul_eq_mul]

theorem coeff_G (n : ℕ) : coeff n G = (count n : ℚ) := by
  classical
  rw [coeff_G_trunc, Finset.sum_range_succ]
  have hz : coeff n (X*S^2*Q^n) = 0 := by
    rw [coeff_prefactor_Q_power]
    apply Finset.sum_eq_zero
    intro l hl
    apply Finset.sum_eq_zero
    intro r hr
    apply Finset.sum_eq_zero
    intro j hj
    simp [show n ≠ 1+3*n+l.val+r.val+j by omega]
  rw [hz, mul_zero, add_zero]
  simp only [count, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_prefactor_Q_power]

end SeatingArrangements

namespace SeatingArrangements
open PowerSeries

theorem coeff_shift_derivative (f : PowerSeries ℚ) (n d : ℕ) (hd : d ≤ n) (hpos : 1 ≤ d) :
    coeff n (X^d*derivative ℚ f) = coeff (n-(d-1)) f * ((n : ℚ)-d+1) := by
  rw [coeff_X_pow_mul', if_pos hd, coeff_derivative]
  rw [show n-d+1 = n-(d-1) by omega]
  congr 1
  rw [Nat.cast_sub hd]

 theorem H_coeff_zero (n : ℕ) (hn : 9 ≤ n) : coeff n H = 0 := by
  have h : H = (3 : ℚ) • X + (13 : ℚ) • X^2 + (30 : ℚ) • X^3 + (45 : ℚ) • X^4 + (46 : ℚ) • X^5 +
      (33 : ℚ) • X^6 + (15 : ℚ) • X^7 + (4 : ℚ) • X^8 := by
    simp only [H, S, Algebra.smul_def, map_ofNat]
    ring
  rw [h]
  have hs : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 := by omega
  simp [map_add, map_smul, coeff_X, coeff_X_pow, hs.1, hs.2.1, hs.2.2.1,
    hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2]

 theorem count_recurrence (n : ℕ) (hn : 9 ≤ n) :
    3 * (count n : ℤ) =
      -7 * count (n-1) - 7 * count (n-2) + ((n : ℤ)-2) * count (n-3) +
      3 * ((n : ℤ)+1) * count (n-4) + 4 * ((n : ℤ)-1) * count (n-5) +
      3 * ((n : ℤ)-3) * count (n-6) + ((n : ℤ)-4) * count (n-7) := by
  have h := G_ode
  have he : D*derivative ℚ G+E*G+H =
      X^4*derivative ℚ G + (3 : ℚ) • (X^5*derivative ℚ G) + (4 : ℚ) • (X^6*derivative ℚ G) +
      (3 : ℚ) • (X^7*derivative ℚ G) + X^8*derivative ℚ G - (3 : ℚ) • G - (7 : ℚ) • (X*G) -
      (7 : ℚ) • (X^2*G) + X^3*G + (15 : ℚ) • (X^4*G) + (16 : ℚ) • (X^5*G) + (9 : ℚ) • (X^6*G) +
      (3 : ℚ) • (X^7*G) + H := by
    simp only [D, E, Q, S, Algebra.smul_def, map_ofNat]
    ring
  rw [he] at h
  have hc := congrArg (coeff n) h
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have h8 : 8 ≤ n := by omega
  simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul,
    coeff_shift_derivative G n 4 h4 (by omega), coeff_shift_derivative G n 5 h5 (by omega),
    coeff_shift_derivative G n 6 h6 (by omega), coeff_shift_derivative G n 7 h7 (by omega),
    coeff_shift_derivative G n 8 h8 (by omega),
    show (X : PowerSeries ℚ)*G = X^1*G by simp,
    coeff_X_pow_mul', if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5,
    if_pos h6, if_pos h7, H_coeff_zero n hn, coeff_G] at hc
  norm_num at hc
  have hr : (3 : ℚ) * count n =
      -7 * count (n-1) - 7 * count (n-2) + ((n : ℚ)-2) * count (n-3) +
      3 * ((n : ℚ)+1) * count (n-4) + 4 * ((n : ℚ)-1) * count (n-5) +
      3 * ((n : ℚ)-3) * count (n-6) + ((n : ℚ)-4) * count (n-7) := by
    linear_combination -hc
  exact_mod_cast hr

end SeatingArrangements

theorem OMA.solution : type_of% @OMA.S_oeis_a373783_c2.main := by
  refine ⟨fun n => ?_, fun n hn => SeatingArrangements.count_recurrence n hn⟩
  unfold OMA.S_oeis_a373783_c2.count OMA.S_oeis_a373783_c2.a
  apply Finset.sum_congr rfl
  intro k _
  rw [A373783Pf.labeled, A373783Pf.inner_eq]
