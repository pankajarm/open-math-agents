import OMAStatements.S_mo_237441
import Mathlib

namespace OMA.W240

open Finset

theorem ite_and_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then 1 else 0 : ℕ) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

def e4 (Y : Type*) : (Fin 4 → Y) ≃ Y × Y × Y × Y where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem card4 (Y : Type*) [Fintype Y] (P : Y → Y → Y → Y → Prop)
    [∀ a b c e, Decidable (P a b c e)] :
    Nat.card {f : Fin 4 → Y // P (f 0) (f 1) (f 2) (f 3)} =
      ∑ a, ∑ b, ∑ c, ∑ e, (if P a b c e then 1 else 0 : ℕ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_equiv (e4 Y) (fun a => if P (a 0) (a 1) (a 2) (a 3) then 1 else 0)
    (fun x => if P x.1 x.2.1 x.2.2.1 x.2.2.2 then 1 else 0) (fun f => rfl)]
  simp only [Fintype.sum_prod_type]

theorem sq_count (Y : Type*) [Fintype Y] [DecidableEq Y] :
    ∑ a : Y, ∑ b : Y, ∑ c : Y, ∑ e : Y,
      (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0 : ℕ) =
      Fintype.card Y * ((Fintype.card Y - 1) ^ 2 +
        (Fintype.card Y - 1) * (Fintype.card Y - 2) ^ 2) := by
  set n := Fintype.card Y
  have h1 : ∀ a b : Y, ∑ c : Y, ∑ e : Y,
      (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0 : ℕ) =
      (∑ c : Y, if a ≠ c ∧ b ≠ c then 1 else 0) ^ 2 := by
    intro a b
    rw [sq, Finset.sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => ?_
    rw [← ite_and_one]
    exact if_congr (by tauto) rfl rfl
  have h2 : ∀ a b : Y, (∑ c : Y, if a ≠ c ∧ b ≠ c then 1 else 0 : ℕ) =
      if a = b then n - 1 else n - 2 := by
    intro a b
    rw [Finset.sum_boole]
    have : (univ.filter fun c => a ≠ c ∧ b ≠ c) = univ \ {a, b} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
    rw [this, Finset.card_univ_sdiff]
    split_ifs with hab
    · subst hab; simp [n]
    · rw [card_pair hab]; simp [n]
  have h3 : ∀ a : Y, ∑ b : Y, (if a = b then n - 1 else n - 2) ^ 2 =
      (n - 1) ^ 2 + (n - 1) * (n - 2) ^ 2 := by
    intro a
    rw [← Finset.add_sum_erase _ _ (mem_univ a), if_pos rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (n - 2) ^ 2)]
    · rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, smul_eq_mul]
    · intro b hb
      rw [if_neg (Ne.symm (ne_of_mem_erase hb))]
  simp_rw [h1, h2, h3]
  rw [sum_const, card_univ, smul_eq_mul]

def G (n : ℕ) : ℕ := ∑ a : Fin n, ∑ c : Fin n, if c < a then a.val * c.val else 0

theorem rd_count (n : ℕ) : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n,
    (if b < a ∧ e < c ∧ c < a then 1 else 0 : ℕ) = G n := by
  have hc : ∀ x : Fin n, ∑ y : Fin n, (if y < x then 1 else 0 : ℕ) = x.val := by
    intro x
    rw [sum_boole, filter_gt_eq_Iio, Fin.card_Iio]; simp
  unfold G
  refine sum_congr rfl fun a _ => ?_
  calc ∑ b : Fin n, ∑ c : Fin n, ∑ e : Fin n,
        (if b < a ∧ e < c ∧ c < a then 1 else 0 : ℕ)
      = ∑ b : Fin n, ∑ c : Fin n, ((if b < a then 1 else 0) *
          ((if c < a then 1 else 0) * ∑ e : Fin n, (if e < c then 1 else 0 : ℕ))) := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [ite_and_one, ite_and_one]
        ring
    _ = (∑ b : Fin n, (if b < a then 1 else 0 : ℕ)) *
          ∑ c : Fin n, ((if c < a then 1 else 0) * ∑ e : Fin n, (if e < c then 1 else 0 : ℕ)) := by
        rw [sum_mul_sum]
    _ = ∑ c : Fin n, if c < a then a.val * c.val else 0 := by
        rw [hc, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [hc]
        split_ifs <;> simp

theorem G_succ (n : ℕ) : G (n + 1) = G n + n * n.choose 2 := by
  unfold G
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc,
    Fin.val_last, Fin.castSucc_lt_last, if_true, lt_irrefl, if_false, add_zero]
  have hno : ∀ a : Fin n, ¬ Fin.last n < Fin.castSucc a := fun a h =>
    (lt_asymm h) (Fin.castSucc_lt_last a)
  simp only [hno, if_false, add_zero]
  congr 1
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id,
    Nat.choose_two_right]

theorem G_eq (n : ℕ) : G n = 2 * n.choose 3 + 3 * n.choose 4 := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [G_succ, ih, Nat.choose_succ_succ' n 2, Nat.choose_succ_succ' n 3]
    have h := Nat.choose_succ_right_eq n 2
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have : m + 2 - 2 = m := by omega
      rw [this] at h
      nlinarith [h]

theorem rd_gen (X : Type*) [Fintype X] (k : X → ℕ) (hk : Function.Injective k) :
    Nat.card {f : Fin 4 → X // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
      2 * (Fintype.card X).choose 3 + 3 * (Fintype.card X).choose 4 := by
  classical
  let _ : LinearOrder X := LinearOrder.lift' k hk
  let φ : Fin (Fintype.card X) ≃ X :=
    (Fin.revPerm).trans (Fintype.orderIsoFinOfCardEq X rfl).toEquiv
  have hφ : ∀ i j, k (φ i) < k (φ j) ↔ j < i := by
    intro i j
    change φ i < φ j ↔ j < i
    exact (OrderIso.lt_iff_lt _).trans Fin.rev_lt_rev
  have e1 : Nat.card {f : Fin 4 → X // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)}
      = Nat.card {g : Fin 4 → Fin (Fintype.card X) // g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0} := by
    refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) φ) ?_)).symm
    intro g
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq, hφ]
  rw [e1, card4 (Fin (Fintype.card X)) (fun a b c e => b < a ∧ e < c ∧ c < a), ← G_eq,
    ← rd_count]

theorem lc_card {m : ℕ} (d : ℕ) (S : Finset (Fin m)) (hS : S.card = d + 2) :
    Fintype.card (OMA.S_mo_237441.LocalCircuit d S) = d + 2 := by
  classical
  unfold OMA.S_mo_237441.LocalCircuit
  rw [Fintype.card_subtype]
  have : (univ.filter fun U : Finset (Fin m) => U ⊆ S ∧ U.card = d + 1) = S.powersetCard (d + 1) := by
    ext U
    simp [mem_powersetCard]
  rw [this, card_powersetCard, hS, Nat.choose_succ_self_right]

theorem sq_formula (n : ℕ) (hn : 2 ≤ n) :
    n * ((n - 1) ^ 2 + (n - 1) * (n - 2) ^ 2) =
      2 * n.choose 2 + 12 * n.choose 3 + 24 * n.choose 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases m with _ | _ | m
  · decide
  · decide
  · have e1 : m + 1 + 1 + 2 - 1 = m + 3 := by omega
    have e2 : m + 1 + 1 + 2 - 2 = m + 2 := by omega
    have e3 : m + 1 + 1 + 2 - 3 = m + 1 := by omega
    have h2 : (m + 1 + 1 + 2).choose 2 * 2 = (m + 1 + 1 + 2).choose 1 * (m + 1 + 1 + 2 - 1) :=
      Nat.choose_succ_right_eq _ 1
    have h3 : (m + 1 + 1 + 2).choose 3 * 3 = (m + 1 + 1 + 2).choose 2 * (m + 1 + 1 + 2 - 2) :=
      Nat.choose_succ_right_eq _ 2
    have h4 : (m + 1 + 1 + 2).choose 4 * 4 = (m + 1 + 1 + 2).choose 3 * (m + 1 + 1 + 2 - 3) :=
      Nat.choose_succ_right_eq _ 3
    rw [Nat.choose_one_right, e1] at h2
    rw [e2] at h3
    rw [e3] at h4
    rw [e1, e2]
    zify at h2 h3 h4 ⊢
    linear_combination (-6 : ℤ) * h4 + (-(2 * (m : ℤ) + 6)) * h3 +
      (-((m : ℤ) ^ 2 + 5 * m + 7)) * h2

end OMA.W240

open Finset OMA.W240 in
theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  classical
  have hsup : Fintype.card (OMA.S_mo_237441.Support m d) = m.choose (d + 2) := by
    unfold OMA.S_mo_237441.Support
    rw [Fintype.card_finset_len, Fintype.card_fin]
  constructor
  · rw [Nat.card_sigma]
    have hf : ∀ S : OMA.S_mo_237441.Support m d,
        Nat.card {f : Fin 4 → OMA.S_mo_237441.LocalCircuit d S.val //
          f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
        2 * (d + 2).choose 2 + 12 * (d + 2).choose 3 + 24 * (d + 2).choose 4 := by
      intro S
      rw [card4 _ (fun a b c e => a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e)]
      rw [sq_count, lc_card d S.val S.property]
      exact sq_formula (d + 2) (by omega)
    rw [Finset.sum_congr rfl (fun S _ => hf S), sum_const, card_univ, hsup, smul_eq_mul]
  · rw [Nat.card_sigma]
    have hf : ∀ S : OMA.S_mo_237441.Support m d,
        Nat.card {f : Fin 4 → OMA.S_mo_237441.LocalCircuit d S.val //
          key (f 0).val < key (f 1).val ∧ key (f 2).val < key (f 3).val ∧
            key (f 0).val < key (f 2).val} =
        2 * (d + 2).choose 3 + 3 * (d + 2).choose 4 := by
      intro S
      rw [rd_gen _ (fun U => key U.val) (fun U V h => Subtype.ext (hkey h)),
        lc_card d S.val S.property]
    rw [Finset.sum_congr rfl (fun S _ => hf S), sum_const, card_univ, hsup, smul_eq_mul]
