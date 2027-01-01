import OMAStatements.S_oeis_a048775_c2
import Mathlib

namespace A048775Pf

theorem mono_card (n m : ℕ) :
    Nat.card {f : Fin n → Fin m // Monotone f} = Nat.multichoose m n := by
  let F : {f : Fin n → Fin m // Monotone f} → Sym (Fin m) n :=
    fun f => ⟨(List.ofFn f.1 : Multiset (Fin m)), by simp⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
      have h1 : (List.ofFn f : Multiset (Fin m)) = (List.ofFn g : Multiset (Fin m)) :=
        congrArg Subtype.val h
      have hp := Quotient.exact h1
      have := List.Perm.eq_of_sortedLE (hf.sortedLE_ofFn) (hg.sortedLE_ofFn) hp
      exact Subtype.ext (List.ofFn_injective this)
    · intro s
      have hl : (s.1.sort (· ≤ ·)).length = n := by
        rw [Multiset.length_sort]; exact s.2
      have hs : (s.1.sort (· ≤ ·)).SortedLE := (Multiset.pairwise_sort _ _).sortedLE
      refine ⟨⟨fun i => (s.1.sort (· ≤ ·))[i.1]'(by rw [hl]; exact i.2), ?_⟩, ?_⟩
      · intro i j hij
        exact hs.getElem_le_getElem_of_le hij
      · apply Subtype.ext
        change ((List.ofFn _ : List (Fin m)) : Multiset (Fin m)) = s.1
        have : List.ofFn (fun i : Fin n => (s.1.sort (· ≤ ·))[i.1]'(by rw [hl]; exact i.2)) =
            s.1.sort (· ≤ ·) := by
          apply List.ext_getElem (by simp)
          intro k h1 h2
          simp
        rw [this, Multiset.sort_eq]
  rw [Nat.card_congr (Equiv.ofBijective F hF), Sym.natCard_sym_eq_multichoose, Nat.card_eq_fintype_card,
    Fintype.card_fin]


open OMA.S_oeis_a048775_c2

open Classical in
theorem card_split {α : Type} [Fintype α] (p q : α → Prop) :
    Nat.card {x // p x} = Nat.card {x // p x ∧ q x} + Nat.card {x // p x ∧ ¬ q x} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_filter_add_card_filter_not (p := q) (s := Finset.univ.filter p)]
  simp [Finset.filter_filter]

/-- The middle values 1..n of Fin (n + 2). -/
def Mid {n : ℕ} (v : Fin (n + 2)) : Prop := 0 < v.1 ∧ v.1 < n + 1

instance {n : ℕ} (v : Fin (n + 2)) : Decidable (Mid v) := by unfold Mid; infer_instance

noncomputable def phi {n : ℕ} (h : Fin n → Fin (n + 2)) (x : Fin n) : Option (Fin n) :=
  if hm : Mid (h x) then some ⟨(h x).1 - 1, by unfold Mid at hm; omega⟩ else none

theorem phi_some {n : ℕ} {h : Fin n → Fin (n + 2)} {x u : Fin n} :
    phi h x = some u ↔ (h x).1 = u.1 + 1 := by
  unfold phi
  split_ifs with hm
  · unfold Mid at hm
    constructor
    · intro e
      have := congrArg Fin.val (Option.some.inj e)
      simp only at this
      omega
    · intro e
      congr 1
      ext
      simp only
      omega
  · unfold Mid at hm
    constructor
    · intro e
      cases e
    · intro e
      exfalso
      have := u.2
      exact hm ⟨by omega, by omega⟩

theorem phi_none {n : ℕ} {h : Fin n → Fin (n + 2)} {x : Fin n} :
    phi h x = none ↔ ¬ Mid (h x) := by
  unfold phi
  split_ifs with hm <;> simp [hm]

theorem phi_good {n : ℕ} {h : Fin n → Fin (n + 2)} (hmo : Monotone h) (hx : ∃ x, Mid (h x)) :
    IntervalMonotone (phi h) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hx
    exact ⟨x, fun e => (phi_none.1 e) hx⟩
  · intro x y z hxy hyz gx gz gy
    have a1 := hmo hxy
    have a2 := hmo hyz
    rw [phi_none] at gy
    have : Mid (h x) := by by_contra c; exact gx (phi_none.2 c)
    have : Mid (h z) := by by_contra c; exact gz (phi_none.2 c)
    unfold Mid at *
    rw [Fin.le_def] at a1 a2
    omega
  · intro x y u v hxy hu hv
    have := hmo hxy
    rw [phi_some] at hu hv
    rw [Fin.le_def] at this ⊢
    omega

open Classical in
noncomputable def psi {n : ℕ} (g : Fin n → Option (Fin n)) (x : Fin n) : Fin (n + 2) :=
  match g x with
  | some v => ⟨v.1 + 1, by omega⟩
  | none => if ∃ y, x < y ∧ g y ≠ none then 0 else Fin.last (n + 1)

theorem psi_some {n : ℕ} {g : Fin n → Option (Fin n)} {x v : Fin n} (e : g x = some v) :
    (psi g x).1 = v.1 + 1 := by
  unfold psi; rw [e]

theorem psi_none {n : ℕ} {g : Fin n → Option (Fin n)} {x : Fin n} (e : g x = none) :
    psi g x = if ∃ y, x < y ∧ g y ≠ none then 0 else Fin.last (n + 1) := by
  unfold psi; rw [e]

theorem psi_mono {n : ℕ} {g : Fin n → Option (Fin n)} (hg : IntervalMonotone g) :
    Monotone (psi g) := by
  obtain ⟨-, hconv, hmono⟩ := hg
  intro x y hxy
  rcases hgx : g x with _ | u <;> rcases hgy : g y with _ | v
  · rw [psi_none hgx, psi_none hgy]
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact Fin.zero_le _
    · exfalso
      obtain ⟨z, hz, hz'⟩ := h2
      exact h1 ⟨z, lt_of_le_of_lt hxy hz, hz'⟩
    · exact le_refl _
  · rw [psi_none hgx, if_pos]
    · exact Fin.zero_le _
    · refine ⟨y, lt_of_le_of_ne hxy ?_, by simp [hgy]⟩
      rintro rfl
      rw [hgx] at hgy
      cases hgy
  · rw [psi_none hgy, if_neg]
    · exact Fin.le_last _
    · rintro ⟨z, hz, hz'⟩
      exact hconv x y z hxy hz.le (by simp [hgx]) hz' (by simp [hgy])
  · rw [Fin.le_def, psi_some hgx, psi_some hgy]
    have := hmono x y u v hxy hgx hgy
    rw [Fin.le_def] at this
    omega

theorem psi_mid {n : ℕ} {g : Fin n → Option (Fin n)} (hg : IntervalMonotone g) :
    ∃ x, Mid (psi g x) := by
  obtain ⟨⟨x, hx⟩, -, -⟩ := hg
  rcases e : g x with _ | v
  · exact absurd e hx
  · refine ⟨x, ?_⟩
    unfold Mid
    rw [psi_some e]
    omega

theorem phi_psi {n : ℕ} (g : Fin n → Option (Fin n)) : phi (psi g) = g := by
  funext x
  rcases e : g x with _ | v
  · rw [phi_none, psi_none e]
    unfold Mid
    split_ifs <;> simp
  · rw [phi_some, psi_some e]

theorem psi_phi {n : ℕ} {h : Fin n → Fin (n + 2)} (hmo : Monotone h) (hx : ∃ x, Mid (h x)) :
    psi (phi h) = h := by
  funext x
  obtain ⟨x0, hx0⟩ := hx
  by_cases hm : Mid (h x)
  · have e : phi h x = some ⟨(h x).1 - 1, by unfold Mid at hm; omega⟩ := by
      rw [phi_some]; simp only; unfold Mid at hm; omega
    ext
    rw [psi_some e]
    simp only
    unfold Mid at hm
    omega
  · rw [psi_none (phi_none.2 hm)]
    unfold Mid at hm hx0
    split_ifs with hc
    · obtain ⟨y, hy, hy'⟩ := hc
      have hmy : Mid (h y) := by by_contra c; exact hy' (phi_none.2 c)
      have := hmo hy.le
      unfold Mid at hmy
      rw [Fin.le_def] at this
      ext
      simp only [Fin.val_zero]
      omega
    · push Not at hc
      have hlt : ¬ x < x0 := fun hlt => (phi_none.1 (hc x0 hlt)) (by unfold Mid; omega)
      have := hmo (not_lt.1 hlt)
      rw [Fin.le_def] at this
      ext
      simp only [Fin.val_last]
      omega

theorem good_card (n : ℕ) :
    Nat.card {g : Fin n → Option (Fin n) // IntervalMonotone g} =
      Nat.card {h : Fin n → Fin (n + 2) // Monotone h ∧ ∃ x, Mid (h x)} := by
  symm
  apply Nat.card_congr
  exact {
    toFun := fun h => ⟨phi h.1, phi_good h.2.1 h.2.2⟩
    invFun := fun g => ⟨psi g.1, psi_mono g.2, psi_mid g.2⟩
    left_inv := fun h => Subtype.ext (psi_phi h.2.1 h.2.2)
    right_inv := fun g => Subtype.ext (phi_psi g.1) }

theorem edge_card (n : ℕ) :
    Nat.card {h : Fin n → Fin (n + 2) // Monotone h ∧ ¬ ∃ x, Mid (h x)} = n + 1 := by
  rw [← Nat.multichoose_two n, ← mono_card n 2]
  apply Nat.card_congr
  exact {
    toFun := fun h => ⟨fun x => if (h.1 x).1 = 0 then 0 else 1, by
      intro x y hxy
      have := h.2.1 hxy
      rw [Fin.le_def] at this
      dsimp only
      split_ifs with a1 b1 b1
      · exact le_refl _
      · exact Fin.zero_le _
      · exfalso; omega
      · exact le_refl _⟩
    invFun := fun b => ⟨fun x => if b.1 x = 0 then 0 else Fin.last (n + 1), by
      intro x y hxy
      have := b.2 hxy
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact Fin.zero_le _
      · exfalso
        rw [h2] at this
        exact h1 (Fin.le_zero_iff.1 this)
      · exact le_refl _, by
      rintro ⟨x, hx⟩
      unfold Mid at hx
      dsimp only at hx
      split_ifs at hx <;> simp at hx⟩
    left_inv := fun h => by
      apply Subtype.ext
      funext x
      have hx : ¬ Mid (h.1 x) := fun c => h.2.2 ⟨x, c⟩
      unfold Mid at hx
      dsimp only
      have hb := (h.1 x).2
      by_cases h1 : (h.1 x).1 = 0
      · simp only [h1, ↓reduceIte]
        ext
        rw [h1]
        rfl
      · simp only [h1, ↓reduceIte]
        ext
        simp
        omega
    right_inv := fun b => by
      apply Subtype.ext
      funext x
      dsimp only
      split_ifs with h1 h2 h2 <;> simp_all
      apply Fin.ext
      have := (b.1 x).2
      have := Fin.val_ne_iff.2 h1
      simp only [Fin.val_one, Fin.val_zero] at *
      omega
}

theorem count_eq (n : ℕ) : (count n : ℤ) = a n := by
  have h1 : count n = Nat.card {g : Fin n → Option (Fin n) // IntervalMonotone g} := by
    rw [count, ← Nat.card_coe_set_eq]
    rfl
  have h2 := card_split (fun h : Fin n → Fin (n + 2) => Monotone h) (fun h => ∃ x, Mid (h x))
  rw [mono_card, edge_card, Nat.multichoose_eq] at h2
  rw [h1, good_card, a]
  have h3 : (n + 2 + n - 1).choose n = (2 * n + 1).choose (n + 1) := by
    rw [show n + 2 + n - 1 = 2 * n + 1 by omega, Nat.choose_symm_half]
  rw [h3] at h2
  omega

end A048775Pf

open OMA.S_oeis_a048775_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048775_c2.main := by
  refine ⟨A048775Pf.count_eq, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℤ)+2) * (2*(j+1)+1).choose (j+1+1) = 2*(2*j+3) * (2*j+1).choose (j+1) := by
    have h := Nat.add_one_mul_choose_eq (2*j+2) (j+1)
    rw [Nat.choose_succ_succ' (2*j+1) j, ← j.choose_symm_half] at h
    zify at h
    linear_combination -h
  have r4 := r (k+4)
  have r3 := r (k+3)
  have r2 := r (k+2)
  have r1 := r (k+1)
  simp [a, mul_add, add_assoc] at r1 r2 r3 r4 ⊢
  linear_combination r4 - 3 * r3 + 3 * r2 - r1
