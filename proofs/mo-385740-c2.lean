import OMAStatements.S_mo_385740_c2
import Mathlib

namespace W28g
open OMA.S_mo_385740_c2
open scoped Classical

/-- The labelled neighbours of `x`. -/
def ty {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n) : Set (Fin n) := {v | v.val < k ∧ G.Adj x v}

section
variable {n k : ℕ} {G H : SimpleGraph (Fin n)} {σ : Fin n ≃ Fin n}
  (hσ : ∀ v : Fin n, v.val < k → σ v = v)
  (e : ∀ v : Fin n, card G v ≃g card H (σ v))
  (he : ∀ v, ∀ x : {x : Fin n // x ≠ v}, x.val.val < k → (e v x).val = x.val)

include hσ in
lemma σ_un {u : Fin n} (hu : k ≤ u.val) : k ≤ (σ u).val := by
  by_contra h
  push Not at h
  have h1 := hσ _ h
  have h2 := σ.injective h1
  rw [h2] at h
  omega

include he in
lemma e_un {u : Fin n} (hu : k ≤ u.val) (x : {x : Fin n // x ≠ u}) :
    k ≤ (e u x).val.val ↔ k ≤ x.val.val := by
  constructor
  · intro h
    by_contra h2
    push Not at h2
    rw [he u x h2] at h
    omega
  · intro h
    by_contra h2
    push Not at h2
    have hv : (e u x).val ≠ u := by rintro h3; rw [h3] at h2; omega
    have h4 := he u ⟨(e u x).val, hv⟩ h2
    have h5 : e u ⟨(e u x).val, hv⟩ = e u x := Subtype.ext h4
    have h6 := (e u).injective h5
    have h7 := congrArg (fun z => z.val.val) h6
    simp only at h7
    omega

lemma e_adj (u : Fin n) (x y : {x : Fin n // x ≠ u}) :
    H.Adj (e u x).val (e u y).val ↔ G.Adj x.val y.val := (e u).map_rel_iff

include he in
lemma e_ty {u : Fin n} (hu : k ≤ u.val) (x : {x : Fin n // x ≠ u}) :
    ty k H (e u x).val = ty k G x.val := by
  ext v
  simp only [ty, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hv
  have hvu : v ≠ u := by rintro rfl; omega
  have := e_adj e u x ⟨v, hvu⟩
  rw [he u ⟨v, hvu⟩ hv] at this
  exact this

lemma sum_ne (u : Fin n) (f : Fin n → ℤ) : ∑ x : {x : Fin n // x ≠ u}, f x.val = ∑ x, f x - f u := by
  have h1 : ∑ x : {x : Fin n // x ≠ u}, f x.val = ∑ x ∈ Finset.univ.erase u, f x := by
    symm
    apply Finset.sum_subtype
    intro x; simp
  rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ u)]

include hσ he in
/-- Counting: the deck determines the labelled neighbours of each deleted unlabelled vertex. -/
lemma ty_σ (hk : k + 3 ≤ n) {u : Fin n} (hu : k ≤ u.val) : ty k H (σ u) = ty k G u := by
  set τ := ty k G u with hτ
  let a : Fin n → ℤ := fun x => if k ≤ x.val ∧ ty k G x = τ then 1 else 0
  let b : Fin n → ℤ := fun x => if k ≤ x.val ∧ ty k H x = τ then 1 else 0
  have h1 : ∀ w : Fin n, k ≤ w.val → ∑ x, a x - a w = ∑ x, b x - b (σ w) := by
    intro w hw
    rw [← sum_ne, ← sum_ne]
    apply Fintype.sum_equiv (e w).toEquiv
    intro x
    change (if k ≤ x.val.val ∧ ty k G x.val = τ then (1 : ℤ) else 0)
      = if k ≤ (e w x).val.val ∧ ty k H (e w x).val = τ then 1 else 0
    rw [e_ty e he hw x]
    simp only [e_un e he hw x]
  let U : Finset (Fin n) := Finset.univ.filter (fun x => k ≤ x.val)
  have h2 : ∑ w ∈ U, a w = ∑ x, a x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have : ¬ k ≤ x.val := by simpa [U] using hx
    simp [a, this]
  have h3 : ∑ w ∈ U, b (σ w) = ∑ x, b x := by
    rw [← Equiv.sum_comp σ b]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have : ¬ k ≤ x.val := by simpa [U] using hx
    rw [hσ x (by omega)]
    simp [b, this]
  have h4 := Finset.sum_congr (rfl : U = U) (fun w hw => h1 w (by simpa [U] using hw))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2, h3, Finset.sum_const, Finset.sum_const] at h4
  have h5 : 2 ≤ U.card := by
    have : ({⟨k, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin n)) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [U]
    calc 2 = ({⟨k, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin n)).card := by
          rw [Finset.card_pair]; simp
      _ ≤ _ := Finset.card_le_card this
  have h6 : ∑ x, a x = ∑ x, b x := by
    have h7 : ((U.card : ℤ) - 1) * (∑ x, a x - ∑ x, b x) = 0 := by
      simp only [nsmul_eq_mul] at h4
      linear_combination h4
    have h8 : ((U.card : ℤ) - 1) ≠ 0 := by
      have : (2 : ℤ) ≤ U.card := by exact_mod_cast h5
      omega
    have := (mul_eq_zero.1 h7).resolve_left h8
    omega
  have h9 : b (σ u) = a u := by have := h1 u hu; omega
  have h10 : a u = 1 := by simp [a, hu, hτ]
  rw [h10] at h9
  by_contra hc
  simp [b, hc] at h9

/-- An unlabelled vertex different from two given vertices. -/
lemma third (hk : k + 3 ≤ n) (x y : Fin n) : ∃ u : Fin n, k ≤ u.val ∧ x ≠ u ∧ y ≠ u := by
  by_cases h1 : x.val ≠ k ∧ y.val ≠ k
  · exact ⟨⟨k, by omega⟩, le_rfl, fun h => h1.1 (by rw [h]), fun h => h1.2 (by rw [h])⟩
  by_cases h2 : x.val ≠ k + 1 ∧ y.val ≠ k + 1
  · exact ⟨⟨k + 1, by omega⟩, by simp, fun h => h2.1 (by rw [h]), fun h => h2.2 (by rw [h])⟩
  · refine ⟨⟨k + 2, by omega⟩, by simp, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg Fin.val h
      simp only at this
      omega

include hσ he in
/-- It is enough to preserve adjacency between unlabelled vertices. -/
lemma glue (hk : k + 3 ≤ n)
    (hU : ∀ x y : Fin n, k ≤ x.val → k ≤ y.val → x ≠ y → (H.Adj (σ x) (σ y) ↔ G.Adj x y)) :
    LabelledIso k G H := by
  have mixed : ∀ x v : Fin n, k ≤ x.val → v.val < k → (H.Adj (σ x) v ↔ G.Adj x v) := by
    intro x v hx hv
    have := ty_σ hσ e he hk hx
    have h1 := congrArg (fun S : Set (Fin n) => v ∈ S) this
    simpa [ty, hv] using h1
  refine ⟨⟨σ, ?_⟩, hσ⟩
  intro x y
  change H.Adj (σ x) (σ y) ↔ G.Adj x y
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : k ≤ x.val <;> by_cases hy : k ≤ y.val
  · exact hU x y hx hy hxy
  · rw [hσ y (by omega)]; exact mixed x y hx (by omega)
  · rw [hσ x (by omega), H.adj_comm, G.adj_comm]; exact mixed y x hy (by omega)
  · rw [hσ y (by omega), hσ x (by omega)]
    obtain ⟨u, hu, h1, h2⟩ := third hk x y
    have := e_adj e u ⟨x, h1⟩ ⟨y, h2⟩
    rwa [he u ⟨x, h1⟩ (by simpa using hx), he u ⟨y, h2⟩ (by simpa using hy)] at this

end

lemma split {n k : ℕ} {G H : SimpleGraph (Fin n)} (h : SameLabelledDeck k G H) :
    ∃ σ : Fin n ≃ Fin n, (∀ v : Fin n, v.val < k → σ v = v) ∧
      ∃ e : ∀ v : Fin n, card G v ≃g card H (σ v),
        ∀ v, ∀ x : {x : Fin n // x ≠ v}, x.val.val < k → (e v x).val = x.val := by
  obtain ⟨σ, h1, h2⟩ := h
  choose e he using h2
  exact ⟨σ, h1, e, he⟩

/-- Four numbers in a range of length three are not distinct. -/
lemma pig {m a x y c : ℕ} (ha : m ≤ a ∧ a < m + 3) (hx : m ≤ x ∧ x < m + 3) (hy : m ≤ y ∧ y < m + 3)
    (hc : m ≤ c ∧ c < m + 3) (h1 : a ≠ c) (h2 : x ≠ c) (h3 : y ≠ c) (h4 : x ≠ y) : a = x ∨ a = y := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha.1
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hx.1
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hy.1
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc.1
  have a1 : a < 3 := by omega
  have a2 : x < 3 := by omega
  have a3 : y < 3 := by omega
  have a4 : c < 3 := by omega
  clear ha hx hy hc
  interval_cases c <;> interval_cases x <;> interval_cases y <;> omega

theorem three (n : ℕ) (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) (h : SameLabelledDeck (n - 3) G H) :
    LabelledIso (n - 3) G H := by
  obtain ⟨σ, hσ, e, he⟩ := split h
  refine glue hσ e he (by omega) fun x y hx hy hxy => ?_
  obtain ⟨u, hu, h1, h2⟩ := third (k := n - 3) (by omega) x y
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have h1' : x.val ≠ u.val := fun h => h1 (Fin.ext h)
  have h2' : y.val ≠ u.val := fun h => h2 (Fin.ext h)
  have k1 := (e_un e he hu ⟨x, h1⟩).2 hx
  have k2 := (e_un e he hu ⟨y, h2⟩).2 hy
  have m1 := σ_un hσ hx
  have m2 := σ_un hσ hy
  have m3 := σ_un hσ hu
  have d1 : (e u ⟨x, h1⟩).val.val ≠ (σ u).val := fun h => (e u ⟨x, h1⟩).2 (Fin.ext h)
  have d2 : (e u ⟨y, h2⟩).val.val ≠ (σ u).val := fun h => (e u ⟨y, h2⟩).2 (Fin.ext h)
  have d3 : (e u ⟨x, h1⟩).val.val ≠ (e u ⟨y, h2⟩).val.val := by
    intro h
    have := (e u).injective (Subtype.ext (Fin.ext h))
    exact hxy (congrArg Subtype.val this)
  have d4 : (σ x).val ≠ (σ u).val := fun h => h1 (σ.injective (Fin.ext h))
  have d5 : (σ y).val ≠ (σ u).val := fun h => h2 (σ.injective (Fin.ext h))
  have d6 : (σ x).val ≠ (σ y).val := fun h => hxy (σ.injective (Fin.ext h))
  have b1 := (e u ⟨x, h1⟩).val.isLt
  have b2 := (e u ⟨y, h2⟩).val.isLt
  have b3 := (σ x).isLt
  have b4 := (σ y).isLt
  have b5 := (σ u).isLt
  have key := e_adj e u ⟨x, h1⟩ ⟨y, h2⟩
  have cases : ((e u ⟨x, h1⟩).val.val = (σ x).val ∧ (e u ⟨y, h2⟩).val.val = (σ y).val) ∨
      ((e u ⟨x, h1⟩).val.val = (σ y).val ∧ (e u ⟨y, h2⟩).val.val = (σ x).val) := by
    have hn3 : n - 3 + 3 = n := by omega
    have r1 := pig (m := n - 3) ⟨k1, by rw [hn3]; exact b1⟩ ⟨m1, by rw [hn3]; exact b3⟩
      ⟨m2, by rw [hn3]; exact b4⟩ ⟨m3, by rw [hn3]; exact b5⟩ d1 d4 d5 d6
    have r2 := pig (m := n - 3) ⟨k2, by rw [hn3]; exact b2⟩ ⟨m1, by rw [hn3]; exact b3⟩
      ⟨m2, by rw [hn3]; exact b4⟩ ⟨m3, by rw [hn3]; exact b5⟩ d2 d4 d5 d6
    rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
    · exact absurd (r1.trans r2.symm) d3
    · exact Or.inl ⟨r1, r2⟩
    · exact Or.inr ⟨r1, r2⟩
    · exact absurd (r1.trans r2.symm) d3
  rcases cases with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rwa [Fin.ext c1, Fin.ext c2] at key
  · rw [Fin.ext c1, Fin.ext c2] at key
    rw [H.adj_comm]; exact key

theorem resolving (n k : ℕ) (hk : k + 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hr : ∀ x y : Fin n, k ≤ x.val → k ≤ y.val → x ≠ y → ∃ v : Fin n, v.val < k ∧ ¬ (G.Adj x v ↔ G.Adj y v))
    (h : SameLabelledDeck k G H) : LabelledIso k G H := by
  obtain ⟨σ, hσ, e, he⟩ := split h
  have inj : ∀ x y : Fin n, k ≤ x.val → k ≤ y.val → ty k G x = ty k G y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    obtain ⟨v, hv, hn⟩ := hr x y hx hy hne
    apply hn
    have h1 := congrArg (fun S : Set (Fin n) => v ∈ S) hxy
    simpa [ty, hv] using h1
  have same : ∀ u x : Fin n, k ≤ u.val → k ≤ x.val → ∀ h : x ≠ u, (e u ⟨x, h⟩).val = σ x := by
    intro u x hu hx h
    have h1 := e_ty e he hu ⟨x, h⟩
    have h2 : k ≤ (σ.symm (e u ⟨x, h⟩).val).val := by
      by_contra h3
      push Not at h3
      have h4 := hσ _ h3
      rw [Equiv.apply_symm_apply] at h4
      have h5 := (e_un e he hu ⟨x, h⟩).2 hx
      rw [h4] at h5
      omega
    have h3 := ty_σ hσ e he hk h2
    rw [Equiv.apply_symm_apply, h1] at h3
    have h4 := inj _ _ hx h2 h3
    have h5 := congrArg σ h4
    rw [Equiv.apply_symm_apply] at h5
    exact h5.symm
  refine glue hσ e he hk fun x y hx hy hxy => ?_
  obtain ⟨u, hu, h1, h2⟩ := third hk x y
  have key := e_adj e u ⟨x, h1⟩ ⟨y, h2⟩
  rwa [same u x hu hx h1, same u y hu hy h2] at key

end W28g

theorem OMA.solution : type_of% @OMA.S_mo_385740_c2.main := by
  exact ⟨W28g.three, W28g.resolving⟩
