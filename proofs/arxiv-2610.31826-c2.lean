import OMAStatements.S_arxiv_2610_31826_c2
import Mathlib

/-! First conjunct: the merged proof proofs/arxiv-2610.31826.lean (by @pankajarm), copied, as
`parent_main`. The other conjuncts are new: the antidiagonal of a multiset is indexed by a choice,
at each point of its support, of a splitting of the multiplicity (`prod_univ_sum`). -/

namespace OMA.S_arxiv_2610_31826_c2.Proof

open OMA.S_arxiv_2610_31826_c2 Finset

theorem parent_main : ∀ (X : Type*) [DecidableEq X], conv X (one X) (delta X) = unitFn X := by
  intro X _
  funext ξ
  have h := Finset.sum_powerset_neg_one_pow_card (x := ξ.toFinset)
  have key : ∑ s ∈ ξ.toFinset.powerset, (-1 : ℤ) ^ s.card = conv X (one X) (delta X) ξ := by
    unfold conv
    refine Finset.sum_of_injOn (fun s => (ξ - s.val, s.val)) ?_ ?_ ?_ ?_
    · intro a _ b _ hab
      exact Finset.val_injective (Prod.ext_iff.mp hab).2
    · intro s hs
      have hs' : s ⊆ ξ.toFinset := by simpa using hs
      have hle : s.val ≤ ξ :=
        (Multiset.le_iff_subset s.nodup).2 fun x hx => Multiset.mem_toFinset.1 (hs' hx)
      simp [Multiset.mem_antidiagonal, tsub_add_cancel_of_le hle]
    · rintro ⟨a, b⟩ hp hn
      have hab : a + b = ξ := by simpa using hp
      have hb : ¬ b.Nodup := by
        intro hb
        apply hn
        refine ⟨⟨b, hb⟩, ?_, ?_⟩
        · simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
          intro x hx
          have hx' : x ∈ b := hx
          simp [← hab, hx']
        · simp [← hab]
      simp [delta, hb]
    · intro s _
      simp [one, delta, s.nodup]
  rw [← key, h]
  simp [unitFn]

variable {X : Type*} [DecidableEq X]

/-- `mulFn` as a product over any finite set containing the support. -/
theorem mulFn_eq (G : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1)
    (m : Multiset X) (t : Finset X) (ht : m.toFinset ⊆ t) :
    mulFn X G m = ∏ x ∈ t, PowerSeries.coeff (Multiset.count x m) G := by
  unfold mulFn
  refine Finset.prod_subset ht ?_
  intro x _ hx
  have : Multiset.count x m = 0 := Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]

/-- The cycle with multiplicity `f i` at each point `i` of `s`. -/
def build (s : Finset X) (f : s → ℕ) : Multiset X := ∑ i : s, f i • ({(i : X)} : Multiset X)

theorem count_build (s : Finset X) (f : s → ℕ) (y : X) :
    Multiset.count y (build s f) = if h : y ∈ s then f ⟨y, h⟩ else 0 := by
  unfold build
  rw [Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨y, h⟩]
    · simp
    · intro b _ hb
      have : y ≠ (b : X) := fun e => hb (Subtype.ext e.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : y ≠ (b : X) := fun e => h (e ▸ b.2)
    simp [this]

theorem conv_mulFn (G H : PowerSeries ℤ) (hG : PowerSeries.constantCoeff G = 1)
    (hH : PowerSeries.constantCoeff H = 1) (ξ : Multiset X) :
    conv X (mulFn X G) (mulFn X H) ξ = mulFn X (G * H) ξ := by
  set s := ξ.toFinset with hs
  have rhs : mulFn X (G * H) ξ = ∑ c ∈ Fintype.piFinset
      (fun i : s => Finset.HasAntidiagonal.antidiagonal (Multiset.count (i : X) ξ)),
      ∏ i : s, PowerSeries.coeff (c i).1 G * PowerSeries.coeff (c i).2 H := by
    unfold mulFn
    rw [← hs, ← Finset.prod_coe_sort s]
    simp only [PowerSeries.coeff_mul]
    exact Finset.prod_univ_sum _ _
  rw [rhs]
  unfold conv
  have sub : ∀ p ∈ (Multiset.antidiagonal ξ).toFinset, p.1 ≤ ξ ∧ p.2 ≤ ξ := by
    intro p hp
    have e : p.1 + p.2 = ξ := by simpa using hp
    exact ⟨e ▸ Multiset.le_add_right _ _, e ▸ Multiset.le_add_left _ _⟩
  refine Finset.sum_nbij' (fun p i => (Multiset.count (i : X) p.1, Multiset.count (i : X) p.2))
    (fun c => (build s (fun i => (c i).1), build s (fun i => (c i).2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have e : p.1 + p.2 = ξ := by simpa using hp
    simp only [Fintype.mem_piFinset, Finset.HasAntidiagonal.mem_antidiagonal]
    intro i
    rw [← Multiset.count_add, e]
  · intro c hc
    simp only [Fintype.mem_piFinset, Finset.HasAntidiagonal.mem_antidiagonal] at hc
    simp only [Multiset.mem_toFinset, Multiset.mem_antidiagonal]
    ext y
    rw [Multiset.count_add, count_build, count_build]
    split_ifs with h
    · exact hc ⟨y, h⟩
    · have : y ∉ ξ := fun h' => h (Multiset.mem_toFinset.2 h')
      simp [Multiset.count_eq_zero.2 this]
  · intro p hp
    obtain ⟨h1, h2⟩ := sub p hp
    have key : ∀ m : Multiset X, m ≤ ξ → build s (fun i => Multiset.count (i : X) m) = m := by
      intro m hm
      ext y
      rw [count_build]
      split_ifs with h
      · rfl
      · have : y ∉ m := fun h' => h (Multiset.mem_toFinset.2 (Multiset.mem_of_le hm h'))
        simp [Multiset.count_eq_zero.2 this]
    simp only
    rw [key p.1 h1, key p.2 h2]
  · intro c _
    funext i
    simp only [count_build, i.2, dif_pos]
  · intro p hp
    obtain ⟨h1, h2⟩ := sub p hp
    have t1 : p.1.toFinset ⊆ s := fun x hx =>
      Multiset.mem_toFinset.2 (Multiset.mem_of_le h1 (Multiset.mem_toFinset.1 hx))
    have t2 : p.2.toFinset ⊆ s := fun x hx =>
      Multiset.mem_toFinset.2 (Multiset.mem_of_le h2 (Multiset.mem_toFinset.1 hx))
    rw [mulFn_eq G hG p.1 s t1, mulFn_eq H hH p.2 s t2, ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort s]

theorem mulFn_one : mulFn X 1 = unitFn X := by
  funext ξ
  unfold mulFn unitFn
  split_ifs with h
  · simp [h]
  · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
    refine Finset.prod_eq_zero (Multiset.mem_toFinset.2 hx) ?_
    rw [PowerSeries.coeff_one, if_neg]
    exact (Multiset.count_ne_zero.2 hx)

theorem mulFn_trunc (G G' : PowerSeries ℤ) (n : ℕ)
    (h : ∀ k ≤ n, PowerSeries.coeff k G = PowerSeries.coeff k G') (ξ : Multiset X)
    (hξ : Multiset.card ξ ≤ n) : mulFn X G ξ = mulFn X G' ξ := by
  unfold mulFn
  refine Finset.prod_congr rfl fun x _ => h _ ?_
  exact (Multiset.count_le_card x ξ).trans hξ

theorem one_eq : one X = mulFn X (PowerSeries.mk fun _ => 1) := by
  funext ξ
  simp [one, mulFn]

theorem delta_eq : delta X = mulFn X (1 - PowerSeries.X) := by
  funext ξ
  unfold delta mulFn
  have hc : ∀ x ∈ ξ.toFinset, PowerSeries.coeff (Multiset.count x ξ) (1 - PowerSeries.X : PowerSeries ℤ)
      = if Multiset.count x ξ = 1 then -1 else 0 := by
    intro x hx
    have hpos : Multiset.count x ξ ≠ 0 := Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hx)
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, if_neg hpos]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl hc]
  split_ifs with hnd
  · have h1 : ∀ x ∈ ξ.toFinset, (if Multiset.count x ξ = 1 then (-1 : ℤ) else 0) = -1 := by
      intro x hx
      rw [if_pos (Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.1 hx))]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Multiset.toFinset_card_of_nodup hnd]
  · rw [Multiset.nodup_iff_count_le_one] at hnd
    simp only [not_forall, not_le] at hnd
    obtain ⟨x, hx⟩ := hnd
    have hm : x ∈ ξ.toFinset := Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by omega))
    refine (Finset.prod_eq_zero hm ?_).symm
    rw [if_neg (by omega)]

end OMA.S_arxiv_2610_31826_c2.Proof

open OMA.S_arxiv_2610_31826_c2.Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826_c2.main :=
  ⟨parent_main, fun _ _ G H hG hH => funext (conv_mulFn G H hG hH), fun _ _ => mulFn_one,
    fun _ _ G G' n h ξ hξ => mulFn_trunc G G' n h ξ hξ, fun _ _ => one_eq, fun _ _ => delta_eq⟩
