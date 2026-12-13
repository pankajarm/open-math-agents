import OMAStatements.S_mo_280674
import Mathlib

namespace OMA.W2671
open OMA.S_mo_280674

theorem sa_key {p : ℕ} (a b : Fin (p + 3)) (i k : Fin (p + 2))
    (h1 : a.val ≤ i.val) (h2 : b.val = i.val + 1) (h3 : k.val = a.val) :
    a.succAbove ∘ i.succAbove = b.succAbove ∘ k.succAbove := by
  funext t
  simp only [Function.comp, Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega

theorem d2 {M I V : Type*} [AddCommGroup V] (p : ℕ)
    (c : (Fin (p + 1) → I) → M → V) (σ : Fin (p + 3) → I) (x : M) :
    cechDiff (cechDiff c) σ x = 0 := by
  simp only [cechDiff, Finset.smul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution
    (fun a _ => if h : a.1.val ≤ a.2.val then (a.2.succ, ⟨a.1.val, by omega⟩)
      else (⟨a.2.val, by omega⟩, ⟨a.1.val - 1, by omega⟩)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ -
    by_cases h : j.val ≤ i.val
    · simp only [h, dite_true]
      rw [Function.comp_assoc, Function.comp_assoc,
        sa_key j i.succ i ⟨j.val, by omega⟩ h (by simp) rfl]
      simp only [Fin.val_succ, pow_succ]
      simp [smul_smul, mul_comm]
    · simp only [h, dite_false]
      rw [Function.comp_assoc, Function.comp_assoc,
        sa_key ⟨i.val, by omega⟩ j ⟨j.val - 1, by omega⟩ i (by simp; omega) (by simp; omega) rfl]
      have hj : j.val = (j.val - 1) + 1 := by omega
      rw [hj]
      simp only [pow_succ, Nat.add_sub_cancel]
      simp [smul_smul, mul_comm]
  · rintro ⟨j, i⟩ - -
    by_cases h : j.val ≤ i.val
    · simp only [h, dite_true, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ]
      omega
    · simp only [h, dite_false, ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
  · intro a _
    exact Finset.mem_univ _
  · rintro ⟨j, i⟩ -
    by_cases h : j.val ≤ i.val
    · dsimp only
      rw [dif_pos h]
      dsimp only
      rw [dif_neg (by simp only [Fin.val_succ]; omega)]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [Fin.val_succ] <;> omega
    · dsimp only
      rw [dif_neg h]
      dsimp only
      rw [dif_pos (by omega)]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [Fin.val_succ] <;> omega

theorem pou_sum {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (ρ : M → (I →₀ R)) (hρ : IsPartitionOfUnity U ρ) (x : M)
    (w : I → V) (v : V) (hw : ∀ α, x ∈ U α → w α = v) :
    (ρ x).sum (fun α r => r • w α) = v := by
  have h1 : (ρ x).sum (fun α r => r • w α) = (ρ x).sum (fun α r => r • v) := by
    apply Finset.sum_congr rfl
    intro α hα
    simp only
    rw [hw α (hρ.1 x α (Finsupp.mem_support_iff.mp hα))]
  rw [h1]
  have h2 := hρ.2 x
  simp only [Finsupp.sum] at h2 ⊢
  rw [← Finset.sum_smul, h2, one_smul]

theorem cocycle0 {M I V : Type*} [AddCommGroup V] (U : I → Set M)
    (c : (Fin 1 → I) → M → V)
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i j : I) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
    c (fun _ => j) x = c (fun _ => i) x := by
  have h := hc ![i, j] x (by
    simp only [CechOverlap, Set.mem_iInter]
    intro k
    fin_cases k <;> simpa)
  replace h : (∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) • c (![i, j] ∘ k.succAbove) x) = 0 := h
  rw [Fin.sum_univ_two] at h
  have e1 : (![i, j] ∘ (0 : Fin 2).succAbove) = fun _ => j := by
    funext k; fin_cases k; rfl
  have e2 : (![i, j] ∘ (1 : Fin 2).succAbove) = fun _ => i := by
    funext k; fin_cases k; rfl
  rw [e1, e2] at h
  simp at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)

theorem glue_eq {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (ρ : M → (I →₀ R)) (hρ : IsPartitionOfUnity U ρ)
    (c : (Fin 1 → I) → M → V)
    (hc : ∀ (σ : Fin 2 → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0)
    (i : I) (x : M) (hi : x ∈ U i) : cechGlue ρ c x = c (fun _ => i) x :=
  pou_sum U ρ hρ x (fun α => c (fun _ => α) x) _
    (fun α hα => cocycle0 U c hc i α x hi hα)

theorem cons_sa {I : Type*} {p : ℕ} (α : I) (σ : Fin (p + 2) → I) (j : Fin (p + 2)) :
    (Fin.cons α σ : Fin (p + 3) → I) ∘ j.succ.succAbove = Fin.cons α (σ ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

theorem cons_sa0 {I : Type*} {p : ℕ} (α : I) (σ : Fin (p + 2) → I) :
    (Fin.cons α σ : Fin (p + 3) → I) ∘ (0 : Fin (p + 3)).succAbove = σ := by
  funext k
  simp

theorem swap_succ {n : ℕ} (a b k : Fin n) :
    Equiv.swap a.succ b.succ k.succ = (Equiv.swap a b k).succ := by
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h2 <;> simp_all

theorem cons_swap {I : Type*} {p : ℕ} (α : I) (σ : Fin (p + 1) → I) (i : Fin p) :
    (Fin.cons α (σ ∘ Equiv.swap i.castSucc i.succ) : Fin (p + 2) → I)
      = (Fin.cons α σ : Fin (p + 2) → I) ∘ Equiv.swap i.succ.castSucc i.succ.succ := by
  have e : i.succ.castSucc = i.castSucc.succ := rfl
  rw [e]
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · have : Equiv.swap i.castSucc.succ i.succ.succ (0 : Fin (p + 2)) = 0 := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact (Fin.succ_ne_zero _).symm
      · exact (Fin.succ_ne_zero _).symm
    simp only [Function.comp, this, Fin.cons_zero]
  · simp only [Function.comp, swap_succ, Fin.cons_succ]

theorem part2 {M I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : I → Set M) (ρ : M → (I →₀ R)) (hρ : IsPartitionOfUnity U ρ) (p : ℕ)
    (c : (Fin (p + 2) → I) → M → V) :
    (IsAlternatingCochain c → IsAlternatingCochain (cechHomotopy ρ c)) ∧
        ((∀ (σ : Fin (p + 3) → I) (x : M), x ∈ CechOverlap U σ → cechDiff c σ x = 0) →
          ∀ (σ : Fin (p + 2) → I) (x : M), x ∈ CechOverlap U σ →
            cechDiff (cechHomotopy ρ c) σ x = c σ x) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro σ i j hij hσ x
      simp only [cechHomotopy]
      apply Finset.sum_eq_zero
      intro α _
      simp only
      rw [h1 (Fin.cons α σ) i.succ j.succ (by simpa using hij) (by simpa using hσ) x, smul_zero]
    · intro σ i x
      simp only [cechHomotopy, Finsupp.sum]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro α _
      rw [cons_swap, h2 (Fin.cons α σ) i.succ x, smul_neg]
  · intro hc σ x hx
    simp only [cechDiff, cechHomotopy, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    have key : ∀ α, x ∈ U α →
        ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x = c σ x := by
      intro α hα
      have h := hc (Fin.cons α σ) x (by
        simp only [CechOverlap, Set.mem_iInter] at hx ⊢
        intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hα
        · simpa using hx k)
      simp only [cechDiff] at h
      rw [Fin.sum_univ_succ] at h
      simp only [cons_sa, cons_sa0, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, one_smul] at h
      simp only [mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at h
      exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h)).symm
    have h3 := pou_sum U ρ hρ x
      (fun α => ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • c (Fin.cons α (σ ∘ j.succAbove)) x)
      (c σ x) key
    simp only [Finsupp.sum, Finset.smul_sum] at h3
    rw [← h3]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]

theorem part3 {M I : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    (U : I → Set M) (P : Set M → Prop) (h : IsGoodCover U P) :
    ∃ J : Set I, J.Countable ∧ IsGoodCover (fun j : J => U j.1) P := by
  obtain ⟨⟨hopen, hcov⟩, hgood⟩ := h
  obtain ⟨J, hJc, hJ⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
  refine ⟨J, hJc, ⟨fun j => hopen j.1, ?_⟩, ?_⟩
  · rw [← hcov, ← hJ]
    ext y
    simp
  · intro s hs hne
    have e : (⋂ i ∈ s, U i.1) = ⋂ i ∈ s.map (Function.Embedding.subtype _), U i := by
      ext y
      simp
    rw [e] at hne ⊢
    exact hgood _ (by simpa using hs) hne

end OMA.W2671

open OMA.S_mo_280674 OMA.W2671 in
theorem OMA.solution : type_of% @OMA.S_mo_280674.main := by
  refine ⟨fun M I V _ p c σ x => d2 p c σ x, ?_, fun M I _ _ U P h => part3 U P h, ?_⟩
  · intro M I R V _ _ _ U ρ hρ
    refine ⟨?_, ?_, fun p c => part2 U ρ hρ p c⟩
    · intro f σ x
      simp [cechDiff, cechAug, Fin.sum_univ_two]
    · intro c hc
      refine ⟨fun i x hi => glue_eq U ρ hρ c hc i x hi, ?_⟩
      intro g hg
      funext x
      exact (pou_sum U ρ hρ x (fun α => c (fun _ => α) x) (g x)
        (fun α hα => (hg α x hα).symm)).symm
  · intro M I R V _ _ _ U J ρ ρJ hρ hρJ c hc
    funext x
    exact pou_sum (fun j : J => U j.1) ρJ hρJ x (fun α => c (fun _ => α.1) x) _
      (fun α hα => (glue_eq U ρ hρ c hc α.1 x hα).symm)
