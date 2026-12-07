import OMAStatements.S_mo_507151
import Mathlib

namespace OMA.W202R

theorem exists_col {M : ℕ} (c : ℕ → ℕ → Fin M) (S : Set ℕ) (hS : S.Infinite) (a : ℕ) :
    ∃ col : Fin M, {m | m ∈ S ∧ a < m ∧ c a m = col}.Infinite := by
  by_contra h
  push Not at h
  have hfin : (⋃ col : Fin M, {m | m ∈ S ∧ a < m ∧ c a m = col}).Finite := Set.finite_iUnion h
  apply hS
  apply (hfin.union (Set.finite_Iic a)).subset
  intro m hm
  by_cases ham : a < m
  · left; exact Set.mem_iUnion.2 ⟨c a m, hm, ham, rfl⟩
  · right; exact not_lt.1 ham

noncomputable def step {M : ℕ} (c : ℕ → ℕ → Fin M) (S : {S : Set ℕ // S.Infinite}) :
    {S : Set ℕ // S.Infinite} :=
  ⟨{m | m ∈ S.1 ∧ sInf S.1 < m ∧
      c (sInf S.1) m = Classical.choose (exists_col c S.1 S.2 (sInf S.1))},
    Classical.choose_spec (exists_col c S.1 S.2 (sInf S.1))⟩

noncomputable def sq {M : ℕ} (c : ℕ → ℕ → Fin M) : ℕ → {S : Set ℕ // S.Infinite}
  | 0 => ⟨Set.univ, Set.infinite_univ⟩
  | k + 1 => step c (sq c k)

theorem ramsey2 {M : ℕ} (c : ℕ → ℕ → Fin M) :
    ∃ I : Set ℕ, I.Infinite ∧ ∃ d : Fin M, ∀ n ∈ I, ∀ m ∈ I, n < m → c n m = d := by
  let a : ℕ → ℕ := fun k => sInf (sq c k).1
  let col : ℕ → Fin M := fun k =>
    Classical.choose (exists_col c (sq c k).1 (sq c k).2 (a k))
  have hmem : ∀ k, a k ∈ (sq c k).1 := fun k => Nat.sInf_mem (sq c k).2.nonempty
  have hsucc : ∀ k, ∀ m ∈ (sq c (k+1)).1, m ∈ (sq c k).1 ∧ a k < m ∧ c (a k) m = col k :=
    fun k m hm => hm
  have hanti : ∀ k j, k + 1 ≤ j → (sq c j).1 ⊆ (sq c (k+1)).1 := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact fun m hm => ih (hsucc j m hm).1
  have hmono : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hsucc k _ (hmem (k+1))).2.1
  have hcol : ∀ k j, k < j → c (a k) (a j) = col k := fun k j hkj =>
    (hsucc k _ (hanti k j hkj (hmem j))).2.2
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber col
  have hK : (col ⁻¹' {d}).Infinite := Set.infinite_coe_iff.1 hd
  refine ⟨a '' (col ⁻¹' {d}), hK.image hmono.injective.injOn, d, ?_⟩
  rintro _ ⟨k, hk, rfl⟩ _ ⟨j, -, rfl⟩ hlt
  rw [hcol k j (hmono.lt_iff_lt.1 hlt)]
  exact hk

end OMA.W202R

theorem OMA.solution : type_of% @OMA.S_mo_507151.main := by
  intro E _ _ _ _ ε _ x _ hx M hM k _
  obtain ⟨I, hI, d, hd⟩ := OMA.W202R.ramsey2 k
  have h1 : OMA.S_mo_507151.phase M ⟨0, by omega⟩ = 1 := by
    simp [OMA.S_mo_507151.phase]
  refine ⟨I, hI, d, fun _ => ⟨0, by omega⟩, ?_, ?_⟩
  · intro n hn m hm hnm
    rw [h1, hd n hn m hm hnm]
    simp
  · intro n _ m _ hnm
    rw [h1]
    refine ⟨by simp, ?_, ?_⟩
    · simpa using (hx n m hnm).1
    · simpa using (hx n m hnm).2
