import OMAStatements.S_arxiv_2008_09754_c2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2008_09754_c2

private theorem bound (d : ℕ) (hd : 7 ≤ d) (a : Fin d → ℕ)
    (ha : ∀ i, 0 < a i) (hi : Function.Injective a) :
    4 * d ≤ center a := by
  have aux : ∀ s : Finset ℕ, (∀ x ∈ s, 0 < x) →
      s.card * (s.card+1) ≤ 2 * ∑ x ∈ s, x := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hp
      by_cases hs : s.Nonempty
      · let m := s.max' hs
        have hm : m ∈ s := s.max'_mem hs
        have hsub : s ⊆ Finset.Icc 1 m := by
          intro x hx
          exact Finset.mem_Icc.mpr ⟨hp x hx, s.le_max' x hx⟩
        have hk := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hk
        have hu := ih (s.erase m) (Finset.erase_ssubset hm)
          (fun x hx => hp x (Finset.mem_of_mem_erase hx))
        have hv := Finset.card_erase_add_one hm
        have hw := Finset.sum_erase_add _ (fun x : ℕ => x) hm
        change (∑ x ∈ s.erase m, x) + m = ∑ x ∈ s, x at hw
        rw [← hv, ← hw]
        have hm' : (s.erase m).card + 1 ≤ m := by omega
        nlinarith
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  have hf : ∀ x ∈ Finset.univ.image a, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  have h := aux _ hf
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin,
      Finset.sum_image hi.injOn] at h
  unfold center
  nlinarith [Nat.mul_le_mul_left d (show 8 ≤ d+1 by omega)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09754_c2.main := by
  intro d hd
  have low : ∀ a b : Fin d → ℕ, valid a b → d+2 ≤ (colors a b).card := by
    intro a b h
    have hc' : 4*d ≤ center a := bound d hd a (fun j => (h.1 j).1) h.2.1
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ b ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
    have hn : a i + b i ∉ Finset.univ.image b := by
      intro hm
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hm
      have hle := hi j hj
      have hpos := (h.1 i).1
      omega
    have hi' : Function.Injective b := fun j k h' => h.2.2.1 j k h'
    have hc : (Finset.univ.image b).card = d := by
      rw [Finset.card_image_of_injective _ hi', Finset.card_univ, Fintype.card_fin]
    have sub : insert (a i + b i) (Finset.univ.image b) ⊆ (Finset.univ.image b ∪ Finset.univ.image (fun i => a i + b i)) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h'
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · exact Finset.mem_union_left _ h'
    have hh : center a ∉ (Finset.univ.image b ∪ Finset.univ.image (fun i => a i + b i)) := by
      intro hx
      rcases Finset.mem_union.mp hx with hb | hab
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
        have hh := (h.1 j).2.2.2
        omega
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hab
        exact (h.2.2.2.2 j).1 hj.symm
    have ht := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hn, hc] at ht
    unfold colors
    rw [Finset.card_insert_of_notMem hh]
    exact Nat.succ_le_succ ht
  refine ⟨low,?_⟩
  let a := fun i : Fin d => i.val + 1
  let b := fun i : Fin d => 2*d - i.val
  have ha : Function.Injective a := by
    intro i j h
    apply Fin.ext
    unfold a at h
    omega
  have hc := bound d hd a (fun i => Nat.succ_pos _) ha
  have hv : valid a b := by
    refine ⟨?_,ha,?_,?_,?_⟩
    · intro i
      unfold a b
      omega
    · intro i j hij
      apply Fin.ext
      unfold b at hij
      omega
    · intro i j
      unfold a b
      omega
    · intro i
      have hm : a i + b i = 2*d+1 := by unfold a b; omega
      have hn : 0 < a i := Nat.succ_pos _
      omega
  refine ⟨a,b,hv,Nat.le_antisymm ?_ (low a b hv)⟩
  have sub : colors a b ⊆ insert (center a) (insert (2*d+1) (Finset.univ.image b)) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h'
    · exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp h' with hb | hab
    · exact Finset.mem_insert_of_mem hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hab
      exact Finset.mem_insert.mpr (Or.inl (by unfold a b; omega))
  have hcard : (Finset.univ.image b).card ≤ d := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := b))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcard))))
