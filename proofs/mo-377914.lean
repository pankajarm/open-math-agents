import OMAStatements.S_mo_377914
import Mathlib

namespace OMA_H_S
open OMA.S_mo_377914

def E {n : ℕ} (i : Fin (n+1)) (l : List (Fin (n+1))) : List (Fin (n+1) × Bool) :=
  l.flatMap (fun j => [(j,true),(i,false)])

lemma mk_cons {n : ℕ} (i j : Fin (n+1)) (l) :
    FreeGroup.mk (E i (j :: l)) = FreeGroup.of j * (FreeGroup.of i)⁻¹ * FreeGroup.mk (E i l) := rfl

lemma mk_app {n : ℕ} (i : Fin (n+1)) (l m) :
    FreeGroup.mk (E i (l ++ m)) = FreeGroup.mk (E i l) * FreeGroup.mk (E i m) := by
  simp [E, FreeGroup.mul_mk]

lemma red {n : ℕ} (i : Fin (n+1)) (l : List (Fin (n+1))) (t) (hl : ∀ j ∈ l, j ≠ i)
    (ht : FreeGroup.reduce t = t) (hh : ∀ x ∈ t.head?, x ≠ (i,true)) :
    FreeGroup.reduce (E i l ++ t) = E i l ++ t := by
  induction l with
  | nil => simpa [E] using ht
  | cons j l ih =>
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hj : j ≠ i := hl j (by simp)
    have e : E i (j :: l) ++ t = (j,true) :: (i,false) :: (E i l ++ t) := by simp [E]
    have h1 : FreeGroup.reduce ((i,false) :: (E i l ++ t)) = (i,false) :: (E i l ++ t) := by
      rw [FreeGroup.reduce.cons, ih']
      have key : ∀ x ∈ (E i l ++ t).head?, x ≠ (i,true) := by
        cases l with
        | nil => simpa [E] using hh
        | cons a l =>
          have : a ≠ i := hl a (by simp)
          simp [E, this]
      revert key
      cases (E i l ++ t) with
      | nil => simp
      | cons x xs =>
        intro key
        have := key x (by simp)
        obtain ⟨a, b⟩ := x
        cases b
        · simp
        · have : i ≠ a := by
            intro h; subst h; exact this rfl
          simp [this]
    rw [e, FreeGroup.reduce.cons, h1]
    simp [hj]

lemma rep {n : ℕ} (i : Fin (n+1)) (w : F n) (hw : w ∈ chart n i) :
    ∃ l : List (Fin (n+1)), (∀ j ∈ l, j ≠ i) ∧ w = FreeGroup.mk (E i l) := by
  unfold chart at hw
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨[j], by simpa using hj, rfl⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    refine ⟨l ++ m, ?_, (mk_app i l m).symm⟩
    intro j hj
    rcases List.mem_append.1 hj with h | h
    exacts [hl j h, hm j h]

lemma gen {n : ℕ} (i j : Fin (n+1)) (h : j ≠ i) : FreeGroup.of j * (FreeGroup.of i)⁻¹ ∈ chart n i :=
  Submonoid.subset_closure ⟨j, h, rfl⟩

lemma word {n : ℕ} (i : Fin (n+1)) (w : F n) (hw : w ∈ chart n i) (L) (e : w = FreeGroup.mk L)
    (hL : FreeGroup.reduce L = L) : ∃ m, L = E i m := by
  obtain ⟨m, hm, h⟩ := rep i w hw
  refine ⟨m, ?_⟩
  have h2 := congrArg FreeGroup.toWord (e.symm.trans h)
  have h3 := red i m [] hm rfl (by simp)
  rw [List.append_nil] at h3
  rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hL, h3] at h2

lemma bad {n : ℕ} (i k x : Fin (n+1)) (h : i ≠ k) (m l t) (e : E k (x :: l) ++ t = E i m) : False := by
  cases m with
  | nil => simp [E] at e
  | cons a m =>
    simp [E] at e
    exact h e.2.1.symm

end OMA_H_S

open OMA.S_mo_377914 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_377914.main := by
  intro k _ n hn
  have h01 : (0 : Fin (n+1)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  have key : ∀ (S : Fin (n+1) → Set (F n)) (T : Set (F n)), (⋂ i, S i) = T →
      (⨅ i, Finsupp.supported k k (S i)) = Finsupp.supported k k T := by
    intro S T h
    rw [← h, Finsupp.supported_iInter]
  refine ⟨key _ _ ?_, key _ _ ?_, ?_, key _ _ ?_, ?_⟩
  · ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨l, hl, e⟩ := rep 1 g (h 1)
      have r := red 1 l [] hl rfl (by simp)
      rw [List.append_nil] at r
      obtain ⟨m, hm⟩ := word 0 g (h 0) _ e r
      cases l with
      | nil => exact e
      | cons x l => exact (bad 0 1 x h01 m l [] (by simpa using hm)).elim
    · rintro rfl i
      exact one_mem _
  · ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro h
      obtain ⟨l, hl, e⟩ := rep 1 _ (h 1)
      have eg : g = FreeGroup.mk (E 1 l) * FreeGroup.of 1 := by
        rw [← e]; group
      rcases List.eq_nil_or_concat l with rfl | ⟨l', j, rfl⟩
      · exact ⟨1, by rw [eg]; show _ = 1 * _; rw [one_mul]⟩
      rw [List.concat_eq_append] at hl e eg
      have hj : j ≠ 1 := hl j (by simp)
      have hl' : ∀ x ∈ l', x ≠ 1 := fun x hx => hl x (by simp [hx])
      have eg' : g = FreeGroup.mk (E 1 l') * FreeGroup.of j := by
        rw [eg, mk_app, mk_cons]
        have : FreeGroup.mk (E (1 : Fin (n+1)) []) = 1 := rfl
        rw [this]; group
      have : l' = [] := by
        cases l' with
        | nil => rfl
        | cons x l' =>
          exfalso
          by_cases hj0 : j = 0
          · have r := red 1 (x :: l') [] hl' rfl (by simp)
            rw [List.append_nil] at r
            obtain ⟨m, hm⟩ := word 0 _ (h 0) (E 1 (x :: l')) (by rw [eg', hj0]; group) r
            exact bad 0 1 x h01 m l' [] (by simpa using hm)
          · have r := red 1 (x :: l') [(j,true),(0,false)] hl'
              (by simp [FreeGroup.reduce.cons, hj0]) (by simpa using hj)
            obtain ⟨m, hm⟩ := word 0 _ (h 0) (E 1 (x :: l') ++ [(j,true),(0,false)]) (by
              rw [eg', ← FreeGroup.mul_mk, mul_assoc]; rfl) r
            exact bad 0 1 x h01 m l' _ hm
      subst this
      exact ⟨j, by rw [eg']; show _ = 1 * _; rw [one_mul]⟩
    · rintro ⟨j, rfl⟩ i
      by_cases hji : j = i
      · subst hji
        rw [mul_inv_cancel]; exact one_mem _
      · exact gen i j hji
  · rw [key _ ∅ ?_, Finsupp.supported_empty]
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨l, hl, e⟩ := rep 1 _ (h 1)
    have hl' : ∀ x ∈ (0 :: l), x ≠ (1 : Fin (n+1)) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h01, hl x hx]
    have r := red 1 (0 :: l) [] hl' rfl (by simp)
    rw [List.append_nil] at r
    obtain ⟨m, hm⟩ := word 0 _ (h 0) (E 1 (0 :: l)) (by rw [mk_cons, ← e]; group) r
    exact bad 0 1 0 h01 m l [] (by simpa using hm)
  · ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨l, hl, e⟩ := rep 1 _ (h 1)
      have eg : g = (FreeGroup.of 1)⁻¹ * FreeGroup.mk (E 1 l) * FreeGroup.of 1 := by
        rw [← e]; group
      rcases List.eq_nil_or_concat l with rfl | ⟨l', j, rfl⟩
      · rw [eg]
        have : FreeGroup.mk (E (1 : Fin (n+1)) []) = 1 := rfl
        rw [this]; group
      exfalso
      rw [List.concat_eq_append] at hl e eg
      have hj : j ≠ 1 := hl j (by simp)
      have hl' : ∀ x ∈ (0 :: l'), x ≠ (1 : Fin (n+1)) := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [h01, hl x (by simp [hx])]
      have ea : FreeGroup.of 0 * g * (FreeGroup.of 0)⁻¹
          = FreeGroup.mk (E 1 (0 :: l')) * FreeGroup.of j * (FreeGroup.of 0)⁻¹ := by
        rw [eg, mk_app, mk_cons, mk_cons]
        have : FreeGroup.mk (E (1 : Fin (n+1)) []) = 1 := rfl
        rw [this]; group
      by_cases hj0 : j = 0
      · have r := red 1 (0 :: l') [] hl' rfl (by simp)
        rw [List.append_nil] at r
        obtain ⟨m, hm⟩ := word 0 _ (h 0) (E 1 (0 :: l')) (by rw [ea, hj0]; group) r
        exact bad 0 1 0 h01 m l' [] (by simpa using hm)
      · have r := red 1 (0 :: l') [(j,true),(0,false)] hl'
          (by simp [FreeGroup.reduce.cons, hj0]) (by simpa using hj)
        obtain ⟨m, hm⟩ := word 0 _ (h 0) (E 1 (0 :: l') ++ [(j,true),(0,false)]) (by
          rw [ea, ← FreeGroup.mul_mk, mul_assoc]; rfl) r
        exact bad 0 1 0 h01 m l' _ hm
    · rintro rfl i
      rw [mul_one, mul_inv_cancel]; exact one_mem _
  · rw [LinearEquiv.finrank_eq (Finsupp.supportedEquivFinsupp _), Module.finrank_finsupp_self,
      ← Nat.card_eq_fintype_card, Nat.card_range_of_injective FreeGroup.of_injective, Nat.card_fin]
