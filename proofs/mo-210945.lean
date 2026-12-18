import OMAStatements.S_mo_210945
import Mathlib.Tactic

open OMA.S_mo_210945

namespace OMA_mo_210945

private lemma listProd_append (l₁ l₂ : List Int) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l ih => simp [listProd, ih, mul_assoc]

private lemma listProd_replicate_one (k : Nat) :
    listProd (List.replicate k (1 : Int)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, listProd, ih]

private lemma listProd_eq_zero_of_mem {l : List Int} (h : (0 : Int) ∈ l) : listProd l = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [listProd]
    · simp [listProd, ih h]

private lemma listProd_ne_zero_of_forall {l : List Int} (h : ∀ x ∈ l, x ≠ 0) : listProd l ≠ 0 := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    simp only [listProd]
    exact mul_ne_zero (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private lemma mem_realTensorSummands {xs ys : List Int} {z : Int} :
    z ∈ realTensorSummands xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, y * y - x * x = z := by
  induction xs with
  | nil => simp [realTensorSummands]
  | cons a l ih =>
    simp only [realTensorSummands, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
      · exact ⟨a, Or.inl rfl, y, hy, rfl⟩
      · exact ⟨x, Or.inr hx, y, hy, rfl⟩
    · rintro ⟨x, rfl | hx, y, hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x, hx, y, hy, rfl⟩

private lemma mem_complexTensorSummands {xs ys : List Int} {z : Int} :
    z ∈ complexTensorSummands xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, x + y = z := by
  induction xs with
  | nil => simp [complexTensorSummands]
  | cons a l ih =>
    simp only [complexTensorSummands, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
      · exact ⟨a, Or.inl rfl, y, hy, rfl⟩
      · exact ⟨x, Or.inr hx, y, hy, rfl⟩
    · rintro ⟨x, rfl | hx, y, hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x, hx, y, hy, rfl⟩

private lemma complexSym2Summands_ne_zero_of_all_one (k : Nat) :
    ∀ z ∈ complexSym2Summands (List.replicate k (1 : Int)), z ≠ 0 := by
  induction k with
  | zero => simp [complexSym2Summands]
  | succ k ih =>
    intro z hz
    rw [List.replicate_succ, complexSym2Summands] at hz
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hz
    rcases hz with (rfl | ⟨y, ⟨_, rfl⟩, rfl⟩) | hz
    · omega
    · omega
    · exact ih z hz

end OMA_mo_210945

theorem OMA.solution : type_of% @OMA.S_mo_210945.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s; simp [w1Tensor, w1Sym2]
  · exact ⟨fun x y => y * y - x * x, fun x y => by simp [eulerRealTensor, realTensorSummands, eulerClass, listProd]⟩
  · exact ⟨fun x y => x + y, fun x y => by simp [eulerComplexTensor, complexTensorSummands, eulerClass, listProd]⟩
  · exact ⟨fun x => 2 * x, fun x => by simp [eulerComplexSym2, complexSym2Summands, eulerClass, listProd]⟩
  · intro xs hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons x l => simp [eulerRealSym2, realSym2Summands, listProd]
  · intro x₁ x₂
    simp only [eulerComplexSym2, complexSym2Summands, eulerClass, c1, listProd,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    ring
  · intro m n hm hn
    rintro ⟨f, hf⟩
    let xs₁ : List Int := 2 :: 2 :: List.replicate (m - 2) 1
    let xs₂ : List Int := 4 :: 1 :: List.replicate (m - 2) 1
    let ys : List Int := List.replicate n 2
    have hlen1 : xs₁.length = m := by simp [xs₁]; omega
    have hlen2 : xs₂.length = m := by simp [xs₂]; omega
    have hleny : ys.length = n := by simp [ys]
    have he1 : eulerClass xs₁ = 4 := by
      simp [xs₁, eulerClass, listProd, OMA_mo_210945.listProd_replicate_one]
    have he2 : eulerClass xs₂ = 4 := by
      simp [xs₂, eulerClass, listProd, OMA_mo_210945.listProd_replicate_one]
    have hrt1 : eulerRealTensor xs₁ ys = 0 := by
      apply OMA_mo_210945.listProd_eq_zero_of_mem
      rw [OMA_mo_210945.mem_realTensorSummands]
      refine ⟨2, by simp [xs₁], 2, ?_, by ring⟩
      simp [ys, List.mem_replicate]; omega
    have hrt2 : eulerRealTensor xs₂ ys ≠ 0 := by
      apply OMA_mo_210945.listProd_ne_zero_of_forall
      intro z hz
      rw [OMA_mo_210945.mem_realTensorSummands] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      simp only [xs₂, List.mem_cons, List.mem_replicate] at hx
      simp only [ys, List.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
    have heq : eulerRealTensor xs₁ ys = eulerRealTensor xs₂ ys := by
      rw [hf xs₁ ys hlen1 hleny, hf xs₂ ys hlen2 hleny, he1, he2]
    exact hrt2 (heq ▸ hrt1)
  · intro m n hm hn
    rintro ⟨f, hf⟩
    let xs₁ : List Int := List.replicate m 1
    let xs₂ : List Int := (-1) :: (-1) :: List.replicate (m - 2) 1
    let ys : List Int := List.replicate n 1
    have hlen1 : xs₁.length = m := by simp [xs₁]
    have hlen2 : xs₂.length = m := by simp [xs₂]; omega
    have hleny : ys.length = n := by simp [ys]
    have he1 : eulerClass xs₁ = 1 := OMA_mo_210945.listProd_replicate_one m
    have he2 : eulerClass xs₂ = 1 := by
      simp [xs₂, eulerClass, listProd, OMA_mo_210945.listProd_replicate_one]
    have hct2 : eulerComplexTensor xs₂ ys = 0 := by
      apply OMA_mo_210945.listProd_eq_zero_of_mem
      rw [OMA_mo_210945.mem_complexTensorSummands]
      refine ⟨-1, by simp [xs₂], 1, ?_, by ring⟩
      simp [ys, List.mem_replicate]; omega
    have hct1 : eulerComplexTensor xs₁ ys ≠ 0 := by
      apply OMA_mo_210945.listProd_ne_zero_of_forall
      intro z hz
      rw [OMA_mo_210945.mem_complexTensorSummands] at hz
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      simp only [xs₁, List.mem_replicate] at hx
      simp only [ys, List.mem_replicate] at hy
      rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; omega
    have heq : eulerComplexTensor xs₁ ys = eulerComplexTensor xs₂ ys := by
      rw [hf xs₁ ys hlen1 hleny, hf xs₂ ys hlen2 hleny, he1, he2]
    exact hct1 (heq.trans hct2)
  · intro m hm
    rintro ⟨f, hf⟩
    let xs₁ : List Int := List.replicate m 1
    let xs₂ : List Int := (-1) :: (-1) :: List.replicate (m - 2) 1
    have hlen1 : xs₁.length = m := by simp [xs₁]
    have hlen2 : xs₂.length = m := by simp [xs₂]; omega
    have he1 : eulerClass xs₁ = 1 := OMA_mo_210945.listProd_replicate_one m
    have he2 : eulerClass xs₂ = 1 := by
      simp [xs₂, eulerClass, listProd, OMA_mo_210945.listProd_replicate_one]
    have heq : eulerComplexSym2 xs₁ = eulerComplexSym2 xs₂ := by
      rw [hf xs₁ hlen1, hf xs₂ hlen2, he1, he2]
    by_cases hm2 : m = 2
    · subst hm2
      simp [xs₁, xs₂, eulerComplexSym2, complexSym2Summands, listProd] at heq
    · have hm3 : 3 ≤ m := by omega
      have hne1 : eulerComplexSym2 xs₁ ≠ 0 :=
        OMA_mo_210945.listProd_ne_zero_of_forall (OMA_mo_210945.complexSym2Summands_ne_zero_of_all_one m)
      have h0 : eulerComplexSym2 xs₂ = 0 := by
        apply OMA_mo_210945.listProd_eq_zero_of_mem
        simp only [xs₂, complexSym2Summands, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_replicate]
        left; right
        refine ⟨1, Or.inr ⟨by omega, rfl⟩, by ring⟩
      exact hne1 (heq.trans h0)
