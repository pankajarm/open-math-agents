import OMAStatements.S_mo_490004
import Mathlib

namespace OMA_H_O
open Cardinal

lemma inj {K : Type} (A B : Set K) (h : Cardinal.mk A ≤ Cardinal.mk B) :
    ∃ g : K → K, Set.InjOn g A ∧ Set.MapsTo g A B := by
  classical
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 h
  refine ⟨fun x => if h : x ∈ A then (e ⟨x, h⟩).1 else x, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [hx, hy, dif_pos] at hxy
    have := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · intro x hx
    simp only [hx, dif_pos]
    exact (e ⟨x, hx⟩).2

lemma le {K : Type} (A B : Set K) (g : K → K) (h : Set.InjOn g A) (m : Set.MapsTo g A B) :
    Cardinal.mk A ≤ Cardinal.mk B :=
  Cardinal.mk_le_of_injective (f := fun x : A => (⟨g x.1, m x.2⟩ : B))
    (fun x y hxy => Subtype.ext (h x.2 y.2 (congrArg Subtype.val hxy)))

lemma size {K : Type} [LinearOrder K] [WellFoundedLT K] (Y : Set K) (κ : Cardinal.{0})
    (h : ∀ b ∈ Y, Cardinal.mk (Y ∩ Set.Iio b : Set K) ≤ κ) : Cardinal.mk Y ≤ Order.succ κ := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (Order.succ κ).ord < Ordinal.type (fun x y : Y => x < y) :=
    lt_of_lt_of_le (Cardinal.ord_lt_ord.2 hc) (Cardinal.ord_le_type _)
  obtain ⟨b, hb⟩ := Ordinal.typein_surj (fun x y : Y => x < y) h1
  have h2 : Cardinal.mk {y : Y // y < b} = Order.succ κ := by
    have := congrArg Ordinal.card hb
    rw [Cardinal.card_ord] at this
    rw [← this]
    rfl
  have h3 : Cardinal.mk {y : Y // y < b} ≤ Cardinal.mk (Y ∩ Set.Iio b.1 : Set K) :=
    Cardinal.mk_le_of_injective (f := fun y => ⟨y.1.1, y.1.2, y.2⟩)
      (fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy)))
  rw [h2] at h3
  exact absurd (h3.trans (h _ b.2)) (not_le.2 (Order.lt_succ κ))

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_490004.main := by
  classical
  intro K _ _ M0 M1 μ ν hK hM1 hM0 hμ hsub hb1 hb0 hC
  have key : ∀ (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K), ∃ X : Set K,
        OMA.S_mo_490004.Closed a f X ∧
        Cardinal.mk X = Order.succ (Order.succ ν) ∧
        Cardinal.mk (X ∩ M1 : Set K) = Order.succ ν ∧
        Cardinal.mk (X ∩ M0 : Set K) = ν := by
    intro a f
    have hg : ∀ b : K, ∃ g : K → K, b ∈ M1 → Set.InjOn g (Set.Iio b) ∧ Set.MapsTo g (Set.Iio b) M0 := by
      intro b
      by_cases hb : b ∈ M1
      · obtain ⟨g, h⟩ := OMA_H_O.inj (Set.Iio b) M0 (by rw [hM0]; exact hb0 b hb)
        exact ⟨g, fun _ => h⟩
      · exact ⟨id, fun h => absurd h hb⟩
    choose g hg using hg
    choose h hh1 hh2 using fun b : K => OMA_H_O.inj (Set.Iio b) M1 (by rw [hM1]; exact hb1 b)
    let F : ℕ → Σ n : ℕ, ((Fin n → K) → K) := fun i => match i with
      | 0 => ⟨2, fun v => g (v 0) (v 1)⟩
      | 1 => ⟨2, fun v => h (v 0) (v 1)⟩
      | i+2 => ⟨a i, f i⟩
    obtain ⟨X, hX, hc, h0⟩ := hC (fun i => (F i).1) (fun i => (F i).2)
    have cg : ∀ b ∈ X, ∀ x ∈ X, g b x ∈ X := fun b hb x hx =>
      hX 0 (![b, x] : Fin 2 → K) (by
        intro j
        change Fin 2 at j
        fin_cases j
        · exact hb
        · exact hx)
    have ch : ∀ b ∈ X, ∀ x ∈ X, h b x ∈ X := fun b hb x hx =>
      hX 1 (![b, x] : Fin 2 → K) (by
        intro j
        change Fin 2 at j
        fin_cases j
        · exact hb
        · exact hx)
    refine ⟨X, fun i v hv => hX (i+2) v hv, hc, le_antisymm ?_ ?_, h0⟩
    · apply OMA_H_O.size
      intro b hb
      rw [← h0]
      exact OMA_H_O.le _ _ (g b) ((hg b hb.2).1.mono (fun x hx => hx.2))
        (fun x hx => ⟨cg b hb.1 x hx.1.1, (hg b hb.2).2 hx.2⟩)
    · by_contra hlt
      rw [not_le, Order.lt_succ_iff] at hlt
      have := OMA_H_O.size X ν (fun b hb => le_trans
        (OMA_H_O.le _ (X ∩ M1) (h b) ((hh1 b).mono (fun x hx => hx.2))
          (fun x hx => ⟨ch b hb x hx.1, hh2 b hx.2⟩)) hlt)
      rw [hc] at this
      exact absurd this (not_le.2 (Order.lt_succ _))
  refine ⟨key, ?_, ?_⟩
  · intro a f
    obtain ⟨X, h1, h2, h3, _⟩ := key a f
    exact ⟨X, h1, h2, h3⟩
  · intro a f
    have hne : Nonempty K := by
      apply Cardinal.mk_ne_zero_iff.1
      rw [hK]
      exact (lt_of_le_of_lt zero_le (Order.lt_succ _)).ne'
    obtain ⟨X, h1, h2, h3, h4⟩ := key a (fun i v =>
      if hv : ∀ j, v j ∈ M1 then (f i (fun j => ⟨v j, hv j⟩)).1 else Classical.choice hne)
    refine ⟨{x | x.1 ∈ X}, ?_, ?_, ?_⟩
    · intro i v hv
      have := h1 i (fun j => (v j).1) hv
      simpa using this
    · rw [← h3]
      exact Cardinal.mk_congr ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩,
        fun _ => rfl, fun _ => rfl⟩
    · rw [← h4]
      exact Cardinal.mk_congr ⟨fun x => ⟨x.1.1, x.2.1, x.2.2⟩,
        fun x => ⟨⟨x.1, hsub x.2.2⟩, x.2.1, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
