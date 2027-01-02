import OMAStatements.S_arxiv_2509_24252_c2
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2509_24252_c2

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252_c2.main := by
  classical
  intro n d l r hk hp hd
  have hkill (S : Finset (Fin n)) (hn : S.Nonempty) :
      kill l S ↔ S = Finset.univ ∧ (∑ i, l i) = n := by
    constructor
    · intro h
      unfold kill at h
      have hsize : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hs : S.card = n := by
        by_contra he
        let p := n - S.card
        have hpos : 0 < p := by unfold p; omega
        have hexc : ∃ i, p < l i := by
          by_contra! hsmall
          have h0 : ∑ i, (l i - p) = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hsmall i)
          change S.card ≤ ∑ i, (l i - p) at h
          have := Finset.card_pos.mpr hn
          omega
        obtain ⟨i,hi⟩ := hexc
        obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
          by_cases hi0 : i.val = 0
          · exact ⟨⟨1,by omega⟩,by intro h; have := congrArg Fin.val h; simp [hi0] at this⟩
          · exact ⟨⟨0,by omega⟩,by intro h; exact hi0 (congrArg Fin.val h.symm)⟩
        have hsum : (∑ x, (l x - p)) + p + 1 ≤ ∑ x, l x := by
          calc
            _ = ∑ x, (l x - p + (if x=i then p else 0) + (if x=j then 1 else 0)) := by
              simp [Finset.sum_add_distrib]
            _ ≤ _ := by
              refine Finset.sum_le_sum ?_
              intro x _
              have := hp x
              split_ifs with hx hy hy
              · exact (hj (hy.symm.trans hx)).elim
              · subst x; omega
              · omega
              · omega
        change S.card ≤ ∑ i, (l i - p) at h
        have hdef : p = n - S.card := rfl
        omega
      have hu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hs)
      rw [hs,Nat.sub_self] at h
      simp only [Nat.sub_zero] at h
      exact ⟨hu,le_antisymm hk h⟩
    · rintro ⟨rfl,hl⟩
      simp [kill,hl]
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := r.isLt; omega)
  have sumExp (u : ℚ × (Fin n → ℚ)) : ∑ x, expand r u x = n * u.1 := by
    simp [expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,nsmul_eq_mul]
  have coords (u v : ℚ × (Fin n → ℚ)) (hu : u.2 r = 0) (hv : v.2 r = 0)
      (c : ℚ) (he : ∀ i, expand r u i = expand r v i + c) :
      u.1 = v.1 + c ∧ u.2 = v.2 := by
    have ss := congrArg (fun f : Fin n → ℚ => ∑ i, f i) (funext he)
    rw [sumExp,Finset.sum_add_distrib,sumExp,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← mul_add] at ss
    have hmain := mul_left_cancel₀ hn ss
    refine ⟨hmain,?_⟩
    funext i
    by_cases hi : i = r
    · subst i; exact hu.trans hv.symm
    · have hh := he i
      simp [expand,hi,hmain] at hh
      linarith
  refine ⟨hkill,?_,?_⟩
  · intro f
    let a := (∑ i, f i)/(n:ℚ)
    let b : Fin n → ℚ := fun i => f i - a - if i = r then f r - a else 0
    have hs : ∑ i, b i = -(f r - a) := by
      have ha : (n:ℚ)*a = ∑ i, f i := mul_div_cancel₀ _ hn
      simp [b,Finset.sum_sub_distrib,nsmul_eq_mul,ha]
    have hb : b r = 0 := by simp [b]
    have he : expand r (a,b) = f := by
      funext x
      by_cases hx : x = r
      · subst x
        simp [expand,hb,hs]
      · simp [expand,b,hx]
    refine ⟨(a,b),⟨hb,he⟩,?_⟩
    rintro u ⟨hu,hf⟩
    have hu' := coords u (a,b) hu hb 0 (fun i => by rw [hf,he,add_zero])
    exact Prod.ext (by simpa using hu'.1) hu'.2
  · intro u v hu hv
    have crit (x : Fin n) (S : Finset (Fin n)) :
        kill l S ∧ x ∈ S ↔ S = Finset.univ ∧ (∑ i, l i) = n := by
      refine ⟨fun h => (hkill S ⟨x,h.2⟩).mp h.1,?_⟩
      rintro ⟨rfl,h⟩
      exact ⟨(hkill _ ⟨x,Finset.mem_univ _⟩).mpr ⟨rfl,h⟩, Finset.mem_univ _⟩
    have flat (c : Finset (Fin n) → ℚ) (x : Fin n) :
        (∑ S : Finset (Fin n), if kill l S ∧ x ∈ S then c S else 0) =
          if (∑ i, l i) = n then c Finset.univ else 0 := by
      by_cases h : (∑ i, l i) = n <;> simp [crit,h]
    constructor
    · rintro ⟨c,hc⟩
      simp_rw [flat] at hc
      obtain ⟨ha,hb⟩ := coords u v hu hv _ hc
      refine ⟨hb,?_⟩
      by_cases h : (∑ i, l i) = n
      · exact Or.inl h
      · exact Or.inr (by simpa [h] using ha)
    · rintro ⟨hb,ha⟩
      refine ⟨fun _ => u.1-v.1,?_⟩
      intro x
      rw [flat]
      rcases ha with he | he
      · simp [expand,hb,he]; ring
      · simp [expand,hb,he]
