import OMAStatements.S_mo_80285
import Mathlib

namespace W251b
open Finset

theorem cnt (L H m : ℕ) : ((Ioc L H).filter (m ∣ ·)).card = H / m - L / m := by
  rcases le_total L H with hLH | hHL
  · have hu := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLH
    have hd : Disjoint ((Ioc 0 L).filter (m ∣ ·)) ((Ioc L H).filter (m ∣ ·)) :=
      Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
    have h1 := Nat.Ioc_filter_dvd_card_eq_div H m
    have h2 := Nat.Ioc_filter_dvd_card_eq_div L m
    rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint hd, h2] at h1
    omega
  · rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty]
    have := Nat.div_le_div_right (c := m) hHL
    omega

theorem memE {p a : ℕ} {e : ℕ × ℕ} : e ∈ OMA.S_mo_80285.exclusions p a ↔
    e = (2, p ^ a - 1) ∨ e = (p, p ^ a - 1) ∨
      ∃ b, 1 < b ∧ b < a - 1 ∧ ∃ d, 0 < d ∧ d < p ^ b ∧ e = (d, d * p ^ (a - b)) := by
  simp only [OMA.S_mo_80285.exclusions, mem_insert, mem_biUnion, mem_image, mem_Ioo]
  constructor
  · rintro (h | h | ⟨b, ⟨hb1, hb2⟩, d, ⟨hd1, hd2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, hb1, hb2, d, hd1, hd2, rfl⟩)
  · rintro (h | h | ⟨b, hb1, hb2, d, hd1, hd2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, ⟨hb1, hb2⟩, d, ⟨hd1, hd2⟩, rfl⟩)

theorem cond {p a x : ℕ} (hp : p.Prime) (hx0 : 0 < x) (hxU : x ≤ p ^ a - 1) :
    (x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d) ↔
    ∀ e ∈ OMA.S_mo_80285.exclusions p a, ¬ (e.1 ∣ x ∧ x ≤ e.2) := by
  constructor
  · rintro ⟨hc, hb⟩ e he ⟨h1, h2⟩
    rcases memE.1 he with rfl | rfl | ⟨b, hb1, hb2, d, hd0, hd, rfl⟩
    · have hc2 : Nat.Coprime x 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 p) hc
      have := Nat.Coprime.eq_one_of_dvd hc2.symm h1
      omega
    · have hcp : Nat.Coprime x p := Nat.Coprime.coprime_dvd_right (dvd_mul_left p 2) hc
      have := Nat.Coprime.eq_one_of_dvd hcp.symm h1
      exact hp.one_lt.ne' this
    · have := hb b d hb1 hb2 h1 hd
      obtain ⟨q, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left q hd0] at this
      have := Nat.le_of_mul_le_mul_left h2 hd0
      omega
  · intro h
    refine ⟨?_, ?_⟩
    · have h2 : Nat.Coprime x 2 := Nat.coprime_comm.1
        ((Nat.prime_two.coprime_iff_not_dvd).2 fun h2 => h (2, p ^ a - 1) (memE.2 (Or.inl rfl)) ⟨h2, hxU⟩)
      have hpp : Nat.Coprime x p := Nat.coprime_comm.1
        ((hp.coprime_iff_not_dvd).2 fun h2 => h (p, p ^ a - 1) (memE.2 (Or.inr (Or.inl rfl))) ⟨h2, hxU⟩)
      exact Nat.Coprime.mul_right h2 hpp
    · intro b d hb1 hb2 hdx hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [zero_dvd_iff] at hdx; omega
      obtain ⟨q, rfl⟩ := hdx
      rw [Nat.mul_div_cancel_left q hd0]
      by_contra hq
      rw [not_lt] at hq
      exact h (d, d * p ^ (a - b)) (memE.2 (Or.inr (Or.inr ⟨b, hb1, hb2, d, hd0, hd, rfl⟩)))
        ⟨dvd_mul_right d q, Nat.mul_le_mul_left d hq⟩

theorem interE (L U : ℕ) (T : Finset (ℕ × ℕ)) (hne : T.Nonempty) :
    T.inf' hne (fun e => (Ioc L U).filter (fun x => e.1 ∣ x ∧ x ≤ e.2)) =
      (Ioc L (T.inf' hne (fun t => min U t.2))).filter (T.lcm Prod.fst ∣ ·) := by
  ext x
  rw [← Finset.singleton_subset_iff, Finset.le_inf'_iff,
    Finset.mem_filter, Finset.mem_Ioc, Finset.le_inf'_iff, Finset.lcm_dvd_iff]
  simp only [Finset.singleton_subset_iff, Finset.mem_filter,
    Finset.mem_Ioc, le_min_iff]
  obtain ⟨e0, he0⟩ := hne
  constructor
  · intro h
    exact ⟨⟨(h e0 he0).1.1, fun e he => ⟨(h e he).1.2, (h e he).2.2⟩⟩, fun e he => (h e he).2.1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ e he
    exact ⟨⟨h1, (h2 e he).1⟩, h3 e he, (h2 e he).2⟩

end W251b

open Finset in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  intro p a hp L U E
  have hL : 1 ≤ L := Nat.one_le_pow _ _ hp.pos
  have hF : ((Ioc L U).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d) =
      Ioc L U \ E.biUnion (fun e => (Ioc L U).filter (fun x => e.1 ∣ x ∧ x ≤ e.2)) := by
    ext x
    rw [mem_filter, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨hx, hP⟩
      refine ⟨hx, fun ⟨e, he, hxe⟩ => ?_⟩
      rw [mem_filter] at hxe
      exact (W251b.cond hp (by rw [mem_Ioc] at hx; omega) (mem_Ioc.1 hx).2).1 hP e he hxe.2
    · rintro ⟨hx, hP⟩
      refine ⟨hx, (W251b.cond hp (by rw [mem_Ioc] at hx; omega) (mem_Ioc.1 hx).2).2 ?_⟩
      intro e he hxe
      exact hP ⟨e, he, mem_filter.2 ⟨hx, hxe⟩⟩
  have hsub : E.biUnion (fun e => (Ioc L U).filter (fun x => e.1 ∣ x ∧ x ≤ e.2)) ⊆ Ioc L U := by
    intro x hx
    simp only [mem_biUnion, mem_filter] at hx
    obtain ⟨_, _, h, _⟩ := hx
    exact h
  rw [hF, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), Nat.card_Ioc,
    inclusion_exclusion_card_biUnion]
  congr 1
  refine Finset.sum_congr rfl (fun T _ => ?_)
  congr 2
  rw [W251b.interE, W251b.cnt]
