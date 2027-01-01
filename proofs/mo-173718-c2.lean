import OMAStatements.S_mo_173718_c2
import Mathlib

namespace W173718
open Polynomial OMA.S_mo_173718_c2

lemma esymm_cons {R : Type} [CommRing R] (a : R) (s : Multiset R) :
    (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.powersetCard_one,
    Multiset.map_map, Multiset.map_map]
  congr 1
  have h := Multiset.sum_map_mul_left (s := s) (a := a) (f := fun x => x)
  rw [Multiset.map_id'] at h
  rw [← h]
  simp [Function.comp_def]

lemma esymm_nil {R : Type} [CommRing R] : (0 : Multiset R).esymm 2 = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_zero_right]; simp

lemma newton {R : Type} [CommRing R] (s : Multiset R) :
    2 * s.esymm 2 + (s.map (fun x => x ^ 2)).sum = s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_nil]
  | cons a s ih =>
    rw [esymm_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    linear_combination ih

lemma cast_e {K : Type} [Field K] (s : Multiset ℤ) :
    (s.map (fun a : ℤ => (a : K))).esymm 2 = ((s.esymm 2 : ℤ) : K) := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm_nil]
  | cons a s ih =>
    rw [esymm_cons, Multiset.map_cons, esymm_cons, ih]
    push_cast
    congr 2

lemma sq_mod (s : Multiset ℤ) :
    ∃ t : ℤ, (s.map (fun x => x ^ 2)).sum = (s.countP (fun a => Odd a) : ℕ) + 4 * t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨t, ht⟩ := ih
    rw [Multiset.map_cons, Multiset.sum_cons, ht]
    by_cases ha : Odd a
    · obtain ⟨b, hb⟩ := id ha
      rw [Multiset.countP_cons_of_pos _ ha]
      refine ⟨b ^ 2 + b + t, ?_⟩
      rw [hb]; push_cast; ring
    · obtain ⟨b, hb⟩ := Int.not_odd_iff_even.1 ha
      rw [Multiset.countP_cons_of_neg _ ha]
      refine ⟨b ^ 2 + t, ?_⟩
      rw [hb]; ring

lemma RT_eq {K : Type} [Field K] (N D : K[X]) (hm : D.Monic) (hs : D.Splits)
    (hN : N.natDegree ≤ D.natDegree) (h0 : ∀ x ∈ D.roots, D.derivative.eval x ≠ 0) :
    RT N D = C (resultant D D.derivative D.natDegree D.natDegree) *
      ((residues N D).map (fun r => X - C r)).prod := by
  have hd : D.derivative.natDegree ≤ D.natDegree :=
    (natDegree_derivative_le D).trans (Nat.sub_le _ _)
  rw [resultant_eq_prod_eval _ _ _ hd hs, hm.leadingCoeff, one_pow, one_mul]
  have h1 : (D.map (C : K →+* K[X])).natDegree = D.natDegree :=
    natDegree_map_eq_of_injective C_injective D
  have h2 : (C X * D.derivative.map (C : K →+* K[X]) - N.map C).natDegree ≤ D.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_map_le.trans hN))
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hd)
  unfold RT
  have h3 := resultant_eq_prod_eval (D.map (C : K →+* K[X])) _ _ h2 (hs.map _)
  rw [h1] at h3
  rw [h3, (hm.map _).leadingCoeff, one_pow, one_mul, hs.roots_map_of_injective C_injective,
    Multiset.map_map, residues, Multiset.map_map, map_multiset_prod, Multiset.map_map,
    ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl (fun x hx => ?_)
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_map, eval₂_hom]
  rw [mul_sub, ← C_mul, mul_div_cancel₀ _ (h0 x hx), mul_comm]

end W173718

open W173718 Polynomial OMA.S_mo_173718_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_173718_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ N D hm hs hsep hN
    have h0 : ∀ x ∈ D.roots, D.derivative.eval x ≠ 0 := by
      intro x hx
      have := hsep.eval₂_derivative_ne_zero (RingHom.id K) (x := x) (by
        simpa [eval₂_id] using (mem_roots'.1 hx).2)
      simpa [eval₂_id] using this
    have hd : D.derivative.natDegree ≤ D.natDegree :=
      (natDegree_derivative_le D).trans (Nat.sub_le _ _)
    have hne : resultant D D.derivative D.natDegree D.natDegree ≠ 0 := by
      rw [resultant_eq_prod_eval _ _ _ hd hs, hm.leadingCoeff, one_pow, one_mul]
      refine Multiset.prod_ne_zero (fun h => ?_)
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h
      exact h0 x hx hx0
    refine ⟨hne, fun k hk => ?_⟩
    have hc : Multiset.card (residues N D) = D.natDegree := by
      rw [residues, Multiset.card_map]; exact (splits_iff_card_roots.1 hs)
    rw [RT_eq N D hm hs hN h0, coeff_C_mul, ← hc,
      Multiset.prod_X_sub_C_coeff _ (Nat.sub_le _ _), hc, Nat.sub_sub_self hk, eq_div_iff hne]
    have : ((-1 : K) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-(residues N D).esymm k *
      resultant D D.derivative D.natDegree D.natDegree) * this
  · intro R _ r hr
    have := newton r
    rw [hr] at this
    linear_combination this
  · intro K _ _ n hn
    have h1 := newton n
    obtain ⟨t, ht⟩ := sq_mod n
    rw [hn, ht] at h1
    generalize n.countP (fun a => Odd a) = c at *
    have he : Even c := by rw [Nat.even_iff]; omega
    refine ⟨he, ?_⟩
    obtain ⟨d, rfl⟩ := he
    have h2 : n.esymm 2 = (d : ℤ) + 2 * (-(d : ℤ) - t) := by push_cast at h1; linarith
    rw [cast_e, h2, show (d + d) / 2 = d by omega]
    have h3 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    push_cast
    rw [h3]; ring
