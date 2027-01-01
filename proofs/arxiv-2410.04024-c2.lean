import OMAStatements.S_arxiv_2410_04024_c2
import Mathlib

namespace Y4P
open OMA.S_arxiv_2410_04024_c2 Polynomial

section count
variable {K : Type} [Field K] [Fintype K]

lemma two_ne (hq : Odd (Fintype.card K)) : ringChar K ≠ 2 := by
  intro h
  have := FiniteField.even_card_iff_char_two.1 h
  rcases hq with ⟨k, hk⟩; omega

open Classical in
lemma count (hq : Odd (Fintype.card K)) (e a : K) (he : ¬ IsSquare e) :
    2 * (Finset.univ.filter fun c : K => IsSquare ((c - a) ^ 2 - e)).card = Fintype.card K - 1 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (two_ne hq)
  have e0 : e ≠ 0 := by rintro rfl; exact he (by simp)
  set S := Finset.univ.filter fun c : K => IsSquare ((c - a) ^ 2 - e) with hS
  have H : Set.MapsTo (fun t : K => a + (t + e / t) / 2) (Finset.univ.erase (0 : K) : Finset K) (S : Finset K) := by
    intro t ht
    have t0 : t ≠ 0 := by simpa using ht
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨(t - e / t) / 2, by field_simp; ring⟩
  have c := Finset.card_eq_sum_card_fiberwise H
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at c
  rw [c, Finset.sum_const_nat (m := 2), mul_comm]
  intro c hc
  obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hc).2
  have y0 : y ≠ 0 := by
    rintro rfl
    exact he ⟨c - a, by linear_combination -hy⟩
  have : ((Finset.univ.erase (0 : K)).filter fun t => a + (t + e / t) / 2 = c) = {c - a + y, c - a - y} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t0, h⟩
      have h' : t ^ 2 + e = 2 * (c - a) * t := by rw [← h]; field_simp; ring
      have : (t - (c - a + y)) * (t - (c - a - y)) = 0 := by linear_combination h' + hy
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · have hp : (c - a + y) * (c - a - y) = e := by linear_combination hy
      have n1 : c - a + y ≠ 0 := by intro h; rw [h, zero_mul] at hp; exact e0 hp.symm
      have n2 : c - a - y ≠ 0 := by intro h; rw [h, mul_zero] at hp; exact e0 hp.symm
      rintro (rfl | rfl)
      · refine ⟨n1, ?_⟩
        rw [← hp, mul_div_cancel_left₀ _ n1]; field_simp; ring
      · refine ⟨n2, ?_⟩
        rw [← hp, mul_div_cancel_right₀ _ n2]; field_simp; ring
  rw [this, Finset.card_pair]
  intro h
  exact y0 ((mul_eq_zero.1 (show (2 : K) * y = 0 by linear_combination h)).resolve_left h2)

end count

variable {K F : Type} [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F]

lemma sq_iff (hq : Odd (Fintype.card K)) (hF : Fintype.card F = Fintype.card K ^ 2) (x : F) (n : K) (hx : x ≠ 0)
    (h : x ^ Fintype.card K * x = algebraMap K F n) : IsSquare x ↔ IsSquare n := by
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact mul_ne_zero (pow_ne_zero _ hx) hx h
  rw [FiniteField.isSquare_iff (two_ne (by rw [hF]; exact hq.pow)) hx, FiniteField.isSquare_iff (two_ne hq) n0]
  obtain ⟨m, hm⟩ := hq
  have e : Fintype.card F / 2 = (Fintype.card K + 1) * (Fintype.card K / 2) := by
    rw [hF, hm, show (2 * m + 1) / 2 = m by omega]
    have : (2 * m + 1) ^ 2 = 2 * ((2 * m + 1 + 1) * m) + 1 := by ring
    omega
  rw [e, pow_mul, pow_succ, h, ← map_pow, ← map_one (algebraMap K F)]
  exact (algebraMap K F).injective.eq_iff

lemma ksq (hq : Odd (Fintype.card K)) (hF : Fintype.card F = Fintype.card K ^ 2) (k : K) :
    IsSquare (algebraMap K F k) := by
  by_cases h : k = 0
  · subst h; simp
  · refine (sq_iff hq hF _ (k ^ 2) (by simpa using h) ?_).2 (IsSquare.sq k)
    rw [← map_pow, FiniteField.pow_card, ← map_mul, sq]

lemma adj (hq : Odd (Fintype.card K)) (hF : Fintype.card F = Fintype.card K ^ 2) (x y : F) :
    (paley F).Adj x y ↔ x ≠ y ∧ IsSquare (x - y) := by
  simp only [paley, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · have := (ksq (F := F) hq hF (-1)).mul h
    simpa using this

lemma dm (hq : Odd (Fintype.card K)) (d : K) (hd : ¬ IsSquare d) : d ^ (Fintype.card K / 2) = -1 := by
  have d0 : d ≠ 0 := by rintro rfl; exact hd (by simp)
  exact (FiniteField.pow_dichotomy (two_ne hq) d0).resolve_left
    fun h => hd ((FiniteField.isSquare_iff (two_ne hq) d0).2 h)

lemma frob (hq : Odd (Fintype.card K)) (d : K) (hd : ¬ IsSquare d) (α : F) (hα : α ^ 2 = algebraMap K F d) (a b : K) :
    (algebraMap K F a + algebraMap K F b * α) ^ Fintype.card K = algebraMap K F a - algebraMap K F b * α := by
  have h1 : α ^ Fintype.card K = -α := by
    have : Fintype.card K = 2 * (Fintype.card K / 2) + 1 := by rcases hq with ⟨m, hm⟩; omega
    rw [this, pow_succ, pow_mul, hα, ← map_pow, dm hq d hd]; simp
  have := map_add (FiniteField.frobeniusAlgHom K F) (algebraMap K F a) (algebraMap K F b * α)
  simp only [FiniteField.coe_frobeniusAlgHom, mul_pow, h1, ← map_pow, FiniteField.pow_card] at this
  rw [this]; ring

lemma indep (d : K) (hd : ¬ IsSquare d) (α : F) (hα : α ^ 2 = algebraMap K F d) (a b : K)
    (h : algebraMap K F a + algebraMap K F b * α = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply hd
    refine ⟨a / b, ?_⟩
    have : a ^ 2 = b ^ 2 * d := by
      apply (algebraMap K F).injective
      simp only [map_mul, map_pow, ← hα]
      linear_combination (algebraMap K F a - algebraMap K F b * α) * h
    field_simp; linear_combination -this
  subst hb
  simpa using h

lemma coords (hF : Fintype.card F = Fintype.card K ^ 2) (d : K) (hd : ¬ IsSquare d) (α : F)
    (hα : α ^ 2 = algebraMap K F d) (x : F) : ∃ a b : K, x = algebraMap K F a + algebraMap K F b * α := by
  have inj : Function.Injective fun p : K × K => algebraMap K F p.1 + algebraMap K F p.2 * α := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have := indep d hd α hα (a - a') (b - b') (by simp only [map_sub]; linear_combination h)
    exact Prod.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [Fintype.card_prod, hF, sq]⟩
  obtain ⟨p, hp⟩ := bij.2 x
  exact ⟨p.1, p.2, hp.symm⟩

lemma adjK (hq : Odd (Fintype.card K)) (hF : Fintype.card F = Fintype.card K ^ 2) (d : K) (hd : ¬ IsSquare d) (α : F)
    (hα : α ^ 2 = algebraMap K F d) (a b c : K) (hb : b ≠ 0) :
    (paley F).Adj (algebraMap K F a + algebraMap K F b * α) (algebraMap K F c) ↔
      IsSquare ((c - a) ^ 2 - b ^ 2 * d) := by
  have e : algebraMap K F a + algebraMap K F b * α - algebraMap K F c =
      algebraMap K F (a - c) + algebraMap K F b * α := by rw [map_sub]; ring
  have n : algebraMap K F (a - c) + algebraMap K F b * α ≠ 0 := fun h => hb (indep d hd α hα _ _ h).2
  rw [adj hq hF, e, sq_iff hq hF _ ((c - a) ^ 2 - b ^ 2 * d) n]
  · refine and_iff_right ?_
    rw [← sub_ne_zero, e]; exact n
  · rw [frob hq d hd α hα]; simp only [map_sub, map_mul, map_pow, ← hα]; ring

lemma ns (d b : K) (hd : ¬ IsSquare d) (hb : b ≠ 0) : ¬ IsSquare (b ^ 2 * d) := by
  rintro ⟨r, hr⟩
  exact hd ⟨r / b, by field_simp; linear_combination hr⟩

open Classical in
lemma rigid (hq : Odd (Fintype.card K)) (d : K) (hd : ¬ IsSquare d) (α : F)
    (hα : α ^ 2 = algebraMap K F d) (a b : K) (hb : b ≠ 0)
    (h : ∀ c : K, IsSquare (c ^ 2 - d) → IsSquare ((c - a) ^ 2 - b ^ 2 * d)) : a = 0 ∧ (b = 1 ∨ b = -1) := by
  have hbd := ns d b hd hb
  have c1 := count hq d 0 hd
  have c2 := count hq (b ^ 2 * d) a hbd
  simp only [sub_zero] at c1
  have e := Finset.eq_of_subset_of_card_le
    (s := Finset.univ.filter fun c : K => IsSquare (c ^ 2 - d))
    (t := Finset.univ.filter fun c : K => IsSquare ((c - a) ^ 2 - b ^ 2 * d))
    (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact h c hc) (by omega)
  have h' : ∀ c : K, IsSquare (c ^ 2 - d) ↔ IsSquare ((c - a) ^ 2 - b ^ 2 * d) := by
    intro c
    have := Finset.ext_iff.1 e c
    simpa using this
  have n1 : ∀ c : K, c ^ 2 - d ≠ 0 := fun c hc => hd ⟨c, by linear_combination -hc⟩
  have n2 : ∀ c : K, (c - a) ^ 2 - b ^ 2 * d ≠ 0 := fun c hc => hbd ⟨c - a, by linear_combination -hc⟩
  set m := Fintype.card K / 2 with hm
  have hm2 : 2 * m + 1 = Fintype.card K := by rcases hq with ⟨k, hk⟩; omega
  have hc1 : 1 < Fintype.card K := Fintype.one_lt_card
  have pw : ∀ c : K, (c ^ 2 - d) ^ m = ((c - a) ^ 2 - b ^ 2 * d) ^ m := by
    intro c
    have i1 := FiniteField.isSquare_iff (two_ne hq) (n1 c)
    have i2 := FiniteField.isSquare_iff (two_ne hq) (n2 c)
    have j := h' c
    rw [i1, i2] at j
    rcases FiniteField.pow_dichotomy (two_ne hq) (n1 c) with k1 | k1 <;>
      rcases FiniteField.pow_dichotomy (two_ne hq) (n2 c) with k2 | k2
    · rw [k1, k2]
    · rw [k1, j.1 k1]
    · rw [j.2 k2, k2]
    · rw [k1, k2]
  have deg : ∀ u v : K, (((X - C u) ^ 2 - C v) ^ m : K[X]).degree < (Finset.univ : Finset K).card := by
    intro u v
    rw [Finset.card_univ]
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 2 * m) ?_) (by exact_mod_cast (by omega : 2 * m < Fintype.card K))
    refine natDegree_pow_le_of_le m ?_ |>.trans (by rw [mul_comm])
    compute_degree
  have pe := eq_of_degrees_lt_of_eval_finset_eq Finset.univ (deg 0 d) (deg a (b ^ 2 * d))
    (fun c _ => by simpa using pw c)
  have ev := congrArg (aeval α) pe
  simp only [map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero, hα, sub_self] at ev
  rw [zero_pow (by omega)] at ev
  have ev := pow_eq_zero_iff (by omega) |>.1 ev.symm
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (two_ne hq)
  obtain ⟨z1, z2⟩ := indep d hd α hα (d + a ^ 2 - b ^ 2 * d) (-2 * a) (by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at ev ⊢
    linear_combination ev - hα)
  have a0 : a = 0 := by simpa [h2] using z2
  refine ⟨a0, ?_⟩
  have d0 : d ≠ 0 := by rintro rfl; exact hd (by simp)
  subst a0
  have : d * ((b - 1) * (b + 1)) = 0 := by linear_combination -z1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d0) with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

lemma pm (hq : Odd (Fintype.card K)) (hF : Fintype.card F = Fintype.card K ^ 2) (d : K) (hd : ¬ IsSquare d) (α : F)
    (hα : α ^ 2 = algebraMap K F d) : (paley F).Adj α (-α) ↔ Fintype.card K % 4 = 3 := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (two_ne hq)
  have d0 : d ≠ 0 := by rintro rfl; exact hd (by simp)
  have e : α - -α = algebraMap K F 0 + algebraMap K F 2 * α := by rw [map_zero, map_ofNat]; ring
  have n : algebraMap K F 0 + algebraMap K F 2 * α ≠ 0 := fun h => h2 (indep d hd α hα _ _ h).2
  have n4 : -(2 ^ 2 * d) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ h2) d0)
  rw [adj hq hF, and_iff_right (by rw [← sub_ne_zero, e]; exact n), e, sq_iff hq hF _ (-(2 ^ 2 * d)) n,
    FiniteField.isSquare_iff (two_ne hq) n4, neg_pow, mul_pow, dm hq d hd, ← pow_mul]
  · have hh : 2 * (Fintype.card K / 2) = Fintype.card K - 1 := by rcases hq with ⟨k, hk⟩; omega
    rw [hh, FiniteField.pow_card_sub_one_eq_one _ h2]
    have n11 : (-1 : K) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two (two_ne hq)
    rcases Nat.even_or_odd (Fintype.card K / 2) with h | h
    · rw [h.neg_one_pow]; simp only [one_mul, n11, false_iff]
      rcases h with ⟨k, hk⟩; omega
    · rw [h.neg_one_pow]; simp only [one_mul, mul_neg, mul_one, neg_neg, true_iff]
      rcases h with ⟨k, hk⟩; rcases hq with ⟨j, hj⟩; omega
  · rw [frob hq d hd α hα]; simp only [map_neg, map_mul, map_pow, ← hα, map_zero]; ring

lemma maxi (G : SimpleGraph F) (C : Set F) (h1 : G.IsClique C)
    (h2 : ∀ x, x ∉ C → ∃ c ∈ C, ¬ G.Adj x c) : Maximal G.IsClique C := by
  refine ⟨h1, fun D hD hCD x hx => ?_⟩
  by_contra hxC
  obtain ⟨c, hc, h⟩ := h2 x hxC
  exact h (hD hx (hCD hc) (fun e => hxC (e ▸ hc)))

end Y4P

open OMA.S_arxiv_2410_04024_c2 Y4P Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04024_c2.main := by
  intro K F _ _ _ _ _ hq hF
  have inj := (algebraMap K F).injective
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (two_ne hq)
  obtain ⟨α, hα'⟩ := ksq (F := F) hq hF d
  have hα : α ^ 2 = algebraMap K F d := by rw [hα', sq]
  have hKK : ∀ x y : K, x ≠ y → (paley F).Adj (algebraMap K F x) (algebraMap K F y) := by
    intro x y h
    rw [adj hq hF, ← map_sub]
    exact ⟨fun e => h (inj e), ksq hq hF _⟩
  have hc1 : 1 < Fintype.card K := Fintype.one_lt_card
  have αK : ∀ c : K, α ≠ algebraMap K F c := by
    intro c h
    have := (indep d hd α hα (-c) 1 (by rw [h]; simp)).2
    exact one_ne_zero this
  have αK' : ∀ c : K, -α ≠ algebraMap K F c := by
    intro c h
    have := (indep d hd α hα c 1 (by rw [← h]; simp)).2
    exact one_ne_zero this
  have α1 : ∀ c : K, (paley F).Adj α (algebraMap K F c) ↔ IsSquare (c ^ 2 - d) := by
    intro c; simpa using adjK hq hF d hd α hα 0 1 c one_ne_zero
  have α2 : ∀ c : K, (paley F).Adj (-α) (algebraMap K F c) ↔ IsSquare (c ^ 2 - d) := by
    intro c; simpa using adjK hq hF d hd α hα 0 (-1) c (by simp)
  have α3 := pm hq hF d hd α hα
  refine ⟨⟨maxi _ _ ?_ ?_, ?_⟩, d, α, _, hd, hα, rfl, maxi _ _ ?_ ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact hKK x y (fun e => h (by rw [e]))
  · intro x hx
    obtain ⟨a, b, rfl⟩ := coords hF d hd α hα x
    have hb : b ≠ 0 := by rintro rfl; exact hx ⟨a, by simp⟩
    by_contra hall
    push Not at hall
    have c2 := count hq (b ^ 2 * d) a (ns d b hd hb)
    rw [Finset.filter_true_of_mem, Finset.card_univ] at c2
    · omega
    · intro c _
      exact (adjK hq hF d hd α hα a b c hb).1 (hall _ ⟨c, rfl⟩)
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  · rintro x (⟨c, rfl, hc⟩ | rfl | ⟨h3, rfl⟩) y (⟨c', rfl, hc'⟩ | rfl | ⟨h3', rfl⟩) hxy
    · exact hKK c c' (fun e => hxy (by rw [e]))
    · exact ((α1 c).2 hc).symm
    · exact ((α2 c).2 hc).symm
    · exact (α1 c').2 hc'
    · exact absurd rfl hxy
    · exact α3.2 h3'
    · exact (α2 c').2 hc'
    · exact (α3.2 h3).symm
    · exact absurd rfl hxy
  · intro x hx
    by_contra hall
    push Not at hall
    obtain ⟨a, b, rfl⟩ := coords hF d hd α hα x
    have hxα := hall α (Or.inr (Or.inl rfl))
    by_cases hb : b = 0
    · subst hb
      have e : algebraMap K F a + algebraMap K F 0 * α = algebraMap K F a := by simp
      rw [e] at hxα hx
      exact hx (Or.inl ⟨a, rfl, (α1 a).1 hxα.symm⟩)
    · obtain ⟨a0, hb1⟩ := rigid hq d hd α hα a b hb (fun c hc =>
        (adjK hq hF d hd α hα a b c hb).1 (hall _ (Or.inl ⟨c, rfl, hc⟩)))
      subst a0
      rcases hb1 with rfl | rfl
      · exact hx (Or.inr (Or.inl (by simp)))
      · have e : algebraMap K F 0 + algebraMap K F (-1) * α = -α := by simp
        rw [e] at hxα hx
        exact hx (Or.inr (Or.inr ⟨α3.1 hxα.symm, rfl⟩))
  · set S := Finset.univ.filter fun c : K => IsSquare (c ^ 2 - d) with hS
    have c1 := count hq d 0 hd
    simp only [sub_zero] at c1
    rw [← hS] at c1
    have hαα : α ≠ -α := by
      intro h
      have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero (two_ne hq)
      exact h2 (indep d hd α hα 0 2 (by rw [map_zero, map_ofNat]; linear_combination h)).2
    have m1 : α ∉ S.image (algebraMap K F) := by
      intro h; obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h; exact αK c hc.symm
    have m2 : -α ∉ S.image (algebraMap K F) := by
      intro h; obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h; exact αK' c hc.symm
    by_cases h3 : Fintype.card K % 4 = 3
    · have : {x | (∃ c : K, x = algebraMap K F c ∧ IsSquare (c ^ 2 - d)) ∨ x = α ∨
          (Fintype.card K % 4 = 3 ∧ x = -α)} = ((insert α (insert (-α) (S.image (algebraMap K F))) : Finset F) : Set F) := by
        ext x
        simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, hS,
          Finset.coe_filter, Finset.mem_univ, true_and, h3]
        constructor
        · rintro (⟨c, rfl, h⟩ | h | h)
          · exact Or.inr (Or.inr ⟨c, h, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | ⟨c, h, rfl⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl ⟨c, rfl, h⟩
      rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hαα, m1⟩),
        Finset.card_insert_of_notMem m2, Finset.card_image_of_injective _ inj]
      omega
    · have : {x | (∃ c : K, x = algebraMap K F c ∧ IsSquare (c ^ 2 - d)) ∨ x = α ∨
          (Fintype.card K % 4 = 3 ∧ x = -α)} = ((insert α (S.image (algebraMap K F)) : Finset F) : Set F) := by
        ext x
        simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, hS,
          Finset.coe_filter, Finset.mem_univ, true_and, h3, false_and, or_false]
        constructor
        · rintro (⟨c, rfl, h⟩ | h)
          · exact Or.inr ⟨c, h, rfl⟩
          · exact Or.inl h
        · rintro (h | ⟨c, h, rfl⟩)
          · exact Or.inr h
          · exact Or.inl ⟨c, rfl, h⟩
      rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem m1, Finset.card_image_of_injective _ inj]
      rcases hq with ⟨k, hk⟩
      omega
