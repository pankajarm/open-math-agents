import OMAStatements.S_mo_374364
import Mathlib

namespace OMA_H_S
open OMA.S_mo_374364 Finset

lemma supp {n : ℕ} (p : Fin n × Fin n) (h : p.1 < p.2) (v : Fin n → ℝ)
    (hv : v ∈ ({fun i => (if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (-1 : ℝ) else 0) + (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (-1 : ℝ) else 0) - (if i = p.2 then 1 else 0)} : Finset (Fin n → ℝ))) :
    ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      v = fun i => (if i = p.1 then (a:ℝ) else 0) + (if i = p.2 then (b:ℝ) else 0) := by
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
  · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
    funext i; push_cast; split_ifs <;> ring
  · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp⟩
  · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, ?_⟩
    funext i; push_cast; split_ifs <;> ring

lemma nz {n : ℕ} (p : Fin n × Fin n) (h : p.1 < p.2) (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (i : Fin n) :
    ((if i = p.1 then (a:ℝ) else 0) + (if i = p.2 then (b:ℝ) else 0)) ≠ 0 ↔ i = p.1 ∨ i = p.2 := by
  have hne : p.1 ≠ p.2 := ne_of_lt h
  by_cases h1 : i = p.1
  · subst h1
    rcases ha with rfl | rfl <;> simp [hne]
  · by_cases h2 : i = p.2
    · subst h2
      rcases hb with rfl | rfl <;> simp [h1]
    · simp [h1, h2]

lemma pairs (n : ℕ) : 2 * ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card = n * (n-1) := by
  have h1 : ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card
      = ((univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)).card := by
    apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp
  have h2 : ((univ : Finset (Fin n)).offDiag) =
      (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪ (univ.filter (fun p => p.2 < p.1)) := by
    ext p; simp [mem_offDiag]
  have h3 := congrArg Finset.card h2
  rw [card_union_of_disjoint, offDiag_card, ← h1] at h3
  · simp at h3
    rw [Nat.mul_sub_one]; omega
  · rw [disjoint_filter]; intro p _ hp; exact not_lt_of_gt hp

lemma roots_norm (n : ℕ) : ∀ v ∈ dRoots n, dotProduct v v = 2 := by
  intro v hv
  simp only [dRoots, mem_biUnion, mem_filter, mem_univ, true_and] at hv
  obtain ⟨p, hp, hv⟩ := hv
  obtain ⟨a, b, ha, hb, rfl⟩ := supp p hp v hv
  have hne : p.1 ≠ p.2 := ne_of_lt hp
  have : ∀ i, ((if i = p.1 then (a:ℝ) else 0) + (if i = p.2 then (b:ℝ) else 0)) *
      ((if i = p.1 then (a:ℝ) else 0) + (if i = p.2 then (b:ℝ) else 0))
      = (if i = p.1 then (a:ℝ)*a else 0) + (if i = p.2 then (b:ℝ)*b else 0) := by
    intro i
    by_cases h1 : i = p.1
    · subst h1; simp [hne]
    · simp only [if_neg h1, zero_add]
      split_ifs <;> simp
  simp only [dotProduct, this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma roots_card (n : ℕ) : (dRoots n).card = 2 * n * (n - 1) := by
  unfold dRoots
  rw [card_biUnion]
  · rw [sum_congr rfl (g := fun _ => 4)]
    · rw [sum_const, smul_eq_mul]
      have := pairs n
      rw [mul_assoc, ← this]; omega
    · intro p hp
      have hp : p.1 < p.2 := (mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := ne_of_lt hp
      have key : ∀ f g : Fin n → ℝ, (f p.1 ≠ g p.1 ∨ f p.2 ≠ g p.2) → f ≠ g := by
        rintro f g h rfl; simp at h
      have ne : ∀ f g : Fin n → ℝ, (f p.1 = 1 ∨ f p.1 = -1) → (f p.2 = 1 ∨ f p.2 = -1) → (g p.1 = -f p.1 ∨ g p.2 = -f p.2) → f ≠ g := by
        rintro f g h1 h2 h rfl
        rcases h with h | h
        · rcases h1 with h1 | h1 <;> rw [h1] at h <;> norm_num at h
        · rcases h2 with h2 | h2 <;> rw [h2] at h <;> norm_num at h
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      all_goals simp only [mem_insert, mem_singleton, not_or]
      all_goals repeat' apply And.intro
      all_goals apply ne
      all_goals simp [hne, hne.symm]
  · intro p hp q hq hpq
    have hp : p.1 < p.2 := (mem_filter.mp hp).2
    have hq : q.1 < q.2 := (mem_filter.mp hq).2
    rw [Function.onFun, disjoint_left]
    intro v hv hw
    obtain ⟨a, b, ha, hb, e1⟩ := supp p hp v hv
    obtain ⟨c, d, hc, hd, e2⟩ := supp q hq v hw
    have H : ∀ i, (i = p.1 ∨ i = p.2) ↔ (i = q.1 ∨ i = q.2) := by
      intro i
      rw [← nz p hp a b ha hb, ← nz q hq c d hc hd, ← congrFun e1 i, ← congrFun e2 i]
    apply hpq
    have A := (H p.1).1 (Or.inl rfl)
    have B := (H p.2).1 (Or.inr rfl)
    have C := (H q.1).2 (Or.inl rfl)
    have D := (H q.2).2 (Or.inr rfl)
    apply Prod.ext <;> omega

lemma mem_roots (k : ℕ) : ∀ v ∈ dRoots (4 * k), v ∈ gammaLat k := by
  intro v hv
  simp only [dRoots, mem_biUnion, mem_filter, mem_univ, true_and] at hv
  obtain ⟨p, hp, hv⟩ := hv
  obtain ⟨a, b, ha, hb, rfl⟩ := supp p hp v hv
  refine ⟨Or.inl fun i => ⟨(if i = p.1 then a else 0) + (if i = p.2 then b else 0), by push_cast; rfl⟩, ?_⟩
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

lemma closure (k : ℕ) : (0 : Fin (4 * k) → ℝ) ∈ gammaLat k ∧ (∀ u ∈ gammaLat k, ∀ v ∈ gammaLat k, u + v ∈ gammaLat k) ∧ (∀ v ∈ gammaLat k, -v ∈ gammaLat k) ∧ (∀ u ∈ gammaLat k, ∀ v ∈ gammaLat k, ∃ z : ℤ, dotProduct u v = z) := by
  refine ⟨⟨Or.inl fun _ => ⟨0, by simp⟩, ⟨0, by simp⟩⟩, ?_, ?_, ?_⟩
  · rintro u ⟨hu, m, hm⟩ v ⟨hv, l, hl⟩
    refine ⟨?_, m + l, by simp [sum_add_distrib, hm, hl]; ring⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> choose a ha using hu <;> choose b hb using hv
    · exact Or.inl fun i => ⟨a i + b i, by simp [ha, hb]⟩
    · exact Or.inr fun i => ⟨a i + b i, by simp [ha, hb]; ring⟩
    · exact Or.inr fun i => ⟨a i + b i, by simp [ha, hb]; ring⟩
    · exact Or.inl fun i => ⟨a i + b i + 1, by simp [ha, hb]; ring⟩
  · rintro v ⟨hv, m, hm⟩
    refine ⟨?_, -m, by simp [hm]⟩
    rcases hv with hv | hv <;> choose a ha using hv
    · exact Or.inl fun i => ⟨-a i, by simp [ha]⟩
    · exact Or.inr fun i => ⟨-a i - 1, by simp [ha]; ring⟩
  · rintro u ⟨hu, m, hm⟩ v ⟨hv, l, hl⟩
    have mix : ∀ (x y : Fin (4*k) → ℝ), (∀ i, ∃ z : ℤ, x i = z) → (∀ i, ∃ z : ℤ, y i = z + 1/2) →
        (∃ m : ℤ, ∑ i, x i = 2 * m) → ∃ z : ℤ, dotProduct x y = z := by
      intro x y hx hy ⟨m, hm⟩
      choose a ha using hx
      choose b hb using hy
      refine ⟨∑ i, a i * b i + m, ?_⟩
      have : ∀ i, x i * y i = (a i : ℝ) * b i + x i / 2 := by
        intro i; rw [ha, hb]; ring
      simp only [dotProduct, this, sum_add_distrib, ← sum_div, hm]
      push_cast; ring
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · choose a ha using hu
      choose b hb using hv
      exact ⟨∑ i, a i * b i, by simp [dotProduct, ha, hb]⟩
    · exact mix u v hu hv ⟨m, hm⟩
    · rw [dotProduct_comm]; exact mix v u hv hu ⟨l, hl⟩
    · choose a ha using hu
      choose b hb using hv
      have sa : ∑ i, (a i : ℝ) = 2*m - 2*k := by
        simp only [ha, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
        push_cast at hm; linarith
      have sb : ∑ i, (b i : ℝ) = 2*l - 2*k := by
        simp only [hb, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
        push_cast at hl; linarith
      refine ⟨∑ i, a i * b i + m + l - k, ?_⟩
      have : ∀ i, u i * v i = (a i : ℝ) * b i + (a i : ℝ) / 2 + (b i : ℝ)/2 + 1/4 := by
        intro i; rw [ha, hb]; ring
      simp only [dotProduct, this, sum_add_distrib, ← sum_div, sa, sb, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring

lemma evenness (k : ℕ) : (∀ v ∈ gammaLat k, ∃ z : ℤ, dotProduct v v = 2 * z) ↔ Even k := by
  constructor
  · intro h
    have hm : (fun _ => 1/2 : Fin (4*k) → ℝ) ∈ gammaLat k := by
      refine ⟨Or.inr fun _ => ⟨0, by simp⟩, k, ?_⟩
      simp; ring
    obtain ⟨z, hz⟩ := h _ hm
    simp [dotProduct] at hz
    have : (k:ℝ) = 2 * z := by rw [← hz]; ring
    have : (k:ℤ) = 2 * z := by exact_mod_cast this
    rw [Nat.even_iff]; omega
  · intro hk v ⟨hv, m, hm⟩
    have ev : ∀ a : ℤ, Even (a * a + a) := by
      intro a
      have := Int.even_mul_succ_self a
      rwa [mul_add, mul_one] at this
    rcases hv with hv | hv <;> choose a ha using hv
    · have h1 : Even (∑ i, (a i * a i + a i)) := even_sum _ (fun i _ => ev _)
      have h2 : ∑ i, a i = 2 * m := by
        simp only [ha] at hm; exact_mod_cast hm
      rw [sum_add_distrib, h2] at h1
      obtain ⟨c, hc⟩ := h1
      refine ⟨c - m, ?_⟩
      have : ∑ i, a i * a i = 2 * (c - m) := by omega
      simp only [dotProduct, ha]
      exact_mod_cast this
    · have h1 : Even (∑ i, (a i * a i + a i)) := even_sum _ (fun i _ => ev _)
      obtain ⟨c, hc⟩ := h1
      obtain ⟨d, hd⟩ := hk
      refine ⟨c + d, ?_⟩
      have : ∀ i, v i * v i = (((a i * a i + a i : ℤ)) : ℝ) + 1/4 := by
        intro i; rw [ha]; push_cast; ring
      unfold dotProduct
      rw [sum_congr rfl (fun i _ => this i), sum_add_distrib, ← Int.cast_sum, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hd]; push_cast; ring

lemma noiso (k : ℕ) (hk : 0 < k) (L : Set (Fin (4*k) → ℝ)) (hL : IsRootless L) :
    ¬ ∃ e : (Fin (4*k) → ℝ) ≃ (Fin (4*k) → ℝ), (∀ x, e x ∈ L ↔ x ∈ gammaLat k) ∧ (∀ x y, dotProduct (e x) (e y) = dotProduct x y) := by
  rintro ⟨e, he, hd⟩
  have hc : 0 < (dRoots (4*k)).card := by
    rw [roots_card]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hc
  have h1 : e r ∈ L := (he r).2 (mem_roots k r hr)
  exact hL _ h1 ((hd r r).trans (roots_norm _ r hr))

end OMA_H_S

open OMA.S_mo_374364 in
theorem OMA.solution : type_of% @OMA.S_mo_374364.main := by
  refine ⟨OMA_H_S.closure, fun k _ => OMA_H_S.evenness k, fun k => ?_,
    fun n => ⟨OMA_H_S.roots_norm n, OMA_H_S.roots_card n⟩, OMA_H_S.mem_roots, ?_, ?_, by norm_num⟩
  · rw [Nat.even_iff]; omega
  · intro L hL
    exact OMA_H_S.noiso 6 (by norm_num) L hL
  · intro m _
    rw [neg_one_pow_eq_one_iff_even (by norm_num), neg_one_pow_eq_one_iff_even (by norm_num),
      Nat.even_iff, Nat.even_iff]
    omega
