import OMAStatements.S_arxiv_1910_10347
import Mathlib

namespace OMA_H_S
open Polynomial OMA.S_arxiv_1910_10347

variable {K : Type*} [Field K] (u : K)

lemma base_monic (R : Multiset ℤ) : (baseDenom u R).Monic := by
  unfold baseDenom
  apply monic_multiset_prod_of_monic
  intro i _
  exact monic_X_sub_C _

lemma base_deg (R : Multiset ℤ) : (baseDenom u R).natDegree = R.card := by
  have : baseDenom u R = ((R.map (fun r => u ^ r)).map (fun a => X - C a)).prod := by
    unfold baseDenom; rw [Multiset.map_map]; rfl
  rw [this, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

lemma base_roots (R : Multiset ℤ) : (baseDenom u R).roots = R.map (fun r => u ^ r) := by
  have : baseDenom u R = ((R.map (fun r => u ^ r)).map (fun a => X - C a)).prod := by
    unfold baseDenom; rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

lemma uni_monic (R : Multiset ℤ) (m p : ℕ) : (uniformDenom u R m p).Monic := by
  unfold uniformDenom
  apply monic_prod_of_monic
  intro i _
  exact base_monic u _

lemma uni_symm (R : Multiset ℤ) (m p : ℕ) : uniformDenom u R m p = uniformDenom u R p m := by
  unfold uniformDenom
  rw [min_comm, show Int.natAbs ((m:ℤ) - p) = Int.natAbs ((p:ℤ) - m) by omega]

lemma uni_deg (R : Multiset ℤ) (m p : ℕ) :
    (uniformDenom u R m p).natDegree = min m p * R.card := by
  unfold uniformDenom
  rw [natDegree_prod_of_monic _ _ (fun i _ => base_monic u _)]
  simp [base_deg]

lemma shift (hu : u ≠ 0) (R : Multiset ℤ) (c : ℤ) :
    C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp (C (u ^ (-c)) * X) =
      baseDenom u (R.map (· + c)) := by
  induction R using Multiset.induction with
  | empty => simp [baseDenom]
  | cons a R ih =>
    have h1 : baseDenom u (a ::ₘ R) = (X - C (u ^ a)) * baseDenom u R := by
      simp [baseDenom]
    have h2 : baseDenom u ((a ::ₘ R).map (· + c)) = (X - C (u ^ (a+c))) * baseDenom u (R.map (· + c)) := by
      simp [baseDenom]
    have h3 : u ^ (c * ((a ::ₘ R).card : ℤ)) = u ^ c * u ^ (c * (R.card : ℤ)) := by
      rw [← zpow_add₀ hu]; congr 1; rw [Multiset.card_cons]; push_cast; ring
    have h4 : C (u ^ c) * (X - C (u ^ a)).comp (C (u ^ (-c)) * X) = X - C (u ^ (a+c)) := by
      rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, ← C_mul,
        ← zpow_add₀ hu, ← zpow_add₀ hu, add_neg_cancel, zpow_zero, C_1, one_mul, add_comm c a]
    rw [h1, h2, h3, mul_comp, C_mul, ← ih, ← h4]
    ring

lemma one_fac (R : Multiset ℤ) (p : ℕ) (hp : 1 ≤ p) (a : ℤ) :
    uniformDenom u (R.map (· + a)) 1 p = baseDenom u (R.map (fun r => r + (a + p - 1))) := by
  unfold uniformDenom
  rw [min_eq_left hp, Finset.prod_range_one, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp only [Function.comp]
  omega

lemma low_fac (R : Multiset ℤ) (m p : ℕ) (hm : 1 ≤ m) (h : m ≤ p) (a : ℤ) :
    uniformDenom u (R.map (· + a)) (m-1) p =
      ∏ t ∈ Finset.range (m-1), baseDenom u (R.map (fun r => r + (a + (p - m + 1) + 2 * t))) := by
  unfold uniformDenom
  rw [min_eq_left (by omega : m - 1 ≤ p)]
  apply Finset.prod_congr rfl
  intro t _
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp only [Function.comp]
  omega

lemma full (R : Multiset ℤ) (m p : ℕ) (h : m ≤ p) :
    uniformDenom u R m p =
      ∏ t ∈ Finset.range m, baseDenom u (R.map (fun r => r + ((p:ℤ) - m + 2 * t))) := by
  unfold uniformDenom
  rw [min_eq_left h]
  apply Finset.prod_congr rfl
  intro t _
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  omega

lemma dorey (R : Multiset ℤ) (m p : ℕ) (hm : 1 ≤ m) (h : m ≤ p) :
    uniformDenom u R m p =
        uniformDenom u (R.map (· + 1)) (m - 1) p *
          uniformDenom u (R.map (· + (1 - (m : ℤ)))) 1 p ∧
      uniformDenom u R m p =
        uniformDenom u (R.map (· + (-1))) (m - 1) p *
          uniformDenom u (R.map (· + ((m : ℤ) - 1))) 1 p := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m-1, by omega⟩
  constructor
  · rw [full u R (n+1) p h, low_fac u R (n+1) p hm h, one_fac u R p (by omega),
      Finset.prod_range_succ']
    simp only [Nat.add_sub_cancel]
    congr 1
    · apply Finset.prod_congr rfl
      intro t _
      congr 1
      apply Multiset.map_congr rfl
      intro r _
      push_cast; ring
    · congr 1
      apply Multiset.map_congr rfl
      intro r _
      push_cast; ring
  · rw [full u R (n+1) p h, low_fac u R (n+1) p hm h, one_fac u R p (by omega),
      Finset.prod_range_succ]
    simp only [Nat.add_sub_cancel]
    congr 1
    · apply Finset.prod_congr rfl
      intro t _
      congr 1
      apply Multiset.map_congr rfl
      intro r _
      push_cast; ring
    · congr 1
      apply Multiset.map_congr rfl
      intro r _
      push_cast; ring

lemma big (R : Multiset ℤ) (m p : ℕ) (h : p < m) :
    uniformDenom u R m p = uniformDenom u (R.map (· + 1)) (m - 1) p := by
  unfold uniformDenom
  rw [min_eq_right h.le, min_eq_right (by omega : p ≤ m - 1)]
  apply Finset.prod_congr rfl
  intro t _
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp only [Function.comp]
  omega

lemma mult (hinj : Function.Injective (fun e : ℤ => u ^ e)) (n k l m p : ℕ) (e : ℤ)
    (hk : 1 ≤ k) (hk' : k ≤ n - 1) (hl : 1 ≤ l) (hl' : l ≤ n - 1) :
    (typeADenom u n k l m p).rootMultiplicity (u ^ e) = typeAPoleOrder n k l m p e := by
  classical
  have hμ : 1 ≤ typeAMu1 n k l := by unfold typeAMu1; omega
  rw [← count_roots]
  unfold typeADenom uniformDenom
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (base_monic u _).ne_zero),
    Multiset.count_bind]
  change (∑ t ∈ Finset.range (min m p), Multiset.count (u ^ e) (baseDenom u _).roots) = _
  unfold typeAPoleOrder typeABaseRoots
  simp only
  generalize typeAMu1 n k l = μ at hμ ⊢
  generalize Int.natAbs ((k : ℤ) - l) = d
  generalize Int.natAbs ((m : ℤ) - p) = D
  generalize min m p = M
  have key : ∀ t : ℕ, Multiset.count (u ^ e) (baseDenom u
      (Multiset.map (fun r => r + (D:ℤ) + 2 * (t:ℤ))
        (Multiset.map (fun s : ℕ => 2 * (s : ℤ) + (d:ℤ)) (Finset.Icc 1 μ).val))).roots
      = if (∃ s : ℕ, (1 ≤ s ∧ s ≤ μ) ∧ 2 * (s:ℤ) + d + D + 2 * t = e) then 1 else 0 := by
    intro t
    rw [base_roots, Multiset.count_map_eq_count' (fun r : ℤ => u ^ r) _ hinj,
      Multiset.map_map, Multiset.count_eq_of_nodup]
    · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc, Function.comp]
    · apply Multiset.Nodup.map _ (Finset.Icc 1 μ).nodup
      intro a b hab
      simp only [Function.comp] at hab
      omega
  simp only [Multiset.pure_def, Multiset.bind_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def] at key ⊢
  simp only [key]
  split_ifs with h hj
  · obtain ⟨j, hj'⟩ : ∃ j : ℕ, e = (d:ℤ) + D + 2 * j :=
      ⟨Int.toNat ((e - ((d:ℤ)+D))/2), by omega⟩
    have hjj : Int.toNat ((e - ((d:ℤ)+D))/2) = j := by omega
    rw [hjj] at hj ⊢
    rw [Finset.sum_boole]
    have : (Finset.range M).filter (fun t : ℕ => ∃ s : ℕ, (1 ≤ s ∧ s ≤ μ) ∧ 2 * (s:ℤ) + d + D + 2 * t = e)
        = Finset.Ico (j - μ) (min M j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨ht, s, hs, he⟩
        omega
      · intro ht
        exact ⟨by omega, j - t, by omega, by omega⟩
    rw [this, Nat.card_Ico, Nat.cast_id]
    omega
  · apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_range] at ht
    rw [if_neg]
    rintro ⟨s, hs, he⟩
    omega
  · apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    rintro ⟨s, hs, he⟩
    omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_10347.main := by
  intro K _ u hu hinj
  open OMA_H_S OMA.S_arxiv_1910_10347 in
  refine ⟨fun R m p => ⟨uni_symm u R m p, uni_monic u R m p, uni_deg u R m p⟩,
    fun R c => shift u hu R c, fun R m p h1 h2 => dorey u R m p h1 h2,
    fun R m p h => big u R m p h,
    fun n k l m p e _ hk hk' hl hl' _ _ => mult u hinj n k l m p e hk hk' hl hl', ?_, ?_⟩
  · intro n k l m p _ hk hk' hl hl'
    constructor
    · unfold typeADenom typeABaseRoots
      have h1 : typeAMu1 n (n-k) (n-l) = typeAMu1 n k l := by unfold typeAMu1; omega
      have h2 : Int.natAbs (((n-k : ℕ) : ℤ) - ((n-l : ℕ):ℤ)) = Int.natAbs ((k:ℤ) - l) := by omega
      rw [h1, h2]
    · unfold typeADenom typeABaseRoots
      have h1 : typeAMu1 n l k = typeAMu1 n k l := by unfold typeAMu1; omega
      have h2 : Int.natAbs ((l:ℤ) - k) = Int.natAbs ((k:ℤ) - l) := by omega
      rw [h1, h2, uni_symm]
  · intro n k m _ hk hk' hm h
    have h0 : (typeADenom u n k k m m).rootMultiplicity (u ^ (0:ℤ)) = 0 := by
      rw [OMA_H_S.mult u hinj n k k m m 0 hk hk' hk hk']
      unfold typeAPoleOrder
      simp only
      rw [dif_neg]
      omega
    rw [zpow_zero, Polynomial.rootMultiplicity_eq_zero_iff] at h0
    exact (OMA_H_S.uni_monic u _ m m).ne_zero (h0 h)
