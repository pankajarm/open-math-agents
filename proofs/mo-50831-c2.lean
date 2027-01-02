import OMAStatements.S_mo_50831_c2
import Mathlib

/-!
Proof of mo-50831-c2.

Adapts @pankajarm's proof of the parent identity (PR 180751) for conjunct (i), then proves:
- the exact Cantor counting function |C cap {1, ..., 3^k}| = 2^k and the global bound
  |C cap {1, ..., n}|^3 <= 9 n^2,
- the general d-dimensional Behrend sphere construction in Finset.Icc 1 ((2 * m)^d) via
  no-carry base-(2 * m) encoding and the integer parallelogram identity,
- the existence of an infinite nonaveraging subset T of {1, 2, ...} strictly denser than C
  for all large n (with ratio |T cap {1..n}| / |C cap {1..n}| -> infinity), built by placing
  8-dimensional Behrend spheres inside well-separated blocks [3 * 2^(8*(r+1)) + 1, 4 * 2^(8*(r+1))],
- Behrend's sub-polynomial lower bound N / exp(32 * sqrt(log N)) on nonaveraging subsets of
  {1, ..., N} for all N >= 2.
-/

namespace OMA.S_mo_50831_c2_Proof

open OMA.S_mo_50831_c2

/-! ### Part 1: Parent greedy-equals-Cantor theorem -/

private def InD (m : ℕ) : Prop := 2 ∉ Nat.digits 3 m

private lemma inD_zero : InD 0 := by simp [InD]

private lemma inD_rec (m : ℕ) (hm : 0 < m) : InD m ↔ m % 3 ≠ 2 ∧ InD (m / 3) := by
  unfold InD
  rw [Nat.digits_def' (by norm_num) hm]
  simp only [List.mem_cons, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2⟩

private lemma inD_mod (m : ℕ) (h : InD m) : m % 3 ≠ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ((inD_rec m hm).1 h).1

private lemma inD_div (m : ℕ) (h : InD m) : InD (m / 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h
  · exact ((inD_rec m hm).1 h).2

private lemma inD_mk (x r : ℕ) (hr : r < 2) (hx : InD x) : InD (3 * x + r) := by
  rcases Nat.eq_zero_or_pos (3 * x + r) with h0 | hm
  · rw [h0]; exact inD_zero
  · rw [inD_rec _ hm]
    refine ⟨by omega, ?_⟩
    have : (3 * x + r) / 3 = x := by omega
    rw [this]; exact hx

private lemma noAP : ∀ b a m : ℕ, InD a → InD m → InD b → a + m = 2 * b → a = m := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a m ha hm hb he
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · omega
    have h1 := inD_mod a ha
    have h2 := inD_mod m hm
    have h3 := inD_mod b hb
    have hr : a % 3 = m % 3 ∧ a / 3 + m / 3 = 2 * (b / 3) := by omega
    have := ih (b / 3) (by omega) (a / 3) (m / 3) (inD_div a ha) (inD_div m hm) (inD_div b hb)
      hr.2
    omega

private lemma mkAP : ∀ m : ℕ, ∃ a b, InD a ∧ InD b ∧ a + m = 2 * b ∧ b ≤ m ∧ (b = m → InD m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨0, 0, inD_zero, inD_zero, rfl, le_rfl, fun _ => inD_zero⟩
    obtain ⟨a0, b0, ha0, hb0, he, hle, himp⟩ := ih (m / 3) (by omega)
    have hm : m = 3 * (m / 3) + m % 3 := by omega
    have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
    · refine ⟨3 * a0 + 0, 3 * b0 + 0, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      rw [inD_rec m hm0]
      exact ⟨by omega, himp (by omega)⟩
    · refine ⟨3 * a0 + 1, 3 * b0 + 1, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      rw [inD_rec m hm0]
      exact ⟨by omega, himp (by omega)⟩
    · refine ⟨3 * a0 + 0, 3 * b0 + 1, inD_mk _ _ (by norm_num) ha0,
        inD_mk _ _ (by norm_num) hb0, by omega, by omega, fun hb => ?_⟩
      omega

private lemma parent_main (n : ℕ) : greedyList n = (List.range' 1 n).filter cantor := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem : ∀ x, x ∈ greedyList n ↔ 1 ≤ x ∧ x ≤ n ∧ InD (x - 1) := by
      intro x
      rw [ih, List.mem_filter, List.mem_range']
      simp only [cantor, decide_eq_true_eq, InD]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, h⟩
        exact ⟨by omega, by omega, h⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨x - 1, by omega, by omega⟩, h3⟩
    rw [greedyList, List.range'_1_concat, List.filter_append, ← ih]
    by_cases hD : InD n
    · have hc : ¬ ∃ a ∈ greedyList n, ∃ b ∈ greedyList n, a + (n + 1) = 2 * b := by
        rintro ⟨a, ha, b, hb, he⟩
        rw [hmem] at ha hb
        have := noAP (b - 1) (a - 1) n ha.2.2 hD hb.2.2 (by omega)
        omega
      rw [if_neg hc]
      congr 1
      have : cantor (n + 1) = true := by
        simp only [cantor, decide_eq_true_eq]
        rw [show n + 1 - 1 = n by omega]
        exact hD
      rw [add_comm 1 n]
      simp [this]
    · have hc : ∃ a ∈ greedyList n, ∃ b ∈ greedyList n, a + (n + 1) = 2 * b := by
        obtain ⟨a, b, ha, hb, he, hle, himp⟩ := mkAP n
        have hbn : b < n := by
          rcases Nat.lt_or_ge b n with h | h
          · exact h
          · exact absurd (himp (by omega)) hD
        refine ⟨a + 1, ?_, b + 1, ?_, by omega⟩
        · rw [hmem]; exact ⟨by omega, by omega, by simpa using ha⟩
        · rw [hmem]; exact ⟨by omega, by omega, by simpa using hb⟩
      rw [if_pos hc]
      have : cantor (1 + n) = false := by
        simp only [cantor, decide_eq_false_iff_not]
        rw [show 1 + n - 1 = n by omega]
        exact hD
      simp [this]

/-! ### Part 2: Exact Cantor counting function and global upper bound -/

private def cantorFinset (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => decide (2 ∉ Nat.digits 3 m))

private lemma card_cantorFinset_pow3 (k : ℕ) : (cantorFinset (3 ^ k)).card = 2 ^ k := by
  induction k with
  | zero =>
    unfold cantorFinset
    have h : (Finset.range 1).filter (fun m => decide (2 ∉ Nat.digits 3 m)) = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · intro ⟨hm, _⟩; omega
      · rintro rfl; exact ⟨by omega, inD_zero⟩
    simpa [pow_zero] using congrArg Finset.card h
  | succ k ih =>
    set S := cantorFinset (3 ^ k)
    have hsplit : cantorFinset (3 ^ (k + 1)) =
        S.image (fun m => 3 * m) ∪ S.image (fun m => 3 * m + 1) := by
      ext x
      simp only [cantorFinset, S, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxD⟩
        have hxD' : InD x := hxD
        have hmod : x % 3 ≠ 2 := inD_mod x hxD'
        have hdiv : InD (x / 3) := inD_div x hxD'
        have hdivlt : x / 3 < 3 ^ k := by
          have : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
          omega
        rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h0 | h1
        · left; exact ⟨x / 3, ⟨hdivlt, hdiv⟩, by omega⟩
        · right; exact ⟨x / 3, ⟨hdivlt, hdiv⟩, by omega⟩
      · rintro (⟨m, ⟨hmlt, hmD⟩, rfl⟩ | ⟨m, ⟨hmlt, hmD⟩, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [pow_succ']; omega
          · simpa [InD] using inD_mk m 0 (by norm_num) hmD
        · refine ⟨?_, ?_⟩
          · rw [pow_succ']; omega
          · exact inD_mk m 1 (by norm_num) hmD
    have hdisj : Disjoint (S.image (fun m => 3 * m)) (S.image (fun m => 3 * m + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨m₂, _, h⟩ := Finset.mem_image.mp hx2
      omega
    have hinj0 : Function.Injective (fun m : ℕ => 3 * m) := fun a b h => by dsimp only at h; omega
    have hinj1 : Function.Injective (fun m : ℕ => 3 * m + 1) := fun a b h => by dsimp only at h; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1,
      ih, pow_succ']
    ring

private lemma ncard_C_Icc_eq_card_cantorFinset (N : ℕ) :
    Set.ncard (C ∩ Set.Icc 1 N) = (cantorFinset N).card := by
  have hset : C ∩ Set.Icc 1 N = ((cantorFinset N).image (fun m => m + 1) : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, C, Set.mem_Icc, Finset.mem_coe, Finset.mem_image,
      cantorFinset, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, cantor]
    constructor
    · rintro ⟨⟨hx1, hxD⟩, _, hxN⟩
      exact ⟨x - 1, ⟨by omega, hxD⟩, by omega⟩
    · rintro ⟨m, ⟨hmN, hmD⟩, rfl⟩
      exact ⟨⟨by omega, by simpa using hmD⟩, by omega, by omega⟩
  rw [hset, Set.ncard_coe_finset]
  exact Finset.card_image_of_injective _ (fun a b h => by omega)

private lemma cantor_count_pow3 (k : ℕ) : Set.ncard (C ∩ Set.Icc 1 (3 ^ k)) = 2 ^ k := by
  rw [ncard_C_Icc_eq_card_cantorFinset, card_cantorFinset_pow3]

private lemma exists_pow3_sandwich (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ 3 ^ k ∧ 3 ^ k < 3 * n := by
  classical
  have hex : ∃ k : ℕ, n ≤ 3 ^ k := ⟨n, Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3))⟩
  let k := Nat.find hex
  have hk : n ≤ 3 ^ k := Nat.find_spec hex
  refine ⟨k, hk, ?_⟩
  rcases Nat.eq_zero_or_pos k with h0 | hkpos
  · rw [h0] at hk ⊢
    norm_num at hk ⊢
    omega
  · have hlt : ¬ n ≤ 3 ^ (k - 1) := Nat.find_min hex (by omega)
    have hlt' : 3 ^ (k - 1) < n := Nat.lt_of_not_ge hlt
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ']
    omega

private lemma cantor_cube_le (n : ℕ) (hn : 1 ≤ n) :
    (Set.ncard (C ∩ Set.Icc 1 n)) ^ 3 ≤ 9 * n ^ 2 := by
  obtain ⟨k, hnk, hk3n⟩ := exists_pow3_sandwich n hn
  have hsub : C ∩ Set.Icc 1 n ⊆ C ∩ Set.Icc 1 (3 ^ k) :=
    Set.inter_subset_inter_right C (Set.Icc_subset_Icc_right hnk)
  have hfin : (C ∩ Set.Icc 1 (3 ^ k)).Finite :=
    (Set.finite_Icc 1 (3 ^ k)).subset Set.inter_subset_right
  have hle : Set.ncard (C ∩ Set.Icc 1 n) ≤ 2 ^ k := by
    rw [← cantor_count_pow3 k]
    exact Set.ncard_le_ncard hsub hfin
  calc (Set.ncard (C ∩ Set.Icc 1 n)) ^ 3
      ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hle 3
    _ = 8 ^ k := by rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
    _ ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = (3 ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    _ ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hk3n) 2
    _ = 9 * n ^ 2 := by ring

/-! ### Part 3: General d-dimensional Behrend sphere construction -/

private def baseEval (B : ℕ) : ∀ {d : ℕ}, (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, x => x 0 + B * baseEval B (fun i => x i.succ)

private lemma baseEval_lt (B : ℕ) (hB : 1 ≤ B) :
    ∀ {d : ℕ} (x : Fin d → ℕ), (∀ i, x i < B) → baseEval B x < B ^ d
  | 0, _, _ => by simp [baseEval]
  | d + 1, x, hx => by
    have h0 : x 0 < B := hx 0
    have hrest : baseEval B (fun i : Fin d => x i.succ) < B ^ d :=
      baseEval_lt B hB (fun i => x i.succ) (fun i => hx i.succ)
    unfold baseEval
    rw [pow_succ']
    have h1 : B * baseEval B (fun i : Fin d => x i.succ) + B ≤ B * B ^ d := by
      have : baseEval B (fun i : Fin d => x i.succ) + 1 ≤ B ^ d := hrest
      have hmul := Nat.mul_le_mul_left B this
      linarith
    omega

private lemma baseEval_add (B : ℕ) :
    ∀ {d : ℕ} (x y : Fin d → ℕ), baseEval B (fun i => x i + y i) = baseEval B x + baseEval B y
  | 0, _, _ => by simp [baseEval]
  | d + 1, x, y => by
    unfold baseEval
    rw [baseEval_add B (fun i => x i.succ) (fun i => y i.succ)]
    ring

private lemma baseEval_two_mul (B : ℕ) :
    ∀ {d : ℕ} (x : Fin d → ℕ), baseEval B (fun i => 2 * x i) = 2 * baseEval B x
  | 0, _ => by simp [baseEval]
  | d + 1, x => by
    unfold baseEval
    rw [baseEval_two_mul B (fun i => x i.succ)]
    ring

private lemma baseEval_inj (B : ℕ) (hB : 1 ≤ B) :
    ∀ {d : ℕ} (u v : Fin d → ℕ), (∀ i, u i < B) → (∀ i, v i < B) →
      baseEval B u = baseEval B v → u = v
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | d + 1, u, v, hu, hv, heq => by
    unfold baseEval at heq
    have hu0 : u 0 < B := hu 0
    have hv0 : v 0 < B := hv 0
    have h0 : u 0 = v 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] at hm
      exact hm
    have htail_eq : baseEval B (fun i : Fin d => u i.succ) =
        baseEval B (fun i : Fin d => v i.succ) := by
      have hmul : B * baseEval B (fun i : Fin d => u i.succ) =
          B * baseEval B (fun i : Fin d => v i.succ) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have htail : (fun i : Fin d => u i.succ) = (fun i : Fin d => v i.succ) :=
      baseEval_inj B hB _ _ (fun i => hu i.succ) (fun i => hv i.succ) htail_eq
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

private lemma finset_pigeonhole {α : Type*} [DecidableEq α] (U : Finset α) (K : ℕ)
    (hK : 1 ≤ K) (f : α → ℕ) (hf : ∀ x ∈ U, f x < K) :
    ∃ R : ℕ, R < K ∧ U.card ≤ K * (U.filter (fun x => f x = R)).card := by
  by_contra h
  push Not at h
  have hsum : ∑ R ∈ Finset.range K, (U.filter (fun x => f x = R)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx; exact ⟨f x, hf x hx, hx, rfl⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hne (h1.symm.trans h2)
  have hlt : ∑ R ∈ Finset.range K, K * (U.filter (fun x => f x = R)).card <
      ∑ _R ∈ Finset.range K, U.card := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
    intro R hR
    exact h R (Finset.mem_range.mp hR)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  omega

private lemma behrend_sphere (d m : ℕ) (_hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 ((2 * m) ^ d) ∧
      Nonaveraging (B : Set ℕ) ∧ m ^ d ≤ (d * m ^ 2 + 1) * B.card := by
  let U : Finset (Fin d → Fin m) := Finset.univ
  let sqNorm : (Fin d → Fin m) → ℕ := fun x => ∑ i : Fin d, (x i : ℕ) ^ 2
  have hsq : ∀ x ∈ U, sqNorm x < d * m ^ 2 + 1 := by
    intro x _
    have hle : sqNorm x ≤ ∑ _i : Fin d, m ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.pow_le_pow_left (Nat.le_of_lt (x i).isLt) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨R, _, hR⟩ := finset_pigeonhole U (d * m ^ 2 + 1) (by omega) sqNorm hsq
  have hUcard : U.card = m ^ d := by
    simp [U, Fintype.card_pi, Fintype.card_fin]
  rw [hUcard] at hR
  let S : Finset (Fin d → Fin m) := U.filter (fun x => sqNorm x = R)
  let φ : (Fin d → Fin m) → ℕ := fun x => 1 + baseEval (2 * m) (fun i => (x i : ℕ))
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hev : baseEval (2 * m) (fun i => (x i : ℕ)) = baseEval (2 * m) (fun i => (y i : ℕ)) := by
      unfold φ at hxy; omega
    have hfun := baseEval_inj (2 * m) (by omega) _ _
      (fun i => by have := (x i).isLt; omega)
      (fun i => by have := (y i).isLt; omega) hev
    funext i
    exact Fin.ext (congrFun hfun i)
  refine ⟨S.image φ, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Icc]
    have hlt := baseEval_lt (2 * m) (by omega) (fun i => (x i : ℕ))
      (fun i => by have := (x i).isLt; omega)
    unfold φ
    omega
  · intro a ha b hb c hc hap
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    have hRx : sqNorm x = R := (Finset.mem_filter.mp hxS).2
    have hRy : sqNorm y = R := (Finset.mem_filter.mp hyS).2
    have hRz : sqNorm z = R := (Finset.mem_filter.mp hzS).2
    have hev : baseEval (2 * m) (fun i => (x i : ℕ) + (z i : ℕ)) =
        baseEval (2 * m) (fun i => 2 * (y i : ℕ)) := by
      rw [baseEval_add, baseEval_two_mul]
      unfold φ at hap
      omega
    have hcoord := baseEval_inj (2 * m) (by omega) _ _
      (fun i => by have := (x i).isLt; have := (z i).isLt; omega)
      (fun i => by have := (y i).isLt; omega) hev
    have hpara : ∑ i : Fin d, (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 = 0 := by
      have hterm : ∀ i : Fin d,
          (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 =
            2 * ((x i : ℕ) : ℤ) ^ 2 + 2 * ((z i : ℕ) : ℤ) ^ 2 - 4 * ((y i : ℕ) : ℤ) ^ 2 := by
        intro i
        have hi : ((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ) = 2 * ((y i : ℕ) : ℤ) := by
          exact_mod_cast congrFun hcoord i
        nlinarith
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hxZ : ∑ i : Fin d, ((x i : ℕ) : ℤ) ^ 2 = (R : ℤ) := by
        exact_mod_cast hRx
      have hyZ : ∑ i : Fin d, ((y i : ℕ) : ℤ) ^ 2 = (R : ℤ) := by
        exact_mod_cast hRy
      have hzZ : ∑ i : Fin d, ((z i : ℕ) : ℤ) ^ 2 = (R : ℤ) := by
        exact_mod_cast hRz
      rw [hxZ, hyZ, hzZ]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hpara
    have hxz : x = z := by
      funext i
      have hi := hzero i (Finset.mem_univ i)
      have hsub : ((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ) = 0 := sq_eq_zero_iff.mp hi
      exact Fin.ext (by omega)
    rw [hxz]
  · rw [Finset.card_image_of_injective _ hφ_inj]
    exact hR

/-! ### Part 4: Infinite nonaveraging set T strictly beating C for all large n -/

private noncomputable def rawBlock (r : ℕ) : Finset ℕ :=
  Classical.choose (behrend_sphere 8 (2 ^ r) (by norm_num) (Nat.one_le_two_pow))

private lemma rawBlock_spec (r : ℕ) :
    rawBlock r ⊆ Finset.Icc 1 ((2 * 2 ^ r) ^ 8) ∧
    Nonaveraging (rawBlock r : Set ℕ) ∧
    (2 ^ r) ^ 8 ≤ (8 * (2 ^ r) ^ 2 + 1) * (rawBlock r).card :=
  Classical.choose_spec (behrend_sphere 8 (2 ^ r) (by norm_num) (Nat.one_le_two_pow))

private def blockScale (r : ℕ) : ℕ := 2 ^ (8 * (r + 1))

private lemma blockScale_succ (r : ℕ) : blockScale (r + 1) = 256 * blockScale r := by
  unfold blockScale
  have h : 8 * (r + 1 + 1) = 8 + 8 * (r + 1) := by omega
  rw [h, pow_add]
  norm_num

private lemma blockScale_mono {r₁ r₂ : ℕ} (h : r₁ < r₂) :
    256 * blockScale r₁ ≤ blockScale r₂ := by
  have hle : r₁ + 1 ≤ r₂ := h
  calc 256 * blockScale r₁
      = blockScale (r₁ + 1) := (blockScale_succ r₁).symm
    _ ≤ blockScale r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma rawBlock_subset_scale (r : ℕ) :
    rawBlock r ⊆ Finset.Icc 1 (blockScale r) := by
  have h := (rawBlock_spec r).1
  have heq : (2 * 2 ^ r) ^ 8 = blockScale r := by
    unfold blockScale
    rw [← pow_succ', ← pow_mul]
    congr 1
    ring
  rwa [heq] at h

private lemma rawBlock_card_lower (r : ℕ) :
    2 ^ (6 * r) ≤ 9 * (rawBlock r).card := by
  have h := (rawBlock_spec r).2.2
  have h1 : (2 ^ r) ^ 8 = 2 ^ (2 * r) * 2 ^ (6 * r) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2 : 8 * (2 ^ r) ^ 2 + 1 ≤ 9 * 2 ^ (2 * r) := by
    have hp : (2 ^ r) ^ 2 = 2 ^ (2 * r) := by rw [← pow_mul]; congr 1; ring
    have hpos : 1 ≤ 2 ^ (2 * r) := Nat.one_le_two_pow
    omega
  have h3 : 2 ^ (2 * r) * 2 ^ (6 * r) ≤ (9 * 2 ^ (2 * r)) * (rawBlock r).card :=
    h1 ▸ h.trans (Nat.mul_le_mul_right _ h2)
  have h4 : 2 ^ (2 * r) * 2 ^ (6 * r) ≤ 2 ^ (2 * r) * (9 * (rawBlock r).card) := by
    linarith
  exact Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos _)

private noncomputable def shiftedBlock (r : ℕ) : Finset ℕ :=
  (rawBlock r).image (fun x => 3 * blockScale r + x)

private lemma shiftedBlock_bounds (r : ℕ) {y : ℕ} (hy : y ∈ shiftedBlock r) :
    3 * blockScale r + 1 ≤ y ∧ y ≤ 4 * blockScale r := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hxI := Finset.mem_Icc.mp (rawBlock_subset_scale r hx)
  omega

private lemma shiftedBlock_card (r : ℕ) : (shiftedBlock r).card = (rawBlock r).card :=
  Finset.card_image_of_injective _ (fun a b h => by omega)

private lemma shiftedBlock_nonavg (r : ℕ) : Nonaveraging (shiftedBlock r : Set ℕ) := by
  intro a ha b hb c hc hap
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
  have hxz := (rawBlock_spec r).2.1 x hx y hy z hz (by omega)
  omega

private noncomputable def T_behrend : Set ℕ := ⋃ r : ℕ, (shiftedBlock r : Set ℕ)

private lemma T_behrend_pos : ∀ x ∈ T_behrend, 1 ≤ x := by
  intro x hx
  obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
  have hb := shiftedBlock_bounds r (Finset.mem_coe.mp hr)
  omega

private lemma T_behrend_infinite : T_behrend.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hcard : 1 ≤ (shiftedBlock N).card := by
    rw [shiftedBlock_card]
    have h := rawBlock_card_lower N
    have hpos : 1 ≤ 2 ^ (6 * N) := Nat.one_le_two_pow
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (shiftedBlock N).card)
  refine ⟨y, Set.mem_iUnion.mpr ⟨N, Finset.mem_coe.mpr hy⟩, ?_⟩
  have hb := shiftedBlock_bounds N hy
  have hNlt : N < blockScale N := by
    unfold blockScale
    calc N < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ 2 ^ (8 * (N + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma T_behrend_nonavg_ordered {a b c : ℕ}
    (ha : a ∈ T_behrend) (hb : b ∈ T_behrend) (hc : c ∈ T_behrend)
    (hap : a + c = 2 * b) (hle : a ≤ c) : a = c := by
  obtain ⟨r₁, hr₁⟩ := Set.mem_iUnion.mp ha
  obtain ⟨r₂, hr₂⟩ := Set.mem_iUnion.mp hb
  obtain ⟨r₃, hr₃⟩ := Set.mem_iUnion.mp hc
  have h1 := shiftedBlock_bounds r₁ (Finset.mem_coe.mp hr₁)
  have h2 := shiftedBlock_bounds r₂ (Finset.mem_coe.mp hr₂)
  have h3 := shiftedBlock_bounds r₃ (Finset.mem_coe.mp hr₃)
  have hr₂le₃ : r₂ ≤ r₃ := by
    by_contra hgt
    have hlt : r₃ < r₂ := Nat.lt_of_not_ge hgt
    have hsc := blockScale_mono hlt
    omega
  have hr₂eq₃ : r₂ = r₃ := by
    rcases eq_or_lt_of_le hr₂le₃ with heq | hlt
    · exact heq
    · have hsc := blockScale_mono hlt
      omega
  subst hr₂eq₃
  have hr₁le₂ : r₁ ≤ r₂ := by
    by_contra hgt
    have hlt : r₂ < r₁ := Nat.lt_of_not_ge hgt
    have hsc := blockScale_mono hlt
    omega
  have hr₁eq₂ : r₁ = r₂ := by
    rcases eq_or_lt_of_le hr₁le₂ with heq | hlt
    · exact heq
    · have hsc := blockScale_mono hlt
      omega
  subst hr₁eq₂
  exact shiftedBlock_nonavg r₁ a hr₁ b hr₂ c hr₃ hap

private lemma T_behrend_nonavg : Nonaveraging T_behrend := by
  intro a ha b hb c hc hap
  rcases le_total a c with hle | hle
  · exact T_behrend_nonavg_ordered ha hb hc hap hle
  · exact (T_behrend_nonavg_ordered hc hb ha (by omega) hle).symm

private lemma lt_four_pow (r : ℕ) : r < 4 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ']
    omega

private lemma T_behrend_ratio (M : ℕ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      M * Set.ncard (C ∩ Set.Icc 1 n) ≤ Set.ncard (T_behrend ∩ Set.Icc 1 n) := by
  set M' := max M 1
  set r₀ := (9 * M') ^ 3 * 9 * 262144 ^ 2 + 1
  refine ⟨4 * blockScale r₀, fun n hn => ?_⟩
  classical
  have hex : ∃ s : ℕ, n < 4 * blockScale s := by
    refine ⟨n, ?_⟩
    unfold blockScale
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have hpow : 2 ^ n ≤ 2 ^ (8 * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let s := Nat.find hex
  have hs : n < 4 * blockScale s := Nat.find_spec hex
  have hsgt : r₀ < s := by
    by_contra hle
    have h1 : s ≤ r₀ := Nat.le_of_not_lt hle
    have hsc : blockScale s ≤ blockScale r₀ :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let r := s - 1
  have hr_ge : r₀ ≤ r := by omega
  have hr_le : 4 * blockScale r ≤ n := by
    have hnot : ¬ n < 4 * blockScale r := Nat.find_min hex (by omega)
    exact Nat.le_of_not_lt hnot
  have hr_lt : n < 4 * blockScale (r + 1) := by
    have : r + 1 = s := by omega
    rwa [this]
  have hn_pos : 1 ≤ n := by
    have : 1 ≤ blockScale r := Nat.one_le_two_pow
    omega
  have hn_upper : n ≤ 262144 * 2 ^ (8 * r) := by
    have h1 : 4 * blockScale (r + 1) = 4 * (256 * blockScale r) := by rw [blockScale_succ]
    have h2 : blockScale r = 256 * 2 ^ (8 * r) := by
      unfold blockScale
      rw [show 8 * (r + 1) = 8 + 8 * r by omega, pow_add]
      norm_num
    omega
  have hblock_sub : (shiftedBlock r : Set ℕ) ⊆ T_behrend ∩ Set.Icc 1 n := by
    intro y hy
    refine ⟨Set.mem_iUnion.mpr ⟨r, hy⟩, ?_⟩
    have hb := shiftedBlock_bounds r (Finset.mem_coe.mp hy)
    exact ⟨by omega, by omega⟩
  have hT_ge : (rawBlock r).card ≤ Set.ncard (T_behrend ∩ Set.Icc 1 n) := by
    rw [← shiftedBlock_card r, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hblock_sub ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  have h9T : 2 ^ (6 * r) ≤ 9 * Set.ncard (T_behrend ∩ Set.Icc 1 n) :=
    (rawBlock_card_lower r).trans (Nat.mul_le_mul_left 9 hT_ge)
  have hC3 : (Set.ncard (C ∩ Set.Icc 1 n)) ^ 3 ≤ 9 * 262144 ^ 2 * 2 ^ (16 * r) := by
    calc (Set.ncard (C ∩ Set.Icc 1 n)) ^ 3
        ≤ 9 * n ^ 2 := cantor_cube_le n hn_pos
      _ ≤ 9 * (262144 * 2 ^ (8 * r)) ^ 2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hn_upper 2)
      _ = 9 * 262144 ^ 2 * (2 ^ (8 * r)) ^ 2 := by ring
      _ = 9 * 262144 ^ 2 * 2 ^ (16 * r) := by
          rw [← pow_mul]; congr 2; ring
  have hconst : (9 * M') ^ 3 * 9 * 262144 ^ 2 ≤ 4 ^ r :=
    le_trans (Nat.le_succ _) (hr_ge.trans (Nat.le_of_lt (lt_four_pow r)))
  have hcube : (9 * M' * Set.ncard (C ∩ Set.Icc 1 n)) ^ 3 ≤
      (9 * Set.ncard (T_behrend ∩ Set.Icc 1 n)) ^ 3 := by
    calc (9 * M' * Set.ncard (C ∩ Set.Icc 1 n)) ^ 3
        = (9 * M') ^ 3 * (Set.ncard (C ∩ Set.Icc 1 n)) ^ 3 := by rw [mul_pow]
      _ ≤ (9 * M') ^ 3 * (9 * 262144 ^ 2 * 2 ^ (16 * r)) := Nat.mul_le_mul_left _ hC3
      _ = ((9 * M') ^ 3 * 9 * 262144 ^ 2) * 2 ^ (16 * r) := by ring
      _ ≤ 4 ^ r * 2 ^ (16 * r) := Nat.mul_le_mul_right _ hconst
      _ = 2 ^ (2 * r) * 2 ^ (16 * r) := by
          congr 1; rw [pow_mul]; norm_num
      _ = 2 ^ (18 * r) := by rw [← pow_add]; congr 1; ring
      _ = (2 ^ (6 * r)) ^ 3 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (9 * Set.ncard (T_behrend ∩ Set.Icc 1 n)) ^ 3 := Nat.pow_le_pow_left h9T 3
  have hlin : 9 * M' * Set.ncard (C ∩ Set.Icc 1 n) ≤ 9 * Set.ncard (T_behrend ∩ Set.Icc 1 n) := by
    by_contra hgt
    have hlt : 9 * Set.ncard (T_behrend ∩ Set.Icc 1 n) < 9 * M' * Set.ncard (C ∩ Set.Icc 1 n) :=
      Nat.lt_of_not_ge hgt
    have hpowlt : (9 * Set.ncard (T_behrend ∩ Set.Icc 1 n)) ^ 3 <
        (9 * M' * Set.ncard (C ∩ Set.Icc 1 n)) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  have hM' : M' * Set.ncard (C ∩ Set.Icc 1 n) ≤ Set.ncard (T_behrend ∩ Set.Icc 1 n) :=
    Nat.le_of_mul_le_mul_left (by linarith : 9 * (M' * Set.ncard (C ∩ Set.Icc 1 n)) ≤
      9 * Set.ncard (T_behrend ∩ Set.Icc 1 n)) (by norm_num)
  have hMM' : M ≤ M' := le_max_left _ _
  exact (Nat.mul_le_mul_right _ hMM').trans hM'

private lemma T_behrend_strict :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Set.ncard (C ∩ Set.Icc 1 n) < Set.ncard (T_behrend ∩ Set.Icc 1 n) := by
  obtain ⟨N₁, hN₁⟩ := T_behrend_ratio 2
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h2 := hN₁ n (le_trans (le_max_left _ _) hn)
  have hCpos : 1 ≤ Set.ncard (C ∩ Set.Icc 1 n) := by
    have hmem : 1 ∈ C ∩ Set.Icc 1 n := by
      refine ⟨⟨le_rfl, ?_⟩, le_rfl, h1⟩
      simp [cantor]
    have hne : (C ∩ Set.Icc 1 n).Nonempty := ⟨1, hmem⟩
    have hfin : (C ∩ Set.Icc 1 n).Finite := (Set.finite_Icc 1 n).subset Set.inter_subset_right
    exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)
  omega

/-! ### Part 5: Behrend's sub-polynomial lower bound N / exp(32 * sqrt(log N)) -/

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : 0 ≤ Real.exp ((1 : ℝ) / 2) := (Real.exp_pos _).le
    nlinarith
  have h1 := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at h1

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma behrend_subpoly :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
        Nonaveraging (B : Set ℕ) ∧
        (N : ℝ) / Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤ (B.card : ℝ) := by
  refine ⟨32, by norm_num, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hNge2)
  by_cases hlog16 : Real.log (N : ℝ) < 16
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]
      omega
    · intro a ha b _ c hc _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hc
      rw [ha, hc]
    · simp only [Finset.card_singleton, Nat.cast_one]
      rw [div_le_one (Real.exp_pos _)]
      have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log (N : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        norm_num
        linarith
      have h16 : Real.log (N : ℝ) ≤ 32 * Real.sqrt (Real.log (N : ℝ)) := by linarith
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (32 * Real.sqrt (Real.log (N : ℝ))) := Real.exp_le_exp.mpr h16
  · push Not at hlog16
    set s : ℝ := Real.sqrt (Real.log (N : ℝ))
    have hs4 : 4 ≤ s := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
      exact Real.sqrt_le_sqrt hlog16
    have hs2 : s ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith)
    set d : ℕ := ⌊s⌋₊
    have hd4 : 4 ≤ d := Nat.le_floor (by exact_mod_cast hs4)
    have hd1 : 1 ≤ d := by omega
    have hds : (d : ℝ) ≤ s := Nat.floor_le (by linarith)
    have hsd1 : s < (d : ℝ) + 1 := Nat.lt_floor_add_one s
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd_half : s / 2 ≤ (d : ℝ) := by
      have hd4r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
      linarith
    set E : ℝ := Real.exp (Real.log (N : ℝ) / (d : ℝ))
    have hE_ge16 : 16 ≤ E := by
      have harg : 4 ≤ Real.log (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]
        nlinarith
      have h24 : (16 : ℝ) ≤ Real.exp 4 := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) two_le_exp_one 4
        have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        linarith
      exact h24.trans (Real.exp_le_exp.mpr harg)
    set m : ℕ := ⌊E / 2⌋₊
    have hm8 : 8 ≤ m := Nat.le_floor (by linarith)
    have hm1 : 1 ≤ m := by omega
    have hm_upper : (2 * m : ℝ) ≤ E := by
      have h := Nat.floor_le (by linarith : 0 ≤ E / 2)
      linarith
    have hm_lower : E / 4 ≤ (m : ℝ) := by
      have h := Nat.lt_floor_add_one (E / 2)
      have hm8r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      linarith
    have h2md_le_N : (2 * m) ^ d ≤ N := by
      have hpow : ((2 * m : ℝ) ^ d) ≤ (N : ℝ) := by
        calc (2 * m : ℝ) ^ d
            ≤ E ^ d := pow_le_pow_left₀ (by positivity) hm_upper d
          _ = Real.exp ((d : ℝ) * (Real.log (N : ℝ) / (d : ℝ))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (Real.log (N : ℝ)) := by rw [mul_div_cancel₀ _ hdpos.ne']
          _ = (N : ℝ) := Real.exp_log hNpos
      exact_mod_cast hpow
    obtain ⟨B, hBsub, hBna, hBcard⟩ := behrend_sphere d m hd1 hm1
    refine ⟨B, hBsub.trans (Finset.Icc_subset_Icc_right h2md_le_N), hBna, ?_⟩
    have hmd_lower : (N : ℝ) / (4 : ℝ) ^ d ≤ (m : ℝ) ^ d := by
      have hpow : (E / 4) ^ d ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hm_lower d
      have hEd : E ^ d = (N : ℝ) := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hdpos.ne', Real.exp_log hNpos]
      rw [div_pow, hEd] at hpow
      exact hpow
    have hBcardR : (m : ℝ) ^ d ≤ ((d : ℝ) * (m : ℝ) ^ 2 + 1) * (B.card : ℝ) := by
      exact_mod_cast hBcard
    have hdm_upper : (d : ℝ) * (m : ℝ) ^ 2 + 1 ≤ 2 * (d : ℝ) * E ^ 2 := by
      have hmE : (m : ℝ) ≤ E := by linarith
      have hm2E2 : (m : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmE 2
      have h1le : (1 : ℝ) ≤ (d : ℝ) * E ^ 2 := by
        have hd4r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        nlinarith
      nlinarith
    have h4d : (4 : ℝ) ^ d ≤ Real.exp (2 * s) := by
      have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        have := two_le_exp_one
        nlinarith
      calc (4 : ℝ) ^ d
          ≤ (Real.exp 2) ^ d := pow_le_pow_left₀ (by norm_num) h4e2 d
        _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr (by linarith)
    have h2d : 2 * (d : ℝ) ≤ Real.exp (2 * s) := by
      have h := Real.add_one_le_exp (2 * s)
      linarith
    have hE2 : E ^ 2 ≤ Real.exp (4 * s) := by
      have hE2eq : E ^ 2 = Real.exp (2 * (Real.log (N : ℝ) / (d : ℝ))) := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
      rw [hE2eq]
      apply Real.exp_le_exp.mpr
      rw [mul_div_assoc', div_le_iff₀ hdpos]
      nlinarith
    have hfactor : (4 : ℝ) ^ d * ((d : ℝ) * (m : ℝ) ^ 2 + 1) ≤ Real.exp (32 * s) := by
      calc (4 : ℝ) ^ d * ((d : ℝ) * (m : ℝ) ^ 2 + 1)
          ≤ (4 : ℝ) ^ d * (2 * (d : ℝ) * E ^ 2) :=
            mul_le_mul_of_nonneg_left hdm_upper (by positivity)
        _ ≤ Real.exp (2 * s) * (Real.exp (2 * s) * Real.exp (4 * s)) := by
            refine mul_le_mul h4d ?_ (by positivity) (Real.exp_pos _).le
            exact mul_le_mul h2d hE2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (8 * s) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (32 * s) := Real.exp_le_exp.mpr (by linarith)
    have hNle : (N : ℝ) ≤ Real.exp (32 * s) * (B.card : ℝ) := by
      have h1 : (N : ℝ) ≤ (4 : ℝ) ^ d * (m : ℝ) ^ d := by
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ d), mul_comm] at hmd_lower
      have h2 : (4 : ℝ) ^ d * (m : ℝ) ^ d ≤
          ((4 : ℝ) ^ d * ((d : ℝ) * (m : ℝ) ^ 2 + 1)) * (B.card : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hBcardR (by positivity)
      have h3 : ((4 : ℝ) ^ d * ((d : ℝ) * (m : ℝ) ^ 2 + 1)) * (B.card : ℝ) ≤
          Real.exp (32 * s) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
      exact (h1.trans h2).trans h3
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith

theorem main_proved : type_of% @OMA.S_mo_50831_c2.main :=
  ⟨parent_main, ⟨cantor_count_pow3, cantor_cube_le⟩,
    ⟨T_behrend, T_behrend_pos, T_behrend_infinite, T_behrend_nonavg,
      T_behrend_strict, T_behrend_ratio⟩,
    ⟨behrend_sphere, behrend_subpoly⟩⟩

end OMA.S_mo_50831_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_50831_c2.main :=
  OMA.S_mo_50831_c2_Proof.main_proved
