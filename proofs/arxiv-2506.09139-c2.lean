import OMAStatements.S_arxiv_2506_09139_c2
import Mathlib

namespace OMA.P_arxiv_2506_09139_c2

open OMA.S_arxiv_2506_09139_c2

/-- The parent statement, with the parent's merged proof. -/
private theorem parent_main :
    ∀ (R : Type) [CommRing R] (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N]
      [Module R N] (T : M →ₗ[R] N) (f : ℕ → M) (e : ℕ → N) (p a w : R) (α : Rˣ) (n : ℕ),
      1 ≤ n → (∀ i ≤ n, T (f i) = p • e i) → T (f (n + 1)) = a • e n - w • e (n - 1) →
      (α : R) ^ 2 - a * α + w * p = 0 →
      T (((α ^ (1 - ((n + 1 : ℕ) : ℤ)) : Rˣ) : R) • f (n + 1) -
          ((α ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R) • (w • f n)) =
        ((α ^ (1 - (n : ℤ)) : Rˣ) : R) • e n - ((α ^ (-(n : ℤ)) : Rˣ) : R) • (w • e (n - 1)) := by
  intro R _ M N _ _ _ _ T f e p a w α n _ hT hT1 hα
  set u : Rˣ := α ^ (-((n + 1 : ℕ) : ℤ)) with hu
  have h1 : α ^ (1 - ((n + 1 : ℕ) : ℤ)) = u * α := by
    rw [hu, ← zpow_add_one]; congr 1
  have h2 : α ^ (-(n : ℤ)) = u * α := by
    rw [hu, ← zpow_add_one]; congr 1; push_cast; ring
  have h3 : α ^ (1 - (n : ℤ)) = u * α * α := by
    rw [hu, ← zpow_add_one, ← zpow_add_one]; congr 1; push_cast; ring
  rw [h1, h2, h3, map_sub, map_smul, map_smul, map_smul, hT1, hT n le_rfl]
  push_cast
  have hα' : ((u : R) * α * α) = (u : R) * (a * α - w * p) := by
    linear_combination (u : R) * hα
  rw [hα']
  module

private theorem exists_coeffs {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (f : ℕ → M) (N : ℕ) (x : M)
    (hx : x ∈ Submodule.span R (f '' (Finset.range N : Set ℕ))) :
    ∃ d : ℕ → R, x = ∑ i ∈ Finset.range N, d i • f i := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp [ite_smul, hi]
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨d1, rfl⟩ := hy
    obtain ⟨d2, rfl⟩ := hz
    exact ⟨d1 + d2, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul r y _ hy =>
    obtain ⟨d, rfl⟩ := hy
    exact ⟨fun i => r * d i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem memV {R : Type} [CommRing R] (W : ℕ → Type) [∀ n, AddCommGroup (W n)]
    [∀ n, Module R (W n)] (F : (n : ℕ) → ℕ → W n) (k i : ℕ) (hi : i ≤ k) :
    F k i ∈ levelSpan R W F k :=
  Submodule.subset_span ⟨i, by simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩

private theorem nonord (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (W : ℕ → Type) [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    (Tr : (n : ℕ) → W (n + 1) →ₗ[R] W n) (F : (n : ℕ) → ℕ → W n) (p a w : R)
    (hT : TraceFormulas R W Tr F p a w)
    (hp : p ∈ IsLocalRing.maximalIdeal R) (ha : a ∈ IsLocalRing.maximalIdeal R)
    (x : (n : ℕ) → W n) (hx : IsCompatible R W Tr F x) (n : ℕ) (hn : 1 ≤ n) : x n = 0 := by
  set m := IsLocalRing.maximalIdeal R with hm
  have two : ∀ k, 1 ≤ k →
      ((levelSpan R W F (k + 1 + 1)).map (Tr (k + 1))).map (Tr k) ≤ m • levelSpan R W F k := by
    intro k hk
    rw [levelSpan, Submodule.map_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    obtain ⟨hA, hB⟩ := hT k hk
    obtain ⟨hA1, hB1⟩ := hT (k + 1) (by omega)
    rcases (show i ≤ k ∨ i = k + 1 ∨ i = k + 1 + 1 by omega) with h | h | h
    · show Tr k (Tr (k + 1) (F (k + 1 + 1) i)) ∈ _
      rw [hA1 i (by omega), map_smul, hA i h]
      exact Submodule.smul_mem_smul hp (Submodule.smul_mem _ _ (memV W F k i h))
    · subst h
      show Tr k (Tr (k + 1) (F (k + 1 + 1) (k + 1))) ∈ _
      rw [hA1 (k + 1) le_rfl, map_smul, hB]
      exact Submodule.smul_mem_smul hp (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (memV W F k k le_rfl))
        (Submodule.smul_mem _ _ (memV W F k (k - 1) (by omega))))
    · subst h
      show Tr k (Tr (k + 1) (F (k + 1 + 1) (k + 1 + 1))) ∈ _
      rw [hB1, map_sub, map_smul, map_smul, Nat.add_sub_cancel, hB, hA k le_rfl]
      refine Submodule.sub_mem _ (Submodule.smul_mem_smul ha (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (memV W F k k le_rfl))
        (Submodule.smul_mem _ _ (memV W F k (k - 1) (by omega))))) ?_
      rw [smul_comm]
      exact Submodule.smul_mem_smul hp (Submodule.smul_mem _ _ (memV W F k k le_rfl))
  have key : ∀ j k, 1 ≤ k → x k ∈ m ^ j • levelSpan R W F k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact (hx k hk).1
    | succ j ih =>
      intro k hk
      have e : x k = Tr k (Tr (k + 1) (x (k + 1 + 1))) := by
        rw [(hx (k + 1) (by omega)).2, (hx k hk).2]
      rw [e]
      have h1 : Tr k (Tr (k + 1) (x (k + 1 + 1))) ∈
          ((m ^ j • levelSpan R W F (k + 1 + 1)).map (Tr (k + 1))).map (Tr k) :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (ih (k + 1 + 1) (by omega)))
      rw [Submodule.map_smul'', Submodule.map_smul''] at h1
      have h2 := Submodule.smul_mono (le_refl (m ^ j)) (two k hk)
      rw [← Submodule.mul_smul, ← pow_succ] at h2
      exact h2 h1
  have hfin : Module.Finite R (levelSpan R W F n) := by
    rw [Module.Finite.iff_fg]
    exact Submodule.fg_span ((Finset.finite_toSet _).image _)
  have hne : m ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := levelSpan R W F n) m hne
  have hmem : (⟨x n, (hx n hn).1⟩ : levelSpan R W F n) ∈
      (⨅ i : ℕ, m ^ i • ⊤ : Submodule R (levelSpan R W F n)) := by
    rw [Submodule.mem_iInf]
    intro j
    have h := key j n hn
    rw [← Submodule.map_subtype_top (levelSpan R W F n), ← Submodule.map_smul''] at h
    obtain ⟨z, hz, hz'⟩ := Submodule.mem_map.1 h
    have hz2 : z = ⟨x n, (hx n hn).1⟩ := Subtype.ext hz'
    rw [← hz2]
    exact hz
  rw [hK] at hmem
  have h0 := (Submodule.mem_bot R).1 hmem
  exact congrArg Subtype.val h0

private noncomputable def iu {R : Type} [CommRing R] (α : Rˣ) (k : ℕ) : R :=
  (((α ^ (1 - (k : ℤ)))⁻¹ : Rˣ) : R)

private noncomputable def u2 {R : Type} [CommRing R] (α : Rˣ) (k : ℕ) : R :=
  ((α ^ (-(k : ℤ)) : Rˣ) : R)

private theorem ordin (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (W : ℕ → Type) [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    (Tr : (n : ℕ) → W (n + 1) →ₗ[R] W n) (F : (n : ℕ) → ℕ → W n) (p a w : R) (α : Rˣ)
    (hT : TraceFormulas R W Tr F p a w)
    (hp : p ∈ IsLocalRing.maximalIdeal R)
    (hα : (α : R) ^ 2 - a * α + w * p = 0)
    (hind : ∀ (n : ℕ) (c : ℕ → R), ∑ i ∈ Finset.range (n + 1), c i • F n i = 0 →
        ∀ i ≤ n, c i = 0) :
    IsCompatible R W Tr F (fhat R W F w α) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ c : R, c • fhat R W F w α n = 0 → c = 0) ∧
      ∀ x : (n : ℕ) → W n, IsCompatible R W Tr F x →
        ∃ c : R, ∀ n : ℕ, 1 ≤ n → x n = c • fhat R W F w α n := by
  set m := IsLocalRing.maximalIdeal R with hm
  -- compatibility of f-hat (the parent's computation)
  have compat : ∀ k, 1 ≤ k → Tr k (fhat R W F w α (k + 1)) = fhat R W F w α k := by
    intro k hk
    have h := parent_main R (W (k + 1)) (W k) (Tr k) (F (k + 1)) (F k) p a w α k hk
      (hT k hk).1 (hT k hk).2 hα
    unfold fhat
    rw [Nat.add_sub_cancel]
    exact h
  -- F k k in terms of f-hat
  have hF : ∀ k, F k k = iu α k • fhat R W F w α k + (iu α k * u2 α k * w) • F k (k - 1) := by
    intro k
    have h1 : iu α k * ((α ^ (1 - (k : ℤ)) : Rˣ) : R) = 1 := Units.inv_mul _
    have h2 : F k k = iu α k • (((α ^ (1 - (k : ℤ)) : Rˣ) : R) • F k k) := by
      rw [smul_smul, h1, one_smul]
    conv_lhs => rw [h2]
    unfold fhat u2
    module
  -- rewriting a full sum at level k
  have repr : ∀ k, 1 ≤ k → ∀ (q : R) (d : ℕ → R),
      ∑ i ∈ Finset.range (k + 1), (q * d i) • F k i =
        ∑ i ∈ Finset.range k,
            (q * (d i + if i = k - 1 then d k * iu α k * u2 α k * w else 0)) • F k i +
          (q * d k * iu α k) • fhat R W F w α k := by
    intro k hk q d
    rw [Finset.sum_range_succ]
    simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq' (Finset.range k) (k - 1), if_pos (by simp only [Finset.mem_range]; omega)]
    conv_lhs => rw [hF k]
    module
  -- uniqueness of the decomposition
  have uniq : ∀ k, 1 ≤ k → ∀ (e1 e2 : ℕ → R) (c1 c2 : R),
      ∑ i ∈ Finset.range k, e1 i • F k i + c1 • fhat R W F w α k =
        ∑ i ∈ Finset.range k, e2 i • F k i + c2 • fhat R W F w α k →
      c1 = c2 ∧ ∀ i < k, e1 i = e2 i := by
    intro k hk e1 e2 c1 c2 h
    set U1 : R := ((α ^ (1 - (k : ℤ)) : Rˣ) : R) with hU1
    let G : ℕ → R := fun i =>
      ((if i < k then e1 i - e2 i else 0) + (if i = k then (c1 - c2) * U1 else 0)) -
        (if i = k - 1 then (c1 - c2) * u2 α k * w else 0)
    have hG : ∑ i ∈ Finset.range (k + 1), G i • F k i = 0 := by
      have hs1 : ∑ i ∈ Finset.range (k + 1), (if i < k then e1 i - e2 i else 0) • F k i =
          ∑ i ∈ Finset.range k, e1 i • F k i - ∑ i ∈ Finset.range k, e2 i • F k i := by
        rw [Finset.sum_range_succ, if_neg (lt_irrefl k), zero_smul, add_zero,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos (Finset.mem_range.1 hi), sub_smul]
      have hs2 : ∑ i ∈ Finset.range (k + 1), (if i = k then (c1 - c2) * U1 else 0) • F k i =
          ((c1 - c2) * U1) • F k k := by
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k, if_pos (Finset.self_mem_range_succ k)]
      have hs3 : ∑ i ∈ Finset.range (k + 1),
          (if i = k - 1 then (c1 - c2) * u2 α k * w else 0) • F k i =
          ((c1 - c2) * u2 α k * w) • F k (k - 1) := by
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq' (Finset.range (k + 1)) (k - 1),
          if_pos (by simp only [Finset.mem_range]; omega)]
      have hsplit : ∑ i ∈ Finset.range (k + 1), G i • F k i =
          ∑ i ∈ Finset.range (k + 1), (if i < k then e1 i - e2 i else 0) • F k i +
          ∑ i ∈ Finset.range (k + 1), (if i = k then (c1 - c2) * U1 else 0) • F k i -
          ∑ i ∈ Finset.range (k + 1),
            (if i = k - 1 then (c1 - c2) * u2 α k * w else 0) • F k i := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [G, sub_smul, add_smul]
      rw [hsplit, hs1, hs2, hs3]
      have hfh : fhat R W F w α k = U1 • F k k - u2 α k • (w • F k (k - 1)) := by
        rw [hU1]; rfl
      have h' : ∑ i ∈ Finset.range k, e1 i • F k i - ∑ i ∈ Finset.range k, e2 i • F k i +
          (c1 - c2) • fhat R W F w α k = 0 := by
        have h0 := sub_eq_zero.2 h
        rw [sub_smul, ← h0]
        abel
      rw [← h', hfh]
      module
    have hz := hind k G hG
    have hk0 : G k = 0 := hz k le_rfl
    have hkk : ¬ k = k - 1 := by omega
    simp only [G, lt_irrefl, if_false, if_true, hkk, zero_add, sub_zero] at hk0
    have hc : c1 - c2 = 0 := (Units.mul_left_eq_zero _).1 hk0
    refine ⟨sub_eq_zero.1 hc, fun i hi => ?_⟩
    have hi0 : G i = 0 := hz i (by omega)
    have hik : ¬ i = k := by omega
    simp only [G, hi, hik, if_true, if_false, add_zero, hc, zero_mul, ite_self, sub_zero] at hi0
    exact sub_eq_zero.1 hi0
  -- torsion-freeness of f-hat
  have tf : ∀ n : ℕ, 1 ≤ n → ∀ c : R, c • fhat R W F w α n = 0 → c = 0 := by
    intro n hn c hc
    have h := uniq n hn (fun _ => 0) (fun _ => 0) c 0 (by simp [hc])
    exact h.1
  refine ⟨fun k hk => ⟨?_, compat k hk⟩, tf, ?_⟩
  · unfold fhat
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (memV W F k k le_rfl))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (memV W F k (k - 1) (by omega))))
  intro x hx
  have step : ∀ j k, 1 ≤ k → ∃ e : ℕ → R, ∃ c : R,
      x k = ∑ i ∈ Finset.range k, (p ^ j * e i) • F k i + c • fhat R W F w α k := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain ⟨d, hd⟩ := exists_coeffs (R := R) (F k) (k + 1) (x k) (hx k hk).1
      refine ⟨fun i => d i + if i = k - 1 then d k * iu α k * u2 α k * w else 0,
        p ^ 0 * d k * iu α k, ?_⟩
      rw [← repr k hk (p ^ 0) d, hd]
      simp
    | succ j ih =>
      intro k hk
      obtain ⟨e, c, he⟩ := ih (k + 1) (by omega)
      have e1 : x k = Tr k (x (k + 1)) := ((hx k hk).2).symm
      have hs : ∑ i ∈ Finset.range (k + 1), Tr k ((p ^ j * e i) • F (k + 1) i) =
          ∑ i ∈ Finset.range (k + 1), (p ^ (j + 1) * e i) • F k i := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [map_smul, (hT k hk).1 i (by simp only [Finset.mem_range] at hi; omega), smul_smul]
        congr 1
        ring
      have key : x k = ∑ i ∈ Finset.range k,
            (p ^ (j + 1) * (e i + if i = k - 1 then e k * iu α k * u2 α k * w else 0)) • F k i +
          (p ^ (j + 1) * e k * iu α k + c) • fhat R W F w α k := by
        rw [e1, he, map_add, map_sum, map_smul, compat k hk, hs, repr k hk (p ^ (j + 1)) e,
          add_smul, add_assoc]
      exact ⟨fun i => e i + if i = k - 1 then e k * iu α k * u2 α k * w else 0, _, key⟩
  have hne : m ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (R := R) m hne
  have each : ∀ k, ∃ c : R, 1 ≤ k → x k = c • fhat R W F w α k := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨e0, c0, h0⟩ := step 0 k hk
      refine ⟨c0, fun _ => ?_⟩
      have hzero : ∀ i < k, e0 i = 0 := by
        intro i hi
        have hmem : e0 i ∈ ⨅ j : ℕ, m ^ j := by
          rw [Submodule.mem_iInf]
          intro j
          obtain ⟨ej, cj, hj⟩ := step j k hk
          have hu := (uniq k hk (fun i => p ^ j * ej i) (fun i => p ^ 0 * e0 i) cj c0
            (by rw [← hj, ← h0])).2 i hi
          simp only [pow_zero, one_mul] at hu
          rw [← hu]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp j)
        rw [hK] at hmem
        exact (Submodule.mem_bot R).1 hmem
      rw [h0, Finset.sum_eq_zero (fun i hi => by rw [hzero i (Finset.mem_range.1 hi), mul_zero,
        zero_smul]), zero_add]
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using each
  have hconst : ∀ k, 1 ≤ k → c k = c 1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; rfl
      · have h1 : x k = c (k + 1) • fhat R W F w α k := by
          rw [← (hx k h).2, hc (k + 1) hk, map_smul, compat k h]
        have h2 := hc k h
        have h3 : (c (k + 1) - c k) • fhat R W F w α k = 0 := by
          rw [sub_smul, ← h1, ← h2, sub_self]
        rw [← ih h]
        exact sub_eq_zero.1 (tf k h _ h3)
  exact ⟨c 1, fun k hk => by rw [hc k hk, hconst k hk]⟩

end OMA.P_arxiv_2506_09139_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09139_c2.main := by
  refine ⟨OMA.P_arxiv_2506_09139_c2.parent_main, ?_, ?_⟩
  · intro R _ _ _ W _ _ Tr F p a w hT hp ha x hx n hn
    exact OMA.P_arxiv_2506_09139_c2.nonord R W Tr F p a w hT hp ha x hx n hn
  · intro R _ _ _ W _ _ Tr F p a w α hT hp hα hind
    exact OMA.P_arxiv_2506_09139_c2.ordin R W Tr F p a w α hT hp hα hind
