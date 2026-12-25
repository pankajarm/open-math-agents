import OMAStatements.S_arxiv_2004_04407
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2004_04407

lemma pair_cast {n : ℕ} (v a : Fin n → ℤ) : ((pair v a : ℤ) : ℝ) = pairR v (fun i => (a i : ℝ)) := by
  simp [pair, pairR]

lemma attain {n : ℕ} (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) (a : Fin n → ℤ) :
    ∃ v, IsVertex V v ∧ dualNorm V hV a = pair v a := by
  classical
  let P : (Fin n → ℤ) → Polynomial ℝ := fun u => ∑ i : Fin n, Polynomial.monomial (i : ℕ) (u i : ℝ)
  have Pinj : ∀ u v, P u = P v → u = v := by
    intro u v h
    funext j
    have := congrArg (fun p => Polynomial.coeff p (j : ℕ)) h
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] at this
    simpa using this
  let bad : Finset ℝ := (V ×ˢ V).biUnion (fun q => (P q.1 - P q.2).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let w : Fin n → ℝ := fun i => t ^ (i : ℕ)
  have ev : ∀ u, (P u).eval t = pairR u w := by
    intro u
    simp [P, pairR, w, Polynomial.eval_finset_sum]
  have winj : ∀ u ∈ V, ∀ v ∈ V, pairR u w = pairR v w → u = v := by
    intro u hu v hv h
    by_contra hne
    apply ht
    refine Finset.mem_biUnion.2 ⟨(u, v), Finset.mem_product.2 ⟨hu, hv⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots]
    · simp [Polynomial.IsRoot, ev, h]
    · exact sub_ne_zero.2 (fun e => hne (Pinj _ _ e))
  obtain ⟨v0, hv0, h0⟩ := Finset.exists_mem_eq_sup' hV (fun v => pair v a)
  let F := V.filter (fun u => pair u a = dualNorm V hV a)
  have hF : F.Nonempty := ⟨v0, Finset.mem_filter.2 ⟨hv0, h0.symm⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image F (fun u => pairR u w) hF
  rw [Finset.mem_filter] at hv
  refine ⟨v, ⟨hv.1, ?_⟩, hv.2.symm⟩
  let S : ℝ := ∑ u ∈ V, |pairR u w|
  have hS : ∀ u ∈ V, |pairR u w| ≤ S := fun u hu =>
    Finset.single_le_sum (f := fun u => |pairR u w|) (fun _ _ => abs_nonneg _) hu
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let M : ℝ := 2 * S + 1
  refine ⟨fun i => M * (a i : ℝ) + w i, ?_⟩
  have split : ∀ u, pairR u (fun i => M * (a i : ℝ) + w i) = M * (pair u a : ℝ) + pairR u w := by
    intro u
    rw [pair_cast]
    simp only [pairR, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  intro u hu hne
  rw [split, split]
  have hle : pair u a ≤ dualNorm V hV a := Finset.le_sup' (fun v => pair v a) hu
  rcases lt_or_eq_of_le hle with h | h
  · have h1 : pair u a + 1 ≤ pair v a := by omega
    have h2 : (pair u a : ℝ) + 1 ≤ (pair v a : ℝ) := by exact_mod_cast h1
    have h3 := abs_le.1 (hS u hu)
    have h4 := abs_le.1 (hS v hv.1)
    have h5 : M * ((pair u a : ℝ) + 1) ≤ M * (pair v a : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by simp only [M]; linarith)
    simp only [M] at h5 ⊢
    nlinarith [h3.2, h4.1]
  · have huF : u ∈ F := Finset.mem_filter.2 ⟨hu, h⟩
    have h1 := hmax u huF
    have h2 : pairR u w ≠ pairR v w := fun e => hne (winj u hu v hv.1 e)
    rw [h, ← hv.2]
    have := lt_of_le_of_ne h1 h2
    linarith

lemma intform {n : ℕ} (V : Finset (Fin n → ℤ)) (v : Fin n → ℤ) (h : IsVertex V v) :
    ∃ a : Fin n → ℤ, ∀ u ∈ V, u ≠ v → pair u a + 1 ≤ pair v a := by
  classical
  obtain ⟨hv, x, hx⟩ := h
  have key : ∀ u ∈ V, ∀ᶠ K : ℝ in Filter.atTop, u ≠ v → pair u (fun i => ⌊K * x i⌋) + 1 ≤ pair v (fun i => ⌊K * x i⌋) := by
    intro u hu
    by_cases hne : u = v
    · exact Filter.Eventually.of_forall (fun _ h => absurd hne h)
    have hd : 0 < pairR v x - pairR u x := by linarith [hx u hu hne]
    let E : ℝ := ∑ i, |(v i : ℝ) - u i|
    filter_upwards [Filter.eventually_gt_atTop (E / (pairR v x - pairR u x))] with K hK
    intro _
    rw [div_lt_iff₀ hd] at hK
    have est : K * (pairR v x - pairR u x) - E ≤ (pair v (fun i => ⌊K * x i⌋) : ℝ) - (pair u (fun i => ⌊K * x i⌋) : ℝ) := by
      rw [pair_cast, pair_cast]
      simp only [pairR, E, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      have f1 := Int.floor_le (K * x i)
      have f2 := Int.lt_floor_add_one (K * x i)
      have g : |((v i : ℝ) - u i) * ((⌊K * x i⌋ : ℝ) - K * x i)| ≤ |(v i : ℝ) - u i| := by
        rw [abs_mul]
        apply mul_le_of_le_one_right (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith
      have := (abs_le.1 g).1
      nlinarith [this]
    have : (pair u (fun i => ⌊K * x i⌋) : ℝ) < (pair v (fun i => ⌊K * x i⌋) : ℝ) := by linarith
    have : pair u (fun i => ⌊K * x i⌋) < pair v (fun i => ⌊K * x i⌋) := by exact_mod_cast this
    omega
  obtain ⟨K, hK⟩ := ((Filter.eventually_all_finset V).2 key).exists
  exact ⟨_, hK⟩

lemma additive {n : ℕ} (V : Finset (Fin n → ℤ)) (hV : V.Nonempty)
    (H : ∀ a b, dualNorm V hV (a + b) ≡ dualNorm V hV a + dualNorm V hV b [ZMOD 2])
    (v : Fin n → ℤ) (hv : IsVertex V v) (b : Fin n → ℤ) : dualNorm V hV b ≡ pair v b [ZMOD 2] := by
  obtain ⟨a, ha⟩ := intform V v hv
  have padd : ∀ (u : Fin n → ℤ) (k : ℤ) (c : Fin n → ℤ), pair u (k • a + c) = k * pair u a + pair u c := by
    intro u k c
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp; ring)
  let S : ℤ := ∑ u ∈ V, |pair u b|
  have hS : ∀ u ∈ V, |pair u b| ≤ S := fun u hu =>
    Finset.single_le_sum (f := fun u => |pair u b|) (fun _ _ => abs_nonneg _) hu
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let k : ℤ := 2 * S + 1
  have big : ∀ c : Fin n → ℤ, (∀ u ∈ V, |pair u c| ≤ S) → dualNorm V hV (k • a + c) = k * pair v a + pair v c := by
    intro c hc
    rw [← padd]
    apply le_antisymm
    · apply Finset.sup'_le
      intro u hu
      by_cases hne : u = v
      · rw [hne]
      rw [padd, padd]
      have h1 := ha u hu hne
      have h2 : k * (pair u a + 1) ≤ k * pair v a := mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 := abs_le.1 (hc u hu)
      have h4 := abs_le.1 (hc v hv.1)
      simp only [k] at h2 ⊢
      nlinarith [h3.2, h4.1]
    · exact Finset.le_sup' (fun u => pair u (k • a + c)) hv.1
  have z : ∀ u : Fin n → ℤ, pair u 0 = 0 := fun u => by simp [pair]
  have h1 := big b hS
  have h2 := big 0 (fun u _ => by rw [z]; simpa using hS0)
  rw [add_zero, z, add_zero] at h2
  have h3 := H (k • a) b
  rw [h1, h2] at h3
  exact (Int.ModEq.add_left_cancel' _ h3).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_04407.main := by
  intro n V hV
  open OMA.S_arxiv_2004_04407 in
  have two : (∀ v w, IsVertex V v → IsVertex V w → ∀ i, v i ≡ w i [ZMOD 2]) →
      ∀ v, IsVertex V v → ∀ a, dualNorm V hV a ≡ pair v a [ZMOD 2] := by
    intro h v hv a
    obtain ⟨u, hu, e⟩ := OMA_H_S.attain V hV a
    rw [e]
    unfold pair
    exact Int.ModEq.sum (fun i _ => (h u v hu hv i).mul_right _)
  refine ⟨⟨?_, ?_⟩, two, OMA_H_S.attain V hV⟩
  · intro h a b
    obtain ⟨v, hv, _⟩ := OMA_H_S.attain V hV 0
    refine (two h v hv (a + b)).trans ?_
    have e : OMA.S_arxiv_2004_04407.pair v (a + b) = OMA.S_arxiv_2004_04407.pair v a + OMA.S_arxiv_2004_04407.pair v b := by
      simp only [OMA.S_arxiv_2004_04407.pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [e]
    exact ((two h v hv a).add (two h v hv b)).symm
  · intro H v w hv hw i
    have h1 := (OMA_H_S.additive V hV H v hv (Pi.single i 1)).symm.trans (OMA_H_S.additive V hV H w hw (Pi.single i 1))
    have e : ∀ u : Fin n → ℤ, OMA.S_arxiv_2004_04407.pair u (Pi.single i 1) = u i := by
      intro u
      simp [OMA.S_arxiv_2004_04407.pair, Pi.single_apply]
    rwa [e, e] at h1
