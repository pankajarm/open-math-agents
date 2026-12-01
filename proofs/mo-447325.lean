import OMAStatements.S_mo_447325
import Mathlib

namespace W447

open OMA.S_mo_447325

noncomputable def wt (s r : ℝ) : ℝ := 1 / |s - r|

noncomputable def psiT (T : Finset ℝ) (g : ℝ →₀ ℝ) : ℝ :=
  ∑ s ∈ T, ∑ r ∈ T, wt s r * min (g s) (g r)

noncomputable def psi (g : ℝ →₀ ℝ) : ℝ := psiT g.support g

lemma wt_nonneg (s r : ℝ) : 0 ≤ wt s r := by unfold wt; positivity

lemma psiT_eq (g : ℝ →₀ ℝ) (hg : ∀ s, 0 ≤ g s) (T : Finset ℝ) (hT : g.support ⊆ T) :
    psiT T g = psi g := by
  have hz : ∀ s r, (s ∉ g.support ∨ r ∉ g.support) → wt s r * min (g s) (g r) = 0 := by
    intro s r h
    rcases h with h | h
    · rw [Finsupp.notMem_support_iff] at h
      rw [h, min_eq_left (hg r), mul_zero]
    · rw [Finsupp.notMem_support_iff] at h
      rw [h, min_eq_right (hg s), mul_zero]
  unfold psi psiT
  symm
  rw [Finset.sum_subset hT (fun s _ hs => Finset.sum_eq_zero (fun r _ => hz s r (Or.inl hs)))]
  · apply Finset.sum_congr rfl
    intro s _
    exact Finset.sum_subset hT (fun r _ hr => hz s r (Or.inr hr))

lemma psiT_nonneg (g : ℝ →₀ ℝ) (hg : ∀ s, 0 ≤ g s) (T : Finset ℝ) : 0 ≤ psiT T g := by
  unfold psiT
  apply Finset.sum_nonneg; intro s _
  apply Finset.sum_nonneg; intro r _
  exact mul_nonneg (wt_nonneg s r) (le_min (hg s) (hg r))

lemma psi_nonneg (g : ℝ →₀ ℝ) (hg : ∀ s, 0 ≤ g s) : 0 ≤ psi g := psiT_nonneg g hg _

lemma psi_add (g k : ℝ →₀ ℝ) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s) :
    psi g + psi k ≤ psi (g + k) := by
  have hgk : ∀ s, 0 ≤ (g + k) s := fun s => by simp only [Finsupp.coe_add, Pi.add_apply]; linarith [hg s, hk s]
  set T := g.support ∪ k.support
  rw [← psiT_eq g hg T Finset.subset_union_left, ← psiT_eq k hk T Finset.subset_union_right,
    ← psiT_eq (g + k) hgk T Finsupp.support_add]
  unfold psiT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro r _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg s r)
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact min_add_min_le_min_add_add

lemma psi_smul (g : ℝ →₀ ℝ) (hg : ∀ s, 0 ≤ g s) (a : ℝ) (ha : 0 ≤ a) :
    psi (a • g) = a * psi g := by
  have hag : ∀ s, 0 ≤ (a • g) s := fun s => by
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ha (hg s)
  rw [← psiT_eq (a • g) hag g.support Finsupp.support_smul]
  unfold psi psiT
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_min_of_nonneg _ _ ha]
  ring

def Mem (v : ExampleSpace) : Prop := 0 ≤ v.1 ∧ (∀ s, 0 ≤ v.2 s) ∧ v.1 ≤ psi v.2

noncomputable def C0 : Cone ExampleSpace where
  carrier := {v | Mem v}
  zero_mem := by
    refine ⟨le_rfl, fun s => by simp, ?_⟩
    simp [psi, psiT]
  add_mem := by
    intro x y hx hy
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨by simp only [Prod.fst_add]; linarith, fun s => ?_, ?_⟩
    · simp only [Prod.snd_add, Finsupp.coe_add, Pi.add_apply]; linarith [hx2 s, hy2 s]
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [psi_add x.2 y.2 hx2 hy2]
  smul_mem := by
    intro a x ha hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    refine ⟨by simp only [Prod.smul_fst, smul_eq_mul]; exact mul_nonneg ha hx1, fun s => ?_, ?_⟩
    · simp only [Prod.smul_snd, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg ha (hx2 s)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [psi_smul x.2 hx2 a ha]
      exact mul_le_mul_of_nonneg_left hx3 ha
  pointed := by
    intro x hx hnx
    obtain ⟨hx1, hx2, -⟩ := hx
    obtain ⟨hn1, hn2, -⟩ := hnx
    ext s
    · simp only [Prod.fst_neg] at hn1; simp; linarith
    · have := hn2 s
      simp only [Prod.snd_neg, Finsupp.coe_neg, Pi.neg_apply] at this
      simp; linarith [hx2 s]

lemma arch_aux (a b : ℝ) (h : ∀ n : ℕ, 0 ≤ a + (n : ℝ) * b) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  obtain ⟨n, hn⟩ := exists_nat_gt (a / -b)
  have h1 := h n
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith

lemma C0_regular : Regular C0 := by
  constructor
  · intro x y hxy
    have hy : Mem y := by
      have := hxy 0
      simp only [Nat.cast_zero, zero_smul, add_zero] at this
      exact this
    obtain ⟨hy1, hy2, hy3⟩ := hy
    have hn : ∀ n : ℕ, Mem (y + (n : ℝ) • x) := hxy
    have hx1 : 0 ≤ x.1 := arch_aux y.1 x.1 (fun n => by
      have := (hn n).1; simpa using this)
    have hx2 : ∀ s, 0 ≤ x.2 s := fun s => arch_aux (y.2 s) (x.2 s) (fun n => by
      have := (hn n).2.1 s; simpa using this)
    refine ⟨hx1, hx2, ?_⟩
    by_contra hlt
    push Not at hlt
    set T := y.2.support ∪ x.2.support
    set K := ∑ s ∈ T, ∑ r ∈ T, wt s r * max (y.2 s) (y.2 r)
    have hbound : ∀ n : ℕ, y.1 + (n : ℝ) * x.1 ≤ K + (n : ℝ) * psi x.2 := by
      intro n
      have h3 := (hn n).2.2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e1 : (y + (n : ℝ) • x).1 = y.1 + (n : ℝ) * x.1 := by simp
      have e2 : (y + (n : ℝ) • x).2 = y.2 + (n : ℝ) • x.2 := by simp
      rw [e1, e2] at h3
      have hnn : ∀ s, 0 ≤ (y.2 + (n : ℝ) • x.2) s := fun s => by
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (hy2 s) (mul_nonneg hn0 (hx2 s))
      have hsub : (y.2 + (n : ℝ) • x.2).support ⊆ T :=
        Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
      rw [← psiT_eq _ hnn T hsub] at h3
      rw [← psiT_eq x.2 hx2 T Finset.subset_union_right]
      refine h3.trans ?_
      unfold psiT
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro s _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro r _
      have hw := wt_nonneg s r
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have key : min (y.2 s + n * x.2 s) (y.2 r + n * x.2 r) ≤
          max (y.2 s) (y.2 r) + n * min (x.2 s) (x.2 r) := by
        rcases le_total (x.2 s) (x.2 r) with h | h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by linarith [le_max_left (y.2 s) (y.2 r)])
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by linarith [le_max_right (y.2 s) (y.2 r)])
      calc wt s r * min (y.2 s + n * x.2 s) (y.2 r + n * x.2 r)
          ≤ wt s r * (max (y.2 s) (y.2 r) + n * min (x.2 s) (x.2 r)) :=
            mul_le_mul_of_nonneg_left key hw
        _ = _ := by ring
    obtain ⟨n, hn'⟩ := exists_nat_gt ((K - y.1) / (x.1 - psi x.2))
    rw [div_lt_iff₀ (by linarith)] at hn'
    have := hbound n
    nlinarith
  · intro x hx
    have h1 : x.1 = 0 := by
      have := hx (LinearMap.fst ℝ ℝ (ℝ →₀ ℝ)) (fun v hv => hv.1)
      simpa using this
    have h2 : ∀ s, x.2 s = 0 := by
      intro s
      have := hx ((Finsupp.lapply s).comp (LinearMap.snd ℝ ℝ (ℝ →₀ ℝ))) (fun v hv => by
        simpa using hv.2.1 s)
      simpa using this
    ext s
    · simpa using h1
    · simpa using h2 s

lemma C0_not_det : ¬ Determines C0 := by
  intro hD
  have hmem := hD ((1 : ℝ), (0 : ℝ →₀ ℝ)) ?_
  · have h3 := hmem.2.2
    simp [psi, psiT] at h3
    linarith
  intro f hf
  set a := f ((1 : ℝ), (0 : ℝ →₀ ℝ))
  set h : ℝ → ℝ := fun s => f ((0 : ℝ), Finsupp.single s 1)
  by_contra ha
  push Not at ha
  have pair : ∀ s r : ℝ, s ≠ r → 0 ≤ (1 / |s - r| + 1 / |s - r|) * a + h s + h r := by
    intro s r hsr
    set c := 1 / |s - r| + 1 / |s - r|
    have hv : Mem (c, Finsupp.single s 1 + Finsupp.single r 1) := by
      have hnn : ∀ t, 0 ≤ ((Finsupp.single s (1 : ℝ) + Finsupp.single r (1 : ℝ) : ℝ →₀ ℝ) t) := fun t => by
        simp only [Finsupp.coe_add, Pi.add_apply]
        exact add_nonneg (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
          (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
      refine ⟨by positivity, hnn, ?_⟩
      have hsub : (Finsupp.single s (1 : ℝ) + Finsupp.single r 1).support ⊆ {s, r} := by
        refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
        · exact Finsupp.support_single_subset.trans (by simp)
        · exact Finsupp.support_single_subset.trans (by simp)
      rw [← psiT_eq _ hnn {s, r} hsub]
      unfold psiT wt
      rw [Finset.sum_pair hsr, Finset.sum_pair hsr, Finset.sum_pair hsr]
      have hrs : r ≠ s := hsr.symm
      simp [hsr, hrs, abs_sub_comm r s, c]
    have e : (c, Finsupp.single s (1 : ℝ) + Finsupp.single r 1) =
        c • ((1 : ℝ), (0 : ℝ →₀ ℝ)) + ((0 : ℝ), Finsupp.single s 1) + ((0 : ℝ), Finsupp.single r 1) := by
      ext t
      · simp
      · simp
    have := hf _ hv
    rw [e, map_add, map_add, map_smul, smul_eq_mul] at this
    exact this
  set A : ℕ → Set ℝ := fun N => {s | h s ≤ N ∧ |s| ≤ N}
  have hU : (⋃ N, A N) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    obtain ⟨N, hN⟩ := exists_nat_ge (max (h s) |s|)
    exact Set.mem_iUnion.2 ⟨N, (le_max_left _ _).trans hN, (le_max_right _ _).trans hN⟩
  obtain ⟨N, hN⟩ : ∃ N, (A N).Infinite := by
    by_contra hc
    push Not at hc
    apply Cardinal.not_countable_real
    rw [← hU]
    exact Set.countable_iUnion (fun N => (hc N).countable)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set δ := -a / ((N : ℝ) + 1) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hN1
  obtain ⟨s, hs, r, hr, hsr, hfl⟩ := hN.exists_ne_map_eq_of_mapsTo
    (f := fun t : ℝ => ⌊t / δ⌋) (t := Set.Icc ⌊-(N : ℝ) / δ⌋ ⌊(N : ℝ) / δ⌋)
    (by
      intro t ht
      have h1 := (abs_le.1 ht.2)
      constructor
      · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδpos.le)
      · exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hδpos.le))
    (Set.finite_Icc _ _)
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  have hd : |s - r| < δ := by
    have : s / δ - r / δ = (s - r) / δ := by ring
    rw [this, abs_div, abs_of_pos hδpos, div_lt_one hδpos] at hlt
    exact hlt
  have hdpos : 0 < |s - r| := abs_pos.2 (sub_ne_zero.2 hsr)
  have hp := pair s r hsr
  have hhs : h s ≤ N := hs.1
  have hhr : h r ≤ N := hr.1
  set d := |s - r|
  have e2 : (1 / d + 1 / d) * a * d = 2 * a := by field_simp; ring
  have hmul : 0 ≤ ((1 / d + 1 / d) * a + h s + h r) * d := mul_nonneg hp hdpos.le
  have hδ' : δ * ((N : ℝ) + 1) = -a := by rw [hδ]; field_simp
  nlinarith

end W447

theorem OMA.solution : type_of% @OMA.S_mo_447325.main := by
  refine ⟨?_, ⟨W447.C0, W447.C0_regular, W447.C0_not_det⟩⟩
  intro V _ _ C hD
  constructor
  · intro x y hxy
    apply hD
    intro f hf
    apply W447.arch_aux (f y) (f x)
    intro n
    have := hf _ (hxy n)
    rw [map_add, map_smul, smul_eq_mul] at this
    exact this
  · intro x hx
    have h1 : x ∈ C.carrier := hD x (fun f hf => (hx f hf).ge)
    have h2 : -x ∈ C.carrier := hD (-x) (fun f hf => by rw [map_neg, hx f hf, neg_zero])
    exact C.pointed h1 h2
