import OMAStatements.S_mo_258285_c2
import Mathlib

namespace WeilDeg1
open OMA.S_mo_258285_c2 Set MeasureTheory

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ι → Set E}
    {ω : E → E →L[ℝ] ℝ} {f : ι → E → ℝ}

private lemma const (hU : ∀ i, IsOpen (U i)) (hc : ∀ i j, IsPreconnected (U i ∩ U j))
    (hf : ∀ i, ∀ x ∈ U i, HasFDerivAt (f i) (ω x) x) (i j : ι) :
    ∃ c : ℝ, ∀ x ∈ U i ∩ U j, f i x - f j x = c := by
  have hd : ∀ x ∈ U i ∩ U j, HasFDerivAt (fun x => f i x - f j x) (0 : E →L[ℝ] ℝ) x := by
    intro x hx
    have := (hf i x hx.1).sub (hf j x hx.2)
    rw [sub_self] at this; exact this
  exact ((hU i).inter (hU j)).exists_is_const_of_fderiv_eq_zero (hc i j)
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).fderiv)

private lemma exsub {γ : ℝ → E} (hU : ∀ i, IsOpen (U i)) (hγ : ContinuousOn γ (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) (⋃ i, U i)) : ∃ m t i, Subdivides U γ m t i := by
  have hc : Continuous fun s : Icc (0:ℝ) 1 => γ s := continuousOn_iff_continuous_domRestrict.1 hγ
  obtain ⟨t, h0, hmono, ⟨m, hm1⟩, hi⟩ := exists_monotone_Icc_subset_open_cover_Icc (zero_le_one (α := ℝ))
    (c := fun i => (fun s : Icc (0:ℝ) 1 => γ s) ⁻¹' U i) (fun i => (hU i).preimage hc)
    (fun s _ => by
      obtain ⟨i, h⟩ := mem_iUnion.1 (hm s.2)
      exact mem_iUnion.2 ⟨i, h⟩)
  choose i hi using hi
  refine ⟨m, fun k => t k, fun k => if k < m then i k else i 0, fun a b h => hmono h, by simpa using h0,
    hm1 m le_rfl, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | h <;> simp [*]
  · intro k hk s hs
    simp only [hk, if_true]
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨(t k).2.1.trans hs.1, hs.2.trans (t (k + 1)).2.2⟩
    exact hi k (show (⟨s, hs'⟩ : Icc (0:ℝ) 1) ∈ Icc (t k) (t (k + 1)) from ⟨hs.1, hs.2⟩)

private lemma tri {m : ℕ} {t : ℕ → ℝ} {i : ℕ → ι} {γ : ℝ → E} (h : Subdivides U γ m t i) (hγ : γ 0 = γ 1)
    {k : ℕ} (hk : k < m) : γ (t (k + 1)) ∈ U (i k) ∩ U (i (k + 1)) := by
  obtain ⟨hmono, h0, h1, hcl, hmap⟩ := h
  refine ⟨hmap k hk ⟨hmono (Nat.le_succ k), le_rfl⟩, ?_⟩
  rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
  · exact hmap (k + 1) h ⟨le_rfl, hmono (Nat.le_succ _)⟩
  · have h : k + 1 = m := h
    rw [h, hcl, h1, ← hγ]
    have := hmap 0 (by omega) ⟨le_rfl, hmono (Nat.le_succ 0)⟩
    rwa [h0] at this

private lemma integ {γ γ' : ℝ → E} (hω : ContinuousOn ω (⋃ i, U i))
    (hf : ∀ i, ∀ x ∈ U i, HasFDerivAt (f i) (ω x) x)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' s) (Icc 0 1) s) (hc' : ContinuousOn γ' (Icc 0 1))
    (hm : MapsTo γ (Icc 0 1) (⋃ i, U i)) (hγ : γ 0 = γ 1) {c : ι → ι → ℝ}
    (hc : ∀ i j, ∀ x ∈ U i ∩ U j, f i x - f j x = c i j) {m : ℕ} {t : ℕ → ℝ} {i : ℕ → ι}
    (h : Subdivides U γ m t i) :
    ∫ s in (0 : ℝ)..1, ω (γ s) (γ' s) = ∑ k ∈ Finset.range m, c (i k) (i (k + 1)) := by
  have hγc : ContinuousOn γ (Icc 0 1) := fun s hs => (hd s hs).continuousWithinAt
  have hcont : ContinuousOn (fun s => ω (γ s) (γ' s)) (Icc 0 1) := (hω.comp hγc hm).clm_apply hc'
  have htri := fun k (hk : k < m) => tri h hγ hk
  obtain ⟨hmono, h0, h1, hcl, hmap⟩ := h
  have hsub : ∀ k < m, Icc (t k) (t (k + 1)) ⊆ Icc 0 1 := fun k hk =>
    Icc_subset_Icc (h0 ▸ hmono (Nat.zero_le k)) (h1 ▸ hmono (Nat.succ_le_of_lt hk))
  have hint : ∀ k < m, IntervalIntegrable (fun s => ω (γ s) (γ' s)) volume (t k) (t (k + 1)) := fun k hk =>
    (by rw [uIcc_of_le (hmono (Nat.le_succ k))]; exact hcont.mono (hsub k hk) : ContinuousOn _ _).intervalIntegrable
  have hpiece : ∀ k < m, ∫ s in (t k)..(t (k + 1)), ω (γ s) (γ' s) = f (i k) (γ (t (k + 1))) - f (i k) (γ (t k)) := by
    intro k hk
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => f (i k) (γ s)) (hmono (Nat.le_succ k)) ?_ ?_ (hint k hk)
    · intro s hs
      exact ((hf _ _ (hmap k hk hs)).continuousAt).comp_continuousWithinAt
        ((hγc.mono (hsub k hk)) s hs)
    · intro s hs
      have hs1 := Ioo_subset_Icc_self hs
      have hs2 := hsub k hk hs1
      have hs3 : Icc (0:ℝ) 1 ∈ nhds s := Icc_mem_nhds ((hsub k hk ⟨le_rfl, hs1.1.trans hs1.2⟩).1.trans_lt hs.1)
        (hs.2.trans_le (hsub k hk ⟨hs1.1.trans hs1.2, le_rfl⟩).2)
      exact (hf _ _ (hmap k hk hs1)).comp_hasDerivAt s ((hd s hs2).hasDerivAt hs3)
  rw [← h0, ← h1, ← intervalIntegral.sum_integral_adjacent_intervals hint]
  rw [Finset.sum_congr rfl fun k hk => hpiece k (Finset.mem_range.1 hk)]
  have e : ∀ k ∈ Finset.range m, f (i k) (γ (t (k + 1))) - f (i k) (γ (t k)) =
      c (i k) (i (k + 1)) + (f (i (k + 1)) (γ (t (k + 1))) - f (i k) (γ (t k))) := by
    intro k hk
    rw [← hc _ _ _ (htri k (Finset.mem_range.1 hk))]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_range_sub (fun k => f (i k) (γ (t k))),
    hcl, h0, h1, hγ]
  simp

end WeilDeg1

open OMA.S_mo_258285_c2 WeilDeg1 in
theorem OMA.solution : type_of% @OMA.S_mo_258285_c2.main := by
  intro E ι _ _ U ω f hU hp hω hf
  choose c hc using const hU hp hf
  refine ⟨c, hc, ?_, fun γ γ' hd hc' hm hγ => ?_⟩
  · rintro i j k ⟨x, ⟨h1, h2⟩, h3⟩
    rw [← hc i j x ⟨h1, h2⟩, ← hc j k x ⟨h2, h3⟩, ← hc i k x ⟨h1, h3⟩]; ring
  · have hex := exsub hU (fun s hs => (hd s hs).continuousWithinAt) hm
    refine ⟨hex, fun m t i h => integ hω hf hd hc' hm hγ hc h, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨m, t, i, h⟩ := hex
    rw [integ hω hf hd hc' hm hγ hc h,
      Finset.sum_congr rfl fun k hk => ha _ _ ⟨_, tri h hγ (Finset.mem_range.1 hk)⟩,
      Finset.sum_range_sub' (fun k => a (i k)), h.2.2.2.1, sub_self]
