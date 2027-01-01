import OMAStatements.S_mo_312044_c2
import Mathlib

namespace X4_312044
open OMA.S_mo_312044_c2 Filter Topology

theorem exists_word {G : Type} [Group G] {S : Finset G} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ w : List G, w.length = wordLength S g ∧ (∀ x ∈ w, x ∈ S) ∧ w.prod = g := by
  have hne : {n | ∃ w : List G, w.length = n ∧ (∀ x ∈ w, x ∈ S) ∧ w.prod = g}.Nonempty := by
    have hg : g ∈ (Subgroup.closure (S : Set G)).toSubmonoid := by rw [hc]; trivial
    rw [Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hg
    refine ⟨l.length, l, rfl, fun x hx => ?_, hp⟩
    rcases hl x hx with h | h
    · exact h
    · simpa using hs _ h
  exact Nat.sInf_mem hne

theorem wl_mul {G : Type} [Group G] {S : Finset G} (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hc : Subgroup.closure (S : Set G) = ⊤) (g h : G) : wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨w, h1, h2, h3⟩ := exists_word hs hc g
  obtain ⟨v, k1, k2, k3⟩ := exists_word hs hc h
  refine Nat.sInf_le ⟨w ++ v, by simp [h1, k1], fun x hx => ?_, by simp [h3, k3]⟩
  rcases List.mem_append.1 hx with h | h
  exacts [h2 x h, k2 x h]

theorem red {G : Type} [Group G] (S : Finset G) (C lam : ℝ) (φ : Additive G →+ ℝ)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hc : Subgroup.closure (S : Set G) = ⊤) (hC : 1 < C) (hl : 1 < lam)
    (hg : ∀ n : ℕ, lam ^ n / C ≤ ((sphere S n).ncard : ℝ) ∧ ((sphere S n).ncard : ℝ) ≤ C * lam ^ n)
    (δ : ℝ) (hδ : 0 < δ) (hk : ∀ g : G, ∃ k : ℤ, φ (Additive.ofMul g) = k * δ)
    (hker : Tendsto (proportion S {g : G | φ (Additive.ofMul g) = 0}) atTop (𝓝 0)) (M : ℝ) :
    Tendsto (proportion S {g : G | φ (Additive.ofMul g) ∈ Set.Icc (-M) M}) atTop (𝓝 0) := by
  classical
  have hpos : ∀ n, 0 < ((sphere S n).ncard : ℝ) := fun n => lt_of_lt_of_le (by positivity) (hg n).1
  have hfin : ∀ n, (sphere S n).Finite := fun n => Set.finite_of_ncard_pos (by exact_mod_cast hpos n)
  have hrep : ∀ k : ℤ, ∃ h : G, (∃ g : G, φ (Additive.ofMul g) = k * δ) → φ (Additive.ofMul h) = k * δ := by
    intro k
    by_cases h : ∃ g : G, φ (Additive.ofMul g) = k * δ
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose r hr using hrep
  let K : Finset ℤ := Finset.Icc (-⌈M / δ⌉) ⌈M / δ⌉
  let c : ℕ := K.sup fun k => max (wordLength S (r k)) (wordLength S (r k)⁻¹)
  let ker : Set G := {g : G | φ (Additive.ofMul g) = 0}
  have hsub : ∀ n, {g : G | φ (Additive.ofMul g) ∈ Set.Icc (-M) M} ∩ sphere S n ⊆
      ⋃ q ∈ K ×ˢ Finset.range (2 * c + 1), (fun g => g * r q.1) '' (ker ∩ sphere S (n + q.2 - c)) := by
    rintro n g ⟨hgM, hgn⟩
    obtain ⟨k, hk'⟩ := hk g
    have hrk := hr k ⟨g, hk'⟩
    have hkK : k ∈ K := by
      simp only [Set.mem_ofPred_eq, hk', Set.mem_Icc] at hgM
      have h1 : (k : ℝ) ≤ M / δ := (le_div_iff₀ hδ).2 hgM.2
      have h2 : -(M / δ) ≤ (k : ℝ) := by rw [← neg_div]; exact (div_le_iff₀ hδ).2 hgM.1
      have h3 := Int.le_ceil (M / δ)
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have : ((-⌈M / δ⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
        exact_mod_cast this
      · exact_mod_cast h1.trans h3
    have hcb : max (wordLength S (r k)) (wordLength S (r k)⁻¹) ≤ c :=
      Finset.le_sup (f := fun k => max (wordLength S (r k)) (wordLength S (r k)⁻¹)) hkK
    have hgn' : wordLength S g = n := hgn
    have b1 := wl_mul hs hc g (r k)⁻¹
    have b2 := wl_mul hs hc (g * (r k)⁻¹) (r k)
    rw [inv_mul_cancel_right] at b2
    have b3 := le_max_left (wordLength S (r k)) (wordLength S (r k)⁻¹)
    have b4 := le_max_right (wordLength S (r k)) (wordLength S (r k)⁻¹)
    set m := wordLength S (g * (r k)⁻¹) with hm
    refine Set.mem_iUnion₂.2 ⟨(k, m + c - n), Finset.mem_product.2 ⟨hkK, Finset.mem_range.2 (by omega)⟩,
      g * (r k)⁻¹, ⟨?_, ?_⟩, inv_mul_cancel_right _ _⟩
    · show φ (Additive.ofMul (g * (r k)⁻¹)) = 0
      rw [ofMul_mul, ofMul_inv, map_add, map_neg, hk', hrk, add_neg_cancel]
    · show wordLength S (g * (r k)⁻¹) = n + (m + c - n) - c
      omega
  have hbd : ∀ n, proportion S {g : G | φ (Additive.ofMul g) ∈ Set.Icc (-M) M} n ≤
      ∑ q ∈ K ×ˢ Finset.range (2 * c + 1), C ^ 2 * lam ^ c * proportion S ker (n + q.2 - c) := by
    intro n
    have h1 : (({g : G | φ (Additive.ofMul g) ∈ Set.Icc (-M) M} ∩ sphere S n).ncard : ℝ) ≤
        ∑ q ∈ K ×ˢ Finset.range (2 * c + 1), ((ker ∩ sphere S (n + q.2 - c)).ncard : ℝ) := by
      have hf : ∀ q ∈ K ×ˢ Finset.range (2 * c + 1),
          ((fun g => g * r q.1) '' (ker ∩ sphere S (n + q.2 - c))).Finite :=
        fun q _ => ((hfin _).subset Set.inter_subset_right).image _
      have h2 := Set.ncard_le_ncard (hsub n) (Set.Finite.biUnion (Finset.finite_toSet _) hf)
      have h3 := h2.trans (Finset.set_ncard_biUnion_le _ _)
      refine (Nat.cast_le.2 h3).trans ?_
      push_cast
      refine Finset.sum_le_sum fun q _ => ?_
      exact_mod_cast Set.ncard_image_le ((hfin _).subset Set.inter_subset_right)
    rw [proportion, div_le_iff₀ (hpos n), Finset.sum_mul]
    refine h1.trans (Finset.sum_le_sum fun q hq => ?_)
    have hq2 := Finset.mem_range.1 (Finset.mem_product.1 hq).2
    set m := n + q.2 - c with hm
    have h4 : ((sphere S m).ncard : ℝ) ≤ C ^ 2 * lam ^ c * (sphere S n).ncard := by
      have h5 : lam ^ m ≤ lam ^ c * lam ^ n := by
        rw [← pow_add]; exact pow_le_pow_right₀ hl.le (by omega)
      have h6 : lam ^ n ≤ C * (sphere S n).ncard := by
        have := (hg n).1
        rwa [div_le_iff₀ (by linarith), mul_comm] at this
      calc ((sphere S m).ncard : ℝ) ≤ C * lam ^ m := (hg m).2
        _ ≤ C * (lam ^ c * (C * (sphere S n).ncard)) := by gcongr; exact h5.trans (by gcongr)
        _ = _ := by ring
    have h7 : ((ker ∩ sphere S m).ncard : ℝ) = proportion S ker m * (sphere S m).ncard :=
      (div_mul_cancel₀ _ (hpos m).ne').symm
    have h8 : 0 ≤ proportion S ker m := by unfold proportion; positivity
    rw [h7]
    calc proportion S ker m * (sphere S m).ncard ≤ proportion S ker m * (C ^ 2 * lam ^ c * (sphere S n).ncard) := by gcongr
      _ = _ := by ring
  refine squeeze_zero (fun n => by unfold proportion; positivity) hbd ?_
  have : Tendsto (fun n => ∑ q ∈ K ×ˢ Finset.range (2 * c + 1), C ^ 2 * lam ^ c * proportion S ker (n + q.2 - c)) atTop
      (𝓝 (∑ q ∈ K ×ˢ Finset.range (2 * c + 1), C ^ 2 * lam ^ c * 0)) := by
    refine tendsto_finsetSum _ fun q _ => Tendsto.const_mul _ (hker.comp ?_)
    refine tendsto_atTop_atTop.2 fun b => ⟨b + c, fun n hn => ?_⟩
    omega
  simpa using this

end X4_312044

open X4_312044 OMA.S_mo_312044_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_312044_c2.main := by
  intro G _ S C lam φ hs hc hC hl hg
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, hk⟩
    refine ⟨fun h => ?_, fun h M _ => red S C lam φ hs hc hC hl hg δ hδ hk h M⟩
    have := h 0 le_rfl
    simpa [le_antisymm_iff, and_comm] using this
  · rintro rfl M n hM
    have hpos : 0 < ((sphere S n).ncard : ℝ) := lt_of_lt_of_le (by positivity) (hg n).1
    have : {g : G | (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Set.Icc (-M) M} = Set.univ := by
      ext g; simp [hM]
    rw [proportion, this, Set.univ_inter, div_self hpos.ne']
