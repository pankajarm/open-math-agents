import OMAStatements.S_mo_446865
import Mathlib
-- Credit: @pankajarm

open Set Filter Topology Function
open scoped symmDiff

namespace OMA.X178W3C

section
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {A : StarSubalgebra ℂ (H →L[ℂ] H)} {Γ : A →⋆ₐ[ℂ] C(X, ℂ)}

theorem open_meagre_empty {U : Set X} (ho : IsOpen U) (hm : IsMeagre U) : U = ∅ := by
  by_contra h
  exact not_isMeagre_of_isOpen ho (nonempty_iff_ne_empty.2 h) hm

theorem eq_of_Γ (hΓ : Injective Γ) {a b : A} (h : ∀ x, Γ a x = Γ b x) : a = b :=
  hΓ (ContinuousMap.ext h)

theorem ind_mul_self (K : Set X) (x : X) :
    K.indicator (fun _ => (1 : ℂ)) x * K.indicator (fun _ => (1 : ℂ)) x
      = K.indicator (fun _ => (1 : ℂ)) x := by
  by_cases hx : x ∈ K <;> simp [indicator_of_mem, indicator_of_notMem, hx]

theorem proj_idem (hΓ : Injective Γ) (p : A) (K : Set X)
    (hp : ∀ x, Γ p x = K.indicator (fun _ => (1 : ℂ)) x) : p * p = p := by
  apply eq_of_Γ hΓ
  intro x
  rw [map_mul, ContinuousMap.mul_apply, hp, ind_mul_self]

theorem proj_star (hΓ : Injective Γ) (p : A) (K : Set X)
    (hp : ∀ x, Γ p x = K.indicator (fun _ => (1 : ℂ)) x) : star p = p := by
  apply eq_of_Γ hΓ
  intro x
  rw [map_star, ContinuousMap.star_apply, hp]
  by_cases hx : x ∈ K <;> simp [indicator_of_mem, indicator_of_notMem, hx]

theorem proj_orth (hΓ : Injective Γ) (p q : A) (K K' : Set X)
    (hp : ∀ x, Γ p x = K.indicator (fun _ => (1 : ℂ)) x)
    (hq : ∀ x, Γ q x = K'.indicator (fun _ => (1 : ℂ)) x) (hKK : K ∩ K' = ∅) : p * q = 0 := by
  apply eq_of_Γ hΓ
  intro x
  rw [map_mul, ContinuousMap.mul_apply, hp, hq, map_zero, ContinuousMap.zero_apply]
  by_cases hx : x ∈ K
  · have hx' : x ∉ K' := fun h => by
      have : x ∈ K ∩ K' := ⟨hx, h⟩
      rw [hKK] at this
      exact this
    simp [indicator_of_notMem, hx']
  · simp [indicator_of_notMem, hx]

theorem proj_sub (hΓ : Injective Γ) (p q : A) (K K' : Set X)
    (hp : ∀ x, Γ p x = K.indicator (fun _ => (1 : ℂ)) x)
    (hq : ∀ x, Γ q x = K'.indicator (fun _ => (1 : ℂ)) x) (hKK : K' ⊆ K) : p * q = q := by
  apply eq_of_Γ hΓ
  intro x
  rw [map_mul, ContinuousMap.mul_apply, hp, hq]
  by_cases hx : x ∈ K'
  · simp [indicator_of_mem, hx, hKK hx]
  · simp [indicator_of_notMem, hx]

theorem op_mul (p q : A) (v : H) :
    ((p * q : A) : H →L[ℂ] H) v = (p : H →L[ℂ] H) ((q : H →L[ℂ] H) v) := rfl

theorem inner_sa (p : A) (hs : star p = p) (v w : H) :
    inner ℂ ((p : H →L[ℂ] H) v) w = inner ℂ v ((p : H →L[ℂ] H) w) := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  congr 2
  rw [← ContinuousLinearMap.star_eq_adjoint]
  conv_rhs => rw [← hs]
  rfl

theorem norm_proj (p : A) (hs : star p = p) (hi : p * p = p) (v : H) :
    ‖(p : H →L[ℂ] H) v‖ ^ 2 = RCLike.re (inner ℂ ((p : H →L[ℂ] H) v) v) ∧
    ‖(p : H →L[ℂ] H) v‖ ≤ ‖v‖ := by
  have h1 : ‖(p : H →L[ℂ] H) v‖ ^ 2 = RCLike.re (inner ℂ ((p : H →L[ℂ] H) v) v) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sa p hs, ← op_mul, hi, inner_sa p hs v v]
  refine ⟨h1, ?_⟩
  have h2 := re_inner_le_norm (𝕜 := ℂ) ((p : H →L[ℂ] H) v) v
  rw [← h1] at h2
  have h3 := norm_nonneg ((p : H →L[ℂ] H) v)
  have h4 := norm_nonneg v
  nlinarith

theorem key (hΓ : Injective Γ)
    (hcl : ∀ (S : ℕ → A) (Q : H →L[ℂ] H),
      (∀ v, Tendsto (fun n => A.subtype (S n) v) atTop (𝓝 (Q v))) → Q ∈ A)
    (P : ℕ → A) (R : A) (Kn : ℕ → Set X) (KU : Set X) (hKU : IsClopen KU)
    (hPK : ∀ n x, Γ (P n) x = (Kn n).indicator (fun _ => (1 : ℂ)) x)
    (hRK : ∀ x, Γ R x = KU.indicator (fun _ => (1 : ℂ)) x)
    (hdisj : ∀ n m, n ≠ m → Kn n ∩ Kn m = ∅) (hsub : ∀ n, Kn n ⊆ KU)
    (hmeag : ∀ U : Set X, IsOpen U → U ⊆ KU → (∀ n, U ∩ Kn n = ∅) → U = ∅) :
    ∀ v, HasSum (fun n => (P n : H →L[ℂ] H) v) ((R : H →L[ℂ] H) v) := by
  have hPP : ∀ n, P n * P n = P n := fun n => proj_idem hΓ _ _ (hPK n)
  have hPs : ∀ n, star (P n) = P n := fun n => proj_star hΓ _ _ (hPK n)
  have hPo : ∀ n m, n ≠ m → P n * P m = 0 := fun n m h =>
    proj_orth hΓ _ _ _ _ (hPK n) (hPK m) (hdisj n m h)
  have hRP : ∀ n, R * P n = P n := fun n => proj_sub hΓ _ _ _ _ hRK (hPK n) (hsub n)
  have hPv : ∀ n m v, (P n : H →L[ℂ] H) ((P m : H →L[ℂ] H) v) =
      if n = m then (P m : H →L[ℂ] H) v else 0 := by
    intro n m v
    rw [← op_mul]
    split_ifs with h
    · subst h; rw [hPP]
    · rw [hPo n m h]; rfl
  -- finite sums
  have hSs : ∀ s : Finset ℕ, star (∑ n ∈ s, P n) = ∑ n ∈ s, P n := by
    intro s; rw [star_sum]; exact Finset.sum_congr rfl fun n _ => hPs n
  have hSi : ∀ s : Finset ℕ, (∑ n ∈ s, P n) * (∑ n ∈ s, P n) = ∑ n ∈ s, P n := by
    intro s
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.sum_eq_single n]
    · exact hPP n
    · intro m _ hm; exact hPo n m (Ne.symm hm)
    · intro h; exact absurd hn h
  have hSv : ∀ (s : Finset ℕ) v, ((∑ n ∈ s, P n : A) : H →L[ℂ] H) v =
      ∑ n ∈ s, (P n : H →L[ℂ] H) v := by
    intro s v
    rw [show ((∑ n ∈ s, P n : A) : H →L[ℂ] H) = ∑ n ∈ s, (P n : H →L[ℂ] H) from
      map_sum A.subtype P s, ContinuousLinearMap.sum_apply]
  have hnorm : ∀ (s : Finset ℕ) v, ∑ n ∈ s, ‖(P n : H →L[ℂ] H) v‖ ^ 2 =
      ‖∑ n ∈ s, (P n : H →L[ℂ] H) v‖ ^ 2 := by
    intro s v
    rw [← hSv, (norm_proj _ (hSs s) (hSi s) v).1, hSv, sum_inner, map_sum]
    exact Finset.sum_congr rfl fun n _ => (norm_proj _ (hPs n) (hPP n) v).1
  have hbound : ∀ (s : Finset ℕ) v, ‖∑ n ∈ s, (P n : H →L[ℂ] H) v‖ ≤ ‖v‖ := by
    intro s v
    rw [← hSv]; exact (norm_proj _ (hSs s) (hSi s) v).2
  have hsq : ∀ v, Summable (fun n => ‖(P n : H →L[ℂ] H) v‖ ^ 2) := by
    intro v
    refine summable_of_sum_le (c := ‖v‖ ^ 2) (fun n => sq_nonneg _) ?_
    intro s
    rw [hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound s v) 2
  have hsum : ∀ v, Summable (fun n => (P n : H →L[ℂ] H) v) := by
    intro v
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 (hsq v)) (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _), hnorm] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  have hlim : Tendsto (fun k x => (∑ n ∈ Finset.range k, (P n : H →L[ℂ] H)) x) atTop
      (𝓝 (fun v => ∑' n, (P n : H →L[ℂ] H) v)) := by
    rw [tendsto_pi_nhds]
    intro v
    simp only [ContinuousLinearMap.sum_apply]
    exact (hsum v).hasSum.tendsto_sum_nat
  let Q : H →L[ℂ] H := continuousLinearMapOfTendsto _ hlim
  have hQ : ∀ v, Q v = ∑' n, (P n : H →L[ℂ] H) v := fun v => rfl
  have hQA : Q ∈ A := by
    refine hcl (fun k => ∑ n ∈ Finset.range k, P n) Q fun v => ?_
    rw [hQ]
    have := (hsum v).hasSum.tendsto_sum_nat
    refine this.congr fun k => ?_
    exact (hSv _ v).symm
  let q : A := ⟨Q, hQA⟩
  have hq : ∀ v, (q : H →L[ℂ] H) v = Q v := fun v => rfl
  have hPQ : ∀ m v, (P m : H →L[ℂ] H) (Q v) = (P m : H →L[ℂ] H) v := by
    intro m v
    rw [hQ, ContinuousLinearMap.map_tsum _ (hsum v), tsum_eq_single m]
    · rw [hPv, if_pos rfl]
    · intro n hn; rw [hPv, if_neg (Ne.symm hn)]
  have hqP : ∀ n, q * P n = P n := by
    intro n
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    rw [op_mul, hq, hQ, tsum_eq_single n]
    · rw [hPv, if_pos rfl]
    · intro m hm; rw [hPv, if_neg hm]
  have hqq : q * q = q := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    rw [op_mul, hq, hq, hQ (Q v)]
    simp_rw [hPQ]
    rw [← hQ]
  have hRq : R * q = q := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    rw [op_mul, hq, hQ, ContinuousLinearMap.map_tsum _ (hsum v)]
    simp_rw [← op_mul, hRP]
  -- Gelfand side
  set f := Γ q with hf
  have hff : ∀ x, f x * f x = f x := fun x => by
    rw [← ContinuousMap.mul_apply, ← map_mul, hqq]
  have hf01 : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x
    have h := hff x
    have : f x * (f x - 1) = 0 := by rw [mul_sub, h]; ring
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hfK : ∀ n, ∀ x ∈ Kn n, f x = 1 := by
    intro n x hx
    have h := congrArg (fun g : C(X, ℂ) => g x) (congrArg Γ (hqP n))
    simp only [map_mul, ContinuousMap.mul_apply, hPK, indicator_of_mem hx, mul_one] at h
    exact h
  have hfU : ∀ x, x ∉ KU → f x = 0 := by
    intro x hx
    have h := congrArg (fun g : C(X, ℂ) => g x) (congrArg Γ hRq)
    simp only [map_mul, ContinuousMap.mul_apply, hRK, indicator_of_notMem hx, zero_mul] at h
    exact h.symm
  have hUe : KU ∩ f ⁻¹' {1}ᶜ = ∅ := by
    apply hmeag
    · exact hKU.isOpen.inter (isClosed_singleton.preimage f.continuous).isOpen_compl
    · exact inter_subset_left
    · intro n
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, h1⟩ h2
      exact h1 (hfK n x h2)
  have hfeq : ∀ x, f x = KU.indicator (fun _ => (1 : ℂ)) x := by
    intro x
    by_cases hx : x ∈ KU
    · rw [indicator_of_mem hx]
      by_contra h
      have : x ∈ KU ∩ f ⁻¹' {1}ᶜ := ⟨hx, h⟩
      rw [hUe] at this
      exact this
    · rw [indicator_of_notMem hx, hfU x hx]
  have hqR : q = R := eq_of_Γ hΓ fun x => by rw [← hf, hfeq, hRK]
  intro v
  have h := (hsum v).hasSum
  rw [← hQ, ← hq, hqR] at h
  exact h

theorem sol (hΓ : Injective Γ)
    (hcl : ∀ (S : ℕ → A) (Q : H →L[ℂ] H),
      (∀ v, Tendsto (fun n => A.subtype (S n) v) atTop (𝓝 (Q v))) → Q ∈ A)
    (T : A) (μ : Set ℂ → A)
    (hμ : ∀ B, MeasurableSet B → ∃ K : Set X, IsClopen K ∧
      IsMeagre ((Γ T ⁻¹' B) ∆ K) ∧
      ∀ x, Γ (μ B) x = K.indicator (fun _ => (1 : ℂ)) x)
    (M : ℕ → Set ℂ) (hM : ∀ n, MeasurableSet (M n)) (hdM : Pairwise (Disjoint on M)) :
      (∀ v, HasSum (fun n => A.subtype (μ (M n)) v) (A.subtype (μ (⋃ n, M n)) v)) ∧
      (∀ Q : H →L[ℂ] H,
        (∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
          atTop (𝓝 (Q v))) → Q = A.subtype (μ (⋃ n, M n))) ∧
      ∀ Q : A, (∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
          atTop (𝓝 (A.subtype Q v))) →
        ∃ K : Set X, IsClopen K ∧ IsMeagre ((Γ T ⁻¹' (⋃ n, M n)) ∆ K) ∧
          ∀ x, Γ Q x = K.indicator (fun _ => (1 : ℂ)) x := by
  have hMU : MeasurableSet (⋃ n, M n) := MeasurableSet.iUnion hM
  obtain ⟨KU, hKU, hKUm, hRK⟩ := hμ _ hMU
  choose Kn hKn hKnm hPK using fun n => hμ (M n) (hM n)
  have hdisj : ∀ n m, n ≠ m → Kn n ∩ Kn m = ∅ := by
    intro n m hnm
    apply open_meagre_empty ((hKn n).isOpen.inter (hKn m).isOpen)
    refine ((hKnm n).union (hKnm m)).mono ?_
    rintro x ⟨hxn, hxm⟩
    by_cases hx : Γ T x ∈ M n
    · have hx' : Γ T x ∉ M m := fun h => (hdM hnm).le_bot ⟨hx, h⟩
      exact Or.inr (Or.inr ⟨hxm, hx'⟩)
    · exact Or.inl (Or.inr ⟨hxn, hx⟩)
  have hsub : ∀ n, Kn n ⊆ KU := by
    intro n
    have h : Kn n \ KU = ∅ := by
      apply open_meagre_empty ((hKn n).isOpen.inter hKU.isClosed.isOpen_compl)
      refine ((hKnm n).union hKUm).mono ?_
      rintro x ⟨hxn, hxU⟩
      by_cases hx : Γ T x ∈ M n
      · exact Or.inr (Or.inl ⟨mem_iUnion.2 ⟨n, hx⟩, hxU⟩)
      · exact Or.inl (Or.inr ⟨hxn, hx⟩)
    exact diff_eq_empty.1 h
  have hmeag : ∀ U : Set X, IsOpen U → U ⊆ KU → (∀ n, U ∩ Kn n = ∅) → U = ∅ := by
    intro U hU hUK hUn
    apply open_meagre_empty hU
    refine (hKUm.union (isMeagre_iUnion hKnm)).mono ?_
    intro x hx
    by_cases hxT : Γ T x ∈ ⋃ n, M n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hxT
      have hxn : x ∉ Kn n := fun h => by
        have : x ∈ U ∩ Kn n := ⟨hx, h⟩
        rw [hUn n] at this
        exact this
      exact Or.inr (mem_iUnion.2 ⟨n, Or.inl ⟨hn, hxn⟩⟩)
    · exact Or.inl (Or.inr ⟨hUK hx, hxT⟩)
  have h1 := key hΓ hcl (fun n => μ (M n)) (μ (⋃ n, M n)) Kn KU hKU hPK hRK hdisj hsub hmeag
  have h2 : ∀ Q : H →L[ℂ] H,
      (∀ v, Tendsto (fun k => ∑ n ∈ Finset.range k, A.subtype (μ (M n)) v)
        atTop (𝓝 (Q v))) → Q = A.subtype (μ (⋃ n, M n)) := by
    intro Q hQ
    ext v
    exact tendsto_nhds_unique (hQ v) (h1 v).tendsto_sum_nat
  refine ⟨h1, h2, ?_⟩
  intro Q hQ
  have h3 : Q = μ (⋃ n, M n) := Subtype.ext (h2 _ hQ)
  subst h3
  exact ⟨KU, hKU, hKUm, hRK⟩

end

end OMA.X178W3C

theorem OMA.solution : type_of% @OMA.S_mo_446865.main := by
  intro H X _ _ _ _ _ _ A Γ T μ hΓ hcl hμ M hM hdM
  exact OMA.X178W3C.sol hΓ hcl T μ hμ M hM hdM
