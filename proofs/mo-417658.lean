import OMAStatements.S_mo_417658
import Mathlib

namespace W215
open MvPolynomial OMA.S_mo_417658

noncomputable def J (k : Type) [Field k] (n d : ℕ) : Ideal (MvPolynomial (Mon n d) k) :=
  Ideal.span {F | F ∈ veroneseIdeal k n d ∧ F.IsHomogeneous 2}

variable {k : Type} [Field k] {n d : ℕ}

lemma mono_eq {σ : Type} (s : σ →₀ ℕ) (c : k) :
    (monomial s c : MvPolynomial σ k) = C c * (s.toMultiset.map X).prod := by
  rw [monomial_eq, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma prod_veronese (x : Fin (n+1) → k) (u : Multiset (Mon n d)) :
    (u.map (veronese k n d x)).prod = ∏ i, x i ^ ((u.map Subtype.val).sum i) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons α u ih => simp [ih, veronese, pow_add, Finset.prod_mul_distrib]

lemma sum_apply' (u : Multiset (Mon n d)) (i : Fin (n+1)) :
    (u.map Subtype.val).sum i = (u.map (fun γ => γ.1 i)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons α u ih => simp [ih]

lemma le_sum_of_mem' {γ : Mon n d} {u : Multiset (Mon n d)} (h : γ ∈ u) :
    γ.1 ≤ (u.map Subtype.val).sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

lemma ne_zero_of_le (hd : 1 ≤ d) (γ : Mon n d) (f : Fin (n+1) → ℕ) (h : γ.1 ≤ f) : f ≠ 0 := by
  rintro rfl
  have : γ.1 = 0 := le_antisymm h (fun _ => Nat.zero_le _)
  have h2 := γ.2
  rw [this] at h2
  simp at h2
  omega

lemma quad_mem (α β γ δ : Mon n d) (h : α.1 + β.1 = γ.1 + δ.1) :
    (X α * X β - X γ * X δ : MvPolynomial (Mon n d) k) ∈ J k n d := by
  apply Ideal.subset_span
  refine ⟨?_, ?_⟩
  · unfold veroneseIdeal
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨x, rfl⟩
    simp only [map_sub, map_mul, aeval_X, veronese, ← Finset.prod_mul_distrib, ← pow_add]
    rw [sub_eq_zero]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have := congrFun h i
    simp only [Pi.add_apply] at this
    rw [this]
  · exact ((isHomogeneous_X k α).mul (isHomogeneous_X k β)).sub
      ((isHomogeneous_X k γ).mul (isHomogeneous_X k δ))

lemma eq_of_dist_zero (α β : Mon n d) (h : ∑ i, (α.1 i - β.1 i) = 0) : α = β := by
  have hle : ∀ i, α.1 i ≤ β.1 i := by
    intro i
    have := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)
    omega
  apply Subtype.ext
  by_contra hne
  have : ∃ i, α.1 i < β.1 i := by
    by_contra hc
    push Not at hc
    exact hne (funext fun i => le_antisymm (hle i) (hc i))
  obtain ⟨i, hi⟩ := this
  have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩
  rw [α.2, β.2] at this
  exact lt_irrefl _ this

noncomputable def shift (β : Mon n d) (i j : Fin (n+1)) (hij : i ≠ j) (hj : 0 < β.1 j) : Mon n d :=
  ⟨β.1 + Pi.single i 1 - Pi.single j 1, by
    have key : (β.1 + Pi.single i 1 - Pi.single j 1) + Pi.single j 1 = β.1 + Pi.single i 1 := by
      funext t
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with h1 h2 <;> subst_vars <;> omega
    have := congrArg (fun f : Fin (n+1) → ℕ => ∑ t, f t) key
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, β.2] at this
    omega⟩

lemma shift_spec (β : Mon n d) (i j : Fin (n+1)) (hij : i ≠ j) (hj : 0 < β.1 j) (t : Fin (n+1)) :
    (shift β i j hij hj).1 t + (if t = j then 1 else 0) = β.1 t + (if t = i then 1 else 0) := by
  simp only [shift, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> subst_vars <;> omega

lemma lemB (α : Mon n d) : ∀ N : ℕ, ∀ (β : Mon n d) (v₀ : Multiset (Mon n d)),
    ∑ i, (α.1 i - β.1 i) ≤ N → α.1 ≤ β.1 + (v₀.map Subtype.val).sum →
    ∃ v' : Multiset (Mon n d),
      (((β ::ₘ v₀).map X).prod - X α * (v'.map X).prod : MvPolynomial (Mon n d) k) ∈ J k n d ∧
      β.1 + (v₀.map Subtype.val).sum = α.1 + (v'.map Subtype.val).sum := by
  intro N
  induction N with
  | zero =>
    intro β v₀ hN _
    have := eq_of_dist_zero α β (Nat.le_zero.mp hN)
    subst this
    exact ⟨v₀, by simp, rfl⟩
  | succ N ih =>
    intro β v₀ hN hle
    by_cases hz : ∑ i, (α.1 i - β.1 i) = 0
    · have := eq_of_dist_zero α β hz
      subst this
      exact ⟨v₀, by simp, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hi' : β.1 i < α.1 i := by omega
    have hj : ∃ j, α.1 j < β.1 j := by
      by_contra hc
      push Not at hc
      have := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hc j) ⟨i, Finset.mem_univ _, hi'⟩
      rw [α.2, β.2] at this
      exact lt_irrefl _ this
    obtain ⟨j, hj⟩ := hj
    have hij : i ≠ j := by rintro rfl; omega
    have hγ : ∃ γ ∈ v₀, 0 < γ.1 i := by
      by_contra hc
      push Not at hc
      have h1 := hle i
      have h2 : (v₀.map Subtype.val).sum i = 0 := by
        rw [sum_apply']
        apply Multiset.sum_eq_zero
        intro x hx
        obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.le_zero.mp (hc γ hγ)
      simp only [Pi.add_apply] at h1
      omega
    obtain ⟨γ, hγv, hγi⟩ := hγ
    obtain ⟨v₁, rfl⟩ := Multiset.exists_cons_of_mem hγv
    set β' := shift β i j hij (by omega) with hβ'
    set γ' := shift γ j i hij.symm hγi with hγ'
    have sβ := shift_spec β i j hij (by omega)
    have sγ := shift_spec γ j i hij.symm hγi
    rw [← hβ'] at sβ
    rw [← hγ'] at sγ
    have hsum : β'.1 + γ'.1 = β.1 + γ.1 := by
      funext t
      have h1 := sβ t
      have h2 := sγ t
      simp only [Pi.add_apply]
      split_ifs at h1 h2 <;> omega
    have hdist : ∑ t, (α.1 t - β'.1 t) ≤ N := by
      have : ∑ t, (α.1 t - β'.1 t) < ∑ t, (α.1 t - β.1 t) := by
        apply Finset.sum_lt_sum
        · intro t _
          have h1 := sβ t
          by_cases ht : t = j
          · subst ht; simp [hij.symm] at h1; omega
          · split_ifs at h1 <;> omega
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          have h1 := sβ i
          simp [hij] at h1
          omega
      omega
    have hle' : α.1 ≤ β'.1 + ((γ' ::ₘ v₁).map Subtype.val).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons, ← add_assoc, hsum]
      simpa [add_assoc] using hle
    obtain ⟨v', hv1, hv2⟩ := ih β' (γ' ::ₘ v₁) hdist hle'
    refine ⟨v', ?_, ?_⟩
    · have e : (((β ::ₘ γ ::ₘ v₁).map X).prod - X α * (v'.map X).prod : MvPolynomial (Mon n d) k) =
          (X β * X γ - X β' * X γ') * (v₁.map X).prod +
          (((β' ::ₘ γ' ::ₘ v₁).map X).prod - X α * (v'.map X).prod) := by
        simp only [Multiset.map_cons, Multiset.prod_cons]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ (quad_mem β γ β' γ' hsum.symm)) hv1
    · rw [← hv2]
      simp only [Multiset.map_cons, Multiset.sum_cons, ← add_assoc, hsum]

lemma lemA (hd : 1 ≤ d) : ∀ m : ℕ, ∀ u v : Multiset (Mon n d), Multiset.card u = m →
    (u.map Subtype.val).sum = (v.map Subtype.val).sum →
    ((u.map X).prod - (v.map X).prod : MvPolynomial (Mon n d) k) ∈ J k n d := by
  intro m
  induction m with
  | zero =>
    intro u v hu huv
    rw [Multiset.card_eq_zero] at hu
    subst hu
    have hv : v = 0 := by
      by_contra hv
      obtain ⟨γ, hγ⟩ := Multiset.exists_mem_of_ne_zero hv
      exact ne_zero_of_le hd γ _ (le_sum_of_mem' hγ) (by simpa using huv.symm)
    subst hv
    simp
  | succ m ih =>
    intro u v hu huv
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hu0
    obtain ⟨u', rfl⟩ := Multiset.exists_cons_of_mem hα
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact ne_zero_of_le hd α _ (le_sum_of_mem' hα) (by simpa using huv)
    obtain ⟨β, hβ⟩ := Multiset.exists_mem_of_ne_zero hv0
    obtain ⟨v₀, rfl⟩ := Multiset.exists_cons_of_mem hβ
    have hle : α.1 ≤ β.1 + (v₀.map Subtype.val).sum := by
      have := le_sum_of_mem' hα
      rw [huv] at this
      simpa using this
    obtain ⟨v', hv1, hv2⟩ := lemB (k := k) α _ β v₀ le_rfl hle
    have hu' : (u'.map Subtype.val).sum = (v'.map Subtype.val).sum := by
      have h1 : α.1 + (u'.map Subtype.val).sum = α.1 + (v'.map Subtype.val).sum := by
        rw [← hv2]; simpa using huv
      exact add_left_cancel h1
    have := ih u' v' (by simpa using hu) hu'
    have e : (((α ::ₘ u').map X).prod - ((β ::ₘ v₀).map X).prod : MvPolynomial (Mon n d) k) =
        X α * ((u'.map X).prod - (v'.map X).prod) -
          (((β ::ₘ v₀).map X).prod - X α * (v'.map X).prod) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]; ring
    rw [e]
    exact sub_mem (Ideal.mul_mem_left _ _ this) hv1

end W215

open MvPolynomial W215 OMA.S_mo_417658 in
theorem OMA.solution : type_of% @OMA.S_mo_417658.main := by
  intro k _ _ n d hd
  classical
  apply le_antisymm
  · intro F hF
    change F ∈ J k n d
    let W : (Mon n d →₀ ℕ) → (Fin (n+1) →₀ ℕ) :=
      fun s => Finsupp.equivFunOnFinite.symm ((s.toMultiset.map Subtype.val).sum)
    have hev : ∀ (x : Fin (n+1) → k) (G : MvPolynomial (Mon n d) k),
        aeval (veronese k n d x) G =
          eval x (AddMonoidAlgebra.mapDomain W G : MvPolynomial (Fin (n+1)) k) := by
      intro x G
      induction G using MvPolynomial.induction_on' with
      | monomial s c =>
        rw [show (AddMonoidAlgebra.mapDomain W (monomial s c) : MvPolynomial (Fin (n+1)) k) =
          monomial (W s) c by
            rw [← single_eq_monomial, ← single_eq_monomial, AddMonoidAlgebra.mapDomain_single],
          eval_monomial, mono_eq,
          map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
        simp only [Function.comp_def, aeval_X]
        rw [prod_veronese, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [W]
      | add p q hp hq => rw [map_add, AddMonoidAlgebra.mapDomain_add, map_add, hp, hq]
    have hP : (AddMonoidAlgebra.mapDomain W F : MvPolynomial (Fin (n+1)) k) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero, ← hev]
      exact hF _ ⟨x, rfl⟩
    let g := fun s => Function.invFun W (W s)
    have hg : ∀ s, (s.toMultiset.map Subtype.val).sum =
        ((g s).toMultiset.map Subtype.val).sum := by
      intro s
      have := Function.invFun_eq (f := W) ⟨s, rfl⟩
      exact (Finsupp.equivFunOnFinite.symm.injective this).symm
    have hdiff : ∀ G : MvPolynomial (Mon n d) k,
        G - (AddMonoidAlgebra.mapDomain g G : MvPolynomial (Mon n d) k) ∈ J k n d := by
      intro G
      induction G using MvPolynomial.induction_on' with
      | monomial s c =>
        rw [show (AddMonoidAlgebra.mapDomain g (monomial s c) : MvPolynomial (Mon n d) k) =
          monomial (g s) c by
            rw [← single_eq_monomial, ← single_eq_monomial, AddMonoidAlgebra.mapDomain_single], mono_eq, mono_eq, ← mul_sub]
        exact Ideal.mul_mem_left _ _ (lemA hd _ _ _ rfl (hg s))
      | add p q hp hq =>
        rw [AddMonoidAlgebra.mapDomain_add]
        convert add_mem hp hq using 1
        ring
    have h0 : (AddMonoidAlgebra.mapDomain g F : MvPolynomial (Mon n d) k) = 0 := by
      have e : (AddMonoidAlgebra.mapDomain g F : MvPolynomial (Mon n d) k) =
          AddMonoidAlgebra.mapDomain (Function.invFun W) (AddMonoidAlgebra.mapDomain W F) := by
        simp only [AddMonoidAlgebra.mapDomain]
        congr 1
        rw [← Finsupp.mapDomain_comp]
        rfl
      rw [e, hP]
      exact AddMonoidAlgebra.mapDomain_zero _
    simpa [h0] using hdiff F
  · rw [Ideal.span_le]
    intro F hF
    exact hF.1
