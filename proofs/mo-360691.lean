import OMAStatements.S_mo_360691

namespace OMA.S_mo_360691_Proof

open OMA.S_mo_360691

universe u v

private lemma scissorClass_eq_add {X : Type u} [TopologicalSpace X]
    (A : LocallyClosed X) (C : Set X) (hC : IsClosed C) :
    scissorClass A =
      scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩ +
      scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ := by
  have hmem :
      FreeAbelianGroup.of A
        - FreeAbelianGroup.of ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
        - FreeAbelianGroup.of ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ ∈ scissorRel X :=
    AddSubgroup.subset_closure ⟨A, C, hC, rfl⟩
  have hq :
      (QuotientAddGroup.mk
        (FreeAbelianGroup.of A
          - FreeAbelianGroup.of ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
          - FreeAbelianGroup.of ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩) :
        GrothendieckScissorGroup X) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  simp only [QuotientAddGroup.mk_sub] at hq
  change scissorClass A
    - scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
    - scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ = 0 at hq
  rw [sub_sub, sub_eq_zero] at hq
  exact hq

private lemma scissorClass_congr {X : Type u} [TopologicalSpace X]
    {A B : LocallyClosed X} (h : A.1 = B.1) :
    scissorClass A = scissorClass B := by
  cases A; cases B; simp only at h; subst h; rfl

private lemma part1 (X : Type u) [TopologicalSpace X] (M : Type v) [AddCommGroup M]
    (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔
      ∃! φ : GrothendieckScissorGroup X →+ M,
        ∀ A : LocallyClosed X, φ (scissorClass A) = μ A := by
  constructor
  · intro hμ
    have hle : scissorRel X ≤ (FreeAbelianGroup.lift μ).ker := by
      rw [scissorRel, AddSubgroup.closure_le]
      rintro g ⟨A, C, hC, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub]
      simp [hμ A C hC]
    refine ⟨QuotientAddGroup.lift (scissorRel X) (FreeAbelianGroup.lift μ) hle, ?_, ?_⟩
    · intro A
      simp [scissorClass]
    · intro φ hφ
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift.symm.injective
      ext A
      change φ (scissorClass A) = FreeAbelianGroup.lift μ (FreeAbelianGroup.of A)
      rw [hφ A]
      simp
  · rintro ⟨φ, hφ, _⟩ A C hC
    have h := congrArg φ (scissorClass_eq_add A C hC)
    rw [map_add, hφ, hφ, hφ] at h
    exact h

private lemma part2_empty (X : Type u) [TopologicalSpace X] :
    scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) = 0 := by
  have h := scissorClass_eq_add
    (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) ∅ isClosed_empty
  have h1 : scissorClass (⟨∅ \ ∅, isClosed_empty.isLocallyClosed.inter isClosed_empty.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass ⟨∅, isClosed_empty.isLocallyClosed⟩ :=
    scissorClass_congr (by simp)
  have h2 : scissorClass (⟨∅ ∩ ∅, isClosed_empty.isLocallyClosed.inter isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass ⟨∅, isClosed_empty.isLocallyClosed⟩ :=
    scissorClass_congr (by simp)
  rw [h1, h2] at h
  have h0 : scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) + 0 =
      scissorClass ⟨∅, isClosed_empty.isLocallyClosed⟩ +
      scissorClass ⟨∅, isClosed_empty.isLocallyClosed⟩ := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h0).symm

private lemma part2_mv (X : Type u) [TopologicalSpace X]
    (C₁ C₂ : Set X) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) :
    scissorClass ⟨C₁ ∪ C₂, (hC₁.union hC₂).isLocallyClosed⟩ +
      scissorClass ⟨C₁ ∩ C₂, (hC₁.inter hC₂).isLocallyClosed⟩ =
    scissorClass ⟨C₁, hC₁.isLocallyClosed⟩ +
      scissorClass ⟨C₂, hC₂.isLocallyClosed⟩ := by
  have h1 := scissorClass_eq_add ⟨C₁ ∪ C₂, (hC₁.union hC₂).isLocallyClosed⟩ C₁ hC₁
  have h2 := scissorClass_eq_add ⟨C₂, hC₂.isLocallyClosed⟩ C₁ hC₁
  have ha :
      scissorClass (⟨(C₁ ∪ C₂) \ C₁, (hC₁.union hC₂).isLocallyClosed.inter hC₁.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass ⟨C₂ \ C₁, hC₂.isLocallyClosed.inter hC₁.isOpen_compl.isLocallyClosed⟩ :=
    scissorClass_congr (by ext x; simp)
  have hb :
      scissorClass (⟨(C₁ ∪ C₂) ∩ C₁, (hC₁.union hC₂).isLocallyClosed.inter hC₁.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass ⟨C₁, hC₁.isLocallyClosed⟩ :=
    scissorClass_congr (by ext x; simp; exact Or.inl)
  have hc :
      scissorClass (⟨C₂ ∩ C₁, hC₂.isLocallyClosed.inter hC₁.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass ⟨C₁ ∩ C₂, (hC₁.inter hC₂).isLocallyClosed⟩ :=
    scissorClass_congr (Set.inter_comm C₂ C₁)
  rw [ha, hb] at h1
  rw [hc] at h2
  rw [h1, h2]
  abel

private lemma part2_strat (X : Type u) [TopologicalSpace X] :
    ∀ (n : ℕ) (Z : Fin (n + 1) → Set X) (hZ : ∀ i, IsClosed (Z i)),
      Z ⟨0, Nat.zero_lt_succ n⟩ = ∅ →
      (∀ i : Fin n, Z i.castSucc ⊆ Z i.succ) →
      scissorClass ⟨Z ⟨n, Nat.lt_succ_self n⟩, (hZ _).isLocallyClosed⟩ =
        ∑ i : Fin n,
          scissorClass ⟨Z i.succ \ Z i.castSucc,
            (hZ i.succ).isLocallyClosed.inter (hZ i.castSucc).isOpen_compl.isLocallyClosed⟩
  | 0, Z, hZ, h0, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact (scissorClass_congr h0).trans (part2_empty X)
  | n + 1, Z, hZ, h0, hmono => by
      rw [Fin.sum_univ_castSucc]
      have ih := part2_strat X n (fun i => Z i.castSucc) (fun i => hZ i.castSucc) h0
        (fun i => hmono i.castSucc)
      have hstep := scissorClass_eq_add
        ⟨Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩, (hZ _).isLocallyClosed⟩
        (Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) (hZ _)
      have hinter :
          Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∩ Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ =
          Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ :=
        Set.inter_eq_right.mpr (hmono ⟨n, Nat.lt_succ_self n⟩)
      have h1 :
          scissorClass (⟨Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∩ Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩,
            (hZ _).isLocallyClosed.inter (hZ _).isLocallyClosed⟩ : LocallyClosed X) =
          scissorClass ⟨Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩, (hZ _).isLocallyClosed⟩ :=
        scissorClass_congr hinter
      have h2 :
          scissorClass (⟨Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ \ Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩,
            (hZ _).isLocallyClosed.inter (hZ _).isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
          scissorClass ⟨Z (Fin.last n).succ \ Z (Fin.last n).castSucc,
            (hZ (Fin.last n).succ).isLocallyClosed.inter (hZ (Fin.last n).castSucc).isOpen_compl.isLocallyClosed⟩ :=
        scissorClass_congr rfl
      rw [h1, h2] at hstep
      rw [hstep, add_comm]
      congr 1

private lemma part3 (X : Type u) [TopologicalSpace X] [Finite X] :
    ∃! φ : GrothendieckScissorGroup X →+ ℤ,
      ∀ A : LocallyClosed X, φ (scissorClass A) = (Nat.card A.1 : ℤ) := by
  classical
  rw [← part1 X ℤ (fun A => (Nat.card A.1 : ℤ))]
  intro A C hC
  have hdisj : Disjoint (A.1 \ C) (A.1 ∩ C) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => hx1.2 hx2.2)
  have hunion : (A.1 \ C) ∪ (A.1 ∩ C) = A.1 := by
    ext x
    by_cases hx : x ∈ C <;> simp [hx]
  have e : ↥A.1 ≃ ↥(A.1 \ C) ⊕ ↥(A.1 ∩ C) :=
    (Equiv.setCongr hunion.symm).trans (Equiv.Set.union hdisj)
  have hcard : Nat.card A.1 = Nat.card ↥(A.1 \ C) + Nat.card ↥(A.1 ∩ C) := by
    rw [Nat.card_congr e, Nat.card_sum]
  dsimp only
  exact_mod_cast hcard

private lemma part4 (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [Finite X] [Finite Y]
    (A : LocallyClosed X) (B : LocallyClosed Y) :
    IsLocallyClosed (A.1 ×ˢ B.1) ∧
    (Nat.card ↑(A.1 ×ˢ B.1) : ℤ) = (Nat.card A.1 : ℤ) * (Nat.card B.1 : ℤ) := by
  constructor
  · rcases A.2 with ⟨U₁, Z₁, hU₁, hZ₁, hA⟩
    rcases B.2 with ⟨U₂, Z₂, hU₂, hZ₂, hB⟩
    refine ⟨U₁ ×ˢ U₂, Z₁ ×ˢ Z₂, hU₁.prod hU₂, hZ₁.prod hZ₂, ?_⟩
    rw [hA, hB, Set.prod_inter_prod]
  · have hcard : Nat.card ↥(A.1 ×ˢ B.1) = Nat.card ↥A.1 * Nat.card ↥B.1 := by
      rw [Nat.card_congr (Equiv.Set.prod A.1 B.1), Nat.card_prod]
    exact_mod_cast hcard

private lemma part5 (K : Type u) [Field K] (n : ℕ)
    (U X Z : Fin n → Type u)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, FiniteDimensional K (X i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)] [∀ i, FiniteDimensional K (Z i)]
    (α : ∀ i, U i →ₗ[K] X i)
    (β : ∀ i, X i →ₗ[K] Z i)
    (δ : ∀ (i : Fin n) (h : i.1 + 1 < n), Z i →ₗ[K] U ⟨i.1 + 1, h⟩)
    (hα0 : ∀ h0 : 0 < n, Function.Injective (α ⟨0, h0⟩))
    (hβn : ∀ hn : 0 < n, Function.Surjective (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (hαβ : ∀ i : Fin n, Function.Exact (α i) (β i))
    (hβδ : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (β i) (δ i h))
    (hδα : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (δ i h) (α ⟨i.1 + 1, h⟩)) :
    eulerChar K X = eulerChar K U + eulerChar K Z := by
  let r : ℕ → ℤ := fun k =>
    if hk : k < n then (Module.finrank K (LinearMap.ker (α ⟨k, hk⟩)) : ℤ) else 0
  have hr0 : r 0 = 0 := by
    by_cases h0 : 0 < n
    · simp only [r, dif_pos h0]
      have hker : LinearMap.ker (α ⟨0, h0⟩) = ⊥ := LinearMap.ker_eq_bot.mpr (hα0 h0)
      rw [hker]
      simp
    · simp [r, dif_neg h0]
  have hrn : r n = 0 := by
    simp [r]
  have hterm : ∀ i : Fin n,
      (Module.finrank K (U i) : ℤ) + (Module.finrank K (Z i) : ℤ) - (Module.finrank K (X i) : ℤ) =
        r i.1 + r (i.1 + 1) := by
    intro i
    have hU : Module.finrank K (LinearMap.range (α i)) + Module.finrank K (LinearMap.ker (α i)) =
        Module.finrank K (U i) := LinearMap.finrank_range_add_finrank_ker (α i)
    have hX : Module.finrank K (LinearMap.range (β i)) + Module.finrank K (LinearMap.ker (β i)) =
        Module.finrank K (X i) := LinearMap.finrank_range_add_finrank_ker (β i)
    have hkerβ : LinearMap.ker (β i) = LinearMap.range (α i) :=
      LinearMap.exact_iff.mp (hαβ i)
    have hr_i : r i.1 = (Module.finrank K (LinearMap.ker (α i)) : ℤ) := by
      simp [r, dif_pos i.2]
    by_cases hi : i.1 + 1 < n
    · have hZ : Module.finrank K (LinearMap.range (δ i hi)) + Module.finrank K (LinearMap.ker (δ i hi)) =
          Module.finrank K (Z i) := LinearMap.finrank_range_add_finrank_ker (δ i hi)
      have hkerδ : LinearMap.ker (δ i hi) = LinearMap.range (β i) :=
        LinearMap.exact_iff.mp (hβδ i hi)
      have hkerα' : LinearMap.ker (α ⟨i.1 + 1, hi⟩) = LinearMap.range (δ i hi) :=
        LinearMap.exact_iff.mp (hδα i hi)
      have hr_succ : r (i.1 + 1) = (Module.finrank K (LinearMap.range (δ i hi)) : ℤ) := by
        simp only [r, dif_pos hi]
        rw [hkerα']
      rw [hkerβ] at hX
      rw [hkerδ] at hZ
      rw [hr_i, hr_succ]
      omega
    · have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hi_eq : i = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := by
        ext
        simp only [Fin.val_mk]
        omega
      have hsurj : Function.Surjective (β i) := by
        rw [hi_eq]
        exact hβn hn0
      have hrangeβ : LinearMap.range (β i) = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hdimZ : Module.finrank K (LinearMap.range (β i)) = Module.finrank K (Z i) := by
        rw [hrangeβ, finrank_top]
      have hr_succ : r (i.1 + 1) = 0 := by
        simp [r, dif_neg hi]
      rw [hkerβ] at hX
      rw [hr_i, hr_succ]
      omega
  have hsum :
      eulerChar K U + eulerChar K Z - eulerChar K X =
        ∑ i : Fin n, ((-1 : ℤ) ^ (i : ℕ) * r i.1 - (-1 : ℤ) ^ ((i : ℕ) + 1) * r (i.1 + 1)) := by
    unfold eulerChar
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht := hterm i
    have hpow : (-1 : ℤ) ^ ((i : ℕ) + 1) = -((-1 : ℤ) ^ (i : ℕ)) := by
      rw [pow_succ]
      ring
    rw [hpow]
    calc
      (-1 : ℤ) ^ (i : ℕ) * ↑(Module.finrank K (U i)) +
        (-1 : ℤ) ^ (i : ℕ) * ↑(Module.finrank K (Z i)) -
        (-1 : ℤ) ^ (i : ℕ) * ↑(Module.finrank K (X i))
          = (-1 : ℤ) ^ (i : ℕ) * (↑(Module.finrank K (U i)) + ↑(Module.finrank K (Z i)) - ↑(Module.finrank K (X i))) := by
            ring
      _ = (-1 : ℤ) ^ (i : ℕ) * (r i.1 + r (i.1 + 1)) := by rw [ht]
      _ = (-1 : ℤ) ^ (i : ℕ) * r i.1 - -((-1 : ℤ) ^ (i : ℕ)) * r (i.1 + 1) := by ring
  have htele :
      ∀ (m : ℕ) (f : ℕ → ℤ),
        ∑ i : Fin m, (f i.1 - f (i.1 + 1)) = f 0 - f m := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.val_last]
        rw [ih]
        ring
  have hzero : eulerChar K U + eulerChar K Z - eulerChar K X = 0 := by
    rw [hsum]
    have ht := htele n (fun k => (-1 : ℤ) ^ k * r k)
    rw [ht, hr0, hrn]
    simp
  omega

end OMA.S_mo_360691_Proof

open OMA.S_mo_360691 OMA.S_mo_360691_Proof

theorem OMA.solution : type_of% @OMA.S_mo_360691.main :=
  ⟨part1,
   fun X _ => ⟨part2_empty X, part2_mv X, part2_strat X⟩,
   part3,
   part4,
   part5⟩
