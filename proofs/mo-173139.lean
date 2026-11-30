import OMAStatements.S_mo_173139
import Mathlib

namespace OMA.S_mo_173139.Proof

private def coordSubspace (n : ℕ) (S : Finset (Fin n)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {f | ∀ k : Fin n, k ∉ S → f k = 0}
  add_mem' {a b} ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' _ _ := rfl
  smul_mem' c {a} ha k hk := by simp [ha k hk]

private def coordSubspaceEquiv (n : ℕ) (S : Finset (Fin n)) :
    coordSubspace n S ≃ₗ[ℂ] ({k : Fin n // k ∈ S} → ℂ) where
  toFun f k := f.1 k.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    ⟨fun k => if h : k ∈ S then g ⟨k, h⟩ else 0, by
      intro k hk
      simp [hk]⟩
  left_inv f := by
    ext k
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk, f.2 k hk]
  right_inv g := by
    ext k
    simp [k.2]

private lemma finrank_coordSubspace (n : ℕ) (S : Finset (Fin n)) :
    Module.finrank ℂ (coordSubspace n S) = S.card := by
  rw [(coordSubspaceEquiv n S).finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma coordSubspace_inf (n : ℕ) (S T : Finset (Fin n)) :
    coordSubspace n S ⊓ coordSubspace n T = coordSubspace n (S ∩ T) := by
  ext f
  simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨hS, hT⟩ k (hk | hk)
    · exact hS k hk
    · exact hT k hk
  · intro h
    exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩

private lemma stdSubspace_eq_coordSubspace (n : ℕ) (j : Fin (n + 1)) :
    stdSubspace n j = coordSubspace n (Finset.univ.filter fun k : Fin n => k.val < j.val) := by
  ext f
  simp only [stdSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt]

private lemma oppSubspace_eq_coordSubspace (n : ℕ) (j : Fin (n + 1)) :
    oppSubspace n j = coordSubspace n (Finset.univ.filter fun k : Fin n => n ≤ k.val + j.val) := by
  ext f
  simp only [oppSubspace, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    not_le]

private def coordFlagSet (n : ℕ) (u : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin n => k.val < i.val).image u

private lemma card_coordFlagSet (n : ℕ) (u : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    (coordFlagSet n u i).card = i.val := by
  rw [coordFlagSet, Finset.card_image_of_injective _ u.injective]
  have hbij :
      (Finset.univ.filter fun k : Fin n => k.val < i.val).card =
        (Finset.range i.val).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr hk
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_range] at hm
      have hmn : m < n := lt_of_lt_of_le hm (Nat.lt_succ_iff.mp i.isLt)
      exact ⟨⟨m, hmn⟩, by simp [hm], rfl⟩
  rw [hbij, Finset.card_range]

private def coordFlag (n : ℕ) (u : Equiv.Perm (Fin n)) : CompleteFlag n where
  sub i := coordSubspace n (coordFlagSet n u i)
  mono i j hij f hf k hk := by
    refine hf k ?_
    intro hmem
    apply hk
    simp only [coordFlagSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    rcases hmem with ⟨m, hm, rfl⟩
    exact ⟨m, lt_of_lt_of_le hm hij, rfl⟩
  finrank_eq i := by
    rw [finrank_coordSubspace, card_coordFlagSet]

private lemma finrank_coordFlag_inf_std (n : ℕ) (u : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    Module.finrank ℂ ↥((coordFlag n u).sub i ⊓ stdSubspace n j) = rankBound n u i j := by
  rw [coordFlag, stdSubspace_eq_coordSubspace, coordSubspace_inf, finrank_coordSubspace]
  unfold coordFlagSet rankBound
  refine Finset.card_bij (fun m _ => u.symm m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm ⊢
    rcases hm with ⟨⟨k, hk, rfl⟩, hm2⟩
    simpa using ⟨hk, hm2⟩
  · intro a _ b _ hab
    exact u.symm.injective hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨u k, ?_, by simp⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨k, hk.1, rfl⟩, hk.2⟩

private lemma finrank_coordFlag_inf_opp (n : ℕ) (u : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    Module.finrank ℂ ↥((coordFlag n u).sub i ⊓ oppSubspace n j) = oppRankBound n u i j := by
  rw [coordFlag, oppSubspace_eq_coordSubspace, coordSubspace_inf, finrank_coordSubspace]
  unfold coordFlagSet oppRankBound
  refine Finset.card_bij (fun m _ => u.symm m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm ⊢
    rcases hm with ⟨⟨k, hk, rfl⟩, hm2⟩
    simpa using ⟨hk, hm2⟩
  · intro a _ b _ hab
    exact u.symm.injective hab
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨u k, ?_, by simp⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨k, hk.1, rfl⟩, hk.2⟩

private lemma coordFlag_mem_richardson_iff (n : ℕ) (u v w : Equiv.Perm (Fin n)) :
    coordFlag n u ∈ RichardsonVar n v w ↔
      (∀ i j : Fin (n + 1), rankBound n w i j ≤ rankBound n u i j) ∧
      (∀ i j : Fin (n + 1), oppRankBound n v i j ≤ oppRankBound n u i j) := by
  simp only [RichardsonVar, SchubertVar, OppSchubertVar, Set.mem_inter_iff, Set.mem_ofPred_eq,
    finrank_coordFlag_inf_std, finrank_coordFlag_inf_opp]

private lemma weylActFlag_coordFlag (n : ℕ) (σ u : Equiv.Perm (Fin n)) :
    weylActFlag n σ (coordFlag n u) = coordFlag n (σ * u) := by
  cases h : weylActFlag n σ (coordFlag n u)
  have hsub : (weylActFlag n σ (coordFlag n u)).sub = (coordFlag n (σ * u)).sub := by
    funext i
    ext f
    simp only [weylActFlag, coordFlag, Submodule.mem_map, weylLinEquiv,
      LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, coordSubspace, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩ k hk
      apply hg (σ.symm k)
      intro hmem
      apply hk
      simp only [coordFlagSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem ⊢
      rcases hmem with ⟨m, hm, hmk⟩
      refine ⟨m, hm, ?_⟩
      simp [Equiv.Perm.mul_apply, hmk]
    · intro hf
      refine ⟨fun k => f (σ k), ?_, ?_⟩
      · intro k hk
        apply hf (σ k)
        intro hmem
        apply hk
        simp only [coordFlagSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem ⊢
        rcases hmem with ⟨m, hm, hmk⟩
        refine ⟨m, hm, ?_⟩
        exact σ.injective (by simpa [Equiv.Perm.mul_apply] using hmk)
      · funext k
        simp
  rw [← h]
  cases h1 : weylActFlag n σ (coordFlag n u)
  cases h2 : coordFlag n (σ * u)
  rw [h1, h2] at hsub
  simp only at hsub
  subst hsub
  rfl

private lemma weylActFlag_injective (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (weylActFlag n σ) := by
  intro F G hFG
  have hsub : F.sub = G.sub := by
    funext i
    have hi : (weylActFlag n σ F).sub i = (weylActFlag n σ G).sub i :=
      congrArg (fun H => H.sub i) hFG
    dsimp [weylActFlag] at hi
    exact Submodule.map_injective_of_injective (weylLinEquiv n σ).injective hi
  cases F
  cases G
  simp only at hsub
  subst hsub
  rfl

private def s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def w0 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def wEx : Equiv.Perm (Fin 3) := s2 * s1

private lemma bruhat_s1_wEx : BruhatLE s1 wEx := by
  refine Relation.ReflTransGen.single ⟨0, 2, by decide, ?_, ?_⟩
  · decide
  · decide

private lemma eq_one_of_oppRankBound_le_one (s : Equiv.Perm (Fin 3))
    (h : ∀ i j : Fin 4, oppRankBound 3 s i j ≤ oppRankBound 3 1 i j) : s = 1 := by
  have h12 : oppRankBound 3 s 1 2 = 0 := by
    have := h 1 2
    have h0 : oppRankBound 3 (1 : Equiv.Perm (Fin 3)) 1 2 = 0 := by decide
    omega
  have h21 : oppRankBound 3 s 2 1 = 0 := by
    have := h 2 1
    have h0 : oppRankBound 3 (1 : Equiv.Perm (Fin 3)) 2 1 = 0 := by decide
    omega
  have hs0 : s 0 = 0 := by
    by_contra hne
    have hmem : (0 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => k.val < 1 ∧ 3 ≤ (s k).val + 2) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by decide, by omega⟩
    have hpos : 0 < oppRankBound 3 s 1 2 := Finset.card_pos.mpr ⟨0, hmem⟩
    omega
  have hs1 : s 1 = 1 := by
    have hne0 : s 1 ≠ 0 := by
      intro heq
      have : (1 : Fin 3) = 0 := s.injective (heq.trans hs0.symm)
      exact absurd this (by decide)
    have hlt2 : (s 1).val < 2 := by
      by_contra hge
      have hmem : (1 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => k.val < 2 ∧ 3 ≤ (s k).val + 1) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by decide, by omega⟩
      have hpos : 0 < oppRankBound 3 s 2 1 := Finset.card_pos.mpr ⟨1, hmem⟩
      omega
    exact Fin.ext (by omega)
  have hs2 : s 2 = 2 := by
    have hne0 : s 2 ≠ 0 := fun heq => absurd (s.injective (heq.trans hs0.symm)) (by decide)
    have hne1 : s 2 ≠ 1 := fun heq => absurd (s.injective (heq.trans hs1.symm)) (by decide)
    exact Fin.ext (by omega)
  ext k
  fin_cases k <;> simp [hs0, hs1, hs2]

private lemma eq_w0_of_rankBound_le_w0 (t : Equiv.Perm (Fin 3))
    (h : ∀ i j : Fin 4, rankBound 3 t i j ≤ rankBound 3 w0 i j) : t = w0 := by
  have h12 : rankBound 3 t 1 2 = 0 := by
    have := h 1 2
    have h0 : rankBound 3 w0 1 2 = 0 := by decide
    omega
  have h21 : rankBound 3 t 2 1 = 0 := by
    have := h 2 1
    have h0 : rankBound 3 w0 2 1 = 0 := by decide
    omega
  have ht0 : t 0 = 2 := by
    have hge : 2 ≤ (t 0).val := by
      by_contra hlt
      have hmem : (0 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => k.val < 1 ∧ (t k).val < 2) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by decide, by omega⟩
      have hpos : 0 < rankBound 3 t 1 2 := Finset.card_pos.mpr ⟨0, hmem⟩
      omega
    exact Fin.ext (by omega)
  have ht1 : t 1 = 1 := by
    have hne2 : t 1 ≠ 2 := fun heq => absurd (t.injective (heq.trans ht0.symm)) (by decide)
    have hge1 : 1 ≤ (t 1).val := by
      by_contra hlt
      have hmem : (1 : Fin 3) ∈ Finset.univ.filter (fun k : Fin 3 => k.val < 2 ∧ (t k).val < 1) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by decide, by omega⟩
      have hpos : 0 < rankBound 3 t 2 1 := Finset.card_pos.mpr ⟨1, hmem⟩
      omega
    exact Fin.ext (by omega)
  have ht2 : t 2 = 0 := by
    have hne2 : t 2 ≠ 2 := fun heq => absurd (t.injective (heq.trans ht0.symm)) (by decide)
    have hne1 : t 2 ≠ 1 := fun heq => absurd (t.injective (heq.trans ht1.symm)) (by decide)
    exact Fin.ext (by omega)
  ext k
  fin_cases k
  · simp [w0, ht0]
  · change (t 1).val = (w0 1).val; rw [ht1]; decide
  · simp [w0, ht2]

private lemma finite_check :
    ∀ s t : Equiv.Perm (Fin 3),
      (∀ i j : Fin 4, rankBound 3 t i j ≤ rankBound 3 1 i j) →
      (∀ i j : Fin 4, oppRankBound 3 s i j ≤ oppRankBound 3 1 i j) →
      (∀ i j : Fin 4, rankBound 3 t i j ≤ rankBound 3 w0 i j) →
      (∀ i j : Fin 4, oppRankBound 3 s i j ≤ oppRankBound 3 w0 i j) →
      (∀ i j : Fin 4, rankBound 3 t i j ≤ rankBound 3 s1 i j) ∧
      (∀ i j : Fin 4, oppRankBound 3 s i j ≤ oppRankBound 3 s1 i j) := by
  intro s t _ hs ht _
  have hs_eq : s = 1 := eq_one_of_oppRankBound_le_one s hs
  have ht_eq : t = w0 := eq_w0_of_rankBound_le_w0 t ht
  subst hs_eq
  subst ht_eq
  decide

private lemma main_proof :
    ¬ (∀ (n : ℕ) (σ v w : Equiv.Perm (Fin n)),
        BruhatLE v w →
        ∃ s t : Equiv.Perm (Fin n),
          BruhatLE s t ∧
          (weylActFlag n σ '' RichardsonVar n v w) = RichardsonVar n s t) := by
  intro hall
  rcases hall 3 s1 s1 wEx bruhat_s1_wEx with ⟨s, t, _, heq⟩
  have hs1_mem : coordFlag 3 s1 ∈ RichardsonVar 3 s1 wEx := by
    rw [coordFlag_mem_richardson_iff]
    decide
  have hwEx_mem : coordFlag 3 wEx ∈ RichardsonVar 3 s1 wEx := by
    rw [coordFlag_mem_richardson_iff]
    decide
  have h1_in_Rst : coordFlag 3 1 ∈ RichardsonVar 3 s t := by
    rw [← heq]
    refine ⟨coordFlag 3 s1, hs1_mem, ?_⟩
    rw [weylActFlag_coordFlag]
    have hprod : s1 * s1 = (1 : Equiv.Perm (Fin 3)) := by decide
    rw [hprod]
  have hw0_in_Rst : coordFlag 3 w0 ∈ RichardsonVar 3 s t := by
    rw [← heq]
    refine ⟨coordFlag 3 wEx, hwEx_mem, ?_⟩
    rw [weylActFlag_coordFlag]
    have hprod : s1 * wEx = w0 := by decide
    rw [hprod]
  rw [coordFlag_mem_richardson_iff] at h1_in_Rst hw0_in_Rst
  have hs1_in_Rst : coordFlag 3 s1 ∈ RichardsonVar 3 s t := by
    rw [coordFlag_mem_richardson_iff]
    exact finite_check s t h1_in_Rst.1 h1_in_Rst.2 hw0_in_Rst.1 hw0_in_Rst.2
  rw [← heq] at hs1_in_Rst
  rcases hs1_in_Rst with ⟨F, hF_mem, hF_eq⟩
  have h1_eq : weylActFlag 3 s1 (coordFlag 3 1) = coordFlag 3 s1 := by
    rw [weylActFlag_coordFlag, mul_one]
  have hF_is_1 : F = coordFlag 3 1 :=
    weylActFlag_injective 3 s1 (hF_eq.trans h1_eq.symm)
  rw [hF_is_1, coordFlag_mem_richardson_iff] at hF_mem
  have hfalse : ¬ (∀ i j : Fin 4, oppRankBound 3 s1 i j ≤ oppRankBound 3 1 i j) := by decide
  exact hfalse hF_mem.2

end OMA.S_mo_173139.Proof

theorem OMA.solution : type_of% @OMA.S_mo_173139.main :=
  OMA.S_mo_173139.Proof.main_proof
