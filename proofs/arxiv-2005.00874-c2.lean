import OMAStatements.S_arxiv_2005_00874_c2
import Mathlib


open OMA.S_arxiv_2005_00874_c2

namespace Kry
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def S (X : Module.End K V) (v : V) (m : ℕ) : Submodule K V :=
  Submodule.span K ((fun k : ℕ => (X ^ k) v) '' Set.Iio m)

theorem mem_S (X : Module.End K V) (v : V) {k m : ℕ} (h : k < m) : (X ^ k) v ∈ S X v m :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem S_le {X : Module.End K V} {v : V} {m : ℕ} {W : Submodule K V} (h : ∀ k < m, (X ^ k) v ∈ W) :
    S X v m ≤ W := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

theorem S_zero (X : Module.End K V) (v : V) : S X v 0 = ⊥ :=
  le_bot_iff.1 (S_le fun k hk => absurd hk (Nat.not_lt_zero k))

theorem S_mono (X : Module.End K V) (v : V) : Monotone (S X v) := fun _ _ h =>
  S_le fun _ hk => mem_S X v (lt_of_lt_of_le hk h)

theorem S_succ (X : Module.End K V) (v : V) (m : ℕ) :
    S X v (m + 1) = S X v m ⊔ Submodule.span K {(X ^ m) v} := by
  apply le_antisymm
  · refine S_le fun k hk => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact Submodule.mem_sup_left (mem_S X v h)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · refine sup_le (S_mono X v (Nat.le_succ m)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mem_S X v (Nat.lt_succ_self m)

theorem S_stable {X : Module.End K V} {v : V} {m : ℕ} (h : (X ^ m) v ∈ S X v m) :
    (S X v m).map X ≤ S X v m := by
  rw [S, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  change X ((X ^ k) v) ∈ S X v m
  rw [← Module.End.mul_apply, ← pow_succ']
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h' | h'
  · exact mem_S X v h'
  · rw [show k + 1 = m from h']; exact h

theorem pow_mem {X : Module.End K V} {W : Submodule K V} (h : W.map X ≤ W) {v : V} (hv : v ∈ W) (k : ℕ) :
    (X ^ k) v ∈ W := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h ⟨_, ih, rfl⟩

variable [FiniteDimensional K V]

theorem finrank_S_le (X : Module.End K V) (v : V) (m : ℕ) : finrank K (S X v m) ≤ m := by
  induction m with
  | zero => rw [S_zero]; simp
  | succ m ih =>
    rw [S_succ]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ih ?_)
    exact (finrank_span_le_card {(X ^ m) v}).trans (by simp)

theorem finrank_S_succ {X : Module.End K V} {v : V} {m : ℕ} (h : (X ^ m) v ∉ S X v m)
    (hm : finrank K (S X v m) = m) : finrank K (S X v (m + 1)) = m + 1 := by
  apply le_antisymm (finrank_S_le X v (m + 1))
  have : S X v m < S X v (m + 1) := lt_of_le_of_ne (S_mono X v (Nat.le_succ m)) fun e =>
    h (by rw [e]; exact mem_S X v (Nat.lt_succ_self m))
  have := Submodule.finrank_lt_finrank_of_lt this
  omega

theorem cyc_not_mem {X : Module.End K V} {v : V} (hv : Submodule.span K (Set.range fun k : ℕ => (X ^ k) v) = ⊤)
    {m : ℕ} (h0 : 0 < m) (hm : m < finrank K V) : (X ^ m) v ∉ S X v m := by
  intro h
  have h1 := S_stable h
  have h2 : (⊤ : Submodule K V) ≤ S X v m := by
    rw [← hv, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact pow_mem h1 (by simpa using mem_S X v h0) k
  have h3 := finrank_S_le X v m
  rw [top_le_iff.1 h2, finrank_top] at h3
  omega

theorem cyc_finrank {X : Module.End K V} {v : V} (hv0 : v ≠ 0)
    (hv : Submodule.span K (Set.range fun k : ℕ => (X ^ k) v) = ⊤)
    (m : ℕ) (hm : m ≤ finrank K V) : finrank K (S X v m) = m := by
  induction m with
  | zero => rw [S_zero]; simp
  | succ m ih =>
    refine finrank_S_succ ?_ (ih (by omega))
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simpa [S] using hv0
    · exact cyc_not_mem hv h (by omega)

theorem S_one (X : Module.End K V) (v : V) : S X v 1 = Submodule.span K {v} := by
  rw [S_succ]; simp [S]

theorem bij [Nontrivial V] (X : Module.End K V) :
    Set.BijOn (krylovFlag X) (cyclicLines X) (hessenbergOpen X) := by
  have hn : 0 < finrank K V := finrank_pos
  have hk : ∀ p i, krylovFlag X p i = S X p.rep i := fun _ _ => rfl
  refine ⟨fun p hp => ⟨⟨fun i j h => S_mono X p.rep h, fun i => ?_, fun i j hij => ?_⟩, fun i h0 hi hs => ?_⟩,
    fun p hp p' hp' e => ?_, fun F hF => ?_⟩
  · exact cyc_finrank p.rep_nonzero hp i (by omega)
  · rw [hk, hk, S, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    change X ((X ^ k) p.rep) ∈ S X p.rep j
    rw [← Module.End.mul_apply, ← pow_succ']
    exact mem_S X _ (by have : k < i := hk; omega)
  · exact cyc_not_mem hp h0 hi (pow_mem hs (show p.rep ∈ S X p.rep i by simpa using mem_S X p.rep h0) i)
  · have h1 := congrFun e ⟨1, by omega⟩
    rw [hk, hk] at h1
    simp only [S_one] at h1
    apply Projectivization.submodule_injective
    rw [← p.mk_rep, ← p'.mk_rep, Projectivization.submodule_mk, Projectivization.submodule_mk]
    exact h1
  · obtain ⟨⟨hmono, hdim, hX⟩, hns⟩ := hF
    obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1
      (show finrank K (F ⟨1, by omega⟩) = 1 from hdim _)
    have hv0 : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
    set p : Projectivization K V := Projectivization.mk K (v : V) hv0
    have hF1 : F ⟨1, by omega⟩ = Submodule.span K {p.rep} := by
      have h1 : Submodule.span K {p.rep} = Submodule.span K {(v : V)} := by
        rw [← Projectivization.submodule_mk _ p.rep_nonzero, p.mk_rep, Projectivization.submodule_mk]
      rw [h1]
      apply le_antisymm
      · intro w hw
        obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
        exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
      · rw [Submodule.span_singleton_le_iff_mem]; exact v.2
    have key : ∀ (m : ℕ) (hm : m < finrank K V + 1), F ⟨m, hm⟩ = S X p.rep m := by
      intro m
      induction m with
      | zero =>
        intro hm
        have : finrank K (F ⟨0, hm⟩) = 0 := hdim _
        rw [Submodule.finrank_eq_zero.1 this]; simp [S]
      | succ m ih =>
        intro hm
        rcases Nat.eq_zero_or_pos m with rfl | h0
        · rw [S_one]; exact hF1
        · have h1 := ih (by omega)
          have h2 : (X ^ m) p.rep ∉ S X p.rep m := fun h => by
            refine hns ⟨m, by omega⟩ h0 (by simp only; omega) ?_
            rw [h1]; exact S_stable h
          have h3 : finrank K (S X p.rep m) = m := by rw [← h1]; exact hdim _
          symm
          apply Submodule.eq_of_le_of_finrank_eq
          · refine S_le fun k hk => ?_
            have h4 := hX ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
            rw [h1] at h4
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
            · have : F ⟨m, by omega⟩ ≤ F ⟨m + 1, hm⟩ := hmono (Nat.le_succ m)
              rw [h1] at this
              exact this (mem_S X _ h)
            · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
              rw [pow_succ', Module.End.mul_apply]
              exact h4 ⟨_, mem_S X _ (Nat.lt_succ_self l), rfl⟩
          · rw [finrank_S_succ h2 h3]; exact (hdim ⟨m + 1, hm⟩).symm
    refine ⟨p, ?_, ?_⟩
    · have h1 := key (finrank K V) (by omega)
      have h2 : F ⟨finrank K V, by omega⟩ = ⊤ := Submodule.eq_top_of_finrank_eq (hdim _)
      rw [h2] at h1
      refine top_le_iff.1 (h1.le.trans (S_le fun k _ => Submodule.subset_span ⟨k, rfl⟩))
    · funext i; exact (key i i.2).symm

theorem nonreg [Nontrivial V] (X : Module.End K V) (h : (minpoly K X).natDegree < finrank K V) :
    hessenbergOpen X = ∅ := by
  rw [← (bij X).image_eq, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hint : IsIntegral K X := Algebra.IsIntegral.isIntegral X
  refine cyc_not_mem hp (minpoly.natDegree_pos hint) h ?_
  have h1 := minpoly.aeval K X
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hint).coeff_natDegree, one_smul] at h1
  have h2 := LinearMap.congr_fun (eq_neg_of_add_eq_zero_right h1) p.rep
  rw [h2, LinearMap.neg_apply, LinearMap.sum_apply]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => ?_)
  exact Submodule.smul_mem _ _ (mem_S X _ (Finset.mem_range.1 hk))

end Kry

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874_c2.main := by
  intro K V _ _ _ _ _ X
  exact ⟨Kry.bij X, Kry.nonreg X⟩
