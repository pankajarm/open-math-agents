import OMAStatements.S_opg_what_are_hyperfuncoids_isomorphic_to_c2
import Mathlib

/-!
Proof. For a finite index set, the complement of a product is a finite union of products and
Gamma is closed under finite intersections, so Gamma is closed under complement. If S in Gamma is
not in H, write the complement of S as a finite union of products P_k; each P_k misses S, so (by
the hypothesis) P_k is not in meet-FCD(H), giving T_k in H disjoint from P_k; the meet of the T_k is
in H and lies inside S, so S is in H by upward closure, a contradiction.
-/

open Set

namespace HyperG3

open OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

theorem gamma_inter {ι : Type} {A : ι → Type} {S T : Set (∀ i, A i)}
    (hS : S ∈ Gamma A) (hT : T ∈ Gamma A) : S ∩ T ∈ Gamma A := by
  obtain ⟨n, B, rfl⟩ := hS
  obtain ⟨m, C, rfl⟩ := hT
  refine ⟨n * m, fun q i => B (finProdFinEquiv.symm q).1 i ∩ C (finProdFinEquiv.symm q).2 i, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_univ_pi]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩
    refine ⟨finProdFinEquiv (k, k'), fun i => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hk i, hk' i⟩
  · rintro ⟨q, hq⟩
    exact ⟨⟨_, fun i => (hq i).1⟩, ⟨_, fun i => (hq i).2⟩⟩

theorem gamma_univ {ι : Type} {A : ι → Type} : (univ : Set (∀ i, A i)) ∈ Gamma A := by
  refine ⟨1, fun _ _ => univ, ?_⟩
  ext x
  simp

theorem gamma_iInter {ι : Type} {A : ι → Type} :
    ∀ (n : ℕ) (F : Fin n → Set (∀ i, A i)), (∀ k, F k ∈ Gamma A) → (⋂ k, F k) ∈ Gamma A := by
  intro n
  induction n with
  | zero =>
    intro F _
    simpa using (gamma_univ (A := A))
  | succ n ih =>
    intro F hF
    have h : (⋂ k, F k) = F 0 ∩ ⋂ k : Fin n, F k.succ := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [h]
    exact gamma_inter (hF 0) (ih _ fun k => hF k.succ)

theorem gamma_compl_pi {ι : Type} [Finite ι] {A : ι → Type} (B : ∀ i, Set (A i)) :
    (univ.pi B)ᶜ ∈ Gamma A := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨N, fun k => Function.update (fun j => (univ : Set (A j))) (e.symm k) (B (e.symm k))ᶜ, ?_⟩
  ext x
  simp only [mem_compl_iff, mem_iUnion, univ_pi_update_univ, mem_preimage, Function.eval,
    mem_univ_pi, not_forall]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hi
  · rintro ⟨k, hk⟩
    exact ⟨e.symm k, hk⟩

theorem gamma_compl {ι : Type} [Finite ι] {A : ι → Type} {S : Set (∀ i, A i)}
    (hS : S ∈ Gamma A) : Sᶜ ∈ Gamma A := by
  obtain ⟨n, B, rfl⟩ := hS
  rw [compl_iUnion]
  exact gamma_iInter n _ fun k => gamma_compl_pi (B k)

theorem hyp_iInter {ι : Type} {A : ι → Type} (H : Hyperfuncoid A) :
    ∀ (n : ℕ) (T : Fin n → Set (∀ i, A i)), (∀ k, T k ∈ H.sets) → (⋂ k, T k) ∈ H.sets := by
  intro n
  induction n with
  | zero =>
    intro T _
    simpa using H.univ_mem
  | succ n ih =>
    intro T hT
    have h : (⋂ k, T k) = T 0 ∩ ⋂ k : Fin n, T k.succ := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [h]
    exact H.inter_mem (hT 0) (ih _ fun k => hT k.succ)

theorem recover {ι : Type} [Finite ι] {A : ι → Type} (H : Hyperfuncoid A) :
    H.sets = {S | S ∈ Gamma A ∧ ∀ L ∈ meetFCD H, (univ.pi L ∩ S).Nonempty} := by
  ext S
  constructor
  · intro hS
    exact ⟨H.subset_gamma S hS, fun L hL => hL S hS⟩
  · rintro ⟨hG, hL⟩
    by_contra hSn
    obtain ⟨m, C, hC⟩ := gamma_compl hG
    have hk : ∀ k, ∃ T ∈ H.sets, ¬ (univ.pi (C k) ∩ T).Nonempty := by
      intro k
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      obtain ⟨x, hx1, hx2⟩ := hL (C k) hno
      have hxc : x ∈ Sᶜ := by
        rw [hC]
        exact mem_iUnion.mpr ⟨k, hx1⟩
      exact hxc hx2
    choose T hTH hTd using hk
    have hI := hyp_iInter H m T hTH
    have hsub : (⋂ k, T k) ⊆ S := by
      intro x hx
      by_contra hxS
      have hxc : x ∈ Sᶜ := hxS
      rw [hC] at hxc
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hxc
      exact hTd k ⟨x, hxk, mem_iInter.mp hx k⟩
    exact hSn (H.upward hI hG hsub)

theorem hyper_result : ∀ (ι : Type) [Finite ι] (A : ι → Type),
    Function.Injective (meetFCD (A := A)) ∧
    ∀ H : Hyperfuncoid A,
      H.sets = {S | S ∈ Gamma A ∧ ∀ L ∈ meetFCD H, (univ.pi L ∩ S).Nonempty} := by
  intro ι _ A
  refine ⟨?_, recover⟩
  intro H1 H2 h
  have hs : H1.sets = H2.sets := by
    rw [recover H1, recover H2, h]
  cases H1
  cases H2
  cases hs
  rfl

end HyperG3

theorem OMA.solution : type_of% @OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2.main :=
  HyperG3.hyper_result
