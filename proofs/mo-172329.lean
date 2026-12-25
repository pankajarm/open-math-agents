import OMAStatements.S_mo_172329
import Mathlib

namespace OMA_H_S
open OMA.S_mo_172329

variable {A : Type} [Infinite A]

lemma fixed_mem (E : Finset A) (s : Sq A)
    (h : ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → act g s = s) : ∀ x, s.2 x ∈ E := by
  classical
  intro x
  by_contra hx
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (E ∪ Finset.univ.image s.2)
  rw [Finset.mem_union, not_or] at hb
  have h1 := h (Equiv.swap (s.2 x) b) (fun a ha => by
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact hx ha
    · rintro rfl; exact hb.1 ha)
  obtain ⟨n, e⟩ := s
  simp only [act, Sigma.mk.injEq, heq_eq_eq, true_and] at h1
  have h2 := DFunLike.congr_fun h1 x
  simp at h2
  exact hb.2 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, h2.symm⟩)

def j (E : Finset A) (p : Σ k : ℕ, Fin k ↪ E) : Sq A :=
  ⟨p.1, p.2.trans (Function.Embedding.subtype _)⟩

lemma j_inj (E : Finset A) : Function.Injective (j E) := by
  rintro ⟨n, e⟩ ⟨m, e'⟩ h
  simp only [j, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have h := eq_of_heq h
  congr 1
  ext x
  exact DFunLike.congr_fun h x

noncomputable def T (E : Finset A) (i : ℕ) : Finset (Sq A) := by
  classical
  exact (((Finset.range (E.card+1)).filter (fun k => k % 2 = i)).sigma
    (fun k => (Finset.univ : Finset (Fin k ↪ E)))).image (j E)

lemma mem_T (E : Finset A) (i : ℕ) (s : Sq A) :
    s ∈ T E i ↔ s.1 % 2 = i ∧ ∀ x, s.2 x ∈ E := by
  classical
  unfold T
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k, e⟩, h, rfl⟩
    simp at h
    exact ⟨h.2, fun x => (e x).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, e⟩ := s
    let e' : Fin n ↪ E := ⟨fun x => ⟨e x, h2 x⟩, fun a b h => e.injective (Subtype.ext_iff.1 h)⟩
    refine ⟨⟨n, e'⟩, ?_, rfl⟩
    have := Fintype.card_le_of_embedding e'
    simp at this
    simp
    exact ⟨by omega, h1⟩

def c (n i : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), if k % 2 = i then n.descFactorial k else 0

lemma card_T (E : Finset A) (i : ℕ) : (T E i).card = c E.card i := by
  classical
  unfold T c
  rw [Finset.card_image_of_injective _ (j_inj E), Finset.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.card_univ, Fintype.card_embedding_eq]
  simp

lemma c0 (n : ℕ) : c (n+1) 0 = 1 + (n+1) * c n 1 := by
  unfold c
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.succ_descFactorial_succ]
  by_cases h : k % 2 = 1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_zero]

lemma c1 (n : ℕ) : c (n+1) 1 = (n+1) * c n 0 := by
  unfold c
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.zero_mod, zero_ne_one, if_false, add_zero]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Nat.succ_descFactorial_succ]
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_zero]

lemma step (n : ℕ) : (c (n+1) 0 : ℤ) - c (n+1) 1 = 1 - (n+1) * ((c n 0 : ℤ) - c n 1) := by
  rw [c0, c1]; push_cast; ring

lemma even_gt (m : ℕ) : (1:ℤ) ≤ (c (2*m) 0 : ℤ) - c (2*m) 1 := by
  induction m with
  | zero => simp [c]
  | succ m ih =>
    have a := step (2*m)
    have b := step (2*m+1)
    have h1 : (c (2*m+1) 0 : ℤ) - c (2*m+1) 1 ≤ 0 := by
      rw [a]; push_cast; nlinarith
    rw [show 2*(m+1) = 2*m+1+1 by ring, b]
    push_cast at h1 ⊢; nlinarith

lemma odd_lt (m : ℕ) : (c (2*(m+1)+1) 0 : ℤ) - c (2*(m+1)+1) 1 < 0 := by
  have h := even_gt (m+1)
  rw [step (2*(m+1))]
  push_cast at h ⊢; nlinarith

lemma noLe (i k : ℕ) (hi : ∀ s : Sq A, s ∈ S A i ↔ s.1 % 2 = i)
    (hk : ∀ E : Finset A, ∃ n, E.card ≤ n ∧ c n k < c n i) : ¬ Le (S A i) (S A k) := by
  rintro ⟨f, ⟨E, hE⟩, hm, hinj⟩
  obtain ⟨n, hn, hlt⟩ := hk E
  obtain ⟨F, hEF, hF⟩ := Infinite.exists_superset_card_eq E n hn
  have : (T F i).card ≤ (T F k).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, mem_T] at hs
      have hsS : s ∈ S A i := (hi s).2 hs.1
      rw [Finset.mem_coe, mem_T]
      refine ⟨hm hsS, fixed_mem F (f s) (fun g hg => ?_)⟩
      have hs' : act g s = s := by
        obtain ⟨m, e⟩ := s
        simp only [act, Sigma.mk.injEq, heq_eq_eq, true_and]
        ext x
        exact hg _ (hs.2 x)
      rw [← hE g (fun a ha => hg a (hEF ha)) s hsS, hs']
    · intro a ha b hb h
      rw [Finset.mem_coe, mem_T] at ha hb
      exact hinj ((hi a).2 ha.1) ((hi b).2 hb.1) h
  rw [card_T, card_T, hF] at this
  omega

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_172329.main := by
  intro A _
  refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
  · classical
    rintro ⟨f, ⟨E, hE⟩, _, hinj⟩
    have h : ∀ n, f n ∈ ((OMA_H_S.T E 0 ∪ OMA_H_S.T E 1 : Finset _) : Set (OMA.S_mo_172329.Sq A)) := by
      intro n
      have := OMA_H_S.fixed_mem E (f n) (fun g hg => hE g hg n)
      rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, OMA_H_S.mem_T, OMA_H_S.mem_T]
      rcases Nat.mod_two_eq_zero_or_one (f n).1 with h | h
      · exact Or.inl ⟨h, this⟩
      · exact Or.inr ⟨h, this⟩
    exact Set.infinite_of_injective_forall_mem hinj h (Finset.finite_toSet _)
  · have e : ∀ m : ℕ, Nonempty (Fin (2*m+i) ↪ A) := fun m =>
      ⟨Fin.valEmbedding.trans (Infinite.natEmbedding A)⟩
    refine Set.infinite_of_injective_forall_mem
      (f := fun m => (⟨2*m+i, Classical.choice (e m)⟩ : OMA.S_mo_172329.Sq A)) ?_ ?_
    · intro a b h
      have := congrArg Sigma.fst h
      simp at this
      omega
    · intro m
      show (2*m+i) % 2 = i
      omega
  · refine OMA_H_S.noLe 0 1 (fun s => Iff.rfl) (fun E => ⟨2 * E.card, by omega, ?_⟩)
    have := OMA_H_S.even_gt E.card
    omega
  · refine OMA_H_S.noLe 1 0 (fun s => Iff.rfl) (fun E => ⟨2 * (E.card+1)+1, by omega, ?_⟩)
    have := OMA_H_S.odd_lt E.card
    omega
