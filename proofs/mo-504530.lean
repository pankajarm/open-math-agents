import OMAStatements.S_mo_504530
import Mathlib

namespace OMA.W504530
open Finset

/-- What the magician sees when position `i` is turned face-down. -/
def obs (a : Fin 27 ↪ Fin 52) (i : Fin 27) : Fin 27 × (Fin 26 → Fin 52) :=
  (i, fun j => a (i.succAbove j))

noncomputable def T (a : Fin 27 ↪ Fin 52) : Finset (Fin 27 × (Fin 26 → Fin 52)) := by
  classical exact univ.image (obs a)

lemma mem_T {a : Fin 27 ↪ Fin 52} {o : Fin 27 × (Fin 26 → Fin 52)} :
    o ∈ T a ↔ o = obs a o.1 := by
  classical
  unfold T
  rw [mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩; rfl
  · intro h; exact ⟨o.1, mem_univ _, h.symm⟩

lemma card_T (a : Fin 27 ↪ Fin 52) : #(T a) = 27 := by
  classical
  unfold T
  rw [card_image_of_injective _ (fun i i' h => congrArg Prod.fst h)]
  simp

lemma below_le (o : Fin 27 × (Fin 26 → Fin 52)) (s : Finset (Fin 27 ↪ Fin 52)) :
    #(s.filter (fun a => o ∈ T a)) ≤ 26 := by
  classical
  rcases (s.filter (fun a => o ∈ T a)).eq_empty_or_nonempty with h | ⟨a0, ha0⟩
  · simp [h]
  obtain ⟨i, v⟩ := o
  have ha0' := mem_T.1 (mem_filter.1 ha0).2
  simp only [obs, Prod.mk.injEq, true_and] at ha0'
  have hv : Function.Injective v := by
    rw [ha0']
    exact a0.injective.comp (Fin.succAbove_right_injective)
  have hinj : Set.InjOn (fun a : Fin 27 ↪ Fin 52 => a i) (s.filter (fun a => (i, v) ∈ T a)) := by
    intro a ha b hb hab
    have ha' := mem_T.1 (mem_filter.1 ha).2
    have hb' := mem_T.1 (mem_filter.1 hb).2
    simp only [obs, Prod.mk.injEq, true_and] at ha' hb'
    apply DFunLike.ext
    intro k
    by_cases hk : k = i
    · subst hk; exact hab
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have h1 := congrFun ha' j
      have h2 := congrFun hb' j
      rw [← h1, ← h2]
  have hsub : (s.filter (fun a => (i, v) ∈ T a)).image (fun a : Fin 27 ↪ Fin 52 => a i) ⊆
      univ \ univ.image v := by
    intro c hc
    rw [mem_image] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    have ha' := mem_T.1 (mem_filter.1 ha).2
    simp only [obs, Prod.mk.injEq, true_and] at ha'
    rw [mem_sdiff, mem_image]
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨j, -, hj⟩
    rw [ha'] at hj
    exact Fin.succAbove_ne i j (a.injective hj)
  have h1 := card_le_card hsub
  rw [card_image_of_injOn hinj, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hv] at h1
  simpa using h1

lemma hall : ∃ f : (Fin 27 ↪ Fin 52) → Fin 27 × (Fin 26 → Fin 52),
    Function.Injective f ∧ ∀ a, f a ∈ T a := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
  intro s
  have := Finset.card_mul_le_card_mul (fun a o => o ∈ T a) (s := s) (t := s.biUnion T)
    (m := 27) (n := 26) ?_ ?_
  · omega
  · intro a ha
    refine (card_T a).symm.le.trans (card_le_card ?_)
    intro o ho
    rw [Finset.bipartiteAbove, mem_filter]
    exact ⟨mem_biUnion.2 ⟨a, ha, ho⟩, ho⟩
  · intro o _
    exact below_le o s

end OMA.W504530

theorem OMA.solution : type_of% @OMA.S_mo_504530.main := by
  classical
  obtain ⟨f, hf, hT⟩ := OMA.W504530.hall
  refine ⟨fun a => (f a).1, fun i v => if h : ∃ a, f a = (i, v) then h.choose i else 0, ?_⟩
  intro a
  have hfa : f a = ((f a).1, fun j => a ((f a).1.succAbove j)) := OMA.W504530.mem_T.1 (hT a)
  have hex : ∃ b, f b = ((f a).1, fun j => a ((f a).1.succAbove j)) := ⟨a, hfa⟩
  simp only [dif_pos hex]
  have : hex.choose = a := hf (hex.choose_spec.trans hfa.symm)
  rw [this]
