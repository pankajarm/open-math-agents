import OMAStatements.S_mo_487393
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_487393

theorem chain_of_not_wf_x2 {β : Type} (r : β → β → Prop) (h : ¬ WellFounded r) :
    ∃ s : ℕ → β, ∀ k, r (s (k + 1)) (s k) := by
  have h0 : ∃ a, ¬ Acc r a := by
    by_contra hc
    push Not at hc
    exact h ⟨hc⟩
  have step : ∀ a : {a // ¬ Acc r a}, ∃ b : {b // ¬ Acc r b}, r b.1 a.1 := by
    intro a
    by_contra hc
    push Not at hc
    exact a.2 (Acc.intro a.1 (fun b hb => by
      by_contra hnb
      exact hc ⟨b, hnb⟩ hb))
  choose next hnext using step
  obtain ⟨a0, ha0⟩ := h0
  refine ⟨fun k => (next^[k] ⟨a0, ha0⟩).1, fun k => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hnext _

theorem branch_of_chain_x2 {α : Type} (T : Set (List α)) (hT : IsTree T) (s : ℕ → T)
    (hs : ∀ k, StrictExt T (s (k + 1)) (s k)) :
    ∃ f : ℕ → α, ∀ n : ℕ, (List.range n).map f ∈ T := by
  have mono : ∀ m m', m ≤ m' → (s m).1 <+: (s m').1 := by
    intro m m' hmm
    induction m', hmm using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ k _ ih => exact ih.trans (hs k).1
  have len : ∀ m, m ≤ (s m).1.length := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := (hs k).1.length_le
      have h2 : (s k).1.length ≠ (s (k + 1)).1.length := fun he =>
        (hs k).2 ((hs k).1.eq_of_length he)
      omega
  let f : ℕ → α := fun n => (s (n + 1)).1[n]'(by have := len (n + 1); omega)
  refine ⟨f, fun n => ?_⟩
  have e : (List.range n).map f = (s n).1.take n := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take]
      have := len n; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, f]
      simp only [List.length_map, List.length_range] at h1
      exact (mono (i + 1) n (by omega)).getElem _
  rw [e]
  exact hT _ _ (List.take_prefix _ _) (s n).2

theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T hT
  refine ⟨⟨fun hno => ?_, fun hwf => ?_⟩, ⟨fun hwf => ?_, fun ⟨r, hr⟩ => ?_⟩⟩
  · by_contra hn
    obtain ⟨s, hs⟩ := chain_of_not_wf_x2 _ hn
    exact hno (branch_of_chain_x2 T hT s hs)
  · rintro ⟨f, hf⟩
    let g : ℕ → T := fun n => ⟨(List.range n).map f, hf n⟩
    have hg : ∀ n, StrictExt T (g (n + 1)) (g n) := by
      intro n
      refine ⟨?_, ?_⟩
      · show (List.range n).map f <+: (List.range (n + 1)).map f
        rw [List.range_succ, List.map_append]
        exact List.prefix_append _ _
      · intro he
        have := congrArg List.length he
        simp [g] at this
    obtain ⟨a, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range g) ⟨g 0, 0, rfl⟩
    exact hmin (g (n + 1)) ⟨n + 1, rfl⟩ (hg n)
  · exact ⟨fun σ => (hwf.apply σ).rank, fun σ τ h => Acc.rank_lt_of_rel (hwf.apply σ) h⟩
  · exact Subrelation.wf (fun {τ σ} h => hr σ τ h) (InvImage.wf r Ordinal.lt_wf)
