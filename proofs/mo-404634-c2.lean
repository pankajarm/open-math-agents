import OMAStatements.S_mo_404634_c2
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

open OMA.S_mo_404634_c2

private theorem forced {G H : List ℕ} {r q : ℕ → ℕ} (h : exactRanks G H r q)
    (k : ℕ) (hz : rk H k = 0 ∨ rk G k = 0)
    (ho : rk H (k+1) = 0 ∨ rk G (k+1) = 0)
    (he : rk H k + rk G (k+1) = 1) : q (k+1) = 1 := by
  have := h.2 k
  have a := h.1 k
  have b := h.1 (k+1)
  omega

private theorem support {G H : List ℕ} {r q : ℕ → ℕ} (h : exactRanks G H r q) :
    ∀ k, q (k+1) ≠ 0 → k ∈ H ∨ k+1 ∈ G := by
  intro k hn
  by_cases a : k ∈ H
  · exact Or.inl a
  by_cases b : k+1 ∈ G
  · exact Or.inr b
  have e := h.2 k
  simp [rk,a,b] at e
  omega

theorem OMA.solution : type_of% @OMA.S_mo_404634_c2.main := by
  intro r q
  constructor
  · intro h
    have hl : ∀ k ∈ [12,20,39,47,59], q k = 1 := by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl
      · exact forced h 11 (by decide) (by decide) (by decide)
      · exact forced h 19 (by decide) (by decide) (by decide)
      · exact forced h 38 (by decide) (by decide) (by decide)
      · exact forced h 46 (by decide) (by decide) (by decide)
      · exact forced h 58 (by decide) (by decide) (by decide)
    refine ⟨hl,support h,?_⟩
    rintro ⟨u,v,hs⟩
    have h12 := hs 12 (by decide) (by rw [hl 12 (by decide)]; decide)
    have h20 := hs 20 (by decide) (by rw [hl 20 (by decide)]; decide)
    have h39 := hs 39 (by decide) (by rw [hl 39 (by decide)]; decide)
    omega
  · intro h
    have hl : ∀ k ∈ [10,18,19,27,35], q k = 1 := by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl
      · exact forced h 9 (by decide) (by decide) (by decide)
      · exact forced h 17 (by decide) (by decide) (by decide)
      · exact forced h 18 (by decide) (by decide) (by decide)
      · exact forced h 26 (by decide) (by decide) (by decide)
      · exact forced h 34 (by decide) (by decide) (by decide)
    refine ⟨hl,support h,?_⟩
    rintro ⟨u,v,hs⟩
    have h10 := hs 10 (by decide) (by rw [hl 10 (by decide)]; decide)
    have h18 := hs 18 (by decide) (by rw [hl 18 (by decide)]; decide)
    have h19 := hs 19 (by decide) (by rw [hl 19 (by decide)]; decide)
    omega
