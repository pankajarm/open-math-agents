import OMAStatements.S_mo_166193
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_166193

theorem sumGeLen {X : Type} (d : X → Nat) (hd : ∀ x, 1 ≤ d x) (l : List X) :
    l.length ≤ sum d l := by
  induction l with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum, List.length_cons]; have := hd x; omega

theorem sumPos (l : List Nat) (hl : l ≠ []) : 1 ≤ sum (fun j => j + 1) l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => simp only [sum]; omega

theorem sumNil {X : Type} (d : X → Nat) : sum d [] = 0 := rfl

theorem existsTerm {K : Type} (add : K → K → K) (zero : K) (hz : add zero zero = zero)
    (l : List K) (h : expand add zero l ≠ zero) : ∃ t ∈ l, t ≠ zero := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    by_cases hx : x = zero
    · by_cases hxs : expand add zero xs = zero
      · exact absurd (by simp only [expand]; rw [hx, hxs, hz]) h
      · obtain ⟨t, ht, ht0⟩ := ih hxs
        exact ⟨t, List.mem_cons_of_mem _ ht, ht0⟩
    · exact ⟨x, List.mem_cons_self, hx⟩

end OMA.S_mo_166193

theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K zero add deg bad rank det terms factors hz hdeg hrank hexp hfac
  have part1 : (∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q := by
    intro hb q
    have hd1 : ∀ i, 1 ≤ deg i := by
      intro i
      have := OMA.S_mo_166193.sumPos (bad i) (hb i)
      have := hdeg i
      omega
    obtain ⟨t, ht, ht0⟩ := OMA.S_mo_166193.existsTerm add zero hz _ (hexp q)
    obtain ⟨hl, w, hw⟩ := hfac q t ht ht0
    have := OMA.S_mo_166193.sumGeLen deg hd1 (factors q t)
    omega
  refine ⟨part1, fun hq => ⟨fun hpos i hbi => ?_, fun hb q => ?_⟩⟩
  · obtain ⟨q, hq'⟩ := hq i
    have := hdeg i
    rw [hbi, OMA.S_mo_166193.sumNil] at this
    have := hpos q
    omega
  · have := part1 hb q
    have := hrank q
    omega
