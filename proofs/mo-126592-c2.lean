import OMAStatements.S_mo_126592_c2
import Mathlib

open OMA.S_mo_126592_c2

namespace W6Kanamori

lemma hist_eq {X : Type} (s t : Strategy X) (n : ℕ) :
    hist s t n = List.ofFn fun i : Fin n => play s t i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]; simp [hist, play]

lemma follows_I {X : Type} (s t : Strategy X) : follows 0 s (play s t) := by
  intro n hn; rw [← hist_eq]; simp [play, hn]

lemma follows_II {X : Type} (s t : Strategy X) : follows 1 t (play s t) := by
  intro n hn; rw [← hist_eq]; simp [play, hn]

lemma play_zero {X : Type} (s t : Strategy X) : play s t 0 = s [] := by simp [play, hist]

lemma second {X : Type} (dec : (ℕ → X) → X) (t : Strategy X)
    (ht : ∀ p, follows 1 t p → p ∉ kanamori dec) (α : X) :
    dec (oddPart (play (fun _ => α) t)) = α := by
  have := ht _ (follows_II (fun _ => α) t)
  simp only [kanamori, Set.mem_ofPred_eq, not_not] at this
  rw [this, play_zero]

end W6Kanamori

open W6Kanamori in
theorem OMA.solution : type_of% @OMA.S_mo_126592_c2.main := by
  intro X _ dec
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun t ht α => second dec t ht α⟩
  · rintro ⟨s, hs⟩ hsurj
    obtain ⟨y, hy⟩ := hsurj (s [])
    let t : Strategy X := fun h => y (h.length / 2)
    have hp := hs _ (follows_I s t)
    apply hp
    have : oddPart (play s t) = y := by
      funext m
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (hist s t (2 * m + 1)).length = 2 * m + 1 := by rw [hist_eq]; simp
      simp only [oddPart, play, h1, one_ne_zero, if_false, t, h2]
      congr 1; omega
    rw [this, hy, play_zero]
  · intro hns
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨α, hα⟩ := hns
    refine ⟨fun _ => α, fun p hp => ?_⟩
    have h0 : p 0 = α := hp 0 rfl
    simp only [kanamori, Set.mem_ofPred_eq, h0]
    exact hα _
  · rintro ⟨t, ht⟩ α
    exact ⟨_, second dec t ht α⟩
  · intro hsurj
    choose r hr using hsurj
    refine ⟨fun h => r (h.headD default) (h.length / 2), fun p hp => ?_⟩
    simp only [kanamori, Set.mem_ofPred_eq, not_not]
    have : oddPart p = r (p 0) := by
      funext m
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      rw [oddPart, hp _ h1]
      have hl : (List.ofFn fun i : Fin (2 * m + 1) => p i).headD default = p 0 := by
        rw [List.ofFn_succ]; rfl
      simp only [hl, List.length_ofFn]
      congr 1; omega
    rw [this, hr]
