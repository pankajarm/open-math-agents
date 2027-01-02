import OMAStatements.S_mo_348999_c2
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_348999_c2

theorem OMA.solution : type_of% @OMA.S_mo_348999_c2.main := by
  classical
  intro P Q I _ _ p₀ S col linked D down dense anti
  let Hit (p : P) (n : ℕ) := ∃ i x, D p i x ∧ col x = n
  have moves (n : ℕ) (h : S.H) : ∃ p, p ≤ S.pos h ∧
      ((∃ r, r ≤ S.pos h ∧ Hit r n) → Hit p n) := by
    by_cases b : ∃ r, r ≤ S.pos h ∧ Hit r n
    · obtain ⟨p,hp,d⟩ := b
      exact ⟨p,hp,fun _ => d⟩
    · exact ⟨_,le_rfl,fun b' => (b b').elim⟩
  choose c hc good using moves
  let h : ℕ → S.H := Nat.rec S.start (fun n st => S.reply st (c n st))
  obtain ⟨q,hq⟩ := S.win h (fun n => c n (h n)) rfl (fun n => hc n (h n)) (fun _ => rfl)
  have hq0 : q ≤ p₀ := le_trans (hq 0) S.initial
  choose r x hr hx using dense q hq0
  have pin (i : I) (n : ℕ) (hn : col (x i) = n)
      (j : I) (y : Q) (hy : D (c n (h n)) j y) (ey : col y = n) : i = j := by
    have lo : q ≤ c n (h n) := le_trans (hq (n+1)) (S.refineMove _ _ (hc n (h n)))
    by_contra hne
    exact anti _ _ _ _ _ (hx i) (down _ _ _ _ hy (le_trans (hr i) lo)) hne
      (linked _ _ (hn.trans ey.symm))
  refine ⟨fun i => col (x i), ?_⟩
  intro i j eq
  let n := col (x i)
  obtain ⟨k,y,hy,ey⟩ := good n (h n) ⟨r i,le_trans (hr i) (hq n),i,x i,hx i,rfl⟩
  exact (pin i n rfl k y hy ey).trans (pin j n eq.symm k y hy ey).symm
