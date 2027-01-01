import OMAStatements.S_arxiv_2104_04626_c2
import Mathlib

namespace RabW
open OMA.S_arxiv_2104_04626_c2

lemma wf_of {V : Type} {E : V → V → Prop} (h : ¬ HasRay E) : WellFounded (fun a b => E b a) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact ⟨fun p => h ⟨p.1, p.2⟩⟩

lemma uniq {V : Type} {E : V → V → Prop} (h : ¬ HasRay E) (f : (V → Bool) → V → Bool) (hf : Respects E f) :
    ∃! x, f x = x := by
  classical
  have wf := wf_of h
  let F : ∀ v, (∀ w, E v w → Bool) → Bool := fun v g => f (fun w => if hw : E v w then g w hw else false) v
  refine ⟨wf.fix F, ?_, ?_⟩
  · funext v
    rw [wf.fix_eq]
    apply hf
    intro w hw
    simp [hw]
  · intro y hy
    funext v
    induction v using wf.induction with
    | _ v ih =>
      rw [wf.fix_eq, ← hy]
      apply hf
      intro w hw
      simp [hw, ih w hw]

lemma big {V W : Type} (E : V → V → Prop) (D : W → W → Prop) (i : W → V) (hi : Function.Injective i)
    (hE : ∀ a b, D a b → E (i a) (i b)) (tr : ∀ a b c, D a b → D b c → D a c) (hr : HasRay D) : Dangerous E := by
  classical
  obtain ⟨p, hp⟩ := hr
  -- vertices of `W` with an infinite forward walk
  let P : W → Prop := fun w => ∃ q : ℕ → W, q 0 = w ∧ ∀ n, D (q n) (q (n + 1))
  have hs : ∀ w, P w → ∃ u, D w u ∧ P u := by
    rintro w ⟨q, rfl, hq⟩
    exact ⟨q 1, hq 0, fun n => q (n + 1), rfl, fun n => hq (n + 1)⟩
  refine ⟨fun x v => decide (∃ w, i w = v ∧ P w ∧ ∀ u, D w u → P u → x (i u) = false), ?_, ?_⟩
  · intro v x y hxy
    simp only [decide_eq_decide]
    refine exists_congr fun w => ?_
    constructor
    · rintro ⟨rfl, hw, h⟩
      exact ⟨rfl, hw, fun u hu hPu => by rw [← hxy _ (hE _ _ hu)]; exact h u hu hPu⟩
    · rintro ⟨rfl, hw, h⟩
      exact ⟨rfl, hw, fun u hu hPu => by rw [hxy _ (hE _ _ hu)]; exact h u hu hPu⟩
  · intro x hx
    have key : ∀ w, P w → (x (i w) = true ↔ ∀ u, D w u → P u → x (i u) = false) := by
      intro w hw
      have h1 := congrFun hx (i w)
      rw [← h1]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨w', hw', _, h⟩ u hu hPu
        obtain rfl := hi hw'
        exact h u hu hPu
      · intro h
        refine ⟨w, rfl, hw, fun u hu hPu => h u hu hPu⟩
    have allf : ∀ w, P w → x (i w) = false := by
      intro w hw
      by_contra hne
      have ht : x (i w) = true := by simpa using hne
      obtain ⟨u, hu, hPu⟩ := hs w hw
      have h1 := (key w hw).1 ht
      have h2 : x (i u) = true := (key u hPu).2 fun t ht hPt => h1 t (tr _ _ _ hu ht) hPt
      rw [h1 u hu hPu] at h2
      exact absurd h2 (by simp)
    have h0 : P (p 0) := ⟨p, rfl, hp⟩
    have := (key _ h0).2 fun u _ hPu => allf u hPu
    rw [allf _ h0] at this
    exact absurd this (by simp)

end RabW

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_04626_c2.main := by
  refine ⟨?_, fun V E h f hf => RabW.uniq h f hf, fun V W E D i hi hE tr hr => RabW.big E D i hi hE tr hr, ?_⟩
  · intro V E tr
    constructor
    · rintro ⟨f, hf, hx⟩
      by_contra h
      obtain ⟨x, h1, _⟩ := RabW.uniq h f hf
      exact hx x h1
    · exact fun h => RabW.big E E id Function.injective_id (fun _ _ h => h) tr h
  · exact RabW.big _ _ id Function.injective_id (fun _ _ h => h) (fun _ _ _ => lt_trans) ⟨id, fun n => Nat.lt_succ_self n⟩
