import OMAStatements.S_mo_444819
import Mathlib

namespace OMA_H_S
open OMA.S_mo_444819 OMA.S_mo_444819.Moving

variable {L : Sig} {n : ℕ} {T : Type} [LinearOrder T] [WellFoundedLT T]

def sw {A B : Type} (c : Input T n A B) : Input T n B A := fun t => ((c t).1, (c t).2.swap)

lemma wins_symm (M N : Model L) (h : Wins T n M N) : Wins T n N M := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun c t => (f.run (sw c) t).swap, fun c d t h => ?_⟩, fun c => ?_⟩
  · show (f.run (sw c) t).swap = (f.run (sw d) t).swap
    rw [f.causal (sw c) (sw d) t (fun u hu => by simp only [sw, h u hu])]
  · have h1 : coord (sw c) = coord c := rfl
    have h2 : left (sw c) (f.run (sw c)) = right c (fun t => (f.run (sw c) t).swap) := by
      funext t
      simp only [left, right, sw]
      cases (c t).2 <;> rfl
    have h3 : right (sw c) (f.run (sw c)) = left c (fun t => (f.run (sw c) t).swap) := by
      funext t
      simp only [left, right, sw]
      cases (c t).2 <;> rfl
    have := hf (sw c)
    rw [h1, h2, h3] at this
    exact this.symm

lemma transfer (M N : Model L) (h : Wins T n M N) (s : Sentence L T n) (hs : Holds s M) :
    Holds s N := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := hs
  let step : Input T n s.Label N.D → (t : T) →
      (∀ u, u < t → (Fin n × (s.Label ⊕ M.D)) × (Fin n × (M.D ⊕ N.D))) →
      (Fin n × (s.Label ⊕ M.D)) × (Fin n × (M.D ⊕ N.D)) := fun c t prev =>
    Sum.elim
      (fun l => (((c t).1, Sum.inl l), ((c t).1, Sum.inl
        (g.run (fun u => if h : u < t then (prev u h).1 else ((c t).1, Sum.inl l)) t).2)))
      (fun d => (((c t).1, Sum.inr
        (f.run (fun u => if h : u < t then (prev u h).2 else ((c t).1, Sum.inr d)) t).1),
        ((c t).1, Sum.inr d)))
      (c t).2
  let F : Input T n s.Label N.D → T → (Fin n × (s.Label ⊕ M.D)) × (Fin n × (M.D ⊕ N.D)) :=
    fun c => wellFounded_lt.fix (step c)
  have Feq : ∀ c t, F c t = step c t (fun u _ => F c u) := fun c t =>
    wellFounded_lt.fix_eq (step c) t
  have Fc : ∀ c d t, (∀ u, u ≤ t → c u = d u) → F c t = F d t := by
    intro c d t
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      intro hcd
      have : (fun u (_ : u < t) => F c u) = (fun u (_ : u < t) => F d u) := by
        funext u hu
        exact ih u hu (fun v hv => hcd v (le_trans hv hu.le))
      rw [Feq, Feq, this]
      simp only [step, hcd t le_rfl]
  let G := fun c t => (F c t).1
  let H := fun c t => (F c t).2
  refine ⟨⟨fun c t => ((g.run (G c) t).1, (f.run (H c) t).2), fun c d t hcd => ?_⟩, fun c => ?_⟩
  · have a : g.run (G c) t = g.run (G d) t := g.causal _ _ _ (fun u hu => by
      show (F c u).1 = (F d u).1
      rw [Fc c d u (fun v hv => hcd v (le_trans hv hu))])
    have b : f.run (H c) t = f.run (H d) t := f.causal _ _ _ (fun u hu => by
      show (F c u).2 = (F d u).2
      rw [Fc c d u (fun v hv => hcd v (le_trans hv hu))])
    show ((g.run (G c) t).1, (f.run (H c) t).2) = ((g.run (G d) t).1, (f.run (H d) t).2)
    rw [a, b]
  · have key : ∀ t, (G c t).1 = (c t).1 ∧ (H c t).1 = (c t).1 ∧ (G c t).2.isLeft = (c t).2.isLeft
        ∧ (G c t).2.elim id (fun _ => (g.run (G c) t).1) =
            (c t).2.elim id (fun _ => (g.run (G c) t).1)
        ∧ (G c t).2.elim (fun _ => (g.run (G c) t).2) id =
            (H c t).2.elim id (fun _ => (f.run (H c) t).1)
        ∧ (H c t).2.elim (fun _ => (f.run (H c) t).2) id =
            (c t).2.elim (fun _ => (f.run (H c) t).2) id := by
      intro t
      have e := Feq c t
      rcases hc : (c t).2 with l | d
      · simp only [step, hc, Sum.elim_inl] at e
        have eg : G c t = ((c t).1, Sum.inl l) := congrArg Prod.fst e
        have ef := congrArg Prod.snd e
        have a : g.run (fun u => if h : u < t then (F c u).1 else ((c t).1, Sum.inl l)) t
            = g.run (G c) t := g.causal _ _ _ (fun u hu => by
          by_cases h : u < t
          · rw [dif_pos h]
          · rw [dif_neg h, le_antisymm hu (not_lt.1 h), eg])
        rw [a] at ef
        have ef' : H c t = ((c t).1, Sum.inl (g.run (G c) t).2) := ef
        rw [eg, ef']
        simp
      · simp only [step, hc, Sum.elim_inr] at e
        have ef : H c t = ((c t).1, Sum.inr d) := congrArg Prod.snd e
        have eg := congrArg Prod.fst e
        have a : f.run (fun u => if h : u < t then (F c u).2 else ((c t).1, Sum.inr d)) t
            = f.run (H c) t := f.causal _ _ _ (fun u hu => by
          by_cases h : u < t
          · rw [dif_pos h]
          · rw [dif_neg h, le_antisymm hu (not_lt.1 h), ef])
        rw [a] at eg
        have eg' : G c t = ((c t).1, Sum.inr (f.run (H c) t).1) := eg
        rw [eg', ef]
        simp
    have k1 : coord (G c) = coord c := funext fun t => (key t).1
    have k2 : coord (H c) = coord c := funext fun t => (key t).2.1
    have k3 : side (G c) = side c := funext fun t => (key t).2.2.1
    have k4 : left (G c) (g.run (G c)) =
        left c (fun t => ((g.run (G c) t).1, (f.run (H c) t).2)) :=
      funext fun t => (key t).2.2.2.1
    have k5 : right (G c) (g.run (G c)) = left (H c) (f.run (H c)) :=
      funext fun t => (key t).2.2.2.2.1
    have k6 : right (H c) (f.run (H c)) =
        right c (fun t => ((g.run (G c) t).1, (f.run (H c) t).2)) :=
      funext fun t => (key t).2.2.2.2.2
    have w := hg (G c)
    have v := hf (H c)
    rw [k2, ← k5, k6] at v
    rw [k1, k3, k4] at w
    rw [v] at w
    exact w

end OMA_H_S

open OMA.S_mo_444819 OMA.S_mo_444819.Moving

theorem OMA.solution : type_of% @OMA.S_mo_444819.main := by
  intro L n θ _ M N
  constructor
  · intro h s
    exact ⟨OMA_H_S.transfer M N h s, OMA_H_S.transfer N M (OMA_H_S.wins_symm M N h) s⟩
  · intro h
    let s : Sentence L θ.ToType n :=
      ⟨M.D, fun k _ l δ => diagram M k l = δ⟩
    have hM : Holds s M := by
      refine ⟨⟨fun c t => ((c t).2.elim id (fun d => d), (c t).2.elim id (fun d => d)),
        fun c d t hcd => by simp only [hcd t le_rfl]⟩, fun c => ?_⟩
      show diagram M (coord c) _ = diagram M (coord c) _
      congr 1
      funext t
      simp only [left, right]
      rcases (c t).2 with a | b <;> rfl
    obtain ⟨f, hf⟩ := (h s).1 hM
    exact ⟨f, hf⟩
