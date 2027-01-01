import OMAStatements.S_mo_473326_c2
import Mathlib.Computability.TuringDegree

open OMA.S_mo_473326_c2
open Nat (pair)
open scoped Computability

namespace Dichotomy473326
variable {D : ℕ →. ℕ} {f g h : ℕ → ℕ}
abbrev C (D : ℕ →. ℕ) (f : ℕ → ℕ) := Nat.RecursiveIn {D} (liftFn f)

lemma comp (a : C D f) (b : C D g) : C D (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp a b).of_eq fun _ => Part.bind_some _ _

lemma join (a : C D f) (b : C D g) : C D (fun n => pair (f n) (g n)) :=
  (Nat.RecursiveIn.pair a b).of_eq fun n => by
    change (pair <$> (pure (f n) : Part ℕ) <*> pure (g n)) = pure (pair (f n) (g n))
    rw [map_pure, pure_seq, map_pure]

lemma branch (a : C D f) (b : C D g) (c : C D h) :
    C D (fun n => if f n = 0 then g n else h n) := by
  have pr := Nat.Primrec.casesOn' Nat.Primrec.left (Nat.Primrec.right.comp Nat.Primrec.left)
  apply (comp pr.recursiveIn (join (join b c) a)).of_eq
  intro n
  simp only [liftFn, Nat.unpaired, Nat.unpair_pair]
  cases f n <;> rfl

lemma search (a : C D f) (h : ∀ x, ∃ t, f (pair x t) = 0) :
    ∃ u, C D u ∧ ∀ x, f (pair x (u x)) = 0 := by
  let p (x t : ℕ) : Bool := decide (f (pair x t) = 0)
  have aux (x : ℕ) : ∃ t, t ∈ Nat.rfind (fun m => Part.some (p x m)) := by
    obtain ⟨t,ht⟩ := h x
    obtain ⟨y,hy,_⟩ := Nat.rfind_min' (p := p x) (m := t) (by simp [p,ht])
    exact ⟨y,hy⟩
  let u := fun x => (aux x).choose
  refine ⟨u, (Nat.RecursiveIn.rfind a).of_eq_tot (fun x => (aux x).choose_spec), ?_⟩
  intro x
  have z : p x (u x) = true := (Nat.rfind_spec (aux x).choose_spec).snd
  simpa [p] using z

end Dichotomy473326
open Dichotomy473326

theorem OMA.solution : type_of% @OMA.S_mo_473326_c2.main := by
  classical
  intro r h hr hh code D
  simp only [TuringReducible, RecursiveIn.iff_nat]
  constructor
  · rintro ⟨f,hf,cf⟩
    have eq : tag r = fun e => f (pair e 0) := by
      funext e
      rcases hf e with ⟨h0,hw⟩|⟨h1,hw⟩
      · have he : total r e := fun b => ⟨_,hw b⟩
        simp [tag,he,h0]
      · have he : ¬total r e := by
          intro htot
          obtain ⟨t,ht⟩ := htot (f (pair e 1))
          exact hw t ht
        simp [tag,he,h1]
    rw [eq]
    exact comp cf (Nat.Primrec.id.pair Nat.Primrec.zero).recursiveIn
  · intro ct
    let ask (e b t : ℕ) := if tag r e = 0 then row r e b t
      else if tag r (h (pair e t)) = 0 then 1 else 0
    let test (n : ℕ) := ask n.unpair.1.unpair.1 n.unpair.1.unpair.2 n.unpair.2
    have ca : C D test := by
      have ce : C D (fun n => n.unpair.1.unpair.1) :=
        (Nat.Primrec.left.comp Nat.Primrec.left).recursiveIn
      have cb : C D (fun n => n.unpair.1.unpair.2) :=
        (Nat.Primrec.right.comp Nat.Primrec.left).recursiveIn
      have cw : C D (fun n => n.unpair.2) := Nat.Primrec.right.recursiveIn
      exact branch (comp ct ce) (comp hr.recursiveIn (join ce (join cb cw)))
        (branch (comp ct (comp hh.recursiveIn (join ce cw)))
          (Nat.Primrec.const 1).recursiveIn Nat.Primrec.zero.recursiveIn)
    have ex (x : ℕ) : ∃ t, test (pair x t) = 0 := by
      by_cases he : total r x.unpair.1
      · obtain ⟨t,ht⟩ := he x.unpair.2
        exact ⟨t,by simp [test,ask,tag,he,ht]⟩
      · have hne : ∃ b, ¬∃ t, row r x.unpair.1 b t = 0 := not_forall.mp he
        obtain ⟨b,hb⟩ := hne
        have hno := mt (code x.unpair.1 b).mp hb
        exact ⟨b,by simp [test,ask,tag,he,hno]⟩
    obtain ⟨u,cu,hu⟩ := search ca ex
    have good (e b : ℕ) : ask e b (u (pair e b)) = 0 := by
      simpa [test] using hu (pair e b)
    let f (n : ℕ) := if n.unpair.2 = 0 then tag r n.unpair.1
      else u (pair n.unpair.1 n.unpair.2.pred.unpair.1)
    refine ⟨f, ?_, ?_⟩
    · intro e
      by_cases he : total r e
      · left
        refine ⟨by simp [f,tag,he], fun b => ?_⟩
        simpa [f,ask,tag,he] using good e b
      · right
        refine ⟨by simp [f,tag,he], ?_⟩
        have hn : ¬total r (h (pair e (u (pair e 0)))) := by
          intro H
          simpa [ask,tag,he,H] using good e 0
        intro t ht
        apply hn
        apply (code _ _).mpr
        exact ⟨t, by simpa [f] using ht⟩
    · exact branch Nat.Primrec.right.recursiveIn (comp ct Nat.Primrec.left.recursiveIn)
        (comp cu (Nat.Primrec.left.pair (Nat.Primrec.left.comp
          (Nat.Primrec.pred.comp Nat.Primrec.right))).recursiveIn)
