import OMAStatements.S_mo_208442_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Find

open OMA.S_mo_208442_c2

variable {I K : Type} [DecidableEq I] [Field K]

private def basis (i : I) (j : I) : K := if j = i then 1 else 0

private theorem restrict_lin {u : (I → K) → K} (hu : lin u) (i : I) :
    lin (fun x => u (cut i x)) := by
  intro x y a
  have he : cut i (fun j => x j + a*y j) = fun j => cut i x j + a*cut i y j := by
    funext j
    by_cases e : j = i <;> simp [cut,e]
  dsimp only
  rw [he,hu (cut i x) (cut i y) a]

private theorem split_lin {u : (I → K) → K} (hu : lin u) (i : I) (x : I → K) :
    u x = u (cut i x) + x i * u (basis i) := by
  have he : (fun j => cut i x j + x i * basis i j) = x := by
    funext j
    by_cases e : j = i <;> simp [basis,cut,e]
  rw [← hu,he]

private theorem restrict_terms {f : (I → K) → K} {n : Nat} (hf : Terms f n) (i : I) :
    Terms (fun x => f (cut i x)) n := by
  induction hf with
  | zero => exact Terms.zero
  | add hu hv _ ih => exact Terms.add (restrict_lin hu i) (restrict_lin hv i) ih

private theorem remainder {f : (I → K) → K} {n : Nat} (hf : Terms f n) (i : I) :
    ∃ w : (I → K) → K, lin w ∧ ∀ x, f x = x i * w x + f (cut i x) := by
  induction hf with
  | zero => exact ⟨fun _ => 0,by simp [lin],by simp⟩
  | @add u v f n hu hv _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨fun x => u (basis i) * v x + u (cut i x) * v (basis i) + w x,?_,?_⟩
    · intro x y a
      have hc := restrict_lin hu i x y a
      dsimp only at hc ⊢
      rw [hv x y a,hc,hw x y a]
      ring
    · intro x
      dsimp only
      rw [he x,split_lin hu i x,split_lin hv i x]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_208442_c2.main := by
  classical
  intro I K _ _ _ f n hn i
  let g := fun x => f (cut i x)
  have hex : ∃ m, Terms g m := ⟨n,restrict_terms hn.1 i⟩
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex,⟨hm,fun k hk => Nat.find_min' hex hk⟩,
    Nat.find_min' hex (restrict_terms hn.1 i),?_⟩
  obtain ⟨w,hw,he⟩ := remainder hn.1 i
  have hi : lin (fun x : I → K => x i) := by intro x y a; rfl
  have ht := Terms.add hi hw hm
  have heq : (fun x => x i * w x + g x) = f := funext (fun x => (he x).symm)
  rw [heq] at ht
  exact hn.2 _ ht
