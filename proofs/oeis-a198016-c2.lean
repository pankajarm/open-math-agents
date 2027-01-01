import OMAStatements.S_oeis_a198016_c2
import Mathlib.Init

open OMA.S_oeis_a198016_c2

private theorem before (cs : List Int) (f g : Nat → Int) (n : Nat)
    (h : ∀ j, j ≤ n → f j = g j) : conv f cs n = conv g cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [conv,conv,h n (Nat.le_refl _)]
    rw [ih (n-1) (fun j hj => h j (by omega))]

private theorem equalThrough (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → conv f denominator i = conv g denominator i) :
    f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have he := h n (Nat.le_refl _)
    change conv f (1 :: denominator.tail) n = conv g (1 :: denominator.tail) n at he
    rw [conv,conv,Int.one_mul,Int.one_mul] at he
    cases n with
    | zero => simp at he; exact he
    | succ t =>
      have ht := before denominator.tail f g t (fun j hj =>
        ih j (by omega) (fun i hi => h i (by omega)))
      simp [ht] at he
      exact he

private theorem samples :
    ∀ i : Fin 39, conv (fun n => data.getD n 0) denominator i.val =
      numerator.getD i.val 0 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a198016_c2.main := by
  refine ⟨samples,?_,?_⟩
  · intro f g hf hg n
    exact equalThrough f g n (fun i _ => (hf i).trans (hg i).symm)
  · intro f hf n hn
    exact equalThrough f (fun j => data.getD j 0) n (fun i hi =>
      (hf i).trans (samples ⟨i,by omega⟩).symm)
