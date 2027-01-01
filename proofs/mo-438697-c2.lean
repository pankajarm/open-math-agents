import OMAStatements.S_mo_438697_c2
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace BriggsArray

variable {A : Type} [AddCommGroup A]

private def diag (f h : ℕ → A) : ℕ → A
  | 0 => f 0
  | n+1 => f (n+1) - (h n - diag f h n)

private theorem realize [TopologicalSpace A] [ContinuousAdd A] (f h : ℕ → A) :
    ∃ g, OMA.S_mo_438697_c2.Expansion g f h := by
  let d := diag f h
  let lower := fun n k : ℕ => if n = k+1 then h k - d k else 0
  refine ⟨fun n k => (if k = n then d n else 0) + lower n k, ?_, ?_, ?_⟩
  · intro n k hn hk
    simp [lower, hn.symm, hk]
  · intro n
    cases n with
    | zero =>
      simpa [lower, d, diag] using (hasSum_ite_eq (0 : ℕ) (f 0))
    | succ n =>
      have hlow : HasSum (lower (n+1)) (h n - d n) := by
        have hsingle := hasSum_single (f := lower (n+1)) n
          (fun k hk => by simp [lower, Ne.symm hk])
        simpa [lower] using hsingle
      have ht := (hasSum_ite_eq (n+1) (d (n+1))).add hlow
      have he : d (n+1) + (h n - d n) = f (n+1) := sub_add_cancel _ _
      rw [he] at ht
      exact ht
  · intro k
    have hdiag : HasSum (fun n => if k = n then d n else 0) (d k) := by
      have ht := hasSum_single (f := fun n => if k = n then d n else 0) k
        (fun n hn => if_neg (Ne.symm hn))
      simpa using ht
    have ht := hdiag.add (hasSum_ite_eq (k+1) (h k - d k))
    rw [add_comm (d k), sub_add_cancel] at ht
    exact ht

end BriggsArray

theorem OMA.solution : type_of% @OMA.S_mo_438697_c2.main := by
  intro A _ _ _ _ _
  refine ⟨BriggsArray.realize, ?_⟩
  rintro ⟨C, hc⟩
  have val (s : A) : s = 0 + C (fun _ => 0) := by
    obtain ⟨g, hg⟩ := BriggsArray.realize (fun n => if n = 0 then s else 0) (fun _ => 0)
    exact hc g _ _ s 0 hg (hasSum_ite_eq 0 s) hasSum_zero
  obtain ⟨x, y, hne⟩ := exists_pair_ne A
  exact hne ((val x).trans (val y).symm)
