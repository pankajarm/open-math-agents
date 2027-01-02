import OMAStatements.S_mo_339031_c2
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_339031_c2.main := by
  intro X A _ _ _ _ T c h0 hz coc
  let b (i : ℤ) : C(X,A) := Int.inductionOn' (motive := fun _ => C(X,A)) i 0 0
    (fun j _ y => y - c j 1) (fun j _ y => y + c (j-1) 1)
  have base : b 0 = 0 := Int.inductionOn'_self
  have step (i : ℤ) : b (i+1) = b i - c i 1 := by
    by_cases h : 0 ≤ i
    · exact Int.inductionOn'_add_one h
    · have p : b (i+1-1) = b (i+1) + c (i+1-1) 1 :=
        Int.inductionOn'_sub_one (by omega : i+1 ≤ 0)
      rw [add_sub_cancel_right] at p
      rw [p, add_sub_cancel_right]
  have gen : b 1 = 0 := by simpa [base, hz] using step 0
  refine ⟨b, ⟨base, gen, ?_⟩, ?_⟩
  · intro i j x
    let P (k : ℤ) := c i k x = b i x + b k (T i x) - b (i+k) x
    have move (k : ℤ) : P k ↔ P (k+1) := by
      have h := coc i k 1 x
      have h' : c i (k+1) x = c i k x + c (i+k) 1 x - c k 1 (T i x) := by
        rw [h]; abel
      unfold P
      rw [h', step k, ← add_assoc i k 1, step (i+k),
        ContinuousMap.sub_apply, ContinuousMap.sub_apply]
      constructor
      · intro e
        rw [e]
        abel
      · intro e
        calc
          _ = (c i k x + c (i+k) 1 x - c k 1 (T i x)) + c k 1 (T i x) - c (i+k) 1 x := by abel
          _ = _ := by rw [e]; abel
    refine Int.inductionOn' (motive := P) j 0 ?_ (fun k _ hk => (move k).mp hk) ?_
    · simp [P, base, h0]
    · intro k _ hk
      apply (move (k-1)).mpr
      rwa [sub_add_cancel]
  · rintro d ⟨d0,d1,hd⟩
    have recd (k : ℤ) : d (k+1) = d k - c k 1 := by
      ext x
      rw [ContinuousMap.sub_apply, hd, d1, ContinuousMap.zero_apply]
      abel
    funext i
    refine Int.inductionOn' (motive := fun k => d k = b k) i 0 (d0.trans base.symm) ?_ ?_
    · intro k _ hk
      rw [recd, hk, step]
    · intro k _ hk
      have eq : d (k-1) - c (k-1) 1 = b (k-1) - c (k-1) 1 := by
        rw [← recd, ← step, sub_add_cancel, hk]
      exact sub_left_inj.mp eq
