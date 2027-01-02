import OMAStatements.S_mo_418354_c2
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_418354_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_418354_c2.main := by
  intro r hr lk S block genus top hsign hconn hsep hbound hmax
  have connected (s : S) (x y : Fin r) : block s x = block s y := by
    by_contra bad
    let A := univ.filter (fun i => block s i = block s x)
    have mem (i : Fin r) : i ∈ A ↔ block s i = block s x := by simp [A]
    have ax := (mem x).2 rfl
    have ay : y ∈ Aᶜ := mem_compl.mpr (fun h => bad ((mem y).1 h).symm)
    have sep (i) (hi : i ∈ A) (j) (hj : j ∈ Aᶜ) : block s i ≠ block s j := by
      intro eq
      exact mem_compl.mp hj ((mem j).2 (eq.symm.trans ((mem i).1 hi)))
    obtain ⟨i,hi,j,hj,hij⟩ := hconn A ⟨x,ax⟩ ⟨y,ay⟩
    have nn (a) (ha : a ∈ A) (b) (hb : b ∈ Aᶜ) : 0 ≤ lk a b :=
      hsign a b (fun e => sep a ha b hb (congrArg (block s) e))
    have pos : 0 < ∑ a ∈ A, ∑ b ∈ Aᶜ, lk a b :=
      sum_pos' (fun a ha => sum_nonneg (nn a ha))
        ⟨i, hi, sum_pos' (nn i hi) ⟨j, hj, hij⟩⟩
    exact pos.ne (hsep s A sep).symm
  have ec (s : S) : chi (block s) (genus s) = 2 - 2 * (genus s : ℤ) - r := by
    let i : Fin r := ⟨0,hr⟩
    have im : univ.image (block s) = {block s i} := by
      ext a
      rw [mem_image, mem_singleton]
      exact ⟨fun ⟨j,_,e⟩ => e.symm.trans (connected s j i),
        fun e => ⟨i,mem_univ _,e.symm⟩⟩
    simp [chi, im]
  refine ⟨connected, ?_, ?_⟩
  · obtain ⟨s,h⟩ := hmax
    rw [ec] at h
    refine ⟨s, ?_⟩
    change (genus s : ℤ) = top + 1 - r
    omega
  · rintro _ ⟨s,rfl⟩
    change top + 1 - r ≤ (genus s : ℤ)
    have h := hbound s
    rw [ec] at h
    omega
