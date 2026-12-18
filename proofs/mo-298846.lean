import OMAStatements.S_mo_298846

open OMA.S_mo_298846 in
theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D z w hz
    constructor
    · unfold inCongruenceKernel snakeMap
      rw [D.comm, D.pCover_right_inv, hz]
    · unfold snakeMap
      rw [D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D z
    constructor
    · intro h
      exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx1, hx2⟩
      unfold snakeMap
      rw [← hx2, D.pCover_left_inv, hx1]
  · intro D hsurj
    constructor
    · intro hcsp z hz
      have hker : inCongruenceKernel D (snakeMap D z) := by
        unfold inCongruenceKernel snakeMap
        rw [D.comm, D.pCover_right_inv, hz]
      have h1 : snakeMap D z = D.hatQuot.one := hcsp _ hker
      exact ⟨D.pCoverInv.toFun z, h1, D.pCover_right_inv z⟩
    · intro h g hg
      rcases hsurj g with ⟨x, rfl⟩
      have hz : D.piBar.toFun (D.pCover.toFun x) = D.barQuot.one := by
        rw [← D.comm, hg]
      rcases h (D.pCover.toFun x) hz with ⟨x', hx'1, hx'2⟩
      have heq : x' = x := by
        have := congrArg D.pCoverInv.toFun hx'2
        rwa [D.pCover_left_inv, D.pCover_left_inv] at this
      rw [← heq, hx'1]
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro x hx
    unfold diagRoots at hx
    have h0 : x = ⟨0, by omega⟩ := congrArg Prod.fst hx
    have h1 : x = ⟨1, by omega⟩ := congrArg Prod.snd hx
    have h01 : (0 : Nat) = 1 := by
      have := congrArg Fin.val (h0.symm.trans h1)
      exact this
    omega
