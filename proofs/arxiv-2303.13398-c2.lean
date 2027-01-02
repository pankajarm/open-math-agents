import OMAStatements.S_arxiv_2303_13398_c2
open OMA.S_arxiv_2303_13398_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398_c2.main := by
  intro K _ _ _ E I β δ η r hb hd he hr ez ep ea em scale gaussian
  have pair (j k : ℤ) : overlap E I β j k = E (-β * ((j : K)-k)^2 / 2) := by
    have identity : (fun x => profile E β j x * profile E β k x) =
        (fun x => E (-β * ((j : K)-k)^2 / 2) *
          E (-2*β*(x+((j : K)+k)/2)^2)) := by
      funext x
      rw [profile,profile,← ea,← ea]
      congr 1
      ring
    unfold overlap
    rw [identity,scale _ (fun x => E (-2*β*(x+((j : K)+k)/2)^2)),gaussian,mul_one]
  have up (j : ℤ) : overlap E I β j (j+1) = E (-β/2) := by
    rw [pair, Int.cast_add, Int.cast_one]
    congr 1
    ring
  have op (v : ℤ → K) (j : ℤ) : toeplitz E I β v j =
      2*v j - E (-β/2)*(v (j-1)+v (j+1)) := by
    have down : overlap E I β j (j-1) = E (-β/2) := by
      rw [pair,Int.cast_sub,Int.cast_one]
      congr 1
      ring
    rw [toeplitz,up,down,pair,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,ez]
    ring
  have pos (j : ℤ) (lo : 0 < j) (hi : j ≤ 2) :
      unknot r δ η j = η * cheb δ (j.toNat-1) := by
    unfold unknot
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only
    rw [if_neg (by omega), if_pos (by omega)]
  have neg (j : ℤ) (lo : 0 < j) (hi : j ≤ 2) :
      unknot r δ η (-j) = -(η * cheb δ (j.toNat-1)) := by
    let N : ℤ := 2*(r : ℤ)+1
    have h : (-j) % N = N-j := by
      have e : (N-j) % N = (-j) % N := by
        rw [sub_eq_add_neg,Int.add_emod,Int.emod_self,zero_add,Int.emod_emod]
      rw [← e,Int.emod_eq_of_lt (by omega) (by omega)]
    unfold unknot
    rw [h]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega),
      show 2*r-(N-j).toNat = j.toNat-1 by omega]
  have z : unknot r δ η 0 = 0 := by simp [unknot]
  have first : toeplitz E I β (unknot r δ η) 1 = η * (2 - δ * E (-β/2)) := by
    rw [op,sub_self,z,show (1:ℤ)+1=2 by decide,pos 1 (by decide) (by decide),
      pos 2 (by decide) (by decide)]
    change 2*(η*1)-E (-β/2)*(0+η*δ) = _
    ring
  have lt : E (-β/2) < 1 := by
    rw [← ez]
    exact em _ _ (by linarith)
  refine ⟨op,up,first,?_,mul_pos (mul_pos (by norm_num) he) (sub_pos.mpr lt),?_⟩
  · rw [first,op,show (-1:ℤ)-1 = -2 by decide,show (-1:ℤ)+1=0 by decide,
      z,neg 1 (by decide) (by decide),neg 2 (by decide) (by decide)]
    change 2*(-(η*1))-E (-β/2)*(-(η*δ)+0) = _
    ring
  · rw [first]
    linarith [mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hd)) (ep (-β/2)).le]
