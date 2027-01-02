import OMAStatements.S_optimal_angles_higher_dimensional_spherical_codes_c2

open OMA.S_optimal_angles_higher_dimensional_spherical_codes_c2 Finset

variable {d : ℕ}

private theorem flipDot (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem subDot (x y z : Vec d) (a : ℝ) :
    dot (fun i => x i - a * y i) z = dot x z - a * dot y z := by
  simp only [dot, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

private theorem align (x : Vec (d+1)) (hp : 0 < dot x x) :
    ∃ (R : Vec (d+1) → Vec (d+1)) (c : ℝ), c ≠ 0 ∧
      (∀ y z, dot (R y) (R z) = dot y z) ∧
      ∀ y, R y 0 = -dot x y / c := by
  let s := Real.sqrt (dot x x)
  have hs : 0 < s := Real.sqrt_pos_of_pos hp
  have hs' : s^2 = dot x x := Real.sq_sqrt hp.le
  let c := if 0 ≤ x 0 then s else -s
  have hc : c ≠ 0 := by unfold c; split <;> linarith
  have hx : x 0 + c ≠ 0 := by unfold c; split <;> linarith
  have hq : c^2 = dot x x := by unfold c; split <;> nlinarith
  let v : Vec (d+1) := fun i => x i + if i = 0 then c else 0
  have hv (y) : dot v y = dot x y + c * y 0 := by
    unfold dot
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [v, if_true, Fin.succ_ne_zero, if_false, add_zero]
    ring
  have v0 : v 0 = x 0+c := by simp [v]
  have vv : dot v v = 2 * c * (x 0+c) := by
    rw [hv,flipDot x v,hv,v0,← hq]
    ring
  let K := c * (x 0+c)
  have kn : K ≠ 0 := mul_ne_zero hc hx
  let R : Vec (d+1) → Vec (d+1) := fun y i => y i - (dot v y / K) * v i
  refine ⟨R,c,hc,?_,?_⟩
  · intro y z
    unfold R
    rw [subDot, flipDot y _, subDot, flipDot v (fun i => z i - (dot v z / K)*v i), subDot, flipDot z y, flipDot z v, vv]
    rw [show 2*c*(x 0+c) = 2*K by unfold K;ring]
    field_simp
    ring
  · intro y
    unfold R K
    rw [v0,hv]
    field_simp
    ring

private theorem obtuse (d N : ℕ) (X : Fin N → Vec d)
    (h : ∀ i j, i ≠ j → dot (X i) (X j) < 0) : N ≤ d+1 := by
  induction d generalizing N with
  | zero =>
    by_contra hn
    have ht := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    simp [dot] at ht
  | succ d ih =>
    by_cases ht : N ≤ 1
    · omega
    cases N with
    | zero => omega
    | succ m =>
      have hp : 0 < dot (X 0) (X 0) := by
        have hneg := h 0 ⟨1,by omega⟩ (by simp)
        have hn : ∃ i, X 0 i ≠ 0 := by
          by_contra hn
          have f (i) : X 0 i = 0 := by by_contra hi; exact hn ⟨i,hi⟩
          simp [dot,f] at hneg
        obtain ⟨i,hi⟩ := hn
        exact sum_pos' (fun j _ => mul_self_nonneg (X 0 j))
          ⟨i,mem_univ _,mul_self_pos.mpr hi⟩
      obtain ⟨R,c,hc,preserve,first⟩ := align (X 0) hp
      let Y : Fin m → Vec d := fun i j => R (X i.succ) j.succ
      have hn (i j : Fin m) (hij : i ≠ j) : dot (Y i) (Y j) < 0 := by
        have hg : 0 < R (X i.succ) 0 * R (X j.succ) 0 := by
          rw [first,first,div_mul_div_comm]
          exact div_pos (mul_pos (neg_pos.mpr (h _ _ (Fin.succ_ne_zero i).symm))
            (neg_pos.mpr (h _ _ (Fin.succ_ne_zero j).symm))) (mul_self_pos.mpr hc)
        have e : dot (R (X i.succ)) (R (X j.succ)) < 0 := by
          rw [preserve]
          exact h _ _ (fun h' => hij (Fin.succ_injective _ h'))
        unfold dot at e
        rw [Fin.sum_univ_succ] at e
        unfold dot Y
        linarith
      exact Nat.succ_le_succ (ih m Y hn)

theorem OMA.solution : type_of% @OMA.S_optimal_angles_higher_dimensional_spherical_codes_c2.main := by
  intro d N hd lo hi
  constructor
  · let idx (i : Fin N) : Fin d :=
      ⟨if i.val < d then i.val else i.val-d,by split <;> omega⟩
    let s (i : Fin N) : ℝ := if i.val < d then 1 else -1
    let X (i : Fin N) : Vec d := fun j => if j = idx i then s i else 0
    have prod (i j) : dot (X i) (X j) = s i * X j (idx i) := by
      unfold dot
      rw [sum_eq_single (idx i)]
      · simp [X]
      · intro b _ hb; simp [X,hb]
      · simp
    refine ⟨X,fun i => ?_,fun i j hij => ?_⟩
    · rw [prod]
      simp only [X,if_true,s]
      split <;> norm_num
    · rw [prod]
      change s i * (if idx i = idx j then s j else 0) ≤ 0
      split
      · rename_i h
        have hv := congrArg Fin.val h
        simp only [idx] at hv
        unfold s
        split_ifs at * <;> first | norm_num; done | exfalso;apply hij; apply Fin.ext;omega
      · simp
  · intro X _
    by_contra hn
    have := obtuse d N X (fun i j hij =>
      lt_of_not_ge (fun he => hn ⟨i,j,hij,he⟩))
    omega
