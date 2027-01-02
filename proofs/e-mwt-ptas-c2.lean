import OMAStatements.S_e_mwt_ptas_c2

open OMA.S_e_mwt_ptas_c2

private theorem picked (w : Edge → ℕ) (f : ℕ → List Edge) (n : ℕ) :
    (∃ d ≤ n, pick w f n = f d) ∧
    (∀ d ≤ n, price w (pick w f n) ≤ price w (f d)) := by
  induction n with
  | zero => simp [pick]
  | succ n ih =>
    obtain ⟨⟨m,hm,eq⟩,lo⟩ := ih
    rw [pick]
    split
    · rename_i h
      refine ⟨⟨m,by omega,eq⟩,fun d hd => ?_⟩
      by_cases e : d = n+1
      · exact e.symm ▸ h
      · exact lo d (by omega)
    · rename_i h
      refine ⟨⟨n+1,le_rfl,rfl⟩,fun d hd => ?_⟩
      by_cases e : d = n+1
      · rw [e]
      · exact le_trans (le_of_not_ge h) (lo d (by omega))

private theorem valid (w : Edge → ℕ) (i j : ℕ) (h : i < j) : Plan i j (tab w i j) := by
  rw [tab]
  split
  · have hj : j = i+1 := by omega
    subst j
    exact Plan.side i
  · generalize hf : (fun d : ℕ =>
      let k := i+1+d
      if _hk : k < j then (i,j) :: (tab w i k ++ tab w k j) else []) = f
    obtain ⟨d,hd,ed⟩ := (picked w f (j-i-2)).1
    rw [ed, ← hf]
    have hl : i < i+1+d := by omega
    have hr : i+1+d < j := by omega
    simp only [dif_pos hr]
    exact Plan.root hl hr (valid w _ _ hl) (valid w _ _ hr)
termination_by j-i
decreasing_by all_goals omega

private theorem minimum (w : Edge → ℕ) {i j : ℕ} {U} (u : Plan i j U) :
    price w (tab w i j) ≤ price w U := by
  induction u with
  | side i => rw [tab, dif_pos (le_refl _)]
  | @root i k j L R a b _ _ il ir =>
    rw [tab, dif_neg (show ¬j ≤ i+1 by omega)]
    refine le_trans ((picked w _ _).2 (k-(i+1)) (by omega)) ?_
    have eq : i+1+(k-(i+1)) = k := by omega
    simp only [eq,dif_pos b]
    simp only [price,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
    omega

private theorem approxEdge (K N : ℕ) :
    (K : ℝ) * Real.sqrt N ≤ ((if N = 0 then 0 else Nat.sqrt (K^2*N)+1 : ℕ) : ℝ) ∧
    ((if N = 0 then 0 else Nat.sqrt (K^2*N)+1 : ℕ) : ℝ) ≤ ((K : ℝ)+1) * Real.sqrt N := by
  by_cases e : N = 0
  · simp [e]
  rw [if_neg e, Nat.cast_add, Nat.cast_one]
  have hn : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
  have hn' : (1:ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hn
  have eq : ((K : ℝ) * Real.sqrt N)^2 = ((K^2*N : ℕ) : ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_pow]
  have lo : ((Nat.sqrt (K^2*N) : ℕ) : ℝ)^2 ≤ ((K^2*N : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (K^2*N)
  have hi : ((K^2*N : ℕ) : ℝ) < (((Nat.sqrt (K^2*N) : ℕ) : ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (K^2*N)
  have hlo := (sq_le_sq₀ (by positivity) (by positivity)).mp (le_trans lo eq.ge)
  exact ⟨(sq_le_sq₀ (by positivity) (by positivity)).mp (le_trans eq.le hi.le),by
    rw [add_mul,one_mul]
    exact add_le_add hlo hn'⟩

private theorem approxList (p : Points) (K : ℕ) (L : List Edge) :
    (K : ℝ) * lengthSum p L ≤ (price (fee p K) L : ℝ) ∧
    (price (fee p K) L : ℝ) ≤ ((K : ℝ)+1) * lengthSum p L := by
  induction L with
  | nil => simp [lengthSum,price]
  | cons e L ih =>
    have h := approxEdge K (sqDist p e)
    simp only [lengthSum,price,fee,List.map_cons,List.sum_cons,Nat.cast_add,mul_add] at *
    exact ⟨add_le_add h.1 ih.1,add_le_add h.2 ih.2⟩

theorem OMA.solution : type_of% @OMA.S_e_mwt_ptas_c2.main := by
  constructor
  · intro n
    calc
      candidates n ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, n := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          by have := Finset.mem_range.mp hj;omega
      _ = n^3 := by simp [pow_succ,mul_assoc]
  intro p K i j _ hij
  refine ⟨valid (fee p K) i j hij,fun U hu => ?_⟩
  have h := minimum (fee p K) hu
  exact ⟨h,le_trans (approxList p K _).1 (le_trans (Nat.cast_le.mpr h) (approxList p K U).2)⟩
