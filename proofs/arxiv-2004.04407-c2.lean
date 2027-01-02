import OMAStatements.S_arxiv_2004_04407_c2

open OMA.S_arxiv_2004_04407_c2 Finset

variable {n : ℕ} {w : Fin n → ℤ}

private theorem stackAxis (i : Fin n) (d : ℤ) : Stack w (axial i d) (w i * |d|) := by
  let s : ℤ := if d < 0 then -1 else 1
  have hs : |s| = 1 := by unfold s; split <;> norm_num
  have h (m : ℕ) : Stack w (axial i (s * m)) (w i * m) := by
    induction m with
    | zero =>
      have ha : axial i 0 = 0 := by funext j; simp [axial]
      simpa [ha] using (Stack.empty (w := w))
    | succ m ih =>
      have eq : axial i (s * m) + axial i s = axial i (s * (m+1:ℤ)) := by
        funext j
        simp only [Pi.add_apply, axial]
        split <;> simp [mul_add]
      have b := ih.join (.copy i s hs)
      rw [eq] at b
      rw [Nat.cast_succ, mul_add (w i), mul_one]
      exact b
  have e : s * |d| = d := by
    unfold s
    split
    · rename_i hn; simp [abs_of_neg hn]
    · rename_i hp; simp [abs_of_nonneg (le_of_not_gt hp)]
  simpa only [Int.natCast_natAbs, e] using h d.natAbs

private theorem build (w a : Fin n → ℤ) : Stack w a (weighted w a) := by
  have h (S : Finset (Fin n)) :
      Stack w (fun j => if j ∈ S then a j else 0) (∑ i ∈ S, w i * |a i|) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, if_false, sum_empty]
      exact .empty
    | @insert i S hi ih =>
      rw [sum_insert hi]
      have eq : (fun j => if j ∈ insert i S then a j else 0) =
          axial i (a i) + (fun j => if j ∈ S then a j else 0) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [axial, hi]
        · simp [axial, hj]
      rw [eq]
      exact (stackAxis _ _).join ih
  simpa [weighted] using h univ

private theorem subadd (hw : ∀ i, 0 < w i) (a b : Fin n → ℤ) :
    weighted w (a+b) ≤ weighted w a + weighted w b := by
  unfold weighted
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i).le

private theorem lower (hw : ∀ i, 0 < w i) {a c} (h : Census w a c) :
    weighted w a ≤ c := by
  have hpiece {x χ} (p : Piece w x χ) : χ ≤ 2 ∧ weighted w x ≤ max 0 (-χ) := by
    induction p with
    | leaf i d χ hi hmin =>
      refine ⟨hi, ?_⟩
      unfold weighted
      rw [sum_eq_single i]
      · simpa [axial] using hmin
      · intro j _ hj; simp [axial, hj]
      · simp
    | handle _ ih => omega
    | @split a b χ ψ _ _ ia ib =>
      have := subadd hw a b
      omega
  induction h with
  | empty => simp [weighted]
  | @cons a b χ c hp _ ih =>
    exact (subadd hw a b).trans (add_le_add (hpiece hp).2 ih)

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_04407_c2.main := by
  intro n w R hw assemble cut
  have least (a : Fin n → ℤ) : IsLeast {c | R a c} (weighted w a) :=
    ⟨assemble _ _ (build w a), fun _ h => lower hw (cut _ _ h)⟩
  have ball (y : Fin n → ℝ) : dual R y ↔ ∀ i, |y i| ≤ (w i : ℝ) := by
    constructor
    · intro h i
      have h' := h _ _ (assemble _ _ (.copy i 1 (by simp)))
      rw [sum_eq_single i] at h'
      · simpa [axial] using h'
      · intro j _ hj; simp [axial,hj]
      · simp
    · intro h a c hc
      calc
        _ ≤ ∑ i, |y i * (a i : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (w i : ℝ) * |(a i : ℝ)| := sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
        _ = (weighted w a : ℝ) := by simp [weighted]
        _ ≤ c := by exact_mod_cast ((least a).2 hc)
  have corners (v : Fin n → ℝ) :
      vertex R v ↔ ∀ i, v i = (w i : ℝ) ∨ v i = -(w i : ℝ) := by
    constructor
    · rintro ⟨hv,he⟩ i
      have hb := (ball v).mp hv
      have hi := abs_le.mp (hb i)
      by_contra hn
      have hu : v i ≠ (w i : ℝ) := fun h => hn (.inl h)
      have hl : v i ≠ -(w i : ℝ) := fun h => hn (.inr h)
      let t := (w i : ℝ) - |v i|
      have ht : 0 < t := by
        unfold t
        by_cases hp : 0 ≤ v i
        · rw [abs_of_nonneg hp]; exact sub_pos.mpr (lt_of_le_of_ne hi.2 hu)
        · rw [abs_of_neg (lt_of_not_ge hp)]; linarith [lt_of_le_of_ne hi.1 hl.symm]
      let u := fun j => if j = i then v i + t else v j
      let z := fun j => if j = i then v i - t else v j
      have hu' : dual R u := by
        apply (ball u).mpr
        intro j
        by_cases hj : j = i
        · subst j
          simp only [u, if_true, abs_le]
          unfold t
          constructor <;> linarith [hb i, le_abs_self (v i)]
        · simpa [u,hj] using hb j
      have hz' : dual R z := by
        apply (ball z).mpr
        intro j
        by_cases hj : j = i
        · subst j
          simp only [z, if_true, abs_le]
          unfold t
          constructor <;> linarith [hb i, neg_le_abs (v i)]
        · simpa [z,hj] using hb j
      have h := congrFun (he u z hu' hz' (by
        intro j
        by_cases hj : j = i
        · subst j; simp only [u,z,if_true]; linarith
        · simp only [u,z,if_neg hj]; linarith)) i
      simp only [u,z,if_true] at h
      linarith
    · intro hv
      constructor
      · apply (ball v).mpr
        intro i
        have hi : 0 < (w i : ℝ) := by exact_mod_cast hw i
        rcases hv i with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
      · intro x y hx hy h
        funext i
        have h₁ := abs_le.mp ((ball x).mp hx i)
        have h₂ := abs_le.mp ((ball y).mp hy i)
        rcases hv i with hi | hi <;> linarith [h i]
  refine ⟨least, ball, corners, ?_⟩
  intro u v hu hv i
  rcases (corners u).mp hu i with h | h <;> rcases (corners v).mp hv i with k | k
  · exact ⟨w i,w i,0,h,k,by omega⟩
  · exact ⟨w i,-w i,w i,h,by simpa using k,by omega⟩
  · exact ⟨-w i,w i,-w i,by simpa using h,k,by omega⟩
  · exact ⟨-w i,-w i,0,by simpa using h,by simpa using k,by omega⟩
