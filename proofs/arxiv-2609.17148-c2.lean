import OMAStatements.S_arxiv_2609_17148_c2
open OMA.S_arxiv_2609_17148_c2

namespace PlaneComparison
variable {K : Type} [Field K]

private theorem xInj (m : ℕ) : Function.Injective (X (K := K) m) := by
  intro u v h
  funext i j
  have hh := congrFun (congrFun h (i+m)) j
  simpa [X] using hh

private theorem cross (m n : ℕ) (u : S K) : Y n (X m u) = X m (Y n u) := by
  funext i j
  by_cases h : m ≤ i <;> by_cases k : n ≤ j <;> simp [X,Y,h,k]

private theorem syzygy (m n : ℕ) (u v : S K) :
    Y n u = X m v ↔ ∃ h, X m h = u ∧ Y n h = v := by
  constructor
  · intro rel
    let h := fun i j => u (i+m) j
    have hu : X m h = u := by
      funext i j
      by_cases hi : m ≤ i
      · simp [X,h,hi]
      · have hh := congrFun (congrFun rel i) (j+n)
        simp [Y,X,hi] at hh
        simp [X,hi,hh]
    exact ⟨h,hu,xInj m (by rw [← cross, hu, rel])⟩
  · rintro ⟨h,rfl,rfl⟩
    exact cross _ _ _

private theorem quotient (m n : ℕ) (u : S K) :
    rectangle m n u = 0 ↔ ∃ w : OneForms K, Y n w.1 - X m w.2 = u := by
  constructor
  · intro van
    refine ⟨(fun i j => if i < m then u i (j+n) else 0, fun i j => -u (i+m) j), ?_⟩
    funext i j
    by_cases h : m ≤ i
    · simp [Y,X,h, Nat.not_lt.mpr h]
    · have hi := Nat.lt_of_not_ge h
      by_cases k : n ≤ j
      · simp [Y,X,h,k,hi]
      · have hz : u i j = 0 := congrFun (congrFun van ⟨i,hi⟩) ⟨j,Nat.lt_of_not_ge k⟩
        simp [Y,X,h,k,hz]
  · rintro ⟨w,rfl⟩
    funext i j
    simp [rectangle,Y,X,Nat.not_le.mpr i.isLt,Nat.not_le.mpr j.isLt]

private theorem onto (m n : ℕ) : Function.Surjective (rectangle (K := K) m n) := by
  intro a
  refine ⟨fun i j => if h : i < m then if g : j < n then a ⟨i,h⟩ ⟨j,g⟩ else 0 else 0, ?_⟩
  funext i j
  simp [rectangle, i.isLt, j.isLt]

private theorem xNeg (m : ℕ) (u : S K) : X m (-u) = -X m u := by
  funext i j
  by_cases hi : m ≤ i <;> simp [X,hi]

private theorem yNeg (n : ℕ) (u : S K) : Y n (-u) = -Y n u := by
  funext i j
  by_cases hj : n ≤ j <;> simp [Y,hj]

private theorem basic (m n : ℕ) : computes (K := K) m n (dirks m n 0) := by
  have e (h : S K) : (dirks m n 0).d₀ h = (X m h, Y n h) := by
    apply Prod.ext <;> simp [dirks,rowT]
  have d (w : OneForms K) : (dirks m n 0).d₁ w = Y n w.1 - X m w.2 := by
    simp [dirks,colT,sub_eq_add_neg]
  refine ⟨?_,?_,?_,onto m n⟩
  · intro u v eq
    rw [e,e] at eq
    exact xInj m (congrArg Prod.fst eq)
  · rintro ⟨u,v⟩
    rw [d,sub_eq_zero]
    simp only [e, Prod.mk.injEq]
    exact syzygy _ _ _ _
  · intro u
    simp only [d]
    exact quotient _ _ _

private theorem flipFirst {m n : ℕ} (A B : Three K) (hA : computes m n A)
    (odd : ∀ w, A.d₁ (-w) = -A.d₁ w)
    (f : ∀ h, B.d₀ h = -A.d₀ h) (g : ∀ w, B.d₁ w = A.d₁ w) :
    computes m n B := by
  obtain ⟨inj, mid, top, sur⟩ := hA
  refine ⟨?_,?_,?_,sur⟩
  · intro a b eq
    rw [f,f] at eq
    exact inj (neg_injective eq)
  · intro w
    rw [g, ← neg_eq_zero, ← odd, mid]
    simp only [f, neg_eq_iff_eq_neg]
  · intro u
    simp only [g]
    exact top u

private theorem suspend {m n : ℕ} (A : Three K) (hA : computes m n A)
    (odd : ∀ w, A.d₁ (-w) = -A.d₁ w) : computes m n (next A) := by
  let B : Three K := ⟨fun h => -A.d₀ h, A.d₁⟩
  obtain ⟨inj,mid,top,sur⟩ := flipFirst A B hA odd (fun _ => rfl) (fun _ => rfl)
  refine ⟨inj,?_,?_,sur⟩
  · intro w
    change -B.d₁ w = 0 ↔ _
    rw [neg_eq_zero]
    exact mid w
  · intro u
    rw [← neg_eq_zero, show -rectangle m n u = rectangle m n (-u) by rfl, top]
    change (∃ w, A.d₁ w = -u) ↔ ∃ w, -A.d₁ w = u
    simp only [neg_eq_iff_eq_neg]

private theorem inductionStep (m n q : ℕ) :
    let D := dirks (K := K) m n q
    let N := ning (K := K) m n q
    (∀ h, N.d₀ h = -D.d₀ h) ∧ (∀ w, N.d₁ w = D.d₁ w) ∧
      (∀ w, D.d₁ (-w) = -D.d₁ w) ∧ computes m n D := by
  induction q with
  | zero =>
    refine ⟨?_,?_,?_,basic _ _⟩
    · intro h
      apply Prod.ext <;> simp [ning,dirks,rowT]
    · intro w
      simp [ning,dirks,colT,sub_eq_add_neg]
    · intro w
      simp [dirks,colT,xNeg,yNeg,add_comm]
  | succ q ih =>
    obtain ⟨f,g,o,c⟩ := ih
    refine ⟨?_,?_,?_,suspend _ c o⟩
    · intro h
      exact congrArg Neg.neg (f h)
    · intro w
      exact congrArg Neg.neg (g w)
    · intro w
      exact congrArg Neg.neg (o w)

end PlaneComparison

open PlaneComparison in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17148_c2.main := by
  intro F _ m n q _ _ D N
  obtain ⟨f,g,o,c⟩ := inductionStep (K := F) m n q
  exact ⟨f, fun w => (g (-w)).trans (o w), c, flipFirst D N c o f g⟩
