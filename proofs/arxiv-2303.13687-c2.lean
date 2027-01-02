import OMAStatements.S_arxiv_2303_13687_c2
open OMA.S_arxiv_2303_13687_c2
namespace Staircase
variable {K : Type} [Field K] {D : Exp → Prop} {u : Exp}

def gap (u g : Exp) (i : Axis) : Exp := fun j => u j - down g i j

/-- If g fits in u, the two-cycle equations identify all coefficients
paired with the nonzero terms of the one-cycle. Their sum cancels. -/
theorem inside (lo : Lower D) (hu : D u) (X : OnePart D K)
    (fit : ∀ i, X.g i ≤ u i) (B : Two D K) : wedge X B u = 0 := by
  by_cases all : ∀ i, X.a i = 0
  · simp [wedge,entry,all]
  obtain ⟨i,hi⟩ := not_forall.mp all
  have gi := (X.support i hi).1
  have equal (j) (hj : X.a j ≠ 0) :
      B.B j (gap u X.g j) = B.B i (gap u X.g i) := by
    by_cases ji : j = i
    · rw [ji]
    have gj := (X.support j hj).1
    let w := up (gap u X.g j) i
    have hw : D w := by
      apply lo w u hu
      intro k
      by_cases ki : k = i
      · subst k
        simp [w,up,gap,down,Ne.symm ji]
        have := fit i
        omega
      · simp [w,up,gap,ki]
    have pi : w i ≠ 0 := by simp [w,up]
    have pj : w j ≠ 0 := by
      simp [w,up,gap,down,ji]
      have := fit j
      omega
    have ei : down w i = gap u X.g j := by
      funext k
      by_cases ke : k = i <;> simp [down,w,up,ke]
    have ej : down w j = gap u X.g i := by
      funext k
      have := fit k
      dsimp [down,w,up,gap]
      split_ifs <;> subst_vars <;> omega
    have eq := B.cycle w hw j i
    simpa [timesVar,pi,pj,ei,ej] using eq
  have each (j) : entry X B u j = X.a j * B.B i (gap u X.g i) := by
    have le : ∀ k, down X.g j k ≤ u k := by
      intro k
      have := fit k
      unfold down
      split <;> omega
    unfold entry
    rw [if_pos le]
    by_cases hz : X.a j = 0
    · simp [hz]
    · exact congrArg (X.a j * ·) (equal j hz)
  unfold wedge
  simp_rw [each]
  rw [← Finset.sum_mul,X.cycle (lo _ _ hu fit),zero_mul]

def axisPart (u : Exp) (i : Axis) : Exp := fun j => if j = i then u i else 0

/-- At exponent u, a row that can ever contribute must be the pure
power cycle on one axis, with exponent exactly uᵢ. -/
theorem active (lo : Lower D) (hu : D u) (X : OnePart D K)
    (B : Two D K) (h : wedge X B u ≠ 0) :
    ∃ i, ¬ D (up (axisPart u i) i) ∧
      ∀ C : Two D K, wedge X C u = X.a i * C.B i (fun j => u j - axisPart u i j) := by
  have nf : ¬ ∀ i, X.g i ≤ u i := fun f => h (inside lo hu X f B)
  obtain ⟨i,hi⟩ := not_forall.mp nf
  have single (C : Two D K) : wedge X C u = entry X C u i := by
    apply Fintype.sum_eq_single i
    intro j ji
    have bad : ¬ ∀ k, down X.g j k ≤ u k := fun f => hi (by
      simpa [down, Ne.symm ji] using f i)
    simp [entry,bad]
  rw [single,entry] at h
  split at h
  next le =>
    have ei : X.g i = u i + 1 := by
      have := le i
      simp [down] at this
      omega
    have nz := (mul_ne_zero_iff.mp h).2
    have pure : down X.g i = axisPart u i := by
      funext j
      by_cases ji : j = i
      · simp [down,axisPart,ji,ei]
      simp only [down,axisPart,if_neg ji]
      by_contra gj
      let w := up (gap u X.g i) j
      have hw : D w := by
        apply lo w u hu
        intro k
        by_cases kj : k = j
        · subst k
          have := le j
          simp [down,ji] at this
          simp [w,up,gap,down,ji]
          omega
        · simp [w,up,gap,kj]
      have pj : w j ≠ 0 := by simp [w,up]
      have pi : w i = 0 := by simp [w,up,gap,down,Ne.symm ji,ei]
      have ej : down w j = gap u X.g i := by
        funext k
        by_cases ke : k = j <;> simp [down,w,up,ke]
      apply nz
      change B.B i (gap u X.g i) = 0
      simpa [timesVar,pj,pi,ej] using B.cycle w hw i j
    have e : up (axisPart u i) i = X.g := by
      rw [← pure]
      funext k
      by_cases ki : k = i <;> simp [up,down,ki,ei]
    refine ⟨i, ?_, ?_⟩
    · rw [e]
      intro hg
      have su := X.cycle hg
      rw [Fintype.sum_eq_single i] at su
      · exact (mul_ne_zero_iff.mp h).1 su
      · intro j ji
        by_contra na
        have := (X.support j na).1
        rw [← e] at this
        simp [axisPart,up,ji] at this
    · intro C
      rw [single,entry,if_pos le,pure]
  next => exact False.elim (h rfl)

theorem sameAxis (lo : Lower D) (hu : D u) (hp : monoExact D K)
    {i j : Axis} (hi : ¬ D (up (axisPart u i) i))
    (hj : ¬ D (up (axisPart u j) j)) : i = j := by
  by_contra ij
  have part (t : Axis) : D (axisPart u t) := by
    apply lo _ _ hu
    intro k
    by_cases kt : k = t <;> simp [axisPart,kt]
  have hab : D (plus (axisPart u i) (axisPart u j)) := by
    apply lo _ _ hu
    intro k
    by_cases ki : k = i
    · subst k
      simp [plus,axisPart,ij]
    · by_cases kj : k = j <;> simp [plus,axisPart,ki,kj,Ne.symm ij]
  obtain ⟨c,hc⟩ := hp i j ij _ _ (part i) (part j) hi hj
  have third : ∀ a b : Axis, ∃ k, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k,ki,kj⟩ := third i j
  have eq := hc _ hab k
  simp [timesVar,plus,axisPart,ki,kj] at eq

theorem minor (lo : Lower D) (hu : D u) (hp : monoExact D K)
    (X Y : OnePart D K) (B C : Two D K) :
    wedge X B u * wedge Y C u = wedge X C u * wedge Y B u := by
  by_cases x : ∀ B : Two D K, wedge X B u = 0
  · simp [x]
  by_cases y : ∀ B : Two D K, wedge Y B u = 0
  · simp [y]
  obtain ⟨P,hP⟩ := not_forall.mp x
  obtain ⟨Q,hQ⟩ := not_forall.mp y
  obtain ⟨i,hi,hx⟩ := active lo hu X P hP
  obtain ⟨j,hj,hy⟩ := active lo hu Y Q hQ
  have := sameAxis lo hu hp hi hj
  subst j
  rw [hx,hx,hy,hy]
  ring

end Staircase

open Staircase in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13687_c2.main := by
  intro K _ D lo
  have rank (hp : monoExact D K) (m n : ℕ) (x : Fin m → OnePart D K)
      (y : Fin n → OnePart D K) (B C : Two D K) (u : Exp) (hu : D u) :
      product x B u * product y C u = product x C u * product y B u := by
    unfold product
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => minor lo hu hp (x i) (y j) B C
  refine ⟨rank, ?_⟩
  rintro ⟨hp,m,n,x,y,B,C,z,⟨u,hu,hz⟩,h⟩
  obtain ⟨e₁,e₂,e₃,e₄⟩ := h u hu
  have eq := rank hp m n x y B C u hu
  rw [e₁,e₂,e₃,e₄,zero_mul] at eq
  exact mul_ne_zero hz hz eq
