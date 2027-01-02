import OMAStatements.S_mo_379875_c2
open OMA.S_mo_379875_c2

variable {R : Type} [CommRing R]

private theorem generate (hp : pivots R) (K : Set (Mat R))
    (hm : ∀ p ∈ K, ∀ q ∈ K, matMul p q ∈ K)
    (hu : ∀ r, upper r ∈ K) (hl : ∀ r, lower r ∈ K) :
    {p | det p = 1} ⊆ K := by
  have swap (a u : R) (h : a*u = 1) : ((0,a),(-u,0)) ∈ K := by
    have e := hm _ (hm _ (hu a) _ (hl (-u))) _ (hu a)
    have ha : u*a = 1 := (mul_comm _ _).trans h
    simpa [matMul, upper, lower, h, ha] using e
  have w : ((0,-1),(1,0)) ∈ K := by simpa using swap (-1) (-1) (by simp)
  have pivot (a b c d u : R) (he : a*d - b*c = 1) (h : a*u = 1) :
      ((a,b),(c,d)) ∈ K := by
    have diag : ((a,0),(0,u)) ∈ K := by
      simpa [matMul] using hm _ (swap a u h) _ w
    have e1 : c*u*a = c := by rw [mul_right_comm, mul_assoc, h, mul_one]
    have mid : ((a,0),(c,u)) ∈ K := by
      simpa [lower, matMul, e1] using hm _ (hl (c*u)) _ diag
    have e2 : a*(b*u) = b := by rw [mul_left_comm, h, mul_one]
    have e3 : c*(b*u) + u = d := by
      calc
        _ = (b*c + 1)*u := by ring
        _ = (a*d)*u := by rw [← he]; ring
        _ = d := by rw [mul_right_comm, h, one_mul]
    simpa [upper, matMul, e2, e3] using hm _ mid _ (hu (b*u))
  rintro ⟨⟨a,b⟩,c,d⟩ he
  change a*d - b*c = 1 at he
  have h : a*d + c*(-b) = 1 := by rw [← he]; ring
  rcases hp a c d (-b) h with ⟨u, h⟩ | ⟨u,h⟩
  · exact pivot a b c d u he h
  · have hr : c*(-b) - d*(-a) = 1 := by rw [← he]; ring
    simpa [matMul] using hm _ w _ (pivot c d (-a) (-b) u hr h)

variable [TopologicalSpace R] [IsTopologicalRing R]

private theorem mult_cont (f g : Mat R → Mat R) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => matMul (f x) (g x)) := by
  apply Continuous.prodMk <;> apply Continuous.prodMk
  · exact (hf.fst.fst.mul hg.fst.fst).add (hf.fst.snd.mul hg.snd.fst)
  · exact (hf.fst.fst.mul hg.fst.snd).add (hf.fst.snd.mul hg.snd.snd)
  · exact (hf.snd.fst.mul hg.fst.fst).add (hf.snd.snd.mul hg.snd.fst)
  · exact (hf.snd.fst.mul hg.fst.snd).add (hf.snd.snd.mul hg.snd.snd)

theorem OMA.solution : type_of% @OMA.S_mo_379875_c2.main := by
  intro R _ _ _ _ hp H s t hi hm hd hs ht ds dt
  have mult : ∀ p ∈ closure H, ∀ q ∈ closure H, matMul p q ∈ closure H := by
    intro p h q k
    have left : Set.MapsTo (fun x => matMul x q) H (closure H) := by
      intro a ha
      have right : Set.MapsTo (matMul a) H H := fun _ hb => hm _ ha _ hb
      exact right.closure (mult_cont (fun _ => a) id continuous_const continuous_id) k
    exact isClosed_closure.closure_subset
      (left.closure (mult_cont id (fun _ => q) continuous_id continuous_const) h)
  have lift (f : R → Mat R) (r : R) (cf : Continuous f)
      (zero : f 0 ∈ H) (base : f r ∈ H)
      (add : ∀ x y, f (x+y) = matMul (f x) (f y))
      (dense : DenseRange (fun n : ℕ => (n:R)*r)) : ∀ a, f a ∈ closure H := by
    have m : Set.MapsTo f (Set.range (fun n : ℕ => (n:R)*r)) H := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using zero
      | succ n ih =>
        change f (((Nat.succ n : ℕ) : R)*r) ∈ H
        rw [Nat.cast_succ, add_mul, one_mul, add]
        exact hm _ ih _ base
    exact fun a => m.closure cf (dense a)
  refine Set.Subset.antisymm (closure_minimal ?_ ?_) (generate hp _ mult ?_ ?_)
  · exact fun p h => hd p h
  · have cont : Continuous (det (R := R)) :=
      (continuous_fst.fst.mul continuous_snd.snd).sub
        (continuous_fst.snd.mul continuous_snd.fst)
    exact isClosed_eq cont continuous_const
  · exact lift upper s
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)
      hi hs (by intro x y; simp [matMul, upper, add_comm]) ds
  · exact lift lower t
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      hi ht (by intro x y; simp [matMul, lower]) dt
