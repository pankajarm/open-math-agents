import OMAStatements.S_arxiv_2603_17618_c2

open OMA.S_arxiv_2603_17618_c2

private lemma powers {G A : Type} [Group G] (f : G → A) (E : ℕ → A → A → Prop)
    (diag : ∀ k a, E k a a)
    (step : ∀ k a b c, E (k+1) a b → E (k+1) b c → E k a c)
    {z u : G} (hz : central z) (m k : ℕ)
    (close : ∀ x, E (k+m) (f (z*x)) (f (u*x))) :
    ∀ x, E k (f (z^m*x)) (f (u^m*x)) := by
  have weaken (i j : ℕ) (h : i ≤ j) (a b : A) (e : E j a b) : E i a b := by
    induction h with
    | refl => exact e
    | step _ ih => exact ih (step _ _ _ _ e (diag _ _))
  induction m generalizing k with
  | zero => intro x; simpa using diag k (f x)
  | succ n ih =>
    intro x
    have h₁ := ih (k+1) (by rwa [show k+1+n = k+n.succ by omega]) (z*x)
    have h₂ := weaken (k+1) (k+n.succ) (by omega) _ _ (close (u^n*x))
    rw [← mul_assoc z, hz (u^n), mul_assoc, ← mul_assoc u, ← pow_succ'] at h₂
    rw [pow_succ z, mul_assoc]
    exact step k _ _ _ h₁ h₂

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618_c2.main := by
  intro G A _ f E m F diag step cen reps
  have build (k : ℕ) (L : List G) (cover : leftCover f (E (k+m)) L) :
      rightCover f (E k) (candidates m F L) := by
    intro t
    obtain ⟨z,hz,r,hr,rfl⟩ := reps t
    obtain ⟨u,hu,h⟩ := cover z
    refine ⟨u^m*r, List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨r,hr,rfl⟩⟩, ?_⟩
    intro x
    rw [← mul_assoc x, ← mul_assoc x, ← cen z x, ← cen u x, mul_assoc, mul_assoc]
    exact powers f E diag step hz m k h (x*r)
  refine ⟨build, ?_⟩
  intro left k
  obtain ⟨L,h⟩ := left (k+m)
  exact ⟨_,build k L h⟩
