import OMAStatements.S_arxiv_2012_15653_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2012_15653_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653_c2.main := by
  intro X d F B geom cont nonneg skip pay small
  let all : ℕ → Bool := fun _ => true
  let P := ordered F all
  have agree (n : ℕ) (mask : ℕ → Bool) (h : ∀ i < n, mask i = true) :
      ordered F mask n = P n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := ih fun i hi => h i (by omega)
      change (if mask n then F n ∘ ordered F mask n else ordered F mask n) = F n ∘ P n
      simp [h n (by omega), e]
  have tail (n m : ℕ) (hm : n ≤ m) (mask : ℕ → Bool) (h : ∀ i < n, mask i = true)
      (x : X) : d (ordered F mask m x) (P n x) ≤ B n (P n x) := by
    let V k := ordered F mask k x
    have budget : d (V m) (P n x) + B m (V m) ≤ B n (P n x) := by
      induction m, hm using Nat.le_induction with
      | base => simp [V, geom.refl, agree n mask h]
      | succ m _ ih =>
        have step : d (V (m+1)) (V m) + B (m+1) (V (m+1)) ≤ B m (V m) := by
          cases e : mask m with
          | false => simpa [V, geom.refl, ordered, e] using skip m (V m)
          | true => simpa [V, geom.refl, ordered, e] using pay m (V m)
        calc
          _ ≤ (d (V m) (P n x) + d (V (m+1)) (V m)) + B (m+1) (V (m+1)) :=
            add_le_add (by rw [add_comm (d (V m) (P n x))]; exact geom.triangle _ _ _) le_rfl
          _ ≤ d (V m) (P n x) + B m (V m) := by
            rw [add_assoc]
            exact add_le_add le_rfl step
          _ ≤ _ := ih
    exact le_trans (le_add_of_nonneg_right (nonneg m _)) budget

  have converges (x : X) : ∃ y, ∀ ε > 0, ∃ n, ∀ m ≥ n, d y (P m x) < ε := by
    apply geom.complete (fun i => P i x)
    intro ε hε
    obtain ⟨n,h⟩ := small _ (half_pos hε)
    refine ⟨n,?_⟩
    intro i hi j hj
    have a : d (P i x) (P n x) ≤ B n (P n x) := tail n i hi all (fun _ _ => rfl) x
    have b : d (P j x) (P n x) ≤ B n (P n x) := tail n j hj all (fun _ _ => rfl) x
    linarith [geom.triangle (P i x) (P n x) (P j x), geom.symm (P n x) (P j x), h (P n x)]
  let g (x : X) := Classical.choose (converges x)
  have bound (n : ℕ) (x : X) : d (g x) (P n x) ≤ B n (P n x) := by
    apply le_of_not_gt
    intro bad
    obtain ⟨k,hk⟩ := Classical.choose_spec (converges x) _ (sub_pos.mpr bad)
    let m := max k n
    have a : d (g x) (P m x) < d (g x) (P n x) - B n (P n x) := hk m (le_max_left _ _)
    have b : d (P m x) (P n x) ≤ B n (P n x) :=
      tail n m (le_max_right _ _) all (fun _ _ => rfl) x
    linarith [geom.triangle (g x) (P m x) (P n x)]
  have limit : Limit d F g := by
    intro ε hε
    obtain ⟨n,h⟩ := small _ (half_pos hε)
    refine ⟨n,?_⟩
    intro m hm mask huse x
    have step := tail n m hm mask huse x
    rw [geom.symm] at step
    linarith [bound n x,h (P n x),geom.triangle (g x) (P n x) (ordered F mask m x)]
  have each (n : ℕ) : Cont d (P n) := by
    induction n with
    | zero => exact fun _ ε he => ⟨ε,he,fun _ a => a⟩
    | succ n ih =>
      intro x ε he
      obtain ⟨δ,hd,step⟩ := cont n (P n x) ε he
      obtain ⟨r,hr,prev⟩ := ih x δ hd
      exact ⟨r,hr,fun y hy => step _ (prev y hy)⟩
  refine ⟨g,?_,limit,?_,bound⟩
  · intro x ε hε
    have he : 0 < ε/3 := by linarith
    obtain ⟨n,hn⟩ := limit _ he
    have near (z : X) : d (g z) (P n z) < ε/3 := hn n le_rfl all (fun _ _ => rfl) z
    obtain ⟨δ,hd,step⟩ := each n x _ he
    refine ⟨δ,hd,?_⟩
    intro y hy
    linarith [near x, near y, step y hy, geom.symm (P n y) (g y),
      geom.triangle (g x) (P n x) (g y), geom.triangle (P n x) (P n y) (g y)]
  · intro f hf
    funext x
    apply geom.separate
    apply le_antisymm _ (geom.pos _ _)
    apply le_of_not_gt
    intro bad
    obtain ⟨i,hi⟩ := hf _ (half_pos bad)
    obtain ⟨j,hj⟩ := limit _ (half_pos bad)
    let m := max i j
    have a : d (f x) (P m x) < d (f x) (g x)/2 := hi m (le_max_left _ _) all (fun _ _ => rfl) x
    have b : d (g x) (P m x) < d (f x) (g x)/2 := hj m (le_max_right _ _) all (fun _ _ => rfl) x
    linarith [geom.symm (P m x) (g x), geom.triangle (f x) (P m x) (g x)]
