import OMAStatements.S_arxiv_2006_13083_c2
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2006_13083_c2

private theorem dominant {a b c d : ℤ} (h : a < c ∨ a = c ∧ b ≤ d) :
    ∃ m : ℕ, ∀ n ≥ m, a*(n:ℤ)+b ≤ c*n+d := by
  refine ⟨(b-d).toNat, ?_⟩
  intro n hn
  rcases h with h | ⟨rfl,h⟩
  · have hh := mul_le_mul_of_nonneg_right (show a+1 ≤ c by omega)
      (show 0 ≤ (n:ℤ) by omega)
    have h' : b-d ≤ (n:ℤ) := by omega
    linarith
  · omega

private theorem combined (w : Grade → ℤ) {S T : Set Grade} {a b : ℤ}
    (hs : peak w S a) (ht : peak w T b) (h : a ≤ b) : peak w (S ∪ T) b := by
  obtain ⟨x,hx,hw⟩ := ht.1
  refine ⟨⟨x,Or.inr hx,hw⟩, ?_⟩
  rintro y (hy|hy)
  · exact (hs.2 y hy).trans h
  · exact ht.2 y hy

private theorem growth (w : Grade → ℤ) (add : ∀ x y, w (x+y) = w x + w y)
    (S : ℕ → Set Grade) (h : family S) : linearTail S w := by
  induction h with
  | block B C hb hc =>
    obtain ⟨u,hu,hb⟩ := B.exists_max_image w hb
    obtain ⟨v,hv,hc⟩ := C.exists_max_image w hc
    refine ⟨w v,w u,0,?_⟩
    intro n _
    induction n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact ⟨⟨u,hu,rfl⟩,hb⟩
    | succ n ih =>
      specialize ih (Nat.zero_le n)
      obtain ⟨x,hx,hw⟩ := ih.1
      refine ⟨⟨x+v,⟨x,hx,v,hv,rfl⟩,?_⟩,?_⟩
      · rw [add,hw,Nat.cast_succ]
        ring
      · rintro _ ⟨i,hi,j,hj,rfl⟩
        rw [add,Nat.cast_succ]
        linarith [ih.2 i hi, hc j hj]
  | @sum S T _ _ ih ik =>
    obtain ⟨a,b,m,hs⟩ := ih
    obtain ⟨c,d,l,ht⟩ := ik
    by_cases h : a < c ∨ a = c ∧ b ≤ d
    · obtain ⟨r,hr⟩ := dominant h
      refine ⟨c,d,m+l+r,?_⟩
      intro n hn
      exact combined w (hs n (by omega)) (ht n (by omega)) (hr n (by omega))
    · obtain ⟨r,hr⟩ := dominant (show c < a ∨ c = a ∧ d ≤ b by omega)
      refine ⟨a,b,m+l+r,?_⟩
      intro n hn
      change peak w (S n ∪ T n) _
      rw [Set.union_comm]
      exact combined w (ht n (by omega)) (hs n (by omega)) (hr n (by omega))

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083_c2.main := by
  intro S h
  exact ⟨growth _ (by intro x y; simp; ring) S h, growth _ (fun _ _ => rfl) S h⟩
