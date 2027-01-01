import OMAStatements.S_arxiv_2403_03754_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2403_03754_c2

private def times (p q : Terms) : Terms :=
  p.flatMap (fun a => q.map (fun b => (a.1*b.1,a.2+b.2)))

private theorem plus (u : ℚ) (p q : Terms) :
    eval u (p ++ q) = eval u p + eval u q := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    simp [eval,ih,add_assoc]

private theorem timesEval (u : ℚ) (p q : Terms) :
    eval u (times p q) = eval u p * eval u q := by
  have one : ∀ (a i : ℕ) (l : Terms),
      eval u (l.map (fun b => (a*b.1,i+b.2))) = a * u^i * eval u l := by
    intro a i l
    induction l with
    | nil => simp [eval]
    | cons b l ih =>
      obtain ⟨d,j⟩ := b
      simp only [List.map_cons,eval,Nat.cast_mul,pow_add,ih]
      ring
  induction p with
  | nil => simp [times,eval]
  | cons a p ih =>
    obtain ⟨c,i⟩ := a
    change eval u (q.map (fun b => (c*b.1,i+b.2)) ++ times p q) = _
    rw [plus,one,ih,eval,add_mul]

set_option maxHeartbeats 1200000 in
private theorem seed (k : Piece) :
    ∃ P Q : Terms, ∀ x : ℚ, x ≠ 0 →
      let u := (x - x⁻¹)^2
      alex k (x^2) = eval u P ∧ rho k (x^2) = -u * eval u Q := by
  cases k with
  | trefoil =>
    refine ⟨[(1,0),(1,1)],[(2,0),(1,1)],?_⟩
    intro x hx
    simp [eval,alex,rho]
    constructor <;> field_simp <;> ring
  | cinquefoil =>
    refine ⟨[(1,0),(3,1),(1,2)],[(10,0),(21,1),(12,2),(2,3)],?_⟩
    intro x hx
    simp [eval,alex,rho]
    constructor <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754_c2.main := by
  intro ks
  induction ks with
  | nil =>
    refine ⟨[(1,0)],[],?_⟩
    intro x hx
    simp [assembled,eval]
  | cons k ks ih =>
    obtain ⟨p,q,h⟩ := seed k
    obtain ⟨P,Q,H⟩ := ih
    refine ⟨times p P,times q (times P P) ++ times (times p p) Q,?_⟩
    intro x hx
    obtain ⟨a,b⟩ := h x hx
    obtain ⟨c,d⟩ := H x hx
    simp only [assembled,a,b,c,d,plus,timesEval]
    constructor
    · exact True.intro
    · ring
