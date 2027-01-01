import OMAStatements.S_mo_321774_c2
import Mathlib.Init

open OMA.S_mo_321774_c2

variable {V : Type}

private theorem cut (P Q : V → Bool) (t : List V) (a : V)
    (h : t.length + 1 < (a::t).countP P + t.countP Q) :
    ∃ A z w B, a::t = A ++ (z::w::B) ∧ P z = true ∧ Q w = true := by
  induction t generalizing a with
  | nil =>
    cases ha : P a <;> simp [ha] at h
  | cons b t ih =>
    by_cases he : P a = true ∧ Q b = true
    · exact ⟨[],a,b,t,rfl,he⟩
    have hc : t.length+1 < (b::t).countP P + t.countP Q := by
      rw [List.length_cons,List.countP_cons,List.countP_cons (p := Q)] at h
      cases hp : P a <;> cases hq : Q b <;> simp [hp,hq] at he h <;> omega
    obtain ⟨A,z,w,B,ht,hz,hw⟩ := ih b hc
    exact ⟨a::A,z,w,B,congrArg (List.cons a) ht,hz,hw⟩

private theorem joinCost (G : V → V → Bool) (A : List V) (z w : V) (B : List V) :
    misses G (A ++ (z::w::B)) = misses G (A++[z]) +
      (if G z w then 0 else 1) + misses G (w::B) := by
  induction A with
  | nil => simp [misses]
  | cons a A ih =>
    cases A with
    | nil => simp [misses,Nat.add_assoc]
    | cons b A =>
      simp only [List.cons_append] at ih ⊢
      simp only [misses] at ih ⊢
      omega

private theorem revCost (G : V → V → Bool) (hs : ∀ u v, G u v = G v u)
    (L : List V) : misses G L.reverse = misses G L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      rw [List.reverse_cons] at ih
      have ht := joinCost G L.reverse b a []
      simp only [List.cons_append,List.nil_append] at *
      rw [ht,ih,hs b a]
      simp [misses,Nat.add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_321774_c2.main := by
  intro V G hl hs y x L _ hxy h
  have hyx : G y x = false := (hs y x).trans hxy
  have hh : L.length + 2 ≤ L.countP (G x) + L.countP (G y) := by
    simpa [List.countP_append,List.countP_cons,hl,hxy,hyx,Nat.add_assoc] using h
  have ex : ∃ A z w B, L = A ++ (z::w::B) ∧ G x z = true ∧ G y w = true := by
    cases L with
    | nil => simp at hh
    | cons a t =>
      apply cut
      rw [List.length_cons,List.countP_cons (p := G y)] at hh
      split at hh <;> omega
  obtain ⟨A,z,w,B,rfl,hz,hw⟩ := ex
  refine ⟨A,z,w,B,rfl,hz,hw,?_⟩
  have hzx := (hs z x).trans hz
  have hwy := (hs w y).trans hw
  have hrev := revCost G hs (w::(B++[x]))
  simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.append_assoc,List.cons_append,
    List.nil_append] at hrev
  have ho := joinCost G (y::(A++(z::w::B))) x y []
  have hn := joinCost G (y::(A++(z::x::B.reverse))) w y []
  have h₁ := joinCost G (y::A) z w (B++[x])
  have h₂ := joinCost G (y::A) z x (B.reverse++[w])
  rw [hxy] at ho
  rw [hwy] at hn
  rw [hzx] at h₂
  unfold cost
  simp only [List.cons_append,List.append_assoc,List.nil_append] at ho hn h₁ h₂ ⊢
  simp only [Bool.false_eq_true,if_false,if_true] at ho hn h₂
  omega
