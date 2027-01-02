import OMAStatements.S_arxiv_2104_01251_c2
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic

open OMA.S_arxiv_2104_01251_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251_c2.main := by
  intro H _ C P q hq roots pat
  have pos : 0 < q := by omega
  have swap (x : H) (n : Nat) : (x^n)^q = (x^q)^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  constructor
  · rintro ⟨E, he⟩
    let up := fun r : Nat × Nat × Nat => (q*r.1*q, r.2.1, r.2.2)
    refine ⟨E.map up, ?_⟩
    intro l m hc
    obtain ⟨M, rfl⟩ := roots m
    obtain ⟨a,b,d,mem,ha,eq⟩ := he (l^q) M (Or.inr ⟨l,hc,rfl⟩)
    refine ⟨q*a*q,b,d,List.mem_map.mpr ⟨(a,b,d),mem,rfl⟩,
      Nat.mul_pos (Nat.mul_pos pos ha) pos, ?_⟩
    have e := congrArg (fun x : H => x^q) eq
    rw [mul_pow, swap M b, swap M d] at e
    simpa only [pow_mul] using e
  · rintro ⟨E, he⟩
    obtain ⟨D, hd⟩ := pat
    let down := fun r : Nat × Nat × Nat => (r.1, q*r.2.1*q, q*r.2.2*q)
    refine ⟨D ++ E.map down, ?_⟩
    rintro L M (h|⟨l,hc,rfl⟩)
    · obtain ⟨a,b,d,mem,ha,eq⟩ := hd L M h
      exact ⟨a,b,d,List.mem_append.mpr (Or.inl mem),ha,eq⟩
    · obtain ⟨a,b,d,mem,ha,eq⟩ := he l (M^q) hc
      refine ⟨a,q*b*q,q*d*q,List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨(a,b,d),mem,rfl⟩)),ha,?_⟩
      have e := congrArg (fun x : H => x^q) eq
      rw [mul_pow, swap l a] at e
      simpa only [pow_mul] using e
