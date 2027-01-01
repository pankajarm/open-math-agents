import OMAStatements.S_arxiv_2208_10595_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2208_10595_c2

private theorem classes (d A k : ℕ) (h : 0 < A) :
    compatible d A k ↔ k = d*A ∧ A ∣ d := by
  unfold compatible
  rw [← mul_pow]
  constructor
  · rintro ⟨⟨t,ht⟩,e⟩
    have eq : k = d*A := by
      apply Nat.le_antisymm
      · by_contra hn
        have hlt : d*A < k := by omega
        have h2 := Nat.mul_self_lt_mul_self hlt
        rw [pow_two,pow_two] at e
        omega
      · by_contra hn
        have hlt : k < d*A := by omega
        have h2 := Nat.mul_self_lt_mul_self hlt
        rw [pow_two,pow_two] at e
        omega
    refine ⟨eq,t,Nat.eq_of_mul_eq_mul_left h ?_⟩
    calc
      A*d = d*A := Nat.mul_comm _ _
      _ = k := eq.symm
      _ = A*(A*t) := by rw [ht]; ring
  · rintro ⟨rfl,⟨t,rfl⟩⟩
    exact ⟨⟨t,by ring⟩,rfl⟩

private theorem divide (d : ℕ) :
    (∃ u v w k, model u v w ∧ 1 < u*v*w ∧ compatible d (u*v*w) k) ↔
      ∃ m, 1 < m ∧ markov m ∧ m ∣ d := by
  constructor
  · rintro ⟨u,v,w,k,⟨a,b,c,⟨ha,hb,hc,eq⟩,hu,hv,hw⟩,gt,ok⟩
    have dvd := ((classes _ _ _ (by omega : 0 < u*v*w)).mp ok).2
    by_cases h : u=1
    · subst u
      simp only [one_mul] at dvd gt
      by_cases j : v=1
      · subst v
        simp only [one_mul] at dvd gt
        have wc := hw.resolve_left (by omega)
        subst w
        exact ⟨c,gt,⟨a,b,hc,ha,hb,by nlinarith⟩,dvd⟩
      · have vb := hv.resolve_left j
        subst v
        exact ⟨b,by omega,⟨a,c,hb,ha,hc,by nlinarith⟩,
          dvd_trans (dvd_mul_right _ _) dvd⟩
    · have ua := hu.resolve_left h
      subst u
      exact ⟨a,by omega,⟨b,c,ha,hb,hc,eq⟩,
        dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) dvd⟩
  · rintro ⟨a,gt,⟨b,c,t⟩,da⟩
    refine ⟨a,1,1,d*a,⟨a,b,c,t,Or.inr rfl,Or.inl rfl,Or.inl rfl⟩,?_,?_⟩
    · simpa using gt
    · simp only [mul_one]
      exact (classes d a _ (by omega)).mpr ⟨rfl,da⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595_c2.main := by
  refine ⟨classes,fun d _ => divide d,?_⟩
  intro p hp non u v w k h ok
  have lim : u*v*w ≤ 1 := by
    by_contra hl
    obtain ⟨m,g,hm,hd⟩ := (divide p).mp ⟨u,v,w,k,h,by omega,ok⟩
    have := (hp.eq_one_or_self_of_dvd m hd).resolve_left (by omega)
    exact non (this ▸ hm)
  obtain ⟨a,b,c,⟨ha,hb,hc,_⟩,hu,hv,hw⟩ := h
  have pu : 1 ≤ u := by omega
  have pv : 1 ≤ v := by omega
  have pw : 1 ≤ w := by omega
  have uv : 1 ≤ u*v := Nat.mul_pos pu pv
  have uu : u ≤ u*v := by simpa using Nat.mul_le_mul_left u pv
  have vv : v ≤ u*v := by simpa using Nat.mul_le_mul_right v pu
  have ww : w ≤ u*v*w := by simpa using Nat.mul_le_mul_right w uv
  have uvl : u*v ≤ u*v*w := by simpa using Nat.mul_le_mul_left (u*v) pw
  have eq := ((classes p _ k (by omega)).mp ok).1
  rw [show u*v*w=1 by omega,mul_one] at eq
  exact ⟨by omega,by omega,by omega,eq⟩
