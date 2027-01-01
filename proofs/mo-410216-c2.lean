import OMAStatements.S_mo_410216_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_410216_c2

variable {R : Type} [CommRing R]

private theorem flipB {x y : R} (h : bezout x y) : bezout y x := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,by rw [add_comm,e]⟩

private theorem raiseB {x y : R} (h : bezout x y) (n : Nat) : bezout x (y^n) := by
  induction n with
  | zero => exact ⟨0,1,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,e⟩ := h
    obtain ⟨u,v,t⟩ := ih
    refine ⟨a*(u*x+v*y^n)+b*y*u,b*v,?_⟩
    calc
      _ = (a*x+b*y)*(u*x+v*y^n) := by rw [pow_succ]; ring
      _ = 1 := by rw [e,t,mul_one]

private theorem difference (f g : R) (m n : Nat) (hm : m < n) :
    ∃ k, level f g n = k*level f g m + (g^(2^n:Nat)+g^(2^n:Nat)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n
    · subst m
      refine ⟨f^(2^n:Nat)-g^(2^n:Nat),?_⟩
      unfold level
      rw [Nat.pow_succ,pow_mul,pow_mul]
      ring
    · obtain ⟨k,hk⟩ := ih (by omega)
      have he : f^(2^n:Nat)-g^(2^n:Nat) = k*level f g m := by
        change f^(2^n:Nat)+g^(2^n:Nat) = _ at hk
        calc
          _ = (f^(2^n:Nat)+g^(2^n:Nat))-(g^(2^n:Nat)+g^(2^n:Nat)) := by ring
          _ = _ := by rw [hk]; ring
      refine ⟨level f g n*k,?_⟩
      rw [mul_assoc,← he]
      unfold level
      rw [Nat.pow_succ,pow_mul,pow_mul]
      ring

private theorem pair (c f g : R) (hc : c+c=1) (h : bezout f g) (m n : Nat)
    (hm : m < n) : bezout (level f g m) (level f g n) := by
  obtain ⟨u,v,e⟩ := flipB (raiseB (flipB h) (2^m))
  have hb : bezout (level f g m) g := by
    refine ⟨u,v-u*g^(2^m-1:Nat),?_⟩
    have hp : g^(2^m-1:Nat)*g = g^(2^m:Nat) := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ (2:Nat)^m from Nat.pow_pos (by decide))]
    unfold level
    calc
      _ = u*f^(2^m:Nat)+v*g+u*(g^(2^m:Nat)-g^(2^m-1:Nat)*g) := by ring
      _ = 1 := by rw [e,hp]; ring
  obtain ⟨a,b,he⟩ := raiseB hb (2^n)
  obtain ⟨k,hk⟩ := difference f g m n hm
  refine ⟨a-b*c*k,b*c,?_⟩
  rw [hk]
  calc
    _ = a*level f g m+b*(c+c)*g^(2^n:Nat) := by ring
    _ = 1 := by rw [hc,mul_one,he]

private theorem common {x y d : R} (h : bezout x y) (hx : d ∣ x) (hy : d ∣ y) : d ∣ 1 := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨s,rfl⟩ := hy
  exact ⟨a*r+b*s,by rw [← e]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_410216_c2.main := by
  intro R _ c f g hc h
  have hp := pair c f g hc h
  refine ⟨hp,?_⟩
  intro ds
  induction ds with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases hd : ∃ m, d ∣ level f g m
    · obtain ⟨m,hm⟩ := hd
      refine ⟨N+m+1,fun n hn x hx he => ?_⟩
      rcases List.mem_cons.mp hx with rfl|ht
      · exact common (hp m n (by omega)) hm he
      · exact hN n (by omega) x ht he
    · refine ⟨N,fun n hn x hx he => ?_⟩
      rcases List.mem_cons.mp hx with rfl|ht
      · exact False.elim (hd ⟨n,he⟩)
      · exact hN n hn x ht he
