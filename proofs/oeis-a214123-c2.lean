import OMAStatements.S_oeis_a214123_c2
import Mathlib.Init

open OMA.S_oeis_a214123_c2

private theorem one (n : Nat) (h : 2 ≤ n) : least n 1 ↔ prime (2*n-1) := by
  unfold least
  rw [Nat.one_mul,show n+(n-1) = 2*n-1 by omega]
  exact ⟨fun h => h.2.1, fun hp => ⟨by decide,hp,fun _ hj _ => hj⟩⟩

private theorem half (p : Nat) (hp : prime p) (hl : 2 < p) :
    least ((p+1)/2) 1 := by
  have hodd : ¬2 ∣ p := by
    intro hd
    have := hp.2 2 hd
    omega
  apply (one _ (by omega)).mpr
  rw [show 2*((p+1)/2)-1 = p by omega]
  exact hp

theorem OMA.solution : type_of% @OMA.S_oeis_a214123_c2.main := by
  refine ⟨one,half,?_,?_⟩
  · intro h B
    obtain ⟨p,hl,hp,hq⟩ := h (2*B+2)
    refine ⟨(p+1)/2,by omega,by omega,half p hp (by omega),?_⟩
    rw [show (p+1)/2+1 = (p+2+1)/2 by omega]
    exact half _ hq (by omega)
  · intro h B
    obtain ⟨n,hl,hn,ha,hb⟩ := h B
    refine ⟨2*n-1,by omega,(one n hn).mp ha,?_⟩
    rw [show 2*n-1+2 = 2*(n+1)-1 by omega]
    exact (one _ (by omega)).mp hb
