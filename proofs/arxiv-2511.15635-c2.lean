import OMAStatements.S_arxiv_2511_15635_c2
open OMA.S_arxiv_2511_15635_c2

private lemma liftRoot (c d : ℤ) (n : Nat) : ∃ t : ℤ, t%2 = 1 ∧ (2:ℤ)^(n+1) ∣ cubic c d t := by
  induction n with
  | zero =>
    exact ⟨1,rfl,c+d+1,by unfold cubic; ring⟩
  | succ n ih =>
    obtain ⟨t,ht,k,hk⟩ := ih
    let p := (2:ℤ)^(n+1)
    have hp : p%2 = 0 := by unfold p; rw [pow_succ]; omega
    refine ⟨t+p*k,by rw [Int.add_emod,Int.mul_emod,hp,ht]; simp,?_⟩
    let b := 1 + 3*t*t + 2*c + 3*t*p*k + p*k*p*k
    have hb : b%2 = 0 := by
      have h : t*t%2 = 1 := by rw [Int.mul_emod,ht]; rfl
      have h' : p*(3*t*k+k*p*k)%2 = 0 := by rw [Int.mul_emod,hp]; simp
      rw [show b = 1 + 3*(t*t) + 2*c + p*(3*t*k+k*p*k) by unfold b; ring]
      omega
    refine ⟨k*(b/2),?_⟩
    rw [pow_succ]
    change cubic c d (t+p*k) = p*2*(k*(b/2))
    calc
      _ = cubic c d t + p*k*(b-1) := by unfold cubic b; ring
      _ = p*k*b := by rw [hk]; unfold p; ring
      _ = _ := by rw [show p*2*(k*(b/2)) = p*k*(2*(b/2)) by ring,show 2*(b/2) = b by omega]

private lemma square (x : ℤ) :
    (x*x%16=0 ∨ x*x%16=1 ∨ x*x%16=4 ∨ x*x%16=9) ∧
    (x*x%16=0 ∨ x*x%16=4 → x%2=0) := by
  rw [Int.mul_emod]
  have h : x%16 = 0 ∨ x%16 = 1 ∨ x%16 = 2 ∨ x%16 = 3 ∨
    x%16 = 4 ∨ x%16 = 5 ∨ x%16 = 6 ∨ x%16 = 7 ∨ x%16 = 8 ∨ x%16 = 9 ∨
    x%16 = 10 ∨ x%16 = 11 ∨ x%16 = 12 ∨ x%16 = 13 ∨ x%16 = 14 ∨ x%16 = 15 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> omega

private lemma red (x z m : ℤ) :
    branch (16*m+5) x z % 16 =
    let X := x*x%16
    let Z := z*z%16
    ((X-2*Z)*(X-3*Z)*(X-6*Z)*(X-5*Z))%16 := by
  have mul {a b c d : ℤ} (h : a%16=c%16) (g : b%16=d%16) : a*b%16=c*d%16 := by
    rw [Int.mul_emod,Int.mul_emod c d,h,g]
  have sub {a b c d : ℤ} (h : a%16=c%16) (g : b%16=d%16) : (a-b)%16=(c-d)%16 := by
    rw [Int.sub_emod,Int.sub_emod c d,h,g]
  have X : x*x%16=(x*x%16)%16 := by omega
  have Z : z*z%16=(z*z%16)%16 := by omega
  exact mul (mul (mul (sub X (mul rfl Z)) (sub X (mul rfl Z))) (sub X (mul rfl Z)))
    (sub X (mul (by omega) Z))

private lemma prim (x z y m : ℤ) (h : 16 ∣ y*y+branch (16*m+5) x z) :
    x%2=0 ∧ z%2=0 := by
  have hy := (square y).1
  have q := red x z m
  obtain ⟨hx,px⟩ := square x
  obtain ⟨hz,pz⟩ := square z
  rcases hx with hx|hx|hx|hx <;> rcases hz with hz|hz|hz|hz <;>
    rw [hx,hz] at q <;> norm_num at q <;> omega

private lemma halve (y : ℤ) (h : 4 ∣ y*y) : ∃ u : ℤ, y = 2*u := by
  obtain ⟨a,b⟩ := square y
  exact ⟨y/2,by omega⟩

private lemma shrink (y : ℤ) (h : 256 ∣ y*y) : ∃ u : ℤ, y = 16*u := by
  obtain ⟨a,rfl⟩ := halve y (by omega)
  rw [show 2*a*(2*a)=4*(a*a) by ring] at h
  obtain ⟨b,rfl⟩ := halve a (by omega)
  rw [show 2*b*(2*b)=4*(b*b) by ring] at h
  obtain ⟨c,rfl⟩ := halve b (by omega)
  rw [show 2*c*(2*c)=4*(c*c) by ring] at h
  obtain ⟨d,rfl⟩ := halve c (by omega)
  exact ⟨d,by ring⟩

private lemma descent (m : ℤ) (k : Nat) (x z y : ℤ)
    (h : (2:ℤ)^(8*k+4) ∣ y*y+branch (16*m+5) x z) :
    (0 < x → (k:ℤ) < x) ∧ (0 < z → (k:ℤ) < z) := by
  induction k generalizing x z y with
  | zero => simp
  | succ k ih =>
    rw [show 8*(k+1)+4=8+(8*k+4) by omega,pow_add] at h
    obtain ⟨w,hw⟩ := h
    rw [show (2:ℤ)^8=256 by decide, mul_assoc] at hw
    have div : 16 ∣ y*y+branch (16*m+5) x z := by omega
    obtain ⟨ex,ez⟩ := prim x z y m div
    obtain ⟨u,rfl⟩ : ∃ u : ℤ, x=2*u := ⟨x/2,by omega⟩
    obtain ⟨v,rfl⟩ : ∃ v : ℤ, z=2*v := ⟨z/2,by omega⟩
    rw [show branch (16*m+5) (2*u) (2*v) = 256*branch (16*m+5) u v by unfold branch; ring] at hw
    obtain ⟨r,rfl⟩ := shrink y (by omega)
    rw [show 16*r*(16*r)=256*(r*r) by ring] at hw
    have := ih u v r ⟨w,by omega⟩
    omega

private lemma noChart (m c d : ℤ) (rev : Bool) : ¬ chart (16*m+5) c d rev := by
  rintro ⟨Z,u,v,w,r,s,h,pos,eq⟩
  obtain ⟨t,_,root⟩ := liftRoot c d (8*Z.toNat+3)
  have bad := dvd_trans root (eq t)
  cases rev <;> simp only [Bool.false_eq_true, if_false, if_true] at bad
  · have := (descent m Z.toNat _ _ _ bad).2 pos
    omega
  · have := (descent m Z.toNat _ _ _ bad).1 pos
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635_c2.main := by
  intro m c d _
  refine ⟨?_,noChart _ _ _ _,noChart _ _ _ _⟩
  have sq := (square (2*d+1))
  rw [show -(4*(2*c)^3+27*(2*d+1)^2) = -32*(c^3)-27*((2*d+1)*(2*d+1)) by ring]
  omega
