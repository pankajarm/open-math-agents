import OMAStatements.S_mo_508621_c2

/-- Jacobi-symbol facts used in the argument, instantiated below. -/
private structure Reciprocity where
  J : ℤ → ℕ → ℤ
  mul : ∀ a b n, J (a*b) n = J a n * J b n
  sq : ∀ a n, J (a^2) n = J a n ^ 2
  sign : ∀ a n, J a n = 0 ∨ J a n = 1 ∨ J a n = -1
  zero : ∀ n, 1 < n → J 0 n = 0
  two : J 2 65 = 1
  four : ∀ n, Odd n → J 4 n = 1
  seven : J 7 65 = 1
  minus : J (-1) 65 = 1
  qr : ∀ n d : ℕ, n%4=1 → Odd d → J n d = J d n
  modl : ∀ (a b : ℤ) (n : ℕ), a % (n:ℤ) = b % (n:ℤ) → J a n = J b n
  prime : ∀ n, J 65 n = -1 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ J 65 q = -1
  inert : ∀ q : ℕ, q.Prime → J 65 q = -1 → ∀ x y : ℤ,
    (q:ℤ) ∣ x^2 - 65*y^2 → (q:ℤ) ∣ x ∧ (q:ℤ) ∣ y
  cast : ∀ q : ℕ, q.Prime → Prime (q:ℤ)

private theorem negDivisor (C : Reciprocity) (n : ℕ) (hn : C.J n 65 = -1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ n ∧ C.J 65 q = -1 ∧ C.J q 65 = -1 := by
  have nz : n ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero,C.zero 65 (by decide)] at hn
    contradiction
  by_cases o : Odd n
  · rw [← C.qr 65 n (by decide) o] at hn
    obtain ⟨q,hq,qd,jq⟩ := C.prime n hn
    have oq := hq.eq_two_or_odd'.resolve_left (by intro e;subst q;rw [Nat.odd_iff] at o;omega)
    exact ⟨q,hq,oq,qd,jq,(C.qr 65 q (by decide) oq).symm.trans jq⟩
  · have e : n = 2 * (n/2) := by rw [Nat.odd_iff] at o;omega
    rw [e,Nat.cast_mul,Nat.cast_ofNat,C.mul,C.two,one_mul] at hn
    obtain ⟨q,hq,oq,qd,jq,w⟩ := negDivisor C (n/2) hn
    exact ⟨q,hq,oq,dvd_trans qd ⟨2,by omega⟩,jq,w⟩
termination_by n
decreasing_by omega

private theorem descent (C : Reciprocity) (s t x D : ℤ)
    (eq : D^2 - 65*x^2 = s*t)
    (prim : ∀ q : ℕ, q.Prime → Odd q → C.J 65 q = -1 →
      (q:ℤ) ∣ s → (q:ℤ) ∣ t → (q:ℤ) ∣ x → False)
    (bad : C.J s 65 = -1) : False := by
  have sn : s ≠ 0 := by
    intro e
    rw [e,C.zero 65 (by decide)] at bad
    contradiction
  have h : C.J s.natAbs 65 = -1 := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 s with e | e
    · rwa [abs_of_nonneg e]
    · rw [abs_of_nonpos e,neg_eq_neg_one_mul,C.mul,C.minus,one_mul,bad]
  obtain ⟨q,hq,oq,qd,jq,dq⟩ := negDivisor C s.natAbs h
  have qp := C.cast q hq
  have qs : (q:ℤ) ∣ s := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr qd)
  obtain ⟨qD,qx⟩ := C.inert q hq jq D x (by rw [eq];exact dvd_mul_of_dvd_left qs _)
  have qt : ¬(q:ℤ) ∣ t := fun ht => prim q hq oq jq qs ht qx
  obtain ⟨d,ed⟩ := qD
  obtain ⟨y,ey⟩ := qx
  have e : s*t = (q:ℤ)^2 * (d^2 - 65*y^2) := by rw [←eq,ed,ey];ring
  obtain ⟨u,eu⟩ := qp.pow_dvd_of_dvd_mul_right 2 qt (show (q:ℤ)^2 ∣ s*t from ⟨_,e⟩)
  have eq' : d^2-65*y^2 = u*t := by
    rw [eu,mul_assoc] at e
    exact (mul_left_cancel₀ (pow_ne_zero 2 qp.ne_zero) e).symm
  have prim' : ∀ p : ℕ, p.Prime → Odd p → C.J 65 p = -1 →
      (p:ℤ) ∣ u → (p:ℤ) ∣ t → (p:ℤ) ∣ y → False := by
    intro p hp po j pu pt py
    apply prim p hp po j _ pt
    · rw [ey];exact dvd_mul_of_dvd_right py _
    · rw [eu];exact dvd_mul_of_dvd_right pu _
  rw [eu,C.mul,C.sq,dq] at bad
  norm_num at bad
  exact descent C u t y d eq' prim' bad
termination_by s.natAbs
decreasing_by
  have up : 0 < u.natAbs := Int.natAbs_pos.mpr (by intro e;rw [eu,e,mul_zero] at sn;exact sn rfl)
  rw [eu,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have hl : 1 < q^2 := by nlinarith [hq.two_le]
  nlinarith

private theorem noCommon (p x y q : ℕ) (hp : p.Prime) (h : p = x^2+65*y^2)
    (hq : q.Prime) (hx : q ∣ x) (hy : q ∣ y) : False := by
  have d : q^2 ∣ p := by
    rw [h]
    exact Nat.dvd_add (pow_dvd_pow_of_dvd hx 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) _)
  have qeq := (Nat.dvd_prime hp).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) d)
  have e := qeq.resolve_left hq.ne_one
  subst q
  have t := Nat.le_of_dvd hp.pos d
  nlinarith [hp.two_le]

private theorem Dgood (C : Reciprocity) (x y a b : ℤ)
    (h : x^2+65*y^2 = a^2+b^2)
    (prim : ∀ q : ℕ, q.Prime → (q:ℤ) ∣ x → (q:ℤ) ∣ y → False) :
    0 ≤ C.J (4*a+7*b) 65 := by
  let D : ℤ := 4*(a:ℤ)+7*b
  let E : ℤ := 7*(a:ℤ)-4*b
  let s := 65*(y:ℤ)+E
  let t := 65*(y:ℤ)-E
  have eq : D^2-65*(x:ℤ)^2 = s*t := by
    unfold s t E D
    nlinarith only [h]
  have link : C.J s 65 = C.J D 65 := by
    have e : C.J (4*s) 65 = C.J (7*D) 65 := by
      apply C.modl
      unfold s E D
      omega
    rw [C.mul,C.mul,C.four 65 (by decide),C.seven,one_mul,one_mul] at e
    exact e
  rcases C.sign D 65 with e|e|e
  · exact le_of_eq e.symm
  · exact le_trans zero_le_one (le_of_eq e.symm)
  · exfalso
    refine descent C s t x D eq ?_ (link.trans e)
    intro q hq oq jq qs qt qx
    have qp := C.cast q hq
    have q65 : ¬(q:ℤ) ∣ 65 := by
      intro h
      have e : C.J 65 q = C.J 0 q := C.modl 65 0 q (by rw [Int.emod_eq_zero_of_dvd h,Int.zero_emod])
      rw [C.zero _ hq.one_lt,jq] at e
      contradiction
    have q2 : ¬(q:ℤ) ∣ 2 := by
      intro h
      have d : q ∣ 2 := by exact_mod_cast h
      have e := (Nat.dvd_prime Nat.prime_two).mp d
      have eq := e.resolve_left hq.ne_one
      rw [Nat.odd_iff] at oq
      omega
    have w : (q:ℤ) ∣ 2*(65*y) := by
      rw [show 2*(65*(y:ℤ)) = s+t by unfold s t;ring]
      exact Int.dvd_add qs qt
    have qy := (qp.dvd_or_dvd ((qp.dvd_or_dvd w).resolve_left q2)).resolve_left q65
    exact prim q hq qx qy
private theorem modFour {p x y : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (h : p = x^2 + 65 * y^2) : p % 4 = 1 := by
  have sq (m : ℕ) : m^2%4=0 ∨ m^2%4=1 := by
    rcases Nat.even_or_odd m with ⟨z,rfl⟩|⟨z,rfl⟩
    · left
      rw [show (z+z)^2=4*z^2 by ring];omega
    · right
      rw [show (2*z+1)^2=4*(z^2+z)+1 by ring];omega
  have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left odd)
  have ex := sq x
  have ey := sq y
  omega

private theorem orderedPair (p : ℕ) (p4 : p%4=1) (ss : ∃ a b : ℕ, a^2+b^2 = p) :
    ∃ a b : ℕ, p = a^2+b^2 ∧ Odd b := by
  obtain ⟨a,b,rfl⟩ := ss
  by_cases bo : Odd b
  · exact ⟨a,b,rfl,bo⟩
  · refine ⟨b,a,add_comm _ _,?_⟩
    rcases Nat.even_or_odd a with ⟨u,rfl⟩|e
    · rcases Nat.even_or_odd b with ⟨v,rfl⟩|e
      · rw [show (u+u)^2+(v+v)^2=4*(u^2+v^2) by ring] at p4;omega
      · exact (bo e).elim
    · exact e

private theorem testRoot (C : Reciprocity) (p a b : ℕ) (hp : p.Prime)
    (p4 : p%4 = 1) (rep : p=a^2+b^2) (ob : Odd b)
    (F : Type) [Field F] [CharP F p]
    (res : ∀ u : ℕ, 0 ≤ C.J u p → IsSquare (u : F)) :
    let D := 4*a+7*b
    (b:F) ≠ 0 ∧ IsSquare (b:F) ∧
    C.J D p = C.J (4*(a:ℤ)+7*b) 65 * C.J b D ^ 2 ∧
    ∃ i : F, i^2=-1 ∧ -7+4*i = (-1:F)*D/b := by
  have pp : (p:ℤ) = (a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast rep
  have sb : IsSquare (b : F) := by
    apply res
    rw [← C.qr p b p4 ob,pp,C.modl _ ((a:ℤ)^2) b (by
      rw [Int.add_emod,pow_two (b:ℤ),Int.mul_emod_right,add_zero,Int.emod_emod]),C.sq]
    exact sq_nonneg _
  let D := 4*a+7*b
  have Dc : (D:ℤ)=4*(a:ℤ)+7*b := by unfold D;push_cast;try rfl
  have Do : Odd D := by unfold D;rw [Nat.odd_iff] at ob ⊢;omega
  have eq : C.J D p = C.J (4*(a:ℤ)+7*b) 65 * C.J b D ^ 2 := by
    rw [← C.qr p D p4 Do]
    have e : C.J p D = C.J (16*p) D := by
      rw [C.mul,show (16:ℤ) = 4*4 by decide,C.mul,C.four D Do,one_mul,one_mul]
    have f : C.J (16*p) D = C.J (65*(b:ℤ)^2) D := by
      apply C.modl
      rw [pp,show 16*((a:ℤ)^2+(b:ℤ)^2)=65*(b:ℤ)^2+(D:ℤ)*(4*a-7*b) by rw [Dc];ring]
      rw [Int.add_emod,Int.mul_emod_right,add_zero,Int.emod_emod]
    rw [e,f,C.mul,C.sq,show C.J 65 D = C.J D 65 from C.qr 65 D (by decide) Do,Dc]
  have bl : b < p := by
    have hbp := ob.pos
    by_contra hb
    nlinarith [hp.two_le]
  have bn : (b:F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt ob.pos bl
  have sum : (a:F)^2+(b:F)^2=0 := by
    have pp : (p:F) = (a:F)^2+(b:F)^2 := by rw [rep,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
    rw [← pp,CharP.cast_eq_zero F p]
  let i : F := -(a:F)/b
  have ii : i^2 = -1 := by
    unfold i
    rw [div_pow,neg_sq,div_eq_iff (pow_ne_zero 2 bn),neg_one_mul]
    exact eq_neg_of_add_eq_zero_left sum
  have e : -7 + 4*i = (-1:F)*D/b := by
    unfold i D
    push_cast
    field_simp
    ring
  exact ⟨bn,sb,eq,i,ii,e⟩

private theorem forward (C : Reciprocity) (p x y : ℕ) (hp : p.Prime)
    (odd : p ≠ 2) (h : p = x^2 + 65 * y^2) (p4 : p%4 = 1)
    (ss : ∃ a b : ℕ, a^2+b^2 = p) (F : Type) [Field F] [CharP F p]
    (res : ∀ u : ℕ, 0 ≤ C.J u p → IsSquare (u : F)) :
    IsSquare (5 : F) ∧ IsSquare (13 : F) ∧
      ∃ i : F, i^2 = -1 ∧ IsSquare (-7+4*i) := by
  have op := hp.eq_two_or_odd'.resolve_left odd
  have hi : (p:ℤ) = (x:ℤ)^2+65*y^2 := by exact_mod_cast h
  have factors (u : ℕ) (u4 : u%4=1) (hu : u ∣ 65) : IsSquare (u:F) := by
    apply res
    rw [C.qr u p u4 op,hi,C.modl _ ((x:ℤ)^2) u (by
      have d : (u:ℤ) ∣ 65 := by exact_mod_cast hu
      have q := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left d ((y:ℤ)^2))
      rw [Int.add_emod,q,add_zero,Int.emod_emod]),C.sq]
    exact sq_nonneg _
  refine ⟨by simpa using factors 5 (by decide) (by decide),
          by simpa using factors 13 (by decide) (by decide),?_⟩
  obtain ⟨a,b,rep,ob⟩ := orderedPair p p4 ss
  have hD := Dgood C x y a b (by exact_mod_cast h.symm.trans rep)
    (fun q hq qx qy => noCommon p x y q hp h hq (Int.natCast_dvd_natCast.mp qx)
      (Int.natCast_dvd_natCast.mp qy))
  obtain ⟨_,sb,w,i,ii,e⟩ := testRoot C p a b hp p4 rep ob F res
  have sd : IsSquare ((↑(4*a+7*b : ℕ)):F) := res _ (w.symm ▸ mul_nonneg hD (sq_nonneg _))
  have sneg : IsSquare (-1:F) := ⟨i,by rw [←sq,ii]⟩
  exact ⟨i,ii,e.symm ▸ (sneg.mul sd).div sb⟩

/-- Elementary reduction of positive forms of discriminant −260. -/
private theorem reduce65 (p a b c x y : ℤ) (ha : 0 < a)
    (det : a*c-b^2=65) (rep : p=a*x^2+2*b*x*y+c*y^2) :
    ∃ A B C X Y : ℤ, 1 ≤ A ∧ A ≤ C ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧
      A*C-B^2=65 ∧ p=A*X^2+2*B*X*Y+C*Y^2 := by
  let k := if 2*(b%a) ≤ a then b/a else b/a+1
  let u := b-a*k
  let v := c-2*k*b+a*k^2
  let w := x+k*y
  have bound : -a ≤ 2*u ∧ 2*u ≤ a := by
    have lo := Int.emod_nonneg b ha.ne'
    have hi := Int.emod_lt_of_pos b ha
    have mod := Int.emod_add_mul_ediv b a
    unfold u k
    split
    · omega
    · rw [mul_add,mul_one]
      omega
  have d : a*v-u^2=65 := by
    unfold u v
    linear_combination det
  have z : p=a*w^2+2*u*w*y+v*y^2 := by
    rw [rep]
    unfold u v w
    ring
  by_cases h : a ≤ v
  · exact ⟨a,u,v,w,y,by omega,h,bound.1,bound.2,d,z⟩
  have vp : 0 < v := by nlinarith [sq_nonneg u]
  exact reduce65 p v u a y w vp (by rwa [mul_comm v a]) (by rw [z];ring)
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr (lt_of_not_ge h)

private theorem reducedCases (a b c : ℤ) (ha : 1 ≤ a) (ac : a ≤ c)
    (lo : -a ≤ 2*b) (hi : 2*b ≤ a) (det : a*c-b^2=65) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ c = 13 ∨ a = 6 ∨ a = 9 := by
  have lim : a ≤ 9 := by
    have u := mul_nonneg (show 0 ≤ a+2*b by omega) (show 0 ≤ a-2*b by omega)
    nlinarith [mul_le_mul_of_nonneg_left ac (by omega : 0 ≤ a)]
  have bl : -4 ≤ b := by omega
  have bh : b ≤ 4 := by omega
  interval_cases a <;> try omega
  all_goals interval_cases b <;> norm_num at det <;> omega

private theorem initial (p : ℕ) [Fact p.Prime]
    (s : IsSquare (5 : ZMod p)) (t : IsSquare (13 : ZMod p))
    (i : ZMod p) (e : i^2=-1) :
    ∃ A B C X Y : ℤ, 1 ≤ A ∧ A ≤ C ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧
      A*C-B^2=65 ∧ (p:ℤ)=A*X^2+2*B*X*Y+C*Y^2 := by
  have h : IsSquare (-65 : ZMod p) := by
    have z : IsSquare (-1:ZMod p) := ⟨i,by rw [←sq,e]⟩
    rw [show (-65:ZMod p) = -1 * (5*13) by ring]
    exact z.mul (s.mul t)
  obtain ⟨a,h⟩ := h
  let b := (a.val:ℤ)
  have db : (p:ℤ) ∣ 65+b^2 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    unfold b
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two,←h,add_neg_cancel]
  obtain ⟨c,hc⟩ := db
  have hp := (Fact.out : p.Prime).pos
  exact reduce65 p p b c 1 0 (by exact_mod_cast hp) (by linarith) (by ring)

private theorem restrict65 (C : Reciprocity) (p : ℕ) [Fact p.Prime]
    (p3 : p ≠ 3) (o : Odd p)
    (s : IsSquare (5 : ZMod p)) (t : IsSquare (13 : ZMod p))
    (i : ZMod p) (e : i^2=-1)
    (h5 : C.J 5 p = 1) (h13 : C.J 13 p = 1)
    (c2 : C.J 2 5 = -1) (c3 : C.J 3 5 = -1)
    (c6 : C.J 6 13 = -1) (c13 : C.J 13 5 = -1) :
    (∃ u v : ℤ, (p:ℤ)=u^2+65*v^2) ∨
    (∃ u v : ℤ, 9*(p:ℤ)=u^2+65*v^2 ∧ ¬(3:ℤ) ∣ v) := by
  obtain ⟨a,b,c,x,y,ha,ac,lo,hi,det,rep⟩ := initial p s t i e
  have fa : a*p=(a*x+b*y)^2+65*y^2 := by
    rw [rep]
    linear_combination y^2 * det
  have fc : c*p=(c*y+b*x)^2+65*x^2 := by
    rw [rep]
    linear_combination x^2 * det
  have exclude (q : ℕ) (m u v : ℤ) (q4 : q%4=1) (qd : q ∣ 65)
      (p1 : C.J q p = 1) (bad : C.J m q = -1) (z : m*p=u^2+65*v^2) : False := by
    have neg : C.J (m*p) q = -1 := by
      rw [C.mul,bad,←C.qr q p q4 o,p1,mul_one]
    have d : (q:ℤ) ∣ 65 := by exact_mod_cast qd
    have y0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left d (v^2))
    rw [z,C.modl _ (u^2) q (by rw [Int.add_emod,y0,add_zero,Int.emod_emod]),C.sq] at neg
    nlinarith [sq_nonneg (C.J u q)]
  rcases reducedCases a b c ha ac lo hi det with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨_,_,by simpa only [one_mul] using fa⟩
  · exact (exclude 5 2 _ _ (by decide) (by decide) h5 c2 fa).elim
  · exact (exclude 5 3 _ _ (by decide) (by decide) h5 c3 fa).elim
  · exact (exclude 5 13 _ _ (by decide) (by decide) h5 c13 fc).elim
  · exact (exclude 13 6 _ _ (by decide) (by decide) h13 c6 fa).elim
  · refine Or.inr ⟨_,y,fa,?_⟩
    rintro ⟨w,rfl⟩
    have d : (3:ℤ) ∣ p := ⟨3*x^2+2*b*x*w+3*c*w^2,by rw [rep];ring⟩
    have dp : 3 ∣ p := by exact_mod_cast d
    have hp := (Fact.out : p.Prime)
    exact p3 ((Nat.dvd_prime hp).mp dp |>.resolve_left (by decide)).symm

private theorem primitive9 (p : ℕ) (hp : p.Prime) (x y : ℤ)
    (form : 9*(p:ℤ) = x^2+65*y^2) (hy : ¬ (3:ℤ) ∣ y)
    (q : ℕ) (hq : q.Prime) (qx : (q:ℤ) ∣ x) (qy : (q:ℤ) ∣ y) : False := by
  have q3 : ¬q ∣ 3 := by
    intro d
    have h := ((Nat.dvd_prime Nat.prime_three).mp d).resolve_left hq.ne_one
    subst q
    exact hy (by simpa using qy)
  have q9 : ¬q ∣ 9 := fun d => q3 (hq.dvd_of_dvd_pow (m:=3) (n:=2) d)
  have a : (q:ℤ)^2 ∣ 9*(p:ℤ) := by
    rw [form]
    exact Int.dvd_add (pow_dvd_pow_of_dvd qx 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd qy 2) _)
  have b : q^2 ∣ 9*p := by exact_mod_cast a
  have d : q^2 ∣ p := hq.prime.pow_dvd_of_dvd_mul_left 2 q9 b
  have h := ((Nat.dvd_prime hp).mp (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) d)).resolve_left hq.ne_one
  subst q
  have := Nat.le_of_dvd hp.pos d
  nlinarith [hp.two_le]

private theorem noSecond (C : Reciprocity) (p : ℕ) [Fact p.Prime]
    (hp : p.Prime) (p4 : p%4=1) (pn : (65:ZMod p) ≠ 0)
    (ss : ∃ a b : ℕ, a^2+b^2 = p)
    (res : ∀ u : ℕ, 0 ≤ C.J u p → IsSquare (u : ZMod p))
    (pos : ∀ u : ℕ, (u:ZMod p) ≠ 0 → IsSquare (u:ZMod p) → C.J u p = 1)
    (j3 : C.J 3 65 = -1)
    (s : IsSquare (5 : ZMod p)) (t : IsSquare (13 : ZMod p))
    (j : ZMod p) (jj : j^2=-1) (sj : IsSquare (-7+4*j))
    (x y : ℤ) (form : 9*(p:ℤ) = x^2+65*y^2) (hy : ¬ (3:ℤ) ∣ y) : False := by
  obtain ⟨a,b,rep,ob⟩ := orderedPair p p4 ss
  obtain ⟨bn,sb,eq,i,ii,ei⟩ := testRoot C p a b hp p4 rep ob (ZMod p) res
  let D := 4*a+7*b
  have norm : (-7+4*i)*(-7+4*(-i)) = 65 := by linear_combination -16 * ii
  have an : (-7+4*i) ≠ 0 := left_ne_zero_of_mul (norm.symm ▸ pn)
  have cn : (-7+4*(-i)) ≠ 0 := right_ne_zero_of_mul (norm.symm ▸ pn)
  have sq65 : IsSquare (65 : ZMod p) := by
    rw [show (65:ZMod p) = 5*13 by ring]
    exact s.mul t
  have si : IsSquare (-7+4*i) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (jj.trans ii.symm) with rfl|e
    · exact sj
    · rw [e] at sj
      rw [← norm] at sq65
      simpa only [mul_div_cancel_right₀ _ cn] using sq65.div sj
  have sd : IsSquare (D:ZMod p) := by
    have sn : IsSquare (-1 : ZMod p) := ⟨i,by rw [←sq,ii]⟩
    have e : (-1:ZMod p)*(-7+4*i)*b=D := by
      rw [ei,mul_assoc,div_mul_cancel₀ _ bn]
      simp [D]
    exact e ▸ (sn.mul si).mul sb
  have d0 : (D:ZMod p) ≠ 0 := by
    intro h
    change -7+4*i = (-1 : ZMod p)*D/b at ei
    exact an (by simpa [h] using ei)
  have rep' : (p:ℤ)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast rep
  have h := Dgood C x y (3*a) (3*b) (by rw [←form,rep'];ring)
    (primitive9 p hp x y form hy)
  rw [show (4:ℤ)*(3*a)+7*(3*b) = 3*(4*a+7*b) by ring,C.mul,j3] at h
  have u := mul_nonpos_of_nonpos_of_nonneg (show C.J (4*(a:ℤ)+7*b) 65 ≤ 0 by linarith)
    (sq_nonneg (C.J b D))
  have z := pos D d0 sd
  change C.J D p = C.J (4*(a:ℤ)+7*b) 65 * C.J b D ^ 2 at eq
  linarith

private theorem characterize (C : Reciprocity) (p : ℕ) [Fact p.Prime]
    (hp : p.Prime) (odd : p ≠ 2) (p5 : p ≠5) (p13 : p ≠13)
    (sum2 : p%4 ≠ 3 → ∃ a b:ℕ, a^2+b^2=p)
    (four : IsSquare (-1:ZMod p) → p%4 ≠ 3)
    (res : ∀u:ℕ,0≤C.J u p→IsSquare (u:ZMod p))
    (pos : ∀u:ℕ,(u:ZMod p)≠0→IsSquare (u:ZMod p)→C.J u p=1)
    (c2 : C.J 2 5 = -1) (c3 : C.J 3 5 = -1)
    (c6 : C.J 6 13 = -1) (c13 : C.J 13 5 = -1) (j3 : C.J 3 65 = -1) :
    (∃x y:ℕ,p=x^2+65*y^2) ↔ IsSquare (5:ZMod p) ∧ IsSquare (13:ZMod p) ∧
        ∃i:ZMod p,i^2=-1 ∧ IsSquare (-7+4*i) := by
  constructor
  · rintro ⟨x,y,h⟩
    have p4 := modFour hp odd h
    exact forward C p x y hp odd h p4 (sum2 (by omega)) (ZMod p) res
  rintro ⟨s,t,i,e,g⟩
  have o := hp.eq_two_or_odd'.resolve_left odd
  have np := four ⟨i,by rw [←sq,e]⟩
  have p4 : p%4=1 := by have h:=Nat.odd_iff.mp o;omega
  have five : (5:ZMod p) ≠0 := by
    have h:¬p ∣ 5 :=
      fun d=> p5 (((Nat.dvd_prime (by decide:Nat.Prime 5)).mp d).resolve_left hp.ne_one)
    have u: ((5:ℕ):ZMod p)≠0 := fun z=>h ((CharP.cast_eq_zero_iff (ZMod p) p 5).mp z)
    simpa using u
  have thirteen : (13:ZMod p) ≠0 := by
    have h:¬p ∣ 13 :=
      fun d=> p13 (((Nat.dvd_prime (by decide:Nat.Prime 13)).mp d).resolve_left hp.ne_one)
    have u: ((13:ℕ):ZMod p)≠0 := fun z=>h ((CharP.cast_eq_zero_iff (ZMod p) p 13).mp z)
    simpa using u
  have pn : (65:ZMod p) ≠ 0 := by
    rw [show (65:ZMod p) =5*13 by ring]
    exact mul_ne_zero five thirteen
  have h5 : C.J 5 p = 1 := by simpa using pos 5 (by simpa using five) (by simpa using s)
  have h13 : C.J 13 p = 1 := by simpa using pos 13 (by simpa using thirteen) (by simpa using t)
  rcases restrict65 C p (by omega) o s t i e h5 h13 c2 c3 c6 c13 with ⟨x,y,rep⟩|⟨x,y,rep,hy⟩
  · refine ⟨x.natAbs,y.natAbs,?_⟩
    apply Int.ofNat_injective
    simpa [sq_abs] using rep
  · exact (noSecond C p hp p4 pn (sum2 np) res pos j3 s t i e g x y rep hy).elim

private theorem ns25 : ¬IsSquare (2:ZMod 5) := by
  rintro ⟨x,h⟩
  exact (show ∀x:ZMod 5, (2:ZMod 5)≠x*x by decide) x h
private theorem ns35 : ¬IsSquare (3:ZMod 5) := by
  rintro ⟨x,h⟩
  exact (show ∀x:ZMod 5, (3:ZMod 5)≠x*x by decide) x h
private theorem ns613 : ¬IsSquare (6:ZMod 13) := by
  rintro ⟨x,h⟩
  exact (show ∀x:ZMod 13, (6:ZMod 13)≠x*x by decide) x h
private theorem ns135 : ¬IsSquare (13:ZMod 5) := by
  rintro ⟨x,h⟩
  exact (show ∀x:ZMod 5, (13:ZMod 5)≠x*x by decide) x h
private theorem ns23 : ¬IsSquare (2:ZMod 3) := by
  rintro ⟨x,h⟩
  exact (show ∀x:ZMod 3, (2:ZMod 3)≠x*x by decide) x h

private noncomputable def standardSymbols : Reciprocity where
  J := jacobiSym
  mul := jacobiSym.mul_left
  sq := fun a n => jacobiSym.pow_left a 2 n
  sign := jacobiSym.trichotomy
  zero := fun _ h => jacobiSym.zero_left h
  two := by
    have t := jacobiSym.even_odd (a:=2) (b:=65) (by decide) (by decide)
    norm_num [jacobiSym.one_left] at t
    exact t.symm
  four := fun _ h => jacobiSym.at_four h
  seven := by
    have q := jacobiSym.quadratic_reciprocity_one_mod_four (a:=65) (b:=7)
      (by decide) (Nat.odd_iff.mpr (by decide))
    norm_num only [Nat.cast_ofNat] at q
    rw [← q,jacobiSym.mod_left' (a₁:=65) (a₂:=(3:ℤ)^2) (b:=7) (by decide)]
    exact jacobiSym.sq_one' (a:=3) (b:=7) (by decide)
  minus := by
    rw [jacobiSym.mod_left' (a₁:=-1) (a₂:=(8:ℤ)^2) (b:=65) (by decide)]
    exact jacobiSym.sq_one' (a:=8) (b:=65) (by decide)
  qr := fun _ _ h r => jacobiSym.quadratic_reciprocity_one_mod_four h r
  modl := fun _ _ _ h => jacobiSym.mod_left' h
  prime := fun _ h => jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
  inert := by
    intro q hq e x y h
    letI : Fact q.Prime := ⟨hq⟩
    exact jacobiSym.prime_dvd_of_eq_neg_one e h
  cast := fun _ h => Nat.prime_iff_prime_int.mp h

theorem OMA.solution : type_of% @OMA.S_mo_508621_c2.main := by
  intro p hp odd hp5 hp13
  letI : Fact p.Prime := ⟨hp⟩
  refine characterize standardSymbols p hp odd hp5 hp13
    (Nat.Prime.sq_add_sq (p:=p)) ZMod.exists_sq_eq_neg_one_iff.mp ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu
    change 0 ≤ jacobiSym u p at hu
    have sq : IsSquare ((u:ℤ) : ZMod p) := by
      by_contra bad
      have e := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr bad
      omega
    simpa using sq
  · intro u h sq
    change jacobiSym u p = 1
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff' p h).mpr sq
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    change jacobiSym 2 5 = -1
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns25)
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    change jacobiSym 3 5 = -1
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns35)
  · letI : Fact (Nat.Prime 13) := ⟨by decide⟩
    change jacobiSym 6 13 = -1
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns613)
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    change jacobiSym 13 5 = -1
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns135)
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    change jacobiSym 3 65 = -1
    have q := jacobiSym.quadratic_reciprocity_one_mod_four (a:=65) (b:=3)
      (by decide) (Nat.odd_iff.mpr (by decide))
    norm_num only [Nat.cast_ofNat] at q
    rw [← q,jacobiSym.mod_left' (a₁:=65) (a₂:=2) (b:=3) (by decide)]
    exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using ns23)
