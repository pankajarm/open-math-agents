import OMAStatements.S_arxiv_2310_02413_c2
open OMA.S_arxiv_2310_02413_c2
namespace LocalTower

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

private theorem affine (a b c d r z : R) :
    symmetry a b c d r z ↔ r = -1 ∧ z = -a ∧ c = a*b := by
  constructor
  · rintro ⟨ne,inv,h⟩
    have rz : (r+1)*z = 0 := by simpa [add_mul] using inv 0
    have sq : (r+1)*(r-1) = 0 := by
      calc
        _ = (r*(r*1+z)+z) - 1 - (r+1)*z := by ring
        _ = 0 := by rw [inv 1,rz]; ring
    have rr : r = -1 := by
      rcases mul_eq_zero.mp sq with h1|h1
      · exact eq_neg_of_add_eq_zero_left h1
      · have re := sub_eq_zero.mp h1
        subst r
        have nz := ne.resolve_left (fun h1 => h1 rfl)
        exact False.elim ((show (1:R)+1 ≠ 0 by norm_num) ((mul_eq_zero.mp rz).resolve_right nz))
    subst r
    let G := fun x => quartic a b c d (-1*x+z) - quartic a b c d x
    have gz (x : R) : G x = 0 := sub_eq_zero.mpr (h x)
    have key : (24:R)*(z+a) = 0 := by
      calc
        _ = -G 2 + 3*G 1 - 3*G 0 + G (-1) := by unfold G quartic; ring
        _ = 0 := by simp only [gz]; ring
    have zz := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp key).resolve_left
      (by norm_num : (24:R) ≠ 0))
    have cc : (2:R)*(c-a*b) = 0 := by
      calc
        _ = G 0 - G 1 := by unfold G quartic; rw [zz]; ring
        _ = 0 := by rw [gz,gz,sub_self]
    exact ⟨rfl,zz,sub_eq_zero.mp ((mul_eq_zero.mp cc).resolve_left (by norm_num))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨Or.inl (by norm_num), ?_, ?_⟩
    · intro t
      ring
    · intro t
      unfold quartic
      ring

private theorem changeBasis (a : R) : Function.Bijective (power a) := by
  let back : Power R → Tower R := fun x =>
    ((x.1,x.2.2.1-a*x.2.2.2),(x.2.1-a*(x.2.2.1-a*x.2.2.2),x.2.2.2))
  have h (x : Tower R) : back (power a x) = x := by
    simp [back,power]
  constructor
  · intro x y e
    exact (h x).symm.trans ((congrArg back e).trans (h y))
  · intro x
    refine ⟨back x,?_⟩
    simp [power,back]

private theorem fixed (a : R) (x : Tower R) :
    reflectT a x = x ↔ ∃! y, embed y = x := by
  constructor
  · intro hx
    have vanish {t : R} (ht : -t = t) : t = 0 := by
      have h : (2:R)*t = 0 := by rw [two_mul]; exact (congrArg (fun u => u+t) ht).symm.trans (neg_add_cancel t)
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have h1 := vanish (t:=x.2.1) (congrArg (fun t => t.2.1) hx)
    have h2 := vanish (t:=x.2.2) (congrArg (fun t => t.2.2) hx)
    exact ⟨x.1,Prod.ext rfl (Prod.ext h1.symm h2.symm),fun _ e => congrArg Prod.fst e⟩
  · rintro ⟨y,rfl,_⟩
    simp [embed,reflectT]

private theorem liftPair (a b d : R) (I : Type) (T : Op I R) :
    basePair a b (a*b) d T ↔ ∃! U, middlePair a b d T U := by
  let U : Op I R := fun x => plus (T (T x)) (scale a (T x))
  have elim (ht : linear T) (x : I → R) (i : I) :
      U (U x) i + b*U x i + d*x i =
        T (T (T (T x))) i + 2*a*T (T (T x)) i +
          (a^2+b)*T (T x) i + (a*b)*T x i + d*x i := by
    simp only [U,ht.1,ht.2]
    simp only [plus,scale]
    ring
  constructor
  · rintro ⟨ht,hq⟩
    refine ⟨U,⟨ht,⟨?_,?_⟩,fun _ => rfl,?_,?_⟩,?_⟩
    · intro x y
      simp only [U,ht.1]
      funext i
      simp only [plus,scale]
      ring
    · intro s x
      simp only [U,ht.2]
      funext i
      simp only [plus,scale]
      ring
    · intro x
      simp only [U,ht.1,ht.2]
    · intro x i
      exact (elim ht x i).trans (hq x i)
    · intro V hv
      exact funext hv.2.2.1
  · rintro ⟨V,hv,_⟩
    have eq : V = U := funext hv.2.2.1
    subst V
    exact ⟨hv.1,fun x i => (elim hv.1 x i).symm.trans (hv.2.2.2.2 x i)⟩

end LocalTower
open LocalTower

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02413_c2.main := by
  intro R _ _ _ a b c d
  refine ⟨affine a b c d,?_⟩
  intro hc
  subst c
  refine ⟨changeBasis a,?_,?_,?_,?_,fixed a,liftPair a b d,?_⟩
  · intro x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · simp only [power,mulT,mulU,companion]
        ring
      · apply Prod.ext <;> simp only [power,mulT,mulU,companion] <;> ring
  · intro x y
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [reflectT,prodT,mulT,mulU,prodQ] <;> ring
  · intro x
    simp [reflectT]
  · intro x y
    simp [prodT,mulT,mulU,prodQ,embed]
  · intro I J T U S V f g e b₂ d₂ ha hf ht hs
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    intro x
    rw [ht.2.2.1,hs.2.2.1,hf.1,hf.2,h,h,hs.1.2,ha]
    funext i
    simp only [plus,scale]
    ring
